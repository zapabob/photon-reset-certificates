/-!
One deterministic greedy window. Histories are newest first. Drafts and
emissions are chronological. A predictor returns the chosen token ID,
including a fixed tie rule. Its dependence on the history alone assumes
that materialized state agrees with this history and rejected suffixes
cannot affect the row. This assumption needs its own implementation proof.

The committed cache initially excludes the final input token. A window
verifies that token followed by the drafts. The final output is pending
until another call consumes it. No physical GPU or cache claim is made.
-/
namespace SpeculativePrefix

abbrev History := List Nat
abbrev Predictor := History → Nat

def consume : History → List Nat → History
  | h, [] => h
  | h, d :: ds => consume (d :: h) ds

def greedy (r : Predictor) : History → Nat → List Nat
  | _, 0 => []
  | h, n + 1 => r h :: greedy r (r h :: h) n

def window (v : Predictor) : History → List Nat → List Nat
  | h, [] => [v h]
  | h, d :: ds => if d = v h then d :: window v (d :: h) ds else [v h]

def Matches (v : Predictor) : History → List Nat → Prop
  | _, [] => True
  | h, d :: ds => d = v h ∧ Matches v (d :: h) ds

def Boundary (v : Predictor) (h : History) : List Nat → Prop
  | [] => True
  | d :: _ => d ≠ v h

variable {r v : Predictor} {h : History} {d : Nat} {ds pre tail out : List Nat}

theorem mismatch (ne : d ≠ v h) : window v h (d :: ds) = [v h] :=
  ite_eq_right ne

theorem accepted (eq : d = v h) :
    window v h (d :: ds) = d :: window v (d :: h) ds :=
  ite_eq_left eq

-- Every finite proposal admits a cut at the first mismatch or its end.
theorem splitDraft (v : Predictor) (h : History) (ds : List Nat) :
    ∃ pre tail, ds = pre ++ tail ∧ Matches v h pre ∧ Boundary v (consume h pre) tail := by
  induction ds generalizing h with
  | nil => exact ⟨[], [], rfl, True.intro, True.intro⟩
  | cons d ds ih =>
    cases decEq d (v h) with
    | isFalse ne => exact ⟨[], d :: ds, rfl, True.intro, ne⟩
    | isTrue eq =>
      obtain ⟨p, s, cut, ok, last⟩ := ih (d :: h)
      exact ⟨d :: p, s, congrArg (List.cons d) cut, ⟨eq, ok⟩, last⟩

theorem matchedTail (ok : Matches v h pre) (tail : List Nat) :
    window v h (pre ++ tail) = pre ++ window v (consume h pre) tail := by
  induction pre generalizing h with
  | nil => rfl
  | cons d rest ih =>
    exact (accepted (ds := rest ++ tail) ok.1).trans
      (congrArg (List.cons d) (ih ok.2))

theorem correctionAt (ok : Matches v h pre) (ne : d ≠ v (consume h pre)) (ds : List Nat) :
    window v h (pre ++ d :: ds) = pre ++ [v (consume h pre)] :=
  (matchedTail ok (d :: ds)).trans
    (congrArg (fun xs => pre ++ xs) (mismatch (ds := ds) ne))

theorem bonusAt (ok : Matches v h pre) :
    window v h pre = pre ++ [v (consume h pre)] := by
  induction pre generalizing h with
  | nil => rfl
  | cons d rest ih =>
    exact (accepted (ds := rest) ok.1).trans (congrArg (List.cons d) (ih ok.2))

theorem atBoundary (ok : Matches v h pre) (last : Boundary v (consume h pre) tail) :
    window v h (pre ++ tail) = pre ++ [v (consume h pre)] := by
  cases tail with
  | nil => exact matchedTail ok []
  | cons d ds => exact correctionAt ok last ds

theorem consumeLast (h : History) (pre : List Nat) (x : Nat) :
    consume h (pre ++ [x]) = x :: consume h pre := by
  induction pre generalizing h with
  | nil => rfl
  | cons d rest ih => exact ih (d :: h)

theorem consumeLength (h : History) (pre : List Nat) :
    (consume h pre).length = h.length + pre.length := by
  induction pre generalizing h with
  | nil => rfl
  | cons d rest ih => exact (ih (d :: h)).trans (Nat.succ_add h.length rest.length)

theorem lengthLast (pre : List Nat) (x : Nat) :
    (pre ++ [x]).length = pre.length + 1 := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

-- L = length (x :: cache), r = length pre. Before truncation, exactly
-- r+1 outputs are proposed for release and L-1 + (r+1) = L+r inputs have
-- been consumed. The correction/bonus remains outside this logical KV.
theorem pending {x : Nat} {cache : History} (ok : Matches v (x :: cache) pre)
    (last : Boundary v (consume (x :: cache) pre) tail) :
    let state := consume (x :: cache) pre
    let tokens := window v (x :: cache) (pre ++ tail)
    tokens = pre ++ [v state] ∧
    tokens.length = pre.length + 1 ∧
    consume (x :: cache) tokens = v state :: state ∧
    state.length = cache.length + (pre.length + 1) ∧
    cache.length + (pre.length + 1) = (x :: cache).length + pre.length := by
  have cut := atBoundary ok last
  have len := Nat.succ_add cache.length pre.length
  exact ⟨cut, (congrArg List.length cut).trans (lengthLast _ _),
    (congrArg (consume (x :: cache)) cut).trans (consumeLast _ _ _),
    (consumeLength _ _).trans len, len.symm⟩

-- The row certificates below refer only to the agreed reference path.
-- They include every published correction or bonus, even with no drafts.
def Agrees (r v : Predictor) : History → Nat → Prop
  | _, 0 => True
  | h, n + 1 => v h = r h ∧ Agrees r v (r h :: h) n

def afterRows (r : Predictor) : History → Nat → History
  | h, 0 => h
  | h, n + 1 => afterRows r (r h :: h) n

theorem rowAgreement {n : Nat}
    (rows : ∀ i, i < n → v (afterRows r h i) = r (afterRows r h i)) :
    Agrees r v h n := by
  induction n generalizing h with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨rows 0 (Nat.zero_lt_succ n),
      ih (h := r h :: h) (fun i lt => rows (i + 1) (Nat.succ_lt_succ lt))⟩

theorem agreementIff (r v : Predictor) (h : History) (n : Nat) :
    Agrees r v h n ↔ greedy v h n = greedy r h n := by
  induction n generalizing h with
  | zero => exact ⟨fun _ => rfl, fun _ => True.intro⟩
  | succ n ih =>
    constructor
    · intro a
      change v h :: greedy v (v h :: h) n = r h :: greedy r (r h :: h) n
      rw [a.1]
      exact congrArg (List.cons (r h)) ((ih _).mp a.2)
    · intro e
      have pair := List.cons.inj e
      have rest := pair.2
      rw [pair.1] at rest
      exact ⟨pair.1, (ih _).mpr rest⟩

theorem windowGreedy (v : Predictor) (h : History) (ds : List Nat) :
    window v h ds = greedy v h (window v h ds).length := by
  induction ds generalizing h with
  | nil => rfl
  | cons d ds ih =>
    cases decEq d (v h) with
    | isFalse ne => rw [mismatch ne]; rfl
    | isTrue eq =>
      subst d
      rw [accepted (d := v h) (v := v) (h := h) rfl]
      exact congrArg (List.cons (v h)) (ih (v h :: h))

inductive Prefix : List Nat → List Nat → Prop where
  | empty (xs : List Nat) : Prefix [] xs
  | cons {x : Nat} {xs ys : List Nat} : Prefix xs ys → Prefix (x :: xs) (x :: ys)

theorem greedyPrefix {xs ys : List Nat} (p : Prefix xs ys)
    (eq : ys = greedy v h ys.length) : xs = greedy v h xs.length := by
  induction p generalizing h with
  | empty => rfl
  | @cons x xs ys _ ih =>
    have pair := List.cons.inj eq
    exact (congrArg (fun y => y :: xs) pair.1).trans
      (congrArg (List.cons (v h)) (ih (h := v h :: h) pair.2))

theorem certifiedPrefix (p : Prefix out (window v h ds)) :
    Agrees r v h out.length ↔ out = greedy r h out.length := by
  have trace := greedyPrefix p (windowGreedy v h ds)
  exact ⟨fun a => trace.trans ((agreementIff r v h _).mp a),
         fun e => (agreementIff r v h _).mpr (trace.symm.trans e)⟩

-- The cap counts emitted tokens and includes the first stop token.
def publish (stop : Nat → Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, d :: ds => d :: (if stop d then [] else publish stop n ds)

theorem publishedPrefix (stop : Nat → Bool) (cap : Nat) (ds : List Nat) :
    Prefix (publish stop cap ds) ds := by
  induction cap generalizing ds with
  | zero => exact .empty _
  | succ n ih =>
    cases ds with
    | nil => exact .empty _
    | cons d ds =>
      apply Prefix.cons
      change Prefix (if stop d then [] else publish stop n ds) ds
      cases stop d with
      | false => exact ih ds
      | true => exact .empty _

def emit (v : Predictor) (h : History) (ds : List Nat) (stop : Nat → Bool) (cap : Nat) :=
  publish stop cap (window v h ds)

theorem certifiedEmission (stop : Nat → Bool) (cap : Nat) :
    Agrees r v h (emit v h ds stop cap).length ↔
      emit v h ds stop cap = greedy r h (emit v h ds stop cap).length :=
  certifiedPrefix (publishedPrefix stop cap _)

-- A schedule may change the verifier and the proposal. Carry a separately
-- established lower bound (for example a disjoint-interval witness) and
-- an attaining schedule. Only members of the same certified family count.
theorem scheduleTransfer {Plan : Type} (eligible : Plan → Prop) (cost : Plan → Nat)
    (verify : Plan → Predictor) (draft : Plan → List Nat)
    (r : Predictor) (h : History) (stop : Nat → Bool) (cap bound : Nat) (chosen : Plan)
    (pick : eligible chosen) (budget : cost chosen ≤ bound)
    (lower : ∀ b, eligible b → bound ≤ cost b)
    (rows : ∀ b, eligible b → ∀ i, i < (emit (verify b) h (draft b) stop cap).length →
      verify b (afterRows r h i) = r (afterRows r h i)) :
    let tokens := emit (verify chosen) h (draft chosen) stop cap
    tokens = greedy r h tokens.length ∧ cost chosen = bound ∧
      ∀ b, eligible b → cost chosen ≤ cost b :=
  ⟨(certifiedEmission stop cap).mp (rowAgreement (rows chosen pick)),
   Nat.le_antisymm budget (lower chosen pick),
   fun b hb => Nat.le_trans budget (lower b hb)⟩

def Causal (row : History → List Nat → Nat) : Prop :=
  ∀ h future other, row h future = row h other

def liftRow (v : Predictor) (h : History) (_future : List Nat) := v h

theorem ignoresFuture (v : Predictor) : Causal (liftRow v) := fun _ _ _ => rfl

-- The first draft agrees. Both rows ignore the future. A wrong second
-- row still changes the all-match bonus and the first mismatch correction.
theorem causalCounterexample :
    let ref : Predictor := fun _ => 0
    let bad : Predictor := fun h => h.length
    Causal (liftRow ref) ∧ Causal (liftRow bad) ∧ Agrees ref bad [] 1 ∧
      window bad [] [0] = [0, 1] ∧ window bad [] [0, 2] = [0, 1] ∧
      window bad [] [0] ≠ greedy ref [] 2 ∧ window bad [] [0, 2] ≠ greedy ref [] 2 := by
  have diff : [0, 1] ≠ [0, 0] := fun e => Nat.noConfusion (List.cons.inj (List.cons.inj e).2).1
  exact ⟨ignoresFuture _, ignoresFuture _, ⟨rfl, True.intro⟩, rfl, rfl, diff, diff⟩

end SpeculativePrefix

#print axioms SpeculativePrefix.mismatch
#print axioms SpeculativePrefix.accepted
#print axioms SpeculativePrefix.splitDraft
#print axioms SpeculativePrefix.matchedTail
#print axioms SpeculativePrefix.correctionAt
#print axioms SpeculativePrefix.bonusAt
#print axioms SpeculativePrefix.atBoundary
#print axioms SpeculativePrefix.consumeLast
#print axioms SpeculativePrefix.consumeLength
#print axioms SpeculativePrefix.lengthLast
#print axioms SpeculativePrefix.pending
#print axioms SpeculativePrefix.rowAgreement
#print axioms SpeculativePrefix.agreementIff
#print axioms SpeculativePrefix.windowGreedy
#print axioms SpeculativePrefix.greedyPrefix
#print axioms SpeculativePrefix.certifiedPrefix
#print axioms SpeculativePrefix.publishedPrefix
#print axioms SpeculativePrefix.certifiedEmission
#print axioms SpeculativePrefix.scheduleTransfer
#print axioms SpeculativePrefix.ignoresFuture
#print axioms SpeculativePrefix.causalCounterexample
