import PhotonRecGenPeano

/-!
Constructive order lemmas for the finite-prefix development.

The imported foundation defines `add`, `mul`, and `Le` by recursion from
`Nat.zero` and `Nat.succ`.  Every proof below is an induction, a constructor
case split, or explicit equality substitution.  This is a development in
Lean's inductive dependent type theory, not a claim to be a formal reduction
to first-order Peano arithmetic.
-/

namespace PhotonPrefixVM.Arithmetic

open Nat (zero succ)
open PhotonRecGenPeano

def Lt (a b : Nat) : Prop := Le (succ a) b

theorem leAntisymm {a b : Nat} (hab : Le a b) (hba : Le b a) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact False.elim hba
  | succ a ih =>
    cases b with
    | zero => exact False.elim hab
    | succ b => exact congrArg succ (ih hab hba)

#print axioms leAntisymm

theorem notSuccLeSelf (n : Nat) : Le (succ n) n → False := by
  induction n with
  | zero => exact fun h => h
  | succ n ih => exact ih

#print axioms notSuccLeSelf

theorem ltNotLe {a b : Nat} (hab : Lt a b) (hba : Le b a) : False :=
  notSuccLeSelf a (leTrans hab hba)

#print axioms ltNotLe

theorem ltToLe {a b : Nat} (hab : Lt a b) : Le a b :=
  leTrans (leSucc a) hab

#print axioms ltToLe

theorem ltLeTrans {a b c : Nat} (hab : Lt a b) (hbc : Le b c) : Lt a c :=
  leTrans hab hbc

#print axioms ltLeTrans

theorem leLtTrans {a b c : Nat} (hab : Le a b) (hbc : Lt b c) : Lt a c :=
  leTrans (show Le (succ a) (succ b) from hab) hbc

#print axioms leLtTrans

theorem leSuccCases {a b : Nat} (h : Le a (succ b)) :
    Le a b ∨ a = succ b := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact Or.inl True.intro
    | succ a =>
      cases a with
      | zero => exact Or.inr rfl
      | succ a => exact False.elim h
  | succ b ih =>
    cases a with
    | zero => exact Or.inl True.intro
    | succ a =>
      cases ih (a := a) h with
      | inl hle => exact Or.inl hle
      | inr heq => exact Or.inr (congrArg succ heq)

#print axioms leSuccCases

theorem ltSuccCases {i t : Nat} (h : Lt i (succ t)) :
    Lt i t ∨ i = t := by
  cases leSuccCases (a := succ i) (b := t) h with
  | inl hlt => exact Or.inl hlt
  | inr heq => exact Or.inr (Nat.succ.inj heq)

#print axioms ltSuccCases

theorem addCancelRight {a b c : Nat} (h : Le (add a c) (add b c)) : Le a b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih h

#print axioms addCancelRight

theorem mulMonoRight (g : Nat) {a b : Nat} (h : Le a b) :
    Le (mul g a) (mul g b) := by
  induction g with
  | zero => exact leRefl zero
  | succ g ih => exact addMono ih h

#print axioms mulMonoRight

theorem mulTwo (b : Nat) : mul (succ (succ zero)) b = add b b := by
  change add (add zero b) b = add b b
  rw [zeroAdd]

#print axioms mulTwo

end PhotonPrefixVM.Arithmetic
