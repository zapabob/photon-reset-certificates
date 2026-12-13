import PhotonRecGenPolicy
import PhotonRecGenTrace

/- Executable test driver. No proof definitions are copied into this file. -/
namespace Crosscheck

open PhotonRecGenRobust PhotonRecGenSchedule PhotonRecGenTrace PhotonRecGenPolicy

def csv (a : Array Nat) : String := String.intercalate "," (a.toList.map toString)
def group (a : Array String) : String :=
  if a.isEmpty then "-" else String.intercalate ";" a.toList

def digits (base length code : Nat) : Array Nat :=
  ((List.range length).map fun i => code / base ^ (length - 1 - i) % base).toArray

structure Row where
  scores : Array Nat
  err : Nat
  deriving Inhabited

def alphabet (levels errors : Nat) : Array Row := Id.run do
  let mut out := #[]
  for n in [:3] do
    for k in [:(levels ^ (n + 1))] do
      let scores := digits levels (n + 1) k
      for e in [:errors] do
        out := out.push (Row.mk scores e)
  return out

def key (row : Row) := csv (row.scores.push row.err)

def reference (a : Array Row) : Reference where
  u t := a[t]!.scores[0]!
  v t j := a[t]!.scores[j + 1]!
  n t := a[t]!.scores.size - 1
  err t := a[t]!.err

def corner (r : Reference) (t : Nat) : String :=
  csv ((worstWinner r t :: (List.range (r.n t)).map (worstRival r t)).toArray)

def emitRow (a : Row) : IO Unit := do
  let r := reference #[a]
  let ok := check (r.u 0) (r.v 0) (r.n 0) (r.err 0)
  let j := match firstRival r 0 with
    | none => "-"
    | some k => toString k
  IO.println s!"B {key a} {ok} {j} {corner r 0}"

def emitTrace (a : Array Row) : IO Unit := do
  let r := reference a
  let ok := checkTrace r a.size
  let diag := match diagnose r a.size with
    | none => "-"
    | some (t, j) => s!"{t},{j}"
  let corners := group (((List.range a.size).map (corner r)).toArray)
  IO.println s!"T {group (a.map key)} {ok} {diag} {corners}"

structure Input where
  start : Nat
  floors : Array Nat
  limits : Array Nat
  gains : Array Nat
  increments : Array Nat

def legal (a : Input) : Bool := Id.run do
  if a.start < a.floors[0]! then return false
  for t in [:a.limits.size] do
    if a.floors[t]! > a.limits[t]! then return false
    if a.floors[t+1]! > a.gains[t]! * a.floors[t]! + a.increments[t]! then
      return false
  return true

-- After the horizon, use the last floor, a safe threshold and the identity.
def problem (a : Input) : Problem where
  u t := 2 * a.limits[t]?.getD a.floors.back! + 1
  v _ _ := 0
  n _ := 1
  g _ := 1
  L t := a.gains[t]?.getD 1
  δ t := a.increments[t]?.getD 0
  η t := a.floors[t]?.getD a.floors.back!

def emitSchedule (kind : String) (a : Input) : IO Unit := do
  let x := problem a
  let mut states := #[]
  for t in [:(a.limits.size+1)] do
    let s := run (model x) (policy x) a.start t
    states := states.push s!"{s.count},{s.radius}"
  let label := group #[toString a.start, csv a.floors, csv a.limits, csv a.gains, csv a.increments]
  IO.println s!"{kind} {label} {group states}"

def emitAll : IO Unit := do
  for row in alphabet 5 3 do emitRow row
  let rows := alphabet 4 2
  emitTrace #[]
  for a in rows do emitTrace #[a]
  for a in rows do
    for b in rows do emitTrace #[a,b]
  for r in [:4] do
    for f in [:16] do
      let floors := digits 2 4 f
      for h in [:27] do
        let limits := digits 3 3 h
        for m in [:8] do
          let gains := digits 2 3 m
          for d in [:8] do
            let a := Input.mk r floors limits gains (digits 2 3 d)
            if legal a then emitSchedule "S" a
  emitSchedule "C" ⟨3, #[0,2,0,0], #[3,2,0], #[1,1,1], #[0,0,0]⟩
  emitSchedule "C" ⟨1, #[0,0,0], #[1,0], #[1,1], #[0,0]⟩

end Crosscheck

def main : IO Unit := Crosscheck.emitAll
