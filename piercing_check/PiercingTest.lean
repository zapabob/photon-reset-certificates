import PhotonIntervalPiercing

/- Post hoc execution harness. Feasible and Pierces are propositions.
We emit their finite, decision-wise Boolean conditions using the actual
functions from the imported proofs. The oracle checks the individual bits. -/
namespace PiercingTest

open PhotonRecGenPolicy PhotonRecGenSchedule PhotonIntervalPiercing

def digits (base length code : Nat) : Array Nat :=
  ((List.range length).map fun i => code / base ^ (length - 1 - i) % base).toArray

def flag (x : Bool) : String := if x then "1" else "0"
def vector (xs : Array Nat) : String := String.join (xs.toList.map toString)

structure Input where
  start : Nat
  floors : Array Nat
  thresholds : Array Nat
  gains : Array Nat
  inc : Array Nat

def legal (a : Input) : Bool := Id.run do
  if a.start < a.floors[0]! then return false
  for t in [:3] do
    if a.floors[t]! > a.thresholds[t]! then return false
    if a.floors[t+1]! > a.gains[t]! * a.floors[t]! + a.inc[t]! then return false
  return true

-- Extend after the horizon by a constant floor, an empty rival list
-- and the identity update.
def dataFor (a : Input) : Problem where
  u t := 2 * a.thresholds[t]?.getD 0 + 1
  v _ _ := 0
  n t := if t < 3 then 1 else 0
  g _ := 1
  L t := a.gains[t]?.getD 1
  δ t := a.inc[t]?.getD 0
  η t := a.floors[t]?.getD a.floors.back!

structure RangeInfo where
  first : Nat
  required : Bool
  deriving Inhabited

def describe (m : Model) (r t : Nat) : RangeInfo × String := Id.run do
  let base := baseline m r t
  let need := !(m.safe t base)
  let lo := left m t
  let mut radii := ""
  let mut successes := ""
  for s in [:(t+1)] do
    radii := radii ++ toString (restored m s t)
    successes := successes ++ flag (!(miss m t s))
  return (⟨lo, need⟩, s!"{base}{flag need}{lo}/{radii}/{successes}")

def observe (m : Model) (r : Nat) (ranges : Array RangeInfo) (p : Policy) : String := Id.run do
  let mut actions := ""
  let mut arrivals := ""
  let mut chosenRadii := ""
  let mut pass := ""
  let mut prior := ""
  let mut hitTest := ""
  let mut last : Option Nat := none
  for t in [:3] do
    let pick := bit m p r t
    let ready := match last with
      | none => false
      | some s => !(PhotonRecGenRobust.above ranges[t]!.first s)
    let a := arrival m p r t
    let z := used m p r t
    actions := actions ++ flag pick
    arrivals := arrivals ++ toString a
    chosenRadii := chosenRadii ++ toString z
    pass := pass ++ flag (m.safe t z)
    prior := prior ++ flag ready
    hitTest := hitTest ++ flag (!ranges[t]!.required || ready || pick)
    if pick then last := some t
  return s!"{actions}/{arrivals}/{chosenRadii}/{pass}/{prior}/{hitTest}"

def words : Array Policy := Id.run do
  let mut ps := #[]
  for k in [:8] do
    let code := digits 2 3 k
    ps := ps.push (fun t _ => code[t]?.getD 0 == 1)
  return ps

def emit (tag : String) (a : Input) : IO Unit := do
  let x := dataFor a
  let m := model x
  let mut row := s!"{tag} {a.start}{vector a.floors}{vector a.thresholds}{vector a.gains}{vector a.inc}"
  let mut ranges := #[]
  for t in [:3] do
    let (interval, info) := describe m a.start t
    ranges := ranges.push interval
    row := row ++ " " ++ info
  row := row ++ " " ++ observe m a.start ranges (policy x)
  for p in words do
    row := row ++ " " ++ observe m a.start ranges p
  IO.println row

def allRows : IO Unit := do
  for r in [:4] do
    for i in [:16] do
      let f := digits 2 4 i
      for j in [:27] do
        let t := digits 3 3 j
        for k in [:8] do
          let g := digits 2 3 k
          for d in [:8] do
            let a := Input.mk r f t g (digits 2 3 d)
            if legal a then emit "S" a
  emit "C" ⟨3, #[0,2,0,0], #[3,2,0], #[1,1,1], #[0,0,0]⟩

end PiercingTest

def main : IO Unit := PiercingTest.allRows
