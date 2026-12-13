import PhotonGeometricPolicy
import PhotonIntervalPiercing

/-!
Composition with the semantic reset-count theorem. The competing objects
are the reset bits picked on the schedule's own trajectory of radii.
Their score certification is derived from hitting all required intervals.
-/
namespace PhotonGeometricPolicy
open Nat (zero succ)
open PhotonRecGenPeano
open PhotonPolicyBridge
open PhotonRecGenPolicy (Problem model policy Certified SafeResets FloorStep)
open PhotonRecGenSchedule (Policy run Dominates)
open PhotonIntervalPiercing (Pierces certifiedIffPierces)

theorem metricPathAndPiercing {x : Problem} {r T : Nat} {a : Trajectory}
    (safe : SafeResets x) (floor : FloorStep x) (start : Le (x.η zero) r)
    (data : SampledRun x (policy x) r T a) :
    (∀ p : Policy, Certified x p r T ↔ Pierces (model x) p r T) ∧
    Pierces (model x) (policy x) r T ∧
    (∀ n, Le n T → CommonPast a n ∧ Le (a.error n) (decisionRadius x (policy x) r n)) ∧
    (∀ p : Policy, Pierces (model x) p r T → ∀ n, Le n T →
      Dominates (run (model x) (policy x) r n) (run (model x) p r n)) := by
  have eqv := fun p => certifiedIffPierces safe floor start p T
  have h := greedyRealizesOptimalPath x r T a safe floor start (sampledCoupling data)
  exact ⟨eqv, (eqv (policy x)).mp h.1, h.2.1, fun p hits => h.2.2 p ((eqv p).mpr hits)⟩

#print axioms metricPathAndPiercing
end PhotonGeometricPolicy
