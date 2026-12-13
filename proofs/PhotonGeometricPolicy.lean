import PhotonLengthTransport
import PhotonPolicyBridge

/-!
A finite arithmetic interface to differential length comparison.
The only metric inputs are squared-speed sandwiches at rational scales,
a one-sided length approximation, a strict lower cut and comparisons
between the end points. The real analysis that supplies them is external.
No integral or manifold is postulated as a Lean axiom.
-/
namespace PhotonGeometricPolicy
open Nat (zero succ)
open PhotonRecGenPeano
open PhotonPrefixVM.Arithmetic (Lt mulMonoRight)
open PhotonLengthTransport (two sum Transport transportBound leOfNotGt noSuccessor)
open PhotonPolicyBridge
open PhotonRecGenPolicy (Problem policy)
open PhotonRecGenSchedule (Policy)

theorem squareStep (a : Nat) : Le (succ (mul a a)) (mul (succ a) (succ a)) := by
  change Le (mul a a) (add (mul a (succ a)) a)
  exact addMono (mulMonoRight a (leSucc a)) (show Le zero a from True.intro)

theorem squareReflectsOrder {a b : Nat} (h : Le (mul a a) (mul b b)) : Le a b := by
  apply leOfNotGt
  intro hs
  have z := leTrans (mulMono (succ b) hs) (mulMonoRight a hs)
  exact noSuccessor _ (leTrans (squareStep b) (leTrans z h))

/-- a and b are directed ticks for the source and image speeds.
The quadratic comparison can be obtained from a bound on the pullback
metric together with directed enclosures of both squared speeds.
No uniform, policy-independent choice of curves is required here. -/
structure MetricSamples (E J L : Nat) where
  n : Nat → Nat
  a : Nat → Nat → Nat
  b : Nat → Nat → Nat
  metric : ∀ m i, Le (succ i) (n m) →
    Le (mul (b m i) (b m i)) (mul (mul (a m i) L) (mul (a m i) L))
  upper : ∀ m, Le (sum (a m) (n m)) (mul (n m) (add (mul m E) two))
  lower : ∀ k, Le (succ k) J → ∀ c, ∃ m,
    Le (succ (mul (n m) (add (mul m k) c))) (sum (b m) (n m))

def asTransport {E J L : Nat} (s : MetricSamples E J L) : Transport E J L :=
  ⟨s.n, s.a, s.b, fun m i hi => squareReflectsOrder (s.metric m i hi), s.upper, s.lower⟩

theorem metricBound {E J L : Nat} (s : MetricSamples E J L) : Le J (mul E L) :=
  transportBound (asTransport s)

/-- A one-sided comparison to the image endpoint. Each witness may
use a different family of partitions. -/
def Deviation (u v E G : Nat) : Prop :=
  ∃ J, Le u (add v J) ∧ Nonempty (MetricSamples E J G)

theorem scoreBound {u v E G : Nat} (h : Deviation u v E G) :
    Le u (add v (mul E G)) := by
  obtain ⟨J, comp, ⟨s⟩⟩ := h
  exact leTrans comp (addMono (leRefl v) (metricBound s))

/-- F transports the state pair. The bottleneck-to-state map is
evaluated at the same approximate state in both arms. The remaining
comparison is the triangle inequality in upper ticks. -/
def Step (E Pre L residual : Nat) : Prop :=
  ∃ J H d B, Nonempty (MetricSamples E J L) ∧ Nonempty (MetricSamples d H B) ∧
    Le Pre (add J H) ∧ Le (mul d B) residual

theorem stepBound {E Pre L residual : Nat} (h : Step E Pre L residual) :
    Le Pre (add (mul E L) residual) := by
  obtain ⟨J, H, d, B, ⟨s⟩, ⟨r⟩, tri, cap⟩ := h
  exact leTrans (PhotonLengthTransport.triangleBound (asTransport s) (asTransport r) tri)
    (addMono (leRefl _) cap)

structure SampledRun (x : Problem) (q : Policy) (r0 T : Nat) (a : Trajectory) : Prop where
  initial : Le (a.error zero) (decisionRadius x q r0 zero)
  referenceMember : ∀ t, Lt t T → CommonPast a t →
    a.candidates t (a.reference t)
  approximateMember : ∀ t, Lt t T → CommonPast a t →
    a.candidates t (a.approximate t)
  argmax : ∀ t, Lt t T → CommonPast a t →
    ∀ j, a.candidates t j →
      Le (a.approxScore t j) (a.approxScore t (a.approximate t))
  winnerCalibration : ∀ t, Lt t T → CommonPast a t →
    a.score t (a.reference t) = x.u t
  rivalCoverage : ∀ t, Lt t T → CommonPast a t →
    ∀ j, a.candidates t j → j ≠ a.reference t →
      ∃ k, Lt k (x.n t) ∧ a.score t j = x.v t k
  winnerSample : ∀ t, Lt t T → CommonPast a t →
    Deviation (a.score t (a.reference t)) (a.approxScore t (a.reference t)) (a.error t) (x.g t)
  rivalSample : ∀ t, Lt t T → CommonPast a t →
    ∀ j, a.candidates t j → j ≠ a.reference t →
      Deviation (a.approxScore t j) (a.score t j) (a.error t) (x.g t)
  transition : ∀ t, Lt t T → CommonPast a (succ t) →
    Step (a.error t) (a.arrivalError (succ t)) (x.L t) (x.δ t)
  noResetResidual : ∀ t, Lt t T → CommonPast a (succ t) →
    resetAt x q r0 (succ t) = false →
      Le (a.error (succ t)) (a.arrivalError (succ t))
  restorationResidual : ∀ t, Lt t T → CommonPast a (succ t) →
    resetAt x q r0 (succ t) = true →
      Le (a.error (succ t)) (x.η (succ t))

theorem sampledCoupling {x : Problem} {q : Policy} {r0 T : Nat} {a : Trajectory}
    (h : SampledRun x q r0 T a) : Coupling x q r0 T a :=
  ⟨h.initial, h.referenceMember, h.approximateMember, h.argmax,
   h.winnerCalibration, h.rivalCoverage,
   fun t ht hp => scoreBound (h.winnerSample t ht hp),
   fun t ht hp j hj ne => scoreBound (h.rivalSample t ht hp j hj ne),
   fun t ht hp => stepBound (h.transition t ht hp),
   h.noResetResidual, h.restorationResidual⟩

#print axioms squareStep
#print axioms squareReflectsOrder
#print axioms metricBound
#print axioms scoreBound
#print axioms stepBound
#print axioms sampledCoupling
end PhotonGeometricPolicy
