import PhotonRecGenPeano
import PhotonCausalMixing
import PhotonCausalReach
import PhotonPolicyArithmetic
import PhotonPrefixArithmetic
import PhotonRecGenGains
import PhotonRecGenMargin
import PhotonRecGenSchedule
import PhotonLengthTransport
import PhotonNullBoundary
import PhotonPrefixVM
import PhotonRecGenRobust
import PhotonPrefixExamples
import PhotonPrefixResetExample
import PhotonRecGenPolicy
import PhotonRecGenTrace
import PhotonIntervalPiercing
import PhotonPolicyBridge
import PhotonGeometricPolicy
import PhotonPolicyBridgeExample
import PhotonMetricPiercing
#print axioms PhotonRecGenPeano.leRefl
#print axioms PhotonRecGenPeano.leTrans
#print axioms PhotonRecGenPeano.leSucc
#print axioms PhotonRecGenPeano.zeroAdd
#print axioms PhotonRecGenPeano.succAdd
#print axioms PhotonRecGenPeano.addComm
#print axioms PhotonRecGenPeano.addAssoc
#print axioms PhotonRecGenPeano.addRight
#print axioms PhotonRecGenPeano.addMono
#print axioms PhotonRecGenPeano.mulMono
#print axioms PhotonRecGenPeano.window
#print axioms PhotonRecGenPeano.stateBound
#print axioms PhotonRecGenPeano.exactRefresh
#print axioms PhotonCausalMixing.splitLast
#print axioms PhotonCausalMixing.noRemainder
#print axioms PhotonCausalMixing.zeroTotal
#print axioms PhotonCausalMixing.zeroTerms
#print axioms PhotonCausalMixing.causalIdentity
#print axioms PhotonCausalReach.leAntisymm
#print axioms PhotonCausalReach.leCases
#print axioms PhotonCausalReach.leOffset
#print axioms PhotonCausalReach.chainIff
#print axioms PhotonPolicyBridge.Arithmetic.addMiddleSwap
#print axioms PhotonPolicyBridge.Arithmetic.mulZeroRight
#print axioms PhotonPolicyBridge.Arithmetic.mulSuccRight
#print axioms PhotonPolicyBridge.Arithmetic.mulComm
#print axioms PhotonPrefixVM.Arithmetic.leAntisymm
#print axioms PhotonPrefixVM.Arithmetic.notSuccLeSelf
#print axioms PhotonPrefixVM.Arithmetic.ltNotLe
#print axioms PhotonPrefixVM.Arithmetic.ltToLe
#print axioms PhotonPrefixVM.Arithmetic.ltLeTrans
#print axioms PhotonPrefixVM.Arithmetic.leLtTrans
#print axioms PhotonPrefixVM.Arithmetic.leSuccCases
#print axioms PhotonPrefixVM.Arithmetic.ltSuccCases
#print axioms PhotonPrefixVM.Arithmetic.addCancelRight
#print axioms PhotonPrefixVM.Arithmetic.mulMonoRight
#print axioms PhotonPrefixVM.Arithmetic.mulTwo
#print axioms PhotonRecGenGains.scaleMono
#print axioms PhotonRecGenGains.envelopeBound
#print axioms PhotonRecGenGains.mulOne
#print axioms PhotonRecGenGains.addMul
#print axioms PhotonRecGenGains.mulAssoc
#print axioms PhotonRecGenGains.fixedPointBound
#print axioms PhotonRecGenMargin.cancelRight
#print axioms PhotonRecGenMargin.pairwise
#print axioms PhotonRecGenMargin.windowWinner
#print axioms PhotonRecGenMargin.strictIrrefl
#print axioms PhotonRecGenMargin.thresholdTie
#print axioms PhotonRecGenSchedule.noSuccessor
#print axioms PhotonRecGenSchedule.strictOfNe
#print axioms PhotonRecGenSchedule.greedyFeasible
#print axioms PhotonRecGenSchedule.radiusFloor
#print axioms PhotonRecGenSchedule.stepDominance
#print axioms PhotonRecGenSchedule.prefixDominance
#print axioms PhotonRecGenSchedule.greedyOptimal
#print axioms PhotonRecGenSchedule.minimumResets
#print axioms PhotonLengthTransport.addMul
#print axioms PhotonLengthTransport.mulAssoc
#print axioms PhotonLengthTransport.sumBound
#print axioms PhotonLengthTransport.scaledBound
#print axioms PhotonLengthTransport.leOfNotGt
#print axioms PhotonLengthTransport.noSuccessor
#print axioms PhotonLengthTransport.transportBound
#print axioms PhotonLengthTransport.triangleBound
#print axioms PhotonNullBoundary.sourceEdge
#print axioms PhotonNullBoundary.routedChain
#print axioms PhotonNullBoundary.boundary
#print axioms PhotonNullBoundary.interior
#print axioms PhotonNullBoundary.unbounded
#print axioms PhotonPrefixVM.envelopeZero
#print axioms PhotonPrefixVM.envelopeOrdinary
#print axioms PhotonPrefixVM.envelopeReset
#print axioms PhotonPrefixVM.prefixZero
#print axioms PhotonPrefixVM.prefixExtend
#print axioms PhotonPrefixVM.prefixRestrict
#print axioms PhotonPrefixVM.strictPairwise
#print axioms PhotonPrefixVM.strictWinnerAt
#print axioms PhotonPrefixVM.selectionMatches
#print axioms PhotonPrefixVM.boundedTransition
#print axioms PhotonPrefixVM.finiteGreedyPath
#print axioms PhotonPrefixVM.terminalGuarantee
#print axioms PhotonPrefixVM.everyDecision
#print axioms PhotonRecGenRobust.lowerOrder
#print axioms PhotonRecGenRobust.lowerZero
#print axioms PhotonRecGenRobust.endpoints
#print axioms PhotonRecGenRobust.badPair
#print axioms PhotonRecGenRobust.pairIff
#print axioms PhotonRecGenRobust.aboveSpec
#print axioms PhotonRecGenRobust.checkPairIff
#print axioms PhotonRecGenRobust.robustIff
#print axioms PhotonRecGenRobust.indexCases
#print axioms PhotonRecGenRobust.scan
#print axioms PhotonRecGenRobust.rejectWitness
#print axioms PhotonRecGenRobust.checkIff
#print axioms PhotonPrefixVM.Examples.tieTimeZero
#print axioms PhotonPrefixVM.Examples.tieSatisfiesWeakAssumptions
#print axioms PhotonPrefixVM.Examples.tieBreaksFirstPrefix
#print axioms PhotonPrefixVM.Examples.strictThresholdSharpness
#print axioms PhotonPrefixVM.Examples.tieFailsStrictMargin
#print axioms PhotonPrefixVM.Examples.positiveEnvelope
#print axioms PhotonPrefixVM.Examples.positiveAssumptions
#print axioms PhotonPrefixVM.Examples.arbitraryErrorfulResetExample
#print axioms PhotonPrefixVM.ResetExample.mulOne
#print axioms PhotonPrefixVM.ResetExample.modelEnvelope
#print axioms PhotonPrefixVM.ResetExample.allAssumptions
#print axioms PhotonPrefixVM.ResetExample.arbitraryResetPath
#print axioms PhotonPrefixVM.ResetExample.initialErrorOne
#print axioms PhotonPrefixVM.ResetExample.restoredErrorOne
#print axioms PhotonPrefixVM.ResetExample.ordinaryErrorSuccessor
#print axioms PhotonRecGenPolicy.safeIff
#print axioms PhotonRecGenPolicy.insideMono
#print axioms PhotonRecGenPolicy.downward
#print axioms PhotonRecGenPolicy.monotone
#print axioms PhotonRecGenPolicy.scheduleLaws
#print axioms PhotonRecGenPolicy.feasibleIff
#print axioms PhotonRecGenPolicy.robustOptimal
#print axioms PhotonRecGenPolicy.prefixCases
#print axioms PhotonRecGenPolicy.cheaperWitness
#print axioms PhotonRecGenPolicy.identityUpdate
#print axioms PhotonRecGenPolicy.threeChecks
#print axioms PhotonRecGenPolicy.floorCounterexample
#print axioms PhotonRecGenTrace.search
#print axioms PhotonRecGenTrace.noFailureIff
#print axioms PhotonRecGenTrace.cornerAllowed
#print axioms PhotonRecGenTrace.pointwiseIff
#print axioms PhotonRecGenTrace.traceGapIff
#print axioms PhotonRecGenTrace.firstBadIff
#print axioms PhotonRecGenTrace.checkTraceIff
#print axioms PhotonRecGenTrace.firstRivalIff
#print axioms PhotonRecGenTrace.rejectTrace
#print axioms PhotonRecGenTrace.diagnoseIff
#print axioms PhotonIntervalPiercing.restoredStart
#print axioms PhotonIntervalPiercing.restoredStep
#print axioms PhotonIntervalPiercing.propagate
#print axioms PhotonIntervalPiercing.restoredFloor
#print axioms PhotonIntervalPiercing.laterSmaller
#print axioms PhotonIntervalPiercing.successfulLater
#print axioms PhotonIntervalPiercing.successfulNow
#print axioms PhotonIntervalPiercing.leftLeast
#print axioms PhotonIntervalPiercing.successfulIff
#print axioms PhotonIntervalPiercing.keep
#print axioms PhotonIntervalPiercing.reset
#print axioms PhotonIntervalPiercing.arrivalStep
#print axioms PhotonIntervalPiercing.arrivalSubstep
#print axioms PhotonIntervalPiercing.arrivalBelowBaseline
#print axioms PhotonIntervalPiercing.arrivalBelowRestored
#print axioms PhotonIntervalPiercing.arrivalSource
#print axioms PhotonIntervalPiercing.arrivalPassIff
#print axioms PhotonIntervalPiercing.feasibleIffPierces
#print axioms PhotonIntervalPiercing.greedyRightEndpoint
#print axioms PhotonIntervalPiercing.certifiedIffPierces
#print axioms PhotonPolicyBridge.preRadiusStep
#print axioms PhotonPolicyBridge.decisionOrdinary
#print axioms PhotonPolicyBridge.decisionRestored
#print axioms PhotonPolicyBridge.prefixMeaning
#print axioms PhotonPolicyBridge.envelopeMatchesRadius
#print axioms PhotonPolicyBridge.scoreBudgetMatches
#print axioms PhotonPolicyBridge.marginFromCertification
#print axioms PhotonPolicyBridge.certifiedPrefixAssumptions
#print axioms PhotonPolicyBridge.certifiedFinitePath
#print axioms PhotonPolicyBridge.feasibleFinitePath
#print axioms PhotonPolicyBridge.greedyRealizesOptimalPath
#print axioms PhotonPolicyBridge.greedyPathOfChecks
#print axioms PhotonPolicyBridge.everyActualDecision
#print axioms PhotonGeometricPolicy.squareStep
#print axioms PhotonGeometricPolicy.squareReflectsOrder
#print axioms PhotonGeometricPolicy.metricBound
#print axioms PhotonGeometricPolicy.scoreBound
#print axioms PhotonGeometricPolicy.stepBound
#print axioms PhotonGeometricPolicy.sampledCoupling
#print axioms PhotonPolicyBridge.Example.preRadiusTwo
#print axioms PhotonPolicyBridge.Example.resetEveryDecision
#print axioms PhotonPolicyBridge.Example.decisionRadiusOne
#print axioms PhotonPolicyBridge.Example.safeResets
#print axioms PhotonPolicyBridge.Example.floorStep
#print axioms PhotonPolicyBridge.Example.coupling
#print axioms PhotonPolicyBridge.Example.resetCount
#print axioms PhotonPolicyBridge.Example.twoDecisionPhase
#print axioms PhotonPolicyBridge.Example.twoDecisionsCertifiedAndOptimal
#print axioms PhotonGeometricPolicy.metricPathAndPiercing
