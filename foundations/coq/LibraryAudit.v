From Coq Require Import Reals.Rdefinitions Reals.Raxioms Reals.RIneq
  Lists.List Logic.Classical_Prop.
Require Import RealIntervalCover.

Check completeness.
Check RealCover.finite_subcover.
Check RealCover.open_interval_subcover.

Print Assumptions R.
Print Assumptions Rlt.
Print Assumptions Rtotal_order.
Print Assumptions completeness.
Print Assumptions Classical_Prop.NNPP.

Print Assumptions RealCover.between.
Print Assumptions RealCover.singleton.
Print Assumptions RealCover.extend.
Print Assumptions RealCover.finite_subcover_nn.
Print Assumptions RealCover.finite_subcover.
Print Assumptions RealCover.open_interval_subcover.
