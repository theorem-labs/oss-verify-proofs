(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNIKit ErrnoNID ErrnoNIA ErrnoNIQ ErrnoNIR ErrnoNIW
     ZArmsModelS.
Open Scope Z_scope.

 
Ltac lit := cbv [N.of_nat Pos.of_succ_nat Pos.succ] in *.

 
Ltac op_case sc :=
  lazymatch goal with
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 0%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_0 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_0 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 1%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_1 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_1 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 2%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_2 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_2 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 3%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_3 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_3 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 4%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_4 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_4 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 5%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_5 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_5 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 6%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_6 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_6 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 7%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_7 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_7 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 8%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_8 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_8 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 9%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_9 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_9 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 10%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_10 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_10 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 11%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_11 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_11 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 12%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_12 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_12 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 13%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_13 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_13 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 14%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_14 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_14 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 15%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_15 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_15 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 16%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_16 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_16 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 17%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_17 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_17 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 18%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_18 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_18 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 19%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_19 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_19 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 20%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_20 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_20 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 21%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_21 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_21 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 22%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_22 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_22 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 23%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_23 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_23 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 24%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_24 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_24 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 25%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_25 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_25 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 26%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_26 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_26 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 28%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_28 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_28 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 29%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_29 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_29 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 30%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_30 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_30 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 31%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_31 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_31 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 32%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_32 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_32 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 33%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_33 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_33 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 34%N) =>
      first [ exact (ErrnoNIA.ZSTEPS_errno_ok_34 sc) | exact (ErrnoNIA.ZSTEPS_errno_ok_34 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 35%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_35 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_35 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 36%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_36 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_36 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 37%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_37 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_37 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 38%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_38 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_38 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 39%N) =>
      first [ exact (ErrnoNIR.ZSTEPS_errno_ok_39 sc) | exact (ErrnoNIR.ZSTEPS_errno_ok_39 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 40%N) =>
      first [ exact (ErrnoNIR.ZSTEPS_errno_ok_40 sc) | exact (ErrnoNIR.ZSTEPS_errno_ok_40 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 41%N) =>
      first [ exact (ErrnoNIR.ZSTEPS_errno_ok_41 sc) | exact (ErrnoNIR.ZSTEPS_errno_ok_41 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 42%N) =>
      first [ exact (ErrnoNIR.ZSTEPS_errno_ok_42 sc) | exact (ErrnoNIR.ZSTEPS_errno_ok_42 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 43%N) =>
      first [ exact (ErrnoNIR.ZSTEPS_errno_ok_43 sc) | exact (ErrnoNIR.ZSTEPS_errno_ok_43 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 44%N) =>
      first [ exact (ErrnoNIW.ZSTEPS_errno_ok_44 sc) | exact (ErrnoNIW.ZSTEPS_errno_ok_44 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 45%N) =>
      first [ exact (ErrnoNIW.ZSTEPS_errno_ok_45 sc) | exact (ErrnoNIW.ZSTEPS_errno_ok_45 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 46%N) =>
      first [ exact (ErrnoNIW.ZSTEPS_errno_ok_46 sc) | exact (ErrnoNIW.ZSTEPS_errno_ok_46 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 47%N) =>
      first [ exact (ErrnoNIW.ZSTEPS_errno_ok_47 sc) | exact (ErrnoNIW.ZSTEPS_errno_ok_47 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 48%N) =>
      first [ exact (ErrnoNIW.ZSTEPS_errno_ok_48 sc) | exact (ErrnoNIW.ZSTEPS_errno_ok_48 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 49%N) =>
      first [ exact (ErrnoNIW.ZSTEPS_errno_ok_49 sc) | exact (ErrnoNIW.ZSTEPS_errno_ok_49 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 50%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_50 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_50 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 51%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_51 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_51 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 52%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_52 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_52 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 53%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_53 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_53 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 54%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_54 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_54 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 55%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_55 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_55 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 56%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_56 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_56 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 57%N) =>
      first [ exact (ErrnoNIQ.ZSTEPS_errno_ok_57 sc) | exact (ErrnoNIQ.ZSTEPS_errno_ok_57 ErrnoNIW.zkill_gz_errno_ok sc) ]
  | |- ErrnoNIKit.md_errno_ok (ZArmsModelS.ZSTEPS _ 58%N) =>
      first [ exact (ErrnoNIW.ZSTEPS_errno_ok_58 sc) | exact (ErrnoNIW.ZSTEPS_errno_ok_58 ErrnoNIW.zkill_gz_errno_ok sc) ]
  end.

Theorem runD_zlibS_errno_ni : forall sc : Z, ErrnoNI.runD_zlibS_errno_ni_stmt (ZArmsModelS.ZSTEPS sc).
Proof.
  intros sc. apply ErrnoNID.runD_errno_ni_of_steps; [| exact ErrnoNIW.zkill_gz_errno_ok].
  intros k Hk H27. assert (Hn : (N.to_nat k < 59)%nat) by lia. rewrite <- (N2Nat.id k) in H27 |- *.
  generalize dependent (N.to_nat k). clear k Hk. intros n H27 Hn.
  do 59 (destruct n as [|n]; [lit; first [ (exfalso; apply H27; reflexivity) | op_case sc ] |]).
  exfalso. lia.
Qed.
