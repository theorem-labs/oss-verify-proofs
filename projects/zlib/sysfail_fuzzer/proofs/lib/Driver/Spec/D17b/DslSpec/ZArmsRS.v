(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR ZArmsFacts12R ZArmsR ZArmsInf5R ZArmsInf6R ZArmsDef4R ZLogCompress ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen ZArmsGenS.
Open Scope Z_scope.

Section ArmRS.
   
  Variable op_gz_printf : DslMonad.MD PState bptr zt zobj Z.
  Variable sc_io_addr : Z.
  

  Hypothesis HKgzP : forall g, RSDP (zkillD_gzP g) (zkillD_gzP g).
  Hypothesis HKgzPr : forall k, 0 <= k -> forall g,
    RSimD.RSD (CAP:=CAPr (CAP:=CAPP) (LROOM:=LROOMP) k) (T:=zt) (H:=zobj) nstep nstep PhiP PhiP RXP (zkillD_gzP g) (zkillD_gzP g).

   
  Definition armRS (k : N) : Prop := RSDPo (z_stepS_allP op_gz_printf sc_io_addr k) (z_stepS_allP op_gz_printf sc_io_addr k).

   
  Local Ltac instZ0 L := apply RSDPo_of; exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ CL_P free_pair HKgzP).
  Local Ltac instZk0 L K := intros E0 w0 _; eapply RSDat_room_eqA;
    first [ exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair HKgzPr E0 w0 K ltac:(lia) I)
          | exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair E0 w0 K ltac:(lia) I) ].
  Local Ltac instZkO0 L K := intros E0 w0 HO0; eapply RSDat_room_eqA;
    first [ exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair HKgzPr E0 w0 K ltac:(lia) I HO0)
          | exact (L _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair E0 w0 K ltac:(lia) I HO0) ].
  Local Ltac lo := unfold armRS; rewrite z_stepS_allP_lo by lia; unfold z_stepD_allP.

  Theorem armRS_0 : armRS 0.  Proof using HKgzP. lo. instZ0 @ZArmsR.arm0_Rg. Qed.
  Theorem armRS_1 : armRS 1.
  Proof using HKgzPr.
    lo. cbn [z_stepD_all]. rewrite op_compress_hand. intros E0 w0 _. eapply RSDat_room_eqA.
    exact (@ZArmsFacts12R.compress_Rk _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair ZLogCompress.LOGC2 HKgzPr E0 w0 5 ltac:(lia) I).
  Qed.
  Theorem armRS_2 : armRS 2.
  Proof using HKgzPr.
    lo. cbn [z_stepD_all]. rewrite op_uncompress_hand. intros E0 w0 _. eapply RSDat_room_eqA.
    exact (@ZArmsFacts12R.uncompress_Rk _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair ZLogUncompress.LOGU2 HKgzPr E0 w0 2 ltac:(lia) I).
  Qed.
  Theorem armRS_3 : armRS 3.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm3_Rk 5. Qed.
  Theorem armRS_4 : armRS 4.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm4_Rk 5. Qed.
  Theorem armRS_5 : armRS 5.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm5_Rk 5. Qed.
  Theorem armRS_6 : armRS 6.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm6_Rk 5. Qed.
  Theorem armRS_7 : armRS 7.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm7_Rk 5. Qed.
  Theorem armRS_8 : armRS 8.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm8_Rk 5. Qed.
  Theorem armRS_9 : armRS 9.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm9_Rk 5. Qed.
  Theorem armRS_10 : armRS 10.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm10_Rk 5. Qed.
  Theorem armRS_11 : armRS 11.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm11_Rk 5. Qed.
  Theorem armRS_12 : armRS 12.  Proof using HKgzPr. lo. instZkO0 @ZArmsDef4R.arm12_RkO 10. Qed.
  Theorem armRS_13 : armRS 13.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm13_Rk 5. Qed.
  Theorem armRS_14 : armRS 14.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm14_Rk 1. Qed.
  Theorem armRS_15 : armRS 15.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm15_Rk 1. Qed.
  Theorem armRS_16 : armRS 16.  Proof using HKgzPr. lo. instZkO0 @ZArmsR.arm16_RkO 2. Qed.
  Theorem armRS_17 : armRS 17.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm17_Rk 1. Qed.
  Theorem armRS_18 : armRS 18.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm18_Rk 1. Qed.
  Theorem armRS_19 : armRS 19.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm19_Rk 1. Qed.
  Theorem armRS_20 : armRS 20.  Proof using HKgzPr. lo. instZkO0 @ZArmsInf6R.arm20_RkO 2. Qed.
  Theorem armRS_21 : armRS 21.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm21_Rk 1. Qed.
  Theorem armRS_22 : armRS 22.  Proof using HKgzPr. lo. instZk0 @ZArmsR.arm22_Rk 1. Qed.
  Theorem armRS_23 : armRS 23.  Proof using HKgzPr. lo. instZkO0 @ZArmsInf5R.arm23_RkO 3. Qed.
  Theorem armRS_24 : armRS 24.  Proof using HKgzPr. lo. instZk0 @ZArmsInf5R.arm24_Rk 1. Qed.
  Theorem armRS_25 : armRS 25.  Proof using HKgzP. lo. instZ0 @ZArmsR.arm25_Rg. Qed.
  Theorem armRS_26 : armRS 26.
  Proof using.
    lo. cbn [z_stepD_all]. rewrite op_checksum_hand. apply RSDPo_of. exact ZArmsFactsR.checksum_RP.
  Qed.

   
  Hypothesis AR_28 : armRS 28.
  Hypothesis AR_29 : armRS 29.
  Hypothesis AR_30 : armRS 30.
  Hypothesis AR_31 : armRS 31.
  Hypothesis AR_32 : armRS 32.
  Hypothesis AR_33 : armRS 33.
  Hypothesis AR_34 : armRS 34.
  Hypothesis AR_35 : armRS 35.
  Hypothesis AR_36 : armRS 36.
  Hypothesis AR_37 : armRS 37.
  Hypothesis AR_38 : armRS 38.
  Hypothesis AR_39 : armRS 39.
  Hypothesis AR_40 : armRS 40.
  Hypothesis AR_41 : armRS 41.
  Hypothesis AR_42 : armRS 42.
  Hypothesis AR_43 : armRS 43.
  Hypothesis AR_44 : armRS 44.
  Hypothesis AR_45 : armRS 45.
  Hypothesis AR_46 : armRS 46.
  Hypothesis AR_47 : armRS 47.
  Hypothesis AR_48 : armRS 48.
  Hypothesis AR_49 : armRS 49.
  Hypothesis AR_50 : armRS 50.
  Hypothesis AR_51 : armRS 51.
  Hypothesis AR_52 : armRS 52.
  Hypothesis AR_53 : armRS 53.
  Hypothesis AR_54 : armRS 54.
  Hypothesis AR_55 : armRS 55.
  Hypothesis AR_56 : armRS 56.
  Hypothesis AR_57 : armRS 57.
  Hypothesis AR_58 : armRS 58.

  Local Ltac armS_case :=
    lazymatch goal with
    | |- armRS 0%N => exact armRS_0
    | |- armRS 1%N => exact armRS_1
    | |- armRS 2%N => exact armRS_2
    | |- armRS 3%N => exact armRS_3
    | |- armRS 4%N => exact armRS_4
    | |- armRS 5%N => exact armRS_5
    | |- armRS 6%N => exact armRS_6
    | |- armRS 7%N => exact armRS_7
    | |- armRS 8%N => exact armRS_8
    | |- armRS 9%N => exact armRS_9
    | |- armRS 10%N => exact armRS_10
    | |- armRS 11%N => exact armRS_11
    | |- armRS 12%N => exact armRS_12
    | |- armRS 13%N => exact armRS_13
    | |- armRS 14%N => exact armRS_14
    | |- armRS 15%N => exact armRS_15
    | |- armRS 16%N => exact armRS_16
    | |- armRS 17%N => exact armRS_17
    | |- armRS 18%N => exact armRS_18
    | |- armRS 19%N => exact armRS_19
    | |- armRS 20%N => exact armRS_20
    | |- armRS 21%N => exact armRS_21
    | |- armRS 22%N => exact armRS_22
    | |- armRS 23%N => exact armRS_23
    | |- armRS 24%N => exact armRS_24
    | |- armRS 25%N => exact armRS_25
    | |- armRS 26%N => exact armRS_26
    | |- armRS 28%N => exact AR_28
    | |- armRS 29%N => exact AR_29
    | |- armRS 30%N => exact AR_30
    | |- armRS 31%N => exact AR_31
    | |- armRS 32%N => exact AR_32
    | |- armRS 33%N => exact AR_33
    | |- armRS 34%N => exact AR_34
    | |- armRS 35%N => exact AR_35
    | |- armRS 36%N => exact AR_36
    | |- armRS 37%N => exact AR_37
    | |- armRS 38%N => exact AR_38
    | |- armRS 39%N => exact AR_39
    | |- armRS 40%N => exact AR_40
    | |- armRS 41%N => exact AR_41
    | |- armRS 42%N => exact AR_42
    | |- armRS 43%N => exact AR_43
    | |- armRS 44%N => exact AR_44
    | |- armRS 45%N => exact AR_45
    | |- armRS 46%N => exact AR_46
    | |- armRS 47%N => exact AR_47
    | |- armRS 48%N => exact AR_48
    | |- armRS 49%N => exact AR_49
    | |- armRS 50%N => exact AR_50
    | |- armRS 51%N => exact AR_51
    | |- armRS 52%N => exact AR_52
    | |- armRS 53%N => exact AR_53
    | |- armRS 54%N => exact AR_54
    | |- armRS 55%N => exact AR_55
    | |- armRS 56%N => exact AR_56
    | |- armRS 57%N => exact AR_57
    | |- armRS 58%N => exact AR_58
    end.

   
  Theorem ar_stepS : forall k, (k < 59)%N -> k <> 27%N ->
    RSDPo (z_stepS_allP op_gz_printf sc_io_addr k) (z_stepS_allP op_gz_printf sc_io_addr k).
  Proof using HKgzP HKgzPr AR_28 AR_29 AR_30 AR_31 AR_32 AR_33 AR_34 AR_35 AR_36 AR_37 AR_38 AR_39 AR_40 AR_41 AR_42 AR_43 AR_44 AR_45 AR_46 AR_47 AR_48 AR_49 AR_50 AR_51 AR_52 AR_53 AR_54 AR_55 AR_56 AR_57 AR_58.
    intros k Hk H27. change (armRS k). rewrite <- (N2Nat.id k) in *.
    assert (Hn : (N.to_nat k < 59)%nat) by lia. remember (N.to_nat k) as n eqn:En. clear En k.
    do 59 (destruct n as [|n];
           [match goal with |- armRS ?c => let c' := eval vm_compute in c in change (armRS c') end;
            first [armS_case| exfalso; apply H27; reflexivity] |]).
    lia.
  Qed.
End ArmRS.
