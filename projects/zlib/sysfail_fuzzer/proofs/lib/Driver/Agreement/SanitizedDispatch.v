(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA OwnA PairA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSA ZArmsGenS48 ZArmsGenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD ArmsGzqR ArmsGzRR ArmsGzWR ArmsGzRR48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA J3CapLawsSA RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsAInstSA KillTblSA ZArmsGz4955kSA ZKillGzSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import FrameSlots SanitizedArms SanitizedClose.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsSA.
Open Scope Z_scope.

Section Dispatch.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  Definition arm_at (k : N) := forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
    frame_state w -> RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX E w
      (ZArmsModelS.ZSTEPS AddrPS.d_sc_io k) (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io k) eqA.

  Local Lemma arm_at_of k : armI resv k -> arm_at k.
  Proof. intros A E w H O _. exact (A E w H O). Qed.
  Variable op39 : arm_at 39%N.
  Variable op40 : arm_at 40%N.
  Variable op41 : arm_at 41%N.
  Variable op42 : arm_at 42%N.
  Variable op43 : arm_at 43%N.
  Variable op44 : arm_at 44%N.
  Variable op45 : arm_at 45%N.
  Variable op49 : arm_at 49%N.
  Variable op55 : arm_at 55%N.

  Local Ltac instance_of law :=
    apply arm_at_of; intros E w HR HO;
    eapply (law _ resv AddrPS.d_sc_io AddrAS.d_sc_io PhiP PhiPA RX);
      first [exact (RXA_get resv) | exact (RXA_set resv) | exact (ZArmsAInstSA.RXA_perm resv)
            | exact (HM_A resv) | exact CL_A | exact (HF_A resv)
            | exact (kill_gz resv) | exact (kill_gz_room resv) | exact HR | exact HO].

  Theorem steps_related k : (k < 59)%N -> k <> 27%N -> arm_at k.
  Proof.
    intros Hk Hne. assert (Hn : (N.to_nat k < 59)%nat) by lia.
    rewrite <- (N2Nat.id k). remember (N.to_nat k) as n eqn:En.
    destruct n as [|n]; [instance_of @ZArmsSA.armA_0|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_1|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_2|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_3|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_4|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_5|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_6|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_7|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_8|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_9|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_10|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_11|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_12|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_13|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_14|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_15|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_16|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_17|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_18|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_19|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_20|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_21|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_22|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_23|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_24|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_25|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_26|].
    destruct n as [|n]; [exfalso; lia|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_28|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_29|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_30|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_31|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_32|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_33|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_34|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_35|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_36|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_37|].
    destruct n as [|n]; [instance_of @ZArmsSA.armA_38|].
    destruct n as [|n]; [exact op39|].
    destruct n as [|n]; [exact op40|].
    destruct n as [|n]; [exact op41|].
    destruct n as [|n]; [exact op42|].
    destruct n as [|n]; [exact op43|].
    destruct n as [|n]; [exact op44|].
    destruct n as [|n]; [exact op45|].
    destruct n as [|n]; [apply arm_at_of; exact (putc_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (puts_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (printf_bridge resv)|].
    destruct n as [|n]; [exact op49|].
    destruct n as [|n]; [apply arm_at_of; exact (seek_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (rewind_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (tell_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (offset_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (eof_bridge resv)|].
    destruct n as [|n]; [exact op55|].
    destruct n as [|n]; [apply arm_at_of; exact (clearerr_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (error_bridge resv)|].
    destruct n as [|n]; [apply arm_at_of; exact (close_bridge resv)|].
    lia.
  Qed.
End Dispatch.
