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
Open Scope Z_scope.

Section Arms.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RXA := (RXP_A (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  Definition armI k : Prop := (forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
    RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w
      (ZArmsModelS.ZSTEPS AddrPS.d_sc_io k) (ZArmsModelSA.ZSTEPSA RESV AddrAS.d_sc_io k) eqA).

  Local Ltac query_law := first [ exact EquivD.sub1 | exact EquivD.same1 | exact EquivD.io1
    | exact (RunDSA.RXA_get RESV) | exact (RunDSA.RXA_set RESV)
    | exact (ZArmsAInstSA.RXA_perm RESV) | exact (RunDSA.HM_A RESV) | exact CL_A | exact (RunDSA.HF_A RESV) ].
  Local Ltac query op generic :=
    intros E w _ _;
    let H := fresh in
    assert (H : RSD (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA
                  (op PState bptr ps_so set_so_ps) (op PStateA aptr psa_so set_so_psa))
      by (eapply generic; query_law);
    exact (H E w).

  Lemma tell_bridge : armI 52%N.
  Proof. query (@ArmsGzqS.op_gz_tell) (@ArmsGzqR.gz_tell_R). Qed.

  Lemma offset_bridge : armI 53%N.
  Proof.
    intros E w HR _. change (RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w
      (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps)
      (@ArmsGzqS.op_gz_offset PStateA aptr (amallocD RESV) afreeD psa_so set_so_psa) eqA).
    eapply RSDat_room_eqA with (LROOM:=LROOM_A) (k:=ARM_ROOM).
    eapply ArmsGzqR.arm53_Rk with (RXcap:=RXcapA);
      first [query_law | exact HR | unfold ARM_ROOM; lia].
  Qed.

  Lemma eof_bridge : armI 54%N.
  Proof. query (@ArmsGzqS.op_gz_eof) (@ArmsGzqR.gz_eof_R). Qed.

  Lemma error_bridge : armI 57%N.
  Proof. query (@ArmsGzqS.op_gz_error) (@ArmsGzqR.gz_error_R). Qed.


  Local Ltac instantiate law :=
    intros E w HR HO;
    unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP,
      ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all;
    cbn [N.leb N.compare Pos.compare Pos.compare_cont];
    eapply RSDat_post;
    [eapply law with (k:=ARM_ROOM) (LROOM:=LROOM_A) (RXcap:=RXcapA);
      first [query_law | exact HR | exact HO | unfold ARM_ROOM; lia]
    |intros w' a b [H _]; exact H].

  Lemma putc_bridge : armI 46%N.
  Proof. instantiate @ArmsGzRR.arm46_RkO. Qed.

  Lemma printf_bridge : armI 48%N.
  Proof. instantiate @ArmsGzRR48.arm48_RkO. Qed.

  Lemma clearerr_bridge : armI 56%N.
  Proof. instantiate @ArmsGzRR.arm56_RkO. Qed.

  Local Ltac concrete law :=
    constr:(law _ _ _ _ nstep nstep PhiP PhiPA
      EquivD.sub1 EquivD.same1 EquivD.io1 EquivD.sub1 EquivD.same1 EquivD.io1
      PState.ps_so PState.set_so_ps psa_so set_so_psa raw_malloc (amallocD RESV) raw_free afreeD
      RXA (RXA_get RESV) (RXA_set RESV) (ZArmsAInstSA.RXA_perm RESV)
      RXcapA CAP_A LROOM_A (HM_A RESV) CL_A (HF_A RESV)).

  Lemma puts_bridge : armI 47%N.
  Proof.
    intros E w HR HO. let law := concrete @ArmsGzWR.gz_puts_R in exact (law E w HR HO).
  Qed.

  Local Ltac seek_law generic :=
    intros E w HR HO;
    eapply RSDat_post;
    [let law := concrete generic in
     exact (law E w ARM_ROOM ltac:(unfold ARM_ROOM; lia) HR (KillTblSA.TBLk_of_OKH _ HO))
    |intros w' a b [H _]; exact H].

  Lemma seek_bridge : armI 50%N.
  Proof. seek_law @ZArmsGz4955kSA.arm50_RkT. Qed.

  Lemma rewind_bridge : armI 51%N.
  Proof. seek_law @ZArmsGz4955kSA.arm51_RkT. Qed.

  Definition kill_gz := ZKillGzSA.zkillD_gz_RCk nstep nstep PhiP PhiPA raw_malloc (amallocD RESV)
    raw_free afreeD RXA (ZArmsAInstSA.RXA_perm RESV) (HM_A RESV) (HF_A RESV).

  Definition kill_gz_room := ZKillGzSA.zkillD_gz_RRk nstep nstep PhiP PhiPA raw_malloc (amallocD RESV)
    raw_free afreeD RXA (ZArmsAInstSA.RXA_perm RESV) (HM_A RESV) (HF_A RESV).
End Arms.
