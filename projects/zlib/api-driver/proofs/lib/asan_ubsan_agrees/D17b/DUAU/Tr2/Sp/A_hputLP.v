(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                   (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg | shared:ModelA | Both:RTlsA ShadowA); body whole paths to twinned texts given `Both.`: DUA.Sp.A_pendCloseA 1, DUA.Sp.LibRepAP 10. *)
(* pc-inflate (          step (4), r0           ): the laws of A_hputLS's pending representation, proved for any
   representations that satisfy LibRepA.rep_lawsA (LibRepInstA.rep_lawsA_inst gives them for the arms' instance):
   - [PEND_INTRO_A_ok]: U's pend_intro: the old representation, framed through lib_fpA (       's
     A_pendCloseA.librepAx_keepA), at the table without the grants, plus the new stream at the full block map;
   - [FILE_PEND_A_ok]: filing the pending stream into an empty slot, an instance of LibRepA.LU_REPLACE_A
     (LibRepAP.LU_REPLACE_A_ok);
   - [PEND_FRAME_A_ok] / [PEND_VM_A_ok]: the pending representation's client-wise frame and model frame, from
     LibRepAP.lrx_frame_genA / lrx_vmA and SREP_*_FRAME_A. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hputLS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendCloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section HputLP.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Hypothesis RL : rep_lawsA srep_defA srep_infA trepA tfpA.
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation PEND := (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).

  (** a stream's representation through a frame that keeps its z_stream, its blocks and their shadow *)
  Lemma srep_of_frameP : forall m m' L HA pv o, A_hputLS.srep_ofA srep_defA srep_infA m L HA pv o ->
    keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (obj_blksA (Some o)) a)) ->
    A_hputLS.srep_ofA srep_defA srep_infA m' L HA pv o.
  Proof.
    intros m m' L HA pv o SR K. pose proof RL as (SDF & SIF & _).
    destruct o as [bs|bs|z ds|z st]; cbn in SR |- *; try contradiction.
    - exact (SDF m m' L HA pv z ds SR K).
    - exact (SIF m m' L HA pv z st SR K).
  Qed.

  Theorem PEND_INTRO_A_ok : A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Proof.
    unfold A_hputLS.PEND_INTRO_A.
    intros m m' d d' ps LA LBL HA o pv n nb NL LX KP LRn FRS LP PM IA PV SR TA SA ZO EH ET EB.
    pose proof RL as (SDF & SIF & _ & _ & TRF & _).
    unfold A_hputLS.librepPendA.
    exists NL, LBL, (d_blocks d), HA.
    split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
    split.
    { assert (LX' : LIBX m' d ps LA LBL HA).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.librepAx_keepA.
        all: first [ exact SDF | exact SIF | exact TRF | exact LX | exact KP ]. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m' d);
        [exact LX'| cbn; exact EH| cbn; exact ET| reflexivity]. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PV|].
    split; [exact SR|].
    split; [rewrite ET; exact TA|].
    split; [rewrite EH; exact SA|].
    rewrite ET. exact ZO.
  Qed.

  Theorem FILE_PEND_A_ok : A_hputLS.FILE_PEND_A srep_defA srep_infA trepA tfpA.
  Proof.
    unfold A_hputLS.FILE_PEND_A.
    intros m dc ps LA LBL0 HA slot e' pv nb NL o LX SL E0 LRn FRS PM HPo HK LP IA PV SR TA SA ZO.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LU_REPLACE_A_ok srep_defA srep_infA trepA tfpA RL m m dc ps LA LBL0 HA
             slot e' pv nb NL LX SL LRn FRS).
    - rewrite E0. cbn [h_p obj_blksA]. rewrite app_nil_r. rewrite HPo. exact PM.
    - intros a _ _. split; [reflexivity| intros W; exact W].
    - unfold slot_repA. rewrite HPo. split; [exact HK|]. split; [cbn; exact PV|].
      destruct o as [bs|bs|z ds|z st]; cbn in SR |- *; try contradiction.
      + split; [exact IA| exact SR].
      + split; [exact IA| exact SR].
    - intros _. exact TA.
    - intros _ j Hj NE HN. exact (SA j Hj NE HN).
    - exact ZO.
    - unfold bytes_tfp_newA. rewrite HPo. destruct o as [bs|bs|z ds|z st]; cbn in SR |- *; try contradiction; exact I.
  Qed.

  Theorem PEND_FRAME_A_ok : A_hputLS.PEND_FRAME_A srep_defA srep_infA trepA tfpA.
  Proof.
    unfold A_hputLS.PEND_FRAME_A.
    intros o pv n nb m m' d ps LA LBL PD KF ABO.
    destruct PD as (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & LP & PM & FRS & IA & PV & SR & TA & SA & ZO).
    pose proof RL as (SDF & SIF & _ & _ & TRF & TFP & _).
    assert (INL : forall a, in_ablk3 LBL0 a -> in_ablk3 (NL ++ LBL0) a).
    { intros a (b & Hb & Hr). exists b. split; [apply in_or_app; right; exact Hb| exact Hr]. }
    unfold A_hputLS.librepPendA.
    exists NL, LBL0, bl0, HA.
    split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_frame_genA srep_defA srep_infA trepA tfpA SDF SIF TRF TFP
                (fun a => A_DSLC_LO <= a < A_DSLC_HI));
        [exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.statics_rngA_dslc
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.ihdr_rangeA_dslc| exact LX|].
      intros a Ha HAa. apply (KF a Ha).
      destruct HAa as [X|[X|[X|(a' & [X|X] & ->)]]].
      - left. exact (INL a X).
      - right; left. exact X.
      - right; right; left. exact X.
      - right; right; right. exists a'. split; [left; exact (INL a' X)| reflexivity].
      - right; right; right. exists a'. split; [right; exact X| reflexivity]. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PV|].
    split.
    { apply (srep_of_frameP m m' _ HA pv o SR). intros a Ha HAa. apply (KF a Ha).
      destruct HAa as [[X|X]|(a' & [X|X] & ->)].
      - right; left. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.in_lib_arenaA_strm; [exact IA| exact X].
      - left. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.fp_blksA_in. exact X.
      - right; right; right. exists a'. split; [| reflexivity]. right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.in_lib_arenaA_strm; [exact IA| exact X].
      - right; right; right. exists a'. split; [| reflexivity]. left.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.fp_blksA_in. exact X. }
    split; [exact TA|]. split; [exact SA| exact ZO].
  Qed.

  Theorem PEND_VM_A_ok : A_hputLS.PEND_VM_A srep_defA srep_infA trepA tfpA.
  Proof.
    unfold A_hputLS.PEND_VM_A.
    intros o pv n nb m d d' ps LA LBL PD EH ET EB EA.
    destruct PD as (NL & LBL0 & bl0 & HA & -> & LRn & EBd & LX & LP & PM & FRS & IA & PV & SR & TA & SA & ZO).
    unfold A_hputLS.librepPendA.
    exists NL, LBL0, bl0, HA.
    split; [reflexivity|]. split; [exact LRn|]. split; [rewrite EB; exact EBd|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m (sd_blocks d bl0));
        [exact LX| cbn; exact EH| cbn; exact ET| reflexivity]. }
    split; [exact LP|]. split; [exact PM|]. split; [exact FRS|]. split; [exact IA|]. split; [exact PV|].
    split; [exact SR|].
    split; [rewrite ET; exact TA|]. split; [rewrite EH; exact SA| rewrite ET; exact ZO].
  Qed.
End HputLP.
