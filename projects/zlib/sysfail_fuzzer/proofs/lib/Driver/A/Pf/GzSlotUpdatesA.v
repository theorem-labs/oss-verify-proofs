(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS ArmKit25SA AFpZoneSA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A54_cl SA_A37_proof SA_A37_tab_rng GzErrorCallA BufferSlotsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzEntA LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Module SlotIds := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.

Lemma replace_ztinv : forall (d d' : DS) i e', ZtInvU.ztinv d -> d_t d' = d_t d -> d_h d' = set_nthN i (d_h d) e' ->
  (forall z ds, h_p e' <> Some (ZO_def z ds)) -> (forall z st, h_p e' <> Some (ZO_inf z st)) ->
  (forall g0, h_p e' = Some (ZO_gz g0) -> (gz_mode g0 = GZ_READ /\ h_n e' = DslZlibS.GZ_R)
                                          \/ (gz_mode g0 = GZ_WRITE /\ h_n e' = DslZlibS.GZ_W)) ->
  ZtInvU.ztinv d'.
Proof.
  intros d d' i e' (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13) ET EH ND NI NG.
  assert (IN : forall e, In e (d_h d') -> e = e' \/ In e (d_h d)).
  { intros e He. rewrite EH, set_nthN_set_nth in He. exact (HStoreKitSU.In_set_nth37U _ _ _ _ He). }
  destruct Z1 as [Z1a Z1b]. destruct Z8 as [Z8a Z8b]. destruct Z10 as [Z10a Z10b].
  unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS, ZtInvU.IHDR_VIEW,
    ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP,
    ZtInvU.GZ_SLOT_MODE, ZtInvU.ZT_ERRNO_RANGE in *.
  destruct Z13 as [Z13a Z13b].
  rewrite ET.
  repeat match goal with |- _ /\ _ => split end.
  all: first [ assumption
             | (intros e g0 He Hp; destruct (IN e He) as [->|He']; [exact (NG g0 Hp) | exact (Z12 e g0 He' Hp)])
             | intros e z x He Hp; destruct (IN e He) as [->|He'];
               [ exfalso; first [exact (ND z x Hp) | exact (NI z x Hp)]
               | first [ exact (Z3 e z x He' Hp) | exact (Z4 e z x He' Hp) | exact (Z6 e z x He' Hp)
                       | exact (Z7 e z x He' Hp) | exact (Z8a e z x He' Hp) | exact (Z8b e z x He' Hp)
                       | exact (Z9 e z x He' Hp) | exact (Z11 e z x He' Hp) ] ] ].
Qed.
Definition store (d : DS) (slot : N) (g : gzst) : DS :=
  sd_h d (ZliftSRefileA.gz_refile_h d slot g).

Lemma get_stored (d : DS) slot g :
  dinv d -> (slot < 16)%N -> nthN slot (d_h (store d slot g)) h_empty =
    {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n (nthN slot (d_h d) h_empty) |}.
Proof.
  intros DI SL. unfold store, ZliftSRefileA.gz_refile_h. cbn [sd_h d_h].
  rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_same; [reflexivity|rewrite (vw_h_len _ (di_wf _ DI));lia].
Qed.

Lemma state_rel (d : DS) (c : vmc) pay cfg slot g g' :
  dinv d -> vm_rel LibRepA.hpA pay cfg d c -> (slot < 16)%N ->
  h_kind (nthN slot (d_h d) h_empty) = K_GZ -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  dinv (store d slot g') /\ vm_rel LibRepA.hpA pay cfg (store d slot g') c.
Proof.
  intros DI REL SL HK HG. pose proof (di_wf _ DI) as WF.
  assert (IN : In (nthN slot (d_h d) h_empty) (d_h d)) by
    (rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as (_ & HN).
  split.
  - apply SA_A15_lib.hstore_dinvSA; [exact DI|reflexivity|unfold K_GZ;lia|exact HN].
  - unfold store, ZliftSRefileA.gz_refile_h.
    assert (HS : hs_rel LibRepA.hpA (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d) h_empty) |}) (mv_h c)).
    { assert (OLD : hs_rel LibRepA.hpA (d_h d) (mv_h c)) by (unfold vm_rel in REL; tauto).
      rewrite set_nthN_set_nth. apply (HStoreKitSU.hs_rel_set_nth37U _ _ _ _ _ h_empty OLD).
      rewrite <- nthN_nth. intros [[k p] n] (K & P & R & N).
      unfold h_rel. cbn [h_kind h_p h_n]. rewrite HK in K. rewrite HG in P.
      exact (conj K (conj P (conj R N))). }
    destruct d. unfold vm_rel in *. cbn in *. tauto.
Qed.

Lemma stored_bound (d : DS) i g g' :
  dinv d -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
  GzBoundS.gz_runU (d_steps d) g' ->
  (forall j z, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz z) -> GzBoundS.gz_runU (d_steps d) z) ->
  forall j z, (j < 16)%N -> h_p (nthN j (d_h (store d i g')) h_empty) = Some (ZO_gz z) -> GzBoundS.gz_runU (d_steps d) z.
Proof.
  intros DI SL HG B' B j z SJ HZ.
  destruct (N.eq_dec j i) as [->|NE].
  - rewrite (get_stored _ _ _ DI SL) in HZ. cbn in HZ. injection HZ as <-. exact B'.
  - unfold store, ZliftSRefileA.gz_refile_h in HZ. cbn [sd_h d_h] in HZ.
    rewrite nthN_nth, set_nthN_set_nth, nth_set_nth_other in HZ by lia.
    apply (B j z SJ). now rewrite nthN_nth.
Qed.

Lemma refile_facts (d : DS) slot g g' :
  dinv d -> (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
  gz_blks g' = gz_blks g ->
  Permutation (map fst (d_blocks d)) (SlotIds.slots_blks (d_h d)) ->
  ZliftSRefileA.gz_refile_facts d d slot g g' 0.
Proof.
  intros DI SL HG BL PB. exists [], []. split; [apply incl_nil_l|]. split; [reflexivity|].
  split; [reflexivity|]. split.
  - unfold ZliftSRefileA.gz_refile_h. pose proof (SlotIds.slots_blks_set_nthN (d_h d) slot
      {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d) h_empty) |}
      ltac:(rewrite (vw_h_len _ (di_wf _ DI)); lia)) as P.
    rewrite HG in P. cbn [h_p SlotIds.obj_blks] in P. rewrite BL in P.
    eapply Permutation_trans; [exact PB|]. apply Permutation_sym. apply Permutation_app_inv_r in P. exact P.
  - split; [exact (proj2 (di_ids _ DI))|intros x H; exact (False_rect _ H)].
Qed.

Lemma stored_ztinv (d : DS) i g g' :
  dinv d -> ZtInvU.ztinv d -> (i < 16)%N ->
  h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> gz_mode g' = gz_mode g ->
  ZtInvU.ztinv (store d i g').
Proof.
  intros DI ZT SL HG MODE. apply (replace_ztinv d (store d i g') i _ ZT eq_refl eq_refl);
    [intros z st H; discriminate |intros z st H; discriminate|].
  intros g0 HG'. cbn in HG'. injection HG' as <-. cbn [h_n].
  destruct ZT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MS & _).
  rewrite MODE. apply (MS _ g); [rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ (di_wf _ DI)); lia|exact HG].
Qed.
