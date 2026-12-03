(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd PA_supdS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsethdr_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflateTune_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.
Module DSH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsethdr_siteOSU_proof.
Module LBMU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.
Module LIDU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
Module ZD2U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.
Module ZDU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.
Module RMIU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Lemma gz_run_def_slot_setDU : forall (d : DS) (i : N) (z : zstrm) (ds : deflate_state) (n : Z),
  (forall j g0, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g0) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g0) ->
  forall j g0, (j < 16)%N -> h_p (nthN j (d_h (def_slot_set d i z ds n)) h_empty) = Some (ZO_gz g0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps (def_slot_set d i z ds n)) g0.
Proof.
  intros d i z ds n G j g0 J H. unfold def_slot_set in H |- *. cbn [sd_h d_h d_steps] in H |- *.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases (d_h d) i j
              {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} h_empty) as [E|E];
    rewrite E in H; [cbn in H; discriminate H| exact (G j g0 J H)].
Qed.

 
Lemma blk_tune_locSU : forall ds good lazy nice chain,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk (fst (deflateTune_m ds good lazy nice chain)).
Proof. intros ds good lazy nice chain B. unfold deflateTune_m.
  match goal with |- context [if ?c then _ else _] => destruct c end; exact B. Qed.

 
Lemma dtune_keepSU : forall ds g l n c,
  LIDU.def_blks (fst (deflateTune_m ds g l n c)) = LIDU.def_blks ds
  /\ ds_gzhead (fst (deflateTune_m ds g l n c)) = ds_gzhead ds
  /\ ds_wrap (fst (deflateTune_m ds g l n c)) = ds_wrap ds
  /\ ds_status (fst (deflateTune_m ds g l n c)) = ds_status ds
  /\ ds_gzindex (fst (deflateTune_m ds g l n c)) = ds_gzindex ds.
Proof.
  intros ds g l n c. unfold deflateTune_m.
  lazymatch goal with |- context [if ?b then _ else _] => destruct b end; [| destruct ds]; cbn; repeat split.
Qed.

Section DtuneSiteProofSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis ZD2 : ZD2U.zd_lib2DU srep_def trep.

  Theorem deflateTune_siteOSU_proof : deflateTune_siteOSU_stmt librep hp srep_def.
  Proof.
    unfold deflateTune_siteOSU_stmt, dtune_postOSU.
    intros LSD LBK LZT LHS LHN LZS F d st m c slot z ds hnv good lazy nice chain sp frame
           x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC DI DBLK FRC FSZ S16 SPLE ROOM SLT NTH GM LM NM CM TRG RAE FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23 & ASTR).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold DEFLATETUNE_DEPTH_SU in ROOM.
    assert (SDF : SU_DS_FRAME = 352) by reflexivity.
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU in ALO; lia).
    set (pv := nthN slot (pws c) 0) in *.
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    destruct (LSD m d (pws c) LA LBL slot z ds LR SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & CLOSE).
    destruct (LZS m d (pws c) LA LBL slot (ZO_def z ds) LR SLT HPS ltac:(left; exists z, ds; reflexivity))
      as (p & A & t & INA & ZA1 & ZA2).
    assert (INL : In (p, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INA).
    pose proof (RMIU.RHEAP_block_range_proof _ _ _ _ HP INL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    set (L3 := LBMU.bmap (d_blocks d) LBL) in *.
    set (Lall := ac_lb F ++ LA ++ LBL) in *.
    assert (INB3 : forall b blk, L3 b = Some blk -> In blk LBL) by (intros b blk E; eapply LBMU.bmap_In; exact E).
    assert (INB3L : forall b blk, L3 b = Some blk -> In blk Lall)
      by (intros b blk E; unfold Lall; apply in_or_app; right; apply in_or_app; right; exact (INB3 b blk E)).
    assert (RNG : forall b, In b Lall -> 0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= ATOP
                                          /\ (blk_addr b + blk_size b <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr b)).
    { intros b Hb. destruct (RMIU.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & _ & R3 & R4 & R5). tauto. }
    pose proof (RMIU.RHEAP_blocks_nodup_proof _ _ _ HP) as NDL.
    assert (NDV : List.NoDup Lall) by exact (NoDup_map_inv _ _ NDL).
    assert (APART : forall b1 b2 a, In b1 Lall -> In b2 Lall -> b1 <> b2 ->
                      blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> ~ (blk_addr b2 <= a < blk_addr b2 + blk_size b2)).
    { intros b1 b2 a H1 H2 NE R1 R2.
      assert (NI : blk_id b1 <> blk_id b2) by (intros EI; exact (NE (DSH.NoDup_map_eqS blk_id _ b1 b2 NDL H1 H2 EI))).
      destruct (RMIU.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 HP H1 H2 NI) as [D|D]; lia. }
    assert (NDLBL : List.NoDup LBL) by (unfold Lall in NDV; apply NoDup_app_remove_l in NDV; apply NoDup_app_remove_l in NDV; exact NDV).
    assert (NOTLB : forall blk, In blk LBL -> ~ In blk (ac_lb F)).
    { intros blk H1 H2. apply (nodup_app_both (ac_lb F) (LA ++ LBL) blk NDV H2). apply in_or_app; right; exact H1. }
    assert (NOTLA : forall blk, In blk LBL -> ~ In blk LA).
    { intros blk H1 H2. unfold Lall in NDV. apply NoDup_app_remove_l in NDV. exact (nodup_app_both LA LBL blk NDV H2 H1). }
    pose proof (LBK m d (pws c) LA LBL LR) as (PERM & LREL).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    destruct (deflateTune_m ds good lazy nice chain) as [ds' rcv] eqn:ET.
    pose proof (dtune_keepSU ds good lazy nice chain) as KEEP. rewrite ET in KEEP. cbn [fst] in KEEP.
    destruct KEEP as (EBLK & EGZ & EWR & EST & EGI).
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    assert (SPR : 0 <= sp < 2^64) by (unfold SU_TR_FRAME in AAB; lia).
    assert (ATR : ac_sp F < ac_ab F) by (unfold SU_TR_FRAME in AAB; lia).
    eapply evt_cut.
    { eapply (ZD2U.zd2_tune _ _ ZD2 L3 HA m FR fc x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) pv good lazy nice chain z ds);
        [ exact SREP | | | exact GM | exact LM | exact NM | exact CM | exact TRG ].
      - unfold ZD2U.zd_pre. unfold wz. rewrite DSH.unsigned_lit_dtS by exact SPR.
        split; [exact MEMI|]. split; [exact STL|]. split; [unfold ZDU.ZD_STACK_U; lia|].
        split; [exact S16|]. split; [exact RAE| exact FRM].
      - unfold ZD2U.stk_apart, ZD2U.strm_ivls. unfold wz. rewrite DSH.unsigned_lit_dtS by exact SPR.
        constructor.
        + right. cbn [fst snd]. unfold ZDU.ZSTRM_SIZE. lia.
        + apply DSH.blk_ivls_forallS. intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5).
          right. cbn [fst snd]. lia. }
    intros ms' PO. rewrite ET in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RCR
                    & MU & WM & MI' & ST' & SREP').
    unfold wz in MU, ST'. rewrite DSH.unsigned_lit_dtS in MU, ST' by exact SPR.
    apply evt_done. cbv beta iota.
    set (XL := fun a => exists b blk, In b (LIDU.def_blks ds) /\ L3 b = Some blk /\ blk_addr blk <= a < blk_addr blk + blk_size blk).
    assert (OUTW : forall a, 0 <= a < 2^64 ->
                     (forall b blk, In b (LIDU.def_blks ds) -> L3 b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) ->
                     (a < ac_lo F \/ sp <= a) -> m' (wa a) = m (wa a)).
    { intros a Ha HB HS. apply MU. rewrite wa_unsigned by exact Ha. apply DSH.outside_blk_ivlsS; [exact HB|]. cbn. split; [lia| exact I]. }
    assert (LOWB : forall b, In b Lall -> forall a, blk_addr b <= a < blk_addr b + blk_size b ->
                     0 <= a < 2^64 /\ a < ac_lo F /\ (forall b' blk, In b' (LIDU.def_blks ds) -> L3 b' = Some blk -> b <> blk ->
                                                          ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))).
    { intros b Hb a Ha. destruct (RNG b Hb) as (R1 & R2 & R4 & R5). split; [lia|]. split; [lia|].
      intros b' blk Hb' E NE. exact (APART b blk a Hb (INB3L b' blk E) NE Ha). }
    assert (IMG_OFF : forall a, AddrUS.img_lo <= a < AddrUS.img_hi ->
                        forall b blk, In b (LIDU.def_blks ds) -> L3 b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
    { intros a Ha b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). lia. }
    assert (IMG_LO : AddrUS.img_hi <= ac_lo F) by (lia).
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ (di_wf _ DI)) as VH. rewrite Forall_forall in VH.
      assert (INs : In (nthN slot (d_h d) h_empty) (d_h d)) by (rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ (di_wf _ DI)); lia).
      rewrite NTH in INs. pose proof (VH _ INs) as X. cbn in X. lia. }
    assert (SLTn : (N.to_nat slot < length (d_h d))%nat) by (rewrite (vw_h_len _ (di_wf _ DI)); lia).
    assert (LR' : librep m' (def_slot_set d slot z ds' hnv) (pws c) LA LBL).
    { eapply (CLOSE m' (def_slot_set d slot z ds' hnv) LBL z ds' (DslZlibS.zt_sys (d_t d)) (DslZlibS.zt_errno (d_t d)) [] [] []).
      - unfold def_slot_set. cbn. rewrite NTH. reflexivity.
      - unfold def_slot_set. cbn. destruct (d_t d); reflexivity.
      - reflexivity.
      - intros x [].
      - reflexivity.
      - reflexivity.
      - exact I.
      - exact NDB.
      - exact NDB.
      - unfold def_slot_set. cbn [sd_h d_h d_blocks]. rewrite set_nthN_set_nth. rewrite DSH.slots_blks_set_sameS; [exact PERM| exact SLTn|].
        rewrite <- nthN_nth, NTH. cbn. exact EBLK.
      - eapply DSH.ztinv_def_keepS; [exact (LZT m d (pws c) LA LBL LR)| exact NTH| exact SLTn| exact EGZ| exact EWR| exact EST| exact EGI].
      - pose proof (blk_tune_locSU ds good lazy nice chain
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_slot d slot z ds DBLK HPS)) as BK.
        rewrite ET in BK. exact BK.
      - exact SREP'.
      - intros a [Ha|[[Ha _]|Ha]].
        + destruct Ha as (b' & Hb' & Ra). pose proof (DSH.lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L).
          destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | left; exact Ra2].
          intros b blk Hb E. apply (Ra3 b blk Hb E). intros <-.
          exact (DSH.lrems_notinS _ _ _ b b' LREL NDB NDLBL Hb E Hb').
        + destruct Ha as (b' & Hb' & Ra). pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA).
          destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | left; exact Ra2].
          intros b blk Hb E. apply (Ra3 b blk Hb E). intros <-. exact (NOTLA b' (INB3 b b' E) Hb'LA).
        + apply OUTW; [unfold PDSL_STATICS in Ha; lia| | left; unfold PDSL_STATICS in Ha; lia].
          apply IMG_OFF. unfold PDSL_STATICS in *. lia.
      - intros a b k Hb E Ra. rewrite EBLK in Hb. change (LBMU.bmap (d_blocks d) LBL b = Some k) in E. fold L3 in E.
        destruct (RNG k (INB3L b k E)) as (R1 & R2 & R4 & R5).
        split; [| split].
        + intros (b' & Hb' & Rb'). pose proof (DSH.lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (NE : k <> b') by (intros <-; exact (DSH.lrems_notinS _ _ _ b k LREL NDB NDLBL Hb E Hb')).
          apply (APART k b' a (INB3L b k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L) NE Ra). exact Rb'.
        + intros (b' & Hb' & Rb'). pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (NE : k <> b') by (intros <-; exact (NOTLA k (INB3 b k E) Hb'LA)).
          apply (APART k b' a (INB3L b k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA) NE Ra). exact Rb'.
        + intros Hs. unfold PDSL_STATICS in *. lia. }
    assert (XDOM : libdom LA LBL XL).
    { intros a (b & blk & Hb & E & R). left. exists blk. split; [exact (INB3 b blk E)| exact R]. }
    assert (PR : rpres Lall (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st Lall (ac_sp F - SU_DS_FRAME) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| exact IMG_LO].
      apply Forall_app. split.
      - apply DSH.blk_ivls_forallS. intros b blk Hb E. left. intros a Ha. right. exists b, blk. split; [exact Hb| split; [exact E| exact Ha]].
      - constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (ST2 : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsUS m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
      eapply stk_transport_disjoint; [exact STH| exact MU| exact WM|].
      apply DSH.disjoint_blk_ivlsS; [| cbn; split; [right; lia| exact I]].
      intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). right. lia. }
    assert (HP' : RHEAP st Lall m').
    { eapply (RMIU.RHEAP_frame_proof st Lall m m' _ HP MU WM). apply Forall_app. split.
      - apply DSH.blk_ivls_forallS. intros b blk Hb E. right. right. exists blk. cbn [fst snd].
        split; [exact (INB3L b blk E)| lia].
      - constructor; [left; cbn [fst]; exact CE| constructor]. }
    assert (ERR' : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [cells_size]. apply DSH.disjoint_blk_ivlsS.
      - intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5).
        unfold RERRNO in *. cbn. lia.
      - cbn. split; [left; unfold RERRNO in *; lia| exact I]. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { apply (DSH.rauxv_ok_frameS m m' (ac_ab F) AUX). intros a Ha. split; [| intros X; apply WM; exact X].
      destruct Ha as [Ha|Ha].
      - apply OUTW; [lia| | right; unfold SU_TR_FRAME in AAB; lia].
        intros b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). unfold SU_TR_FRAME in AAB. lia.
      - apply OUTW; [unfold RAUXV_CELL in Ha; lia| | left; unfold RAUXV_CELL in *; lia].
        apply IMG_OFF. unfold RAUXV_CELL in *. lia. }
    assert (SCR' : scratch_ok m' d LA)
      by exact (scratch_ok_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XDOM CE LOSP PR d d SCR eq_refl).
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DSH.disjoint_blk_ivlsS.
      - intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). unfold SU_V_OFF. right. lia.
      - cbn. split; [right; unfold SU_V_OFF; lia| exact I]. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) (def_slot_set d slot z ds' hnv) c).
    { unfold def_slot_set. apply DSH.vm_rel_sd_hS; [exact REL|].
      pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20
                         & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      rewrite set_nthN_set_nth. eapply DSH.hs_rel_set_hpS; [exact HSR| exact SLTn| rewrite <- nthN_nth; exact NTH| reflexivity| reflexivity|].
      intros pv0 Hp Hr. cbn in Hp |- *. apply LHS. split; [exact (LHN _ _ Hp)| lia]. }
    pose proof (DSH.dinv_def_keepS d slot z ds' hnv DI HNR) as DI'.
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split.
    { eapply (minvc_close_supdS librep hp F d (def_slot_set d slot z ds' hnv) st m m' XL c c LA LBL);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact AEF | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PR | exact (libdomS_of_libdom _ _ _ XDOM)
        | exact MI' | exact ST2 | exact HP' | exact CB | exact ERR' | exact AUX' | exact LR' | exact SCR' | exact V' | exact REL'
        | exact (di_wf _ DI') | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | exact (conj (gz_run_def_slot_setDU d slot z ds' hnv G23) ASTR) ]. }
    split; [exact DI'|].
    split.
    { intros a Ha HC. split; [| intros X; apply WM; exact X].
      unfold pclientSU, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[HC NW]|[HC|[HC _]]].
      - apply OUTW; [exact Ha| | right; lia].
        intros b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). lia.
      - destruct HC as (b' & Hb' & Ra).
        assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; left; exact Hb').
        destruct (LOWB b' Hb'A a Ra) as (Ra1 & Ra2 & Ra3). apply OUTW; [exact Ra1| | left; exact Ra2].
        intros b blk Hb E. apply (Ra3 b blk Hb E). intros <-. exact (NOTLB b' (INB3 b b' E) Hb').
      - apply OUTW; [exact Ha| | left; lia].
        apply IMG_OFF. lia. }
    eapply rw_cells_transport; [exact FRC| exact MU| exact WM|]. apply DSH.disjoint_blk_ivlsS.
    - intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4 & R5). right. lia.
    - cbn. split; [right; lia| exact I].
  Qed.
End DtuneSiteProofSU.
