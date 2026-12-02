(*                         PROOF of the site                                  (         , r2 text         ) at the concrete
   instance librep := Tr2/LibRepP.librepP srep_def srep_inf Tr2/Sp/ZtRepP.trep ZtRepP.tfp, hp := LibRepP.hpP (      's
   direction       ;                            ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflate_siteP_r2_proof.
   Route: the 11-15 arm-20 proof D17b/DP/Sp/P_infpushO.v (plain-tactic w2 source, Section Arm20O), l.2002-2593: the stream,
   the scratch blocks, the header, the call ZI_INFLATE (ZiStmt2DP.inflate_stmtP), the re-file by lu_replace_hd, MemInvPc
   closed again by A_closeXSP.minvc_close_hookXS. Re-cut as the site: the cursor stores are the caller's, so every
   premise holds at the CALL memory m (the arm's m6 = its m5 here): the arm's m5 -> m6 transports and its interims
   SREP_INF_CUR / SREP_INF_CUR_FRAME are not needed; sc_in = inp and sc_out = outp are the scratch layer's payloads
   (MemInvPc's scratch_ok cells against the site's statics cells). No model step follows the call: the D-state of the
   site's post is the arm's d7 (hd_put_sync_d_r2 = ZArmsGen.hd_put_sync, then the slot re-filed).
   The helpers and the Section lemmas are          's shared D17b/DP/Tr2/Sp/P_infpush_lib.v (        ; cited, no copy,    ).
   Section premises (11-15 Section Arm20O, same names): srep_def_frame, srep_inf_frame, srep_def_map, srep_inf_map,
   trep_frame, trep_fp (l.973-983), ZI_INFLATE (l.1015), and for SREP_INF_CNT_P (l.1008) the     theme site
   LibRepCurInf_r2.LibRepCur_inf_cnt_r2 (                section 3: named as the definition without _stmt). 11-15's
   HEAD_PUT_SYNC (l.1016) is NOT a premise: discharged by            's D17b/DP/Tr2/Sp/ZtSyncP.trep_head_put_sync_ok. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateHead GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateCarReq InflateInvCall InflateCarInflate InflateW0Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateTabsCall InflateCarTabs.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD LibInvD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_minv PA_supd PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_supdS A_closeXP A_closeXSP ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_model P_mut_lib.   (* set_nth_nth_error, nth_error_nth' *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZtLawsP ZtHrepP ZtSyncP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.   (* ZSTRM_SIZE', ZI_STACK_P *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepI ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_infpush_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepCurInf_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import inflate_siteP_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section InfSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  #[local] Notation trep := ZtRepP.trep (only parsing).
  #[local] Notation tfp := ZtRepP.tfp (only parsing).
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Let LUX_APART_BLKS := lux_apart_blks srep_def srep_inf trep tfp trep_fp.
  Let LUX_APART_STRM := lux_apart_strm srep_def srep_inf trep tfp.
  (** inflate's statement (      's Tr2/Sp/ZiStmt2DP) and ZtLawsP's write-back law (           's Tr2/Sp/ZtLawsP) *)
  Hypothesis ZI_INFLATE : ZiStmt2DP.inflate_stmtP srep_inf ZtHrepP.hrep ZtHrepP.hfp.
  (** 11-15 l.1016's HEAD_PUT_SYNC premise, DISCHARGED:            's imports-only plain ZtSyncP (        ,      ) *)
  Let HEAD_PUT_SYNC : ZtLawsP.TREP_HEAD_PUT_SYNC := ZtSyncP.trep_head_put_sync_ok.
  (** 11-15 SREP_INF_CNT_P (l.1008) at the relation: the     theme site LibRepCurInf_r2 *)
  Hypothesis LibRepCur_inf_cnt_r2 : LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt LIB hpP.

  (**          's Section lemmas, at this Section's variables *)
  Let lu_replace_hd := @P_infpush_lib.lu_replace_hd rc srep_def srep_inf srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame HEAD_PUT_SYNC.
  Let slot_not_tfp20 := @P_infpush_lib.slot_not_tfp20 rc srep_def srep_inf trep_fp.

  (** the model invariants (11-15 l.1021-1030) *)
  Lemma LUX_ZTINV : forall m d ps LA LBL HA, LIBX m d ps LA LBL HA -> ZtInvU.ztinv d.
  Proof. exact (lux_ztinv srep_def srep_inf trep tfp). Qed.
  Lemma LUX_HFIT : forall m d ps LA LBL HA e z st, LIBX m d ps LA LBL HA -> In e (d_h d) -> h_p e = Some (ZO_inf z st) ->
      is_head st <> 0 -> ZiHdKept.hfit (hd_lookup (zt_heads (d_t d)) (is_head st)).
  Proof.
    intros m d ps LA LBL HA e z st LX Hin Hp NZ.
    destruct (LUX_ZTINV _ _ _ _ _ _ LX) as (_ & _ & _ & _ & _ & FT & _).
    exact (FT e z st Hin Hp NZ).
  Qed.

  Lemma inflate_siteP_r2_proof : inflate_siteP_r2_stmt LIB hpP.
  Proof.
    intros F d st m c slot hnv z ist inp outp out_cap flush inb
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC5 DI5 SLT NTH SIm INBY IBY NRL SOm OPR OCR CNI CAI CNO CAO FLR RM RA FRM2.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL5 : nth (N.to_nat slot) (pws c) 0 = pv) by (unfold pv; symmetry; apply nthN_nth).
    assert (NTH5 : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite <- nthN_nth; exact NTH).
    set (nst := zlength inb) in *.
    assert (NR : 0 <= nst <= 8192) by (unfold nst in *; unfold zlength in *; lia).
    set (oc := out_cap) in *.
    (* ---- the relation at the call memory m: the stream, its block ---- *)
    pose proof MC5 as (LA5 & LBL5 & errv5 & V5' & REL5' & WF5' & BAND5' & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5' & AUX5).
    pose proof LR5 as [HA5 LRX5].
    pose proof (LibRepP.lux_statics LRX5) as STC5. pose proof (LibRepP.lux_trep LRX5) as TR5. pose proof (LibRepP.lux_slot_rep LRX5) as SL5. pose proof (LibRepP.lux_lbl_rel LRX5) as LBR5.
    pose proof (SL5 (N.to_nat slot) SLT') as SR5. unfold slot_rep in SR5. rewrite NTH5, PWSL5 in SR5. cbn [h_kind h_p kind_of] in SR5.
    destruct SR5 as (_ & PVP0 & ILA5 & SREP5).
    destruct ILA5 as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 INsblkL) as (SB1' & SB2' & SB3' & SB4' & SB5').
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ WF5') as VH. rewrite Forall_forall in VH.
      assert (INE0 : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF5'); clear - SLT'; lia).
      pose proof (VH _ INE0) as VH0. rewrite NTH5 in VH0. cbn [h_n h_kind] in VH0. exact (proj2 VH0). }
    (* ---- the scratch layer at m: sc_in's and sc_out's blocks; the site's inp / outp are their payloads ---- *)
    pose proof SCR5 as (T15 & T25 & T35 & T45 & LA05 & p15 & p25 & p35 & p45 & A1 & A2 & A35 & A45 & j15 & j25 & j35 & ELA5 & SCC5 & J15 & J25 & J35).
    pose proof (proj1 (rw_cells_app psegs m _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A35 + 16)); C8 (Z_to_bv 64 (A45 + 16))]) SCC5) as [SCI5 SCR5'].
    pose proof (proj1 (rw_cells_app psegs m _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (A35 + 16)); C8 (Z_to_bv 64 (A45 + 16))]) SCR5') as [SCO5 _].
    replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in SCO5 by (cbn; clear; lia).
    assert (IN25 : In (p25, A2, 16400) LA5) by (rewrite ELA5; apply in_or_app; right; right; right; left; reflexivity).
    assert (IN15 : In (p15, A1, 8208) LA5) by (rewrite ELA5; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 ltac:(apply in_or_app; right; apply in_or_app; left; exact IN25)) as (O1 & O2 & O3 & O4 & O5).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 ltac:(apply in_or_app; right; apply in_or_app; left; exact IN15)) as (I1 & I2 & I3 & I4 & I5).
    cbn in O1, O2, O3, O4, O5, I1, I2, I3, I4, I5.
    assert (OE : outp = A2 + 16).
    { pose proof (rw_cells_C8_eq20 _ _ _ _ SOm SCO5) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite !unsigned_lit in EA by (clear - OPR O1 O2 O3 O4 O5 AL AH; lia). exact EA. }
    assert (IE : inp = A1 + 16).
    { pose proof (rw_cells_C8_eq20 _ _ _ _ SIm SCI5) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite (unsigned_lit (A1 + 16)) in EA by (clear - I1 I2 I3 I4 I5 AL AH; lia).
      pose proof INBY as (IN0 & IN1 & _). rewrite to_bytes_length in IN1.
      destruct (Z.eq_dec inp (2^64)) as [E64|N64].
      - exfalso. rewrite E64 in EA.
        assert (U0 : bv_unsigned (Z_to_bv 64 (2^64)) = 0) by (vm_compute; reflexivity).
        rewrite U0 in EA. clear - EA I1. lia.
      - rewrite unsigned_lit in EA by (clear - IN0 IN1 N64; lia). exact EA. }
    subst inp outp. clear SCI5 SCO5 SCR5'.
    assert (TLS : scr_tail LA5 = [(p35, A35, 32784); (p25, A2, 16400); (p15, A1, 8208)]).
    { unfold scr_tail. rewrite ELA5, length_app. cbn [length]. replace (length LA05 + 4 - 3)%nat with (length LA05 + 1)%nat by (clear; lia).
      rewrite skipn_app, skipn_all2 by (clear; lia). replace (length LA05 + 1 - length LA05)%nat with 1%nat by (clear; lia). reflexivity. }
    assert (TL2 : In (p25, A2, 16400) (scr_tail LA5)) by (rewrite TLS; right; left; reflexivity).
    assert (TL1 : In (p15, A1, 8208) (scr_tail LA5)) by (rewrite TLS; right; right; left; reflexivity).
    (* the stream's block and the scratch blocks are apart *)
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as NDB5.
    assert (APB : forall b1 b2, In b1 (ac_lb F ++ LA5 ++ LBL5) -> In b2 (ac_lb F ++ LA5 ++ LBL5) -> b1 <> b2 ->
                    blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1).
    { intros b1 b2 H1 H2 NE. destruct (bptr_eq_dec (blk_id b1) (blk_id b2)) as [E|NEi].
      - exfalso. exact (NE (nodup_map_inj blk_id _ b1 b2 NDB5 H1 H2 E)).
      - exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP5 H1 H2 NEi). }
    assert (SNE2 : sblk <> (p25, A2, 16400)) by (intros E; rewrite E in INsblk; exact (lib_arena_not_tail st (ac_lb F) LA5 LBL5 m _ HP5 (LibRepP.pay_arena_sub _ _ INsblk) TL2)).
    assert (SNE1 : sblk <> (p15, A1, 8208)) by (intros E; rewrite E in INsblk; exact (lib_arena_not_tail st (ac_lb F) LA5 LBL5 m _ HP5 (LibRepP.pay_arena_sub _ _ INsblk) TL1)).
    assert (INs2 : In (p25, A2, 16400) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; exact IN25).
    assert (INs1 : In (p15, A1, 8208) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; exact IN15).
    assert (B12 : blk_addr (p25, A2, 16400) + blk_size (p25, A2, 16400) <= blk_addr (p15, A1, 8208)
                  \/ blk_addr (p15, A1, 8208) + blk_size (p15, A1, 8208) <= blk_addr (p25, A2, 16400)).
    { apply APB; [exact INs2| exact INs1| discriminate]. }
    pose proof (APB _ _ INsblkL INs2 SNE2) as BS2. pose proof (APB _ _ INsblkL INs1 SNE1) as BS1.
    cbn [blk_addr blk_size fst snd] in B12, BS2, BS1.
    (* ---- the output buffer at m ---- *)
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j25 [] [Z.to_nat oc; (16384 - Z.to_nat oc)%nat] J25 (split_sizes _ _ (ztonat_le_lit oc 16384 ltac:(rewrite nat16384; clear - OCR; clearbody oc; lia)))) as J26s.
    cbn [mk_CB_cells app] in J26s.
    destruct (proj1 (rw_cells_app psegs m (A2 + 16) [CB (Z.to_nat oc) (firstn (Z.to_nat oc) j25)] _) J26s) as [OUT6 _].
    clear J26s.
    (* ---- the library at m and its invariants ---- *)
    pose proof (LUX_ZTINV _ _ _ _ _ _ LRX5) as ZI5.
    pose proof ZI5 as (ZHF & ZIB & ZDG & ZIH & ZIV & _).
    assert (INE5 : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)).
    { apply nth_In. rewrite (vw_h_len _ WF5'). clear - SLT'. lia. }
    pose proof (ZIH _ z ist INE5 ltac:(rewrite NTH5; reflexivity)) as HID.
    pose proof (proj2 (di_ids _ DI5)) as ND5.
    assert (HLS5 : lib_payload (h_p (nth (N.to_nat slot) (d_h d) h_empty)) = true) by (rewrite NTH5; reflexivity).
    assert (IAP5 : ZtLawsP.ihdr_apart LA5).
    { intros a (bq & Hbq & Rbq) Hi. apply lib_arena_sub in Hbq.
      apply (rheap_not_statics st _ m bq a HP5 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq) Rbq).
      unfold ihdr_range, PDSL_STATICS in *. clear - Hi. lia. }
    (* ---- the header the state names: its address hp (0 when none) and its record at m ---- *)
    set (hd := hd_lookup (zt_heads (d_t d)) (is_head ist)) in *.
    assert (HPX : exists hp, ZiStmt2DP.head_at HA5 ist hp /\ (is_head ist <> 0 -> hp <> 0)
                   /\ (hp <> 0 -> ZtRepP.head_rep m LA5 HA5 (is_head ist, hd) /\ In (is_head ist) (map fst (zt_heads (d_t d))))).
    { destruct HID as [H0|HIn].
      - exists 0. unfold ZiStmt2DP.head_at. rewrite H0. cbn [Z.eqb].
        split; [reflexivity|]. split; intros X; exfalso; apply X; reflexivity.
      - pose proof (head_rep_lookup20 _ _ _ _ _ TR5 HIn) as HR. fold hd in HR.
        pose proof HR as (IDP & (s & HAs & ILs & GC) & _).
        destruct ILs as (sb & Hsb & Es & Ssb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                      ltac:(apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ Hsb))) as (S1 & _).
        exists s. unfold ZiStmt2DP.head_at. rewrite (proj2 (Z.eqb_neq (is_head ist) 0) ltac:(clear - IDP; lia)).
        split; [exact HAs|]. split; [intros _; clear - Es S1; lia|]. intros _. split; [exact HR| exact HIn]. }
    destruct HPX as (hp & HAT & HPNZ & HPF).
    (* ---- the call's write set lies apart from what the caller keeps ---- *)
    assert (OUTAP : forall a, A2 + 16 <= a < A2 + 16 + oc ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL5) (inf_blks ist) a /\ ~ (A1 + 16 - 4 <= a < A1 + 16 + zlength inb)
              /\ (hp <> 0 -> ~ ZtHrepP.hfp HA5 (is_head ist) hd a) /\ ~ ZdStmtDP.hook_XP a).
    { intros a Ha.
      assert (RT : blk_addr (p25, A2, 16400) <= a < blk_addr (p25, A2, 16400) + blk_size (p25, A2, 16400)) by (cbn; clear - Ha OCR; lia).
      split; [| split; [| split; [| split]]].
      - unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. clear - Ha BS2 EPV SBSZ OCR. lia.
      - intros (b0 & blk0 & Hb0 & Hblk0 & R0).
        exact (tail_apart_lbl20 st (ac_lb F) LA5 LBL5 m _ blk0 a HP5 TL2 ltac:(eapply bmap_In; exact Hblk0) RT R0).
      - fold nst. clear - Ha B12 OCR NR. lia.
      - intros HPN (r & Hr & Rr). destruct (HPF HPN) as [HR _].
        destruct (head_ranges_arena20 _ _ _ _ _ _ HR Hr) as (bq & Hbq & Ebq & Sbq).
        exact (tail_apart_arena20 st (ac_lb F) LA5 LBL5 m _ bq a HP5 TL2 (LibRepP.pay_arena_sub _ _ Hbq) RT ltac:(clear - Rr Ebq Sbq; lia)).
      - intros HX. pose proof (A_closeXP.hook_X_img a HX) as HI. clear - HI Ha O1 O5 OCR. lia. }
    (* ---- the carriers from the slot (LibRepP revisions 4 and 8) ---- *)
    pose proof (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA5 LBL5 HA5 (N.to_nat slot) LRX5 SLT') as ZOK5.
    assert (CAR5 : InflateCarDef.CAR ist) by (eapply zt_slot_ok_car; [exact ZOK5| rewrite NTH5; reflexivity]).
    assert (CQ5 : InflateCarReq.CARq ist) by (eapply zt_slot_ok_carq; [exact ZOK5| rewrite NTH5; reflexivity]).
    assert (CW5 : InflateCarReq.CARw ist) by (eapply zt_slot_ok_carw; [exact ZOK5| rewrite NTH5; reflexivity]).
    (* ==== inflate(s, flush) (ZI_INFLATE: ZiStmt2DP; the leaf kept, for the model's output), at sp = SPF ==== *)
    eapply implM_mono.
    { eapply RDriver_facts.implM_leaves.
      eapply (ZI_INFLATE d st (ac_lb F ++ LA5) LBL5 HA5 m) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv) (flush := flush)
        (inp := A1 + 16) (outp := A2 + 16) (out_cap := oc) (hp := hp) (errv := errv5) (inb := inb) (z := z) (ist := ist) (hd := hd)
        (junk := firstn (Z.to_nat oc) j25).
      - (* zi_hook_pre *)
        unfold ZiStmt2DP.zi_hook_pre. rewrite !(unsigned_lit (ac_sp F)) by (clear -ALO CE AL AH AAB AB47; lia).
        split; [rewrite <- app_assoc; exact HP5|].
        split; [exact LBR5|].
        split; [exact AEF5|].
        split; [exact ERR5|].
        split; [exact AUX5|].
        split; [exact MEMI5|].
        split; [exact ST5'|].
        split; [exact CE|]. split; [unfold ZI_STACK_P; clear -ALO; lia|]. split; [clear -AAB; lia|]. split; [exact AB47|].
        split; [exact A16|]. split; [reflexivity|]. split; [exact RA|]. split; [exact FRM2|].
        split; [pose proof (vw_sched32 _ WF5'); lia|]. split; [pose proof (vw_alloc_n _ WF5'); lia|].
        split; [unfold ZiStmt2DP.ZI2_TICKS; unfold ZIF_TICKS_r2 in RM; clear - RM; lia|].
        split; [exact (vw_cfg _ WF5')|].
        exact (di_ids _ DI5).
      - (* the stream *) exact SREP5.
      - (* the header's address *) exact HAT.
      - (* its record *) intros HPN. destruct (HPF HPN) as [HR _]. exact (ZtHrepP.hrep_of_head_rep _ _ _ _ _ HR).
      - (* INFL_HP_FITS H1: the header fits its caps *)
        intros HNZ. exact (LUX_HFIT _ _ _ _ _ _ _ z ist LRX5 INE5 ltac:(rewrite NTH5; reflexivity) HNZ).
      - (* H2: each range is a           grant's payload *)
        intros HNZ r Hr. destruct (HPF (HPNZ HNZ)) as [HR _].
        destruct (head_ranges_arena20 _ _ _ _ _ _ HR Hr) as (bq & Hbq & Ebq & Sbq).
        assert (INq : In bq (ac_lb F ++ LA5 ++ LBL5))
          by (apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; apply LibRepP.pay_arena_sub; exact Hbq).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 INq) as (Q1' & Q2' & Q3' & Q4' & Q5').
        pose proof (RHEAP_block_wr20 _ _ _ _ HP5 INq) as (W0 & W1 & W).
        split; [| split; [| split]].
        + right; right. exists bq.
          split; [apply in_or_app; right; apply lib_arena_sub; apply LibRepP.pay_arena_sub; exact Hbq| clear - Ebq Sbq; lia].
        + split; [clear - Ebq Q1'; lia|]. split; [clear - Ebq Sbq W1; lia|]. intros i Hi.
          replace (fst r + i) with (blk_addr bq + (fst r - blk_addr bq + i)) by lia. apply W. clear - Hi Ebq Sbq; lia.
        + clear - Ebq Sbq Q4' Q5'; lia.
        + clear - Ebq Sbq Q4' CE ALO AAB; lia.
      - (* H3: the ranges apart *)
        intros HNZ. destruct (HPF (HPNZ HNZ)) as [_ HIn].
        exact (head_ranges_apart20 _ _ _ _ _ TR5 (hd_lookup_In20 _ _ HIn)).
      - (* H3: the footprint apart from the z_stream, the stream's blocks and the padded input *)
        intros HNZ a (r & Hr & Rr). destruct (HPF (HPNZ HNZ)) as [HR HIn].
        destruct (head_ranges_arena20 _ _ _ _ _ _ HR Hr) as (bq & Hbq & Ebq & Sbq).
        split; [| split].
        + intros Fs.
          refine (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA5 LBL5 HA5 st (ac_lb F) (N.to_nat slot) a LRX5 HP5 ND5 SLT' HLS5 _))
                    (head_ranges_tfp20 _ _ _ _ _ _ (hd_lookup_In20 _ _ HIn) Hr Rr)).
          rewrite PWSL5. exact Fs.
        + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
          exact (arena_lbl_apart20 st (ac_lb F) LA5 LBL5 m bq blk0 a HP5 (LibRepP.pay_arena_sub _ _ Hbq)
                   ltac:(eapply bmap_In; exact Hblk0) R0 ltac:(clear - Rr Ebq Sbq; lia)).
        + intros Hin. fold nst in Hin.
          exact (tail_apart_arena20 st (ac_lb F) LA5 LBL5 m (p15, A1, 8208) bq a HP5 TL1 (LibRepP.pay_arena_sub _ _ Hbq)
                   ltac:(cbn [blk_addr blk_size fst snd]; clear - Hin NR; lia) ltac:(clear - Rr Ebq Sbq; lia)).
      - (* the carrier *) exact CAR5.
      - (* the pristine relro *) exact UR5.
      - (* the z_stream placed *) clear - EPV SB1'. lia.
      - change ZSTRM_SIZE' with 112. destruct SB5' as [S5|S5]; [left| right]; clear - S5 EPV SBSZ; lia.
      - right; right. exists sblk.
        split; [apply in_or_app; right; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)| change ZSTRM_SIZE' with 112; clear - EPV SBSZ; lia].
      - (* the z_stream below ab *)
        rewrite EPV. change ZSTRM_SIZE' with 112. clear - SB4' SBSZ CE ALO AAB. lia.
      - (* the cursors *)
        unfold ZiStmt2DP.zi_cursors. fold nst. split; [exact CNI| split; [exact CAI| split; [exact CNO| exact CAO]]].
      - (* the input *) exact INBY.
      - exact IBY.
      - fold nst. clear - NR. lia.
      - (* the 4 bytes below sc_in's payload: the high half of its chain header's size cell (8208) *)
        destruct (arena_chain_cell20 _ _ _ _ _ _ _ CH5 IN15) as (nx & CC).
        pose proof (proj1 (rw_cells_app psegs m A1 [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
        change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
        pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
        replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2 by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
        apply bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
        replace (A1 + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A1 + 16 - 4) in ZB2 by (cbn; clear; lia).
        exact ZB2.
      - (* the padded input placed *)
        fold nst. destruct I5 as [I5'|I5']; [left| right]; clear - I5' NR; lia.
      - right; right. exists (p15, A1, 8208).
        split; [apply in_or_app; right; exact IN15| cbn [blk_addr blk_size fst snd]; fold nst; clear - NR; lia].
      - (* INFL_IN_AB *)
        fold nst. clear - I4 NR CE ALO AAB. lia.
      - intros a Ha. fold nst in Ha.
        assert (RT : blk_addr (p15, A1, 8208) <= a < blk_addr (p15, A1, 8208) + blk_size (p15, A1, 8208))
          by (cbn [blk_addr blk_size fst snd]; clear - Ha NR; lia).
        split.
        + unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. clear - Ha BS1 EPV SBSZ NR. lia.
        + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
          exact (tail_apart_lbl20 st (ac_lb F) LA5 LBL5 m _ blk0 a HP5 TL1 ltac:(eapply bmap_In; exact Hblk0) RT R0).
      - (* the output *) exact OUT6.
      - clear - OCR; lia.
      - split; [clear - O1 O5 OCR; lia| destruct O5 as [O5'|O5']; [left| right]; clear - O5' OCR; lia].
      - right; right. exists (p25, A2, 16400). split; [rewrite <- app_assoc; exact INs2| cbn; clear - OCR; lia].
      - (* INFL_OUT_AB *)
        clear - O4 OCR CE ALO AAB. lia.
      - exact FLR.
      - exact OUTAP.
      - (* INFL_OUT_EMPTY *)
        intros _.
        assert (RT : blk_addr (p25, A2, 16400) <= A2 + 16 < blk_addr (p25, A2, 16400) + blk_size (p25, A2, 16400)) by (cbn; lia).
        split; [| split].
        + unfold ZSTRM_SIZE'. clear - BS2 EPV SBSZ. lia.
        + fold nst. clear - B12 NR. lia.
        + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
          exact (tail_apart_lbl20 st (ac_lb F) LA5 LBL5 m _ blk0 (A2 + 16) HP5 TL2 ltac:(eapply bmap_In; exact Hblk0) RT
                   ltac:(clear - R0; lia)). }
    cbv beta. intros r st6 ms7 [PO7 LF7]. destruct r as [[[ist' zr] hd'] d6]. cbv beta iota in PO7 |- *.
    destruct (zliftD_leaf20 _ _ _ _ _ _ _ LF7) as (g7 & EM7). cbn [fst] in EM7. clear LF7.
    destruct PO7 as (u0 & u1 & u2 & a1x & a2x & a3x & a4x & a5x & a6x & a7x & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & errv7 & nb & NL & frl & LBL7
                     & -> & FRM7 & RCR & ED6 & AN6 & NBF & NBND & LNB & LRL7 & LFR & HP7 & SO7 & AEF7 & MI7 & ST7 & ERR7 & AUX7 & PR7 & PP7).
    destruct PP7 as (-> & PERM7 & SREP7 & CUR7 & (junk7 & OUT7) & ZCR & ZOR & HREP7 & OUTB).
    cbn [fold_right] in ED6, LRL7. cbn in LFR. subst LBL7.
    remember (d_alloc_n d6) as n6 eqn:EN6. subst d6.
    set (d6h := sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n6) in *.
    rewrite (unsigned_lit (ac_sp F)) in PR7, ST7 by (clear - ALO CE AL AH AAB AB47; lia).
    (* ---- the header record: hp <> 0 iff the state names one; inflate keeps its buffers (ZiHdKept) ---- *)
    assert (NZH : hp <> 0 -> is_head ist <> 0).
    { intros HPN E0. apply HPN. unfold ZiStmt2DP.head_at in HAT. rewrite E0 in HAT. cbn in HAT. exact HAT. }
    assert (BK7 : hp <> 0 -> ZtLawsP.bufs_kept hd hd').
    { intros HPN.
      exact (ZiHdKept.inflate_hm_bufs_kept _ _ _ _ _ _ _ _ _ _ EM7
               (LUX_HFIT _ _ _ _ _ _ _ z ist LRX5 INE5 ltac:(rewrite NTH5; reflexivity) (NZH HPN))
               (hshort_of_hrep20 _ _ _ _ (HREP7 HPN))). }
    assert (BKh : hp <> 0 -> ZtHrepP.bufs_kept hd hd').
    { intros HPN. destruct (BK7 HPN) as (K1 & K2 & K3 & _). exact (conj K1 (conj K2 K3)). }
    (* ---- what the call may write, as a library domain (libdomS: sc_out's payload is a scratch-tail block) ---- *)
    set (XL := fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL5) (inf_blks ist) a \/ (A2 + 16 <= a < A2 + 16 + oc)
                        \/ (hp <> 0 /\ ZtHrepP.hfp HA5 (is_head ist) hd' a)).
    assert (XDOM : PA_supdS.libdomS LA5 LBL5 XL).
    { intros a [Xs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|[Xo|(HPN & Xh)]]].
      - right; left. exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)|]. unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. clear - Xs EPV SBSZ. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
      - right; right. exists (p25, A2, 16400). split; [exact TL2| cbn [blk_addr blk_size fst snd]; clear - Xo OCR; lia].
      - right; left. destruct (HPF HPN) as [HR _].
        destruct (ZtHrepP.hfp_kept _ _ _ _ _ (BKh HPN) Xh) as (r & Hr & Rr).
        destruct (head_ranges_arena20 _ _ _ _ _ _ HR Hr) as (bq & Hbq & Ebq & Sbq).
        exists bq. split; [exact (LibRepP.pay_arena_sub _ _ Hbq)| clear - Rr Ebq Sbq; lia]. }
    (* ---- the preservation over the call (at sp = SPF) ---- *)
    assert (PR57o : rpres (ac_lb F ++ LA5 ++ LBL5) (ac_sp F) (fun a => XL a \/ ZdStmtDP.hook_XP a) m m7).
    { eapply rpres_weaken; [exact PR7| apply Z.le_refl| intros b0 Hb0; rewrite <- app_assoc; exact Hb0|].
      intros a [X|[X|[X|[X|X]]]]; [left; left; exact X| left; right; left; exact X| left; right; right; left; exact X| left; right; right; right; exact X| right; exact X]. }
    assert (PR57w : rpres (ac_lb F ++ LA5 ++ LBL5) (ac_sp F) (A_closeXP.lupXH (ac_lo F) (ac_sp F) XL) m m7).
    { eapply rpres_weaken; [exact PR57o| apply Z.le_refl| intros b0 Hb0; exact Hb0|]. intros a [X|X]; [left; right; exact X| right; exact X]. }
    (* ---- the slot re-filed and the header written back: LIBX at m7 ---- *)
    assert (KD : exists k, (k < 16)%nat /\ k <> N.to_nat slot) by (destruct (N.to_nat slot) as [|s']; [exists 1%nat| exists 0%nat]; clear; lia).
    destruct KD as (kd & Hkd & NEkd).
    assert (AG : forall a, (PDSL_STATICS <= a < PDSL_STATICS + 40)
                   \/ (ZtRepP.tfp (d_t d) LA5 HA5 a /\ (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA5 (is_head ist, hd')) -> ~ (fst r <= a < fst r + snd r)))
                   \/ (exists j, (j < 16)%nat /\ j <> N.to_nat slot /\ slot_fp (bmap (d_blocks d) LBL5) (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
                 m7 (wa a) = m (wa a)).
    { intros a Ha. pose proof ATOP_lo as AL'.
      assert (AR : 0 <= a < 2^64 /\ rclient_addr (ac_lb F ++ LA5 ++ LBL5) (ac_sp F) a /\ ~ ZdStmtDP.hook_XP a).
      { destruct Ha as [Ha|[[Ha _]|(j & Hj & NE & FPj)]].
        - unfold PDSL_STATICS in Ha. split; [clear - Ha; lia|]. split.
          + right; left. split; [clear - Ha; lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. clear - Ha. lia.
          + intros HX. unfold ZdStmtDP.hook_XP, PAEF_BLOCK in HX. clear - Ha HX. lia.
        - destruct (trep_fp _ _ _ _ _ TR5 Ha) as [IH|(b0 & Hb0 & R0)].
          + unfold ihdr_range, PDSL_STATICS in IH. split; [clear - IH; lia|]. split.
            * right; left. split; [clear - IH; lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. clear - IH. lia.
            * intros HX. unfold ZdStmtDP.hook_XP, PAEF_BLOCK in HX. clear - IH HX. lia.
          + apply lib_arena_sub in Hb0.
            assert (Hb0L : In b0 (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 Hb0L) as (R1 & R2 & R3 & R4 & R5).
            split; [clear - R0 R1 R3 R4 AH; lia|]. split; [right; right; exists b0; split; [exact Hb0L| exact R0]|].
            intros HX. pose proof (A_closeXP.hook_X_img a HX) as HI. clear - HI R0 R1 R5. lia.
        - destruct (slot_fp_domP srep_def srep_inf ZtRepP.trep ZtRepP.tfp m d (pws c) LA5 LBL5 HA5 j a LRX5 Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
          + assert (Hb0L : In b0 (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; right; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 Hb0L) as (R1 & R2 & R3 & R4 & R5).
            split; [clear - R0 R1 R3 R4 AH; lia|]. split; [right; right; exists b0; split; [exact Hb0L| exact R0]|].
            intros HX. pose proof (A_closeXP.hook_X_img a HX) as HI. clear - HI R0 R1 R5. lia.
          + assert (Hb0L : In b0 (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb0).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 Hb0L) as (R1 & R2 & R3 & R4 & R5).
            split; [clear - R0 R1 R3 R4 AH; lia|]. split; [right; right; exists b0; split; [exact Hb0L| clear - R0; lia]|].
            intros HX. pose proof (A_closeXP.hook_X_img a HX) as HI. clear - HI R0 R1 R5. lia. }
      destruct AR as (AR & RC & NH).
      refine (proj1 (PR57o a AR RC _)). intros [X|X]; [| exact (NH X)].
      destruct X as [Xs|[Xb|[Xo|(HPN & Xh)]]].
      - (* the stream's cells *)
        pose proof (LUX_APART_STRM m d (pws c) LA5 LBL5 HA5 st (ac_lb F) (N.to_nat slot) a LRX5 HP5 ND5 SLT' HLS5 ltac:(rewrite PWSL5; exact Xs)) as (NS & NT & NJ).
        destruct Ha as [Ha|[[Ha _]|(j & Hj & NE & FPj)]].
        + apply NS. unfold PDSL_STATICS in Ha |- *. clear - Ha. lia.
        + exact (NT Ha).
        + apply (NJ j Hj NE); [| exact FPj].
          exact (lux_words_same srep_def srep_inf ZtRepP.trep ZtRepP.tfp m d (pws c) LA5 LBL5 HA5 (N.to_nat slot) LRX5 SLT' ltac:(rewrite NTH5; discriminate) j Hj NE (slot_fp_some _ _ _ _ FPj)).
      - (* the stream's blocks *)
        assert (XFP : fp_blks (bmap (d_blocks d) LBL5) (obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) a) by (rewrite NTH5; exact Xb).
        pose proof (fun E => NEkd (eq_sym E)) as NEk'.
        destruct Ha as [Ha|[[Ha _]|(j & Hj & NE & FPj)]].
        + refine (proj1 (proj2 (LUX_APART_BLKS m d (pws c) LA5 LBL5 HA5 st (ac_lb F) (N.to_nat slot) kd a LRX5 HP5 ND5 SLT' Hkd NEk' XFP)) _).
          unfold PDSL_STATICS in Ha |- *. clear - Ha. lia.
        + exact (proj2 (proj2 (LUX_APART_BLKS m d (pws c) LA5 LBL5 HA5 st (ac_lb F) (N.to_nat slot) kd a LRX5 HP5 ND5 SLT' Hkd NEk' XFP)) Ha).
        + exact (proj1 (LUX_APART_BLKS m d (pws c) LA5 LBL5 HA5 st (ac_lb F) (N.to_nat slot) j a LRX5 HP5 ND5 SLT' Hj (fun E => NE (eq_sym E)) XFP) FPj).
      - (* the output buffer: sc_out's payload, a scratch-tail block *)
        assert (RT : blk_addr (p25, A2, 16400) <= a < blk_addr (p25, A2, 16400) + blk_size (p25, A2, 16400)) by (cbn; clear - Xo OCR; lia).
        destruct Ha as [Ha|[[Ha _]|(j & Hj & NE & FPj)]].
        + unfold PDSL_STATICS in Ha. clear - Ha Xo O5 OCR. lia.
        + destruct (trep_fp _ _ _ _ _ TR5 Ha) as [IH|(bq & Hbq & Rbq)].
          * unfold ihdr_range, PDSL_STATICS in IH. clear - IH Xo O5 OCR. lia.
          * exact (tail_apart_arena20 st (ac_lb F) LA5 LBL5 m _ bq a HP5 TL2 Hbq RT Rbq).
        + destruct (slot_fp_domP srep_def srep_inf ZtRepP.trep ZtRepP.tfp m d (pws c) LA5 LBL5 HA5 j a LRX5 Hj FPj) as [(b0 & Hb0 & R0)|(b0 & Hb0 & R0)].
          * exact (tail_apart_lbl20 st (ac_lb F) LA5 LBL5 m _ b0 a HP5 TL2 Hb0 RT R0).
          * exact (tail_apart_arena20 st (ac_lb F) LA5 LBL5 m _ b0 a HP5 TL2 Hb0 RT ltac:(clear - R0; lia)).
      - (* the header record inflate wrote back *)
        destruct (HPF HPN) as [HR HIn].
        destruct (ZtHrepP.hfp_kept _ _ _ _ _ (BKh HPN) Xh) as (r0 & Hr0 & Rr0).
        destruct (head_ranges_arena20 _ _ _ _ _ _ HR Hr0) as (bq & Hbq & Ebq & Sbq).
        destruct Ha as [Ha|[(Ha & NHR)|(j & Hj & NE & FPj)]].
        + pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                        ltac:(apply in_or_app; right; apply in_or_app; left; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ Hbq))) as (R1 & R2 & R3 & R4 & R5).
          unfold PDSL_STATICS in Ha. clear - Ha R1 R4 R5 Rr0 Ebq Sbq AL'. lia.
        + destruct Xh as (r1 & Hr1 & Rr1). exact (NHR (NZH HPN) r1 Hr1 Rr1).
        + apply (slot_not_tfp20 m d (pws c) LA5 LBL5 HA5 st (ac_lb F) j a LRX5 HP5 ND5 Hj FPj).
          exact (ZtHrepP.hfp_tfp _ _ _ _ _ _ (hd_lookup_In20 _ _ HIn) (ZtHrepP.hfp_kept _ _ _ _ _ (BKh HPN) Xh)). }
    (* ==== the D-state the site's post names: hd_put_sync (is_head ist) hd' ; the slot re-filed ==== *)
    set (T7 := if is_head ist =? 0 then d_t d else ZtLawsP.put_sync (d_t d) (is_head ist) hd') in *.
    set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
    set (d7 := sd_h (sd_t d6h T7) (set_nthN slot (d_h (sd_t d6h T7)) e1)) in *.
    (* ---- LIBX at m7: the slot re-filed over the grant, the header written back (lu_replace_hd) ---- *)
    assert (LRX7 : LIBX m7 d7 (pws c) LA5 (NL ++ LBL5) HA5).
    { assert (FRESH : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
      { intros b0 x Hb Hx E. pose proof (NBF b0 Hb) as B. pose proof (proj1 (di_ids _ DI5)) as FA. rewrite Forall_forall in FA.
        pose proof (FA x Hx) as X. rewrite E in X. clear - B X. lia. }
      assert (PERM' : Permutation (map fst nb ++ obj_blks (h_p (nth (N.to_nat slot) (d_h d) h_empty))) (obj_blks (h_p e1))).
      { rewrite NTH5. subst e1. cbn [h_p obj_blks]. exact PERM7. }
      assert (SR7 : slot_rep srep_def srep_inf m7 (bmap (nb ++ d_blocks d) (NL ++ LBL5)) HA5 LA5 pv e1).
      { unfold slot_rep. subst e1. cbn [h_kind h_p h_n kind_of hpP]. cbn [hpP] in PVP0. split; [reflexivity|]. split; [exact PVP0|].
        split; [exists sblk; split; [exact INsblk| split; [exact EPV| exact SBSZ]]|]. exact SREP7. }
      assert (APN : lib_payload (h_p e1) = true -> forall a, fp_strm pv a -> ZtRepP.tfp (d_t d) LA5 HA5 a -> False).
      { intros _ a FS TF.
        exact (proj1 (proj2 (LUX_APART_STRM m d (pws c) LA5 LBL5 HA5 st (ac_lb F) (N.to_nat slot) a LRX5 HP5 ND5 SLT' HLS5 ltac:(rewrite PWSL5; exact FS))) TF). }
      assert (NWD : h_p e1 <> None -> forall j, (j < 16)%nat -> j <> N.to_nat slot -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv).
      { intros _ j Hj NE Oj. rewrite <- PWSL5.
        exact (lux_words_same srep_def srep_inf ZtRepP.trep ZtRepP.tfp m d (pws c) LA5 LBL5 HA5 (N.to_nat slot) LRX5 SLT' ltac:(rewrite NTH5; discriminate) j Hj NE Oj). }
      assert (HDX : is_head ist <> 0 -> In (is_head ist) (map fst (zt_heads (d_t d)))
                      /\ (zt_ihdr (d_t d) = is_head ist -> In (is_head ist) (map fst (zt_ibufs (d_t d))))
                      /\ ZtLawsP.bufs_kept (hd_lookup (zt_heads (d_t d)) (is_head ist)) hd' /\ ZtRepP.head_rep m7 LA5 HA5 (is_head ist, hd')).
      { intros NZ. pose proof (HPNZ NZ) as HPN. destruct (HPF HPN) as [HR HIn].
        split; [exact HIn|]. split; [intros E; rewrite <- E; apply ZIV; rewrite E; exact NZ|]. split; [exact (BK7 HPN)|].
        exact (ZtHrepP.head_rep_of_hrep _ _ _ _ _ _ _ HR (HREP7 HPN) (BKh HPN)). }
      assert (VF : is_head ist <> 0 -> In (is_head ist) (map fst (zt_ibufs (d_t d))) /\ ZiHdKept.hfit hd').
      { intros NZ.
        pose proof (lux_slot_ok srep_def srep_inf ZtRepP.trep ZtRepP.tfp m d (pws c) LA5 LBL5 HA5 (N.to_nat slot) LRX5 SLT') as OK0.
        unfold zt_slot_ok in OK0. rewrite NTH5 in OK0. cbn [h_p] in OK0.
        destruct OK0 as ([Z0|(Gv & GF)] & _); [contradiction|]. split; [exact Gv|].
        exact (P_infpush_lib.hfit_bufs_kept20 _ _ GF (BK7 (HPNZ NZ))). }
      assert (ZOK7 : zt_slot_ok (if is_head ist =? 0 then d_t d else ZtLawsP.put_sync (d_t d) (is_head ist) hd') e1).
      { unfold zt_slot_ok. subst e1. cbn [h_p].
        split.
        2: { assert (ZCOK : InflateInvCall.zcall_ok (mkZCall inb oc z)).
             { destruct (LibRepCur_inf_cnt_r2 F d st m c slot z ist AOK MC5 SLT ltac:(rewrite NTH; reflexivity)) as (_ & _ & _ & _ & ZRG1 & ZRG2 & ZRG3 & ZRG4).
               unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
               assert (NIN32 : ZIface.zlength inb + 4 < 2 ^ 32)
                 by (pose proof NR as NR'; unfold nst in NR'; clear - NR'; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
               split; [exact IBY|]. split; [clear - NIN32; lia|].
               split; [clear - OCR; lia|]. exact (conj ZRG1 (conj ZRG2 (conj ZRG3 ZRG4))). }
             assert (NIN4 : ZIface.zlength (zc_input (mkZCall inb oc z)) + 4 < 2 ^ 32)
               by (pose proof NR as NR'; unfold nst in NR'; clear - NR'; cbn [zc_input];
                   cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
             exact (conj (InflateCarInflate.car_inflate ivar_16 _ _ _ _ _ _ _ _ eq_refl ZCOK NIN4 EM7 CAR5)
                     (conj (ZtKeepQ.ihm_carq _ _ _ _ _ _ _ _ _ _ _ _ EM7 CQ5)
                           (ZtKeepQ.ihm_carw _ _ _ _ _ _ _ _ _ _ _ _ EM7 (InflateW0Frame.w0_inflate_car _ _ _ _ _ _ _ _ _ _ _ EM7 eq_refl CAR5 (proj1 (proj2 (proj2 CW5))))
                              (* o15 (      's              ): CARw's fourth conjunct CARt at the result, by InflateTabsCall.inflate_hm_tabs *)
                              (proj2 (InflateCarTabs.cart_tabs _)
                                 (@InflateTabsCall.inflate_hm_tabs _ _ _ _ _ _ _ _ _ _ _ _ EM7
                                    (proj1 (InflateCarTabs.cart_tabs _) (proj2 (proj2 (proj2 CW5))))))
                              CW5))). }
        rewrite (ZtKeepI.ihm_head _ _ _ _ _ _ _ _ _ _ _ _ EM7).
        destruct (Z.eqb_spec (is_head ist) 0) as [E0|NZ0]; [left; exact E0| right].
        destruct (VF NZ0) as [Gv GF].
        unfold ZtLawsP.put_sync. cbn [zt_set_ibufs zt_set_heads zt_heads zt_ibufs].
        split; [apply zi_ib_update_keys_in; exact Gv| rewrite zi_hd_lookup_same; exact GF]. }
      pose proof (lu_replace_hd m m7 d (pws c) LA5 LBL5 HA5 (N.to_nat slot) e1 pv nb NL (is_head ist) hd' LRX5 SLT' IAP5 HDX LNB FRESH PERM' AG SR7 APN NWD
                    VF ZOK7 ltac:(LibRepP.btn) I) as LS.
      assert (LPS : length (pws c) = 16%nat) by (exact (lux_ps16 LRX5)).
      rewrite (PA_model.set_nth_nth_error (pws c) (N.to_nat slot) pv) in LS by (rewrite <- PWSL5; apply P_mut_lib.nth_error_nth'; rewrite LPS; exact SLT').
      eapply librepPx_ext; [| | | exact LS].
      - subst d7. cbn [d_h sd_h sd_t]. rewrite set_nthN_set_nth. reflexivity.
      - reflexivity.
      - reflexivity. }
    (* ---- the D-states ---- *)
    assert (DI6h : dinv d6h).
    { subst d6h. apply dinv_hookS; [exact DI5| |].
      - eapply ids_ok_grant20; [exact (di_ids _ DI5)| clear - AN6; lia| exact NBF| exact NBND].
      - unfold ZiStmt2DP.ZI2_TICKS in AN6. unfold ZIF_TICKS_r2 in RM. clear - AN6 RM. lia. }
    assert (DIp : dinv (sd_t d6h T7)) by (apply dinv_sd_t20; exact DI6h).
    assert (DI7 : dinv d7) by (subst d7 e1; apply ArmGrowP.hstore_dinv; [exact DIp| reflexivity| unfold K_INF; clear; lia| exact HNR]).
    assert (WF7 : vm_wf d7) by exact (di_wf _ DI7).
    assert (REL7 : vm_rel hpP (ac_pay F) (ac_cfg F) d7 c).
    { pose proof REL5' as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      subst d7. unfold vm_rel. cbn -[zlength hpP set_nthN].
      repeat (split; [assumption|]). split; [| split; assumption].
      rewrite set_nthN_set_nth. eapply hs_rel_sameS; [exact HSR| | exact NTH5| reflexivity| reflexivity| intros pv0 Hp; exact Hp].
      match goal with |- (_ < length ?h)%nat => change h with (d_h d) end. rewrite (vw_h_len _ WF5'). exact SLT'. }
    (* ---- V and the constants at m7 (the call writes no stack above SPF) ---- *)
    assert (LOSP : ac_lo F <= ac_sp F) by (clear - ALO; lia).
    assert (NXF : forall a, ac_lo F <= a -> ~ (XL a \/ ZdStmtDP.hook_XP a)).
    { intros a Ha [X|X].
      - destruct (A_closeXSP.xl_heapXS XL st (ac_lb F) LA5 LBL5 m HP5 XDOM a X) as [XH1 _]. clear - Ha XH1 CE. lia.
      - pose proof (A_closeXP.hook_X_img a X) as HI. clear - Ha HI CE AL. lia. }
    assert (V7 : VAT psegs m7 (ac_sp F + P_V_OFF) c).
    { unfold VAT in V5' |- *. eapply rpres_rw_cells; [exact PR57o| exact V5'| left; unfold P_V_OFF; clear - ALO; lia|].
      intros a Ha. apply NXF. unfold P_V_OFF in Ha. clear - Ha ALO. lia. }
    assert (BAND7 : PCONSTS_any F m7).
    { (* r2's band is two cell runs (PA_hnO.pconsts_rpresO: band A and the prime word) *)
      eapply pconsts_rpresO; [exact BAND5'| exact PR57o| unfold P_BAND_OFF; clear - ALO; lia| |].
      - intros a Ha Xa. apply (NXF a); [unfold P_BAND_OFF in Ha; clear - Ha ALO; lia| exact Xa].
      - intros a Ha Xa. apply (NXF a); [unfold P_PRIME_OFF in Ha; clear - Ha ALO; lia| exact Xa]. }
    (* ---- the scratch layer at m7: sc_out holds the output; its tail, sc_in and sc_dict are kept ---- *)
    assert (TAILK : forall bt a, In bt (scr_tail LA5) -> blk_addr bt <= a < blk_addr bt + blk_size bt -> ~ (A2 + 16 <= a < A2 + 16 + oc) ->
                      m7 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m7 (wa a) <> None)).
    { intros bt a Hbt Rbt NO.
      assert (HbtL : In bt (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 HbtL) as (R1 & R2 & R3 & R4 & R5).
      apply (PR57o a ltac:(clear - R1 R3 R4 Rbt AH; lia) ltac:(right; right; exists bt; split; [exact HbtL| exact Rbt])).
      intros [[Xs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|[Xo|(HPN & Xh)]]]|HX].
      - apply (tail_apart_arena20 st (ac_lb F) LA5 LBL5 m bt sblk a HP5 Hbt (LibRepP.pay_arena_sub _ _ INsblk) Rbt).
        unfold fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. clear - Xs EPV SBSZ. lia.
      - exact (tail_apart_lbl20 st (ac_lb F) LA5 LBL5 m bt blk0 a HP5 Hbt ltac:(eapply bmap_In; exact Hblk0) Rbt R0).
      - exact (NO Xo).
      - destruct (HPF HPN) as [HR _].
        destruct (ZtHrepP.hfp_kept _ _ _ _ _ (BKh HPN) Xh) as (r0 & Hr0 & Rr0).
        destruct (head_ranges_arena20 _ _ _ _ _ _ HR Hr0) as (bq & Hbq & Ebq & Sbq).
        exact (tail_apart_arena20 st (ac_lb F) LA5 LBL5 m bt bq a HP5 Hbt (LibRepP.pay_arena_sub _ _ Hbq) Rbt ltac:(clear - Rr0 Ebq Sbq; lia)).
      - pose proof (A_closeXP.hook_X_img a HX) as HI. clear - HI R1 R5 Rbt. lia. }
    assert (SCC7 : rw_cells psegs m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A35 + 16)); C8 (Z_to_bv 64 (A45 + 16))]).
    { eapply (PA_supd.rw_cells_agree' m m7); [exact SCC5|]. cbn [cells_size csize Nat.add]. intros a Ha.
      apply (A_closeXSP.pl_imgXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA5 LBL5 m m7 HP5 XDOM CE LOSP PR57w); clear - Ha;
        unfold ralloc_static, ZdStmtDP.hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS in *; lia. }
    assert (J17 : rw_cells psegs m7 (A1 + 16) [CB 8192 j15]).
    { eapply (PA_supd.rw_cells_agree' m m7); [exact J15|]. change (Z.of_nat (cells_size [CB 8192 j15])) with 8192. intros a Ha.
      apply (TAILK (p15, A1, 8208) a TL1); [cbn [blk_addr blk_size fst snd]; clear - Ha; lia| clear - Ha B12 OCR; lia]. }
    assert (TL3 : In (p35, A35, 32784) (scr_tail LA5)) by (rewrite TLS; left; reflexivity).
    assert (INs3 : In (p35, A35, 32784) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact TL3).
    assert (B23 : blk_addr (p25, A2, 16400) + blk_size (p25, A2, 16400) <= blk_addr (p35, A35, 32784)
                  \/ blk_addr (p35, A35, 32784) + blk_size (p35, A35, 32784) <= blk_addr (p25, A2, 16400)) by (apply APB; [exact INs2| exact INs3| discriminate]).
    cbn [blk_addr blk_size fst snd] in B23.
    assert (J37 : rw_cells psegs m7 (A35 + 16) [CB 32768 j35]).
    { eapply (PA_supd.rw_cells_agree' m m7); [exact J35|]. change (Z.of_nat (cells_size [CB 32768 j35])) with 32768. intros a Ha.
      apply (TAILK (p35, A35, 32784) a TL3); [cbn [blk_addr blk_size fst snd]; clear - Ha; lia| clear - Ha B23 OCR; lia]. }
    (* sc_out: the output, the junk after it (OUT7), the untouched rest of the buffer *)
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j25 [] [Z.to_nat oc; (16384 - Z.to_nat oc)%nat] J25
                  (split_sizes _ _ (ztonat_le_lit oc 16384 ltac:(rewrite nat16384; clear - OCR; clearbody oc; lia)))) as J25s.
    cbn [mk_CB_cells app] in J25s.
    destruct (proj1 (rw_cells_app psegs m (A2 + 16) [CB (Z.to_nat oc) (firstn (Z.to_nat oc) j25)] _) J25s) as [_ REST5].
    change (Z.of_nat (cells_size [CB (Z.to_nat oc) (firstn (Z.to_nat oc) j25)])) with (Z.of_nat (Z.to_nat oc + 0)) in REST5.
    rewrite Nat.add_0_r, Z2Nat.id in REST5 by (clear - OCR; lia).
    clear J25s.
    lazymatch type of REST5 with rw_cells _ _ _ [CB _ ?rb] => set (RB := rb) in REST5 end.
    assert (RS : Z.of_nat (cells_size [CB (16384 - Z.to_nat oc) RB]) = 16384 - oc).
    { cbn [cells_size csize]. rewrite ?Nat.add_0_r. rewrite Nat2Z.inj_sub by (apply ztonat_le_lit; rewrite nat16384; clear - OCR; lia).
      rewrite nat16384, Z2Nat.id by (clear - OCR; lia). reflexivity. }
    assert (REST7 : rw_cells psegs m7 (A2 + 16 + oc) [CB (16384 - Z.to_nat oc) RB]).
    { eapply (PA_supd.rw_cells_agree' m m7); [exact REST5|]. rewrite RS. intros a Ha.
      apply (TAILK (p25, A2, 16400) a TL2); [cbn [blk_addr blk_size fst snd]; clear - Ha OCR; lia| clear - Ha; lia]. }
    set (outl := zr_output zr) in *.
    assert (OL : 0 <= zlength outl <= oc) by (split; [apply zlength_nonneg'| exact ZOR]).
    assert (SZ1 : Z.of_nat (cells_size [CB (length outl) (to_bytes outl); CB (Z.to_nat (oc - zlength outl)) junk7]) = oc).
    { cbn [cells_size csize]. rewrite ?Nat.add_0_r. rewrite Nat2Z.inj_add, Z2Nat.id by (clear - OL; lia). unfold zlength in OL |- *. clear - OL. lia. }
    assert (ALL : rw_cells psegs m7 (A2 + 16) ([CB (length outl) (to_bytes outl); CB (Z.to_nat (oc - zlength outl)) junk7] ++ [CB (16384 - Z.to_nat oc) RB])).
    { apply (proj2 (rw_cells_app psegs m7 (A2 + 16) _ _)). split; [exact OUT7| rewrite SZ1; exact REST7]. }
    set (l12 := [CB (length outl) (to_bytes outl); CB (Z.to_nat (oc - zlength outl)) junk7] ++ [CB (16384 - Z.to_nat oc) RB]) in ALL.
    pose proof (rw_cells_merge psegs m7 (A2 + 16) [] l12 [] ltac:(rewrite app_nil_r; exact ALL)) as SCO7.
    assert (S12 : cells_size l12 = 16384%nat).
    { apply Nat2Z.inj. subst l12. cbn [app cells_size csize]. rewrite ?Nat.add_0_r.
      rewrite !Nat2Z.inj_add, Nat2Z.inj_sub by (apply ztonat_le_lit; rewrite nat16384; clear - OCR; lia).
      rewrite !nat16384, !Z2Nat.id by (clear - OL OCR; lia). unfold zlength in OL |- *. clear - OL OCR. lia. }
    rewrite S12 in SCO7.
    assert (EOK : forall f : zt -> bool, (forall t id g, f (ZtLawsP.put_sync t id g) = f t) -> f T7 = f (d_t d)).
    { intros f Hf. subst T7. destruct (is_head ist =? 0); [reflexivity| apply Hf]. }
    assert (SCR7 : scratch_ok m7 d7 LA5).
    { unfold scratch_ok. change (d_t d7) with T7.
      split; [rewrite (EOK zt_in_ok ltac:(intros; reflexivity)); exact T15|].
      split; [rewrite (EOK zt_out_ok ltac:(intros; reflexivity)); exact T25|].
      split; [rewrite (EOK zt_dict_ok ltac:(intros; reflexivity)); exact T35|].
      split; [rewrite (EOK zt_win_ok ltac:(intros; reflexivity)); exact T45|].
      exists LA05, p15, p25, p35, p45, A1, A2, A35, A45, j15, (cells_bytes l12), j35.
      split; [exact ELA5|]. split; [exact SCC7|]. split; [exact J17|]. split; [exact SCO7| exact J37]. }
    (* ---- MemInvPc at m7 (A_closeXSP: an allocating call that also writes sc_out) ---- *)
    assert (MC7 : MINVC F d7 st6 m7 c).
    { eapply (A_closeXSP.minvc_close_hookXS LIB hpP F d d7 st st6 m m7 XL c c LA5 LBL5 (NL ++ LBL5) errv7);
        [ exact V5' | exact REL5' | exact WF5' | exact CH5 | exact HP5 | exact PAY5 | exact CFG5 | exact IB15 | exact IB25 | exact IB35
        | exact UP5 | exact UR5 | exact SO5 | exact AOK | exact PR57w | exact XDOM | exact MI7 | exact ST7 | exact SO7 | rewrite app_assoc; exact HP7
        | exact AEF7 | exact ERR7 | exact AUX7 | exists HA5; exact LRX7 | exact SCR7 | exact V7 | exact REL7 | exact WF7
        | reflexivity | reflexivity | reflexivity | reflexivity | exact BAND7 ]. }
    assert (PR57 : presP F (winVP F) m m7) by (eapply (A_closeXSP.presP_supdXS F st LA5 LBL5 XL m m7); [exact HP5| exact AOK| exact PR57w| exact XDOM]).
    assert (CO7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { pose proof (proj1 (rw_cells_app psegs m7 _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A35 + 16)); C8 (Z_to_bv 64 (A45 + 16))]) SCC7) as [_ X7].
      pose proof (proj1 (rw_cells_app psegs m7 _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (A35 + 16)); C8 (Z_to_bv 64 (A45 + 16))]) X7) as [X7' _].
      replace (PDSL_STATICS + 16) with (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) by (cbn; clear; lia).
      exact X7'. }
    (* ==== the site's post ==== *)
    assert (MCX : MINVC F (let d2 := hd_put_sync_d_r2 (is_head ist) hd' d6h in sd_h d2 (set_nthN slot (d_h d2) e1)) st6 m7 c).
    { unfold hd_put_sync_d_r2. cbv zeta. subst d7 T7. revert MC7. unfold ZtLawsP.put_sync. cbv zeta.
      destruct (is_head ist =? 0); intros MC7; exact MC7. }
    exists u0, u1, u2, a1x, a2x, a3x, a4x, a5x, a6x, a7x, u3, u4, u5, u6, FR7, fc7, m7, nb, junk7.
    split; [reflexivity|]. split; [exact FRM7|]. split; [exact RCR|].
    split; [reflexivity|].
    split; [change (d_alloc_n d6h) with n6; unfold ZIF_TICKS_r2; unfold ZiStmt2DP.ZI2_TICKS in AN6; clear - AN6; lia|].
    split; [exact NBF|]. split; [exact NBND|].
    split; [exact MCX|]. split; [exact PR57|]. split; [exact CO7|].
    split; [exact ZCR|]. split; [exact ZOR|]. split; [exact OUTB|].
    destruct CUR7 as (NI7 & AI7 & NO7 & AO7).
    split; [exact NI7|]. split; [exact AI7|]. split; [exact NO7|]. split; [exact AO7|].
    exact OUT7.
  Qed.
End InfSiteProof.
