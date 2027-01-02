(*         (Part D, ZD_P_SMALLS,           ): the P twin of                 (                          +                  *.patch: the image's modules and names, the plain deflateResetKeep / deflateReset offsets, ZdReset2RawP.dr_lm2's struct-apart-from-the-config-table premise). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER B, part 2: deflateReset on the state deflateInit2_ hands it
   (ZdInitRstP.srep_atI: the reset-written fields still hold the grant's bytes) ends in the full srep_at.
   The proofs are ZdResetP.deflateResetKeep_gen (accepted branch) and ZdReset2P.dr_lm_part / deflateReset_stmtP0_ok
   (Z_OK branch), with srep_at at the entry read as srep_atI: deflateResetKeep moves srep_atI to srep_atI
   (ZdInitRstP.srepI_upd), lm_init moves it to srep_at (srepI_upd2), from the new state's invariants. The state passes
   deflateStateCheck (a hypothesis: deflateInit2_ set status = INIT_STATE). *)
(* zlib 1.4 (                 ; the P twin of                's 1.4 port, by three-way merge): the walks are
   ZdResetRawP / ZdReset2RawP's 1.4 ones and the rows are Api14's (deflateResetKeep14_m, deflateReset14_m), as in
   ZdResetP / ZdReset2P, whose 1.4 proofs these three follow line by line. STATEMENT CHANGES, each on a 1.4 code fact
   or the lead's 1.4 row:
   - rkI_gen: the row; the post's header pointer is 0 (1.4 deflateResetKeep stores gzhead := 0); a new premise
     `0 <= ds_strstart ds < 2^31` (1.4 reads strstart to store block_start, ZdResetRawP.rk_tail; in the init twin
     strstart is a grant byte field, 0 over the zeroed block; srep_at has this range, srep_atI does not);
   - drI_lm_part: the frame holds s2 (no free slot); lm_init14;
   - resetI: the row; the post's header pointer is 0; the strstart premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP F_memset.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdRepP ZdFrameP ZdSmallP ZdUpdP ZdCellsP ZdBrP
  ZdResetRawP ZdReset2RawP ZdResetP ZdReset2P ZdInitRstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitTrP.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     speed (             ,                 step 1): no zify_cheap_cleanup pass in lia *)
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
#[local] Abbreviation mem := (word -> option byte).

(* srep_def r14: each fact H : (0 < X /\ A) \/ B becomes H : 0 < X /\ dr_hide (..), so a plain lia keeps 0 < X *)
Local Ltac hide_disj :=
  repeat match goal with H : (0 < ?X /\ ?A) \/ ?B |- _ =>
           let P := fresh "POS" in
           assert (P : 0 < X /\ dr_hide ((0 < X /\ A) \/ B)) by (split; [clear - H; lia| exact H]);
           clear H; rename P into H end;
  repeat match goal with H : ?A \/ ?B |- _ => change (dr_hide (A \/ B)) in H end.
Local Ltac dlia := try unfold dr_hide in *; lia.
Local Ltac rw4 F WS S := apply cell_rw_C4 with (S := S) in F; [|exact WS|lia|unfold DS6p.ds6p_SIZE; lia|lia].

(*               (G08 speed,     ; proofs only, every statement unchanged): the 60-field splits carry each untouched
   struct field across the call's write set W by the GAP of W it lies in: one disjointness fact per gap [S + g1, S + g2),
   proved once (gapd), and one closed boolean per field (cell_munch_gap / gap_cell), instead of one lia per interval of W
   per field (the splits cost 13.1, 5.4 and 2.3 s u at zr13). *)
Lemma dfrom_sub_g : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n a' n' D H1 H2; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH _ _ _ _ D2 H1 H2)].
Qed.
Lemma cell_munch_gap : forall W (m m' : mem) S g1 g2 o w v,
  munch W m m' -> disjoint_from W (S + g1) (g2 - g1) -> 0 <= S -> S + 5968 <= 2^64 ->
  ((0 <=? g1) && (g2 <=? 5968) && (g1 <=? o) && (o + Z.of_nat w <=? g2))%bool = true ->
  MemRel.cell psegs m (S + o) w v -> MemRel.cell psegs m' (S + o) w v.
Proof.
  intros W m m' S g1 g2 o w v MU D SG0 SGH B C.
  rewrite !Bool.andb_true_iff, !Z.leb_le in B. destruct B as (((B1 & B2) & B3) & B4).
  eapply cell_munch; [exact C | exact MU | lia | lia |]. eapply dfrom_sub_g; [exact D | lia | lia].
Qed.
(* the field-by-field update premise as ONE structural conjunction (computed by a single cbn), in place of fields_upd's
   nth_error premise, which the 60-way destruct recomputed for every field (quadratic in the field count) *)
Fixpoint fupd_all (m m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: vs1, v' :: vs1' =>
      (MemRel.cell psegs m (A + o) w v -> MemRel.cell psegs m' (A + o) w v') /\ fupd_all m m' A L' vs1 vs1'
  | _, _, _ => False
  end.
Lemma fields_upd_all : forall (m m' : mem) A L vs vs',
  MemRel.fields psegs m A L vs -> fupd_all m m' A L vs vs' -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros [|v vs] [|v' vs'] HF HU;
    cbn [MemRel.fields fupd_all] in HF, HU |- *; try contradiction; try exact I.
  destruct HF as (C & HF). destruct HU as (U & HU). split; [exact (U C)| exact (IH vs vs' HF HU)].
Qed.
(* a write set's sub-footprint step [outside W' x -> outside W x] when every interval of W is one of W''s, syntactically:
   the conjuncts of the hypothesis close the goal's one by one (was tauto: 2.2 and 1.1 s u at zr13 on 11 intervals) *)
Local Ltac subo H := decompose [and] H; repeat match goal with |- _ /\ _ => split end; first [assumption | exact I].
Local Ltac gapd MU Sv g1 g2 prover :=
  lazymatch type of MU with munch ?W _ _ =>
    let G := fresh "GAP" in assert (G : disjoint_from W (Sv + g1) (g2 - g1)) by prover end.
Local Ltac gap_cell MU SG0 SGH C :=
  match goal with G : disjoint_from _ (_ + ?g1) (?g2 - _) |- _ =>
    apply (cell_munch_gap _ _ _ _ g1 g2 _ _ _ MU G SG0 SGH); [reflexivity | exact C] end.

(** the I-invariants after deflateResetKeep (ZdResetP.rk_fin_inv's twin) *)
Lemma rkI_fin_inv : forall ds z S p,
  dsk_rangesI ds -> dsizesUI ds -> dsk_bytes ds -> dsk_invI ds S p ->
  let d := rk_end ds z in dsk_rangesI d /\ dsizesUI d /\ dsk_bytes d /\ dsk_invI d S p.
Proof.
  intros ds z S p RG DZ DB DI. cbv zeta.
  destruct (rk_fin ds z) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17
                             & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & _).
  cbv zeta in *. pose proof DI as (WR & DIr). pose proof (rk_wrap_range _ WR) as RW.
  unfold dsk_rangesI, dsizesUI, dsk_bytes, dsk_invI in *.
  rewrite E1, E2, E4, E6, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E21, E22, E23, E24, E25.
  (*               (G08 speed): the rewritten equations and the other invariants out of lia's context (2.4 s u at zr13) *)
  split; [clear DZ DB DI DIr E1 E2 E4 E6 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E21 E22 E23 E24 E25;
          destruct (rk_wrap (ds_wrap ds) =? 2); repeat match goal with |- _ /\ _ => split end; lia|].
  split; [exact DZ|]. split; [exact DB|].
  split; [first [clear - RW; lia | lia]|]. exact DIr.
Qed.

(** zlib 1.4: ZdInitRstU.srepI_upd for a call that also clears gzhead (ZdResetU.srep_at_upd_gz0's twin): the struct's
    gzhead cell holds 0 and the model's header id is 0, whatever the entry's header pointer was *)
Lemma srepI_upd_gz0 : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_atI0 m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  zsrep m' pv S z' -> DS6p.ds6p_scalars m' S p (set_gzhead ds' 0) -> DS6p.ds6p_arrays m' S ds' -> DS6p.ds6p_pendA m' p ds' ->
  ds_gzhead ds' = 0 -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_rangesI ds' -> dsizesUI ds' -> dsk_bytes ds' -> dsk_invI ds' S p ->
  srep_atI m' L HA pv z' ds' S p 0.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP DH ZS' SC' AR' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold srep_atI. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [unfold gzh_addr; rewrite EG; reflexivity|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_headA; rewrite EH; eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [exact PB'|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

Section ResetI.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc).

  (** deflateResetKeep on an srep_atI0 state that passes deflateStateCheck (ZdResetP.deflateResetKeep_gen): _tr_init
      stores the six descriptor fields, so the post is the full-scalars srep_atI *)
  Lemma rkI_gen : forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo pv : Z) (z : zstrm) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z),
    srep_atI0 m L HA pv z ds S p gh -> deflateStateCheck ds = false -> 0 <= ds_strstart ds < 2^31 ->
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 256 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> ZdStmt2DP.stk_apart L pv ds lo sp ->
    evt psegs
      (fun ms' => let '(ds', zr) := deflateResetKeep14_m ds (mkZCall [] 0 z) in
         ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv ds) m (zr_rc zr)
           (fun m' => srep_atI m' L HA pv (zr_strm zr) ds' S p 0) ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m (seg_rom psegs)).
  Proof.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds S p gh SAt CHK SSR MI ST LOSP SP16 RA2 FRM SA.
    pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    pose proof (proj1 ST) as LO0.
    pose proof (stk_apart_ranges L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds S p BLK) as (bs & bw & bp & bh & bb & ER & ES & ES' & _ & _ & _ & _ & _ & _ & EBp & EB').
    pose proof (dsk_apart_all pv S p ds APt) as AP. cbv zeta in AP.
    destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
    pose proof DIv as (WRR & LVR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & HW0).
    unfold DS6p.ds6p_SIZE in *.
    destruct SC as ([[[[[e1 e2] e3] e4] e5] e6] & SC).
    pose proof (MemRel.fields_nth _ _ _ _ _ 0 0 8%nat (DSLayout.p_strm p) SC eq_refl eq_refl) as CSTRM.
    pose proof (MemRel.fields_nth _ _ _ _ _ 1 8 4%nat (ds_status (set_gzhead ds gh)) SC eq_refl eq_refl) as CST.
    unfold DPImg.psegs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    pose proof RG as RG0. unfold dsk_rangesI in RG.
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
    rewrite (drk_ok ds z CHK). cbv beta iota.
    (* the entry, the frame, the state checks: on to + 0x5c *)
    eapply (rk_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo pv S (ds_status ds) (Z_to_bv 64 AddrP.f_fa_zalloc_hook) (Z_to_bv 64 AddrP.f_fa_zfree_hook)
              MI ST ltac:(lia) PV0 PVH PV8 ltac:(lia) ltac:(lia) S8 PVS SS (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST)
              CSTRM CST SOK).
    intros m0 a2' a3' a4' MI0 ST0 FR0 MU0 WM0.
    (* srep_atI at m0 (only the frame changed), and the cells the body reads and writes *)
    assert (SAt1 : srep_atI0 m0 L HA pv z ds S p gh).
    { eapply srepI0_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; lia. }
    destruct SAt1 as (ZS1 & _ & _ & _ & _ & _ & SC1 & AR1 & _ & _ & _ & _ & _ & _ & _ & PB1 & _ & WR1 & _ & _).
    clear SC. destruct SC1 as ([[[[[f1 f2] f3] f4] f5] f6] & SC1).
    unfold zsrep, zsrep_hz in ZS1.
    destruct ZS1 as (ZST1 & ZAL1 & ZFR1 & ZOP1 & ZTI1 & ZTO1 & ZDT1 & ZAD1 & (ma & MA & ZMS1)
                     & (ni & ai & no & ao & rs & CN1 & CA1 & CO1 & CV1 & CR1) & _).
    destruct WR1 as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
    pose proof (MemRel.fields_nth _ _ _ _ _ 2 16 8%nat (DSLayout.p_pending_buf p) SC1 eq_refl eq_refl) as C16.
    pose proof (MemRel.fields_nth _ _ _ _ _ 1 8 4%nat (ds_status (set_gzhead ds gh)) SC1 eq_refl eq_refl) as C8s.
    pose proof (MemRel.fields_nth _ _ _ _ _ 4 32 8%nat (DSLayout.p_pending_buf p + ds_pending_out (set_gzhead ds gh)) SC1
                  eq_refl eq_refl) as C32.
    pose proof (MemRel.fields_nth _ _ _ _ _ 5 40 8%nat (ds_pending (set_gzhead ds gh)) SC1 eq_refl eq_refl) as C40.
    pose proof (MemRel.fields_nth _ _ _ _ _ 6 48 4%nat (ds_wrap (set_gzhead ds gh)) SC1 eq_refl eq_refl) as C48.
    pose proof (MemRel.fields_nth _ _ _ _ _ 10 76 4%nat (ds_last_flush (set_gzhead ds gh)) SC1 eq_refl eq_refl) as C76.
    unfold DPImg.psegs in C16, C8s, C32, C40, C48, C76.
    cbn [ds_status ds_pending_out ds_pending ds_wrap ds_last_flush set_gzhead] in C8s, C32, C40, C48, C76.
    apply CellBridge.cell_ro_cells_C8 in C16; [|lia|lia].
    apply cell_rw_C4 with (S := S) in C8s; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C8 with (S := S) in C32; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C8 with (S := S) in C40; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C4 with (S := S) in C48; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C4 with (S := S) in C76; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    (* zlib 1.4: the level and matches cells (read), the gzhead cell (cleared) *)
    pose proof (MemRel.fields_nth _ _ _ _ _ 33 196 4%nat (ds_level (set_gzhead ds gh)) SC1 eq_refl eq_refl) as C196.
    pose proof (MemRel.fields_nth _ _ _ _ _ 54 5928 4%nat (ds_matches (set_gzhead ds gh)) SC1 eq_refl eq_refl) as C5928.
    pose proof (MemRel.fields_nth _ _ _ _ _ 7 56 8%nat (ds_gzhead (set_gzhead ds gh)) SC1 eq_refl eq_refl) as C56.
    unfold DPImg.psegs in C196, C5928, C56.
    cbn [ds_level ds_matches ds_gzhead set_gzhead] in C196, C5928, C56.
    apply CellBridge.cell_ro_cells_C4 in C196; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in C5928; [|lia|lia].
    apply cell_rw_C8 with (S := S) in C56; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    (* on, to _tr_init's entry (ZdResetP.rk_body) *)
    eapply (rk_body _ m0 F fc ra sp gp tp t0 t1 t2 s1 a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo (bv_unsigned sp + -32) pv S (ds_wrap ds) (ds_level ds) (ds_matches ds) (Z_to_bv 64 (DSLayout.p_pending_buf p))
              _ _ _ _ _ _ _ _ _ _ (CK F fc) MI0 ST0 ltac:(clear - LOSP; lia) ltac:(clear - SPR; lia) PV0 PVH PV8
              ltac:(clear - IS; lia) SH S8 ltac:(clear - PVS; lia) ltac:(clear - SS; lia) A_zs ltac:(clear - WRR; lia)
              ltac:(clear - LVR; lia) C196 C5928 C56
              C16 ZTI1 ZTO1 ZMS1 ZDT1 ZAD1 C8s C32 C40 C48 C76).
    intros m1 t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' MI1 ST1 MU1 WM1 N1 N2 N3 N4 N5 N6 N7 N8 N9 N10 N11.
    (* the scalars of the state before _tr_init, at m1: six fields stored (1.4: gzhead too), the rest untouched *)
    assert (SCY : ds6u_scalarsI m1 S p (set_gzhead (rk_mid ds z) 0)).
    { clear - SC1 MU1 N6 N7 N8 N9 N10 N11 SS A_zs S0 SH LOSP SPR. exists (f1, f2, f3, f4, f5, f6).
      (*                rk_body's write set leaves the struct's gaps [0,8) [12,32) [64,76) [80,5968) *)
      assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
      gapd MU1 S 0 8 ltac:(cbn [disjoint_from]; clear - SS A_zs S0 SH LOSP SPR; repeat split; lia).
      gapd MU1 S 12 32 ltac:(cbn [disjoint_from]; clear - SS A_zs S0 SH LOSP SPR; repeat split; lia).
      gapd MU1 S 64 76 ltac:(cbn [disjoint_from]; clear - SS A_zs S0 SH LOSP SPR; repeat split; lia).
      gapd MU1 S 80 5968 ltac:(cbn [disjoint_from]; clear - SS A_zs S0 SH LOSP SPR; repeat split; lia).
      eapply fields_upd_all; [exact SC1 |].
      cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
      all: first [ exact I | intros C;
             first [ gap_cell MU1 SG0 SGH C
                   | eapply cell_mod; [apply rw_C4_cell; eassumption | rewrite ?Z.add_0_r; reflexivity]
                   | eapply cell_mod; [apply rw_C8_cell; eassumption | rewrite ?Z.add_0_r; reflexivity] ] ]. }
    (* the facts _tr_init and the return need, moved to m1 *)
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ FR0 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS SS LOSP SPR; repeat split; lia)) as FR1.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZST1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZST2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZAL1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZAL2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZFR1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZFR2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZOP1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZOP2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ CN1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CN2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ CA1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CA2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ CO1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CO2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ CV1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CV2.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ CR1 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CR2.
    pose proof (ds6u_arrays_munch _ m0 m1 S ds AR1 MU1
                  ltac:(cbn [disjoint_from]; clear - SS A_zs LOSP SPR; repeat split; lia)
                  ltac:(clear - IS; lia) ltac:(clear - SH; lia)) as AR2.
    pose proof (arr_munch _ m0 m1 _ 1 1%nat _ _ PB1 MU1
                  ltac:(cbn [disjoint_from]; rewrite Z.mul_1_l; clear - BS0 A_zb A_sb LOSP SPR; repeat split; lia)
                  ltac:(clear - IB; lia) ltac:(right; clear - BU; lia) eq_refl) as PB2.
    pose proof (wr_at_transport psegs m0 m1 _ _ WS1 WM1) as WS2.
    pose proof (wr_at_transport psegs m0 m1 _ _ WB1 WM1) as WB2.
    (* one write set from m: the stack below sp, the z_stream, the struct, the pending buffer *)
    assert (MUA : munch [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                         (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))] m m1).
    { apply (munch_trans _ m m0 m1).
      - eapply munch_weaken; [|exact MU0]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx LOSP.
        destruct Hx as (Hl & _). split; [lia | exact I].
      - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx LOSP.
        destruct Hx as (Hl & Hp & Hs & _). repeat split; lia. }
    pose proof (wmono_trans psegs m m0 m1 WM0 WM1) as WMA.
    assert (DW : disjoint_from [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                                (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                   (DSLayout.p_window p) (arr_len (ds_window ds)))
      by (cbn [disjoint_from]; clear - WS0 A_zw A_sw A_wb; repeat split; lia).
    assert (DP : disjoint_from [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                                (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                   (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)))
      by (cbn [disjoint_from]; clear - PS0 A_zp A_sp A_pb; repeat split; lia).
    assert (DH : disjoint_from [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                                (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                   (DSLayout.p_head p) (2 * arr_len (ds_head ds)))
      by (cbn [disjoint_from]; clear - HS0 A_zh A_sh A_hb; repeat split; lia).
    clear MU0 MU1 WM0 WM1 A_zw A_zp A_zh A_sw A_sp A_sh A_wp A_wh A_wb A_ph A_pb A_hb WS0 PS0 HS0 PVS
      ZST1 ZAL1 ZFR1 ZOP1 CN1 CA1 CO1 CV1 CR1 FR0 C16 C8s C32 C40 C48 C76.
    (*               (G08 speed,      ENGINE; proof only): the six struct cells the reset stored (N6 .. N11, already in
       SCY) lie in _tr_init's write set, so the call's post_call drops each of them after a FAILING slia (zr13 log: six
       "dropping hypothesis" notes inside this sentence, 35.0 s u). They are not used after the call: clear them first. *)
    clear N6 N7 N8 N9 N10 N11.
    (* and every arithmetic fact nothing after the call reads (the unfolded ranges, the unused invariant parts): each
       of post_call's transports runs an slia over the whole context *)
    clear RG WRR LVR PM2 HM2 WU IP PU IH HU HW0.
    clear SP16 RA2 ZAN ZFN SOK CHK SA BLK GZ ZS0 MA CSTRM CST.   (* mod / <> facts cost each slia most *)
    (* _tr_init *)
    call (ZdInitTrP.tr_init_evtI F fc m1 S p (set_gzhead (rk_mid ds z) 0) (arr_len (ds_pending_buf ds)));
      [reflexivity | exact SCY | exact AR2 | exact TL | exact PB2 | exact WS2 | exact WB2 | exact IS | exact SU | exact S8 | exact IB
      | exact BU | exact A_sb | clear - IW; lia | rewrite PSTRM; exact PV0 | rewrite PSTRM; exact PV8 | exact MI1
      | reflexivity | reflexivity |].
    match goal with H : DS6p.ds6p_scalars ?mm S p (tr_init _) |- _ => rename H into SCP; rename mm into m2 end.
    match goal with H : DS6p.ds6p_arrays m2 S (tr_init _) |- _ => rename H into ARP end.
    match goal with H : tree_lens (tr_init _) |- _ => rename H into TLP end.
    match goal with H : DS6p.ds6p_pendA m2 p (tr_init _) |- _ => rename H into PBP end.
    match goal with H : mem_inv psegs m2 |- _ => rename H into MI2 end.
    (* the z_stream at m2: the five stored scalars, the rest untouched *)
    assert (ZS2 : zsrep m2 pv S (mkZS 0 0 (if rk_wrap (ds_wrap ds) =? 2 then 0 else 1) Z_UNKNOWN MSG_NULL)).
    { unfold zsrep, zsrep_hz. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg].
      split; [exact ZST2|]. split; [exact ZAL2|]. split; [exact ZFR2|]. split; [exact ZOP2|].
      split; [exact N1|]. split; [exact N2|]. split; [exact N4|]. split; [exact N5|].
      split; [exists 0; split; [reflexivity | exact N3]|].
      split; [exists ni, ai, no, ao, rs; exact (conj CN2 (conj CA2 (conj CO2 (conj CV2 CR2))))|].
      clear - PV0 PV8 PVH. unfold Z_UNKNOWN. destruct (rk_wrap (ds_wrap ds) =? 2); repeat split; lia. }
    (* zlib 1.4: the cells the stores after _tr_init read and write, at m2 *)
    pose proof (wr_at_transport psegs m m2 _ _ (proj1 WRb) WMA) as WS3.
    pose proof (DS6p.ds6p_strstart _ _ _ _ SCP) as D172.
    pose proof (MemRel.fields_nth DPImg.psegs m2 S _ _ 54 5928 4%nat _ SCP eq_refl eq_refl) as D5928.
    pose proof (DS6p.ds6p_block_start _ _ _ _ SCP) as D152. pose proof (DS6p.ds6p_match_length _ _ _ _ SCP) as D160.
    pose proof (DS6p.ds6p_match_available _ _ _ _ SCP) as D168. pose proof (DS6p.ds6p_lookahead _ _ _ _ SCP) as D180.
    pose proof (DS6p.ds6p_prev_length _ _ _ _ SCP) as D184.
    unfold DPImg.psegs in D172, D5928, D152, D160, D168, D180, D184.
    change (ds_strstart (tr_init (set_gzhead (rk_mid ds z) 0))) with (ds_strstart ds) in D172.
    apply CellBridge.cell_ro_cells_C4 in D172; [|lia|lia].
    apply cell_rw_C4 with (S := S) in D5928; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C8 with (S := S) in D152; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C4 with (S := S) in D160; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C4 with (S := S) in D168; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C4 with (S := S) in D180; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    apply cell_rw_C4 with (S := S) in D184; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    (* the return: + 0x128, the six stores, the epilogue *)
    eapply evt_mono.
    { eapply (rk_tail m2 F fc ra sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _
                lo S (ds_strstart ds) _ _ _ _ _ _ _ MI2 ST1 ltac:(clear - LOSP; lia) ltac:(clear - IS; lia) SH S8 SS
                ltac:(clear - SSR; lia) FR1 D172 D5928 D152 D160 D168 D180 D184). }
    intros ms' (b1' & b2' & m3 & E & MU3 & WM3 & MI3 & ST3 & M1 & M2 & M3 & M4 & M5 & M6).
    assert (MUB : munch [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                         (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))] m m3).
    { apply (munch_trans _ m m2 m3); [exact MUA|].
      eapply munch_weaken; [|exact MU3]. intros xb Hx. cbn [outside] in Hx |- *. clear - Hx.
      destruct Hx as (_ & _ & Hs & _). repeat split; lia. }
    pose proof (wmono_trans psegs m m2 m3 WMA WM3) as WMB.
    unfold ZdStmt2DP.zd_ret. do 16 eexists.
    split; [exact E|]. split; [exact FRM|]. split; [cbn; unfold Z_OK; lia|].
    split.
    { eapply munch_weaken; [|exact MUB]. rewrite ER. intros xa Hx. cbn [app outside] in Hx |- *.
      unfold ZdStmtDP.ZSTRM_SIZE in Hx. destruct Hx as (H1 & H2 & _ & _ & _ & H6 & H7 & _).
      clear - H1 H2 H6 H7 ES ES' EBp EB'. unfold HOOK_HDR, DS6p.ds6p_SIZE in *. repeat split; lia. }
    split; [exact WMB|]. split; [exact MI3|]. split; [exact ST3|].
    (* srep_atI at the reset state (1.4: the header id and the gzhead cell are 0) *)
    cbn [zr_strm zret_of_cs].
    destruct (rk_fin ds z) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17
                               & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32).
    destruct (rkI_fin_inv ds z S p RG0 DZ DB8 DIv) as (RGd & DZd & DBd & DId).
    (* the z_stream, the arrays and the pending buffer at m3 (the six stores lie in the struct's scalars) *)
    pose proof (zsrep_munch _ m2 m3 pv S _ ZS2 MU3 WM3
                  ltac:(cbn [disjoint_from]; clear - A_zs; repeat split; lia)) as ZS3.
    pose proof (ds6u_arrays_munch _ m2 m3 S _ ARP MU3
                  ltac:(cbn [disjoint_from]; clear; repeat split; lia)
                  ltac:(clear - IS; lia) ltac:(clear - SH; lia)) as AR3.
    assert (PBQ : DS6p.ds6p_pendA m2 p ds) by exact PBP.
    pose proof (arr_munch _ m2 m3 _ 1 1%nat _ _ PBQ MU3
                  ltac:(cbn [disjoint_from]; rewrite Z.mul_1_l; clear - A_sb; repeat split; lia)
                  ltac:(clear - IB; lia) ltac:(right; clear - BU; lia) eq_refl) as PB3.
    (* the scalars at m3: matches, block_start, match_length, match_available, lookahead, prev_length stored *)
    assert (CM : MemRel.cell psegs m3 (S + 5928) 4 (rk_mt ds)).
    { clear - M1. unfold rk_mt. revert M1. destruct (ds_level ds =? 0); intros M1.
      - unfold sx32 in M1. apply rw_C4_cell in M1. eapply cell_mod; [exact M1 | apply swrap32_mod].
      - apply rw_C4_cell in M1. exact M1. }
    assert (CB : MemRel.cell psegs m3 (S + 152) 8 (ds_strstart ds mod 2 ^ 32)).
    { apply rw_C8_cell in M2. rewrite Z.mod_small by (clear - SSR; lia). exact M2. }
    assert (SCZ : forall D2, ds_strstart D2 = ds_strstart ds ->
              DS6p.ds6p_scalars m2 S p D2 -> DS6p.ds6p_scalars m3 S p (rk_post D2 (rk_mt ds))).
    { clear - MU3 CM CB M3 M4 M5 M6 S0 SH. intros D2 ES2 SC2. rewrite <- ES2 in CB.
      (*                rk_tail's write set leaves the gaps [0,152) [164,168) [172,180) [188,5928) [5932,5968) *)
      assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
      gapd MU3 S 0 152 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
      gapd MU3 S 164 168 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
      gapd MU3 S 172 180 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
      gapd MU3 S 188 5928 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
      gapd MU3 S 5932 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
      eapply fields_upd_all; [exact SC2 |].
      cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
      all: first [ exact I | intros C;
             first [ exact CM | exact CB
                   | gap_cell MU3 SG0 SGH C
                   | eapply cell_mod; [apply rw_C4_cell; eassumption | rewrite ?Z.add_0_r; reflexivity]
                   | eapply cell_mod; [apply rw_C8_cell; eassumption | rewrite ?Z.add_0_r; reflexivity] ] ]. }
    pose proof (SCZ (tr_init (set_gzhead (rk_mid ds z) 0)) eq_refl SCP) as SCQ.
    rewrite tr_init_gzhead, rk_post_gz in SCQ.
    eapply (srepI_upd_gz0 m m3 L HA pv z _ ds (rk_end ds z) S p gh _ SAt0 MUB WMB DW DP DH).
    +rewrite F32.
      assert (EZ : zstrm_of_cs (rk_cs z (if rk_wrap (ds_wrap ds) =? 2 then 0 else 1))
                   = mkZS 0 0 (if rk_wrap (ds_wrap ds) =? 2 then 0 else 1) Z_UNKNOWN MSG_NULL) by reflexivity.
      rewrite EZ. exact ZS3.
    +rewrite rk_end_gz. exact SCQ.
    +exact (arrays_post _ _ _ _ AR3).
    +exact PB3.
    +exact F26.
    +exact F22.
    +exact F23.
    +exact F24.
    +rewrite F25. reflexivity.
    +exact F27.
    +exact F28.
    +exact F29.
    +exact F30.
    +exact F31.
    +exact (tree_lens_post _ _ TLP).
    +exact RGd.
    +exact DZd.
    +exact DBd.
    +exact DId.
  Qed.

  (** from deflateReset + 0x18 with Z_OK: lm_init inline and the epilogue (ZdReset2P.dr_lm_part), from srep_atI to the
      full srep_at: lm_init writes strstart / lookahead / window_size, deflateResetKeep wrote pending / pending_out /
      bi_valid / bi_buf (the four equalities) *)
  Lemma drI_lm_part : forall (L : N -> option block) (HA : Z -> option Z) (m1 : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
      (lo pv : Z) (z1 : zstrm) (ds1 : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z),
    srep_atI m1 L HA pv z1 ds1 S p gh ->
    ds_pending ds1 = 0 -> ds_pending_out ds1 = 0 -> ds_bi_valid ds1 = 0 -> ds_bi_buf ds1 = 0 ->
    mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
    rw_cells psegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> frm0 fc ->
    ZdStmt2DP.stk_apart L pv ds1 lo sp ->
    ro_cells psegs m1 AddrP.d_configuration_table [CB 160 cfg_tab_bytes] ->
    evt psegs (ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv ds1) m1 0
                 (fun m' => srep_at m' L HA pv z1 (lm_init14 ds1) S p gh))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) fc None m1 (seg_rom psegs)).
  Proof.
    intros until gh. intros SAt EP0 EPO0 EBV0 EBB0 MI1 ST1 LOSP FR1 FRM SA CT1.
    pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    pose proof (proj1 ST1) as LO0.
    pose proof (stk_apart_ranges L pv ds1 S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds1 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (dsk_apart_all pv S p ds1 APt) as AP. cbv zeta in AP.
    destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
    pose proof DIv as (WRR & LVR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & HW0).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWL & EPL & EHL & EBL & EPBS).
    destruct WRb as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
    unfold DS6p.ds6p_SIZE in *. hide_disj.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (WSR : 2^9 <= ds_w_size ds1 <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; lia).
    assert (HSR : 2^8 <= ds_hash_size ds1 <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; lia).
    assert (LBP : 0 < ds_lit_bufsize ds1) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
    (* the cells dr_lm1 reads and writes, at m1 *)
    pose proof (DS6p.ds6p_w_size _ _ _ _ SC) as CW. pose proof (DS6p.ds6p_hash_size _ _ _ _ SC) as CH.
    pose proof (DS6p.ds6p_head _ _ _ _ SC) as CHD. pose proof (DS6p.ds6p_level _ _ _ _ SC) as CLV.
    pose proof (DSLayout.dsl_window_size DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                  _ _ _ _ SC) as CWS.
    cbn [ds_w_size ds_hash_size ds_window_size ds_level set_gzhead] in CW, CH, CWS, CLV.
    unfold DPImg.psegs in CW, CH, CHD, CWS, CLV.
    apply CellBridge.cell_ro_cells_C4 in CW; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CH; [|lia|lia].
    apply CellBridge.cell_ro_cells_C8 in CHD; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia].
    apply cell_rw_C8 with (S := S) in CWS; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    unfold DS6p.ds6p_headA, MemRel.cells, DPImg.psegs in HD.
    assert (CHL : rw_cells psegs m1 (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))
                    [C2 (Z_to_bv 64 (arr_get (ds_head ds1) (ds_hash_size ds1 - 1)))]).
    { eapply cell_rw_C2_in; [apply HD; lia | exact WH1 | lia | lia | lia]. }
    (* + 0x18 .. memset *)
    eapply (dr_lm1 _ m1 F fc gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
              (bv_unsigned sp + -32) pv S (ds_w_size ds1) (ds_hash_size ds1) (DSLayout.p_head p)
              _ _ MI1 PV0 PVH PV8 S0 SH S8 ltac:(lia) ltac:(lia) ltac:(lia) HM2 ltac:(lia)
              ltac:(clear - A_sh EHL; dlia) (proj1 ZST) CW CH CHD CWS CHL).
    intros m2 a3' a4' a5' MI2 MU2 WM2 CWS2 CHL2.
    (* memset(head, 0, 2 * (hash_size - 1)): head[0 .. hash_size - 2] as one byte block *)
    assert (HDP : MemRel.cells psegs m2 (DSLayout.p_head p) 2 2 (ds_hash_size ds1 - 1) (arr_get (ds_head ds1))).
    { intros i Hi. eapply cell_munch; [apply HD; clear - Hi EHL; lia | exact MU2 | clear - IH Hi; lia | clear - HU Hi EHL; lia |].
      cbn [disjoint_from]. clear - Hi A_sh EHL IH HU HSR. repeat split; dlia. }
    assert (HCB : rw_cells psegs m2 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                    [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size ds1 - 1)))))
                        (u16_bytes (arr_get (ds_head ds1)) (Z.to_nat (ds_hash_size ds1 - 1)))]).
    { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
      eapply wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM2] | lia ..]. }
    eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI2] |].
    intros ms3 (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m3 & E3 & MU3 & WM3 & MI3 & CB3).
    subst ms3. rewrite !unsigned_lit in MU3, CB3 by lia. change (0 mod 256) with 0 in CB3.
    rewrite ret_pc_even by (first [lia | reflexivity]).
    (* m1 -> m3 in one write set *)
    assert (MU13 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))] m1 m3).
    { apply (munch_trans _ m1 m2 m3).
      - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. subo Hx.
      - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. subo Hx. }
    pose proof (wmono_trans psegs m1 m2 m3 WM2 WM3) as WM13.
    pose proof (rw_cells_transport psegs _ m1 m3 _ _ FR1 MU13 WM13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS HS0 EHL LOSP SPR HSR; repeat split; dlia)) as FR3.
    assert (ST3 : stk psegs m3 lo (bv_unsigned sp + -32)).
    { eapply stk_transport_disjoint; [exact ST1 | exact MU13 | exact WM13 |].
      cbn [disjoint_from]. clear - SS HS0 EHL LOSP HSR. repeat split; dlia. }
    pose proof (ro_cells_transport psegs _ m1 m3 _ _ CLV MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CLV3.
    pose proof (ro_cells_transport psegs _ m1 m3 _ _ CT1 MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - IS IH HSR EHL; repeat split; dlia)) as CT3.
    pose proof (wr_at_transport psegs m1 m3 _ _ WS1 WM13) as WS3.
    (* the eleven fields dr_lm2 stores, at m3 *)
    pose proof (DS6p.ds6p_insert _ _ _ _ SC) as F1. pose proof (DS6p.ds6p_lookahead _ _ _ _ SC) as F2.
    pose proof (DS6p.ds6p_prev_length _ _ _ _ SC) as F3. pose proof (DS6p.ds6p_max_chain_length _ _ _ _ SC) as F4.
    pose proof (DS6p.ds6p_max_lazy_match _ _ _ _ SC) as F5. pose proof (DS6p.ds6p_good_match _ _ _ _ SC) as F6.
    pose proof (DS6p.ds6p_nice_match _ _ _ _ SC) as F7. pose proof (DS6p.ds6p_ins_h _ _ _ _ SC) as F8.
    pose proof (DS6p.ds6p_block_start _ _ _ _ SC) as F9. pose proof (DS6p.ds6p_match_length _ _ _ _ SC) as F10.
    pose proof (DS6p.ds6p_match_available _ _ _ _ SC) as F11. pose proof (DS6p.ds6p_strstart _ _ _ _ SC) as F12.
    (* zlib 1.4: matches (the layout's field 54 at 5928) is stored too *)
    pose proof (MemRel.fields_nth DPImg.psegs m1 S _ _ 54 5928 4%nat _ SC eq_refl eq_refl) as F13.
    cbn [ds_matches set_gzhead] in F13.
    unfold DPImg.psegs in F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13.
    assert (FS : forall o w v, MemRel.cell psegs m1 (S + o) w v -> 128 <= o -> o + Z.of_nat w <= 5968 ->
                   MemRel.cell psegs m3 (S + o) w v).
    { intros o w v C Ho Hw. eapply cell_munch; [exact C | exact MU13 | clear - S0 Ho; lia | clear - SH Hw Ho; lia |].
      cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR Ho Hw. repeat split; dlia. }
    apply FS in F1; [|lia|lia]. apply FS in F2; [|lia|lia]. apply FS in F3; [|lia|lia]. apply FS in F4; [|lia|lia].
    apply FS in F5; [|lia|lia]. apply FS in F6; [|lia|lia]. apply FS in F7; [|lia|lia]. apply FS in F8; [|lia|lia].
    apply FS in F9; [|lia|lia]. apply FS in F10; [|lia|lia]. apply FS in F11; [|lia|lia]. apply FS in F12; [|lia|lia].
    apply FS in F13; [|lia|lia].
    rw4 F2 WS3 S. rw4 F3 WS3 S. rw4 F4 WS3 S. rw4 F5 WS3 S. rw4 F6 WS3 S. rw4 F7 WS3 S. rw4 F8 WS3 S.
    rw4 F10 WS3 S.
    (* zlib 1.4 (plain image, as ZdReset2P): matches and insert as the one 8-byte block `sd zero,0(s2)` writes *)
    replace (S + 5932) with (S + 5928 + 4) in F1 by lia.
    pose proof (two_C4_CB8 m3 (S + 5928) _ _ F13 F1 ltac:(eapply wr_at_sub; [exact WS3 | lia ..]) ltac:(lia) ltac:(lia))
      as F131.
    (* zlib 1.4: slid's 4 bytes at S + 5960 (junk in the layout): some bytes, writable, outside the image *)
    assert (WSL : wr_at psegs m3 (S + 5960) 4) by (eapply wr_at_sub; [exact WS3 | lia ..]).
    destruct (junk_CB4 m3 (S + 5960) WSL ltac:(clear - IS; dlia)) as (jsl & HSL).
    apply cell_rw_C8 with (S := S) in F9; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    replace (S + 172) with (S + 168 + 4) in F12 by lia.
    pose proof (two_C4_CB8 m3 (S + 168) _ _ F11 F12 ltac:(eapply wr_at_sub; [exact WS3 | lia ..]) ltac:(lia) ltac:(lia))
      as F1112.
    (* + 0x6c .. the return *)
    eapply evt_mono.
    { eapply (dr_lm2 m3 F fc ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (DSLayout.p_head p)) b1 b2 b3 b4 b5 b6 b7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' lo S (ds_level ds1)
                _ _ _ _ _ _ _ _ _ _ jsl _ MI3 ST3 LOSP FR3 S0 SH S8 ltac:(clear - SS; dlia)
                ltac:(clear - IS; dlia) CLV3 ltac:(lia) CT3
                F131 HSL F2 F3 F4 F5 F6 F7 F8 F9 F10 F1112). }
    intros ms' P4. unfold dr_lm2_post in P4.
    destruct P4 as (c1 & c2 & c3 & c4 & c5 & c6 & c7 & m4 & E4 & MU4 & WM4 & MI4 & ST4
                    & GMI & GSL & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
    (* m1 -> m4 in one write set *)
    assert (MU14 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1));
                          (S + 128, S + 132); (S + 152, S + 156); (S + 152, S + 164); (S + 168, S + 176);
                          (S + 180, S + 196); (S + 204, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m1 m4).
    { apply (munch_trans _ m1 m3 m4).
      - eapply munch_weaken; [|exact MU13]. intros x Hx. cbn [outside] in Hx |- *. subo Hx.
      - eapply munch_weaken; [|exact MU4]. intros x Hx. cbn [outside] in Hx |- *. subo Hx. }
    pose proof (wmono_trans psegs m1 m3 m4 WM13 WM4) as WM14.
    unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', c1, c2, c3, c4, c5, c6, c7, t3', t4', t5', t6', fc, m4.
    split; [exact E4|]. split; [exact FRM|]. split; [lia|].
    split.
    { eapply munch_weaken; [|exact MU14]. rewrite ER. intros xa Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (_ & H2 & _ & _ & H5 & _ & _ & _).
      clear - H2 H5 ES ES' EHp EH' EHL HSR. unfold HOOK_HDR in *. repeat split; dlia. }
    split; [exact WM14|]. split; [exact MI4|]. split; [exact ST4|].
    (* srep_at at lm_init ds1 *)
    pose proof (rw_cells_transport psegs _ m2 m3 _ _ CWS2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CWS3.
    pose proof (rw_cells_transport psegs _ m3 m4 _ _ CWS3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - S0; repeat split; dlia)) as CWS4.
    apply rw_C8_cell in CWS4. apply rw_C4_cell in GSL, G2, G3, G4, G5, G6, G7, G8, G10. apply rw_C8_cell in G9.
    apply C8z_two_cells in GMI. destruct GMI as (GMT & G1). replace (S + 5928 + 4) with (S + 5932) in G1 by lia.
    apply C8z_two_cells in G11. destruct G11 as (G11 & G12). replace (S + 168 + 4) with (S + 172) in G12 by lia.
    pose proof (rw_cells_transport psegs _ m2 m3 _ _ CHL2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - HSR; repeat split; dlia)) as CHL3.
    pose proof (rw_cells_transport psegs _ m3 m4 _ _ CHL3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CHL4.
    pose proof (CB0_cells2 m3 (DSLayout.p_head p) (ds_hash_size ds1 - 1) CB3 ltac:(lia)) as Z3.
    rewrite lm_init14_set.
    eapply (srepI_upd2 m1 m4 L HA pv z1 z1 ds1 (lm_set14 ds1) S p gh _ SAt0 MU14 WM14).
    - cbn [disjoint_from]. clear - A_sw A_wh EHL HSR. repeat split; dlia.
    - cbn [disjoint_from]. clear - A_sp A_ph EHL HSR. repeat split; dlia.
    - eapply zsrep_munch; [exact ZS0 | exact MU14 | exact WM14 |]. cbn [disjoint_from]. clear - A_zs A_zh EHL HSR.
      repeat split; dlia.
    - (* the scalars: thirteen stored, the rest untouched *)
      clear - SC MU14 CWS4 GMT GSL G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 A_sh EHL S0 SH HSR.
      (*                MU14 leaves the struct's gaps [0,104) [112,128) [132,152) [164,168) [176,180) [196,204)
         [212,5928) [5936,5960) [5964,5968) (its two head intervals lie outside the struct: A_sh) *)
      assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
      (* created least-used first: gap_cell tries the newest gap fact first *)
      gapd MU14 S 5964 5968 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 164 168 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 176 180 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 196 204 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 112 128 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 5936 5960 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 132 152 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 212 5928 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 0 104 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      eapply fields_upd_all; [exact SC |].
      cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
      all: first [ exact I | intros C; first [ gap_cell MU14 SG0 SGH C | eapply cell_mod; [eassumption | reflexivity] ] ].
    - change (DS6p.ds6p_arrays m4 S ds1).
      eapply ds6u_arrays_munch; [exact AR | exact MU14 | | lia | lia]. cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR.
      repeat split; dlia.
    - change (DS6p.ds6p_pendA m4 p ds1). unfold DS6p.ds6p_pendA in *.
      eapply arr_munch; [exact PB | exact MU14 | | lia | right; lia | reflexivity].
      rewrite Z.mul_1_l. cbn [disjoint_from]. clear - A_sb A_hb EHL HSR. repeat split; dlia.
    - unfold DS6p.ds6p_headA, MemRel.cells, DPImg.psegs.
      change (ds_head (lm_set14 ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. intros i Hi.
      rewrite (clear_head_get (ds_head ds1) (ds_hash_size ds1) i ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (Z.lt_ge_cases i (ds_hash_size ds1 - 1)) as [Hl|Hg].
      + eapply cell_munch; [apply Z3; lia | exact MU4 | lia | lia |].
        cbn [disjoint_from]. clear - Hi Hl A_sh EHL S0 SH HSR IH HU. repeat split; dlia.
      + replace i with (ds_hash_size ds1 - 1) by lia. exact (rw_C2z_cell m4 _ CHL4).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - change (ds_head (lm_set ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (tree_lens_lm14 ds1 TL).
    - unfold dsk_rangesI in RG. unfold dsk_ranges. cbn -[arr_fill arr_set Z.pow]. lia.
    - unfold dsizesP. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
    - unfold dsk_bytes in DB8 |- *. cbn -[arr_fill arr_set Z.pow]. exact DB8.
    - unfold dsk_inv. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end;
        first [assumption | lia | match goal with H : _ /\ dr_hide ?D |- ?D => exact (proj2 H) end].
  Qed.

  (** deflateReset on an srep_atI0 state that passes deflateStateCheck, from its entry (ZdReset2P.deflateReset_stmtP0_ok's
      Z_OK branch): the full srep_at of the model's result *)
  Lemma resetI : forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo pv : Z) (z : zstrm) (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z),
    srep_atI0 m L HA pv z ds S p gh -> deflateStateCheck ds = false -> 0 <= ds_strstart ds < 2^31 ->
    ZdStmt2DP.zd_pre m lo sp ra fc -> ZdStmt2DP.stk_apart L pv ds lo sp ->
    ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytes] -> ATOP <= lo -> (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
    evt psegs
      (fun ms' => let '(ds', zr) := deflateReset14_m ds (mkZCall [] 0 z) in
         ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv ds) m (zr_rc zr)
           (fun m' => srep_at m' L HA pv (zr_strm zr) ds' S p 0) ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrP.f_deflateReset) fc None m (seg_rom psegs)).
  Proof.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds S p gh SAt CHK SSR (MI & ST & LOSP & SP16 & RA2 & FRM) SA CT ATL PVI.
    unfold ZdStmtDP.ZD_STACK_P in LOSP.
    pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof DIv as (WRR & LVR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & HW0).
    pose proof (stk_apart_ranges L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    unfold DS6p.ds6p_SIZE in *. hide_disj.
    (* the table, read after deflateResetKeep's stores: none of them reaches .data.rel.ro *)
    assert (DT : forall hi, disjoint_from (ZdStmt2DP.strm_ivls L pv ds ++ [(lo, hi)]) AddrP.d_configuration_table
                              (Z.of_nat (cells_size [CB 160 cfg_tab_bytes]))).
    { (* r14b: the blocks, whole, lie outside the image (dsk_bout) *)
      intros hi. unfold ZdStmt2DP.strm_ivls. cbn [app disjoint_from]. simpl_sizes.
      split; [unfold ZdStmtDP.ZSTRM_SIZE; clear - PVI; dlia|].
      apply disjoint_out_img; [exact (blk_ivls_out L ds S p BLK)| lia| lia|].
      cbn [disjoint_from]. clear - ATL AL. split; [dlia| exact I]. }
    (* the frame, and deflateResetKeep called inside it *)
    eapply (dr_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
              MI ST ltac:(lia)).
    intros m0 MI0 ST0 FR0 MU0 WM0.
    assert (SRm0 : srep_atI0 m0 L HA pv z ds S p gh).
    { eapply srepI0_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia. }
    assert (SA0 : ZdStmt2DP.stk_apart L pv ds lo (Z_to_bv 64 (bv_unsigned sp + -32))).
    { eapply stk_apart_mono; [exact SA | rewrite unsigned_lit by lia; lia]. }
    eapply evt_cut.
    { exact (rkI_gen L HA m0 F fc (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c)))
               (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv z ds S p gh SRm0 CHK SSR MI0
               ltac:(rewrite unsigned_lit by lia; exact ST0) ltac:(rewrite unsigned_lit by lia; lia)
               ltac:(rewrite unsigned_lit by lia; clear - SP16; Z.div_mod_to_equations; lia)
               ltac:(rewrite unsigned_lit by lia; reflexivity) FRM SA0). }
    intros ms1 POST1.
    rewrite (ZdResetP.drk_ok ds z CHK) in POST1. rewrite (dr14_ok ds z CHK). cbv beta iota in POST1 |- *.
    destruct POST1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m1
                       & E1 & FRM1 & RCR & MU1 & WM1 & MI1 & ST1 & SR1).
    subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
    rewrite unsigned_lit in MU1, ST1 by lia.
    destruct (ZdResetP.rk_fin ds z) as (_ & EP0 & EPO0 & _ & _ & EBV0 & EBB0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                        & _ & _ & _ & _ & _ & _ & _ & _ & F27 & F28 & F29 & F30 & F31 & _).
    cbv zeta in EP0, EPO0, EBV0, EBB0, F27, F28, F29, F30, F31.
    pose proof (strm_ivls_blks L pv ds (ZdResetP.rk_end ds z) F27 F28 F29 F30 F31) as EIV.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ FR0 MU1 WM1
                  ltac:(apply disj_app; [eapply dr_apart_disj; [exact SA | lia | simpl_sizes; lia]
                                        | cbn [disjoint_from]; simpl_sizes; split; [lia | exact I]])) as FR1.
    pose proof (ro_cells_transport psegs _ m m0 _ _ CT MU0
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - ATL AL LOSP; split; [lia | exact I])) as CT0.
    pose proof (ro_cells_transport psegs _ m0 m1 _ _ CT0 MU1 (DT _)) as CT1.
    rewrite (lm14_strm (ZdResetP.rk_end ds z)).
    replace (zr_rc (zret_of_cs (ds_strm (ZdResetP.rk_end ds z)) Z_OK)) with 0 by reflexivity.
    remember (ZdResetP.rk_end ds z) as ds1 eqn:Eds1.
    eapply evt_mono.
    { exact (drI_lm_part L HA m1 F fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' _ lo pv _ ds1 S p 0 SR1 EP0 EPO0 EBV0 EBB0 MI1 ST1 ltac:(lia) FR1 FRM1
               ltac:(unfold ZdStmt2DP.stk_apart; rewrite EIV; exact SA) CT1). }
    intros ms' (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & fc'' & m4
                & E4 & FRM4 & RC4 & MU4 & WM4 & MI4 & ST4 & SR4).
    unfold ZdStmt2DP.zd_ret. exists u0, u1, u2, d1, d2, d3, d4, d5, d6, d7, u3, u4, u5, u6, fc'', m4.
    split; [exact E4|]. split; [exact FRM4|]. split; [exact RC4|].
    split.
    { rewrite EIV in MU4. apply (munch_trans _ m m1 m4); [| exact MU4].
      apply (munch_trans _ m m0 m1).
      - eapply munch_weaken; [|exact MU0]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
        destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
      - eapply munch_weaken; [|exact MU1]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
        destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & Hl & _). clear - H1 H2 H3 H4 H5 H6 Hl LOSP.
        repeat split; first [assumption | lia]. }
    split; [exact (wmono_trans psegs m m1 m4 (wmono_trans psegs m m0 m1 WM0 WM1) WM4)|].
    split; [exact MI4|]. split; [exact ST4|]. exact SR4.
  Qed.
End ResetI.
