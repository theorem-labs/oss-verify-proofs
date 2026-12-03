(*         (Part D, ZD_P_SMALLS,           ): ZdStmt2DP.deflateGetDictionary_stmtP for ZdRepP.srep_def0, the twin of
   DU/Zd/ZdDictU (            's;                          ): ZdDictRawP's walks (entry and state check, len and the
   copy with DP/F_memcpy's contract, *dictLength and the return), the window's bytes read from srep_def0's DS6p window
   cells, and the model DeflateApi2.deflateGetDictionary_m. The call writes nothing of the stream, so srep_def0 stays
   (ZdUpdP.srep_at_munch_off). ZdLiftP carries the theorem to the twin srep_def. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdRepP ZdFrameP ZdUpdP ZdDictRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the model *)

Lemma gdm_bad : forall ds, deflateStateCheck ds = true -> deflateGetDictionary_m ds = (Z_STREAM_ERROR, []).
Proof. intros ds C. unfold deflateGetDictionary_m. rewrite C. reflexivity. Qed.

Lemma gdm_ok : forall ds, deflateStateCheck ds = false ->
  deflateGetDictionary_m ds
  = (Z_OK, arr_slice (ds_window ds) (ds_strstart ds + ds_lookahead ds - Z.min (ds_strstart ds + ds_lookahead ds) (ds_w_size ds))
                     (Z.min (ds_strstart ds + ds_lookahead ds) (ds_w_size ds))).
Proof. intros ds C. unfold deflateGetDictionary_m. rewrite C. reflexivity. Qed.

(* ===================================================================== *)
(** ** byte blocks *)

(** a one-byte E1 cell as a byte block *)
Lemma byte_of_cell : forall (m : mem) a v, MemRel.cell psegs m a 1 v -> 0 <= a -> a + 1 <= 2^64 ->
  bytes_at psegs m a [Z_to_bv 8 v].
Proof.
  intros m a v C H0 H1. apply CellBridge.cell_ov in C.
  apply (CellBridge.ov_bytes_at psegs m [Z_to_bv 8 v] a H0 ltac:(cbn; lia)). exact C.
Qed.

(** a slice of the window's byte cells as one byte block *)
Lemma win_bytes : forall (m : mem) P (w : arr) n off,
  (forall i, 0 <= i < arr_len w -> MemRel.cell psegs m (P + 1 * i) 1 (arr_get w i)) ->
  0 <= off -> off + Z.of_nat n <= arr_len w -> 0 <= P -> P + arr_len w <= 2^64 ->
  bytes_at psegs m (P + off) (to_bytes (arr_slice_nat w off n)).
Proof.
  intros m P w n. induction n as [|n IH]; intros off C H0 H1 HP HPw.
  - cbn. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [arr_slice_nat]. unfold to_bytes. cbn [map].
    change (Z_to_bv 8 (arr_get w off) :: map (Z_to_bv 8) (arr_slice_nat w (off + 1) n))
      with ([Z_to_bv 8 (arr_get w off)] ++ map (Z_to_bv 8) (arr_slice_nat w (off + 1) n)).
    apply (proj2 (bytes_at_app psegs m (P + off) _ _)). split.
    + apply byte_of_cell; [replace (P + off) with (P + 1 * off) by lia; apply C; lia | lia | lia].
    + cbn [length]. replace (P + off + Z.of_nat 1) with (P + (off + 1)) by lia. apply IH; [exact C | lia | lia | lia | lia].
Qed.

(** a byte block cut in two, and put back *)
Lemma rw_CB_split : forall (m : mem) a n1 n2 l, rw_cells psegs m a [CB (n1 + n2) l] ->
  rw_cells psegs m a [CB n1 (firstn n1 l)] /\ rw_cells psegs m (a + Z.of_nat n1) [CB n2 (skipn n1 l)].
Proof.
  intros m a n1 n2 l ((WF & B) & W). cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF, B, W.
  rewrite app_nil_r in B. rewrite Nat.add_0_r in W. destruct WF as (WL & _).
  rewrite <- (firstn_skipn n1 l) in B. apply (proj1 (bytes_at_app psegs m a _ _)) in B. destruct B as (B1 & B2).
  rewrite firstn_length_le in B2 by lia.
  split; (split; [split|]).
  - cbn [cells_wf cell_wf]. rewrite firstn_length_le by lia. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B1.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W as (W0 & W1 & _). eapply wr_at_sub; [exact W | lia ..].
  - cbn [cells_wf cell_wf]. rewrite skipn_length. split; [lia | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B2.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W as (W0 & W1 & _). eapply wr_at_sub; [exact W | lia ..].
Qed.

Lemma rw_CB_join : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1] -> rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegs m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

(** the empty prefix *)
Lemma rw_CB0_cons : forall (m : mem) a n l, rw_cells psegs m a [CB n l] -> rw_cells psegs m a [CB 0 []; CB n l].
Proof.
  intros m a n l H. apply rw_CB_join; [| rewrite Z.add_0_r; exact H].
  pose proof H as ((_ & B) & W). pose proof W as (W0 & W1 & _).
  split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn in *; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Lemma rw_CB0 : forall (m : mem) a, 0 <= a <= 2^64 -> rw_cells psegs m a [CB 0 []].
Proof.
  intros m a H. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Lemma slice_bytes : forall (w : arr) n off, (forall i, off <= i < off + Z.of_nat n -> 0 <= arr_get w i < 256) ->
  Forall (fun b => 0 <= b < 256) (arr_slice_nat w off n).
Proof.
  intros w n. induction n as [|n IH]; intros off H; cbn [arr_slice_nat]; constructor.
  - apply H. lia.
  - apply IH. intros i Hi. apply H. lia.
Qed.

(** two ranges apart, from "no address of the first is in the second" *)
Lemma apart_pt : forall lo1 hi1 lo2 hi2, lo1 < hi1 -> lo2 < hi2 -> (forall a, lo1 <= a < hi1 -> ~ (lo2 <= a < hi2)) ->
  hi1 <= lo2 \/ hi2 <= lo1.
Proof.
  intros lo1 hi1 lo2 hi2 H1 H2 H. destruct (Z_le_gt_dec hi1 lo2); [left; lia|].
  destruct (Z_le_gt_dec hi2 lo1); [right; lia|]. exfalso. apply (H (Z.max lo1 lo2)); lia.
Qed.

(** a disjunction kept out of lia's sight; [dlia] opens them after a [clear -] *)
Definition gd_hide (P : Prop) : Prop := P.
(* r14: the outside-image facts keep r9's positivity, made explicit before they are hidden *)
Local Ltac hide_disj :=
  repeat match goal with H : (0 < ?X /\ ?A) \/ ?B |- _ =>
           let P := fresh "POS" in
           assert (P : 0 < X /\ gd_hide ((0 < X /\ A) \/ B)) by (split; [clear - H; lia| exact H]);
           clear H; rename P into H end;
  repeat match goal with H : ?A \/ ?B |- _ => change (gd_hide (A \/ B)) in H end.
Local Ltac dlia := try unfold gd_hide in *; lia.

(* ===================================================================== *)
(** ** deflateGetDictionary_stmtP *)

Theorem deflateGetDictionary_stmtP0_ok : ZdStmt2DP.deflateGetDictionary_stmtP srep_def0.
Proof.
  unfold ZdStmt2DP.deflateGetDictionary_stmtP, ZdStmt2DP.zd_pre, ZdStmt2DP.P_DEFLATEGETDICTIONARY.
  intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv dp lp dcap z ds junk jl SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA DST DCR DP0 LPC LP4 DPS LPS PREM DLS GD.
  unfold ZdStmtDP.ZD_STACK_P in LOSP.
  destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  (* r15: the window slice's end from patch 13x's premise and high_water <= window_size (dsk_inv no longer has the sum) *)
  assert (SLR' : ds_strstart ds + ds_lookahead ds <= ds_window_size ds) by (clear - GD HWR; lia).
  clear SLR. rename SLR' into SLR.
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof RG as (STR & PEN0 & _).
  pose proof (proj1 ST) as LO0.
  pose proof (stk_apart_ranges L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
  pose proof BLK as ((bs & LS & ES & RS) & (iw & EWi & (bw & LW & EWa & RW)) & (ip & EPi & (bp & LP & EPa & RP))
                     & (ih & EHi & (bh & LH & EHa & RH)) & (ib & EBi & (bb & LB & EBa & RB)) & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  pose proof (rw_cells_bound _ _ _ _ DST) as DSTB. cbn [cells_size csize] in DSTB.
  pose proof (rw_cells_bound _ _ _ _ LPC) as LPCB. cbn [cells_size csize] in LPCB.
  unfold DS6p.ds6p_SIZE, HOOK_HDR in *.
  assert (WSR : 2^9 <= ds_w_size ds <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; lia).
  assert (HSR : 2^8 <= ds_hash_size ds <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; lia).
  assert (LBR : 2^7 <= ds_lit_bufsize ds <= 2^15) by (rewrite ELB; split; apply Z.pow_le_mono_r; lia).
  hide_disj.
  (* the dictionary and dictLength miss the stream's memory *)
  assert (DB : LibInvD.def_blks ds = [ds_self_blk ds; iw; ip; ih; ib])
    by (unfold LibInvD.def_blks; rewrite EWi, EPi, EHi, EBi; reflexivity).
  assert (APB : forall b blk, In b (LibInvD.def_blks ds) -> L b = Some blk -> 0 < blk_size blk ->
            (dp + dcap <= blk_addr blk \/ blk_addr blk + blk_size blk <= dp)
            /\ (lp + 4 <= blk_addr blk \/ blk_addr blk + blk_size blk <= lp)).
  { intros b blk Hb Hl Hs. split; apply apart_pt; try lia; intros a Ha Hin;
      apply (proj2 (PREM a ltac:(lia))); exists b, blk; auto. }
  assert (APZ : (dp + dcap <= pv \/ pv + 112 <= dp) /\ (lp + 4 <= pv \/ pv + 112 <= lp)).
  { split; apply apart_pt; try lia; intros a Ha Hin;
      apply (proj1 (PREM a ltac:(lia))); unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream; lia. }
  destruct (APB (ds_self_blk ds) bs ltac:(rewrite DB; repeat first [apply in_eq | apply in_cons]) LS ltac:(clear - ES RS; lia)) as (APS1 & APS2).
  destruct (APB iw bw ltac:(rewrite DB; repeat first [apply in_eq | apply in_cons]) LW ltac:(clear - EWa RW EWL WSR; lia)) as (APW1 & APW2).
  destruct (APB ip bp ltac:(rewrite DB; repeat first [apply in_eq | apply in_cons]) LP ltac:(clear - EPa RP EPL WSR; lia)) as (APP1 & APP2).
  destruct (APB ih bh ltac:(rewrite DB; repeat first [apply in_eq | apply in_cons]) LH ltac:(clear - EHa RH EHL HSR; lia)) as (APH1 & APH2).
  destruct (APB ib bb ltac:(rewrite DB; repeat first [apply in_eq | apply in_cons]) LB ltac:(clear - EBa RB EBL LBR; lia)) as (APQ1 & APQ2).
  destruct APZ as (APZ1 & APZ2).
  clear APB PREM.
  hide_disj.
  (* srep_def after a write set that misses the stream *)
  assert (KEEP : forall (m' : mem) W, munch W m m' -> wmono psegs m m' ->
            disjoint_from W pv 112 -> disjoint_from W S 5968 ->
            disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
            disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
            disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
            disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
            srep_def0 m' L HA pv z ds).
  { intros m' W MU' WM' D1 D2 D3 D4 D5 D6. exists S, p, gh. eapply srep_at_munch_off; eassumption. }
  pose proof (DS6p.ds6p_strm _ _ _ _ SC) as CSTRM. pose proof (DS6p.ds6p_status _ _ _ _ SC) as CST.
  unfold DPImg.psegs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
  apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
  assert (ZAN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
  assert (ZFN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
  assert (CHKd : deflateStateCheck ds = true \/ deflateStateCheck ds = false) by (destruct (deflateStateCheck ds); auto).
  destruct CHKd as [CHK|CHK].
  - (* a rejected state: Z_STREAM_ERROR, nothing written but the frame *)
    rewrite (gdm_bad ds CHK). cbv beta iota.
    assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
    eapply evt_mono.
    { exact (gd_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv S (ds_status ds) dp lp _ _ MI ST ltac:(lia) PV0 PVH PV8 S0 SH S8
               ltac:(clear - PVS; dlia) ltac:(clear - SS; dlia) (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST NOK STR). }
    intros ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & ST').
    unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc, m'.
    split; [exact E|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; lia|].
    split.
    { eapply munch_weaken; [|exact MU']. intros x Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (_ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I]. }
    split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|].
    split.
    { apply (KEEP m' _ MU' WM'); cbn [disjoint_from]; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia. }
    split.
    { change (Z_STREAM_ERROR =? Z_OK) with false. cbv iota.
      eapply rw_cells_transport; [exact LPC | exact MU' | exact WM' |].
      cbn [disjoint_from]. simpl_sizes. clear - LPS LOSP. repeat split; dlia. }
    split; [unfold Prelim.zlength; cbn; lia|]. split; [constructor|].
    exists junk. unfold Prelim.zlength. cbn [length to_bytes map Z.of_nat]. rewrite Z.sub_0_r. apply rw_CB0_cons.
    eapply rw_cells_transport; [exact DST | exact MU' | exact WM' |].
    cbn [disjoint_from cells_size csize]. rewrite ?Nat.add_0_r. rewrite Z2Nat.id by lia. clear - DPS LOSP. repeat split; dlia.
  - (* accepted: len bytes of the window to the dictionary, len to *dictLength *)
    pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
    rewrite (gdm_ok ds CHK). cbv beta iota. change (Z_OK =? Z_OK) with true. cbv iota.
    set (len := Z.min (ds_strstart ds + ds_lookahead ds) (ds_w_size ds)) in *.
    set (d := arr_slice (ds_window ds) (ds_strstart ds + ds_lookahead ds - len) len) in *.
    assert (LR : 0 <= len <= ds_w_size ds /\ len <= ds_strstart ds + ds_lookahead ds) by (unfold len; lia).
    assert (DL : Prelim.zlength d = len)
      by (unfold Prelim.zlength; change (Z.of_nat (length d)) with (ZIface.zlength d); unfold d; rewrite arr_slice_length; lia).
    assert (DLn : length d = Z.to_nat len) by (unfold Prelim.zlength in DL; lia).
    eapply (gd_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo pv S (ds_status ds) dp lp _ _ MI ST ltac:(lia) PV0 PVH PV8 S0 SH S8
              ltac:(clear - PVS; dlia) ltac:(clear - SS; dlia) (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST SOK).
    intros m0 j a5' a6' MI0 ST0 FR0 MU0 WM0.
    assert (SAt1 : srep_at m0 L HA pv z ds S p gh).
    { eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia. }
    pose proof SAt1 as (_ & _ & _ & _ & _ & _ & SC1 & _ & _ & _ & _ & _ & WA1 & _).
    pose proof (DS6p.ds6p_strstart _ _ _ _ SC1) as CSS. pose proof (DS6p.ds6p_lookahead _ _ _ _ SC1) as CLA.
    pose proof (DS6p.ds6p_w_size _ _ _ _ SC1) as CWS. pose proof (DS6p.ds6p_window _ _ _ _ SC1) as CPW.
    cbn [ds_strstart ds_lookahead ds_w_size set_gzhead] in CSS, CLA, CWS.
    unfold DPImg.psegs in CSS, CLA, CWS, CPW.
    apply CellBridge.cell_ro_cells_C4 in CSS; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLA; [|lia|lia].
    apply CellBridge.cell_ro_cells_C4 in CWS; [|lia|lia]. apply CellBridge.cell_ro_cells_C8 in CPW; [|lia|lia].
    unfold DS6p.ds6p_windowA, MemRel.cells, DPImg.psegs in WA1.
    (* the dictionary's block at m0, in two parts; dictLength's cell at m0 *)
    pose proof (rw_cells_transport psegs _ m m0 _ _ DST MU0 WM0
                  ltac:(cbn [disjoint_from cells_size csize]; rewrite ?Nat.add_0_r; rewrite Z2Nat.id by lia;
                        clear - DPS LOSP; repeat split; dlia)) as DST0.
    pose proof (rw_cells_transport psegs _ m m0 _ _ LPC MU0 WM0
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - LPS LOSP; repeat split; dlia)) as LPC0.
    replace (Z.to_nat dcap) with (Z.to_nat len + Z.to_nat (dcap - len))%nat in DST0 by lia.
    destruct (rw_CB_split m0 dp _ _ junk DST0) as (DPRE & DTAIL). rewrite Z2Nat.id in DTAIL by lia.
    (* the window's bytes *)
    pose proof (win_bytes m0 (DSLayout.p_window p) (ds_window ds) (Z.to_nat len) (ds_strstart ds + ds_lookahead ds - len)
                  WA1 ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia) ltac:(lia)) as SRC.
    replace (DSLayout.p_window p + (ds_strstart ds + ds_lookahead ds - len))
      with (DSLayout.p_window p + ds_strstart ds + ds_lookahead ds - len) in SRC by lia.
    change (arr_slice_nat (ds_window ds) (ds_strstart ds + ds_lookahead ds - len) (Z.to_nat len)) with d in SRC.
    assert (SEP : DSLayout.p_window p + ds_strstart ds + ds_lookahead ds <= dp
                  \/ dp + len <= DSLayout.p_window p + ds_strstart ds + ds_lookahead ds - len).
    { clear - APW1 EWa RW EWL LR STR0 LAR SLR EWSz WSR DCR. unfold gd_hide in *. lia. }
    (* + 0x60 .. + 0xb0: len and the copy *)
    (*             speed (G08, as ZdDictU         ): gd_body's arithmetic premises one sentence each, small contexts
       first (inline lia over the whole context: the eapply 2.36 s u in zr13) *)
    assert (GB1 : 0 <= ds_strstart ds) by first [ (clear - STR0; lia) | lia ].
    assert (GB2 : 0 <= ds_lookahead ds) by first [ (clear - LAR; lia) | lia ].
    assert (GB3 : ds_strstart ds + ds_lookahead ds <= 2 * ds_w_size ds) by first [ (clear - SLR; lia) | lia ].
    assert (GB4 : 512 <= ds_w_size ds <= 32768) by first [ (clear - WSR; lia) | (clear - WSR EWSz; lia) | lia ].
    assert (GB6 : DSLayout.p_window p + 2 * ds_w_size ds <= 2^47) by lia.
    assert (GB8 : dp + 32768 <= 2^64) by lia.
    assert (GB9 : 0 < lp < 2^64) by lia.
    eapply (gd_body _ m0 F fc ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 a5' a6' a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              S (ds_status ds) dp lp (ds_strstart ds) (ds_lookahead ds) (ds_w_size ds) (DSLayout.p_window p)
              (to_bytes d) (firstn (Z.to_nat len) junk)
              MI0 S0 SH GB1 GB2 GB3 GB4 ltac:(clear - IW EWL; dlia) GB6 DP0 GB8 GB9
              CSS CLA CWS CPW SRC ltac:(unfold to_bytes; rewrite map_length; exact DLn) DPRE SEP).
    intros m1 ra' s1' t0' t1' t2' a0' a1' a3' a4' a5'' a6'' a7' t3' t4' t5' t6' MI1 MU1 WM1 DST1.
    (* the frame, the stack, dictLength's cell and the dictionary's tail at m1 *)
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ FR0 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - DPS LOSP LR WSR DCR; repeat split; dlia)) as FR1.
    assert (ST1 : stk psegs m1 lo (bv_unsigned sp + -32))
      by (eapply stk_transport_disjoint; [exact ST0 | exact MU1 | exact WM1 |
          cbn [disjoint_from]; clear - DPS LOSP LR WSR DCR; repeat split; dlia]).
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ LPC0 MU1 WM1
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - DLS LR WSR DCR; repeat split; dlia)) as LPC1.
    pose proof (rw_cells_transport psegs _ m0 m1 _ _ DTAIL MU1 WM1
                  ltac:(cbn [disjoint_from cells_size csize]; rewrite ?Nat.add_0_r; rewrite Z2Nat.id by lia;
                        clear - LR; repeat split; lia)) as DTAIL1.
    (* + 0xb0: *dictLength and the return *)
    eapply evt_mono.
    { exact (gd_tail m1 F fc ra sp gp tp t0' t1' t2' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
               ra' s1' a0' a1' a3' a4' a5'' a6'' a7' lo lp len j jl MI1 ST1 ltac:(lia) FR1 ltac:(lia) ltac:(lia) LP4 LPS
               ltac:(lia) LPC1). }
    intros ms' (b1 & b2 & m2 & E & MU2 & WM2 & MI2 & ST2 & LPC2).
    assert (MUA : munch [(bv_unsigned sp + -32, bv_unsigned sp); (dp, dp + len); (lp, lp + 4)] m m2).
    { apply (munch_trans _ m m1 m2); [apply (munch_trans _ m m0 m1)|].
      - eapply munch_weaken; [|exact MU0]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegs m m1 m2 (wmono_trans psegs m m0 m1 WM0 WM1) WM2) as WMA.
    unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, a3', a4', a5'', a6'', a7', t3', t4', t5', t6', fc, m2.
    split; [exact E|]. split; [exact FRM|]. split; [unfold Z_OK; lia|].
    split.
    { eapply munch_weaken; [|exact MUA]. intros x Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (Hd & Hl & Hs & _). clear - Hd Hl Hs LOSP LR WSR DCR. repeat split; lia. }
    split; [exact WMA|]. split; [exact MI2|]. split; [exact ST2|].
    split.
    { apply (KEEP m2 _ MUA WMA); cbn [disjoint_from]; repeat split.
      all: first [ clear - PVS LOSP APZ1 APZ2 LR WSR DCR; dlia
                 | clear - SS LOSP APS1 APS2 ES RS LR WSR DCR; dlia
                 | clear - WS0 LOSP APW1 APW2 EWa RW LR WSR DCR; dlia
                 | clear - PS0 LOSP APP1 APP2 EPa RP LR WSR DCR; dlia
                 | clear - HS0 LOSP APH1 APH2 EHa RH LR WSR DCR; dlia
                 | clear - BS0 LOSP APQ1 APQ2 EBa RB LR WSR DCR; dlia ]. }
    split; [rewrite DL; exact LPC2|].
    split; [rewrite DL; clear - LR WSR DCR; lia|].
    split.
    { unfold d, arr_slice. apply slice_bytes. intros i Hi. destruct DB8 as (DBW & _). apply DBW.
      rewrite Z2Nat.id in Hi by lia. clear - Hi LR SLR EWSz EWL STR0 LAR. lia. }
    exists (skipn (Z.to_nat len) junk). rewrite DLn, DL.
    apply rw_CB_join.
    + destruct (Z.eq_dec len 0) as [L0|L0].
      * assert (EB : to_bytes d = []) by (unfold d, arr_slice; rewrite L0; reflexivity).
        rewrite EB, L0. apply rw_CB0. lia.
      * eapply rw_cells_transport; [exact (DST1 ltac:(lia)) | exact MU2 | exact WM2 |].
        cbn [disjoint_from cells_size csize]. rewrite ?Nat.add_0_r. rewrite Z2Nat.id by lia.
        clear - DLS LR WSR DCR. repeat split; dlia.
    + rewrite Z2Nat.id by lia.
      eapply rw_cells_transport; [exact DTAIL1 | exact MU2 | exact WM2 |].
      cbn [disjoint_from cells_size csize]. rewrite ?Nat.add_0_r. rewrite Z2Nat.id by lia.
      clear - DLS LR WSR DCR. repeat split; dlia.
Qed.
