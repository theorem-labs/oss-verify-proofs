(*         (zlib 1.4,           , HAND-OFF ZdCopy-P): the P twin of             's 1.4                   (        ) by
   the image's module renames only (                 DPImg, ZRepP, AddrP, DS6p, ZdRepP / ZdFrameP / ZdInitRepP /
   ZdInitCellP, ZdCopyRawP / Raw2P / RepP / SrcP, ZiCopyWalkP; ZdDeqCopyU stays, image free). The U text's comment
   follows. *)
(* (U) zlib 1.4 (                       ): the copy's arrays are the new blocks' bytes with the source's
   in-use runs over them (DeflPend.dcpy14); the 35-cell record (D35).
   unit-d (Part D, deflateCopy U,           ): deflateCopy LAYER D, part 3: the copy's representation. From the
   source's srep_at (pv, struct S, pointers p) and Layer A's results (the copy's struct at NS as dc_cells of
   [dc_copy], dest's z_stream at pd, the four arrays' bytes at W / P / H / B, the same as the source's), the copy's
   srep_at at pd over the copy model state [dcpy ds b0 bw bp bh bb] (ZdDeqCopyU), pointers DSP pd W P H B. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkP ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdFrameP ZdInitRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqCopyU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdCopyRawP ZdCopyRepP ZdCopySrcP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate Api14 DeflPend.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitCellP ZdCopyRaw2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                 step 3,      text-local form *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                step 1 (proof-only), as G09's ZdCopyRep2U *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the copy's record when deflateCopy returns Z_OK, from the source's (zlib 1.4: ZdCopyRaw2P.dc_fin14 over the record
    the window / prev / head stores of ZdCopyRawP's segments leave) *)
Definition dc_copy (cs : dcs) (pd NS W P H B : Z) : dcs :=
  dc_set cs pd B (B + (c_po cs - c_pb cs)) W P H (NS + 212) (NS + 2504) (NS + 2748) (c_lb cs + B).

(** Layer A's chain of records (seg1's copy, seg2 - 4's stores, then ZdCopyRaw2P.dc_ok) is dc_copy *)
Lemma dc_chain : forall cs pd NS W P H B,
  ZdCopyRaw2P.dc_fin14 (dc_hd (dc_prv (dc_win cs W) P) H) cs pd B NS = dc_copy cs pd NS W P H B.
Proof. intros. reflexivity. Qed.

(* ===================================================================== *)
(** ** cell lists across a shifted copy *)

Lemma rwc_shift : forall (m m' : mem) A A' cs, rw_cells psegs m A cs ->
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> mrd psegs m' (wa (A' + i)) = mrd psegs m (wa (A + i))) ->
  wr_at psegs m' A' (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A' cs.
Proof.
  intros m m' A A' cs [[Hwf Hb] Hw] EQ W'. pose proof W' as (W0 & W1 & _).
  split; [split; [exact Hwf|]| exact W'].
  eapply bytes_at_shift; [exact Hb | rewrite cells_bytes_length by exact Hwf; exact EQ | exact W0
                         | rewrite cells_bytes_length by exact Hwf; exact W1].
Qed.

(* ===================================================================== *)
(** ** dest's z_stream: the source's bytes but the state field *)

Lemma zs_beq : forall (m m' : mem) pv pd S NS z0 za zf opq z1 i,
  rw_cells psegs m pv (zs_cells z0 S za zf opq z1) -> rw_cells psegs m' pd (zs_cells z0 NS za zf opq z1) ->
  0 <= pv -> pv + 112 <= 2^64 -> 0 <= pd -> pd + 112 <= 2^64 -> 0 <= i < 112 -> ~ (56 <= i < 64) ->
  mrd psegs m' (wa (pd + i)) = mrd psegs m (wa (pv + i)).
Proof.
  intros m m' pv pd S NS z0 za zf opq z1 i H H' V0 VH D0 DH Hi NC.
  assert (P : forall o c0, cell_at (zs_cells z0 S za zf opq z1) (Z.to_nat o) = Some c0 ->
                cell_at (zs_cells z0 NS za zf opq z1) (Z.to_nat o) = Some c0 ->
                0 <= o -> o <= i < o + Z.of_nat (csize c0) -> mrd psegs m' (wa (pd + i)) = mrd psegs m (wa (pv + i))).
  { intros o c0 C1 C2 O0 Oi.
    replace i with (Z.of_nat (Z.to_nat o) + Z.of_nat (Z.to_nat (i - o))) by lia. rewrite !Z.add_assoc.
    rewrite (read_piece m' pd _ _ c0 _ H' C2) by (first [lia | rewrite zs_cells_size; lia]).
    rewrite (read_piece m pv _ _ c0 _ H C1) by (first [lia | rewrite zs_cells_size; lia]).
    reflexivity. }
  assert (CASES : (0 <= i < 56) \/ (64 <= i < 72) \/ (72 <= i < 80) \/ (80 <= i < 88) \/ (88 <= i < 112)) by lia.
  destruct CASES as [X|[X|[X|[X|X]]]].
  - eapply (P 0 (CB 56 z0)); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 64 (C8 (Z_to_bv 64 za))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 72 (C8 (Z_to_bv 64 zf))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 80 (C8 (Z_to_bv 64 opq))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 88 (CB 24 z1)); [reflexivity | reflexivity | lia | cbn; lia].
Qed.

(** dest's zsrep, from the source's and dest's cells (both of Layer A's zs_cells shape) *)
Lemma zsrep_copy : forall (m : mem) pv pd S NS z z0 z1,
  zsrep m pv S z ->
  rw_cells psegs m pv (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1) ->
  rw_cells psegs m pd (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1) ->
  0 < pd -> pd mod 8 = 0 -> pd + 2^8 <= 2^64 ->
  zsrep m pd NS z.
Proof.
  intros m pv pd S NS z z0 z1 ZS SV SD PD0 PD8 PDH.
  pose proof ZS as ZS'. unfold zsrep, zsrep_hz in ZS'.
  destruct ZS' as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5)
                   & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  pose proof SD as SD'. apply zs_cells_split in SD'. destruct SD' as (_ & DST & _ & _ & _ & _).
  pose proof SD as (_ & WD). rewrite zs_cells_size in WD.
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 (off >= 64 \/ off + Z.of_nat (cells_size cs) <= 56) -> rw_cells psegs m (pd + off) cs).
  { intros off cs H O1 O2 O3. eapply rwc_shift; [exact H| |].
    - intros i Hi. rewrite <- !Z.add_assoc.
      eapply zs_beq; [exact SV | exact SD | lia | lia | lia | lia | lia | lia].
    - eapply ZdFrameP.wr_at_sub; [exact WD | lia | lia | lia]. }
  unfold zsrep, zsrep_hz.
  split; [exact DST|].
  split; [apply T; [exact C2 | lia | cbn; lia | cbn; lia]|]. split; [apply T; [exact C3 | lia | cbn; lia | cbn; lia]|].
  split; [apply T; [exact C4 | lia | cbn; lia | cbn; lia]|]. split; [apply T; [exact C5 | lia | cbn; lia | cbn; lia]|].
  split; [apply T; [exact C6 | lia | cbn; lia | cbn; lia]|]. split; [apply T; [exact C7 | lia | cbn; lia | cbn; lia]|].
  split; [apply T; [exact C8 | lia | cbn; lia | cbn; lia]|].
  split; [exists ma; split; [exact Ema | apply T; [exact C9 | lia | cbn; lia | cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end;
          apply T; first [eassumption | lia | cbn; lia]|].
  repeat split; first [assumption | lia].
Qed.

(* ===================================================================== *)
(** ** the copy's DS6u scalars *)

(** a field outside the rewritten ones, read in the copy as in the source *)
Lemma cell_from_src : forall (m : mem) S NS cs strm pb po win prv hd ld dd bd sb o w v,
  MemRel.cell psegs m (S + o) w v -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m NS (dc_cells (dc_set cs strm pb po win prv hd ld dd bd sb)) ->
  0 <= S -> S + 5968 <= 2^64 -> 0 <= NS -> NS + 5968 <= 2^64 -> 0 <= o -> o + Z.of_nat w <= 5968 ->
  (forall i, o <= i < o + Z.of_nat w -> ~ dc_chg i) -> MemRel.cell psegs m (NS + o) w v.
Proof.
  intros m S NS cs strm pb po win prv hd ld dd bd sb o w v C H H' S0 SH N0 NH O0 OW NC.
  eapply cell_shift; [exact C| | lia | lia | lia | lia].
  intros i Hi. rewrite <- !Z.add_assoc.
  eapply dc_beq; [exact H | exact H' | lia | lia | lia | lia | lia | apply NC; lia].
Qed.

(** projections through the copy's records and setters (zlib 1.4: the model's copy is DeflPend.dcpy14, the 35-cell
    record has c_pn c_b6a c_ss c_sn c_b12 c_ins c_b13 c_hw c_sl c_b14 too) *)
Ltac cpy_cbn := try unfold DeflPend.dcpy14; cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending
  ds_wrap ds_gzhead ds_gzindex
  ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits
  ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
  ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc
  ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count
  ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert
  ds_bi_buf ds_bi_valid ds_high_water ds_slid ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
  set_self_blk set_window_blk set_window set_prev_blk set_prev set_head_blk set_pending_buf_blk set_pending_buf set_gzhead
  DSLayout.p_strm DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf
  c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b6a c_ss c_b7 c_ld c_b8 c_dd c_b9
  c_bd c_b10 c_b11 c_sb c_lb c_sn c_b12 c_ins c_b13 c_hw c_sl c_b14 dc_src dc_copy dc_set].

(** one scalar of the copy: a rewritten field from the copy's own cell, any other read as in the source *)
Ltac cpy_fld NC SC :=
  first
    [ exact I
    | eapply ZdInitRepP.st_C8; [exact NC | reflexivity | lia | cpy_cbn; first [reflexivity | f_equal; lia]]
    | eapply ZdInitRepP.st_C4; [exact NC | reflexivity | lia | cpy_cbn; first [reflexivity | f_equal; lia]]
    | eapply cell_from_src; [eassumption | exact SC | exact NC | lia | lia | lia | lia | lia | cbn; lia
                            | intros ?i ?Hi; unfold dc_chg; cbn in Hi; lia] ].

Lemma copy_scalars : forall (m : mem) S NS p ds gh pd W P H B (b0 bw bp bh bb : N) (gw gp gb : Z -> Z)
    b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14,
  DS6p.ds6p_scalars m S p (set_gzhead ds gh) ->
  rw_cells psegs m S (dc_cells (dc_src ds p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14)) ->
  rw_cells psegs m NS (dc_cells (dc_copy (dc_src ds p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14) pd NS W P H B)) ->
  0 < S -> S + 5968 <= 2^64 -> 0 < NS -> NS + 5968 <= 2^64 ->
  DS6p.ds6p_scalars m NS (DSLayout.DSP pd W P H B) (set_gzhead (DeflPend.dcpy14 ds b0 bw bp bh bb gw gp gb) gh).
Proof.
  intros m S NS p ds gh pd W P H B b0 bw bp bh bb gw gp gb b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14
    SRC SC NC S0 SH N0 NH.
  unfold dc_copy in NC.
  unfold DS6p.ds6p_scalars, DS6p.ds6p_vals, DSLayout.dsl_vals, DS6p.ds6p_layout, DSLayout.dsl_layout in SRC |- *.
  cbn [MemRel.fields] in SRC |- *. unfold DPImg.psegs in SRC |- *.
  repeat match type of SRC with _ /\ _ => let F := fresh "F" in destruct SRC as [F SRC] end.
  repeat match goal with |- _ /\ _ => split end.
  (*           (    sentence gate, G08 speed; the mirror of my G09 ZdCopyRep2U         ): one field per goal
     (E1/DSLayout.dsl_layout has 60 entries); the single `all: cpy_fld NC SC.` took 10.6 s, so the same tactic in
     sentences of six goals, then the rest *)
  1-6: cpy_fld NC SC.
  1-6: cpy_fld NC SC.
  1-6: cpy_fld NC SC.
  1-6: cpy_fld NC SC.
  1-6: cpy_fld NC SC.
  1-6: cpy_fld NC SC.
  1-6: cpy_fld NC SC.
  1-6: cpy_fld NC SC.
  1-3: cpy_fld NC SC.
  1-3: cpy_fld NC SC.
  1-3: cpy_fld NC SC.
  all: cpy_fld NC SC.
Qed.

(* ===================================================================== *)
(** ** the copy's inline arrays (all outside the rewritten fields) and its four arrays (byte copies) *)

Lemma cells_from_src : forall (m : mem) S NS cs strm pb po win prv hd ld dd bd sb o stride w n f,
  MemRel.cells psegs m (S + o) stride w n f -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m NS (dc_cells (dc_set cs strm pb po win prv hd ld dd bd sb)) ->
  0 <= S -> S + 5968 <= 2^64 -> 0 <= NS -> NS + 5968 <= 2^64 -> 0 <= o -> 0 <= stride -> 0 < n ->
  o + stride * (n - 1) + Z.of_nat w <= 5968 ->
  (forall i, o <= i < o + stride * (n - 1) + Z.of_nat w -> ~ dc_chg i) -> MemRel.cells psegs m (NS + o) stride w n f.
Proof.
  intros m S NS cs strm pb po win prv hd ld dd bd sb o stride w n f C H H' S0 SH N0 NH O0 St N1 OW NC i Hi.
  replace (NS + o + stride * i) with (NS + (o + stride * i)) by lia.
  eapply cell_from_src; [replace (S + (o + stride * i)) with (S + o + stride * i) by lia; exact (C i Hi)
                        | exact H | exact H' | lia | lia | lia | lia | nia | nia | intros j Hj; apply NC; nia].
Qed.

Lemma copy_arrays : forall (m : mem) S NS cs pd W P H B ds,
  DS6p.ds6p_arrays m S ds -> rw_cells psegs m S (dc_cells cs) -> rw_cells psegs m NS (dc_cells (dc_copy cs pd NS W P H B)) ->
  0 < S -> S + 5968 <= 2^64 -> 0 < NS -> NS + 5968 <= 2^64 -> DS6p.ds6p_arrays m NS ds.
Proof.
  intros m S NS cs pd W P H B ds A SC NC S0 SH N0 NH. unfold dc_copy in NC.
  unfold DS6p.ds6p_arrays, DSLayout.dsl_arrays in A |- *. unfold DPImg.psegs in A |- *.
  destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split.
  all: eapply cells_from_src; [eassumption | exact SC | exact NC | lia | lia | lia | lia | lia | lia | lia | cbn; lia
                               | intros ?i ?Hi; unfold dc_chg; cbn in Hi; lia].
Qed.

(** an array whose bytes were memcpy'd: its cells at the copy *)
Lemma arr_copy : forall (m : mem) A A' (k : nat) bs stride w n f,
  MemRel.cells psegs m A stride w n f -> rw_cells psegs m A [CB k bs] -> rw_cells psegs m A' [CB k bs] ->
  0 <= A -> A + Z.of_nat k <= 2^64 -> 0 <= A' -> A' + Z.of_nat k <= 2^64 -> 0 <= stride ->
  (n <= 0 \/ stride * (n - 1) + Z.of_nat w <= Z.of_nat k) -> MemRel.cells psegs m A' stride w n f.
Proof.
  intros m A A' k bs stride w n f C H H' A0 AH B0 BH St LE.
  replace A' with (A + (A' - A)) by lia.
  eapply cells_shifted; [exact C | | exact A0 | exact AH | lia | lia | exact St | lia | destruct LE as [LE|LE]; [left; exact LE | right; lia]].
  intros x Hx. replace (x + (A' - A)) with (A' + Z.of_nat 0 + Z.of_nat (Z.to_nat (x - A))) by lia.
  replace x with (A + Z.of_nat 0 + Z.of_nat (Z.to_nat (x - A))) at 2 by lia.
  rewrite (read_piece m A' _ 0%nat (CB k bs) _ H' eq_refl) by (cbn; lia).
  rewrite (read_piece m A _ 0%nat (CB k bs) _ H eq_refl) by (cbn; lia).
  reflexivity.
Qed.

(* ===================================================================== *)
(** ** the copy's srep_at *)

Lemma cb_bounds : forall (m : mem) A n bs, rw_cells psegs m A [CB (Z.to_nat n) bs] -> 0 <= n -> 0 <= A /\ A + n <= 2^64.
Proof.
  intros m A n bs H N. destruct H as (_ & W0 & W1 & _). cbn [cells_size csize] in W1. rewrite Nat.add_0_r, Z2Nat.id in W1 by lia.
  split; lia.
Qed.

(** the address conjuncts of dsk_inv for a struct at NS and arrays at p (the array sizes the state's) *)
Definition dc_place (ds : deflate_state) (NS : Z) (p : DSLayout.ds_ptrs) : Prop :=
  DSLayout.p_prev p mod 2 = 0 /\ DSLayout.p_head p mod 2 = 0
  /\ ((0 < NS /\ NS + DS6p.ds6p_SIZE <= AddrP.img_lo) \/ AddrP.img_hi <= NS) /\ NS + DS6p.ds6p_SIZE <= 2^47
  /\ ((0 < DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_window p)
  /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^47
  /\ ((0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_prev p)
  /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^47
  /\ ((0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_head p)
  /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^47
  /\ ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_pending_buf p)
  /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47.

(* ===================================================================== *)
(** ** zlib 1.4: the copy's arrays are the NEW blocks' bytes with the source's in-use runs over them
    (                       ). Memory: ZdCopyRaw2P's [over] / [blit] bytes; model: DeflPend.dcpy14's [arr_blit] over the
    grants' oracles [bor bytes] (the grant's bytes at its zalloc's return). *)

Lemma nth_firstn' : forall (A : Type) (l : list A) n j, (j < n)%nat -> nth_error (firstn n l) j = nth_error l j.
Proof.
  intros A l. induction l as [|a l IH]; intros n j H.
  - rewrite firstn_nil. reflexivity.
  - destruct n as [|n]; [lia|]. destruct j as [|j]; [reflexivity|]. cbn [firstn nth_error]. apply IH. lia.
Qed.

Lemma nth_skipn' : forall (A : Type) (l : list A) n j, nth_error (skipn n l) j = nth_error l (n + j).
Proof.
  intros A l. induction l as [|a l IH]; intros n j.
  - rewrite skipn_nil. rewrite !nth_error_nil. reflexivity.
  - destruct n as [|n]; [reflexivity|]. cbn [skipn Nat.add nth_error]. apply IH.
Qed.

Lemma length_blit : forall (dst src : list byte) o k, 0 <= o -> 0 <= k -> (Z.to_nat (o + k) <= length dst)%nat ->
  (Z.to_nat (o + k) <= length src)%nat -> length (ZdCopyRaw2P.blit dst o src k) = length dst.
Proof.
  intros dst src o k O K L1 L2. unfold ZdCopyRaw2P.blit. rewrite !length_app, !length_firstn, length_skipn, length_skipn. lia.
Qed.

Lemma nth_blit_in : forall (dst src : list byte) o k i, 0 <= o -> 0 <= k -> (Z.to_nat (o + k) <= length dst)%nat ->
  (Z.to_nat (o + k) <= length src)%nat -> o <= i < o + k ->
  nth_error (ZdCopyRaw2P.blit dst o src k) (Z.to_nat i) = nth_error src (Z.to_nat i).
Proof.
  intros dst src o k i O K L1 L2 Hi. unfold ZdCopyRaw2P.blit.
  assert (LA : length (firstn (Z.to_nat o) dst) = Z.to_nat o) by (rewrite length_firstn; lia).
  assert (LB : length (firstn (Z.to_nat k) (skipn (Z.to_nat o) src)) = Z.to_nat k)
    by (rewrite length_firstn, length_skipn; lia).
  rewrite nth_error_app2 by (rewrite LA; lia). rewrite LA.
  rewrite nth_error_app1 by (rewrite LB; lia).
  rewrite nth_firstn' by lia. rewrite nth_skipn'. f_equal. lia.
Qed.

Lemma nth_blit_out : forall (dst src : list byte) o k i, 0 <= o -> 0 <= k -> (Z.to_nat (o + k) <= length dst)%nat ->
  (Z.to_nat (o + k) <= length src)%nat -> 0 <= i -> (i < o \/ o + k <= i) ->
  nth_error (ZdCopyRaw2P.blit dst o src k) (Z.to_nat i) = nth_error dst (Z.to_nat i).
Proof.
  intros dst src o k i O K L1 L2 I0 Hi. unfold ZdCopyRaw2P.blit.
  assert (LA : length (firstn (Z.to_nat o) dst) = Z.to_nat o) by (rewrite length_firstn; lia).
  assert (LB : length (firstn (Z.to_nat k) (skipn (Z.to_nat o) src)) = Z.to_nat k)
    by (rewrite length_firstn, length_skipn; lia).
  destruct Hi as [Lt|Ge].
  - rewrite nth_error_app1 by (rewrite LA; lia). apply nth_firstn'. lia.
  - rewrite nth_error_app2 by (rewrite LA; lia). rewrite LA.
    rewrite nth_error_app2 by (rewrite LB; lia). rewrite LB.
    rewrite nth_skipn'. f_equal. lia.
Qed.

Lemma over_blit : forall n (src junk : list byte), ZdCopyRaw2P.over n src junk = ZdCopyRaw2P.blit junk 0 src n.
Proof. intros n src junk. unfold ZdCopyRaw2P.over, ZdCopyRaw2P.blit. rewrite Z.add_0_l. reflexivity. Qed.

(** E1 cells of a buffer whose entries are, by a selector, the source's (at the source's address) or the grant's (at
    the buffer's own address, at the grant's memory) *)
Lemma sel_cells : forall (m mS mJ : mem) A AS (N : nat) (D Sb Jb : list byte) stride (w : nat) n (fS fJ : Z -> Z)
    (sel : Z -> bool),
  rw_cells psegs m A [CB N D] -> rw_cells psegs mS AS [CB N Sb] -> rw_cells psegs mJ A [CB N Jb] ->
  MemRel.cells psegs mS AS stride w n fS -> MemRel.cells psegs mJ A stride w n fJ ->
  0 <= A -> A + Z.of_nat N <= 2^64 -> 0 <= AS -> AS + Z.of_nat N <= 2^64 -> 0 <= stride ->
  (forall i, 0 <= i < n -> stride * i + Z.of_nat w <= Z.of_nat N) ->
  (forall i j, 0 <= i < n -> 0 <= j < Z.of_nat w -> sel i = true ->
     nth_error D (Z.to_nat (stride * i + j)) = nth_error Sb (Z.to_nat (stride * i + j))) ->
  (forall i j, 0 <= i < n -> 0 <= j < Z.of_nat w -> sel i = false ->
     nth_error D (Z.to_nat (stride * i + j)) = nth_error Jb (Z.to_nat (stride * i + j))) ->
  MemRel.cells psegs m A stride w n (fun i => if sel i then fS i else fJ i).
Proof.
  intros m mS mJ A AS N D Sb Jb stride w n fS fJ sel HD HS HJ CS CJ A0 AH S0 SH St IN ES EJ i Hi. cbv beta.
  pose proof (IN i Hi) as INi.
  assert (RD : forall (mm : mem) X bs k, rw_cells psegs mm X [CB N bs] -> (k < N)%nat -> 0 <= X -> X + Z.of_nat N <= 2^64 ->
                 mrd psegs mm (wa (X + Z.of_nat k)) = nth_error bs k).
  { intros mm X bs k H K X0 XH.
    pose proof (read_piece mm X [CB N bs] 0 (CB N bs) k H eq_refl ltac:(cbn [csize]; lia) X0
                  ltac:(cbn [cells_size csize]; lia)) as R.
    change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. cbn [cbytes] in R. exact R. }
  destruct (sel i) eqn:E.
  - eapply cell_shift; [exact (CS i Hi) | | nia | nia | nia | nia].
    intros j Hj.
    replace (A + stride * i + j) with (A + Z.of_nat (Z.to_nat (stride * i + j))) by nia.
    replace (AS + stride * i + j) with (AS + Z.of_nat (Z.to_nat (stride * i + j))) by nia.
    rewrite (RD m A D) by (first [exact HD | nia]). rewrite (RD mS AS Sb) by (first [exact HS | nia]).
    apply ES; assumption.
  - eapply cell_shift; [exact (CJ i Hi) | | nia | nia | nia | nia].
    intros j Hj.
    replace (A + stride * i + j) with (A + Z.of_nat (Z.to_nat (stride * i + j))) by nia.
    rewrite (RD m A D) by (first [exact HD | nia]). rewrite (RD mJ A Jb) by (first [exact HJ | nia]).
    apply EJ; assumption.
Qed.

(** cells extensional *)
Lemma cells_ext : forall (m : mem) A stride w n (f g : Z -> Z), MemRel.cells psegs m A stride w n f ->
  (forall i, 0 <= i < n -> f i = g i) -> MemRel.cells psegs m A stride w n g.
Proof. intros m A stride w n f g C E i Hi. rewrite <- (E i Hi). exact (C i Hi). Qed.

Lemma blk_bytes_len : forall g n, 0 <= n -> arr_len (Deflate.blk_bytes g n) = n.
Proof. intros g n N. unfold Deflate.blk_bytes. apply arr_len_init. Qed.

Lemma blk_ush_len : forall g n, 0 <= n -> arr_len (Deflate.blk_ush g n) = n.
Proof. intros g n N. unfold Deflate.blk_ush. apply arr_len_init. Qed.

(** the window: the first [hw] bytes the source's, the rest the grant's *)
Lemma win_cells14 : forall (m mJ : mem) W Ws n hw (wsrc wj : list byte) (src : arr),
  rw_cells psegs m W [CB (Z.to_nat n) (ZdCopyRaw2P.over hw wsrc wj)] ->
  rw_cells psegs m Ws [CB (Z.to_nat n) wsrc] -> rw_cells psegs mJ W [CB (Z.to_nat n) wj] ->
  MemRel.cells psegs m Ws 1 1 (arr_len src) (arr_get src) -> arr_len src = n ->
  length wj = Z.to_nat n -> length wsrc = Z.to_nat n -> 0 <= hw <= n ->
  0 <= W -> W + n <= 2^64 -> 0 <= Ws -> Ws + n <= 2^64 ->
  MemRel.cells psegs m W 1 1 (arr_len (arr_blit (Deflate.blk_bytes (ZdInitCellP.bor wj) n) 0 src 0 hw))
    (arr_get (arr_blit (Deflate.blk_bytes (ZdInitCellP.bor wj) n) 0 src 0 hw)).
Proof.
  intros m mJ W Ws n hw wsrc wj src HD HS HJ CS AL LJ LS HW W0 WH S0 SH.
  assert (N0 : 0 <= n) by lia.
  pose proof (ZdInitRepP.blk_bytes_cells mJ W wj (Z.to_nat n) n HJ LJ ltac:(lia) W0 WH) as CJ.
  rewrite (blk_bytes_len _ _ N0) in CJ. rewrite AL in CS.
  rewrite arr_len_blit, (blk_bytes_len _ _ N0).
  assert (SC : MemRel.cells psegs m W 1 1 n
                 (fun i => if i <? hw then arr_get src i else arr_get (Deflate.blk_bytes (ZdInitCellP.bor wj) n) i)).
  { eapply (sel_cells m m mJ W Ws (Z.to_nat n) (ZdCopyRaw2P.over hw wsrc wj) wsrc wj 1 1 n);
      [exact HD | exact HS | exact HJ | exact CS | exact CJ | lia | rewrite Z2Nat.id by lia; lia | lia
      | rewrite Z2Nat.id by lia; lia | lia | | |].
    - intros i Hi. rewrite Z2Nat.id by lia. lia.
    - intros i j Hi Hj E. apply Z.ltb_lt in E. assert (J0 : j = 0) by lia. subst j. rewrite Z.add_0_r, Z.mul_1_l.
      rewrite over_blit. apply nth_blit_in; lia.
    - intros i j Hi Hj E. apply Z.ltb_ge in E. assert (J0 : j = 0) by lia. subst j. rewrite Z.add_0_r, Z.mul_1_l.
      rewrite over_blit. apply nth_blit_out; lia. }
  eapply cells_ext; [exact SC|]. intros i Hi. cbv beta. rewrite arr_get_blit.
  destruct (i <? hw) eqn:E.
  - apply Z.ltb_lt in E.
    assert (Eb : (0 <=? i) && (i <? 0 + Z.max 0 hw) && arr_inb (Deflate.blk_bytes (ZdInitCellP.bor wj) n) i = true).
    { rewrite !Bool.andb_true_iff. split; [split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]|].
      apply arr_inb_spec. rewrite (blk_bytes_len _ _ N0). lia. }
    rewrite Eb. f_equal. lia.
  - apply Z.ltb_ge in E.
    assert (Eb : (0 <=? i) && (i <? 0 + Z.max 0 hw) && arr_inb (Deflate.blk_bytes (ZdInitCellP.bor wj) n) i = false).
    { apply Bool.andb_false_iff. left. apply Bool.andb_false_iff. right. apply Z.ltb_ge. lia. }
    rewrite Eb. reflexivity.
Qed.

(** prev: the first [np] entries (two bytes each) the source's, the rest the grant's *)
Lemma prev_cells14 : forall (m mJ : mem) P Ps ws np (psrc pj : list byte) (src : arr),
  rw_cells psegs m P [CB (Z.to_nat (2 * ws)) (ZdCopyRaw2P.over (2 * np) psrc pj)] ->
  rw_cells psegs m Ps [CB (Z.to_nat (2 * ws)) psrc] -> rw_cells psegs mJ P [CB (Z.to_nat (2 * ws)) pj] ->
  MemRel.cells psegs m Ps 2 2 (arr_len src) (arr_get src) -> arr_len src = ws ->
  length pj = Z.to_nat (2 * ws) -> length psrc = Z.to_nat (2 * ws) -> 0 <= np <= ws ->
  0 <= P -> P + 2 * ws <= 2^64 -> 0 <= Ps -> Ps + 2 * ws <= 2^64 ->
  MemRel.cells psegs m P 2 2 (arr_len (arr_blit (Deflate.blk_ush (ZdInitCellP.bor pj) ws) 0 src 0 np))
    (arr_get (arr_blit (Deflate.blk_ush (ZdInitCellP.bor pj) ws) 0 src 0 np)).
Proof.
  intros m mJ P Ps ws np psrc pj src HD HS HJ CS AL LJ LS HN P0 PH S0 SH.
  assert (N0 : 0 <= ws) by lia.
  pose proof (ZdInitRepP.blk_ush_cells mJ P pj (Z.to_nat (2 * ws)) ws HJ LJ ltac:(lia) P0 PH) as CJ.
  rewrite (blk_ush_len _ _ N0) in CJ. rewrite AL in CS.
  rewrite arr_len_blit, (blk_ush_len _ _ N0).
  assert (SC : MemRel.cells psegs m P 2 2 ws
                 (fun i => if i <? np then arr_get src i else arr_get (Deflate.blk_ush (ZdInitCellP.bor pj) ws) i)).
  { eapply (sel_cells m m mJ P Ps (Z.to_nat (2 * ws)) (ZdCopyRaw2P.over (2 * np) psrc pj) psrc pj 2 2 ws);
      [exact HD | exact HS | exact HJ | exact CS | exact CJ | lia | rewrite Z2Nat.id by lia; lia | lia
      | rewrite Z2Nat.id by lia; lia | lia | | |].
    - intros i Hi. rewrite Z2Nat.id by lia. lia.
    - intros i j Hi Hj E. apply Z.ltb_lt in E. rewrite over_blit. apply nth_blit_in; lia.
    - intros i j Hi Hj E. apply Z.ltb_ge in E. rewrite over_blit. apply nth_blit_out; lia. }
  eapply cells_ext; [exact SC|]. intros i Hi. cbv beta. rewrite arr_get_blit.
  destruct (i <? np) eqn:E.
  - apply Z.ltb_lt in E.
    assert (Eb : (0 <=? i) && (i <? 0 + Z.max 0 np) && arr_inb (Deflate.blk_ush (ZdInitCellP.bor pj) ws) i = true).
    { rewrite !Bool.andb_true_iff. split; [split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]|].
      apply arr_inb_spec. rewrite (blk_ush_len _ _ N0). lia. }
    rewrite Eb. f_equal. lia.
  - apply Z.ltb_ge in E.
    assert (Eb : (0 <=? i) && (i <? 0 + Z.max 0 np) && arr_inb (Deflate.blk_ush (ZdInitCellP.bor pj) ws) i = false).
    { apply Bool.andb_false_iff. left. apply Bool.andb_false_iff. right. apply Z.ltb_ge. lia. }
    rewrite Eb. reflexivity.
Qed.

(** pending_buf: the pending run [po, po + pn) and the symbol run [lb, lb + sn) the source's, the rest the grant's *)
Lemma pend_cells14 : forall (m mJ : mem) B Bs N4 po pn lb sn (bsrc bj : list byte) (src : arr),
  rw_cells psegs m B [CB (Z.to_nat N4) (ZdCopyRaw2P.blit (ZdCopyRaw2P.blit bj po bsrc pn) lb bsrc sn)] ->
  rw_cells psegs m Bs [CB (Z.to_nat N4) bsrc] -> rw_cells psegs mJ B [CB (Z.to_nat N4) bj] ->
  MemRel.cells psegs m Bs 1 1 (arr_len src) (arr_get src) -> arr_len src = N4 ->
  length bj = Z.to_nat N4 -> length bsrc = Z.to_nat N4 ->
  0 <= po -> 0 <= pn -> po + pn <= N4 -> 0 <= lb -> 0 <= sn -> lb + sn <= N4 ->
  0 <= B -> B + N4 <= 2^64 -> 0 <= Bs -> Bs + N4 <= 2^64 ->
  MemRel.cells psegs m B 1 1
    (arr_len (arr_blit (arr_blit (Deflate.blk_bytes (ZdInitCellP.bor bj) N4) po src po pn) lb src lb sn))
    (arr_get (arr_blit (arr_blit (Deflate.blk_bytes (ZdInitCellP.bor bj) N4) po src po pn) lb src lb sn)).
Proof.
  intros m mJ B Bs N4 po pn lb sn bsrc bj src HD HS HJ CS AL LJ LS O0 PN0 OPN LB0 SN0 LBS B0 BH S0 SH.
  assert (N0 : 0 <= N4) by lia.
  pose proof (ZdInitRepP.blk_bytes_cells mJ B bj (Z.to_nat N4) N4 HJ LJ ltac:(lia) B0 BH) as CJ.
  rewrite (blk_bytes_len _ _ N0) in CJ. rewrite AL in CS.
  rewrite !arr_len_blit, (blk_bytes_len _ _ N0).
  set (sel := fun i => ((lb <=? i) && (i <? lb + sn)) || ((po <=? i) && (i <? po + pn))).
  assert (L1 : length (ZdCopyRaw2P.blit bj po bsrc pn) = Z.to_nat N4) by (rewrite length_blit; lia).
  assert (SC : MemRel.cells psegs m B 1 1 N4
                 (fun i => if sel i then arr_get src i else arr_get (Deflate.blk_bytes (ZdInitCellP.bor bj) N4) i)).
  { eapply (sel_cells m m mJ B Bs (Z.to_nat N4) _ bsrc bj 1 1 N4);
      [exact HD | exact HS | exact HJ | exact CS | exact CJ | lia | rewrite Z2Nat.id by lia; lia | lia
      | rewrite Z2Nat.id by lia; lia | lia | | |].
    - intros i Hi. rewrite Z2Nat.id by lia. lia.
    - intros i j Hi Hj E. assert (J0 : j = 0) by lia. subst j. rewrite Z.add_0_r, Z.mul_1_l.
      unfold sel in E. apply Bool.orb_true_iff in E. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt in E.
      destruct (Z_lt_le_dec i lb) as [I1|I1]; [|destruct (Z_lt_le_dec i (lb + sn)) as [I2|I2]].
      + rewrite nth_blit_out by lia. apply nth_blit_in; lia.
      + apply nth_blit_in; lia.
      + rewrite nth_blit_out by lia. apply nth_blit_in; lia.
    - intros i j Hi Hj E. assert (J0 : j = 0) by lia. subst j. rewrite Z.add_0_r, Z.mul_1_l.
      unfold sel in E. apply Bool.orb_false_iff in E. destruct E as (E1 & E2).
      apply Bool.andb_false_iff in E1. apply Bool.andb_false_iff in E2.
      rewrite Z.leb_gt, Z.ltb_ge in E1. rewrite Z.leb_gt, Z.ltb_ge in E2.
      rewrite nth_blit_out by lia. apply nth_blit_out; lia. }
  eapply cells_ext; [exact SC|]. intros i Hi. cbv beta. rewrite !arr_get_blit. unfold sel.
  assert (IB : arr_inb (Deflate.blk_bytes (ZdInitCellP.bor bj) N4) i = true)
    by (apply arr_inb_spec; rewrite (blk_bytes_len _ _ N0); lia).
  assert (IB2 : arr_inb (arr_blit (Deflate.blk_bytes (ZdInitCellP.bor bj) N4) po src po pn) i = true)
    by (apply arr_inb_spec; rewrite arr_len_blit, (blk_bytes_len _ _ N0); lia).
  rewrite IB, IB2, !Bool.andb_true_r.
  replace (Z.max 0 sn) with sn by lia. replace (Z.max 0 pn) with pn by lia.
  destruct ((lb <=? i) && (i <? lb + sn)) eqn:E2; cbn [orb].
  - f_equal. lia.
  - destruct ((po <=? i) && (i <? po + pn)) eqn:E1; [f_equal; lia | reflexivity].
Qed.

(** the bytes clause (dsk_bytes) of a blit over a block's bytes *)
Lemma blk_bytes_byte : forall g n i, 0 <= arr_get (Deflate.blk_bytes g n) i < 256.
Proof.
  intros g n i. unfold Deflate.blk_bytes. rewrite arr_get_init. unfold init_u8, wrap8.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (g (0 + i)) (2^8) ltac:(lia)). lia.
Qed.

(** the copy's srep_at (zlib 1.4): over the model's copy DeflPend.dcpy14 with the grants' oracles [bor wj / pj / bj],
    the bytes each new block held at its zalloc's return (memory mJ) *)
Lemma copy_srep_at14 : forall (m mJ : mem) L L' HA pv pd z ds S p gh NS W P H B (b0 bw bp bh bb : N)
    b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14 z0 z1 wsrc psrc hsrc bsrc wj pj bj,
  ZdRepP.srep_at m L HA pv z ds S p gh ->
  rw_cells psegs m S (dc_cells (dc_src ds p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14)) ->
  rw_cells psegs m NS (dc_cells (dc_copy (dc_src ds p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14) pd NS W P H B)) ->
  rw_cells psegs m pv (zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1) ->
  rw_cells psegs m pd (zs_cells z0 NS AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1) ->
  rw_cells psegs m (DSLayout.p_window p) [CB (Z.to_nat (2 * ds_w_size ds)) wsrc] ->
  rw_cells psegs m W [CB (Z.to_nat (2 * ds_w_size ds)) (ZdCopyRaw2P.over (ds_high_water ds) wsrc wj)] ->
  rw_cells psegs mJ W [CB (Z.to_nat (2 * ds_w_size ds)) wj] ->
  rw_cells psegs m (DSLayout.p_prev p) [CB (Z.to_nat (2 * ds_w_size ds)) psrc] ->
  rw_cells psegs m P [CB (Z.to_nat (2 * ds_w_size ds)) (ZdCopyRaw2P.over (2 * Api14.dcopy14_prev_n ds) psrc pj)] ->
  rw_cells psegs mJ P [CB (Z.to_nat (2 * ds_w_size ds)) pj] ->
  rw_cells psegs m (DSLayout.p_head p) [CB (Z.to_nat (2 * ds_hash_size ds)) hsrc] ->
  rw_cells psegs m H [CB (Z.to_nat (2 * ds_hash_size ds)) hsrc] ->
  rw_cells psegs m (DSLayout.p_pending_buf p) [CB (Z.to_nat (4 * ds_lit_bufsize ds)) bsrc] ->
  rw_cells psegs m B [CB (Z.to_nat (4 * ds_lit_bufsize ds))
                       (ZdCopyRaw2P.blit (ZdCopyRaw2P.blit bj (ds_pending_out ds) bsrc (ds_pending ds))
                                         (ds_lit_bufsize ds) bsrc (ds_sym_next ds))] ->
  rw_cells psegs mJ B [CB (Z.to_nat (4 * ds_lit_bufsize ds)) bj] ->
  0 <= ds_high_water ds <= 2 * ds_w_size ds -> 0 <= Api14.dcopy14_prev_n ds <= ds_w_size ds ->
  0 <= ds_sym_next ds -> ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds ->
  0 < pd -> pd mod 8 = 0 -> pd + 2^8 <= 2^64 -> NS mod 8 = 0 ->
  ZdRepP.dsk_blocks L' (DeflPend.dcpy14 ds b0 bw bp bh bb (ZdInitCellP.bor wj) (ZdInitCellP.bor pj) (ZdInitCellP.bor bj))
    NS (DSLayout.DSP pd W P H B) ->
  ZdRepP.dsk_apart pd NS (DSLayout.DSP pd W P H B)
    (DeflPend.dcpy14 ds b0 bw bp bh bb (ZdInitCellP.bor wj) (ZdInitCellP.bor pj) (ZdInitCellP.bor bj)) ->
  dc_place ds NS (DSLayout.DSP pd W P H B) ->
  ZdRepP.srep_at m L' HA pd z
    (DeflPend.dcpy14 ds b0 bw bp bh bb (ZdInitCellP.bor wj) (ZdInitCellP.bor pj) (ZdInitCellP.bor bj))
    NS (DSLayout.DSP pd W P H B) gh.
Proof.
  intros m mJ L L' HA pv pd z ds S p gh NS W P H B b0 bw bp bh bb b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14
    z0 z1 wsrc psrc hsrc bsrc wj pj bj
    SR SC NC ZV ZD WS WD WJ PS PD PJ HS HD BS BD BJ HWR PNR SN0 SNR PD0 PD8 PDH NS8 BLK APT PLC.
  pose proof SR as (ZS & PSTRM & S0 & S8 & SH & GZ & SCAL & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK0 & WR & AP & INV).
  pose proof DSZ as DSZ'. unfold ZdRepP.dsizesP in DSZ'.
  destruct DSZ' as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
  pose proof INV as INV'. unfold ZdRepP.dsk_inv in INV'.
  destruct INV' as (IV1 & IV2 & IV3 & IV4 & IV5 & IV6 & _).
  pose proof RG as RG'. unfold ZdRepP.dsk_ranges in RG'. destruct RG' as (_ & RG2 & _).
  unfold dc_place in PLC. destruct PLC as (PL1 & PL2 & PL3 & PL4 & PL5 & PL6 & PL7 & PL8 & PL9 & PL10 & PL11 & PL12).
  cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf] in PL1, PL2, PL5, PL6, PL7, PL8, PL9, PL10, PL11, PL12.
  unfold DS6p.ds6p_SIZE in PL3, PL4.
  pose proof (proj2 NC) as WNS. rewrite dc_cells_sizeZ in WNS.
  assert (NS0 : 0 < NS) by lia.
  assert (WS2 : 0 < 2 ^ ds_w_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (HS2 : 0 < 2 ^ ds_hash_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (LB2 : 0 < 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (LWJ : length wj = Z.to_nat (2 * ds_w_size ds)) by first [ exact (proj1 (rw_cells_wf _ _ _ WJ)) | (pose proof (rw_cells_wf _ _ _ WJ) as F; cbn in F; tauto) ].
  assert (LWS : length wsrc = Z.to_nat (2 * ds_w_size ds)) by first [ exact (proj1 (rw_cells_wf _ _ _ WS)) | (pose proof (rw_cells_wf _ _ _ WS) as F; cbn in F; tauto) ].
  assert (LPJ : length pj = Z.to_nat (2 * ds_w_size ds)) by first [ exact (proj1 (rw_cells_wf _ _ _ PJ)) | (pose proof (rw_cells_wf _ _ _ PJ) as F; cbn in F; tauto) ].
  assert (LPS : length psrc = Z.to_nat (2 * ds_w_size ds)) by first [ exact (proj1 (rw_cells_wf _ _ _ PS)) | (pose proof (rw_cells_wf _ _ _ PS) as F; cbn in F; tauto) ].
  assert (LBJ : length bj = Z.to_nat (4 * ds_lit_bufsize ds)) by first [ exact (proj1 (rw_cells_wf _ _ _ BJ)) | (pose proof (rw_cells_wf _ _ _ BJ) as F; cbn in F; tauto) ].
  assert (LBS : length bsrc = Z.to_nat (4 * ds_lit_bufsize ds)) by first [ exact (proj1 (rw_cells_wf _ _ _ BS)) | (pose proof (rw_cells_wf _ _ _ BS) as F; cbn in F; tauto) ].
  destruct (cb_bounds _ _ _ _ WS ltac:(lia)) as (WS0 & WS1). destruct (cb_bounds _ _ _ _ WD ltac:(lia)) as (WD0 & WD1).
  destruct (cb_bounds _ _ _ _ PS ltac:(lia)) as (PS0 & PS1). destruct (cb_bounds _ _ _ _ PD ltac:(lia)) as (PD0' & PD1).
  destruct (cb_bounds _ _ _ _ HS ltac:(lia)) as (HS0 & HS1). destruct (cb_bounds _ _ _ _ HD ltac:(lia)) as (HD0 & HD1).
  destruct (cb_bounds _ _ _ _ BS ltac:(lia)) as (BS0 & BS1). destruct (cb_bounds _ _ _ _ BD ltac:(lia)) as (BD0 & BD1).
  pose proof (proj2 WD) as W1. pose proof (proj2 PD) as W2. pose proof (proj2 HD) as W3. pose proof (proj2 BD) as W4.
  pose proof (proj2 ZD) as W5. rewrite zs_cells_size in W5.
  cbn [cells_size csize] in W1, W2, W3, W4. rewrite Nat.add_0_r, Z2Nat.id in W1, W2, W3, W4 by lia.
  unfold ZdRepP.srep_at, ZdRepP.srep_at_hz.
  split; [exact (zsrep_copy m pv pd S NS z z0 z1 ZS ZV ZD PD0 PD8 PDH)|].
  split; [reflexivity|].
  split; [exact NS0|]. split; [exact NS8|]. split; [lia|].
  split; [exact GZ|].
  split; [eapply copy_scalars; [exact SCAL | exact SC | exact NC | lia | lia | lia | lia]|].
  split; [eapply copy_arrays; [exact ARR | exact SC | exact NC | lia | lia | lia | lia]|].
  split; [exact TL|]. split; [exact RG|].
  split.
  { unfold ZdRepP.dsizesP. cpy_cbn.
    rewrite ?arr_len_blit, ?(blk_bytes_len _ (2 * ds_w_size ds)), ?(blk_ush_len _ (ds_w_size ds)),
            ?(blk_bytes_len _ (ds_lit_bufsize ds * 4)) by lia.
    repeat split; first [assumption | lia]. }
  split.
  { unfold ZdRepP.dsk_bytes in DB |- *. destruct DB as (DB1 & DB2). cpy_cbn.
    rewrite ?arr_len_blit, ?(blk_bytes_len _ (2 * ds_w_size ds)), ?(blk_bytes_len _ (ds_lit_bufsize ds * 4)) by lia.
    split; intros i Hi; rewrite ?arr_get_blit;
      repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      first [apply blk_bytes_byte | apply DB1; lia | apply DB2; lia]. }
  (* the four arrays: the source's runs over the grants' bytes; head whole *)
  split.
  { unfold DS6p.ds6p_windowA. cpy_cbn.
    eapply (win_cells14 m mJ W (DSLayout.p_window p) (2 * ds_w_size ds) (ds_high_water ds) wsrc wj (ds_window ds));
      [exact WD | exact WS | exact WJ | exact WA | lia | exact LWJ | exact LWS | lia | lia | lia | lia | lia]. }
  split.
  { unfold DS6p.ds6p_prevA. cpy_cbn.
    eapply (prev_cells14 m mJ P (DSLayout.p_prev p) (ds_w_size ds) (Api14.dcopy14_prev_n ds) psrc pj (ds_prev ds));
      [exact PD | exact PS | exact PJ | exact PA | lia | exact LPJ | exact LPS | lia | lia | lia | lia | lia]. }
  split.
  { unfold DS6p.ds6p_headA; cpy_cbn. eapply arr_copy; [exact HA' | exact HS | exact HD | lia | rewrite Z2Nat.id by lia; lia
                            | lia | rewrite Z2Nat.id by lia; lia | lia | right; rewrite Z2Nat.id by lia; lia]. }
  split.
  { unfold DS6p.ds6p_pendA. cpy_cbn.
    replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in BD, BS, BJ, LBJ, LBS by lia.
    eapply (pend_cells14 m mJ B (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4) (ds_pending_out ds) (ds_pending ds)
              (ds_lit_bufsize ds) (ds_sym_next ds) bsrc bj (ds_pending_buf ds));
      [exact BD | exact BS | exact BJ | exact PB | lia | exact LBJ | exact LBS | lia | lia | lia | lia | lia | lia
      | lia | lia | lia | lia]. }
  split; [exact BLK|].
  split.
  { unfold ZdRepP.dsk_wr. cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf DSLayout.p_strm].
    unfold DS6p.ds6p_SIZE. cpy_cbn.
    rewrite ?arr_len_blit, ?(blk_bytes_len _ (2 * ds_w_size ds)), ?(blk_ush_len _ (ds_w_size ds)),
            ?(blk_bytes_len _ (ds_lit_bufsize ds * 4)) by lia.
    refine (conj WNS (conj _ (conj _ (conj _ (conj _ W5))))).
    - exact W1.
    - replace (2 * ds_w_size ds) with (2 * ds_w_size ds) by lia. exact W2.
    - replace (2 * arr_len (ds_head ds)) with (2 * ds_hash_size ds) by lia. exact W3.
    - replace (ds_lit_bufsize ds * 4) with (4 * ds_lit_bufsize ds) by lia. exact W4. }
  split; [exact APT|].
  (* dsk_inv: the model's invariants of the source, the copy's addresses *)
  unfold ZdRepP.dsk_inv in INV |- *.
  destruct INV as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & I22 & I23).
  cpy_cbn. unfold DS6p.ds6p_SIZE.
  rewrite ?arr_len_blit, ?(blk_bytes_len _ (2 * ds_w_size ds)), ?(blk_ush_len _ (ds_w_size ds)),
          ?(blk_bytes_len _ (ds_lit_bufsize ds * 4)) by lia.
  repeat (split; [first [assumption | lia]|]). first [assumption | lia].
Qed.
