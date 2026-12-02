(* SPDX-License-Identifier: MIT *)
(** * GzDAB.DAB_TrAlign: _tr_align on gzio's both image (ASan + UBSan), the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_TrAlign.v

    trees.c's _tr_align: send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree) (code 0, length 7),
    bi_flush.  The statement is A's [tr_align_stmtA] with the image (asegs -> bsegs, 0x9c784 -> 0xaa544) swapped.
    On B the function keeps a 16-byte frame, its loads and stores are shadow-checked, and it adds UBSan checks
    (s non-NULL and 8-aligned, the shift exponents, the pointer additions of put_byte, the signed additions); it
    does NOT inline bi_flush: it restores ra / sp and TAIL-JUMPS to bi_flush (0xaa250), whose walk is G's
    [B.Z_trfbitsA.bi_flush_specA].  So the walk has three paths to the jump, by bi_valid: 0..6 (both sends keep),
    7..13 (send_code puts a short), 14..16 (send_bits puts a short); bi_flush_specA does the rest.  Every UBSan arm
    is decided by the state's ranges (BINV), none is assumed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_emit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_tremit Z_trees_iface Z_bkit Z_trfbitsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.

(** _tr_align's entry on gzio B (g6 listing: 0xaa544, 292 instructions; it ends in a tail jump to bi_flush) *)
Definition ZA_TR_ALIGN : Z := 0xaa504.
Definition ZA_TRALIGN_STACK : Z := 16.

Section Stmt.
Variable RT : rt_sig.

Definition tr_align_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (s : deflate_state) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ DST haI bsegs m' L (tr_align s).

Definition tr_align_stmtA : Prop :=
  forall (Σ : rts RT) (L : dlay) (s : deflate_state) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST haI bsegs m L s -> mem_inv bsegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunks L) -> In c (rt_live RT Σ)) ->
  stk bsegs m lo (bv_unsigned sp) -> lo + ZA_TRALIGN_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  BINV DS_PEND s -> ds_pending (tr_align s) <= DS_PEND ->
  a0 = wz (dl_As L) ->
  evt bsegs (tr_align_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_TR_ALIGN) fc None m (seg_rom bsegs)).
End Stmt.

(** [GzDA.DA_TrAlign.tr_align_eq4], image-free: bi_valid 14..16 (as in projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_TrAlign.v) *)
Lemma tr_align_eq4 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> 14 <= ds_bi_valid s <= 16 ->
  tr_align s = upd4 s (arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                         (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                                (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))))
                      (ds_pending s + 1 + 1 + 1) (Z.shiftr (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) 8) (ds_bi_valid s - 14).
Proof.
  intros s Hbb H. rewrite tr_align_unfold.
  rewrite (send_bits_flush_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; apply shiftr_wrap16_range; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq8 by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  unfold Buf_size. f_equal. lia.
Qed.

(** _tr_align's two sends before its tail jump to bi_flush, at each bi_valid range (image-free) *)
Lemma tr_align_flush_eq : forall s, tr_align s = tr_flush_bits (send_bits (send_bits s 2 3) 0 7).
Proof. intros s. rewrite tr_align_unfold. reflexivity. Qed.

Lemma ta_send_eqA : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> 0 <= ds_bi_valid s <= 6 ->
  send_bits (send_bits s 2 3) 0 7 = upd4 s (ds_pending_buf s) (ds_pending s) (sb_nb s 2) (ds_bi_valid s + 10).
Proof.
  intros s Hbb H.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite ?upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite ?upd4_bi_buf; apply sb_nb_range).
  rewrite ?upd4_pending_buf, ?upd4_pending, ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_upd4.
  f_equal. lia.
Qed.

Lemma ta_send_eqB : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> 7 <= ds_bi_valid s <= 13 ->
  send_bits (send_bits s 2 3) 0 7 =
    upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                    (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
         (ds_pending s + 1 + 1) 0 (ds_bi_valid s - 6).
Proof.
  intros s Hbb H.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_flush_eq by (rewrite ?upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite ?upd4_bi_buf; apply sb_nb_range).
  rewrite ?upd4_pending_buf, ?upd4_pending, ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_upd4.
  rewrite shiftr_wrap16_0.
  f_equal. unfold Buf_size. lia.
Qed.

Lemma ta_send_eqC : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> 14 <= ds_bi_valid s <= 16 ->
  send_bits (send_bits s 2 3) 0 7 =
    upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                    (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
         (ds_pending s + 1 + 1) (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s - 6).
Proof.
  intros s Hbb H.
  rewrite (send_bits_flush_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite ?upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite ?upd4_bi_buf; apply shiftr_wrap16_range; unfold Buf_size; lia).
  rewrite ?upd4_pending_buf, ?upd4_pending, ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_upd4.
  unfold Buf_size. f_equal. lia.
Qed.

Section TA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma tr_align_specA : tr_align_stmtA RT.
Proof using AF.
  unfold tr_align_stmtA. intros until m. intros ST MI CC HA LOW LV STK LO TOP BI ROOM ->. unfold ZA_TR_ALIGN, ZA_TRALIGN_STACK in *.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (sb_nb_range s 2) as RNB.
  pose proof CC as CC0.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MUf.
  open_DST ST. lay_openA LAY. pose proof (ln_pend _ LENS) as LNP.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ HA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INb Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity.
  open_D GD. open_A GA. open_pend Gpend.
  carve_frame 16%nat STK.
  (* frame; UBSan: s non-NULL and 8-aligned *)
  zstep. zstep. gF. zs2. al8 (dl_As L). gF.
  (* the shadow base; bi_buf / bi_valid addresses *)
  zstep. zstep. clear G1. zstep. zstep. zstep. clear G2. zstep. zstep.
  (* bi_valid's shadow, its load, the bi_valid <= 13 test *)
  ck3. sl. zs. zstep.
  zstep. br_cases K.
  - (* bi_valid <= 13: send_bits(2, 3) keeps: bi_buf |= 2 << bi_valid, bi_valid += 3 *)
    zstep. gF.
    ck3. sl.
    zstep. zstep. zstep. zstep.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LOw : bv_unsigned w mod 2^16 = sb_nb s 2 mod 2^16)
      by (rewrite Ew, P.Z_tr_emit.sb_nb_canon by lia; apply P.Z_tr_emit.or_lh_sllw; lia).
    clear Ew.
    zs.
    zstep.
    assert (E3 : bv_swrap 32 (ds_bi_valid s + 3) = ds_bi_valid s + 3) by (apply bv_swrap_small; rewrite HM; lia).
    rewrite ?E3 in *.
    zstep. sl.
    zstep. zstep. zstep. zs.
    gF.
    zstep. zstep. br_cases K2.
    + (* bi_valid + 3 < 10: send_code(0, 7) keeps: bi_valid += 7; then the tail jump *)
      zstep. gF.
      zstep. zstep. sl. zs.
      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      (* at bi_flush (0xaa250) with s' = upd4 s PB PD (sb_nb s 2) (bi_valid + 10) *)
      rewrite (tr_align_flush_eq s), (ta_send_eqA s RBB ltac:(lia)) in ROOM.
      eapply evt_mono.
      { eapply (bi_flush_specA RT AF Σ L (upd4 s (ds_pending_buf s) (ds_pending s) (sb_nb s 2) (ds_bi_valid s + 10)) lo).
        - tr_groupsA MUf.
          constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                       | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| unfold dpend, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
        - eassumption.
        - exact (af_client_consts RT AF Σ _ (AM _ MU WM)).
        - exact (AM _ MU WM).
        - exact LOW.
        - exact LV.
        - exact STK.
        - unfold ZA_TRFBITS_STACK. lia.
        - unfold USTACK_TOP. lia.
        - unfold BINV. rewrite ?upd4_bi_valid, ?upd4_bi_buf, ?upd4_pending. lia.
        - exact ROOM.
        - reflexivity. }
      intros ms' (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & u14 & m' & -> & MU' & WM' & MI' & STK' & DST').
      unfold tr_align_postA. do 15 eexists. exists m'.
      split; [reflexivity|]. split; [exact (munch_trans _ _ _ _ MU MU')|]. split; [exact (wmono_trans _ _ _ _ WM WM')|].
      split; [exact MI'|]. split; [exact STK'|].
      rewrite (tr_align_flush_eq s), (ta_send_eqA s RBB ltac:(lia)). exact DST'.
    + (* bi_valid 7..13: send_code(0, 7) puts a short, bi_buf = 0, bi_valid += 7 - 16; then the tail jump *)
      pose proof ROOM as ROOM0. rewrite (tr_align_eq3 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
      zstep. gF.
      ck3. sl. zstep. ck3. sl. zstep. ck3. sl.
      zstep. zstep. zstep. zstep. zstep. zs.
      gF. zstep. zstep. zstep. gX. gF.
      ck3. sl.
      pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))
               ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact LOw).
      zstep. sl. zstep. sl. zstep. sl.
      zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zs.
      gF. zstep. zstep. zstep. gX. gF.
      ck3. sl.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) 65536 (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LOw).
      zstep. sl.
      zs. zstep. zstep. zs2. gF.
      zs2. zstep. gF.
      zstep. sl.
      zs2.
      zs.
      zstep. br_cases K3; [| exfalso; lia].
      zstep. sl. zs.
      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      (* at bi_flush with s' = the short put, bi_buf 0, bi_valid - 6 *)
      rewrite (tr_align_flush_eq s), (ta_send_eqB s RBB ltac:(lia)) in ROOM0.
      eapply evt_mono.
      { eapply (bi_flush_specA RT AF Σ L
                  (upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                   (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                        (ds_pending s + 1 + 1) 0 (ds_bi_valid s - 6)) lo).
        - tr_groupsA MUf.
          constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                       | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| unfold dpend, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
        - eassumption.
        - exact (af_client_consts RT AF Σ _ (AM _ MU WM)).
        - exact (AM _ MU WM).
        - exact LOW.
        - exact LV.
        - exact STK.
        - unfold ZA_TRFBITS_STACK. lia.
        - unfold USTACK_TOP. lia.
        - unfold BINV. rewrite ?upd4_bi_valid, ?upd4_bi_buf, ?upd4_pending. lia.
        - exact ROOM0.
        - reflexivity. }
      intros ms' (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & u14 & m' & -> & MU' & WM' & MI' & STK' & DST').
      unfold tr_align_postA. do 15 eexists. exists m'.
      split; [reflexivity|]. split; [exact (munch_trans _ _ _ _ MU MU')|]. split; [exact (wmono_trans _ _ _ _ WM WM')|].
      split; [exact MI'|]. split; [exact STK'|].
      rewrite (tr_align_flush_eq s), (ta_send_eqB s RBB ltac:(lia)). exact DST'.
  - (* bi_valid 14..16: send_bits(2, 3) puts a short, bi_buf = 2 >> (16 - bi_valid), bi_valid -= 13 *)
    pose proof ROOM as ROOM0. rewrite (tr_align_eq4 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
    zstep. gF.
    ck3. sl.
    zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LOw : bv_unsigned w mod 2^16 = sb_nb s 2 mod 2^16)
      by (rewrite Ew, P.Z_tr_emit.sb_nb_canon by lia; apply P.Z_tr_emit.or_lh_sllw; lia).
    clear Ew.
    zs.
    zstep. zstep. sl.
    zstep. ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))
             ltac:(apply lo8_wrap8_land; exact LOw).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) 65536 (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LOw).
    zstep. sl.
    zs. zstep. zstep. zs2. gF.
    zs2. zstep. gF.
    zstep. sl.
    zstep. zstep.
    (* bi_buf = 2 >> (16 - bi_valid) *)
    replace (16 + - ds_bi_valid s) with (16 - ds_bi_valid s) in * by lia.
    rewrite (Z.mod_small (16 - ds_bi_valid s) 32) by lia.
    assert (R2 : 0 <= Z.shiftr (wrap16 2) (16 - ds_bi_valid s) <= 2).
    { change (wrap16 2) with 2. rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (16 - ds_bi_valid s) ltac:(lia) ltac:(lia)) as P.
      split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]. }
    replace (bv_swrap 32 (Z.shiftr 2 (16 - ds_bi_valid s))) with (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))
      by (change (wrap16 2) with 2 in *; symmetry; apply bv_swrap_small; rewrite HM; lia).
    zs2. zs.
    zstep. br_cases K2; [| exfalso; lia].
    (* the join at 0xaa6f8: store bi_valid - 13; send_code(0, 7) keeps: bi_valid += 7 *)
    zstep. sl.
    zstep. zstep. zstep. zs.
    gF.
    zstep. zstep. br_cases K3; [| exfalso; lia].
    zstep. gF.
    zstep. zstep. sl. zs.
    zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
    (* at bi_flush *)
    rewrite (tr_align_flush_eq s), (ta_send_eqC s RBB ltac:(lia)) in ROOM0.
    pose proof (shiftr_wrap16_range 2 (16 - ds_bi_valid s) ltac:(lia)) as RSH.
    eapply evt_mono.
    { eapply (bi_flush_specA RT AF Σ L
                (upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                 (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                      (ds_pending s + 1 + 1) (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s - 6)) lo).
      - tr_groupsA MUf.
        constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                     | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| unfold dpend, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
      - eassumption.
      - exact (af_client_consts RT AF Σ _ (AM _ MU WM)).
      - exact (AM _ MU WM).
      - exact LOW.
      - exact LV.
      - exact STK.
      - unfold ZA_TRFBITS_STACK. lia.
      - unfold USTACK_TOP. lia.
      - unfold BINV. rewrite ?upd4_bi_valid, ?upd4_bi_buf, ?upd4_pending. lia.
      - exact ROOM0.
      - reflexivity. }
    intros ms' (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & u14 & m' & -> & MU' & WM' & MI' & STK' & DST').
    unfold tr_align_postA. do 15 eexists. exists m'.
    split; [reflexivity|]. split; [exact (munch_trans _ _ _ _ MU MU')|]. split; [exact (wmono_trans _ _ _ _ WM WM')|].
    split; [exact MI'|]. split; [exact STK'|].
    rewrite (tr_align_flush_eq s), (ta_send_eqC s RBB ltac:(lia)). exact DST'.
Qed.
End TA.
