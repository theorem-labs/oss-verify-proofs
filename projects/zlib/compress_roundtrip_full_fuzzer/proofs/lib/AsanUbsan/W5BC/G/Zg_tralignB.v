(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* unit-d            B 1.4 DEV (b7 pre-pin view bytes; untabled): dsD's five witnesses (hD0..hD4) at the 3 closes, as Z_trfbitsA; source md5                                  *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_tralignB.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_tralignB.v from live:BOBB/Zg_tralignB.v, source md5                                  *)
(** * B.Zg_tralignB: _tr_align on gzio's patched both (ASan + UBSan) image, in the B lineage (gzio B2, the flush arms)

    trees.c's _tr_align: send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree) (code 0, length 7),
    bi_flush.  The B twin of [GzDAA.DAA_TrAlign] (ASan).  On the both image _tr_align keeps a 16-byte frame and
    tail-calls bi_flush (                  ), so the walk stops at bi_flush's entry with the state before it and
    [W5BC.G.Z_trfbitsA.bi_flush_specA] finishes.  Three paths: bi_valid 0..6 (both sends keep), 7..13 (send_code puts a
    short), 14..16 (send_bits puts a short).  The statement is [tr_align_stmtA]'s at bosegs. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trfbitsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

(** _tr_align's entry on the both image (patched-syms gzio_fuzzer-asanubsan) *)
Definition ZB_TR_ALIGN : Z := 0x98540.
Definition ZB_TRALIGN_STACK : Z := 16.

Section Stmt.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition tr_align_postB (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bosegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] m m'
         (wmono bosegs m m') (mem_inv bosegs m'))
       (stk bosegs m' lo (bv_unsigned sp) /\
        DSTAGs haG bosegs m' L (tr_align s) wsG hsG lbG).

Definition tr_align_stmtB : Prop :=
  forall (Σ : rts RT) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTAGs haG bosegs m L s wsG hsG lbG -> mem_inv bosegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk bosegs m lo (bv_unsigned sp) -> lo + ZB_TRALIGN_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  BINV (4 * lbG) s -> ds_pending (tr_align s) <= (4 * lbG) ->
  a0 = wz (dl_As L) ->
  evt bosegs (tr_align_postB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG s lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZB_TR_ALIGN) fc None m (seg_rom bosegs)).
End Stmt.

(** The state at bi_flush's call, per path; [tr_align] is bi_flush of it. *)
Section AlignB.
Variable s : deflate_state.
Local Notation A := (ds_pending_buf s).
Local Notation pend := (ds_pending s).
Local Notation bb := (ds_bi_buf s).
Local Notation bv := (ds_bi_valid s).
Local Notation nb := (sb_nb s 2).

Let Hnb : 0 <= nb < 2 ^ 16 := sb_nb_range s 2.

Lemma tr_alignB_k : 0 <= bv <= 6 -> tr_align s = tr_flush_bits (upd4 s A pend nb (bv + 10)).
Proof.
  intros H. rewrite tr_align_unfold. unfold tr_flush_bits. f_equal.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  f_equal. lia.
Qed.

Lemma tr_alignB_f : 7 <= bv <= 13 ->
  tr_align s = tr_flush_bits (upd4 s (arr_set (arr_set A pend (wrap8 (Z.land nb 255))) (pend + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
                                     (pend + 1 + 1) 0 (bv - 6)).
Proof.
  intros H. rewrite tr_align_unfold. unfold tr_flush_bits. f_equal.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_flush_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite (wrap16_mod' nb), (Z.mod_small nb) by exact Hnb.
  rewrite shiftr_wrap16_0.
  f_equal. unfold Buf_size. lia.
Qed.

Lemma tr_alignB_s : 14 <= bv <= 16 ->
  tr_align s = tr_flush_bits (upd4 s (arr_set (arr_set A pend (wrap8 (Z.land nb 255))) (pend + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)))
                                     (pend + 1 + 1) (Z.shiftr (wrap16 2) (16 - bv)) (bv - 6)).
Proof.
  intros H. rewrite tr_align_unfold. unfold tr_flush_bits. f_equal.
  rewrite (send_bits_flush_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; apply shiftr_wrap16_range; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  unfold Buf_size. f_equal. lia.
Qed.
End AlignB.

(** a shadow check's address computation (srli, add, lb/lbu), and the not-taken report branch *)
Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac pg := match goal with |- ?g => idtac g end.

(** bi_flush's post at the state before it, read as _tr_align's post *)
Lemma tr_align_post_of {ALLOC : allocator} : forall {wsG hsG lbG : Z} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  : word) (F : bvmap 5 word) (fc : fcsr0)
    (L : dlay) (s s' : deflate_state) (lo : Z) (m m' : mem) (ms' : machine_state),
  tr_align s = tr_flush_bits s' ->
  munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] m m' -> wmono bosegs m m' ->
  tr_flush_bits_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG s' lo m' ms' ->
  tr_align_postB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG s lo m ms'.
Proof.
  intros until ms'. intros EQ MU WM (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m'' & -> & MU2 & WM2 & MI2 & STK2 & DST2).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m''.
  split; [reflexivity|]. split; [exact (munch_trans _ _ _ _ MU MU2)|]. split; [exact (wmono_trans _ _ _ _ WM WM2)|].
  split; [exact MI2|]. split; [exact STK2|]. rewrite EQ. exact DST2.
Qed.

Section TA.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma tr_align_specB : tr_align_stmtB RT.
Proof using AF.
  unfold tr_align_stmtB. intros until m. intros ST MI CC HA LOW LV STK LO TOP BI ROOM ->. unfold ZB_TR_ALIGN, ZB_TRALIGN_STACK in *.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (sb_nb_range s 2) as RNB.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + (4 * lbG))] m) as MUf.
  pose proof ST as ST0.
  open_DSTAGs ST. lay_openAG LAY. pose proof (lnag_pend _ LENS) as LNP.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ HA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INb Hx)| apply wclient_nil]. }
  pose proof CC as CC0.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  open_D GD. open_A GA. open_pendGs Gpend.
  carve_frame 16%nat STK.

  (* a8c78 .. a8cbc: the frame, a0's null / alignment checks, the shadow base, bi_valid's shadow, its load *)
  zstep. zstep. gF. zs2. al8 (dl_As L). gF.
  zstep. zstep. clear G1. zstep. zstep. zstep. clear G2. zstep. zstep.
  ck3. sl. zs. zstep.
  at_pc 0x98588.
  (*                         *)
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia.
  - (* bi_valid <= 13: send_bits(2, 3) keeps *)
    assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity.
    (* a8dfc li 31; a8e00 bltu -> trap *)
    zstep. gF.
    (* a8e04 .. a8e10: bi_buf's shadow *)
    ck3. sl.
    (* a8e14 lh; a8e18 li 2; a8e1c sllw; a8e20 or *)
    zstep. zstep. zstep. zstep.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LOw : bv_unsigned w mod 2^16 = sb_nb s 2 mod 2^16)
      by (rewrite Ew, P.Z_tr_emit.sb_nb_canon by lia; apply P.Z_tr_emit.or_lh_sllw; lia).
    clear Ew.
    (* a8e24 sh (bi_buf |= 2 << bi_valid); a8e28 addw 3 *)
    zstep. zstep.
    assert (E3 : bv_swrap 32 (ds_bi_valid s + 3) = ds_bi_valid s + 3) by (apply bv_swrap_small; rewrite HM; lia).
    rewrite ?E3 in *.
    at_pc 0x986f4.
    (* a8e2c lb (bi_valid's shadow); a8e30 bnez *)
    zstep. sl.
    (* a8e34 auipc; a8e38 add (static_ltree); a8e3c li -1024; a8e40 sw bi_valid; a8e44 beq -> trap *)
    zstep. zstep. zstep. zs. gF.
    (* a8e48 li 10; a8e4c blt bi_valid, 10 *)
    zstep. zstep. if_cases K2; zify_cond K2; rewrite ?signed_wz in K2 by lia.
    + (* bi_valid + 3 < 10: send_code(0, 7) keeps; a8f70 li 31; a8f74 bltu -> trap; a8f78 add 7 *)
      at_pc 0x98838.
      zstep. gF. zstep.
      (* a8f7c lb; a8f80 bnez; a8f84 sw bi_valid *)
      zstep. sl. zs.
      (* a8f88 ld ra; a8f8c add sp 16; a8f90 j bi_flush *)
      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      at_pc 0x9824c.
      pose proof (tr_alignB_k s ltac:(lia)) as EQ.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mX end.
      eapply evt_mono.
      { apply (@bi_flush_specA _ RT AF wsG hsG lbG Σ L (upd4 s (ds_pending_buf s) (ds_pending s) (sb_nb s 2)
        (ds_bi_valid s + 10)) lo).
        - tr_groupsAGs MUf.
          constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                       | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| assumption| assumption].
        - exact MI.
        - exact (af_client_consts RT AF Σ mX (AM mX MU WM)).
        - exact (AM mX MU WM).
        - exact LOW.
        - exact LV.
        - exact STK.
        - unfold ZA_TRFBITS_STACK. lia.
        - unfold USTACK_TOP. lia.
        - unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending. lia.
        - rewrite <- EQ. exact ROOM.
        - reflexivity. }
      intros ms' P. exact (tr_align_post_of ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s _ lo m mX ms' EQ MU WM P).
    + (* bi_valid + 3 >= 10: send_code(0, 7) puts a short *)
      assert (RP2 : ds_pending s + 1 + 1 <= 4 * lbG).
      { pose proof ROOM as R. rewrite (tr_alignB_f s ltac:(lia)) in R. unfold tr_flush_bits in R.
        rewrite bi_flush_eq0 in R by (rewrite upd4_bi_valid; unfold Buf_size; lia). rewrite upd4_pending in R. exact R. }
      (* a8e50 li 31; a8e54 bltu -> trap *)
      zstep. gF.
      (* a8e58 .. a8e64: bi_buf's shadow (t0) *)
      ck3. sl.
      (* a8e68 add a3 = &pending_buf; its shadow (t1) *)
      zstep. ck3. sl.
      (* a8e7c add a4 = &pending; its shadow (t2) *)
      zstep. ck3. sl.
      (* a8e90 ld pending; a8e94 ld pending_buf; a8e98 lhu bi_buf; a8e9c add; a8ea0 add; a8ea4 sd pending + 1 *)
      zstep. zstep. zstep. zstep. zstep. zs.
      (* a8ea8 bltu; a8eac snez; a8eb0 seqz; a8eb4 xor; a8eb8 beqz; a8ebc beqz pending_buf *)
      gF. zstep. zstep. zstep. gX. gF.
      ck3. sl.
      pb_store Gpend (ds_pending_buf s) (4 * lbG) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))
               ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact LOw).
      zstep. sl. zstep. sl. zstep. sl.
      (* a8eec ld pending; a8ef0 ld pending_buf; a8ef4 lbu bi_buf's high byte; a8ef8 add; a8efc add; a8f00 sd *)
      zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zs.
      gF. zstep. zstep. zstep. gX. gF.
      ck3. sl.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * lbG) (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LOw).
      (* a8f30 lb; a8f34 bnez; a8f38 lw bi_valid *)
      zstep. sl. zs.
      (* a8f3c li 16; a8f40 sub; a8f44 subw; a8f48 bne -> trap (UBSan: 16 - bi_valid in int) *)
      zstep. zstep. zstep.
      assert (E13 : bv_swrap 32 (16 - (ds_bi_valid s + 3)) = 16 + - (ds_bi_valid s + 3))
        by (rewrite bv_swrap_small by (rewrite HM; lia); lia).
      rewrite E13. gF.
      (* a8f4c sext.w; a8f50 li 31; a8f54 bltu -> trap *)
      zstep. rewrite ?sx32_wz, ?bv_swrap32_id by lia. zstep. gF.
      (* a8f58 lb; a8f5c bnez *)
      zstep. sl.
      (* a8f60 addw -9; a8f64 sh zero (bi_buf = 0); a8f68 blt -> a8f7c *)
      zstep.
      assert (E6 : bv_swrap 32 (ds_bi_valid s + 3 + -9) = ds_bi_valid s - 6) by (rewrite bv_swrap_small; [lia| rewrite HM; lia]).
      rewrite ?E6 in *.
      zstep. gT.
      at_pc 0x98844.
      zstep. sl. zs.
      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      at_pc 0x9824c.
      pose proof (tr_alignB_f s ltac:(lia)) as EQ.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mX end.
      eapply evt_mono.
      { apply (@bi_flush_specA _ RT AF wsG hsG lbG Σ L
                 (upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1)
                                  (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                       (ds_pending s + 1 + 1) 0 (ds_bi_valid s - 6)) lo).
        - tr_groupsAGs MUf.
          constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                       | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| assumption| assumption].
        - exact MI.
        - exact (af_client_consts RT AF Σ mX (AM mX MU WM)).
        - exact (AM mX MU WM).
        - exact LOW.
        - exact LV.
        - exact STK.
        - unfold ZA_TRFBITS_STACK. lia.
        - unfold USTACK_TOP. lia.
        - unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending. lia.
        - rewrite <- EQ. exact ROOM.
        - reflexivity. }
      intros ms' P. exact (tr_align_post_of ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s _ lo m mX ms' EQ MU WM P).
  - (* bi_valid 14..16: send_bits(2, 3) puts a short *)
    assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity.
    assert (RP3 : ds_pending s + 1 + 1 + 1 <= 4 * lbG).
    { pose proof ROOM as R. rewrite (tr_alignB_s s ltac:(lia)) in R. unfold tr_flush_bits in R.
      rewrite bi_flush_eq8 in R by (rewrite upd4_bi_valid; lia). rewrite !upd4_pending in R. exact R. }
    (* a8cc4 li 29; a8cc8 bltu -> trap *)
    zstep. gF.
    ck3. sl.
    (* a8cdc li 2; a8ce0 lh; a8ce4 add a3 = &pending_buf; a8ce8 sllw; a8cec srl; a8cf0 or *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LOw : bv_unsigned w mod 2^16 = sb_nb s 2 mod 2^16)
      by (rewrite Ew, P.Z_tr_emit.sb_nb_canon by lia; apply P.Z_tr_emit.or_lh_sllw; lia).
    clear Ew.
    (* a8cf4 sh; a8cf8 add t1; a8cfc lbu; a8d00 bnez *)
    zstep. zstep. zstep. sl.
    (* a8d04 add a4 = &pending; its shadow *)
    zstep. ck3. sl.
    (* a8d18 ld pending; a8d1c ld pending_buf; a8d20 add; a8d24 add; a8d28 sd *)
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend (ds_pending_buf s) (4 * lbG) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LOw).
    zstep. sl. zstep. sl. zstep. sl.
    (* a8d70 ld pending; a8d74 ld pending_buf; a8d78 lbu high byte; a8d7c add; a8d80 add; a8d84 sd *)
    zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * lbG) (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LOw).
    (* a8db4 lb; a8db8 bnez; a8dbc lw bi_valid *)
    zstep. sl. zs.
    (* a8dc0 li 16; a8dc4 sub; a8dc8 subw; a8dcc bne -> trap; a8dd0 sext.w; a8dd4 li 31; a8dd8 bltu -> trap *)
    zstep. zstep. zstep.
    assert (E16 : bv_swrap 32 (16 - ds_bi_valid s) = 16 + - ds_bi_valid s)
      by (rewrite bv_swrap_small by (rewrite HM; lia); lia).
    rewrite E16. gF.
    zstep. rewrite ?sx32_wz, ?bv_swrap32_id by lia. zstep. gF.
    (* a8ddc lb; a8de0 bnez *)
    zstep. sl.
    (* a8de4 li 2; a8de8 srlw; a8dec addw -13; a8df0 sh; a8df4 blt -> a8e2c *)
    zstep. zstep. zstep.
    assert (E13b : bv_swrap 32 (ds_bi_valid s + -13) = ds_bi_valid s - 13) by (rewrite bv_swrap_small; [lia| rewrite HM; lia]).
    rewrite ?E13b in *.
    zstep. gT.
    at_pc 0x986f4.
    zstep. sl.
    zstep. zstep. zstep. zs. gF.
    zstep. gT.
    at_pc 0x98838.
    zstep. gF. zstep.
    zstep. sl. zs.
    zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
    at_pc 0x9824c.
    pose proof (tr_alignB_s s ltac:(lia)) as EQ.
    pose proof (shiftr_wrap16_range 2 (16 - ds_bi_valid s) ltac:(lia)) as R2.
    (* bi_buf = 2 >> (16 - bi_valid), as srlw left it *)
    assert (EB2 : bv_swrap 32 (2 ≫ ((16 + - ds_bi_valid s) mod 32)) = Z.shiftr (wrap16 2) (16 - ds_bi_valid s)).
    { rewrite (Z.mod_small (16 + - ds_bi_valid s) 32) by lia. replace (16 + - ds_bi_valid s) with (16 - ds_bi_valid s) by lia.
      change (wrap16 2) with 2 in R2 |- *. apply bv_swrap_small. rewrite HM. lia. }
    rewrite EB2 in GD.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mX end.
    eapply evt_mono.
    { apply (@bi_flush_specA _ RT AF wsG hsG lbG Σ L
               (upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1)
                                (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                     (ds_pending s + 1 + 1) (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s - 6)) lo).
      - tr_groupsAGs MUf.
        constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                     | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| assumption| assumption].
      - exact MI.
      - exact (af_client_consts RT AF Σ mX (AM mX MU WM)).
      - exact (AM mX MU WM).
      - exact LOW.
      - exact LV.
      - exact STK.
      - unfold ZA_TRFBITS_STACK. lia.
      - unfold USTACK_TOP. lia.
      - unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending. lia.
      - rewrite <- EQ. exact ROOM.
      - reflexivity. }
    intros ms' P. exact (tr_align_post_of ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s _ lo m mX ms' EQ MU WM P).
Qed.
End TA.
