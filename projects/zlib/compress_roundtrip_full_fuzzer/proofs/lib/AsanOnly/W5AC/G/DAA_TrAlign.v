(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_TrAlign.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): GzDAA/DAA_TrAlign.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2b84a6bbd5e2efccbff34c21ab16edfc *)
(** * GzDAA.DAA_TrAlign: _tr_align on an ASan image, in compress tier 1's A/ lineage (gzio P2a)

    trees.c's _tr_align: send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree) (code 0, length 7),
    bi_flush.  A leaf with a 16-byte frame, its loads and stores shadow-checked.  The statement is the plain
    [GzDA.DA_Stmt.tr_align_stmt] in the shape of tier 1's [A.Z_trees_iface.tr_flush_bits_stmtA]; the walk follows
    [GzDA.DA_TrAlign]'s four paths (bi_valid 0..5, 6, 7..13, 14..16) with the checks of [A.Z_trfbitsA]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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

(** a shadow check's address computation (srli, add, lb/lbu), and the not-taken report branch *)
Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.

(** _tr_align's entry in gzio_fuzzer-asan.  The code is compress_fuzzer-asan's at         (where this walk was first
    written) but for the GOT slot offset of the shadow base load. *)
Definition ZA_TR_ALIGN : Z := 0x9834c.
Definition ZA_TRALIGN_STACK : Z := 16.

Section Stmt.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition tr_align_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] m m'
         (wmono asegs m m') (mem_inv asegs m'))
       (stk asegs m' lo (bv_unsigned sp) /\
        DSTAGs haG asegs m' L (tr_align s) wsG hsG lbG).

Definition tr_align_stmtA : Prop :=
  forall (Σ : rts RT) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTAGs haG asegs m L s wsG hsG lbG -> mem_inv asegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk asegs m lo (bv_unsigned sp) -> lo + ZA_TRALIGN_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  BINV (4 * lbG) s -> ds_pending (tr_align s) <= (4 * lbG) ->
  a0 = wz (dl_As L) ->
  evt asegs (tr_align_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG s lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_TR_ALIGN) fc None m (seg_rom asegs)).
End Stmt.

(** [GzDA.DA_TrAlign.tr_align_eq4], image-free: bi_valid 14..16 *)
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

(** the high byte of a 16-bit cell, read back (lbu 1(p)), as a word ([GzDA.DA_TrAlign.hi8_16]'s word form) *)
Lemma hi8_word : forall (w : word) y, bv_unsigned w mod 2^16 = y mod 2^16 -> 0 <= y < 2^16 ->
  wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) = wz (Z.shiftr y 8).
Proof.
  intros w y H Hy. f_equal.
  pose proof (hi8_lo16 w y H) as E.
  set (V := bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) in *.
  assert (RV : 0 <= V < 2^8).
  { subst V. pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) as R. unfold bv_modulus in R. cbn in R. cbn. lia. }
  assert (Rs : 0 <= Z.shiftr y 8 < 2^8).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  rewrite unsigned_lit in E by lia. rewrite (Z.mod_small V) in E by lia.
  rewrite E, wrap8_mod, wrap16_mod, (Z.mod_small y) by lia. rewrite !Z.mod_small; lia.
Qed.

Section TA.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma tr_align_specA : tr_align_stmtA RT.
Proof using AF.
  unfold tr_align_stmtA. intros until m. intros ST MI CC HA LOW LV STK LO TOP BI ROOM ->. unfold ZA_TR_ALIGN, ZA_TRALIGN_STACK in *.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (sb_nb_range s 2) as RNB.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG))] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + (4 * lbG))] m) as MUf.
  open_DSTAGs ST. lay_openAG LAY. pose proof (lnag_pend _ LENS) as LNP.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ HA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INb Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  open_D GD. open_A GA. open_pendGs Gpend.
  carve_frame 16%nat STK.
  zstep. zstep. zstep. zstep. zstep. clear G1. zstep. zstep. clear G2.
  (* bi_valid's shadow, bi_buf's shadow, the loads *)
  zstep. zstep. ck3. sl. zstep. zstep. ck3. zstep. sl.
  replace (sx32 (wz (ds_bi_valid s))) with (wz (ds_bi_valid s))
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
  (* send_bits(2, 3): bi_buf |= 2 << bi_valid *)
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
  assert (LOw : bv_unsigned w mod 2^16 = sb_nb s 2 mod 2^16)
    by (rewrite Ew, P.Z_tr_emit.sb_nb_canon by lia; apply P.Z_tr_emit.or_lh_sllw; lia).
  clear Ew.
  zstep.
  zstep. br_cases K.
  - (* bi_valid < 14: send_bits(2, 3) keeps; bi_valid += 3 *)
    assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity.
    zstep. zstep. sl. zstep. zs.
    assert (E3 : bv_swrap 32 (ds_bi_valid s + 3) = ds_bi_valid s + 3) by (apply bv_swrap_small; rewrite HM; lia).
    rewrite E3 in *.
    zstep. br_cases K2; rewrite ?signed_wz in K2 by lia.
    + (* bi_valid + 3 < 10: send_code(0, 7) keeps; bi_valid += 7 *)
      zstep. zstep. sl. zstep. zs.
      assert (E10 : bv_swrap 32 (ds_bi_valid s + 10) = ds_bi_valid s + 10) by (apply bv_swrap_small; rewrite HM; lia).
      rewrite E10 in *.
      zstep. br_cases K3; rewrite ?unsigned_lit in K3 by lia.
      * (* bi_valid 0..5: bi_flush puts a byte *)
        rewrite (tr_align_eq1 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
        zstep. zstep. br_cases K4; rewrite ?signed_wz in K4 by lia; [exfalso; lia|].
        zstep. sl.
        zstep. ck3. sl. zstep. ck3. sl.
        zstep. zstep. zstep. zstep. zs.
        ck3. zstep. sl.
        pb_store Gpend (ds_pending_buf s) (4 * lbG) (dl_Ab L) (ds_pending s) (wrap8 (sb_nb s 2))
                 ltac:(apply lo8_wrap8; rewrite lo16_zx16; exact LOw).
        rd_c2 GD 55%nat 1. zstep. zs.
        zstep. sl. zstep.
        replace (sx32 (wz (ds_bi_valid s + 10))) with (wz (ds_bi_valid s + 10))
          by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
        zstep. zstep. sl. zs.
        zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
        apply evt_done. unfold tr_align_postA. do 15 eexists. eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
        rewrite (tr_align_eq1 s RBB ltac:(lia)). tr_groupsAGs MUf.
        rewrite (hi8_word w (sb_nb s 2) LOw RNB) in GD.
        constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                     | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| assumption| assumption].
      * (* bi_valid = 6: bi_flush puts a short *)
        rewrite (tr_align_eq2 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
        zstep. sl.
        zstep. ck3. sl. zstep. ck3. sl.
        zstep. zstep. zstep. zstep. zs.
        ck3. zstep. sl.
        pb_store Gpend (ds_pending_buf s) (4 * lbG) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))
                 ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact LOw).
        zstep. zstep. zstep. zstep. zs.
        ck3. rd_c2 GD 55%nat 1. zstep. sl. zstep.
        pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * lbG) (dl_Ab L) (ds_pending s + 1)
                 (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LOw).
        zs.
        zstep. zstep. if_true. zs.
        zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
        apply evt_done. unfold tr_align_postA. do 15 eexists. eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
        rewrite (tr_align_eq2 s RBB ltac:(lia)). tr_groupsAGs MUf.
        constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                     | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| assumption| assumption].
    + (* bi_valid 7..13: send_code(0, 7) puts a short; bi_valid -= 9 + 7 *)
      rewrite (tr_align_eq3 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
      zstep. sl.
      zstep. ck3. sl. zstep. ck3. sl.
      zstep. zstep. zstep. zstep. zs.
      ck3. zstep. sl.
      pb_store Gpend (ds_pending_buf s) (4 * lbG) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))
               ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact LOw).
      zstep. zstep. zstep. zstep. zs.
      ck3. rd_c2 GD 55%nat 1. zstep. sl.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * lbG) (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LOw).
      zs.
      zstep. sl. zstep.
      replace (sx32 (wz (ds_bi_valid s + 3))) with (wz (ds_bi_valid s + 3))
        by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
      zstep.
      assert (E6 : bv_swrap 32 (ds_bi_valid s + 3 + -9) = ds_bi_valid s - 6) by (rewrite bv_swrap_small; [lia| rewrite HM; lia]).
      rewrite ?E6 in *.
      zstep. zstep. sl.
      zstep. zs.
      zstep. br_cases K3; rewrite ?unsigned_lit in K3 by lia; [| exfalso; lia].
      zstep. zstep. br_cases K4; rewrite ?signed_wz in K4 by lia; [| exfalso; lia].
      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      apply evt_done. unfold tr_align_postA. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
      rewrite (tr_align_eq3 s RBB ltac:(lia)). tr_groupsAGs MUf.
      constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                   | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| assumption| assumption].
  - (* bi_valid 14..16: send_bits(2, 3) puts a short *)
    rewrite (tr_align_eq4 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
    zstep. ck3. sl. zstep. ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    ck3. sl.
    pb_store Gpend (ds_pending_buf s) (4 * lbG) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LOw).
    zstep. sl.
    zstep. zstep. zstep. zstep. zs.
    ck3. rd_c2 GD 55%nat 1. zstep. sl.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * lbG) (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LOw).
    (* bi_buf = 2 >> (16 - bi_valid), bi_valid -= 13 *)
    zstep. sl. zstep.
    replace (sx32 (wz (ds_bi_valid s))) with (wz (ds_bi_valid s))
      by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
    zstep. zstep. zstep. zstep.
    assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity.
    assert (E16 : bv_swrap 32 (16 - ds_bi_valid s) = 16 - ds_bi_valid s) by (apply bv_swrap_small; rewrite HM; lia).
    rewrite E16, (Z.mod_small (16 - ds_bi_valid s) 18446744073709551616), (Z.mod_small (16 - ds_bi_valid s) 32) by lia.
    assert (R2 : 0 <= Z.shiftr (wrap16 2) (16 - ds_bi_valid s) <= 2).
    { change (wrap16 2) with 2. rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (16 - ds_bi_valid s) ltac:(lia) ltac:(lia)) as P.
      split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]. }
    replace (bv_swrap 32 (Z.shiftr 2 (16 - ds_bi_valid s))) with (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))
      by (change (wrap16 2) with 2 in *; symmetry; apply bv_swrap_small; rewrite HM; lia).
    zs. zstep. zstep. zstep. sl. zstep. zs.
    (* send_code(0, 7) keeps (bi_valid - 13 + 7 <= 10) *)
    zstep. br_cases K2; [| exfalso; lia].
    zstep. zstep. sl. zstep. zs.
    (* bi_flush: bi_valid - 6 is 8..10, so one byte *)
    zstep. br_cases K3; [| exfalso; lia].
    zstep. zstep. br_cases K4; [exfalso; lia|].
    zstep. sl.
    zstep. ck3. sl. zstep. ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    ck3. zstep. rewrite ?zx16_small by lia. sl.
    pb_store Gpend (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1)
                            (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
             (4 * lbG) (dl_Ab L) (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))) ltac:(apply lo8_wz_wrap8; lia).
    rd_c2 GD 55%nat 1. zstep. zs.
    zstep. sl. zstep.
    assert (E6 : bv_swrap 32 (ds_bi_valid s + -6) = ds_bi_valid s + -6) by (apply bv_swrap_small; rewrite HM; lia).
    rewrite E6 in *.
    replace (sx32 (wz (ds_bi_valid s + -6))) with (wz (ds_bi_valid s + -6))
      by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
    zstep. zstep. sl. zs.
    zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
    apply evt_done. unfold tr_align_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    rewrite (tr_align_eq4 s RBB ltac:(lia)). tr_groupsAGs MUf.
    assert (EB : bv_unsigned (Z_to_bv 8 ((Z.shiftr (wrap16 2) (16 - ds_bi_valid s) mod 18446744073709551616) ≫ 8))
                 = Z.shiftr (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) 8).
    { rewrite (Z.mod_small _ 18446744073709551616) by lia.
      assert (Z0 : Z.shiftr (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) 8 = 0)
        by (rewrite (Z.shiftr_div_pow2 _ 8) by lia; apply Z.div_small; change (2 ^ 8) with 256; lia).
      rewrite Z0. reflexivity. }
    rewrite EB in GD. replace (ds_bi_valid s + -14) with (ds_bi_valid s - 14) in GD by lia.
    constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                 | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| assumption| assumption].
Qed.
End TA.
