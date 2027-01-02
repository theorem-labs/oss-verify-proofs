(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 143 of its 177 lines of code are new or changed and 413 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_fwA_sloop.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_fw_slide Z_fw_read.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_fwA_defs Z_bkit Z_fwA_w0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bsegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Ltac dsred_in H :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd] in H.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Lemma shm_machA : forall v, 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? 32768) + -1) mod 18446744073709551616) ((v + Z.opp 32768) mod 18446744073709551616) = shm 32768 v.
Proof.
  intros v Hv. rewrite shm_small by lia. destruct (Z.leb_spec 32768 v) as [C|C].
  - rewrite (Z.mod_small (v + Z.opp 32768)) by lia. replace (v <? 32768) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
  - replace ((v + Z.opp 32768) mod 18446744073709551616) with (v - 32768 + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? 32768) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

Section SL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z) (gp tp : word) (me : mem).
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LO : lo + 512 <= sp.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis AM : forall m', munch (fw_W L lo sp) me m' -> wmono bsegs me m' -> ART RT Σ m'.

Lemma S_INp : In (dl_Ap L, 65536) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma S_INh : In (dl_Ah L, 65536) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Lemma fwA_shloop1 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> munch (fw_W L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ah L) (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L - 2)) (wz 32768) (wz 0) (wz (dl_Ah L)) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH1X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ah L, dl_Ah L + 65536)] m m' /\ wmono bsegs m m'
      /\ munch (fw_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ah L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L + 2 * (k - 1))) (wz 32768) (wz k) (wz (dl_Ah L + 2 * k)) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH1) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH1. unfold fw_W in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof S_INh as INh.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ah L, dl_Ah L + 65536)] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ah L + 2 * k + -2)) with (wz (dl_Ah L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 (dl_Ah L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 (dl_Ah L) (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (dl_Ah L + 2 * (k - 1) + -2)) with (wz (dl_Ah L + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (dl_Ah L + 2 * (k - 1))) with (wz (dl_Ah L + 2 * (k - 1))) by reflexivity.
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y14 & y15 & m2 & -> & MU2 & WM2 & REST). exists y14, y15, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  -
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (dl_Ah L + 2 * (k - 1) + -2)) with (wz (dl_Ah L - 2)) by (f_equal; lia). replace (wz (dl_Ah L + 2 * (k - 1))) with (wz (dl_Ah L)) by (f_equal; lia).
    replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    zstep. apply evt_done. unfold FW_SH1X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.

Lemma fwA_shloop2 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> munch (fw_W L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ap L) (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L - 2)) (wz 32768) (wz (dl_Ap L)) (wz 0) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH2X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ap L, dl_Ap L + 65536)] m m' /\ wmono bsegs m m'
      /\ munch (fw_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ap L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L + 2 * (k - 1))) (wz 32768) (wz (dl_Ap L + 2 * k)) (wz k) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH2) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH2. unfold fw_W in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof S_INp as INp.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 65536)] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ap L + 2 * k + -2)) with (wz (dl_Ap L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 (dl_Ap L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 (dl_Ap L) (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (dl_Ap L + 2 * (k - 1) + -2)) with (wz (dl_Ap L + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y14 & y15 & m2 & -> & MU2 & WM2 & REST). exists y14, y15, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  - replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (dl_Ap L + 2 * (k - 1) + -2)) with (wz (dl_Ap L - 2)) by (f_equal; lia). replace (wz (dl_Ap L + 2 * (k - 1))) with (wz (dl_Ap L)) by (f_equal; lia).
    replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    zstep. apply evt_done. unfold FW_SH2X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.
End SL.
