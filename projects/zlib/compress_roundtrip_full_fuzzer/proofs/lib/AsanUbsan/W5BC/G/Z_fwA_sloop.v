(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_fwA_sloop.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_fwA_sloop.v from live:BOBB/Z_fwA_sloop.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_fwA_w0.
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

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bosegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bosegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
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

Lemma shm_machA : forall WS v, 0 < WS <= 32768 -> 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? WS) + -1) mod 18446744073709551616) ((v + Z.opp WS) mod 18446744073709551616) = shm WS v.
Proof.
  intros WS v HW Hv. rewrite shm_small by lia. destruct (Z.leb_spec WS v) as [C|C].
  - rewrite (Z.mod_small (v + Z.opp WS)) by lia. replace (v <? WS) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
  - replace ((v + Z.opp WS) mod 18446744073709551616) with (v - WS + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? WS) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

Section SL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (lo sp : Z) (gp tp : word) (me : mem).
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LO : lo + 512 <= sp.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis AM : forall m', munch (fw_W L wsG hsG lbG lo sp) me m' -> wmono bosegs me m' -> ART RT Σ m'.

Lemma S_INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma S_INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Lemma fwA_shloop1 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  k = Z.of_nat (S n) -> k <= hsG -> munch (fw_W L wsG hsG lbG lo sp) me m -> wmono bosegs me m ->
  u8arr bosegs m (dl_Ah L) (u16s (av16 a hsG)) -> arr_len a = hsG -> (forall i, 0 <= i < hsG -> 0 <= arr_get a i < 65536) -> mem_inv bosegs m ->
  evt bosegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L - 2)) (wz wsG) (wz 0) (wz (dl_Ah L)) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH1X) fc None m' (seg_rom bosegs)
      /\ munch [(dl_Ah L, dl_Ah L + 2 * hsG)] m m' /\ wmono bosegs m m'
      /\ munch (fw_W L wsG hsG lbG lo sp) me m' /\ wmono bosegs me m' /\ mem_inv bosegs m' /\ u8arr bosegs m' (dl_Ah L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k wsG) hsG)))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ah L + 2 * (k - 1))) (wz wsG) (wz k) (wz (dl_Ah L + 2 * k)) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH1) fc None m (seg_rom bosegs)).
Proof using ALLOC AF LAY BEL LOW LV LO SPH AM GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH1. unfold fw_W in MU, AM |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof S_INh as INh.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a hsG ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ah L, dl_Ah L + 2 * hsG)] m) as MU0. pose proof (wmono_refl bosegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ah L + 2 * k + -2)) with (wz (dl_Ah L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a hsG (dl_Ah L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA wsG (arr_get a (k - 1)) ltac:(lia)) by exact Rv.
  pose proof (shm_range wsG (arr_get a (k - 1))) as Rsh.
  st16 ARR a hsG (dl_Ah L) (k - 1) (shm wsG (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a wsG) by exact K1. cbv zeta.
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
    zstep. apply evt_done. unfold FW_SH1X. exn_3.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.

Lemma fwA_shloop2 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  k = Z.of_nat (S n) -> k <= wsG -> munch (fw_W L wsG hsG lbG lo sp) me m -> wmono bosegs me m ->
  u8arr bosegs m (dl_Ap L) (u16s (av16 a wsG)) -> arr_len a = wsG -> (forall i, 0 <= i < wsG -> 0 <= arr_get a i < 65536) -> mem_inv bosegs m ->
  evt bosegs (fun ms' => exists x14' x15' m',
      ms' = MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L - 2)) (wz wsG) (wz (dl_Ap L)) (wz 0) x14' x15' x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
               F (wz FW_SH2X) fc None m' (seg_rom bosegs)
      /\ munch [(dl_Ap L, dl_Ap L + 2 * wsG)] m m' /\ wmono bosegs m m'
      /\ munch (fw_W L wsG hsG lbG lo sp) me m' /\ wmono bosegs me m' /\ mem_inv bosegs m' /\ u8arr bosegs m' (dl_Ap L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k wsG) wsG)))
    (MS (fwR L sp gp tp x1 x5 x6 x7 (wz (dl_Ap L + 2 * (k - 1))) (wz wsG) (wz (dl_Ap L + 2 * k)) (wz k) x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_SH2) fc None m (seg_rom bosegs)).
Proof using ALLOC AF LAY BEL LOW LV LO SPH AM GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold fwR, FW_SH2. unfold fw_W in MU, AM |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof S_INp as INp.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a wsG ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * wsG)] m) as MU0. pose proof (wmono_refl bosegs m) as WM0.
  gF. zstep. zstep. zstep. zstep. if_false.
  zstep. replace (wz (dl_Ap L + 2 * k + -2)) with (wz (dl_Ap L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a wsG (dl_Ap L) (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machA wsG (arr_get a (k - 1)) ltac:(lia)) by exact Rv.
  pose proof (shm_range wsG (arr_get a (k - 1))) as Rsh.
  st16 ARR a wsG (dl_Ap L) (k - 1) (shm wsG (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a wsG) by exact K1. cbv zeta.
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
    zstep. apply evt_done. unfold FW_SH2X. exn_3.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.
End SL.
