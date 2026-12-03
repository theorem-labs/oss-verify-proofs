(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 274 of its 309 lines of code are new or changed and 412 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zl_slidehashA.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_fwA_defs Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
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

Definition ZLA_SLIDE_HASH : Z := 0xa1a38.
Definition ZLA_SH1 : Z := 0xa1ac8.
Definition ZLA_SH1X : Z := 0xa1b20.
Definition ZLA_SH2 : Z := 0xa1b68.
Definition ZLA_SH2X : Z := 0xa1bc0.

Definition shW (L : dlay) (lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (dl_Ah L, dl_Ah L + 65536); (dl_Ap L, dl_Ap L + 65536); (dl_As L + 5960, dl_As L + 5964)].

Local Definition shz_hideP (P : Prop) : Prop := P.
Local Ltac hide H := lazymatch type of H with ?T => change T with (shz_hideP T) in H end.
Local Ltac gside3 GEO S1 S2 S3 :=
  let G1 := fresh "GS" in let G2 := fresh "GS" in let G3 := fresh "GS" in
  pose proof S1 as G1; pose proof S2 as G2; pose proof S3 as G3; unfold shz_hideP in G1, G2, G3; clear - G1 G2 G3 GEO; cbn [disjoint_from]; slia.
Local Ltac tr_groupsSH MUf GEO Ssh Ssp Ssw Swh Swp Ssb Shb Spb :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dwin ?sg ma ?L ?s |- _ => apply (dwin_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssw Swh Swp ]
      | H : dpend ?sg ma ?L ?s |- _ => apply (dpend_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssb Shb Spb ]
      end
  end.
(* A/Z_fwA_sloop's shm_machA, proved here: B's own copy (B/Z_fwA_sloop) sits behind B/Z_fwA_w0, red at 1.4 *)
Lemma shm_machB : forall v, 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? 32768) + -1) mod 18446744073709551616) ((v + Z.opp 32768) mod 18446744073709551616) = shm 32768 v.
Proof.
  intros v Hv. rewrite shm_small by lia. destruct (Z.leb_spec 32768 v) as [C|C].
  - rewrite (Z.mod_small (v + Z.opp 32768)) by lia. replace (v <? 32768) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
  - replace ((v + Z.opp 32768) mod 18446744073709551616) with (v - 32768 + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? 32768) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

(* probe aid: print the goal's pc expression when a guard step fails *)
Local Ltac dbg_goal := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac "DBG pc:" pc; idtac "DBG regs:" R end.

(* turn a pointer register the prologue built (in whatever form zstep left it) into the loop lemma's form tgt *)
Local Ltac to_val B tgt :=
  match goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with context [B] => idtac end;
      assert_fails (constr_eq e tgt);
      replace (Z_to_bv 64 e) with (Z_to_bv 64 tgt) by (f_equal; rewrite ?Z.shiftl_mul_pow2 by lia; lia)
    end
  end.

Section SH.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z) (gp tp : word) (me : mem).
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LO : lo + 16 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis AM : forall m', munch (shW L lo sp) me m' -> wmono bsegs me m' -> ART RT Σ m'.
Lemma L_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma L_INp : In (dl_Ap L, 65536) (rt_live RT Σ).
Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma L_INh : In (dl_Ah L, 65536) (rt_live RT Σ).
Proof. apply LV. right. left. reflexivity. Qed.

(* B loop 1 (unchanged at 1.4): a1 = shadow-checked p - 2, a5 = p (decremented before the load), a4 = k, a6 = 0, a7 = 3 *)
Lemma zlA_shloop1 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> munch (shW L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ah L) (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x5' x6' m',
      ms' = MS (mkR x1 (wz (sp + -16)) gp tp x5' x6' x7 x8 x9 x10 (wz (dl_Ah L - 2)) (wz SHB) (wz 32768) (wz 0) (wz (dl_Ah L)) (wz 0) (wz 3) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F (wz ZLA_SH1X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ah L, dl_Ah L + 65536)] m m' /\ wmono bsegs m m'
      /\ munch (shW L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ah L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (mkR x1 (wz (sp + -16)) gp tp x5 x6 x7 x8 x9 x10 (wz (dl_Ah L + 2 * (k - 1))) (wz SHB) (wz 32768) (wz k) (wz (dl_Ah L + 2 * k)) (wz 0) (wz 3) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZLA_SH1) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO LOS SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold ZLA_SH1. unfold shW in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof L_INh as INh.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ah L, dl_Ah L + 65536)] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  (* UBSan: bltu a5,a7 (p >= 3); bnez a6 (aligned) *)
  zstep. gdecide_false. zstep. gdecide_false.
  (* ASan: the shadow of p - 2 *)
  zstep. zstep. zstep. zstep. if_false.
  (* add a5,a5,-2; lhu t0,0(a5) *)
  zstep. replace (wz (dl_Ah L + 2 * k + -2)) with (wz (dl_Ah L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 (dl_Ah L) (k - 1) ltac:(exact Rv).
  (* addw a4; sltu t1; sub t0; add t1; and t0 *)
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machB (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 (dl_Ah L) (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  (* add a1,a1,-2; bnez a4 *)
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (dl_Ah L + 2 * (k - 1) + -2)) with (wz (dl_Ah L + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y5 & y6 & m2 & -> & MU2 & WM2 & REST). exists y5, y6, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  - replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (dl_Ah L + 2 * (k - 1) + -2)) with (wz (dl_Ah L - 2)) by (f_equal; lia). replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    replace (wz (dl_Ah L + 2 * (k - 1))) with (wz (dl_Ah L)) by (f_equal; lia).
    zstep. apply evt_done. unfold ZLA_SH1X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.

(* B loop 2 at 1.4: a0 = s is kept; a1 = shadow-checked p - 2, a4 = p (decremented before the load), a7 = k, a5 = 0,
   a6 = 3 *)
Lemma zlA_shloop2 : forall (n : nat) (k : Z) (a : arr) (x1 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> munch (shW L lo sp) me m -> wmono bsegs me m ->
  u8arr bsegs m (dl_Ap L) (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x5' x6' m',
      ms' = MS (mkR x1 (wz (sp + -16)) gp tp x5' x6' x7 x8 x9 x10 (wz (dl_Ap L - 2)) (wz SHB) (wz 32768) (wz (dl_Ap L)) (wz 0) (wz 3) (wz 0) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F (wz ZLA_SH2X) fc None m' (seg_rom bsegs)
      /\ munch [(dl_Ap L, dl_Ap L + 65536)] m m' /\ wmono bsegs m m'
      /\ munch (shW L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ u8arr bsegs m' (dl_Ap L) (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (mkR x1 (wz (sp + -16)) gp tp x5 x6 x7 x8 x9 x10 (wz (dl_Ap L + 2 * (k - 1))) (wz SHB) (wz 32768) (wz (dl_Ap L + 2 * k)) (wz 0) (wz 3) (wz k) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZLA_SH2) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO LOS SPH AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle MU WM ARR LEN RNG MI. unfold ZLA_SH2. unfold shW in MU, AM |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof L_INp as INp.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 65536)] m) as MU0. pose proof (wmono_refl bsegs m) as WM0.
  (* UBSan: bltu a4,a6 (p >= 3); bnez a5 (aligned) *)
  zstep. gdecide_false. zstep. gdecide_false.
  (* ASan: the shadow of p - 2 *)
  zstep. zstep. zstep. zstep. if_false.
  (* add a4,a4,-2; lhu t0,0(a4) *)
  zstep. replace (wz (dl_Ap L + 2 * k + -2)) with (wz (dl_Ap L + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 (dl_Ap L) (k - 1) ltac:(exact Rv).
  (* addw a7; sltu t1; sub t0; add t1; and t0 *)
  zs. zstep. zstep. zstep. zstep. rewrite (shm_machB (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 (dl_Ap L) (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  (* add a1,a1,-2; bnez a7 *)
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (dl_Ap L + 2 * (k - 1) + -2)) with (wz (dl_Ap L + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y5 & y6 & m2 & -> & MU2 & WM2 & REST). exists y5, y6, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  - replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (dl_Ap L + 2 * (k - 1) + -2)) with (wz (dl_Ap L - 2)) by (f_equal; lia). replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    replace (wz (dl_Ap L + 2 * (k - 1))) with (wz (dl_Ap L)) by (f_equal; lia).
    zstep. apply evt_done. unfold ZLA_SH2X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.

Lemma slide_hash_specA : forall (d : deflate_state) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  munch (shW L lo sp) me m -> wmono bsegs me m -> DST haI bsegs m L d -> mem_inv bsegs m -> stk bsegs m lo sp ->
  ds_w_size d = 32768 -> ds_hash_size d = 32768 ->
  (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head d) i < 65536) ->
  (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev d) i < 65536) ->
  evt bsegs (fun ms' => exists (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
      ms' = MS (mkR ra (wz sp) gp tp y5 y6 y7 s0 s1 y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch (shW L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp /\ DST haI bsegs m' L (slide_hash d))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZLA_SLIDE_HASH) fc None m (seg_rom bsegs)).
Proof using AF LAY BEL LOW LV LO LOS SPH AM.
  intros until m. intros MU WM ST MI STK Wws Whs RNGh RNGp. unfold ZLA_SLIDE_HASH.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_sh _ _ LAY) as SEPh. pose proof (la_sp _ _ LAY) as SEPp. pose proof (la_ph _ _ LAY) as SEP7.
  pose proof (la_sw _ _ LAY) as SEP8. pose proof (la_wh _ _ LAY) as SEP9. pose proof (la_wp _ _ LAY) as SEP10.
  pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_hb _ _ LAY) as SEPhb. pose proof (la_pb _ _ LAY) as SEPpb.
  unfold apart in SEPh, SEPp, SEP7, SEP8, SEP9, SEP10, SEPsb, SEPhb, SEPpb.
  assert (GEO : dl_As L + 5968 <= lo /\ dl_Aw L + 65536 <= lo /\ dl_Ap L + 65536 <= lo /\ dl_Ah L + 65536 <= lo /\ dl_Ab L + 65536 <= lo /\ dl_S L + 112 <= lo
                /\ lo + 16 <= sp /\ sp + 16 <= 2^47 /\ 0 < dl_As L /\ 0 < dl_Aw L /\ 0 < dl_Ap L /\ 0 < dl_Ah L /\ 0 < dl_Ab L /\ 0 < dl_S L /\ 0 <= lo) by lia.
  hide SEP8. hide SEP9. hide SEP10. hide SEPsb. hide SEPhb. hide SEPpb.
  pose proof L_INs as INs. pose proof L_INh as INh. pose proof L_INp as INp.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (ESP : bv_unsigned (wz (sp + -16)) = sp + -16) by (apply unsigned_lit; lia).
  destruct (af_client_consts RT AF Σ m (AM m MU WM)) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  pose proof (munch_refl [(sp + -16, sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 65536); (dl_Ap L, dl_Ap L + 65536)] m) as MUf.
  unfold shW in MU, AM |- *.
  open_DST ST. open_A GA. open_D GD. dsred_in GA. dsred_in GD.
  open_u16 Ghead. dsred_in Ghead. open_u16 Gprev. dsred_in Gprev.
  rewrite Wws, Whs in GA.
  pose proof (av16_zlength (ds_head d) 32768 ltac:(lia)) as L16h. pose proof (av16_zlength (ds_prev d) 32768 ltac:(lia)) as L16p.
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
  carve_frame 16%nat STK.

  (* prologue: add sp; sd ra; UBSan: and a1,a0,7 / bnez (s aligned); auipc / ld GOT; ld SHB *)
  zstep. zstep. zstep. zstep. gdecide_false. zstep. zstep. zstep. clear G1 G2.
  (* ASan checks of s+80 (w_size), s+132 (hash_size, with the w_size load), s+120 (head) *)
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. sl.
  (* lwu a4,132(a0); ld a1,0(a1); sll a7,a4,1; add a5,a7,a1; UBSan bltu a5,a1 (no wrap) *)
  zstep. rewrite ?(zx32_wz 32768) by lia. try replace (bv_unsigned (wz 32768)) with 32768 by (symmetry; apply unsigned_lit; lia).
  zstep. zstep. zstep. try replace (bv_unsigned (wz 32768)) with 32768 by (symmetry; apply unsigned_lit; lia).
  zstep. first [gdecide_false | dbg_goal; fail].
  (* snez a6,a1; seqz t0,a5; xor a6,a6,t0; UBSan beqz a6 *)
  zstep. zstep. zstep. zstep. first [gdecide_false | dbg_goal; fail].
  (* and a6,a1,1; add a1,a7,a1; add a1,a1,-2; li a7,3 *)
  zstep. zstep. zstep. zstep.
  rewrite ?(zx32_wz 32768) by lia. try replace (bv_unsigned (wz 32768)) with 32768 by (symmetry; apply unsigned_lit; lia).
  try al2 (dl_Ah L).
  repeat to_val (dl_Ah L) (dl_Ah L + 2 * (32768 - 1)). repeat to_val (dl_Ah L) (dl_Ah L + 2 * 32768).
  eapply evt_cut;
    [ eapply (zlA_shloop1 (Z.to_nat 32767) 32768 (ds_head d));
      [lia| lia| exact MU| exact WM| exact Ghead| rewrite l12; reflexivity| exact RNGh| assumption] |].
  cbv beta; intros ms1 (w5 & w6 & m1 & -> & MUh & WMh & MU1 & WM1 & MI1 & HEAD1); unfold ZLA_SH1X.
  clear MU WM Ghead.
  lazymatch type of MUh with munch _ ?ma ?mc => transport_after_call_fast bsegs ma mc MUh WMh end.
  pose proof (av16_zlength (slide_hash_loop (Z.to_nat 32768) (ds_head d) 32768 32768) 32768 ltac:(lia)) as L16h1.
  unfold shW in MU1.

  (* ASan check of s+112 (prev); ld a1,0(a1); sll a6,a3,1; add a4,a6,a1; UBSan bltu a4,a1 *)
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. try replace (bv_unsigned (wz 32768)) with 32768 by (symmetry; apply unsigned_lit; lia).
  zstep. first [gdecide_false | dbg_goal; fail].
  (* snez a5,a1; seqz a7,a4; xor a5,a5,a7; UBSan beqz a5 *)
  zstep. zstep. zstep. zstep. first [gdecide_false | dbg_goal; fail].
  (* and a5,a1,1; add a1,a6,a1; add a1,a1,-2; li a6,3; mv a7,a3 *)
  zstep. zstep. zstep. zstep. zstep.
  rewrite ?(zx32_wz 32768) by lia. try replace (bv_unsigned (wz 32768)) with 32768 by (symmetry; apply unsigned_lit; lia).
  try al2 (dl_Ap L).
  repeat to_val (dl_Ap L) (dl_Ap L + 2 * (32768 - 1)). repeat to_val (dl_Ap L) (dl_Ap L + 2 * 32768).
  eapply evt_cut;
    [ eapply (zlA_shloop2 (Z.to_nat 32767) 32768 (ds_prev d));
      [lia| lia| exact MU1| exact WM1| exact Gprev| rewrite l11; reflexivity| exact RNGp| exact MI1] |].
  cbv beta; intros ms2 (u5 & u6 & m2 & -> & MUp & WMp & MU2 & WM2 & MI2 & PREV2); unfold ZLA_SH2X.
  clear MUh WMh MU1 WM1 Gprev.
  lazymatch type of MUp with munch _ ?ma ?mc => transport_after_call_fast bsegs ma mc MUp WMp end.
  pose proof (av16_zlength (slide_hash_loop (Z.to_nat 32768) (ds_prev d) 32768 32768) 32768 ltac:(lia)) as L16p2.
  clear MUp WMp. unfold shW in MU2.

  (* 1.4's slid block: lui a1,1; addw a1,a1,1864; add a0,a0,a1; the shadow check of s + 5960; li a1,1; sw a1,0(a0) *)
  zstep. zstep. zstep. zstep. zstep. zstep. sl. zstep.
  zstep.
  (* epilogue: ld ra,8(sp); add sp,sp,16; ret *)
  zstep. zstep. release_frame FR STK sp. zstep.

  try replace (wz (sp + -16 + 16)) with (wz sp) by (f_equal; lia).
  apply evt_done. do 15 eexists. eexists.
  split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact STK|].
  hide SEPh. hide SEPp.
  tr_groupsSH MUf GEO SEPh SEPp SEP8 SEP9 SEP10 SEPsb SEPhb SEPpb.
  unfold slide_hash. cbv zeta. rewrite ?Wws, ?Whs.
  constructor;
    [ exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite ?Wws, ?Whs; first [exact GA| eapply rw_cells_sim; [exact GA| cells_sim_tac]]
    | dsred; exact GB
    | dsred; exact GC
    | exists hD0, hD1, hD2, hD3; eexists; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
    | dsred; exact Glt | dsred; exact Gdt | dsred; exact Gbt | dsred; exact Gblc | dsred; exact Gheap | dsred; exact Gdep
    | unfold dwin; dsred; exact Gwin
    | unfold dprev, u16arr; dsred; exact PREV2
    | unfold dhead, u16arr; dsred; exact HEAD1
    | dsred; exact Gpend
    | constructor; dsred; rewrite ?slide_hash_loop_len; first [assumption| lia]
    | exact LAY0 ].
Qed.
End SH.
