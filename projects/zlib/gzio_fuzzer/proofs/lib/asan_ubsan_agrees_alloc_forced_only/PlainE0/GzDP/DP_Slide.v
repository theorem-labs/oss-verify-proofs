(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_slidehash.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 6 of its 199 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GzDP/DP_Slide.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 b88551ff9b6b55e84630676cef86c49b *)
                                                  
(** * GzDP.DP_Slide: slide_hash (0x1a2dc) on gzio_fuzzer's issued image
(* reloc_lits: moved to the unpatched link (inv3) *)

    The source's [P.Zl_slidehash] (example_large) moved to gzio's link: the 156 bytes of slide_hash are
    identical, 0x24a0 above example_large's 0x17e3c.  Two loops of 32768 ush each (head, then prev). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_defl_iface Z_slow_model Z_slow_kit Z_fw_model Z_fw_kit Z_fw_slide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Stmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZL_SH1 : Z := 0x1a6f0.
Definition ZL_SH1X : Z := 0x1a710.
Definition ZL_SH2 : Z := 0x1a738.
Definition ZL_SH2X : Z := 0x1a758.

(** The loops' exits: the head loop (registers a4 = 32768, a2 = a5 = A - 2) and the prev loop *)
Definition shpost1 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x14 x15 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz (A - 2)) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz ZL_SH1X) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 65536)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' A (u16s (av16 a' 32768)).

Definition shpost2 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x14 x15 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz (A - 2)) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz ZL_SH2X) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 65536)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' A (u16s (av16 a' 32768)).

Lemma rw_cells_app_loc : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) <-> rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)). rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)). rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Section LOOPS.

Lemma zl_shloop_h : forall (n : nat) (k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 ->
  u8arr psegs m A (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) ->
  mem_inv psegs m -> 2 <= A -> A + 65536 < 2^62 ->
  evt psegs (shpost1 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A
                    (slide_hash_loop (Z.to_nat k) a k 32768) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz (A + 2 * (k - 1))) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZL_SH1) fc None m (seg_rom psegs)).
Proof using.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle ARR LEN RNG MI A2 AH. unfold ZL_SH1.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 65536)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  ld16 ARR a 32768 A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rs.
  st16 ARR a 32768 A (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* not the last entry: on down *)
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A + 2 * (k - 1 - 1))) by (f_equal; lia).
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A); [lia| lia| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  - (* the last entry: out *)
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A - 2)) by (f_equal; lia).
    apply evt_done. unfold shpost1, ZL_SH1X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.

Lemma zl_shloop_p : forall (n : nat) (k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 ->
  u8arr psegs m A (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) ->
  mem_inv psegs m -> 2 <= A -> A + 65536 < 2^62 ->
  evt psegs (shpost2 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A
                    (slide_hash_loop (Z.to_nat k) a k 32768) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz (A + 2 * (k - 1))) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZL_SH2) fc None m (seg_rom psegs)).
Proof using.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle ARR LEN RNG MI A2 AH. unfold ZL_SH2.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 65536)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  ld16 ARR a 32768 A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rs.
  st16 ARR a 32768 A (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* not the last entry: on down *)
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A + 2 * (k - 1 - 1))) by (f_equal; lia).
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A); [lia| lia| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  - (* the last entry: out *)
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A - 2)) by (f_equal; lia).
    apply evt_done. unfold shpost2, ZL_SH2X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.
End LOOPS.

(** slide_hash: head (32768 entries from the top), then prev *)
Lemma slide_hash_spec : slide_hash_stmt.
Proof.
  unfold slide_hash_stmt. intros until m. intros ST MI WS HS RH RP ->. unfold ZL_SLIDE_HASH.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.
  open_DST ST. lay_open LAY. open_A GA.
  pose proof (ln_head _ LENS) as Whl. pose proof (ln_prev _ LENS) as Wpl.
  zs. zs. zs. rewrite HS, WS.
  do 9 zstep.
  replace (wz (65536 + dl_Ah L + -2)) with (wz (dl_Ah L + 2 * (32768 - 1))) by (f_equal; lia).
  replace (wz (65536 + dl_Ah L - 65534 + -4)) with (wz (dl_Ah L - 2)) by (f_equal; lia).
  open_u16 Ghead. open_u16 Gprev.
  assert (AH2 : 2 <= dl_Ah L) by (pose proof (lo_h _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  assert (AP2 : 2 <= dl_Ap L) by (pose proof (lo_p _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (zl_shloop_h (Z.to_nat 32767) 32768 (ds_head d) (dl_Ah L)); [lia| lia| exact Ghead| exact Whl| exact RH| assumption| lia| lia]
                    | clear Ghead; post_call segs mm ] end.
  name_mem mA. rename POST into HEAD. remember (slide_hash_loop (Z.to_nat 32768) (ds_head d) 32768 32768) as hd eqn:Ehd.
  assert (LNH : arr_len hd = 32768) by (rewrite Ehd, slide_hash_loop_len; exact Whl).
  pose proof (av16_zlength hd 32768 ltac:(lia)) as L16h.
  (* the prev loop *)
  do 10 zstep.
  replace (wz (65536 + dl_Ap L + -2)) with (wz (dl_Ap L + 2 * (32768 - 1))) by (f_equal; lia).
  replace (wz (2 + dl_Ap L + -4)) with (wz (dl_Ap L - 2)) by (f_equal; lia).
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (zl_shloop_p (Z.to_nat 32767) 32768 (ds_prev d) (dl_Ap L)); [lia| lia| exact Gprev| exact Wpl| exact RP| assumption| lia| lia]
                    | clear Gprev; post_call segs mm ] end.
  name_mem mB. rename POST into PREV. remember (slide_hash_loop (Z.to_nat 32768) (ds_prev d) 32768 32768) as pv eqn:Epv.
  assert (LNP : arr_len pv = 32768) by (rewrite Epv, slide_hash_loop_len; exact Wpl).
  pose proof (av16_zlength pv 32768 ltac:(lia)) as L16p.
  (* return *)
  zstep. zstep. zstep. tr_groups MUf WMf.
  assert (KEEP : munch [(dl_Ap L, dl_Ap L + 2 * 32768); (dl_Ah L, dl_Ah L + 2 * 32768); (dl_As L + 5960, dl_As L + 5964)] m mB /\ True)
    by (split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia | exact I]).
  tr_groups MU WM.
  clear MU.
  assert (SOK4 : store_ok psegs mB (wz (dl_As L + 5960)) 4 = true)
    by (destruct GD as (h0 & h1 & h2 & h3 & h4 & RCD); unfold dsD_cells in RCD; destruct RCD as [_ WR]; replace (dl_As L + 5960) with ((dl_As L + 5881) + 79) by lia; eapply wr_at_store_ok; [exact WR| (cbn [cells_size csize]; rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1; cbn; lia)| (cbn [cells_size csize]; rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1; cbn; lia)]).
  destruct GD as (h0 & h1 & h2 & h3 & h4 & RCD). unfold dsD_cells in RCD.
  change (rw_cells psegs mB (dl_As L + 5881) ([CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize d)); C4 (wz (ds_lit_bufsize d)); C4 (wz (ds_sym_next d)); C4 (wz (ds_sym_end d)); CB 4 h1; C8 (wz (ds_opt_len d)); C8 (wz (ds_static_len d)); C4 (wz (ds_matches d)); C4 (wz (ds_insert d)); C2 (wz (ds_bi_buf d)); CB 2 h2; C4 (wz (ds_bi_valid d)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water d))] ++ [CB 4 h4; C4 (wz 0)])) in RCD.
  apply rw_cells_app_loc in RCD. destruct RCD as [RC1 RC2].
  assert (RC2n : rw_cells psegs mB (dl_As L + 5960) [CB 4 h4; C4 (wz 0)]).
  { replace (dl_As L + 5960) with (dl_As L + 5881 + Z.of_nat (cells_size [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize d)); C4 (wz (ds_lit_bufsize d)); C4 (wz (ds_sym_next d)); C4 (wz (ds_sym_end d)); CB 4 h1; C8 (wz (ds_opt_len d)); C8 (wz (ds_static_len d)); C4 (wz (ds_matches d)); C4 (wz (ds_insert d)); C2 (wz (ds_bi_buf d)); CB 2 h2; C4 (wz (ds_bi_valid d)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water d))])) by (cbn [cells_size csize]; lia). exact RC2. }
  repeat match goal with H : munch _ _ mB |- _ => clear H end.
  destruct KEEP as [MU3 _].
  pose proof (munch_refl [(dl_As L + 5960, dl_As L + 5964)] mB) as MSB.
  pose proof (wmono_refl psegs mB) as WMB.
  zs. zstep.
  pose proof (agree_on_of_munch _ _ _ (dl_As L) 212 MSB WMB ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; slia)) as AGA.
  pose proof (agree_on_of_munch _ _ _ (dl_Ap L) 65536 MSB WMB ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; slia)) as AGP.
  pose proof (agree_on_of_munch _ _ _ (dl_Ah L) 65536 MSB WMB ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; slia)) as AGH.
  pose proof (agree_on_of_munch _ _ _ (dl_As L + 5881) 79 MSB WMB ltac:(lia) ltac:(lia) ltac:(cbn [disjoint_from]; slia)) as AGD.
  assert (DF : rw_cells psegs m0 (dl_As L + 5881) ([CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize d)); C4 (wz (ds_lit_bufsize d)); C4 (wz (ds_sym_next d)); C4 (wz (ds_sym_end d)); CB 4 h1; C8 (wz (ds_opt_len d)); C8 (wz (ds_static_len d)); C4 (wz (ds_matches d)); C4 (wz (ds_insert d)); C2 (wz (ds_bi_buf d)); CB 2 h2; C4 (wz (ds_bi_valid d)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water d))] ++ [CB 4 (le4 (wz 1)); C4 (wz 0)])).
  { apply rw_cells_app_loc. split.
    - exact RC1.
    - replace (dl_As L + 5881 + Z.of_nat (cells_size [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize d)); C4 (wz (ds_lit_bufsize d)); C4 (wz (ds_sym_next d)); C4 (wz (ds_sym_end d)); CB 4 h1; C8 (wz (ds_opt_len d)); C8 (wz (ds_static_len d)); C4 (wz (ds_matches d)); C4 (wz (ds_insert d)); C2 (wz (ds_bi_buf d)); CB 2 h2; C4 (wz (ds_bi_valid d)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water d))])) with (dl_As L + 5960) by (cbn [cells_size csize]; lia).
      eapply rw_cells_sim; [exact RC2n| cells_sim_tac]. }
  try replace (dl_As L + 5960 + 4) with (dl_As L + 5964) in MU3 by lia.
  apply evt_done. unfold slide_hash_post. do 15 eexists. eexists.
  split; [reflexivity|]. split; [exact MU3|]. split; [exact WM|].
  split; [first [assumption | exact (mem_inv_wmono psegs mB _ MI WMB) | exact (mem_inv_wmono psegs mB _ MI WM)]|].
  unfold slide_hash. cbv zeta. rewrite HS, WS, <- Ehd. dsred. rewrite <- Epv.
  constructor.
  + exists hA1, hA2, hA3, hA4, hA5. unfold dsA_cells. dsred.
    exact GA.
  + eapply dsB_munch; [exact GB| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + eapply dsC_munch; [exact GC| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + do 5 eexists; exact DF.
  + eapply dlt_munch; [exact Glt| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + eapply ddt_munch; [exact Gdt| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + eapply dbt_munch; [exact Gbt| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + eapply dblc_munch; [exact Gblc| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + eapply dheap_munch; [exact Gheap| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + eapply ddep_munch; [exact Gdep| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + eapply dwin_munch; [exact Gwin| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + unfold dprev, u16arr. dsred. exact PREV.
  + unfold dhead, u16arr. dsred. exact HEAD.
  + eapply dpend_munch; [exact Gpend| exact MSB| exact WMB| cbn [disjoint_from]; slia].
  + destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; dsred; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact l10|exact LNP|exact LNH|exact l13].
  + exact LAY.
Qed.
