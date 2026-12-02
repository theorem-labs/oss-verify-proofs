(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zl_slidehash.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 110 of its 199 lines of code are new or changed and 122 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_tr_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dview Z_drep Z_dkit Z_defl_iface Z_ukit Z_slow_model Z_slow_kit Z_fw_model Z_fw_kit
  Z_fw_slide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_Par_stmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** UBSan's pointer-overflow check [p + q < p] (p, q non-negative, p + q below 2^64) is false *)
Lemma ltu_add_falseS : forall a b, 0 <= a -> 0 <= b -> a + b < 2 ^ 64 -> bv_ltu (wz (a + b)) (wz a) = false.
Proof.
  intros a b Ha Hb Hab. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.

Definition ZU_SH1 : Z := 0x213c0.
Definition ZU_SH1X : Z := 0x213ec.
Definition ZU_SH_TRAP : Z := 0x21458.

(** The head loop's exit 0x20b38: count 0, the pointer at the table's base, the table slid *)
Definition shpost1U (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x16 x17 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz 0) (wz A) (wz 0) (wz 3) x16 x17 x18 x19 x20 x21 x22 x23
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz ZU_SH1X) fc None m' (seg_rom usegs)
    /\ munch [(A, A + 65536)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ u8arr usegs m' A (u16s (av16 a' 32768)).

Lemma ush_loop_h : forall (n : nat) (k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 ->
  u8arr usegs m A (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) ->
  mem_inv usegs m -> 2 <= A -> A + 65536 < 2^62 ->
  evt usegs (shpost1U x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A
                      (slide_hash_loop (Z.to_nat k) a k 32768) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz k) (wz (A + 2 * k)) (wz 0) (wz 3) x16 x17 x18 x19 x20 x21
           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZU_SH1) fc None m (seg_rom usegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle ARR LEN RNG MI A2 AH. unfold ZU_SH1.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 65536)] m) as MU0. pose proof (wmono_refl usegs m) as WM0.
  uwalk 0x213cc ZU_SH_TRAP. at_pc 0x213cc.
  replace (wz (A + 2 * k + -2)) with (wz (A + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rs.
  zs.
  st16 ARR a 32768 A (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* not the last entry: on down *)
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    replace (wz (A + 2 * (k - 1))) with (wz (A + 2 * (k - 1))) by reflexivity.
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A); [lia| lia| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x16' & x17' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x16', x17', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|].
      split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  - (* the last entry: out *)
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    replace (wz (A + 2 * (k - 1))) with (wz A) by (f_equal; lia).
    apply evt_done. unfold shpost1U, ZU_SH1X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.

Definition ZU_SH2 : Z := 0x21418.
Definition ZU_SH2X : Z := 0x21444.

(** The prev loop's exit 0x20b90: count 0, the pointer at the table's base, the table slid *)
Definition shpost2U (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (A : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x16 x17 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz A) (wz 0) (wz 3) (wz 0) x16 x17 x18 x19 x20 x21 x22 x23
                  x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz ZU_SH2X) fc None m' (seg_rom usegs)
    /\ munch [(A, A + 65536)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ u8arr usegs m' A (u16s (av16 a' 32768)).

Lemma ush_loop_p : forall (n : nat) (k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 ->
  u8arr usegs m A (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) ->
  mem_inv usegs m -> 2 <= A -> A + 65536 < 2^62 ->
  evt usegs (shpost2U x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc A
                      (slide_hash_loop (Z.to_nat k) a k 32768) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 32768) (wz (A + 2 * k)) (wz 0) (wz 3) (wz k) x16 x17 x18 x19 x20 x21
           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ZU_SH2) fc None m (seg_rom usegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle ARR LEN RNG MI A2 AH. unfold ZU_SH2.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 65536)] m) as MU0. pose proof (wmono_refl usegs m) as WM0.
  uwalk 0x21424 ZU_SH_TRAP. at_pc 0x21424.
  replace (wz (A + 2 * k + -2)) with (wz (A + 2 * (k - 1))) by (f_equal; lia).
  ld16 ARR a 32768 A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rs.
  zs.
  st16 ARR a 32768 A (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* not the last entry: on down *)
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A); [lia| lia| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x16' & x17' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x16', x17', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|].
      split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  - (* the last entry: out *)
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    replace (wz (A + 2 * (k - 1))) with (wz A) by (f_equal; lia).
    apply evt_done. unfold shpost2U, ZU_SH2X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.

(** slide_hash: head (hash_size entries from the top), then prev (w_size entries) *)
Lemma slide_hash_specU : slide_hash_stmtU.
Proof.
  unfold slide_hash_stmtU. intros until m. intros ST MI WS HS RH RP ->. unfold ZU_SLIDE_HASH.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_As L + 5960, dl_As L + 5964)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_As L + 5960, dl_As L + 5964)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  open_DST ST. lay_open LAY. open_A GA. open_D GD.
  pose proof (ln_head _ LENS) as Whl. pose proof (ln_prev _ LENS) as Wpl.
  assert (AH2 : 2 <= dl_Ah L) by (pose proof (lo_h _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  assert (AP2 : 2 <= dl_Ap L) by (pose proof (lo_p _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  assert (AS8 : dl_As L mod 8 = 0) by (pose proof (lo_s _ LAY) as BS; unfold blk_ok in BS; clear - BS; Z.div_mod_to_equations; lia).
  assert (AH8 : dl_Ah L mod 8 = 0) by (pose proof (lo_h _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  assert (AP8 : dl_Ap L mod 8 = 0) by (pose proof (lo_p _ LAY) as BH; unfold blk_ok in BH; clear - BH; Z.div_mod_to_equations; lia).
  uwalk 0x213c0 ZU_SH_TRAP.
  rewrite ?HS, ?WS. change (32768 ≪ 1) with 65536.
  replace (bv_ltu (wz (65536 + dl_Ah L)) (wz (dl_Ah L))) with false
    by (symmetry; rewrite Z.add_comm; apply ltu_add_falseS; lia).
  cbv iota.
  uwalk 0x213c0 ZU_SH_TRAP. at_pc 0x213c0.
  rewrite ?WS. replace (wz (65536 + dl_Ah L)) with (wz (dl_Ah L + 2 * 32768)) by (f_equal; lia).
  rewrite (land1_mod2 (dl_Ah L)) by (Z.div_mod_to_equations; lia).
  open_u16 Ghead. open_u16 Gprev.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (ush_loop_h (Z.to_nat 32767) 32768 (ds_head d) (dl_Ah L));
                      [lia| lia| exact Ghead| exact Whl| exact RH| assumption| lia| lia]
                    | clear Ghead; post_call segs mm ] end.
  name_mem mA. rename POST into HEAD. remember (slide_hash_loop (Z.to_nat 32768) (ds_head d) 32768 32768) as hd eqn:Ehd.
  assert (LNH : arr_len hd = 32768) by (rewrite Ehd, slide_hash_loop_len; exact Whl).
  (* the prev loop *)
  uwalk 0x21418 ZU_SH_TRAP. at_pc 0x21418.
  replace (wz (65536 + dl_Ap L)) with (wz (dl_Ap L + 2 * 32768)) by (f_equal; lia).
  rewrite (land1_mod2 (dl_Ap L)) by (Z.div_mod_to_equations; lia).
  assert (HEADT : forall mB', munch [(dl_Ap L, dl_Ap L + 65536)] mA mB' -> wmono usegs mA mB' ->
                    u8arr usegs mB' (dl_Ah L) (u16s (av16 hd 32768))).
  { intros mB' M W. eapply (u8arr_transport usegs [(dl_Ap L, dl_Ap L + 65536)] mA mB'); [exact HEAD| exact M| exact W|].
    pose proof (lo_ph _ LAY) as PH. unfold apart in PH. cbn [disjoint_from].
    pose proof (av16_zlength hd 32768 ltac:(lia)) as L16h.
    split; [| exact I]. lia. }
  pose proof (munch_refl [(dl_Ap L, dl_Ap L + 65536)] mA) as MUp. pose proof (wmono_refl usegs mA) as WMp.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [ eapply (ush_loop_p (Z.to_nat 32767) 32768 (ds_prev d) (dl_Ap L));
                      [lia| lia| exact Gprev| exact Wpl| exact RP| assumption| lia| lia]
                    | clear Gprev; post_call segs mm ] end.
  name_mem mB. rename POST into PREV.
  pose proof (HEADT mB MUp WMp) as HEADB. clear MUp WMp HEADT.
  remember (slide_hash_loop (Z.to_nat 32768) (ds_prev d) 32768 32768) as pv eqn:Epv.
  assert (LNP : arr_len pv = 32768) by (rewrite Epv, slide_hash_loop_len; exact Wpl).
  (* return *)
  assert (PREVg : dprev mB L (slide_hash d)).
  { unfold slide_hash. cbv zeta. rewrite HS, WS, <- Ehd. dsred. rewrite <- Epv. unfold dprev, u16arr. dsred. exact PREV. }
  assert (HEADg : dhead mB L (slide_hash d)).
  { unfold slide_hash. cbv zeta. rewrite HS, WS, <- Ehd. dsred. rewrite <- Epv. unfold dhead, u16arr. dsred. exact HEADB. }
  clear PREV HEADB.
  pose proof (munch_refl [(dl_As L + 5960, dl_As L + 5964)] mB) as MUq. pose proof (wmono_refl usegs mB) as WMq.
  zs. zs. zs. zs. zstep. tr_groups MUq WMq. tr_groups MUf WMf.
  apply evt_done. unfold slide_hash_postU. do 15 eexists. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  unfold slide_hash. cbv zeta. rewrite HS, WS, <- Ehd. dsred. rewrite <- Epv.
  constructor.
  + exists hA1, hA2, hA3, hA4, hA5. unfold dsA_cells. dsred. exact GA.
  + exact GB. + exact GC. + (do 5 eexists; unfold dsD_cells; dsred; close_cells GD).
  + exact Glt. + exact Gdt. + exact Gbt. + exact Gblc. + exact Gheap. + exact Gdep.
  + exact Gwin.
  + (revert PREVg; unfold slide_hash; cbv zeta; rewrite ?HS, ?WS, <- ?Ehd; dsred; rewrite <- ?Epv; intro PREVg; exact PREVg).
  + (revert HEADg; unfold slide_hash; cbv zeta; rewrite ?HS, ?WS, <- ?Ehd; dsred; rewrite <- ?Epv; intro HEADg; exact HEADg).
  + exact Gpend.
  + destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; dsred; [exact l1|exact l2|exact l3|exact l4|exact l5|exact l6|exact l7|exact l8|exact l9|exact l10|exact LNP
                        |exact LNH|exact l13].
  + exact LAY.
Qed.
