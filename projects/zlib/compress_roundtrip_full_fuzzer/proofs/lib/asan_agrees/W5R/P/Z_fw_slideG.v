(** * W5R.P.Z_fw_slideG — fill_window's slide sub-walk at every deflateInit2 geometry (mmap-port,           ;
      geometry pin sample, layer (i);           s3: NON-breaking, beside Z_fw_slide, whose names keep the old sizes)

    slide_hash's two loops ([shloop_hG] over head, [shloop_pG] over prev) for an array of [N] u16 entries and the
    window size [W] in a0 (head: N = hash_size; prev: N = w_size); [shm_machG] is the machine's
    [m >= wsize ? m - wsize : NIL] at any [W]; [fw_slide4G] / [ins_clampG] / [fw_slide_eqgG] are Zg_fw_model's
    split of [fw_slide] at any [W] and [hash_size].  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                    md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_fw_slide.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt ec08f96b1df96b0faeae4ba8029342d9 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.InitMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_fw_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_fw_slide.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The model split of fw_slide at any geometry                               *)
(* ------------------------------------------------------------------------- *)

Definition fw_slide4G (s : deflate_state) (W more : Z) : deflate_state :=
  set_block_start (set_strstart (set_match_start
    (set_window s (arr_blit (ds_window s) 0 (ds_window s) W (W - more)))
    (wrap32 (ds_match_start s - W))) (ds_strstart s - W)) (ds_block_start s - W).

Definition ins_clampG (s : deflate_state) (W : Z) : Z :=
  if ds_strstart s - W <? ds_insert s then ds_strstart s - W else ds_insert s.

Lemma fw_slide_eqgG : forall s W H more, W <= ds_strstart s -> ds_w_size s = W -> ds_hash_size s = H ->
  0 <= more <= W -> W < 2 ^ 32 ->
  fw_slide s W more
  = set_prev (set_head (set_insert (fw_slide4G s W more) (ins_clampG s W)) (slide_hash_loop (Z.to_nat H) (ds_head s) H W))
             (slide_hash_loop (Z.to_nat W) (ds_prev s) W W).
Proof.
  intros s W H more SS WS HS HM W32. unfold fw_slide, fw_slide4G, ins_clampG. cbv zeta. dsred.
  destruct (ds_strstart s - W <? ds_insert s); unfold slide_hash; dsred; rewrite WS, HS, (wrap32_id (W - more)) by lia;
    [reflexivity|].
  destruct s; reflexivity.
Qed.

Lemma fw_slide4G_old : forall s more, fw_slide4G s 32768 more = fw_slide4 s more.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* slide_hash's loops at any size                                            *)
(* ------------------------------------------------------------------------- *)

Definition shpostG (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (pcx A N W : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x14 x15 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz W) x11 (wz (A - 2)) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 2 * N)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' A (u16s (av16 a' N)).

Lemma shpostG_old : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    F fc pcx A a' m,
  shpostG x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc pcx A 32768 32768 a' m
  = shpost x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc pcx A a' m.
Proof. reflexivity. Qed.

Lemma shm_machG : forall W v, 0 <= W <= 65536 -> 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? (v - W) mod 18446744073709551616) + -1) mod 18446744073709551616) ((v - W) mod 18446744073709551616)
  = shm W v.
Proof.
  intros W v HW Hv. rewrite shm_small by lia. destruct (Z.leb_spec W v) as [C|C].
  - rewrite (Z.mod_small (v - W)) by lia. replace (v <? v - W) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia.
    apply Z.mod_small. lia.
  - replace ((v - W) mod 18446744073709551616) with (v - W + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? v - W + 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

Section LOOPSG.

Lemma shloop_hG : forall (n : nat) (k : Z) (a : arr) (A N W : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= N -> 0 <= W <= 65536 ->
  u8arr psegs m A (u16s (av16 a N)) -> arr_len a = N -> (forall i, 0 <= i < N -> 0 <= arr_get a i < 65536) ->
  mem_inv psegs m -> 2 <= A -> A + 2 * N < 2^62 ->
  evt psegs (shpostG x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc Z_SH1X A N W
                    (slide_hash_loop (Z.to_nat k) a k W) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz W) x11 (wz (A + 2 * (k - 1))) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz Z_SH1) fc None m (seg_rom psegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle HW ARR LEN RNG MI A2 AH. unfold Z_SH1.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a N ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 2 * N)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  ld16 ARR a N A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_machG W (arr_get a (k - 1))) by (exact HW || exact Rv).
  pose proof (shm_range W (arr_get a (k - 1))) as Rs.
  st16 ARR a N A (k - 1) (shm W (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a W) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A + 2 * (k - 1 - 1))) by (f_equal; lia).
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A N W); [lia| lia| exact HW| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  -
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A - 2)) by (f_equal; lia).
    apply evt_done. unfold shpostG, Z_SH1X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.

Lemma shloop_pG : forall (n : nat) (k : Z) (a : arr) (A N W : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= N -> 0 <= W <= 65536 ->
  u8arr psegs m A (u16s (av16 a N)) -> arr_len a = N -> (forall i, 0 <= i < N -> 0 <= arr_get a i < 65536) ->
  mem_inv psegs m -> 2 <= A -> A + 2 * N < 2^62 ->
  evt psegs (shpostG x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc Z_SH2X A N W
                    (slide_hash_loop (Z.to_nat k) a k W) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz W) x11 (wz (A + 2 * (k - 1))) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz Z_SH2) fc None m (seg_rom psegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle HW ARR LEN RNG MI A2 AH. unfold Z_SH2.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a N ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 2 * N)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  ld16 ARR a N A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_machG W (arr_get a (k - 1))) by (exact HW || exact Rv).
  pose proof (shm_range W (arr_get a (k - 1))) as Rs.
  st16 ARR a N A (k - 1) (shm W (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a W) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A + 2 * (k - 1 - 1))) by (f_equal; lia).
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A N W); [lia| lia| exact HW| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  -
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A - 2)) by (f_equal; lia).
    apply evt_done. unfold shpostG, Z_SH2X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.
End LOOPSG.
