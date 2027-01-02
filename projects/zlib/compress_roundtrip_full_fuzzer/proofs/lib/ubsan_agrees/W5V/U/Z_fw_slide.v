(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                    md5                                  *)
(* w5u-carry (       ): U/Z_fw_slide.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Z_fw_slide: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_SH1 : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x124)%Z).
Definition Z_SH1X : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x150)%Z).
Definition Z_SH2 : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x17c)%Z).
Definition Z_SH2X : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x1a8)%Z).  (*                         (hand): at 1.4 the prev loop's exit is the new
   `sw s9,28(s2)` (s->slid = 1; s2 = s + 5932), an inserted hunk (               .. ->         insert), not        
   (the 1.3.1 exit         mapped). The plain 1.4 port made the same move (P/Z_fw_slide:        ). *)
Definition Z_FW_TRAP : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x440)%Z).
Definition Z_FW_TRAPA : Z := (symaddr (Symbols.Ubsan.s_fill_window + 0x43c)%Z).

Lemma av8_blit_down : forall a N sofs n, 0 <= n -> n <= sofs -> sofs + n <= N -> N <= arr_len a ->
  av8 (arr_blit a 0 a sofs n) N = firstn (Z.to_nat n) (skipn (Z.to_nat sofs) (av8 a N)) ++ skipn (Z.to_nat n) (av8 a N).
Proof.
  intros a N sofs n Hn Hs HN HL. apply list_ext_nth.
  - rewrite length_app, length_firstn, !length_skipn, !av8_length. lia.
  - intros j Hj. rewrite av8_length in Hj.
    replace j with (Z.to_nat (Z.of_nat j)) at 1 by lia. rewrite av8_nth by lia. rewrite arr_get_blit. unfold arr_inb.
    destruct (Z_lt_le_dec (Z.of_nat j) n) as [C|C].
    + replace ((0 <=? Z.of_nat j) && (Z.of_nat j <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat j) && (Z.of_nat j <? arr_len a))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      rewrite nth_error_app1 by (rewrite length_firstn, length_skipn, av8_length; lia).
      rewrite nth_error_firstn. destruct (Nat.ltb_spec j (Z.to_nat n)); [|lia].
      rewrite nth_error_skipn. replace (Z.to_nat sofs + j)%nat with (Z.to_nat (sofs + (Z.of_nat j - 0))) by lia.
      rewrite av8_nth by lia. reflexivity.
    + replace ((0 <=? Z.of_nat j) && (Z.of_nat j <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat j) && (Z.of_nat j <? arr_len a))) with false
        by (symmetry; rewrite !andb_false_iff, !Z.ltb_ge; lia).
      rewrite nth_error_app2 by (rewrite length_firstn, length_skipn, av8_length; lia).
      rewrite length_firstn, length_skipn, av8_length, nth_error_skipn.
      replace (Z.to_nat n + (j - Nat.min (Z.to_nat n) (Z.to_nat N - Z.to_nat sofs)))%nat with (Z.to_nat (Z.of_nat j)) by lia.
      rewrite av8_nth by lia. reflexivity.
Qed.

Lemma u8arr_join2z : forall m A (b1 b2 : list byte) n, Z.of_nat (length b1) = n ->
  rw_cells usegs m A [CB (Z.to_nat n) b1] -> u8arr usegs m (A + n) b2 -> u8arr usegs m A (b1 ++ b2).
Proof.
  intros m A b1 b2 n L H1 H2. apply u8arr_app. split; [eapply u8arr_of_rw_cells; exact H1| rewrite L; exact H2].
Qed.

Definition fw_slide4 (s : deflate_state) (more : Z) : deflate_state :=
  set_block_start (set_strstart (set_match_start
    (set_window s (arr_blit (ds_window s) 0 (ds_window s) 32768 (32768 - more)))
    (wrap32 (ds_match_start s - 32768))) (ds_strstart s - 32768)) (ds_block_start s - 32768).



Lemma shm_mach : forall v, 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? (v - 32768) mod 18446744073709551616) + -1) mod 18446744073709551616) ((v - 32768) mod 18446744073709551616)
  = shm 32768 v.
Proof.
  intros v Hv. rewrite shm_small by lia. destruct (Z.leb_spec 32768 v) as [C|C].
  - rewrite (Z.mod_small (v - 32768)) by lia. replace (v <? v - 32768) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
  - replace ((v - 32768) mod 18446744073709551616) with (v - 32768 + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? v - 32768 + 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

Lemma ms_mach : forall v, le4 (wz (bv_swrap 32 (bv_unsigned (sx32 (wz v)) - 32768))) = le4 (wz (wrap32 (v - 32768))).
Proof.
  intros v. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned, wrap32_mod.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul N.sub N.of_nat Pos.of_succ_nat].
  Z.div_mod_to_equations. lia.
Qed.

Lemma zlk_land63 : forall x, 0 <= x < 9223372036854775808 -> Z.land x 9223372036854775808 = 0.
Proof.
  intros x H. change (Z.land x (2^63) = 0). apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec n 63) as [->|Hne].
  - assert (Hl : Z.log2 x < 63).
    { destruct (Z.eq_dec x 0) as [->|Hx]. { cbn. lia. } apply Z.log2_lt_pow2; lia. }
    rewrite (Z.bits_above_log2 x 63 ) by lia. reflexivity.
  - rewrite Z.pow2_bits_false by (intro e; apply Hne; symmetry; exact e). apply Bool.andb_false_r.
Qed.
Lemma zlk_xor63 : forall x, 0 <= x < 9223372036854775808 -> Z.lxor x (9223372036854775808) = x + 9223372036854775808.
Proof.
  intros x H. rewrite Z.lxor_lor by (apply zlk_land63; lia).
  pose proof (Z.add_lor_land x (9223372036854775808)) as E. rewrite (zlk_land63 x H) in E. lia.
Qed.
Lemma zlk_xor63_hi : forall y, 0 <= y < 9223372036854775808 -> Z.lxor (y + 9223372036854775808) (9223372036854775808) = y.
Proof.
  intros y H. rewrite <- (zlk_xor63 y H). rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.
Lemma zlk_ltb_f : forall a b, b <= a -> Z.ltb a b = false.
Proof. intros a b H. destruct (Z.ltb_spec0 a b); [lia | reflexivity]. Qed.
Lemma zlk_ltb_t : forall a b, a < b -> Z.ltb a b = true.
Proof. intros a b H. destruct (Z.ltb_spec0 a b); [reflexivity | lia]. Qed.
Lemma zlk_mod64 : forall a, 0 <= a < 18446744073709551616 -> a mod 18446744073709551616 = a.
Proof. intros a H. apply Z.mod_small. lia. Qed.
Lemma zlk_modneg : forall a, -18446744073709551616 <= a < 0 -> a mod 18446744073709551616 = a + 18446744073709551616.
Proof.
  intros a H. rewrite <- (Z.mod_add a 1 (18446744073709551616)) by lia. rewrite zlk_mod64 by lia. lia.
Qed.

Lemma b2z_ltb_one : forall x y, x < y -> Z.b2z (x <? y) = 1.
Proof. intros x y H. apply Z.ltb_lt in H. rewrite H. reflexivity. Qed.

Lemma bs_guard : forall bs, - 2 ^ 62 <= bs < 2 ^ 62 ->
  Z.b2z (Z.lxor ((bs mod 18446744073709551616 - 32768) mod 18446744073709551616) 9223372036854775808
         <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808) = 1.
Proof.
  intros bs H.
  destruct (Z.le_gt_cases 0 bs) as [Hp|Hn].
  - rewrite (zlk_mod64 bs) by lia. rewrite (zlk_xor63 bs) by lia.
    destruct (Z.le_gt_cases 32768 bs) as [Hq|Hq].
    + rewrite (zlk_mod64 (bs - 32768)) by lia. rewrite (zlk_xor63 (bs - 32768)) by lia.
      apply b2z_ltb_one. lia.
    + rewrite (zlk_modneg (bs - 32768)) by lia.
      replace (bs - 32768 + 18446744073709551616) with ((bs - 32768 + 9223372036854775808) + 9223372036854775808) by lia.
      rewrite zlk_xor63_hi by lia.
      apply b2z_ltb_one. lia.
  - rewrite (zlk_modneg bs) by lia.
    assert (E : (bs + 18446744073709551616 - 32768) mod 18446744073709551616 = bs - 32768 + 18446744073709551616) by lia.
    rewrite E.
    replace (bs - 32768 + 18446744073709551616) with ((bs - 32768 + 9223372036854775808) + 9223372036854775808) by lia.
    rewrite zlk_xor63_hi by lia.
    replace (bs + 18446744073709551616) with ((bs + 9223372036854775808) + 9223372036854775808) by lia.
    rewrite zlk_xor63_hi by lia.
    apply b2z_ltb_one. lia.
Qed.

Ltac st16u ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok usegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Definition shpost1 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (pcx A : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x14 x15 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 32768) x11 (wz 0) (wz A) x14 x15 x16 x17 x18 x19 (wz 3) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch [(A, A + 65536)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ u8arr usegs m' A (u16s (av16 a' 32768)).

Definition shpost2 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (pcx A : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x14 x15 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 32768) x11 (wz A) (wz 0) x14 x15 x16 x17 x18 x19 (wz 3) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch [(A, A + 65536)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ u8arr usegs m' A (u16s (av16 a' 32768)).

Section LOOPS.

Lemma shloop_h : forall (n : nat) (k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 ->
  u8arr usegs m A (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) ->
  mem_inv usegs m -> 2 <= A -> A + 65536 < 2^62 ->
  evt usegs (shpost1 x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc Z_SH1X A
                    (slide_hash_loop (Z.to_nat k) a k 32768) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 32768) x11 (wz k) (wz (A + 2 * k)) x14 x15 x16 x17 x18 x19 (wz 3) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz Z_SH1) fc None m (seg_rom usegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle ARR LEN RNG MI A2 AH. unfold Z_SH1.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 65536)] m) as MU0. pose proof (wmono_refl usegs m) as WM0.
  zstep. if_cases K0; [ exfalso; zify_cond K0; rewrite ?unsigned_lit in K0 by lia; lia | ].
  ld16 ARR a 32768 A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rs.
  zstep. zstep.
  st16u ARR a 32768 A (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    rewrite ?bv_swrap32_id in K by lia. rewrite Z.mod_small in K by lia.
    rewrite ?bv_swrap32_id by lia.
    replace (A + 2 * k + -2) with (A + 2 * (k - 1)) by lia.
    assert (HN : (k - 1 =? 0) = false) by (apply Z.eqb_neq; lia). rewrite ?HN.
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A); [lia| lia| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  -
    rewrite ?bv_swrap32_id in K by lia. rewrite Z.mod_small in K by lia.
    assert (HZ : (k - 1 =? 0) = true) by (apply Z.eqb_eq; lia). rewrite ?HZ.
    assert (Hk0 : k + -1 = 0) by lia. rewrite ?Hk0.
    replace (A + 2 * k + -2) with A by lia.
    apply evt_done. unfold shpost1, Z_SH1X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.

Lemma shloop_p : forall (n : nat) (k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 ->
  u8arr usegs m A (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) ->
  mem_inv usegs m -> 2 <= A -> A + 65536 < 2^62 ->
  evt usegs (shpost2 x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc Z_SH2X A
                    (slide_hash_loop (Z.to_nat k) a k 32768) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 32768) x11 (wz (A + 2 * k)) (wz k) x14 x15 x16 x17 x18 x19 (wz 3) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz Z_SH2) fc None m (seg_rom usegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle ARR LEN RNG MI A2 AH. unfold Z_SH2.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 65536)] m) as MU0. pose proof (wmono_refl usegs m) as WM0.
  zstep. if_cases K0; [ exfalso; zify_cond K0; rewrite ?unsigned_lit in K0 by lia; lia | ].
  ld16 ARR a 32768 A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rs.
  zstep. zstep.
  st16u ARR a 32768 A (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    rewrite ?bv_swrap32_id in K by lia. rewrite Z.mod_small in K by lia.
    rewrite ?bv_swrap32_id by lia.
    replace (A + 2 * k + -2) with (A + 2 * (k - 1)) by lia.
    assert (HN : (k - 1 =? 0) = false) by (apply Z.eqb_neq; lia). rewrite ?HN.
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _ A); [lia| lia| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  -
    rewrite ?bv_swrap32_id in K by lia. rewrite Z.mod_small in K by lia.
    assert (HZ : (k - 1 =? 0) = true) by (apply Z.eqb_eq; lia). rewrite ?HZ.
    assert (Hk0 : k + -1 = 0) by lia. rewrite ?Hk0.
    replace (A + 2 * k + -2) with A by lia.
    apply evt_done. unfold shpost2, Z_SH2X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.

End LOOPS.

Section SLIDE.
Variables (L : dlay) (inp : list Z) (nout lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctx L inp nout lo r me.

End SLIDE.
