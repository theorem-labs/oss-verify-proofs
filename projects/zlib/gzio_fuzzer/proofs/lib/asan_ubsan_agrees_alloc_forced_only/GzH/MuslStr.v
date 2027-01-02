(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_strlen.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 113 of its 272 lines of code are new or changed. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GzH/MuslStr.v of this fuzz target, with its module paths changed. *)
                                                  


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition strlen_entry := 0x2c018%Z.

Definition strlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (str slack : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length str))) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ bytes_at psegs m' (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack).

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (str slack : list byte).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis STR : bytes_at psegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack).
  Hypothesis NONUL : ~ In (Z_to_bv 8 0) str.
  Hypothesis PAD : ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono psegs m m := wmono_refl psegs m.

  Notation A := (bv_unsigned a0).
  Notation len := (Z.of_nat (length str)).
  Notation full := (str ++ Z_to_bv 8 0 :: slack).
  Notation POST := (strlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 str slack m).

  Notation ST pc x11 x12 x13 x14 x15 x16 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 x12 x13 x14 x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
  Notation CMAGIC := 72340172838076672%Z.
  Notation HIGHS := 9259542123273814144%Z.

  Lemma full_length : length full = (length str + S (length slack))%nat.
  Proof. rewrite length_app. cbn. lia. Qed.

  Lemma A_bound : (0 <= A /\ A + len + 1 + Z.of_nat (length slack) <= 2^64)%Z.
  Proof. pose proof (bytes_at_bound _ _ _ _ STR) as B. rewrite full_length in B. lia. Qed.

  Lemma full_nth_lt : forall i, (0 <= i < len)%Z ->
    exists b, nth_error full (Z.to_nat i) = Some b /\ bv_unsigned b <> 0%Z.
  Proof.
    intros i Hi. destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E.
    - exists b. split. { rewrite nth_error_app1 by lia. exact E. }
      intros Hb. apply NONUL. replace (Z_to_bv 8 0) with b. { eapply nth_error_In; eauto. }
      apply bv_eq. rewrite Hb. reflexivity.
    - apply nth_error_None in E. lia.
  Qed.

  Lemma full_nth_len : nth_error full (Z.to_nat len) = Some (Z_to_bv 8 0).
  Proof. rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag by lia. reflexivity. Qed.

  Lemma strlen_tail : forall (k : nat) (i : Z) (a3 a4 a5 a6 : word),
    (Z.to_nat (len - i) = k) -> (0 <= i <= len)%Z ->
    evt psegs POST (ST 0x2c088 (Z_to_bv 64 (A + i - 1)) (Z_to_bv 64 (A + i)) a3 a4 a5 a6).
  Proof.
    induction k as [|k IH]; intros i a3 a4 a5 a6 Hk Hi; pose proof A_bound as AB.
    - assert (Ei : i = len) by lia. subst i.
      pose proof (u8ro_read psegs m A full len _ _ STR full_nth_len ltac:(lia) eq_refl) as RD.
      do 4 zstep. if_false. zstep. zstep.
      replace (A + len - 1 + 1 - A)%Z with len by lia. finish.
    - destruct (full_nth_lt i ltac:(lia)) as (b & Hn & Hb).
      pose proof (u8ro_read psegs m A full i b _ STR Hn ltac:(lia) eq_refl) as RD.
      do 4 zstep. if_cases K; zify_cond K. 2:{ exfalso. exact (Hb K). }
      replace (A + i - 1 + 1)%Z with (A + (i + 1) - 1)%Z by lia.
      replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
      apply (IH (i + 1)%Z); lia.
  Qed.

  Lemma strlen_words : forall (k : nat) (j : Z) (a5 a6 : word),
    (Z.to_nat (len - j) = k) -> (0 <= j <= len)%Z -> ((A + j) mod 8 = 0)%Z ->
    evt psegs POST (ST 0x2c06c (Z_to_bv 64 (A + j - 9)) (Z_to_bv 64 (A + j - 8)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS) a5 a6).
  Proof.
    induction k as [k IH] using lt_wf_ind; intros j a5 a6 Hk Hj Hal; pose proof A_bound as AB.
    assert (HW : (Z.to_nat j + 8 <= length full)%nat).
    { rewrite full_length. Z.div_mod_to_equations. lia. }
    pose proof (bytes_at_read psegs m A full j 8 STR ltac:(lia) HW) as RD.
    set (chunk := firstn 8 (skipn (Z.to_nat j) full)) in RD.
    assert (CL : length chunk = 8%nat). { subst chunk. rewrite firstn_length, skipn_length. lia. }
    pose proof (le_val_range _ (bytes_ok_map chunk)) as WR. rewrite length_map, CL in WR.
    change (256 ^ Z.of_nat 8)%Z with (2^64)%Z in WR.
    do 7 zstep.
    replace (A + j - 8 + 8)%Z with (A + j)%Z by lia.
    replace (A + j - 9 + 8)%Z with (A + j - 1)%Z by lia.
    rewrite (load8_le_val chunk CL).
    if_cases K; zify_cond K.
    -
      apply (haszero64_clang _ (bytes_ok_map chunk) ltac:(rewrite length_map; exact CL)) in K.
      rewrite In0_map_unsigned in K.
      assert (Hj8 : (j + 8 <= len)%Z).
      { destruct (Z.lt_ge_cases len (j + 8)); [|assumption]. exfalso. apply K. subst chunk.
        apply nth_error_In with (n := (Z.to_nat len - Z.to_nat j)%nat).
        rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia).
        rewrite nth_error_skipn, <- full_nth_len. f_equal. lia. }
      replace (A + j - 1)%Z with (A + (j + 8) - 9)%Z by lia.
      replace (Z_to_bv 64 (A + j)) with (Z_to_bv 64 (A + (j + 8) - 8)) by (f_equal; lia).
      apply (IH (Z.to_nat (len - (j + 8)))); try lia. all: Z.div_mod_to_equations; lia.
    -
      apply (strlen_tail (Z.to_nat (len - j)) j); lia.
  Qed.

  Lemma strlen_wentry : forall (j : Z) (a1 a3 a4 a5 a6 : word),
    (0 <= j <= len)%Z -> ((A + j) mod 8 = 0)%Z ->
    evt psegs POST (ST 0x2c054 a1 (Z_to_bv 64 (A + j)) a3 a4 a5 a6).
  Proof.
    intros j a1 a3 a4 a5 a6 Hj Hal. pose proof A_bound as AB.
    do 6 zstep.
    replace (A + j + -9)%Z with (A + j - 9)%Z by lia.
    replace (A + j + -8)%Z with (A + j - 8)%Z by lia.
    apply (strlen_words (Z.to_nat (len - j)) j); lia.
  Qed.

  Lemma strlen_head : forall (k : nat) (i : Z) (a3 a4 a5 a6 : word),
    (Z.to_nat (len - i) = k) -> (0 <= i < len)%Z ->
    evt psegs POST (ST 0x2c034 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (A + i + 1)) a3 a4 a5 a6).
  Proof.
    induction k as [|k IH]; intros i a3 a4 a5 a6 Hk Hi; pose proof A_bound as AB; [lia|].
    do 3 zstep. if_cases Kal; zify_cond Kal.
    - replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
      apply strlen_wentry; [lia|]. revert Kal. zb_masks. intros Kal. Z.div_mod_to_equations; lia.
    - destruct (Z.eq_dec (i + 1) len) as [E|NE].
      + pose proof (u8ro_read psegs m A full len _ _ STR full_nth_len ltac:(lia) eq_refl) as RD.
        do 4 zstep. if_false. do 3 zstep.
        replace (A + i + 1 - A)%Z with len by lia. finish.
      + destruct (full_nth_lt (i + 1) ltac:(lia)) as (b & Hn & Hb).
        pose proof (u8ro_read psegs m A full (i + 1) b _ STR Hn ltac:(lia) eq_refl) as RD.
        replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        do 4 zstep. if_cases K; zify_cond K. 2:{ exfalso. exact (Hb K). }
        replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (IH (i + 1)%Z); lia.
  Qed.
End Proofs.

Lemma strlen_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str slack : list byte),
  bytes_at psegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  mem_inv psegs m ->
  evt psegs (strlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 str slack m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2c018) fc None m (seg_rom psegs)).
Proof.
  intros until slack. intros STR NONUL PAD MI.
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 3 zstep. if_cases Kal; zify_cond Kal.
  -
    eapply evt_eq.
    2:{ eapply (strlen_wentry _ _ _ _ _ _ _ _ _ a0) with (j := 0%Z); try eassumption; try lia.
        revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
    unfold mkR. rewrite Z_to_bv_plus0. reflexivity.
  - destruct str as [|c str'] eqn:Es.
    +
      pose proof (u8ro_read psegs m (bv_unsigned a0) _ 0 _ a0 STR eq_refl ltac:(lia) ltac:(symmetry; apply Z_to_bv_plus0)) as RD.
      do 2 zstep. if_true. do 2 zstep.
      replace (bv_unsigned a0 - bv_unsigned a0)%Z with 0%Z by lia. finish.
    + assert (Hc : bv_unsigned c <> 0%Z).
      { intros Hc. apply NONUL. left. apply bv_eq. rewrite Hc. reflexivity. }
      pose proof (u8ro_read psegs m (bv_unsigned a0) _ 0 _ a0 STR eq_refl ltac:(lia) ltac:(symmetry; apply Z_to_bv_plus0)) as RD.
      do 2 zstep. if_cases K; zify_cond K. { exfalso. exact (Hc K). }
      do 2 zstep.
      eapply evt_eq.
      2:{ eapply (strlen_head _ _ _ _ _ _ _ _ _ a0) with (i := 0%Z) (k := length (c :: str')); try eassumption; cbn [length]; lia. }
      unfold mkR. rewrite Z.add_0_r, Z_to_bv_lit_self. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzio: memrchr and strrchr                                                 *)
(* ------------------------------------------------------------------------- *)

Definition memrchr_entry := 0x2c128%Z.
Definition strrchr_entry := 0x2c0ec%Z.

(** [r] is what memrchr(P0, c, |bs|) returns: NULL when [c] is not in [bs], else the last place it is. *)
Definition memrchr_res (P0 : Z) (bs : list byte) (c : byte) (r : word) : Prop :=
  (r = Z_to_bv 64 0 /\ ~ In c bs)
  \/ (exists k, (k < length bs)%nat /\ r = Z_to_bv 64 (P0 + Z.of_nat k) /\ nth_error bs k = Some c
              /\ forall j, (k < j < length bs)%nat -> nth_error bs j <> Some c).

Definition memrchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P0 : Z) (bs : list byte) (c : byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ memrchr_res P0 bs c r.

Section Memrchr.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (P0 : Z) (bs : list byte) (c : byte).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis SRC : bytes_at psegs m P0 bs.
  Hypothesis LEN : (Z.of_nat (length bs) < 2^63)%Z.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono psegs m m := wmono_refl psegs m.

  Notation POST := (memrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P0 bs c m).
  Notation ST pc x10 x11 x12 x13 x14 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma memrchr_loop : forall (k : nat) (x10 x14 : word),
    (k <= length bs)%nat ->
    (forall j, (k <= j < length bs)%nat -> nth_error bs j <> Some c) ->
    evt psegs POST (ST 0x2c134 x10 (Z_to_bv 64 (bv_unsigned c)) (Z_to_bv 64 (P0 + Z.of_nat k))
                      (Z_to_bv 64 (- Z.of_nat k)) x14).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ SRC) as AB.
    induction k as [|k IH]; intros x10 x14 Hk Hinv.
    - do 1 zstep. if_true. do 2 zstep. finish. left. split; [reflexivity|].
      intros Hin. apply In_nth_error in Hin as [j Hj]. apply (Hinv j); [|exact Hj].
      split; [lia|]. apply nth_error_Some. congruence.
    - destruct (nth_error bs k) as [b|] eqn:Hb; [|apply nth_error_None in Hb; lia].
      pose proof (u8ro_read psegs m P0 bs (Z.of_nat k) b _ SRC ltac:(rewrite Nat2Z.id; exact Hb) ltac:(lia) eq_refl) as RD.
      do 1 zstep. if_cases Kz; zify_cond Kz.
      { exfalso. assert (Hx : (0 < Z.of_nat (Datatypes.S k) < 18446744073709551616)%Z) by lia.
        rewrite Z.mod_opp_l_nz in Kz by (rewrite ?Z.mod_small by lia; lia). rewrite Z.mod_small in Kz by lia. lia. }
      do 4 zstep.
      replace (P0 + Z.of_nat (Datatypes.S k) + -1)%Z with (P0 + Z.of_nat k)%Z by lia.
      replace (- Z.of_nat (Datatypes.S k) + 1)%Z with (- Z.of_nat k)%Z by lia.
      zstep. if_cases Kc; zify_cond Kc.
      + apply IH; [lia|]. intros j Hj. destruct (Nat.eq_dec j k) as [->|Hne]; [|apply Hinv; lia].
        rewrite Hb. intros E. injection E as E. apply Kc. rewrite E. reflexivity.
      + zstep. finish. right. exists k. split; [lia|]. split; [reflexivity|].
        split; [rewrite Hb; f_equal; apply bv_eq; exact Kc|]. intros j Hj. apply Hinv. lia.
  Qed.

  (** From the entry: a1's low byte is the character, a2 the count. *)
  Lemma memrchr_spec_sec : forall (x10 x11 x13 x14 : word),
    x10 = Z_to_bv 64 P0 -> Z.land (bv_unsigned x11) 255 = bv_unsigned c ->
    evt psegs POST (ST 0x2c128 x10 x11 (Z_to_bv 64 (Z.of_nat (length bs))) x13 x14).
  Proof.
    intros x10 x11 x13 x14 -> Hc. pose proof (bytes_at_bound _ _ _ _ SRC) as AB.
    do 3 zstep. rewrite Hc. replace (0 - Z.of_nat (length bs))%Z with (- Z.of_nat (length bs))%Z by lia.
    apply memrchr_loop; [lia|]. intros j Hj. lia.
  Qed.
End Memrchr.

Lemma memrchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (P0 : Z) (bs : list byte) (c : byte),
  mem_inv psegs m -> bytes_at psegs m P0 bs -> (Z.of_nat (length bs) < 2^63)%Z ->
  bv_unsigned a0 = P0 -> Z.land (bv_unsigned a1) 255 = bv_unsigned c -> bv_unsigned a2 = Z.of_nat (length bs) ->
  evt psegs (memrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P0 bs c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2c128) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI SRC LEN H0 Hc H2.
  rewrite <- (Z_to_bv_lit_self a2), H2.
  exact (memrchr_spec_sec ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m P0 bs c
           MI SRC LEN a0 a1 a3 a4 ltac:(rewrite <- H0; symmetry; apply Z_to_bv_lit_self) Hc).
Qed.

(** strrchr(s, c) = memrchr(s, c, strlen(s) + 1), so a NUL [c] finds the terminator. *)
Definition strrchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo P0 : Z) (str : list byte) (c : byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ memrchr_res P0 (str ++ [Z_to_bv 8 0]) c r.

Lemma strrchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str slack : list byte) (c : byte) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  bytes_at psegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  (Z.of_nat (length str) < 2^62)%Z ->
  Z.land (bv_unsigned a1) 255 = bv_unsigned c ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (bv_unsigned a0 + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= bv_unsigned sp - 32
   \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  mem_inv psegs m ->
  evt psegs (strrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (bv_unsigned a0) str c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2c0ec) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST STR NONUL PAD SMALL Hc LO SEP MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  carve_frame 32%nat ST.
  do 7 step.
  call strlen_spec; [eassumption | exact NONUL | exact PAD | assumption | ].
  do 7 step. release_frame FR ST (bv_unsigned sp). step.
  lazymatch type of POST with bytes_at ?sg ?mm ?A _ =>
    assert (B1 : bytes_at sg mm A (str ++ [Z_to_bv 8 0]));
    [ refine (proj1 (proj1 (bytes_at_app sg mm A (str ++ [Z_to_bv 8 0]) slack) _)); rewrite <- app_assoc; exact POST | ]
  end.
  call memrchr_spec; [assumption | exact B1 | rewrite length_app; cbn [length]; lia | reflexivity | exact Hc
                     | rewrite length_app; cbn [length]; repeat rewrite unsigned_lit by lia; lia | ].
  finish.
Qed.
