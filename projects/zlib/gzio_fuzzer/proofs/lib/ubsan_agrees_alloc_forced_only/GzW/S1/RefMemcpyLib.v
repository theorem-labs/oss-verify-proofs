(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/RefMemcpyLib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 28 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1 Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare StoreOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefMemcpyLib () := KReplay.lz_vm "##2CC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzW2S1<RefMemcpyLib5keepsC46Stdlib5Lists4List2In!tF~<callee_savedC!vF+4Init5Logic6or_indI!sB72eq00K!vWD!wl>1Z!we/!t%-4True01!tE9or00!s@85False00K!s];1!s@<2!ut89!sw$_ind!s_29Datatypes4list!u<4!sF31!x3~;!x3&kept!t5~8!zb$_cs".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.


Definition sub {A} (bs : list A) (j k : nat) : list A := firstn k (skipn j bs).

Lemma firstn_add : forall {A} (l : list A) a b,
  firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  intros A l a. revert l. induction a as [|a IH]; intros l b.
  - cbn. reflexivity.
  - destruct l as [|x l]; cbn.
    + destruct b; reflexivity.
    + rewrite IH. reflexivity.
Qed.

Lemma firstn_sub_app : forall {A} (bs : list A) j k,
  firstn j bs ++ sub bs j k = firstn (j + k) bs.
Proof. intros. unfold sub. rewrite firstn_add. reflexivity. Qed.

Lemma skipn_add : forall {A} (l : list A) a b, skipn (a + b) l = skipn b (skipn a l).
Proof.
  intros A l a. revert l. induction a as [|a IH]; intros l b; [reflexivity|].
  destruct l as [|x l]; cbn; [destruct b; reflexivity|]. apply IH.
Qed.

Lemma sub_length : forall {A} (bs : list A) j k,
  (j + k <= length bs)%nat -> length (sub bs j k) = k.
Proof.
  intros A bs j k H. unfold sub. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma sub_split : forall {A} (bs : list A) j a b,
  sub bs j (a + b) = sub bs j a ++ sub bs (j + a) b.
Proof.
  intros A bs j a b. unfold sub. rewrite firstn_add. f_equal.
  rewrite <- skipn_add. f_equal; lia.
Qed.



Lemma sub_nth : forall (bs : list byte) j,
  (j < length bs)%nat -> sub bs j 1 = [nth j bs (Z_to_bv 8 0)].
Proof.
  intros bs j. revert bs. induction j as [|j IH]; intros bs H.
  - destruct bs; cbn in *; [lia|reflexivity].
  - destruct bs; cbn in *; [lia|]. unfold sub in IH. apply IH. lia.
Qed.


Lemma at_succ : forall (a : word) d, (at_ a d + 1)%bv = at_ a (d + 1).
Proof.
  intros a d. unfold at_. apply bv_eq.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_unsigned (1 : word)) with 1.
  rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma word_succ_at : forall (a : word), (a + 1)%bv = at_ a 1.
Proof. intros a. rewrite <- (at_0 a) at 1. rewrite at_succ. reflexivity. Qed.

Lemma at_u : forall (a : word) d,
  0 <= bv_unsigned a + d -> bv_unsigned a + d < 2^64 ->
  bv_unsigned (at_ a d) = bv_unsigned a + d.
Proof. intros a d H1 H2. unfold at_. apply u_Z2bv; lia. Qed.



Lemma wbytes_app : forall bs1 bs2 m (a : word),
  wbytes m a (bs1 ++ bs2) = wbytes (wbytes m a bs1) (at_ a (Z.of_nat (length bs1))) bs2.
Proof.
  induction bs1 as [|b r IH]; intros bs2 m a.
  - cbn [app wbytes length Z.of_nat]. rewrite at_0. reflexivity.
  - cbn [app wbytes length]. rewrite IH. f_equal.
    rewrite word_succ_at, at_at. f_equal. lia.
Qed.

Lemma wbytes_extend : forall m (dst : word) bs j k,
  wbytes (wbytes m dst (firstn j bs)) (at_ dst (Z.of_nat j)) (sub bs j k)
  = wbytes m dst (firstn (j + k) bs) \/ (length bs < j)%nat.
Proof.
  intros m dst bs j k.
  destruct (Nat.le_gt_cases j (length bs)) as [H|H]; [left|right; exact H].
  rewrite <- firstn_sub_app, wbytes_app. rewrite length_firstn. f_equal. f_equal. f_equal. lia.
Qed.

Lemma wbytes_extend' : forall m (dst : word) bs j k,
  (j <= length bs)%nat ->
  wbytes (wbytes m dst (firstn j bs)) (at_ dst (Z.of_nat j)) (sub bs j k)
  = wbytes m dst (firstn (j + k) bs).
Proof.
  intros m dst bs j k H. destruct (wbytes_extend m dst bs j k) as [E|E]; [exact E|lia].
Qed.


Lemma rdn_skipn : forall segs mem n (a : word) bs j,
  rdn segs mem a n = Some bs -> (j <= n)%nat ->
  rdn segs mem (at_ a (Z.of_nat j)) (n - j) = Some (skipn j bs).
Proof.
  intros segs mem n. induction n as [|n IH]; intros a bs j H Hj.
  - assert (j = 0)%nat by lia. subst j. cbn in H. injection H as <-.
    rewrite at_0. reflexivity.
  - cbn [rdn] in H.
    destruct (match mem a with Some b => Some b | None => seg_rom segs a end) as [b|] eqn:Eb; [|discriminate].
    destruct (rdn segs mem (a+1)%bv n) as [rest|] eqn:Er; [|discriminate].
    injection H as <-.
    destruct j as [|j].
    + rewrite at_0. cbn [Nat.sub skipn rdn]. rewrite Eb, Er. reflexivity.
    + cbn [skipn]. replace (S n - S j)%nat with (n - j)%nat by lia.
      replace (at_ a (Z.of_nat (S j))) with (at_ (a + 1)%bv (Z.of_nat j))
        by (rewrite word_succ_at, at_at; f_equal; lia).
      apply IH; [exact Er|lia].
Qed.

Lemma rdn_sub : forall segs mem n (a : word) bs j k,
  rdn segs mem a n = Some bs -> (j + k <= n)%nat ->
  rdn segs mem (at_ a (Z.of_nat j)) k = Some (sub bs j k).
Proof.
  intros segs mem n a bs j k H Hjk. unfold sub.
  apply (rdn_firstn segs mem (n - j)); [|lia].
  apply rdn_skipn; [exact H|lia].
Qed.


Abbreviation lez := bytes_le_to_Z.

Definition LWv (l : list byte) : word := v_lw (Z_to_bv 64 (lez l)).

Lemma lez_bound_len : forall bs k, length bs = k -> 0 <= lez bs < 2 ^ (8 * Z.of_nat k).
Proof. intros bs k <-. split; [apply bytes_le_to_Z_nonneg | apply bytes_le_to_Z_bound]. Qed.
Lemma lez4_range : forall l, length l = 4%nat -> 0 <= lez l < 2 ^ 32.
Proof. intros l H. pose proof (lez_bound_len l 4%nat H). change (8 * Z.of_nat 4) with 32 in H0. lia. Qed.
Lemma u_lez4 : forall l, length l = 4%nat -> bv_unsigned (Z_to_bv 64 (lez l)) = lez l.
Proof. intros l H. pose proof (lez4_range l H). apply u_Z2bv; lia. Qed.

Lemma testbit_u_LWv : forall l i, length l = 4%nat -> 0 <= i < 32 ->
  Z.testbit (bv_unsigned (LWv l)) i = Z.testbit (lez l) i.
Proof.
  intros l i H Hi. unfold LWv, v_lw. rewrite Z_to_bv_unsigned, u_lez4 by exact H.
  rewrite bv_wrap_spec_low by lia.
  rewrite bv_swrap_spec by lia.
  case_bool_decide; [reflexivity|].
  replace i with 31 by lia. reflexivity.
Qed.


Lemma lez_cons : forall b bs, lez (b :: bs) = Z.lor (bv_unsigned b) (Z.shiftl (lez bs) 8).
Proof. reflexivity. Qed.

Lemma testbit_lez_high : forall bs i, 8 * Z.of_nat (length bs) <= i -> Z.testbit (lez bs) i = false.
Proof.
  intros bs i Hi. apply (Z_testbit_high (8 * Z.of_nat (length bs))); try lia.
  apply lez_bound_len. reflexivity.
Qed.

Lemma testbit_lez_skipn : forall q bs i, 0 <= i ->
  Z.testbit (lez (skipn q bs)) i = Z.testbit (lez bs) (i + 8 * Z.of_nat q).
Proof.
  induction q as [|q IH]; intros bs i Hi.
  - cbn [skipn]. f_equal. lia.
  - destruct bs as [|b bs].
    + cbn [skipn lez]. rewrite !Z.bits_0. reflexivity.
    + cbn [skipn]. rewrite IH by lia. rewrite lez_cons.
      rewrite Z.lor_spec, Z.shiftl_spec by lia.
      pose proof (u8_range b).
      rewrite (Z_testbit_high 8 (bv_unsigned b)) by lia. cbn [orb]. f_equal. lia.
Qed.

Lemma testbit_lez_firstn : forall q bs i, 0 <= i ->
  Z.testbit (lez (firstn q bs)) i = if i <? 8 * Z.of_nat q then Z.testbit (lez bs) i else false.
Proof.
  induction q as [|q IH]; intros bs i Hi.
  - cbn [firstn lez]. rewrite Z.bits_0. destruct (Z.ltb_spec i (8 * Z.of_nat 0)); [lia|reflexivity].
  - destruct bs as [|b bs].
    + cbn [firstn lez]. rewrite !Z.bits_0. destruct (i <? _); reflexivity.
    + cbn [firstn]. rewrite !lez_cons, !Z.lor_spec, !Z.shiftl_spec by lia.
      destruct (Z.lt_ge_cases i 8) as [H8|H8].
      * rewrite !(Z.testbit_neg_r _ (i - 8)) by lia.
        destruct (Z.ltb_spec i (8 * Z.of_nat (S q))); [reflexivity|lia].
      * rewrite IH by lia.
        destruct (Z.ltb_spec (i - 8) (8 * Z.of_nat q)), (Z.ltb_spec i (8 * Z.of_nat (S q))); try lia; try reflexivity.
        pose proof (u8_range b). rewrite (Z_testbit_high 8 (bv_unsigned b)) by lia. reflexivity.
Qed.

Lemma testbit_lez_app : forall xs ys i, 0 <= i ->
  Z.testbit (lez (xs ++ ys)) i =
  if i <? 8 * Z.of_nat (length xs) then Z.testbit (lez xs) i else Z.testbit (lez ys) (i - 8 * Z.of_nat (length xs)).
Proof.
  intros xs ys i Hi. rewrite bytes_le_app, Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec i (8 * Z.of_nat (length xs))).
  - rewrite (Z.testbit_neg_r (lez ys)) by lia. apply orb_false_r.
  - rewrite testbit_lez_high by lia. reflexivity.
Qed.

Lemma Z_to_le_bytes_lez : forall bs, Z_to_le_bytes (length bs) (lez bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes].
  replace (Z.shiftr (lez (b :: bs)) 8) with (lez bs).
  2:{ apply Z.bits_inj'. intros i Hi. rewrite Z.shiftr_spec by lia.
      pose proof (testbit_lez_skipn 1 (b :: bs) i Hi) as E. change (skipn 1 (b :: bs)) with bs in E.
      rewrite E. reflexivity. }
  rewrite IH. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned.
  apply Z.bits_inj'. intros i Hi. pose proof (u8_range b).
  destruct (Z.lt_ge_cases i 8).
  - rewrite bv_wrap_spec_low by lia. rewrite lez_cons, Z.lor_spec, Z.shiftl_spec by lia.
    rewrite (Z.testbit_neg_r _ (i - 8)) by lia. apply orb_false_r.
  - rewrite bv_wrap_spec_high by lia. symmetry. apply (Z_testbit_high 8); lia.
Qed.

Lemma word_to_le_bytes_4_eq : forall (v : word) (l : list byte),
  length l = 4%nat ->
  (forall i, 0 <= i < 32 -> Z.testbit (bv_unsigned v) i = Z.testbit (lez l) i) ->
  word_to_le_bytes 4 v = l.
Proof.
  intros v l Hl Hb. unfold word_to_le_bytes.
  rewrite <- (Z_to_le_bytes_wrap 4 32) by (cbn; lia).
  rewrite <- Hl at 1. rewrite <- (Z_to_le_bytes_lez l). rewrite Hl. f_equal.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i 32).
  - rewrite bv_wrap_spec_low by lia. apply Hb. lia.
  - rewrite bv_wrap_spec_high by lia. symmetry. apply testbit_lez_high. rewrite Hl. cbn. lia.
Qed.

Lemma sw_bytes_LWv : forall l, length l = 4%nat -> word_to_le_bytes 4 (LWv l) = l.
Proof.
  intros l H. apply word_to_le_bytes_4_eq; [exact H|]. intros i Hi. apply testbit_u_LWv; assumption.
Qed.

Definition LBv (b : byte) : word := Z_to_bv 64 (bv_unsigned b).

Lemma sb_byte_LBv : forall b : byte, Z_to_bv 8 (bv_unsigned (LBv b)) = b.
Proof.
  intros b. unfold LBv. pose proof (u8_range b). rewrite u_Z2bv by lia.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 8) with 256. lia.
Qed.

Lemma sb_byte_eq : forall (v : word) (b : byte),
  (forall i, 0 <= i < 8 -> Z.testbit (bv_unsigned v) i = Z.testbit (bv_unsigned b) i) ->
  Z_to_bv 8 (bv_unsigned v) = b.
Proof.
  intros v b Hb. apply bv_eq. rewrite Z_to_bv_unsigned.
  apply Z.bits_inj'. intros i Hi. pose proof (u8_range b).
  destruct (Z.lt_ge_cases i 8).
  - rewrite bv_wrap_spec_low by lia. apply Hb. lia.
  - rewrite bv_wrap_spec_high by lia. symmetry. apply (Z_testbit_high 8); lia.
Qed.

Lemma testbit_nth_lez : forall l q i, 0 <= i < 8 -> (q < length l)%nat ->
  Z.testbit (bv_unsigned (nth q l (Z_to_bv 8 0))) i = Z.testbit (lez l) (i + 8 * Z.of_nat q).
Proof.
  intros l q i Hi Hq. rewrite <- testbit_lez_skipn by lia.
  revert l Hq. induction q as [|q IH]; intros l Hq.
  - destruct l as [|b l]; [cbn in Hq; lia|]. cbn [nth skipn]. rewrite lez_cons.
    rewrite Z.lor_spec, Z.shiftl_spec, (Z.testbit_neg_r _ (i - 8)) by lia. symmetry. apply orb_false_r.
  - destruct l as [|b l]; [cbn in Hq; lia|]. cbn [nth skipn]. apply IH. cbn in Hq. lia.
Qed.

Lemma sb_byte_srli_LWv : forall l q, length l = 4%nat -> (q <= 3)%nat ->
  Z_to_bv 8 (bv_unsigned (v_srli (LWv l) (8 * Z.of_nat q))) = nth q l (Z_to_bv 8 0).
Proof.
  intros l q H Hq. apply sb_byte_eq. intros i Hi.
  unfold v_srli. rewrite Z_to_bv_unsigned, bv_wrap_spec_low, Z.shiftr_spec by lia.
  rewrite testbit_u_LWv by (try exact H; lia).
  rewrite testbit_nth_lez by (try rewrite H; lia). reflexivity.
Qed.

Lemma testbit_u_srliw_LWv : forall l s i, length l = 4%nat -> 1 <= s -> 0 <= i ->
  Z.testbit (bv_unsigned (v_srliw (LWv l) s)) i = if i + s <? 32 then Z.testbit (lez l) (i + s) else false.
Proof.
  intros l s i H Hs Hi. unfold v_srliw. rewrite Z_to_bv_unsigned.
  assert (Sh : forall j, 0 <= j -> Z.testbit (Z.shiftr (bv_wrap 32 (bv_unsigned (LWv l))) s) j
                              = if j + s <? 32 then Z.testbit (lez l) (j + s) else false).
  { intros j Hj. rewrite Z.shiftr_spec by lia.
    destruct (Z.ltb_spec (j + s) 32).
    - rewrite bv_wrap_spec_low by lia. apply testbit_u_LWv; [exact H|lia].
    - apply bv_wrap_spec_high. lia. }
  destruct (Z.lt_ge_cases i 64).
  - rewrite bv_wrap_spec_low by lia. rewrite bv_swrap_spec by lia.
    case_bool_decide.
    + apply Sh. lia.
    + rewrite Sh by lia.
      destruct (Z.ltb_spec (Z.of_N 32 - 1 + s) 32), (Z.ltb_spec (i + s) 32); try lia; reflexivity.
  - rewrite bv_wrap_spec_high by lia. destruct (Z.ltb_spec (i + s) 32); [lia|reflexivity].
Qed.

Lemma testbit_u_slli_LWv : forall l s i, length l = 4%nat -> 0 <= s -> 0 <= i < 32 ->
  Z.testbit (bv_unsigned (v_slli (LWv l) s)) i = if i <? s then false else Z.testbit (lez l) (i - s).
Proof.
  intros l s i H Hs Hi. unfold v_slli. rewrite Z_to_bv_unsigned.
  rewrite bv_wrap_spec_low by lia. rewrite Z.shiftl_spec by lia.
  destruct (Z.ltb_spec i s).
  - apply Z.testbit_neg_r. lia.
  - apply testbit_u_LWv; [exact H|lia].
Qed.

Lemma testbit_u_vor : forall (x y : word) i, 0 <= i ->
  Z.testbit (bv_unsigned (v_or x y)) i = Z.testbit (bv_unsigned x) i || Z.testbit (bv_unsigned y) i.
Proof.
  intros x y i Hi. unfold v_or. rewrite Z_to_bv_unsigned.
  destruct (Z.lt_ge_cases i 64).
  - rewrite bv_wrap_spec_low by lia. apply Z.lor_spec.
  - rewrite bv_wrap_spec_high by lia.
    pose proof (u64_range x). pose proof (u64_range y).
    rewrite (Z_testbit_high 64 (bv_unsigned x)) by lia. rewrite (Z_testbit_high 64 (bv_unsigned y)) by lia. reflexivity.
Qed.

Lemma sw_bytes_merge : forall l1 l2 (q : nat) (v : word),
  length l1 = 4%nat -> length l2 = 4%nat -> (1 <= q <= 3)%nat ->
  v = v_or (v_slli (LWv l2) (32 - 8 * Z.of_nat q)) (v_srliw (LWv l1) (8 * Z.of_nat q)) ->
  word_to_le_bytes 4 v = skipn q l1 ++ firstn q l2.
Proof.
  intros l1 l2 q v H1 H2 Hq ->.
  apply word_to_le_bytes_4_eq.
  { rewrite length_app, length_skipn, length_firstn, H1, H2. lia. }
  intros i Hi.
  rewrite testbit_u_vor by lia.
  rewrite testbit_u_slli_LWv by (try exact H2; lia).
  rewrite testbit_u_srliw_LWv by (try exact H1; lia).
  rewrite testbit_lez_app by lia. rewrite length_skipn, H1.
  rewrite testbit_lez_skipn by lia.
  destruct (Z.ltb_spec i (32 - 8 * Z.of_nat q)), (Z.ltb_spec i (8 * Z.of_nat (4 - q))),
           (Z.ltb_spec (i + 8 * Z.of_nat q) 32); try lia.
  - reflexivity.
  - rewrite testbit_lez_firstn by lia.
    destruct (Z.ltb_spec (i - 8 * Z.of_nat (4 - q)) (8 * Z.of_nat q)); [|lia].
    rewrite orb_false_r. f_equal. lia.
Qed.



Lemma store_ok_at : forall segs m (dst : word) (N : nat) bsw j k,
  bv_unsigned dst + Z.of_nat N <= 2 ^ 64 ->
  store_ok segs m dst N = true ->
  0 <= j -> j + Z.of_nat k <= Z.of_nat N ->
  store_ok segs (wbytes m dst bsw) (at_ dst j) k = true.
Proof.
  intros segs m dst N bsw j k Hnw Hok Hj Hk.
  destruct k as [|k]; [reflexivity|].
  pose proof (u64_range dst).
  apply (store_ok_mono segs (S k) m); [apply wbytes_grows|].
  apply (store_ok_sub segs m dst (at_ dst j) N (S k) Hnw Hok); rewrite at_u; lia.
Qed.


Definition callee_kept : list reg :=
  [1; 2; 3; 4; 8; 9; 10; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Definition keeps (regs regs' : bvmap 5 word) : Prop :=
  forall r : reg, In r callee_kept -> getr regs' r = getr regs r.

Lemma keeps_refl : forall regs, keeps regs regs.
Proof. intros regs r _. reflexivity. Qed.

Lemma keeps_trans : forall r1 r2 r3, keeps r1 r2 -> keeps r2 r3 -> keeps r1 r3.
Proof. intros r1 r2 r3 A B r Hr. rewrite (B r Hr). apply A, Hr. Qed.

Lemma keeps_upd : forall regs regs' (rd : reg) v,
  keeps regs regs' -> ~ In rd callee_kept -> keeps regs (regupd regs' rd v).
Proof.
  intros regs regs' rd v K Hn r Hr.
  rewrite getr_other; [apply K, Hr|]. intros ->. exact (Hn Hr).
Qed.

Lemma keeps_getr : forall regs regs' (r : reg), keeps regs regs' -> In r callee_kept -> getr regs' r = getr regs r.
Proof. intros regs regs' r K Hr. apply K, Hr. Qed.

Lemma in_regs_dec : forall (r : reg) (l : list reg),
  existsb (fun x => bv_eqb x r) l = true -> In r l.
Proof.
  intros r l H. apply existsb_exists in H as (x & Hx & E).
  unfold bv_eqb in E. apply Z.eqb_eq in E. apply bv_eq in E. subst x. exact Hx.
Qed.
Lemma not_in_regs_dec : forall (r : reg) (l : list reg),
  forallb (fun x => negb (bv_eqb x r)) l = true -> ~ In r l.
Proof.
  intros r l H Hin. pose proof (proj1 (forallb_forall _ _) H r Hin) as H'. cbn beta in H'.
  rewrite bv_eqb_refl in H'. discriminate H'.
Qed.
Ltac kept_reg := first [ apply in_regs_dec; reflexivity | cbv [callee_kept In]; intuition congruence ].


Ltac not_kept := first [ apply not_in_regs_dec; reflexivity | cbv; intuition discriminate ].

Ltac solve_keeps :=
  repeat (apply keeps_upd; [| not_kept]); first [apply keeps_refl | assumption].


Lemma runs_trans : forall segs (s0 : machine_state)
    (st1 : bvmap 5 word -> machine_state) (P1 : bvmap 5 word -> Prop)
    (st2 : bvmap 5 word -> machine_state) (P2 : bvmap 5 word -> Prop),
  (exists r1, msteps segs s0 (st1 r1) /\ P1 r1) ->
  (forall r1, P1 r1 -> exists r2, msteps segs (st1 r1) (st2 r2) /\ P2 r2) ->
  exists r2, msteps segs s0 (st2 r2) /\ P2 r2.
Proof.
  intros segs s0 st1 P1 st2 P2 (r1 & R1 & H1) K.
  destruct (K r1 H1) as (r2 & R2 & H2).
  exists r2. split; [eapply msteps_trans; eassumption | exact H2].
Qed.


Definition callee_saved : list reg :=
  [1; 2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Definition keeps_cs (regs regs' : bvmap 5 word) : Prop :=
  forall r : reg, In r callee_saved -> getr regs' r = getr regs r.

Lemma keeps_cs_refl : forall regs, keeps_cs regs regs.
Proof. intros regs r _. reflexivity. Qed.

Lemma keeps_cs_trans : forall r1 r2 r3, keeps_cs r1 r2 -> keeps_cs r2 r3 -> keeps_cs r1 r3.
Proof. intros r1 r2 r3 A B r Hr. rewrite (B r Hr). apply A, Hr. Qed.

Lemma keeps_cs_upd : forall regs regs' (rd : reg) v,
  keeps_cs regs regs' -> ~ In rd callee_saved -> keeps_cs regs (regupd regs' rd v).
Proof.
  intros regs regs' rd v K Hn r Hr.
  rewrite getr_other; [apply K, Hr|]. intros ->. exact (Hn Hr).
Qed.

Lemma keeps_cs_upd_same : forall regs regs' (rd : reg) v,
  keeps_cs regs regs' -> getr regs rd = v -> rd <> 0%bv -> keeps_cs regs (regupd regs' rd v).
Proof.
  intros regs regs' rd v K Hv Hnz r Hr.
  destruct (decide (r = rd)) as [->|Hne].
  - rewrite getr_same by exact Hnz. symmetry. exact Hv.
  - rewrite getr_other by exact Hne. apply K, Hr.
Qed.

Lemma keeps_keeps_cs : forall regs regs', keeps regs regs' -> keeps_cs regs regs'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefMemcpyLib ()) [] "#$;3p%1p%2p%3p%4p%5p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1!s$+2S19Q19g003Lf1f0O2Q16Q15O1S1:g004mS1;Q1:f0g005DO3f2f1g006lS1<g007HS1=Q!sQ$7bS1>Q!tX$8ES1?!tC$g008cS1@O3S1Af1O3S1Bg009?S1CQ!s`$Q!s[$Q1?!tv,Q!sV%D!sV%EQ!sQ61!sQ1F!sQ%G!sQ77!sL+H!sL%I!sL78!sL+J!sL%K!tE:!va$L!sT+M!sT%NQ!uF9L!ts-Of1O3!s|:!sN/P!sN;!x9%!x^$Q!sV-R!s~>!sN/S!s~>1!s~&T!sV-U!s~>!sN/V!t~A2!wt,S1WO1S1X!sc-Y!t3>!sN/Z!u3A!s~$[!sV-\!s~>!sN/]f1O3g009YS1^O2!s$5S1_!s3/`!sz$B!s+$!zX%!z3%!yk%!yK%!x{8Q!tA+a!ti%_!t61Q!|#$:6S1b!sb'Af2O3S1c!su-D!s9%d!s9-F!s9%e!s9-H!s9%f!s9-J!s9%g!s9-M!s9%h!s9-af2!vT0O!s62P!s62R!s62S!s62U!s62V!s62Y!s62Z!s62\!s62]!s6%!wo:i!s51jf0O3i201HpB0120Q1`Q1<Q!v[&!vN%!vA%!v4%hQ!sh,S1k!s:$cQ1jO2Q1dg00:PS1l!tX'Af3O3S1m!tk-D!s9%n!s9-F!s9%o!s9-H!s9%p!s9-J!s9%q!s9-M!s9%r!s9-af3!wb2!s61P!s62R!s62S!s62U!s62V!s62Y!s62Z!s62\!s62]!s6%!wb:s!s3/tO2S1uQ1bQ1nQ1tf0O3O3i212H0!wq$1Q1k!wq$!vW%!vJ%!v=%rQ!sq'S1v!s8$mQ1uO2!sR$!wd-4O3S1w!tm-D!s9%x!s9-F!s9%y!s9-H!s9%z!s9-J!s9%{!s9-M!s9%|!s9-af4!wd2!s61P!s62R!s62S!s62U!s62V!s62Y!s62Z!s62\!s62]!s6%!wd:}!s1,~O2S20O2S21!vo$xQ20!wp$yQ1~!wp%O3!|_'v!wl$!vL%!v?%|Q!ss%S22!s6$wQ21O2!sJ$!wd-5O3S2!tm/D!s9%4!s9-F!s9%5!s9-H!s9%6!s9-J!s9%7!s9-M!s9%8!s9-af5!wd2!s61P!s62R!s62S!s62U!s62V!s62Y!s62Z!s62\!s62]!s6%!wd929!s/':O2S2;O2S2<O2S2=Q1lQ24Q2<!s/$5Q2;Q1bQ26Q2:!wp'!wr&1Q22Q1<Q!vG%28Q29O2S2>!s4$3Q2=O2!sB$!wj-6O3S2?!ts-D!s9%@!s9-F!s9%A!s9-H!s9%B!s9-J!s9%C!s9-M!s9%D!s9-af6!wj2!s61P!s62R!s62S!s62U!s62V!s62Y!s62Z!s62\!s62]!s6%!wj:E!s,%FO2S2GO2S2HO2S2IO2S2J!wd$@Q2I!s/$AQ2H!s/$BQ2G!wv$CQ2F!wv,!|l+2>!wx$DQ2EQ1CQ2?Q2JO2Q2D!wm07O3S2!#F'-D!s9%L!s9-F!s9%M!s9-H!s9%!#@9-J!s9%O!s9-M!s9%P!s9-af7!wm2!sI$Q!s9-P!sI2R!s62S!s62U!s62V!s62Y!s62Z!s62\!s62]!s6%!wp6S2R!s,%SO2S2TO2S2UO2S2VO2S2WO2S2X!wa$LQ2W!s/$MQ2V!s/$NQ2U!s/$OQ2T!w|$PQ2S!w|/!|x,E!w~$QQ2RQ1CQ2KQ2XO2Q2Q!w~08O3S2Y!u+-D!s9%Z!s9-F!s9%[!s9-H!s9%\!s9-J!s9%]!s9-M!s9%^!s9-a!s9%_!s9-O!s9%`!s9-P!s9%a!s9-Rf8!x+2!s61U!s62V!s62Y!s62Z!s62\!s62]!s6%!x+4S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2j!wo$ZQ2i!s/$[Q2h!s/$\Q2g!s/$]Q2f!s/$^Q2e!s/$_Q2d!xD$`Q2c!xD1!}H/R!xH$aQ2bQ1CQ2YQ2jO2Q2a!xH09O3S2k!uH-D!s9%l!s9-F!s9%!#Dm-H!s9%!#Dm-J!s9%!#Dm-M!s9%!#Dm-a!s9%!#Dm-O!s9%!#Dm-P!s9%s!s9-R!s9%t!s9-Sf9!xK2!s61V!s62Y!s62Z!s62\!s62]!s6%!xK2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!wy$lQ2}!s/$mQ2|!s/$nQ2{!s/$oQ2z!s/$pQ2y!s/$qQ2x!s/$rQ2w!xW$sQ2v!xW5!}{,b!xY$tQ2uQ1CQ2kQ2~O2Q2t!xY0:O3S30!uV-D!s9%1!s9-F!s9%2!s9-H!s9%!v7/J!s9%!#A7-M!s9%!#A7-a!s9%!#A7-O!s9%!#A7-P!s9%!#A7-R!s9%9!s9-S!s9%:!s9-Uf:!x\2!s61Y!s62Z!s62\!s62]!s6%!x\0S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EQ1lQ31Q3D!s/$2Q3C!s/$3Q3B!s/$4Q3A!s/$5Q3@!s/$6Q3?!s/$7Q3>!s/$8Q3=Q1bQ39Q3<!xh7!~E,uQ1<Q3:Q3;Q1CQ30Q3EO2Q3:!xj0;O3S3F!ud-D!s9%!#\s-F!s9%H!s9-H!s9%!#\s-J!s9%J!s9-M!s9%!#=n-a!s9%!#=n-O!s9%!#=n-P!s9%!#=n-R!s9%!#=n-S!s9%!#=n-U!s9%!#=^-Vf;!xm2!s61Z!s62\!s62]!s6%!xm-S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]!x1$GQ3\!s/$HQ3[!s/$IQ3Z!s/$JQ3Y!s/$KQ3X!s/$LQ3W!s/$MQ3V!s/$NQ3U!s/$OQ3T!xy$PQ3S!xy9!~g+3;!x{$QQ3RQ1CQ3FQ3]O2Q3!#=d0<O3S3!#<]-D!s9%!#<]-F!s9%!#<]-H!s9%!#<]-J!s9%b!s9-M!s9%!#[N-a!s9%!#[N-O!s9%!#[N-P!s9%!#[N-R!s9%!#[N-S!s9%!#[N-U!s9%i!s9-V!s9%j!s9-Yf<!x~2!s61\!s62]!s6%!x~+S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3w!x9$_Q3v!s/$`Q3u!s/$aQ3t!s/$bQ3s!s/$cQ3r!s/$dQ3q!s/$eQ3p!s/$fQ3o!s/$gQ3n!s/$hQ3m!y2$iQ3l!y2;!#31'3R!y4$jQ3kQ1CQ3^Q3wO2Q3j!y40=O3S3!#Vx-D!s9%!#Vx-F!s9%!#Vx-H!s9%!#Vx-J!s9%!#Vx-M!s9%}!s9-a!s9%~!s9-O!s9$4!#:J-P!s9%!#:J-R!s9%!#:J-S!s9%!x6/U!s9%!#:J-V!s9%!#:J-Y!s9%!#:J-Zf=!y72!s61]!s6%!y7&S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4!#8~$yQ4!#8~$zQ4!#8~${Q4!#8~$|Q4!#8~$}Q4!#8~$~Q4>Q1lQ40Q4=!s/$1Q4<!s/$2Q4;!s/$3Q4:!s/$4Q49Q1bQ45Q48!yC=!#3S+kQ1<Q46Q47Q1CQ3xQ4DO2Q46!yE0>O3S4!#o]-D!s9%!#9c-F!s9%!#9c-H!s9%!#9c-J!s9%!#9c-M!s9%!#9c-a!s9%!#9c-O!s9%!#9c-P!s9%!#9c-R!s9%!#9c-S!s9%!#9c-U!s9%!#9c-V!s9%!#9c-Y!s9%R!s9-Z!s9%S!s9-\f>!yH2>!yH+S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4b!xI$FQ4a!s/$GQ4`!s/$HQ4_!s/$IQ4^!s/$JQ4]!s/$KQ4\!s/$LQ4[!s/$MQ4Z!s/$NQ4Y!s/$OQ4X!s/$PQ4W!s/$QQ4V!yT$RQ4U!yT?!#3u'47!yV$SQ4TQ1CQ4EQ4bO2Q4S!yV0?O3S4!#mL0!s9$!#mL0!s9$!#mL0!s9$!#mL0!s9$!#mL0!s9$!#mL0!s9$!#8|-O!s9%!#8|-P!s9%!#M/-R!s9%!#M/-S!s9%!#M/-U!s9%!#M/-V!s9%!#M/-Y!s9%!#M/-Z!s9%!#M/-\!s9%!#M/-]f?!yY&S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53!xQ$dQ52!s/$eQ51!s/$fQ50!s/$gQ4~!s/$hQ4}!s/$iQ4|!s/$jQ4{!s/$kQ4z!s/$lQ4y!s/$mQ4x!s/$nQ4w!s/$oQ4v!s/$pQ4u!ye$qQ4t!yeA!#4?'4T!yg$rQ4sQ1CQ4cQ53O2Q4r!yg0@O3S5!#8=-D!s9%!#8=-F!s9%!#8=-H!s9%!#Ka-J!s9%!#Ka-M!s9%!#Ka-a!s9%!#Ka-O!s9%;!s9-P!s9%<!s9-R!s9%=!s9-S!s9%>!s9-U!s9%!#cb-V!s9%!#cb-Y!s9%!#cb-Z!s9%!#cb-\!s9%!#cb-]!s9%D!yj%5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TQ1lQ55Q5!~N$56Q5R!s/$7Q5Q!s/$8Q5P!s/$9Q5O!s/$:Q5N!s/$;Q5M!s/$<Q5L!s/$=Q5K!s/$>Q5J!s/$?Q5I!s/$@Q5H!s/$AQ5G!s/$BQ5FQ1bQ5CQ5E!ysC!#4^+sQ1<Q!v%$Q1CQ54Q5TO2!s7$!yu-AO3S5U!v`-D!s9%V!s9-F!s9%W!s9-H!s9%X!s9-J!s9%!#_=-M!s9%!#_=-a!s9%!#_=-O!s9%!#_=-P!s9%!#_=-R!s9%!#I^-S!s9%!#I^-U!s9%!#I^-V!s9%!#I^-Y!s9%!#I^-Z!s9%!#7`-\!s9%!#7`-]!s9%e!yu&fO2S5gO2S5hO2S5iO2S5jO2S5kO2S5lO2S5mO2S5nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5u!xX$VQ5t!s/$WQ5s!s/$XQ5!~n$5YQ5q!s/$ZQ5p!s/$[Q5o!s/$\Q5n!s/$]Q5m!s/$^Q5l!s/$_Q5k!s/$`Q5j!s/$aQ5i!s/$bQ5h!s/$cQ5g!s/$dQ5f!y~$eQ1^!y~E!#4w'1^g00:jQ1CQ5UQ5uO2f0O2!sC%f0O6!zO%!s0+!s:~!s:OQ!$5s$1g00;IS5v!xO$AQ!s/&D!s/'F!s/'H!s/'J!s/'M!s/'a!s/'O!s/'P!s/'R!s/'S!s/'U!s/'V!s/'Y!s/'Z!s/'\!s/']g00;iQ1:O1!wUEO3e!uK-<IO3eO2i222Hr!um$2i231!s1%3g00>0f2f1O2ei241K!s=$4i255regs'!s5$5i264regs!s4$6o").
Qed.

Lemma keeps_cs_getr : forall regs regs' (r : reg), keeps_cs regs regs' -> In r callee_saved -> getr regs' r = getr regs r.
Proof. intros regs regs' r K Hr. apply K, Hr. Qed.

Ltac solve_keeps_cs :=
  repeat (first [ apply keeps_cs_upd; [| not_kept]
                | apply keeps_cs_upd_same; [| solve [eauto | symmetry; eauto] | let X := fresh in intro X; discriminate X ] ]);
  first [apply keeps_cs_refl | assumption | apply keeps_keeps_cs; assumption].
