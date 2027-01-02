(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateArmLib RefInflateOkb RefInflateA_DIST1 InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_infl_c_tab: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* helpers for the pure bit facts *)
Lemma hz_land_zero : forall X M, (forall n, Z.testbit M n = true -> Z.testbit X n = false) -> Z.land X M = 0.
Proof.
  intros X M H. apply Z.bits_inj_0. intro n. rewrite Z.land_spec.
  destruct (Z.testbit M n) eqn:E.
  - rewrite (H n E). try reflexivity.
  - apply andb_false_r.
Qed.
Lemma hz_hi : forall b k n, 0 <= b -> b < 2^k -> k <= n -> Z.testbit b n = false.
Proof.
  intros b k n Hb Hk Hn. destruct (Z.eq_dec b 0) as [->|Hz].
  - apply Z.testbit_0_l.
  - assert (Hp : 0 < b) by lia.
    apply Z.bits_above_log2; [lia|].
    pose proof (proj1 (Z.log2_lt_pow2 b k Hp) Hk). lia.
Qed.
Lemma hz_land_mod : forall x M k, 0 <= M < 2^k -> Z.land x M = Z.land (x mod 2^k) M.
Proof.
  intros x M k HM. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases n k) as [Hl|Hg].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (hz_hi M k n ltac:(lia) ltac:(lia) Hg). rewrite !andb_false_r. reflexivity.
Qed.
Lemma hz_mask_hi : forall X, 0 <= X < 8192 -> Z.land X 57344 = 0.
Proof.
  intros X HX. apply hz_land_zero. intros n Hn.
  destruct (Z.lt_ge_cases n 0) as [Hneg|Hnn]; [rewrite Z.testbit_neg_r in Hn by lia; discriminate|].
  destruct (Z.lt_ge_cases n 13) as [Hl|Hg].
  - exfalso.
  destruct (Z.eq_dec n 0) as [->|Hne0]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 1) as [->|Hne1]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 2) as [->|Hne2]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 3) as [->|Hne3]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 4) as [->|Hne4]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 5) as [->|Hne5]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 6) as [->|Hne6]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 7) as [->|Hne7]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 8) as [->|Hne8]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 9) as [->|Hne9]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 10) as [->|Hne10]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 11) as [->|Hne11]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 12) as [->|Hne12]; [vm_compute in Hn; discriminate|].
    exfalso; lia.
  - apply (hz_hi X 13 n); [lia | replace (2^13) with 8192 by reflexivity; lia | lia].
Qed.
Lemma hz_mask192 : forall b, 0 <= b < 64 -> Z.land b 192 = 0.
Proof.
  intros b [Hb0 Hb1]. apply hz_land_zero. intros n Hn.
  destruct (Z.lt_ge_cases n 0) as [Hneg|Hnn]; [rewrite Z.testbit_neg_r in Hn by lia; discriminate|].
  destruct (Z.lt_ge_cases n 6) as [Hl|Hg].
  - exfalso.
  destruct (Z.eq_dec n 0) as [->|Hne0]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 1) as [->|Hne1]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 2) as [->|Hne2]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 3) as [->|Hne3]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 4) as [->|Hne4]; [vm_compute in Hn; discriminate|].
  destruct (Z.eq_dec n 5) as [->|Hne5]; [vm_compute in Hn; discriminate|].
    lia.
  - destruct (Z.lt_ge_cases n 8) as [Hl2|Hg2].
    + apply (hz_hi b 6 n); [lia | replace (2^6) with 64 by reflexivity; lia | lia].
    + exfalso. rewrite (hz_hi 192 8 n ltac:(lia) ltac:(replace (2^8) with 256 by reflexivity; lia) ltac:(lia)) in Hn. discriminate.
Qed.
Lemma hz_disj16 : forall x lo, 0 <= x -> 0 <= lo < 65536 -> Z.land (x ≪ 16) lo = 0.
Proof.
  intros x lo Hx Hlo. apply hz_land_zero. intros n Hn.
  destruct (Z.lt_ge_cases n 16) as [Hl|Hg].
  - rewrite (Z.shiftl_spec_low x 16 n Hl). reflexivity.
  - rewrite (hz_hi lo 16 n ltac:(lia) ltac:(replace (2^16) with 65536 by reflexivity; lia) ltac:(lia)) in Hn. discriminate.
Qed.
Lemma hz_land255 : forall x, Z.land x 255 = x mod 256.
Proof. intro x. change 255 with (2^8 - 1). rewrite land_ones_mod by lia. reflexivity. Qed.
Lemma hz_land65535 : forall x, Z.land x 65535 = x mod 65536.
Proof. intro x. change 65535 with (2^16 - 1). rewrite land_ones_mod by lia. reflexivity. Qed.
Lemma hz_land31 : forall x, Z.land x 31 = x mod 32.
Proof. intro x. change 31 with (2^5 - 1). rewrite land_ones_mod by lia. reflexivity. Qed.
Lemma hz_land63 : forall x, Z.land x 63 = x mod 64.
Proof. intro x. change 63 with (2^6 - 1). rewrite land_ones_mod by lia. reflexivity. Qed.
Lemma hz_land15 : forall x, Z.land x 15 = x mod 16.
Proof. intro x. change 15 with (2^4 - 1). rewrite land_ones_mod by lia. reflexivity. Qed.
Lemma hz_land64 : forall x, Z.land x 18446744073709551615 = x mod 18446744073709551616.
Proof. intro x. change 18446744073709551615 with (2^64 - 1). rewrite land_ones_mod by lia. reflexivity. Qed.

Lemma hz_code_op_b : forall v, 0 <= Z.land v 255 <= 255.
Proof. intro v. rewrite hz_land255. pose proof (Z.mod_pos_bound v 256 ltac:(lia)). lia. Qed.
Lemma hz_code_bits_b : forall v, 0 <= Z.land (Z.shiftr v 8) 255 <= 255.
Proof. intro v. apply hz_code_op_b. Qed.
Lemma hz_code_val_b : forall v, 0 <= Z.land (Z.shiftr v 16) 65535 <= 65535.
Proof. intro v. rewrite hz_land65535. pose proof (Z.mod_pos_bound (Z.shiftr v 16) 65536 ltac:(lia)). lia. Qed.

Definition cp_ofs_ok (p : codeptr) : Prop := match p with CDyn ofs => 0 <= ofs | _ => True end.
Lemma rod_lenfix : forall m, mem_inv usegs m -> bytes_at usegs m Z_LENFIX (u32s (av32 lenfix_a 512)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold Z_LENFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.
Lemma rod_distfix : forall m, mem_inv usegs m -> bytes_at usegs m Z_DISTFIX (u32s (av32 distfix_a 32)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold Z_DISTFIX; lia | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Lemma u32s_read_sub : forall m A ws (i : Z) w (o n : nat) a,
  bytes_at usegs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> (o + n <= 4)%nat -> a = wa (A + 4 * i + Z.of_nat o) ->
  ov_read_bytes usegs m a n = Some (firstn n (skipn o (le4 w))).
Proof.
  intros m A ws i w o n a Hb Hn Hi Hon ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (A + 4 * i + Z.of_nat o) with (A + Z.of_nat (4 * Z.to_nat i + o)) by lia.
  rewrite (bytes_at_ov_read usegs m A (u32s ws) (4 * Z.to_nat i + o) n Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  f_equal. rewrite Eu, skipn_app, Hlu. rewrite skipn_all2 by (rewrite Hlu; lia). cbn [app].
  replace (4 * Z.to_nat i + o - 4 * Z.to_nat i)%nat with o by lia.
  rewrite skipn_app, firstn_app. rewrite length_skipn, length_le4.
  replace (n - (4 - o))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma le4_code_op : forall v, firstn 1 (skipn 0 (le4 (wz v))) = [Z_to_bv 8 (code_op v)].
Proof.
  intros v. unfold le4, code_op. cbn [Z_to_le_bytes firstn skipn]. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
  change (2^8) with 256. Z.div_mod_to_equations. lia.
Qed.
Lemma le4_code_bits : forall v, firstn 1 (skipn 1 (le4 (wz v))) = [Z_to_bv 8 (code_bits v)].
Proof.
  intros v. unfold le4, code_bits. cbn [Z_to_le_bytes firstn skipn]. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
  rewrite ?Z.shiftr_div_pow2 by lia. change (2^8) with 256. Z.div_mod_to_equations. lia.
Qed.
Lemma le4_code_val : forall v, firstn 2 (skipn 2 (le4 (wz v))) = le2 (wz (code_val v)).
Proof.
  intros v. unfold le4, le2, code_val. cbn [Z_to_le_bytes firstn skipn]. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  rewrite ?Z.shiftr_div_pow2 by lia. change (2^16) with 65536. change (2^8) with 256.
  f_equal; [|f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
    Z.div_mod_to_equations; lia.
Qed.

Lemma code_rd : forall m L s p i (o n : nat) a,
  mem_inv usegs m -> icodes m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p -> (o + n <= 4)%nat ->
  a = wa (cp_addr L p + 4 * i + Z.of_nat o) ->
  ov_read_bytes usegs m a n = Some (firstn n (skipn o (le4 (wz (code_at s p i))))).
Proof.
  intros m L s p i o n a MI GC HP Hi Hon ->. destruct p as [ofs| |]; cbn [cp_addr code_at ctab_size cp_ofs_ok] in *.
  - destruct GC as [GB _].
    apply (u32s_read_sub m (il_As L + 1384) (av32 (is_codes s) 1444) (ofs + i) _ o n); [exact GB| apply av32_nth; lia| lia| exact Hon| f_equal; lia].
  - apply (u32s_read_sub m Z_LENFIX (av32 lenfix_a 512) i _ o n); [exact (rod_lenfix m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
  - apply (u32s_read_sub m Z_DISTFIX (av32 distfix_a 32) i _ o n); [exact (rod_distfix m MI)| apply av32_nth; lia| lia| exact Hon| reflexivity].
Qed.

Lemma code_rd_bits : forall m L s p i a, mem_inv usegs m -> icodes m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr L p + 4 * i + 1) -> ov_read_bytes usegs m a 1 = Some [Z_to_bv 8 (code_bits (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_bits. apply (code_rd m L s p i 1 1); try assumption; [lia| reflexivity]. Qed.
Lemma code_rd_op : forall m L s p i a, mem_inv usegs m -> icodes m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr L p + 4 * i) -> ov_read_bytes usegs m a 1 = Some [Z_to_bv 8 (code_op (code_at s p i))].
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_op. apply (code_rd m L s p i 0 1); try assumption; [lia| f_equal; cbn; lia]. Qed.
Lemma code_rd_val : forall m L s p i a, mem_inv usegs m -> icodes m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr L p + 4 * i + 2) -> ov_read_bytes usegs m a 2 = Some (le2 (wz (code_val (code_at s p i)))).
Proof. intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_val. apply (code_rd m L s p i 2 2); try assumption; [lia| reflexivity]. Qed.

Section DLvl.
Variables (c : icall) (s : inflate_state) (p : codeptr) (index need : Z -> Z).
Record dlvl (r : iregs) : Prop := mkDL {
  dl_i0 : 0 <= index (ir_hold r) < ctab_size p;
  dl_n0 : 0 <= need (code_at s p (index (ir_hold r))) <= 32;
  dl_found0 : need (code_at s p (index (ir_hold r))) <= ir_bits r ->
     DECODE_k 8 p index need (mkW s c r) = ARun (code_at s p (index (ir_hold r))) (mkW s c r)
     /\ dchk 8 c index need (ctab_size p) (code_at s p) r = Some r;
  dl_dry0 : ir_bits r < need (code_at s p (index (ir_hold r))) -> ir_have r = 0 ->
     DECODE_k 8 p index need (mkW s c r) = ALeave (mkW s c r);
  dl_i1 : ir_bits r < need (code_at s p (index (ir_hold r))) -> ir_have r = 1 ->
     0 <= index (ir_hold (pullr c r)) < ctab_size p /\ 0 <= need (code_at s p (index (ir_hold (pullr c r)))) <= 32;
  dl_found1 : ir_bits r < need (code_at s p (index (ir_hold r))) -> ir_have r = 1 ->
     need (code_at s p (index (ir_hold (pullr c r)))) <= ir_bits (pullr c r) ->
     DECODE_k 8 p index need (mkW s c r) = ARun (code_at s p (index (ir_hold (pullr c r)))) (mkW s c (pullr c r))
     /\ dchk 8 c index need (ctab_size p) (code_at s p) r = Some (pullr c r);
  dl_dry1 : ir_bits r < need (code_at s p (index (ir_hold r))) -> ir_have r = 1 ->
     ir_bits (pullr c r) < need (code_at s p (index (ir_hold (pullr c r)))) ->
     DECODE_k 8 p index need (mkW s c r) = ALeave (mkW s c (pullr c r)) }.

Lemma dlvl_of_dchk : forall r, dchk 8 c index need (ctab_size p) (code_at s p) r <> None -> 0 <= ir_have r <= 1 -> 0 <= ir_bits r -> dlvl r.
Proof.
  intros r HD Hh Hb.
  destruct (dchk 8 c index need (ctab_size p) (code_at s p) r) as [r'|] eqn:E; [clear HD|contradiction].
  assert (HV1 : ir_have r = 1 -> ir_have (pullr c r) = 0) by (intros E1; unfold pullr; cbn [ir_have]; rewrite E1; reflexivity).
  assert (HB1 : 0 <= ir_bits (pullr c r)) by (unfold pullr; cbn [ir_bits]; apply wrap32_range).
  pose proof (dchk_sound 8 s c p index need r r' E) as SND. cbv zeta in SND.
  destruct SND as (SI & SN & _ & _ & _ & _ & _ & SF & SD).
  destruct (Z.le_gt_cases (need (code_at s p (index (ir_hold r)))) (ir_bits r)) as [HF|HS].
  -
    destruct (dchk_found 8 c index need (ctab_size p) (code_at s p) r r' E HF) as [I0 ->].
    constructor; try lia; try (intros; exfalso; lia).
    intros _. split; [exact (SF HF)| exact E].
  - destruct (dchk_step 8 c index need (ctab_size p) (code_at s p) r r' E HS) as (I0 & N0 & [[H0 ->]|[H1 E7]]).
    + constructor; try lia; try (intros; exfalso; lia).
      intros _ _. exact (proj2 (SD HS)).
    + assert (H1' : ir_have r = 1) by lia.
      destruct (Z.le_gt_cases (need (code_at s p (index (ir_hold (pullr c r))))) (ir_bits (pullr c r))) as [HF1|HS1].
      * destruct (dchk_found 7 c index need (ctab_size p) (code_at s p) (pullr c r) r' E7 HF1) as [I1 ->].
        constructor; try lia; try (intros; exfalso; lia).
        intros _ _ _. split; [exact (SF HF1)| exact E].
      * destruct (dchk_step 7 c index need (ctab_size p) (code_at s p) (pullr c r) r' E7 HS1) as (I1 & N1 & [[H0 ->]|[H1b _]]); [|exfalso; rewrite (HV1 H1') in H1b; apply H1b; reflexivity].
        constructor; try lia; try (intros; exfalso; lia).
        intros _ _ _. exact (proj2 (SD HS1)).
Qed.
End DLvl.

Lemma decode_okb_lvl1 : forall two s c r p n, decode_okb two s c r p n = true ->
  0 <= n <= 15 /\ dchk 8 c (dec_idx1 n) code_bits (ctab_size p) (code_at s p) r <> None.
Proof.
  intros two s c r p n H. unfold decode_okb in H. cbv zeta in H.
  apply andb_prop in H. destruct H as [H H2]. apply andb_prop in H. destruct H as [H0 H1]. apply Z.leb_le in H0, H1.
  split; [lia|]. intros E. rewrite E in H2. discriminate H2.
Qed.
Lemma decode_okb_lvl2 : forall two s c r p n r1, decode_okb two s c r p n = true ->
  dchk 8 c (dec_idx1 n) code_bits (ctab_size p) (code_at s p) r = Some r1 ->
  code_bits (code_at s p (dec_idx1 n (ir_hold r1))) <= ir_bits r1 -> two (code_op (code_at s p (dec_idx1 n (ir_hold r1)))) = true ->
  code_bits (code_at s p (dec_idx1 n (ir_hold r1))) + code_op (code_at s p (dec_idx1 n (ir_hold r1))) <= 31
  /\ dchk 8 c (dec_idx2 (code_at s p (dec_idx1 n (ir_hold r1)))) (dec_need2 (code_at s p (dec_idx1 n (ir_hold r1)))) (ctab_size p) (code_at s p) r1 <> None.
Proof.
  intros two s c r p n r1 H E HB HT. unfold decode_okb in H. cbv zeta in H. rewrite E in H.
  apply andb_prop in H. destruct H as [_ H].
  replace (code_bits (code_at s p (dec_idx1 n (ir_hold r1))) <=? ir_bits r1) with true in H by (symmetry; apply Z.leb_le; exact HB).
  rewrite HT in H. cbn [andb] in H. apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. split; [exact H1|].
  intros E2. rewrite E2 in H2. discriminate H2.
Qed.

Lemma ones_range15 : forall n, 0 <= n <= 15 -> 0 <= Z.ones n < 65536.
Proof.
  intros n H. rewrite Z.ones_equiv. pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia)).
  assert (2 ^ n <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2^15) with 32768 in *. lia.
Qed.
Lemma dec_idx1_land : forall n h, 0 <= h -> 0 <= n <= 15 -> Z.land (Z.ones n) h = dec_idx1 n h.
Proof. intros n h Hh Hn. unfold dec_idx1. rewrite BITSv_land by lia. apply Z.land_comm. Qed.
Lemma dec_idx1_range : forall n h, 0 <= h -> 0 <= n <= 15 -> 0 <= dec_idx1 n h < 32768.
Proof.
  intros n h Hh Hn. unfold dec_idx1. rewrite BITSv_mod by lia. pose proof (Z.mod_pos_bound h (2^n) ltac:(apply Z.pow_pos_nonneg; lia)).
  assert (2 ^ n <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2^15) with 32768 in *. lia.
Qed.

Lemma ones_range31 : forall k, 0 <= k <= 31 -> 0 <= Z.ones k < 2147483648.
Proof.
  intros k H. rewrite Z.ones_equiv. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)).
  assert (2 ^ k <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia). change (2^31) with 2147483648 in *. lia.
Qed.
Lemma land_ones_le : forall h k, 0 <= k -> 0 <= Z.land h (Z.ones k) <= Z.ones k.
Proof.
  intros h k Hk. rewrite Z.land_ones by lia. rewrite Z.ones_equiv.
  pose proof (Z.mod_pos_bound h (2^k) ltac:(apply Z.pow_pos_nonneg; lia)). lia.
Qed.
Lemma shiftr_le : forall a k, 0 <= a -> 0 <= k -> 0 <= a ≫ k <= a.
Proof.
  intros a k Ha Hk. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|]. nia.
Qed.
Lemma dec_idx2_clang : forall last h, 0 <= h -> 0 <= code_bits last -> 0 <= code_op last -> code_bits last + code_op last <= 31 ->
  dec_idx2 last h = (Z.land h (Z.ones (code_bits last + code_op last)) ≫ code_bits last) + code_val last.
Proof. intros last h Hh Hb Ho Hk. unfold dec_idx2. rewrite BITSv_land by lia. lia. Qed.
Lemma srlw_small : forall x k, 0 <= x < 2147483648 -> 0 <= k <= 31 -> bv_swrap 32 (bv_wrap 32 x ≫ (k mod 32)) = x ≫ k.
Proof.
  intros x k Hx Hk. rewrite (bv_wrap_small 32 x) by (unfold bv_modulus; cbn; lia). rewrite (Z.mod_small k 32) by lia.
  pose proof (shiftr_le x k ltac:(lia) ltac:(lia)). apply bv_swrap32_id. change (2^31) with 2147483648. lia.
Qed.
Lemma zext32_x4 : forall x, 0 <= x < 4294967296 -> Z.land (x ≪ 32) 18446744073709551615 ≫ 30 = 4 * x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^32) with 4294967296. change (2^64) with 18446744073709551616. change (2^30) with 1073741824. Z.div_mod_to_equations. lia.
Qed.
Definition code_lo (v : Z) : Z := code_op v + 256 * code_bits v.
Definition code_w (v : Z) : Z := code_lo v + 65536 * code_val v.

Lemma code_lo_range : forall v, 0 <= code_lo v < 65536.
Proof.
  intro v. unfold code_lo, code_op, code_bits.
  pose proof (hz_code_op_b v). pose proof (hz_code_bits_b v). unfold code_op, code_bits in *. lia.
Qed.
Lemma code_w_range : forall v, 0 <= code_w v < 4294967296.
Proof.
  intro v. unfold code_w. pose proof (code_lo_range v). pose proof (hz_code_val_b v). unfold code_val in *. lia.
Qed.

Lemma le4_code_lo : forall v, firstn 2 (skipn 0 (le4 (wz v))) = le2 (wz (code_lo v)).
Proof.
  intros v. unfold le4, le2, code_lo, code_op, code_bits. cbn [Z_to_le_bytes firstn skipn]. f_equal.
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
    rewrite !hz_land255. change (2^8) with 256. Z.div_mod_to_equations. lia.
  - f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
    rewrite !hz_land255, ?Z.shiftr_div_pow2 by lia. change (2^8) with 256. Z.div_mod_to_equations. lia.
Qed.

Lemma code_rd_lo : forall m L s p i a, mem_inv usegs m -> icodes m L s -> cp_ofs_ok p -> 0 <= i < ctab_size p ->
  a = wa (cp_addr L p + 4 * i) -> ov_read_bytes usegs m a 2 = Some (le2 (wz (code_lo (code_at s p i)))).
Proof.
  intros m L s p i a MI GC HP Hi ->. rewrite <- le4_code_lo. apply (code_rd m L s p i 0 2); try assumption; [lia| f_equal; cbn; lia].
Qed.

Lemma code_w_op : forall v, Z.land (code_w v) 255 = code_op v.
Proof.
  intro v. rewrite hz_land255. unfold code_w, code_lo. pose proof (hz_code_op_b v). unfold code_op in *. lia.
Qed.
Lemma code_w_val : forall v, code_w v ≫ 16 = code_val v.
Proof.
  intro v. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. unfold code_w. pose proof (code_lo_range v). lia.
Qed.
Lemma code_w_bits : forall v, Z.land (code_w v ≫ 8) 255 = code_bits v.
Proof.
  intro v. rewrite hz_land255. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  unfold code_w, code_lo. pose proof (hz_code_op_b v). pose proof (hz_code_bits_b v). unfold code_op, code_bits in *. lia.
Qed.

Lemma code_w_g192 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 192 = 0.
Proof.
  intros v Hb. rewrite (hz_land_mod (code_w v ≫ 8) 192 8 ltac:(lia)).
  assert (E : (code_w v ≫ 8) mod 2^8 = code_bits v).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256. unfold code_w, code_lo.
    pose proof (hz_code_op_b v). pose proof (hz_code_bits_b v). unfold code_op, code_bits in *. lia. }
  rewrite E. apply hz_mask192. pose proof (hz_code_bits_b v). unfold code_bits in *. lia.
Qed.
Lemma code_w_g31 : forall v, code_bits v < 32 -> Z.land (code_w v ≫ 8) 31 = code_bits v.
Proof.
  intros v Hb. rewrite hz_land31. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  unfold code_w, code_lo. pose proof (hz_code_op_b v). pose proof (hz_code_bits_b v). unfold code_op, code_bits in *. lia.
Qed.
Lemma code_w_g63 : forall v, code_bits v < 64 -> Z.land (code_w v ≫ 8) 63 = code_bits v.
Proof.
  intros v Hb. rewrite hz_land63. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  unfold code_w, code_lo. pose proof (hz_code_op_b v). pose proof (hz_code_bits_b v). unfold code_op, code_bits in *. lia.
Qed.

Lemma code_w_ge000 : forall v, code_bits v < 32 -> Z.land (code_w v) 57344 = 0.
Proof.
  intros v Hb. rewrite (hz_land_mod (code_w v) 57344 16 ltac:(lia)). apply hz_mask_hi.
  unfold code_w, code_lo. pose proof (hz_code_op_b v). pose proof (hz_code_bits_b v).
  unfold code_op, code_bits, code_val in *. lia.
Qed.

Lemma cp_addr_rng : forall L p i, cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 < il_As L ->
  0 < cp_addr L p /\ cp_addr L p + 4 * i + 4 <= Z.max (il_As L + 7160) 77824.
Proof.
  intros L p i HP Hi HA. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok] in *; unfold Z_LENFIX, Z_DISTFIX in *.
  - pose proof (Z.le_max_l (il_As L + 7160) 77824). split; lia.
  - pose proof (Z.le_max_r (il_As L + 7160) 77824). split; lia.
  - pose proof (Z.le_max_r (il_As L + 7160) 77824). split; lia.
Qed.

Lemma code_w_or_step : forall v,
  Z.lor (Z.land (Z.land (code_val v) 18446744073709551615 ≪ 16) 18446744073709551615) (Z.land (code_lo v) 18446744073709551615) = code_w v.
Proof.
  intro v. pose proof (code_lo_range v). pose proof (hz_code_val_b v). unfold code_val in *.
  assert (A : Z.land (Z.land (Z.shiftr v 16) 65535) 18446744073709551615 = Z.land (Z.shiftr v 16) 65535) by (apply land_ones64; lia).
  rewrite A.
  assert (B : Z.land ((Z.land (Z.shiftr v 16) 65535) ≪ 16) 18446744073709551615 = (Z.land (Z.shiftr v 16) 65535) ≪ 16).
  { apply land_ones64. rewrite Z.shiftl_mul_pow2 by lia. change (2^64) with 18446744073709551616. pose proof (hz_code_val_b v). unfold code_val in *. split; [nia | nia]. }
  rewrite B.
  assert (C : Z.land (code_lo v) 18446744073709551615 = code_lo v) by (apply land_ones64; lia).
  rewrite C.
  assert (D : Z.land ((Z.land (Z.shiftr v 16) 65535) ≪ 16) (code_lo v) = 0) by (apply hz_disj16; [pose proof (hz_code_val_b v); unfold code_val in *; lia | lia]).
  pose proof (Z.add_lor_land ((Z.land (Z.shiftr v 16) 65535) ≪ 16) (code_lo v)) as HLx. rewrite D in HLx.
  rewrite Z.add_0_r in HLx. rewrite HLx. rewrite Z.shiftl_mul_pow2 by lia. unfold code_w, code_val. change (2^16) with 65536. lia.
Qed.

Lemma ddrop_facts' : forall r n, 0 <= n <= ir_bits r -> ir_bits r <= 63 -> 0 <= ir_hold r < 2^64 ->
  ir_in (ddrop r n) = ir_in r /\ ir_out (ddrop r n) = ir_out r /\ ir_ret (ddrop r n) = ir_ret r /\ ir_put (ddrop r n) = ir_put r
  /\ ir_left (ddrop r n) = ir_left r /\ ir_bits (ddrop r n) = ir_bits r - n /\ 0 <= ir_hold (ddrop r n) < 2^64
  /\ ir_have (ddrop r n) = ir_have r /\ ir_next (ddrop r n) = ir_next r.
Proof.
  intros r n Hn Hb Hh.
  assert (Hw : wrap32 (ir_bits r - n) = ir_bits r - n).
  { unfold wrap32. change 4294967295 with (2^32 - 1). rewrite land_ones_mod by lia. apply Z.mod_small. lia. }
  assert (Hs := shiftr_le (ir_hold r) n ltac:(lia) ltac:(lia)).
  unfold ddrop, irset_bits, irset_hold. cbn [ir_in ir_out ir_ret ir_put ir_left ir_bits ir_hold ir_have ir_next].
  rewrite Hw. repeat split; try reflexivity; try lia.
Qed.

Lemma shl32_shr29 : forall h, 0 <= h < 4294967296 -> Z.land (h ≪ 32) 18446744073709551615 ≫ 29 = 8 * h.
Proof.
  intros h H. rewrite hz_land64. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2^32) with 4294967296. change (2^29) with 536870912. change (2^64) with 18446744073709551616.
  assert (E : (h * 4294967296) mod 18446744073709551616 = h * 4294967296) by (apply Z.mod_small; lia).
  rewrite E. lia.
Qed.

Lemma code_w_land15 : forall v, Z.land (code_w v) 15 = Z.land (code_op v) 15.
Proof.
  intro v. rewrite !hz_land15. unfold code_w, code_lo. lia.
Qed.
Lemma land15_small : forall b, 0 <= b < 16 -> Z.land b 15 = b.
Proof. intros b H. rewrite hz_land15. apply Z.mod_small. change 16 with (2^4). lia. Qed.

Lemma addw_land64 : forall a b, - 2^31 <= a + b < 2^31 -> bv_swrap 32 (Z.land a 18446744073709551615 + b) = a + b.
Proof.
  intros a b H. rewrite hz_land64.
  assert (E : (a mod 18446744073709551616 + b - (a + b)) mod 4294967296 = 0) by lia.
  rewrite (bv_swrap32_eqm _ _ E). apply bv_swrap32_id. lia.
Qed.
Lemma subw_land64 : forall a b, - 2^31 <= a - b < 2^31 -> bv_swrap 32 (a - Z.land b 18446744073709551615) = a - b.
Proof.
  intros a b H. rewrite hz_land64.
  assert (E : (a - b mod 18446744073709551616 - (a - b)) mod 4294967296 = 0) by lia.
  rewrite (bv_swrap32_eqm _ _ E). apply bv_swrap32_id. lia.
Qed.
