
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_lmatch_model Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz LmatchModel FillWinModel RefDeflFastM RefDeflFast6.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
(* kr_t_Z_lmatch: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_LONGEST_MATCH : Z := (symaddr Symbols.Ubsan.s_longest_match).
Definition LM_LOOP : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x12c)%Z).
Definition LM_INNER : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x1b4)%Z).
Definition LM_MIS : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x2ac)%Z).
Definition LM_NEXT : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x318)%Z).
Definition LM_EXIT : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x354)%Z).
Definition LM_RET : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x35c)%Z).
Definition LM_EXIT2 : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x39c)%Z).


Lemma sg_tb63 : forall m, 0 <= m -> Z.testbit (2^63) m = (m =? 63).
Proof.
  intros m Hm.
  change (2^63) with (Z.shiftl 1 63).
  destruct (Z.lt_ge_cases m 63).
  - rewrite Z.shiftl_spec_low by lia.
    symmetry. apply Z.eqb_neq. lia.
  - rewrite Z.shiftl_spec_high by lia.
    replace (m - 63) with (m - 63) by lia.
    destruct (Z.eq_dec m 63) as [->|Hne].
    + replace (63 - 63) with 0 by lia. reflexivity.
    + rewrite (proj2 (Z.eqb_neq _ _) Hne).
      assert (exists j, m - 63 = Z.succ j) as [j Hj] by (exists (m-64); lia).
      rewrite Hj. replace 1 with (2*0+1) by reflexivity.
      rewrite Z.testbit_odd_succ by lia. rewrite Z.testbit_0_l. reflexivity.
Qed.
Lemma sg_hi : forall k', 0 <= k' < 2^63 -> forall n, 63 <= n -> Z.testbit k' n = false.
Proof.
  intros k' H n Hn.
  rewrite <- (Z.mod_small k' (2^63)) by lia.
  rewrite Z.testbit_mod_pow2 by lia.
  assert (H2 : (n <? 63) = false) by (apply Z.ltb_ge; lia).
  rewrite H2. reflexivity.
Qed.
Lemma sg_lx : forall k', 0 <= k' < 2^63 -> Z.lxor k' 9223372036854775808 = k' + 9223372036854775808.
Proof.
  intros k' H.
  change 9223372036854775808 with (2^63).
  assert (Hl : Z.land k' (2^63) = 0).
  { apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, sg_tb63 by lia.
    destruct (Z.lt_ge_cases n 63) as [Lt|Ge].
    - assert (Hf : (n =? 63) = false) by (apply Z.eqb_neq; lia).
      rewrite Hf, andb_false_r. rewrite Z.testbit_0_l. reflexivity.
    - rewrite sg_hi by lia. rewrite Z.testbit_0_l. reflexivity. }
  pose proof (Z.add_lxor_2land k' (2^63)) as E.
  rewrite Hl in E. lia.
Qed.
Lemma sgn_add_guard : forall k k' p c, 0 <= k -> 0 <= p -> 0 <= k' < 2 ^ 63 -> c - 9223372036854775808 <= k' ->
  Z.lxor (Z.lxor (Z.b2z (k + p <? p)) (Z.b2z (Z.lxor k' 9223372036854775808 <? c))) 1 = 1.
Proof.
  intros k k' p c Hk Hp Hk' Hc.
  rewrite sg_lx by assumption.
  assert (A : (k + p <? p) = false) by (apply Z.ltb_ge; lia).
  assert (B : (k' + 9223372036854775808 <? c) = false) by (apply Z.ltb_ge; change 9223372036854775808 with (2^63) in *; lia).
  rewrite A, B. reflexivity.
Qed.
Lemma sgn_add_guard' : forall k k' p c, 0 <= k -> 0 <= p -> 0 <= k' < 2 ^ 63 -> c - 9223372036854775808 <= k' ->
  Z.lxor (Z.lxor (Z.b2z (p + k <? p)) (Z.b2z (Z.lxor k' 9223372036854775808 <? c))) 1 = 1.
Proof.
  intros k k' p c Hk Hp Hk' Hc.
  rewrite sg_lx by assumption.
  assert (A : (p + k <? p) = false) by (apply Z.ltb_ge; lia).
  assert (B : (k' + 9223372036854775808 <? c) = false) by (apply Z.ltb_ge; change 9223372036854775808 with (2^63) in *; lia).
  rewrite A, B. reflexivity.
Qed.
Ltac gS := first [rewrite sgn_add_guard by lia | rewrite sgn_add_guard' by lia]; gF.



Definition lm_post_gen (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (res lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ DST m' L dF.

Definition LM_TRAP : Z := (symaddr (Symbols.Ubsan.s_longest_match + 0x3a8)%Z).

Lemma ltu_nowrap : forall a k, 0 <= a -> 0 <= k -> a + k < 2^64 -> bv_ltu (Z_to_bv 64 (a + k)) (Z_to_bv 64 a) = false.
Proof.
  intros a k Ha Hk H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.

Lemma xor_m1 : forall B b, 0 <= b <= 258 -> 0 <= B < 2^62 ->
  Z.lxor (Z.lxor (Z.b2z (B + (b + -1) <? B)) (Z.b2z (Z.lxor ((b + -1) mod 18446744073709551616) 9223372036854775808 <? 9223372036854775808))) 1 = 1.
Proof.
  intros B b Hb HB. destruct (Z.eq_dec b 0) as [E|E].
  - subst. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
  - rewrite (Z.mod_small (b + -1) 18446744073709551616) by lia.
    apply xor_guard_idx; lia.
Qed.

Section LM.
Variables (L : dlay) (d : deflate_state) (lo : Z).
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis Hwb : forall i, 0 <= i < 65536 -> 0 <= arr_get (ds_window d) i < 256.
Hypothesis Hpb : forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev d) i < 65536.
Hypothesis Hss : 0 <= ds_strstart d /\ ds_strstart d + 258 < 65536.
Hypothesis Hla : 0 <= ds_lookahead d < 2^31.
Hypothesis HREST : forall m' ms, munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m' -> wmono usegs me m' ->
  dsA m' L (set_match_start d ms) -> DST m' L (set_match_start d ms).
Hypothesis LOsp : lo <= bv_unsigned sp + -112.
Hypothesis Bs : dl_As L + 5968 <= lo.
Hypothesis Rs : 0 < dl_As L.
Hypothesis RSP : 0 <= bv_unsigned sp < 2^64.

Definition lm_frame (j8 : list byte) : list cell :=
  [CB 8 j8; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].







Lemma lm_exit : forall (msF bF : Z) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ra' t0 t1 t2 a1 a3 a4 a6 a7 t3 t4 t5 t6 : word) (m : mem)
    (j8 h1 h2 h3 h4 h5 : list byte),
  rw_cells usegs m (dl_As L) (dsA_cells L (set_match_start d msF) h1 h2 h3 h4 h5) ->
  rw_cells usegs m (bv_unsigned sp + -112) (lm_frame j8) ->
  stk usegs m lo (bv_unsigned sp + -112) ->
  munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m -> wmono usegs me m -> mem_inv usegs m ->
  0 <= bF <= 258 ->
  evt usegs (lm_post_gen ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (set_match_start d msF) (if bF <=? ds_lookahead d then bF else ds_lookahead d) lo me)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 x0 x1 (wz (dl_As L)) a1 (wz bF) a3 a4 (wz (ds_lookahead d)) a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz LM_EXIT) fc None m (seg_rom usegs)).
Proof using RSP LOsp HREST Hla Hss.
  intros until h5. intros GA FR STK MU WM MI HB.
  unfold dsA_cells, lm_frame in *.
  eapply (evt_cut usegs (fun ms' => ms' = _)).
  { zs. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (wz bF) with (wz (if bF <=? ds_lookahead d then bF else ds_lookahead d))
        by (f_equal; destruct (Z.leb_spec bF (ds_lookahead d)); lia).
      apply evt_done. reflexivity.
    - zs. apply evt_done. repeat f_equal. destruct (Z.leb_spec bF (ds_lookahead d)); lia. }
  intros ms' ->.
  do 16 zs.
  release_frame FR STK (bv_unsigned sp).
  apply evt_done. unfold lm_post_gen. do 14 eexists. exists m.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  apply HREST; [exact MU| exact WM|]. exists h1, h2, h3, h4, h5. exact GA.
Qed.

Variables (nice limit : Z).
Definition lmR (x1 x11 x12 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned sp + -112)) gp tp (wz (dl_Aw L + ds_strstart d + 258)) (wz (ds_w_mask d)) (wz (dl_Ap L)) (wz 1) (wz 250)
      (wz (dl_As L)) x11 x12 (wz (dl_Aw L)) (wz (dl_Aw L + ds_strstart d)) (wz (ds_lookahead d)) (wz nice) (wz limit)
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 (wz (18446744073709551615 - dl_Aw L)) (wz 18446744073709551615) (wz 18446744073709551613).

Hypothesis RAw : 0 < dl_Aw L /\ dl_Aw L + 65536 < 2^62.

Ltac lm_cmp Gwin i cur k :=
  pose proof (Hwb (ds_strstart d + i + k) ltac:(lia)); pose proof (Hwb (cur + i + k) ltac:(lia));
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (cur + i + k) ltac:(assumption);
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + i + k) ltac:(assumption).

Ltac lm_mis HM cur ptr :=
  replace (wz ptr) with (wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur)) by (f_equal; lia);
  apply HM.



Ltac lm_cmp2 Gwin i cur k :=
  pose proof (Hwb (ds_strstart d + i + k) ltac:(lia)); pose proof (Hwb (cur + i + k) ltac:(lia));
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (cur + i + k) ltac:(assumption);
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + i + k) ltac:(assumption).

Ltac lm_cmp3 Gwin i cur k :=
  pose proof (Hwb (ds_strstart d + i + k) ltac:(lia)); pose proof (Hwb (cur + i + k) ltac:(lia));
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + i + k) ltac:(assumption);
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (cur + i + k) ltac:(assumption).

Lemma lm_inner : forall (Q : machine_state -> Prop) (cur best : Z) (x1 x18 x19 x20 x23 x24 x25 x26 x27 x28 : word) (m : mem),
  u8arr usegs m (dl_Aw L) (av8 (ds_window d) 65536) -> 0 <= cur < ds_strstart d -> 0 <= best <= 258 ->
  (forall (y1 y18 y21 y22 y23 y24 y25 y27 p : word), p = wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur) ->
     evt usegs Q (MS (lmR y1 (wz cur) (wz best) y18 x19 x20 y21 y22 y23 y24 y25 p y27 x28) F (wz LM_MIS) fc None m (seg_rom usegs))) ->
  forall (n : nat) (i : Z), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  lm_cmp_loop (S n) (ds_window d) (ds_strstart d + 2 + i) (cur + 2 + i) (ds_strstart d + 258) = lm_len (ds_window d) (ds_strstart d) cur + ds_strstart d ->
  evt usegs Q (MS (lmR x1 (wz cur) (wz best) x18 x19 x20 (wz (dl_Aw L + cur)) (wz i) x23 x24 x25 x26 x27 x28) F (wz LM_INNER) fc None m (seg_rom usegs)).
Proof using RAw RSP Hla Hss Hwb.
  intros Q cur best x1 x18 x19 x20 x23 x24 x25 x26 x27 x28 m Gwin Hcur Hbest HM.
  intros n. revert x1 x18 x23 x24 x25 x26 x27.
  induction n as [|n IH]; intros x1 x18 x23 x24 x25 x26 x27 i Hn Hi RES; [lia|].
  pose proof (lm_len_bound (ds_window d) (ds_strstart d) cur) as LB.
  unfold lmR in *.
  do 8 (ustep LM_TRAP).
  lm_cmp2 Gwin i cur 3. zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 3).
    { rewrite (cmp_round_mis _ _ _ _ _ 1%nat) in RES; [change (Z.of_nat 1) with 1 in RES; lia| lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
      change (Z.of_nat 1) with 1. replace (ds_strstart d + 2 + i + 1) with (ds_strstart d + i + 3) by lia. replace (cur + 2 + i + 1) with (cur + i + 3) by lia. exact K3. }
    eapply HM. rewrite LEN. f_equal. lia. }
  assert (E3 : arr_get (ds_window d) (ds_strstart d + 2 + i + 1) = arr_get (ds_window d) (cur + 2 + i + 1))
    by (replace (ds_strstart d + 2 + i + 1) with (ds_strstart d + i + 3) by lia; replace (cur + 2 + i + 1) with (cur + i + 3) by lia; exact K3).
  do 2 (ustep LM_TRAP). do 2 zs.
  lm_cmp2 Gwin i cur 4. zs. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 4).
    { rewrite (cmp_round_mis _ _ _ _ _ 2%nat) in RES; [change (Z.of_nat 2) with 2 in RES; lia| lia| change (Z.of_nat 2) with 2; intros t Ht; assert (C : t = 1) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 2) with 2. replace (ds_strstart d + 2 + i + 2) with (ds_strstart d + i + 4) by lia. replace (cur + 2 + i + 2) with (cur + i + 4) by lia. exact K4. }
    eapply HM. rewrite LEN. f_equal. lia. }
  assert (E4 : arr_get (ds_window d) (ds_strstart d + 2 + i + 2) = arr_get (ds_window d) (cur + 2 + i + 2))
    by (replace (ds_strstart d + 2 + i + 2) with (ds_strstart d + i + 4) by lia; replace (cur + 2 + i + 2) with (cur + i + 4) by lia; exact K4).
  do 2 (ustep LM_TRAP). do 2 zs.
  lm_cmp2 Gwin i cur 5. zs. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 5).
    { rewrite (cmp_round_mis _ _ _ _ _ 3%nat) in RES; [change (Z.of_nat 3) with 3 in RES; lia| lia| change (Z.of_nat 3) with 3; intros t Ht; assert (C : t = 1 \/ t = 2) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 3) with 3. replace (ds_strstart d + 2 + i + 3) with (ds_strstart d + i + 5) by lia. replace (cur + 2 + i + 3) with (cur + i + 5) by lia. exact K5. }
    eapply HM. rewrite LEN. f_equal. lia. }
  assert (E5 : arr_get (ds_window d) (ds_strstart d + 2 + i + 3) = arr_get (ds_window d) (cur + 2 + i + 3))
    by (replace (ds_strstart d + 2 + i + 3) with (ds_strstart d + i + 5) by lia; replace (cur + 2 + i + 3) with (cur + i + 5) by lia; exact K5).
  do 2 (ustep LM_TRAP). do 2 zs.
  lm_cmp2 Gwin i cur 6. zs. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 6).
    { rewrite (cmp_round_mis _ _ _ _ _ 4%nat) in RES; [change (Z.of_nat 4) with 4 in RES; lia| lia| change (Z.of_nat 4) with 4; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 4) with 4. replace (ds_strstart d + 2 + i + 4) with (ds_strstart d + i + 6) by lia. replace (cur + 2 + i + 4) with (cur + i + 6) by lia. exact K6. }
    eapply HM. rewrite LEN. f_equal. lia. }
  assert (E6 : arr_get (ds_window d) (ds_strstart d + 2 + i + 4) = arr_get (ds_window d) (cur + 2 + i + 4))
    by (replace (ds_strstart d + 2 + i + 4) with (ds_strstart d + i + 6) by lia; replace (cur + 2 + i + 4) with (cur + i + 6) by lia; exact K6).
  do 2 (ustep LM_TRAP). do 2 zs.
  lm_cmp2 Gwin i cur 7. zs. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 7).
    { rewrite (cmp_round_mis _ _ _ _ _ 5%nat) in RES; [change (Z.of_nat 5) with 5 in RES; lia| lia| change (Z.of_nat 5) with 5; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 5) with 5. replace (ds_strstart d + 2 + i + 5) with (ds_strstart d + i + 7) by lia. replace (cur + 2 + i + 5) with (cur + i + 7) by lia. exact K7. }
    eapply HM. rewrite LEN. f_equal. lia. }
  assert (E7 : arr_get (ds_window d) (ds_strstart d + 2 + i + 5) = arr_get (ds_window d) (cur + 2 + i + 5))
    by (replace (ds_strstart d + 2 + i + 5) with (ds_strstart d + i + 7) by lia; replace (cur + 2 + i + 5) with (cur + i + 7) by lia; exact K7).
  do 2 (ustep LM_TRAP). do 2 zs.
  lm_cmp2 Gwin i cur 8. zs. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 8).
    { rewrite (cmp_round_mis _ _ _ _ _ 6%nat) in RES; [change (Z.of_nat 6) with 6 in RES; lia| lia| change (Z.of_nat 6) with 6; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 6) with 6. replace (ds_strstart d + 2 + i + 6) with (ds_strstart d + i + 8) by lia. replace (cur + 2 + i + 6) with (cur + i + 8) by lia. exact K8. }
    eapply HM. rewrite LEN. f_equal. lia. }
  assert (E8 : arr_get (ds_window d) (ds_strstart d + 2 + i + 6) = arr_get (ds_window d) (cur + 2 + i + 6))
    by (replace (ds_strstart d + 2 + i + 6) with (ds_strstart d + i + 8) by lia; replace (cur + 2 + i + 6) with (cur + i + 8) by lia; exact K8).
  do 2 (ustep LM_TRAP). do 2 zs.
  lm_cmp2 Gwin i cur 9. zs. if_cases K9; zify_cond K9; rewrite ?unsigned_lit in K9 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 9).
    { rewrite (cmp_round_mis _ _ _ _ _ 7%nat) in RES; [change (Z.of_nat 7) with 7 in RES; lia| lia| change (Z.of_nat 7) with 7; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 7) with 7. replace (ds_strstart d + 2 + i + 7) with (ds_strstart d + i + 9) by lia. replace (cur + 2 + i + 7) with (cur + i + 9) by lia. exact K9. }
    eapply HM. rewrite LEN. f_equal. lia. }
  assert (E9 : arr_get (ds_window d) (ds_strstart d + 2 + i + 7) = arr_get (ds_window d) (cur + 2 + i + 7))
    by (replace (ds_strstart d + 2 + i + 7) with (ds_strstart d + i + 9) by lia; replace (cur + 2 + i + 7) with (cur + i + 9) by lia; exact K9).
  do 2 (ustep LM_TRAP).
  lm_cmp3 Gwin i cur 10. do 2 zs. if_cases K10; zify_cond K10; rewrite ?unsigned_lit in K10 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 10).
    { rewrite (cmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 8) with 8. replace (ds_strstart d + 2 + i + 8) with (ds_strstart d + i + 10) by lia. replace (cur + 2 + i + 8) with (cur + i + 10) by lia. exact K10. }
    do 2 zs. eapply HM. rewrite LEN. f_equal. lia. }
  assert (E10 : arr_get (ds_window d) (ds_strstart d + 2 + i + 8) = arr_get (ds_window d) (cur + 2 + i + 8))
    by (replace (ds_strstart d + 2 + i + 8) with (ds_strstart d + i + 10) by lia; replace (cur + 2 + i + 8) with (cur + i + 10) by lia; exact K10).
  rewrite cmp_round_all in RES
    by (intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7 \/ t = 8) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption).
  zs. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  - replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    eapply (IH _ _ _ _ _ _ _ (i + 8)); [lia| lia| exact RES].
  - replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 10) by lia.
    do 2 zs. eapply HM. rewrite LEN. f_equal. lia.
Qed.

Hypothesis Hnice : 0 <= nice <= 258.
Hypothesis Hlimit : 0 <= limit < 65536.
Hypothesis Hwm : ds_w_mask d = 32767.
Hypothesis LAY : dlay_ok L.
Hypothesis LW : Z.of_nat (length (av8 (ds_window d) 65536)) = 65536.
Hypothesis L16 : Z.of_nat (length (u16s (av16 (ds_prev d) 32768))) = 2 * 32768.
Hypothesis RAp : 0 < dl_Ap L /\ dl_Ap L + 65536 < 2^62 /\ dl_Ap L mod 16 = 0.



Lemma lm_exit2 : forall (msF bF : Z) (x0 x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 ra' t0 t1 t2 a1 a2 a3 a4 a6 a7 t3 t4 t5 t6 : word) (m : mem)
    (j8 h1 h2 h3 h4 h5 : list byte),
  rw_cells usegs m (dl_As L) (dsA_cells L (set_match_start d msF) h1 h2 h3 h4 h5) ->
  rw_cells usegs m (bv_unsigned sp + -112) (lm_frame j8) ->
  stk usegs m lo (bv_unsigned sp + -112) ->
  munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m -> wmono usegs me m -> mem_inv usegs m ->
  0 <= bF <= 258 ->
  evt usegs (lm_post_gen ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (set_match_start d msF) (if bF <=? ds_lookahead d then bF else ds_lookahead d) lo me)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 x0 x1 (wz (dl_As L)) a1 a2 a3 a4 (wz (ds_lookahead d)) a6 a7 x2 x3 x4 (wz bF) x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz LM_EXIT2) fc None m (seg_rom usegs)).
Proof using F HREST Hla Hlimit Hss L LOsp RAp RSP d fc gp limit lo me ra s0 s1 s10 s11 s2 s3 s4 s5 s6 s7 s8 s9 sp tp.
  intros until h5. intros GA FR STK MU WM MI HB.
  unfold dsA_cells, lm_frame in *.
  zs. zs. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - zs. do 16 zs.
    replace (wz (ds_lookahead d)) with (wz (if bF <=? ds_lookahead d then bF else ds_lookahead d))
      by (f_equal; destruct (Z.leb_spec bF (ds_lookahead d)); lia).
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold lm_post_gen. do 14 eexists. exists m.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
    apply HREST; [exact MU| exact WM|]. exists h1, h2, h3, h4, h5. exact GA.
  - zs. do 16 zs.
    replace (wz bF) with (wz (if bF <=? ds_lookahead d then bF else ds_lookahead d))
      by (f_equal; destruct (Z.leb_spec bF (ds_lookahead d)); lia).
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold lm_post_gen. do 14 eexists. exists m.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
    apply HREST; [exact MU| exact WM|]. exists h1, h2, h3, h4, h5. exact GA.
Qed.


Notation Kloop := (fun s' c ch b e1 e => longest_match_loop _ s' c ch b nice limit e1 e).

Lemma lm_loop : forall (f : nat) (msk cur chain best se1 se : Z) (x1 v18 v21 v22 v23 v24 v25 v26 v27 : word) (m : mem) (j8 h1 h2 h3 h4 h5 : list byte),
  rw_cells usegs m (dl_As L) (dsA_cells L (set_match_start d msk) h1 h2 h3 h4 h5) ->
  rw_cells usegs m (bv_unsigned sp + -112) (lm_frame j8) ->
  stk usegs m lo (bv_unsigned sp + -112) ->
  munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m -> wmono usegs me m -> mem_inv usegs m ->
  u8arr usegs m (dl_Aw L) (av8 (ds_window d) 65536) -> u8arr usegs m (dl_Ap L) (u16s (av16 (ds_prev d) 32768)) ->
  f = Z.to_nat chain -> 1 <= chain < 2^31 -> 0 <= best <= 258 -> 1 <= cur + best -> 0 <= se1 < 256 -> 0 <= se < 256 ->
  Forall (fun c => 0 <= c < ds_strstart d) (lm_curs f (set_match_start d msk) cur chain best nice limit se1 se) ->
  evt usegs (lm_post_gen ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L
               (fst (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se))
               (if snd (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se) <=? ds_lookahead d
                then snd (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se) else ds_lookahead d) lo me)
    (MS (lmR x1 (wz cur) (wz best) v18 (wz se1) (wz se) v21 v22 v23 v24 v25 v26 v27 (wz chain)) F (wz LM_LOOP) fc None m (seg_rom usegs)).
Proof using RAp L16 LW LAY Hwm Hlimit Hnice RAw RSP Rs Bs LOsp HREST Hla Hss Hpb Hwb.
  induction f as [|f IH]; intros until h5; intros GA FR STK MU WM MI Gwin Gprev Hf Hchain Hbest Hcb Hse1 Hse VIS; [lia|].
  rewrite lm_loop_S. rewrite lm_curs_S in VIS. apply Forall_cons_iff in VIS. destruct VIS as [Hcur VIS].
  remember (lm_tripG (fun s' c ch b e1 e => longest_match_loop f s' c ch b nice limit e1 e) (fun s' b => (s', b))
                     (set_match_start d msk) cur chain best nice limit se1 se) as R eqn:ER.
  unfold lm_tripG in ER, VIS. cbv zeta in ER, VIS.
  change (ds_window (set_match_start d msk)) with (ds_window d) in *. change (ds_strstart (set_match_start d msk)) with (ds_strstart d) in *.
  change (ds_prev (set_match_start d msk)) with (ds_prev d) in *. change (ds_w_mask (set_match_start d msk)) with (ds_w_mask d) in *.
  change (set_match_start (set_match_start d msk) cur) with (set_match_start d cur) in *.
  assert (HNEXT : forall (msk' best' se1' se' : Z) (x1' w18 w21 w22 w23 w24 w25 w26 w27 : word) (m' : mem) (k1 k2 k3 k4 k5 : list byte),
    rw_cells usegs m' (dl_As L) (dsA_cells L (set_match_start d msk') k1 k2 k3 k4 k5) ->
    rw_cells usegs m' (bv_unsigned sp + -112) (lm_frame j8) ->
    stk usegs m' lo (bv_unsigned sp + -112) ->
    munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m' -> wmono usegs me m' -> mem_inv usegs m' ->
    u8arr usegs m' (dl_Aw L) (av8 (ds_window d) 65536) -> u8arr usegs m' (dl_Ap L) (u16s (av16 (ds_prev d) 32768)) ->
    0 <= best' <= 258 -> 0 <= se1' < 256 -> 0 <= se' < 256 ->
    R = lm_restG (fun s' c ch b e1 e => longest_match_loop f s' c ch b nice limit e1 e) (fun s' b => (s', b))
                 (ds_prev d) (ds_w_mask d) limit (set_match_start d msk') cur chain best' se1' se' ->
    Forall (fun c => 0 <= c < ds_strstart d)
      (lm_restG (fun s' c ch b e1 e => lm_curs f s' c ch b nice limit e1 e) (fun _ _ => []) (ds_prev d) (ds_w_mask d) limit (set_match_start d msk') cur chain best' se1' se') ->
    evt usegs (lm_post_gen ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmR x1' (wz cur) (wz best') w18 (wz se1') (wz se') w21 w22 w23 w24 w25 w26 w27 (wz chain)) F (wz LM_NEXT) fc None m' (seg_rom usegs))).
  { intros until k5. intros GA' FR' STK' MU' WM' MI' Gwin' Gprev' Hb' He1' He' ER' VIS'.
    unfold lmR.
    assert (RL : 0 <= Z.land cur (ds_w_mask d) < 32768).
    { rewrite Hwm. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
    pose proof (Hpb (Z.land cur (ds_w_mask d)) RL) as RPV.
    assert (RWM : 0 <= ds_w_mask d < 2^31) by (rewrite Hwm; lia).
    do 3 zs. zs.
    rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    rewrite ltu_nowrap by lia. cbv iota.
    do 7 (ustep LM_TRAP).
    ld16 Gprev' (ds_prev d) 32768 (dl_Ap L) (Z.land cur (ds_w_mask d)) ltac:(assumption).
    unfold lm_restG in ER', VIS'. cbv zeta in ER', VIS'.
    zs. if_cases KX; zify_cond KX; rewrite ?unsigned_lit in KX by lia.
    -
      replace (limit <? arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) with false in ER' by (symmetry; apply Z.ltb_ge; lia).
      rewrite ER'. cbn [fst snd].
      eapply lm_exit; [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| lia].
    - replace (limit <? arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) with true in ER', VIS' by (symmetry; apply Z.ltb_lt; lia).
      rewrite wrap32_id in ER', VIS' by lia.
      do 2 zs. if_cases KC; zify_cond KC; rewrite ?unsigned_lit in KC by lia.
      +
        replace (chain - 1 =? 0) with false in ER', VIS' by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in ER', VIS'.
        rewrite ER'. replace (wz (chain + -1)) with (wz (chain - 1)) by (f_equal; lia).
        eapply (IH msk' (arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) (chain - 1) best' se1' se'); [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| exact Gwin'| exact Gprev'| lia| lia| lia| lia| lia| lia| exact VIS'].
      + replace (chain - 1 =? 0) with true in ER' by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in ER'.
        rewrite ER'. cbn [fst snd].
        eapply lm_exit; [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| lia]. }
  assert (LB := lm_len_bound (ds_window d) (ds_strstart d) cur).
  assert (HUPD : forall (x1' w18 w21 w22 w23 w24 w25 w27 : word), lm_early (ds_window d) (ds_strstart d) cur best se1 se = false ->
    forall p, p = wz (dl_Aw L + ds_strstart d + lm_len (ds_window d) (ds_strstart d) cur) ->
    evt usegs (lm_post_gen ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmR x1' (wz cur) (wz best) w18 (wz se1) (wz se) w21 w22 w23 w24 w25 p w27 (wz chain)) F (wz LM_MIS) fc None m (seg_rom usegs))).
  { intros x1' w18 w21 w22 w23 w24 w25 w27 HE p Hp. subst p. unfold lmR. unfold dsA_cells in GA.
    rewrite HE in ER, VIS.
    do 4 zs.
    do 2 (ustep LM_TRAP). zs. if_cases KG; zify_cond KG; rewrite ?signed_wz in KG by lia.
    - replace (best <? lm_len (ds_window d) (ds_strstart d) cur) with false in ER, VIS by (symmetry; apply Z.ltb_ge; lia).
      eapply (HNEXT msk best se1 se); [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS].
    - replace (best <? lm_len (ds_window d) (ds_strstart d) cur) with true in ER, VIS by (symmetry; apply Z.ltb_lt; lia).
      remember (lm_len (ds_window d) (ds_strstart d) cur) as len eqn:Elen.
      zs. zs. if_cases KN; zify_cond KN; rewrite ?signed_wz in KN by lia.
      + replace (nice <=? len) with true in ER by (symmetry; apply Z.leb_le; lia).
        rewrite ER. cbn [fst snd].
        replace (wz (258 - (dl_Aw L + ds_strstart d + 258 - (dl_Aw L + ds_strstart d + len)))) with (wz len) by (f_equal; lia). eapply (lm_exit2 cur len); [exact GA| exact FR| exact STK| exact MU| exact WM| eassumption| lia].
      + replace (nice <=? len) with false in ER, VIS by (symmetry; apply Z.leb_gt; lia).
        pose proof (Hwb (ds_strstart d + len - 1) ltac:(lia)). pose proof (Hwb (ds_strstart d + len) ltac:(lia)).
        replace (wz (258 - (dl_Aw L + ds_strstart d + 258 - (dl_Aw L + ds_strstart d + len)))) with (wz len) by (f_equal; lia).
        zs. zs.
        zs. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia; try (exfalso; lia).
        do 4 zs. gS.
        zs. zs. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (exfalso; lia).
        do 4 zs. gS.
        ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + len - 1) ltac:(assumption).
        ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + len) ltac:(assumption).
        zs.
        eapply (HNEXT cur len (arr_get (ds_window d) (ds_strstart d + len - 1)) (arr_get (ds_window d) (ds_strstart d + len)));
          [exact GA| exact FR| exact STK| exact MU| exact WM| eassumption| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS]. }
  assert (HREJ : forall (x1' w18 w21 w22 w23 w24 w25 w26 w27 : word), lm_early (ds_window d) (ds_strstart d) cur best se1 se = true ->
    evt usegs (lm_post_gen ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmR x1' (wz cur) (wz best) w18 (wz se1) (wz se) w21 w22 w23 w24 w25 w26 w27 (wz chain)) F (wz LM_NEXT) fc None m (seg_rom usegs))).
  { intros x1' w18 w21 w22 w23 w24 w25 w26 w27 HE. rewrite HE in ER, VIS.
    eapply (HNEXT msk best se1 se); [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS]. }
  clear HNEXT ER VIS IH.
  pose proof (Hwb (cur + best) ltac:(lia)). pose proof (Hwb (cur + best - 1) ltac:(lia)).
  pose proof (Hwb (ds_strstart d) ltac:(lia)). pose proof (Hwb cur ltac:(lia)).
  pose proof (Hwb (ds_strstart d + 1) ltac:(lia)). pose proof (Hwb (cur + 1) ltac:(lia)).
  unfold lmR. do 9 (ustep LM_TRAP).
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (cur + best) ltac:(assumption).
  zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + best) =? se) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  repeat (ustep LM_TRAP).
  rewrite (xor_m1 (dl_Aw L + cur) best ltac:(lia) ltac:(lia)). replace (bv_eqb (wz 1) (wz 0)) with false by (vm_compute; reflexivity). cbv iota.
  repeat (ustep LM_TRAP).
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (cur + best - 1) ltac:(assumption).
  zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + best - 1) =? se1) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d) ltac:(assumption).
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) cur ltac:(assumption).
  zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) cur =? arr_get (ds_window d) (ds_strstart d)) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }
  do 3 (ustep LM_TRAP).
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + 1) ltac:(assumption).
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (cur + 1) ltac:(assumption).
  zs. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + 1) =? arr_get (ds_window d) (ds_strstart d + 1)) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }
  assert (HE : lm_early (ds_window d) (ds_strstart d) cur best se1 se = false).
  { unfold lm_early. rewrite !(proj2 (Z.eqb_eq _ _)) by lia. reflexivity. }
  do 3 (ustep LM_TRAP).
  eapply (lm_inner _ cur best _ _ _ _ _ _ _ _ _ _ m Gwin ltac:(lia) Hbest) with (n := 32%nat) (i := 0).
  - intros. eapply HUPD; [exact HE| assumption].
  - lia.
  - reflexivity.
  - change (0 + 2) with 2. rewrite !Z.add_0_r. unfold lm_len. lia.
Qed.

End LM.

Lemma lm_curs_hd : forall (P : Z -> Prop) f s c ch b n l e1 e, Forall P (lm_curs f s c ch b n l e1 e) -> P c.
Proof. intros P f s c ch b n l e1 e H. destruct f; cbn [lm_curs] in H; inversion H; assumption. Qed.

Definition lm_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (d : deflate_state) (cur lo : Z) (m : mem) : machine_state -> Prop :=
  lm_post_gen ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst (longest_match d cur)) (snd (longest_match d cur)) lo m.

Lemma longest_match_spec : forall (L : dlay) (d : deflate_state) (cur lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST m L d -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 112 -> dlay_below L lo (bv_unsigned sp) ->
  lm_ok d cur -> ds_w_size d = 32768 ->
  a0 = wz (dl_As L) -> a1 = wz cur ->
  evt usegs (lm_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L d cur lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_LONGEST_MATCH) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ST MI STK LO BEL LMOK WS -> ->. unfold Z_LONGEST_MATCH.
  destruct LMOK as (Hwb & Hpb & Hs0 & Hs258 & Hwm & Hpl & Hnice & Hlook & Hgood & Hmc & Hch & Hcur & Hvis & Hres).
  assert (Hss1 : 1 <= ds_strstart d).
  { pose proof Hvis as Hv. unfold lm_visited in Hv. cbv zeta in Hv.
    pose proof (lm_curs_hd _ _ _ _ _ _ _ _ _ _ Hv) as H1. cbv beta in H1. lia. }
  rewrite WS in Hwb, Hpb, Hs258, Hwm.
  assert (HREST : forall m' ms, munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] m m' -> wmono usegs m m' ->
            dsA m' L (set_match_start d ms) -> DST m' L (set_match_start d ms)).
  { intros m' ms MUx WMx GAx. pose proof (st_lay _ _ _ _ ST) as LAYx. below_open BEL. lay_open LAYx. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY].
    clear GA. tr_groups MUx WMx.
    constructor; [exact GAx| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY]. }
  open_DST ST. open_A GA. open_win Gwin. open_u16 Gprev. lay_open LAY. below_open BEL.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  assert (RWS : 0 <= ds_w_size d < 2^31) by lia.
  destruct (lo_s L LAY) as (_ & AS16 & _). destruct (lo_p L LAY) as (_ & AP16 & _). destruct (lo_w L LAY) as (_ & AW16 & _).
  zs. carve_frame 112%nat STK. do 13 zs.
  uwalk (symaddr (Symbols.Ubsan.s_longest_match + 0xb0)%Z) LM_TRAP.
  assert (XG : Z.lxor (Z.lxor (Z.b2z (ds_prev_length d + -1 + (dl_Aw L + ds_strstart d) <? dl_Aw L + ds_strstart d))
                 (Z.b2z (Z.lxor ((ds_prev_length d + -1) mod 18446744073709551616) 9223372036854775808 <? 9223372036854775808))) 1 = 1).
  { destruct (Z.eq_dec (ds_prev_length d) 0) as [E|E].
    - rewrite E. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
    - rewrite (Z.mod_small (ds_prev_length d + -1) 18446744073709551616) by lia.
      apply xor_guard_idx; lia. }
  rewrite XG. replace (bv_eqb (wz 1) (wz 0)) with false by (vm_compute; reflexivity). cbv iota.
  uwalk (symaddr (Symbols.Ubsan.s_longest_match + 0xb0)%Z) LM_TRAP.
  do 5 zs. do 6 zs. rewrite limit_mask by lia. do 4 zs.
  replace (Z.lxor (Z.b2z (ds_prev_length d <? ds_good_match d)) 1 ≪ 1) with (if ds_good_match d <=? ds_prev_length d then 2 else 0)
    by (destruct (Z.ltb_spec (ds_prev_length d) (ds_good_match d)); destruct (Z.leb_spec (ds_good_match d) (ds_prev_length d)); try lia; reflexivity).
  zs.
  eapply (evt_cut usegs (fun ms' => ms' = _)).
  { if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (wz (ds_nice_match d)) with (wz (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d))
        by (f_equal; destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
      apply evt_done. reflexivity.
    - zs. apply evt_done. repeat f_equal. destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia. }
  intros ms' ->.
  do 2 zs.
  pose proof (Hwb (ds_strstart d + ds_prev_length d - 1) ltac:(lia)). pose proof (Hwb (ds_strstart d + ds_prev_length d) ltac:(lia)).
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + ds_prev_length d - 1) ltac:(assumption).
  ld8 Gwin (ds_window d) 65536 (dl_Aw L) (ds_strstart d + ds_prev_length d) ltac:(assumption).
  zs.
  set (chain0 := if ds_good_match d <=? ds_prev_length d then ds_max_chain_length d ≫ 2 else ds_max_chain_length d) in *.
  replace (wz (bv_swrap 32 (bv_wrap 32 (ds_max_chain_length d) ≫ ((if ds_good_match d <=? ds_prev_length d then 2 else 0) mod 32)))) with (wz chain0).
  2:{ f_equal. subst chain0. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. change (2 ^ 32) with 4294967296. rewrite (Z.mod_small (ds_max_chain_length d)) by lia.
      assert (SH : 0 <= ds_max_chain_length d ≫ 2 <= ds_max_chain_length d).
      { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]. }
      destruct (ds_good_match d <=? ds_prev_length d).
      - change (2 mod 32) with 2. rewrite bv_swrap32_id by lia. reflexivity.
      - change (0 mod 32) with 0. rewrite Z.shiftr_0_r, bv_swrap32_id by lia. reflexivity. }
  assert (RCH : 1 <= chain0 < 2^31).
  { subst chain0. split; [exact Hch|]. destruct (ds_good_match d <=? ds_prev_length d); [|lia].
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. apply Z.div_lt_upper_bound; lia. }
  assert (VIS0 : Forall (fun c => 0 <= c < ds_strstart d)
            (lm_curs (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d)
               (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d)
               (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0)
               (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)))).
  { rewrite set_ms_self. exact Hvis. }
  assert (EQ : longest_match d cur =
               (let r := longest_match_loop (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d)
                           (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d)
                           (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0)
                           (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)) in
                (fst r, if snd r <=? ds_lookahead d then snd r else ds_lookahead d))).
  { rewrite set_ms_self. unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta. fold chain0.
    replace (ds_w_size d - (258 + 3 + 1)) with (ds_w_size d - 262) by lia.
    match goal with |- context [longest_match_loop ?f ?s ?c ?ch ?b ?n ?l ?e1 ?e] =>
      destruct (longest_match_loop_ms f s c ch b n l e1 e) as [msF EF]; destruct (longest_match_loop f s c ch b n l e1 e) as [sF bF] end.
    cbn [fst snd] in *. subst sF. change (ds_lookahead (set_match_start d msF)) with (ds_lookahead d).
    destruct (bF <=? ds_lookahead d); reflexivity. }
  clearbody chain0.
  unfold lm_post. rewrite EQ. cbv zeta. cbn [fst snd].
  do 9 zs.
  rewrite (zb_lxor_ones (dl_Aw L)) by lia.
  replace (Z.land (Z.b2z (0 <? dl_Aw L + ds_strstart d)) (Z.lxor (Z.b2z (dl_Aw L + ds_strstart d + 258 <? 258)) 1)) with 1
    by (rewrite (proj2 (Z.ltb_lt 0 _)) by lia; rewrite (proj2 (Z.ltb_ge _ 258)) by lia; reflexivity).
  replace (wz (-1)) with (wz 18446744073709551615) by (apply bv_eq; vm_compute; reflexivity).
  replace (wz (-3)) with (wz 18446744073709551613) by (apply bv_eq; vm_compute; reflexivity).
  assert (T1 : ds_w_mask d = 32767) by lia.
  assert (T2 : 0 < dl_Ap L /\ dl_Ap L + 65536 < 2^62 /\ dl_Ap L mod 16 = 0) by lia.
  assert (T3 : 0 < dl_Aw L /\ dl_Aw L + 65536 < 2^62) by lia.
  assert (T4 : 0 <= (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d) <= 258) by (destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
  assert (T5 : 0 <= (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0) < 65536) by (destruct (Z.ltb_spec (ds_w_size d - 262) (ds_strstart d)); lia).
  assert (T6 : 0 <= ds_strstart d /\ ds_strstart d + 258 < 65536) by lia.
  assert (T7 : lo <= bv_unsigned sp + -112) by lia.
  assert (T8 : dl_As L + 5968 <= lo) by lia.
  assert (T9 : 0 < dl_As L) by lia.
  assert (RSPb : 0 <= bv_unsigned sp < 2^64) by (pose proof (bv_unsigned_in_range _ sp) as HH; exact HH).
  eapply (lm_loop L d lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m Hwb Hpb T6 Hlook HREST T7 T8 T9 RSPb
            (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d)
            (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0)
            T3 T4 T5 T1 LAY LW L16 T2
            (Z.to_nat chain0) (ds_match_start d) cur chain0 (ds_prev_length d)
            (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)));
    [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| reflexivity| lia| lia| lia| lia| lia| exact VIS0].
Qed.
