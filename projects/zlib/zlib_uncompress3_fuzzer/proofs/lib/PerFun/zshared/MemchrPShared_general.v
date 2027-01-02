(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: memchr_spec of F_memchr.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 2 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memchr.v (lines 16-333: its
   definitions, tactics and lemmas, memchr_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address
   written out (the image's address range as section variables img_lo and img_hi, with the fact ZIMG that the image lies
   below ASan's low shadow); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after
   its Requires); tlia likewise; Proof using lines that clear unused section variables on 22 section lemmas; closing
   theorem memchr_c_w (the contract over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/MemchrPShared.v,
   SHA-256 a17a107afd8d639612e69154bd81a756b5037db0ed0a21d304aa66d34159bec8; items without data of
   zshared/MemchrPShared.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MemchrPShared_general.v, SHA-256
   60c49fe0e84356634a66973cd91f0a9a662474a741fa740b8df914ff37399951; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from zshared.MemchrPShared
   (MemchrPShared, MemchrPShared_2). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  LiaTuning MachineSteps_MStateAndPropExec StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C78_general.

Module MemchrPShared.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MemAnd3More.Bytes ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Open Scope Z_scope.
Lemma lxor_lt_256 : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]).
    intros a b Ha Hb. pose proof (Z.lxor_nonneg a b) as Hnn. split; [lia|].
    destruct (Z.eq_dec (Z.lxor a b) 0) as [->|Hnz]; [lia|].
    apply (proj2 (Z.log2_lt_pow2 (Z.lxor a b) 8 ltac:(lia))).
    pose proof (Z.log2_lxor a b ltac:(lia) ltac:(lia)) as Hl.
    assert (Z.log2 a < 8). { destruct (Z.eq_dec a 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    assert (Z.log2 b < 8). { destruct (Z.eq_dec b 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia. }
    lia.
  Qed.
Lemma lxor_split : forall x y x' y', 0 <= x < 256 -> 0 <= x' < 256 -> 0 <= y -> 0 <= y' ->
    Z.lxor (x + 256 * y) (x' + 256 * y') = Z.lxor x x' + 256 * Z.lxor y y'.
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]).
    intros x y x' y' Hx Hx' Hy Hy'.
    pose proof (lxor_lt_256 x x' Hx Hx') as Hl.
    apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, !testbit_split by lia.
    destruct (i <? 8); rewrite Z.lxor_spec; reflexivity.
  Qed.
Lemma le_val_nonneg : forall bs, bytes_ok bs -> 0 <= le_val bs.
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]). intros bs H. pose proof (le_val_range bs H). lia. Qed.
Lemma bytes_ok_xor : forall bs c, bytes_ok bs -> 0 <= c < 256 -> bytes_ok (map (fun b => Z.lxor b c) bs).
  Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96;
    @ZRG_d_96; @ZIMG]).
    intros bs c H Hc. unfold bytes_ok in *. rewrite Forall_map. eapply Forall_impl; [|exact H].
    intros b Hb. apply lxor_lt_256; assumption.
  Qed.
Lemma In0_xor : forall bs c, In 0 (map (fun b => Z.lxor b c) bs) <-> In c bs.
  Proof using .
    intros bs c. rewrite in_map_iff. split.
    - intros (b & Hb & Hin). apply Z.lxor_eq in Hb. subst. exact Hin.
    - intros Hin. exists c. split; [apply Z.lxor_nilpotent| exact Hin].
  Qed.
Section ZFacts.
Variables img_lo img_hi : Z.
Variable d_88 : Z.
Variable d_96 : Z.
Hypothesis ZRG_d_88 : (img_lo <= d_88 /\ d_88 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_d_96 : (img_lo <= d_96 /\ d_96 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Lemma le_val_xor_bcast : forall bs c, bytes_ok bs -> 0 <= c < 256 ->
    Z.lxor (le_val bs) (c * ones (length bs)) = le_val (map (fun b => Z.lxor b c) bs).
  Proof using img_lo img_hi d_88 d_96 ZRG_d_88 ZRG_d_96 ZIMG. ltac2:(PinC.pin_clear [@img_lo; @img_hi; @d_88; @d_96;
    @ZRG_d_88; @ZRG_d_96; @ZIMG; @segs; @m; @za; @ZCA; @ZOK; @ZRO_d_88; @ZRO_d_96]).
    induction bs as [|b bs IH]; intros c Hok Hc.
    - cbn. rewrite Z.mul_0_r. reflexivity.
    - inversion Hok as [|b0 bs0 Hb Hbs]; subst. cbn [le_val ones length map].
      replace (c * (1 + 256 * ones (length bs))) with (c + 256 * (c * ones (length bs))) by lia.
      rewrite lxor_split; try lia.
      + rewrite IH by assumption. reflexivity.
      + apply le_val_nonneg. exact Hbs.
      + pose proof (le_val_range (repeat 1 (length bs))) as Hr. assert (0 <= ones (length bs)); [|nia].
        clear. induction (length bs); cbn; lia.
  Qed.
End ZFacts.
End MemchrPShared.

Module MemchrPShared_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr MachineSteps_MStateAndPropExec.MState ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning MemAnd3More.Mem
  asan_agrees_alloc_forced_only.Lib.StoreFast StrFun STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Open Scope Z_scope.
Section Proofs.
Local Open Scope Z_scope.
Variable segs : list Segment.
Local Open Scope Z_scope.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (m :
  word -> option byte) (buf : list byte).
Local Abbreviation NOB := (C78_general.MemchrPShared_2.NOB a1 buf).
Local Open Scope Z_scope.
Hypothesis BUF : bytes_at segs m (bv_unsigned a0) buf.
Local Open Scope Z_scope.
Hypothesis OK : memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf.
Local Notation A := (bv_unsigned a0).
Local Notation n := (bv_unsigned a2).
Local Notation c := ((bv_unsigned a1) mod 256)%Z.
Local Notation len := (Z.of_nat (length buf)).
Local Open Scope Z_scope.
Lemma A_bound : (0 <= A /\ A + len <= 2^64 /\ 0 <= n < 2^64 /\ 0 <= c < 256)%Z.
  Proof using segs a0 a1 a2 m buf BUF. ltac2:(PinC.pin_clear [@segs; @a0; @a1; @a2; @m; @buf; @BUF; @za; @d_88; @d_96;
    @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    pose proof (bytes_at_bound _ _ _ _ BUF).
    pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R.
    pose proof (Z.mod_pos_bound (bv_unsigned a1) 256). cbn. lia.
  Qed.
Local Open Scope Z_scope.
Lemma NOB_0 : NOB 0.
  Proof using a1 buf. ltac2:(PinC.pin_clear [@a1; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88;
    @ZRO_d_96; @ZRG_d_96; @ZIMG]). intros j b Hj. cbn in Hj. lia. Qed.
Local Open Scope Z_scope.
Lemma NOB_S : forall i b, (0 <= i)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b <> c -> NOB (i +
  1).
  Proof using a1 buf. ltac2:(PinC.pin_clear [@a1; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK; @ZRO_d_88; @ZRG_d_88;
    @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i b Hi H Hn Hb j b' Hj Hn'.
    destruct (Nat.eq_dec j (Z.to_nat i)) as [->|NE]. { rewrite Hn in Hn'. injection Hn' as <-. exact Hb. }
    eapply H; [|exact Hn']. lia.
  Qed.
Local Open Scope Z_scope.
Lemma ok_cases :
    (exists j b, Z.of_nat j < n /\ nth_error buf j = Some b /\ bv_unsigned b = c /\
       (forall j' b', (j' < j)%nat -> nth_error buf j' = Some b' -> bv_unsigned b' <> c) /\
       (n <= len \/ Z.of_nat j + 1 + (- (A + Z.of_nat j + 1)) mod 8 <= len))%Z
    \/ ((forall j b, (Z.of_nat j < n)%Z -> nth_error buf j = Some b -> bv_unsigned b <> c) /\ (n <= len)%Z).
  Proof using a0 a1 a2 buf OK. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @OK; @segs; @m; @za; @d_88; @d_96; @ZCA;
    @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    pose proof OK as H. unfold memchr_ok in H.
    destruct (find_byte c (firstn (Z.to_nat n) buf)) as [j|] eqn:FB.
    - left. destruct (find_byte_Some _ _ _ FB) as (Hl & (b & Hn & Hb) & Hmin).
      rewrite firstn_length in Hl.
      rewrite nth_error_firstn in Hn. replace (Nat.ltb j (Z.to_nat n)) with true in Hn by (symmetry; apply Nat.ltb_lt; lia).
      exists j, b. repeat split; try assumption; try lia.
      intros j' b' Hj' Hn'. eapply Hmin; [exact Hj'|]. rewrite nth_error_firstn.
      replace (Nat.ltb j' (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn'.
    - right. split; [|exact H]. intros j b Hj Hn. eapply (find_byte_None _ _ FB j). rewrite nth_error_firstn.
      replace (Nat.ltb j (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
  Qed.
Local Open Scope Z_scope.
Lemma readable : forall i, (0 <= i < n)%Z -> NOB i -> exists b, nth_error buf (Z.to_nat i) = Some b.
  Proof using a0 a1 a2 buf OK. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @OK; @segs; @m; @za; @d_88; @d_96; @ZCA;
    @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i Hi HN. destruct (nth_error buf (Z.to_nat i)) as [b|] eqn:E; [exists b; reflexivity|].
    exfalso. apply nth_error_None in E.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & _)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]; [|lia].
    exact (HN _ _ Hlt Hn Hb).
  Qed.
Local Open Scope Z_scope.
Lemma readable8 : forall i, (0 <= i)%Z -> (i + 8 <= n)%Z -> ((A + i) mod 8 = 0)%Z -> NOB i ->
    (Z.to_nat i + 8 <= length buf)%nat.
  Proof using a0 a1 a2 buf OK. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @OK; @segs; @m; @za; @d_88; @d_96; @ZCA;
    @ZOK; @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i Hi Hi8 Hal HN.
    destruct ok_cases as [(j & b & Hj & Hn & Hb & Hmin & Hsl)|(Hall & Hlen)]; [|lia].
    pose proof (nth_error_lt _ _ _ Hn).
    destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hlt|Hge]. { exfalso. exact (HN _ _ Hlt Hn Hb). }
    destruct Hsl as [Hsl|Hsl]; [lia|].
    destruct (Nat.lt_ge_cases j (Z.to_nat i + 8)) as [Hlt8|]; [|lia].
    Z.div_mod_to_equations. lia.
  Qed.
Local Open Scope Z_scope.
Lemma res_found : forall i b, (0 <= i < n)%Z -> NOB i -> nth_error buf (Z.to_nat i) = Some b -> bv_unsigned b = c ->
    memchr_res A c n buf = (A + i)%Z.
  Proof using a0 a1 a2 buf. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK;
    @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros i b Hi HN Hn Hb. unfold memchr_res.
    rewrite (find_byte_charact c _ (Z.to_nat i) b); [lia| | exact Hb|].
    - rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia). exact Hn.
    - intros j b' Hj Hn'. rewrite nth_error_firstn in Hn'. destruct (Nat.ltb j (Z.to_nat n)); [|discriminate].
      exact (HN _ _ Hj Hn').
  Qed.
Local Open Scope Z_scope.
Lemma res_none : NOB n -> memchr_res A c n buf = 0%Z.
  Proof using a0 a1 a2 buf. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @segs; @m; @za; @d_88; @d_96; @ZCA; @ZOK;
    @ZRO_d_88; @ZRG_d_88; @ZRO_d_96; @ZRG_d_96; @ZIMG]).
    intros HN. unfold memchr_res. rewrite find_byte_None_intro; [reflexivity|].
    intros j b Hn. rewrite nth_error_firstn in Hn. destruct (Nat.ltb_spec0 j (Z.to_nat n)); [|discriminate].
    exact (HN j b ltac:(lia) Hn).
  Qed.
Local Open Scope Z_scope.
Lemma b2z_word_zero_iff : forall t, bv_unsigned (Z_to_bv 64 (Z.b2z t)) = 0%Z <-> t = false.
  Proof using a1. intros t. rewrite unsigned_lit by (destruct t; cbn; lia). destruct t; cbn; split; intros; first
    [congruence | lia]. Qed.
End Proofs.
End MemchrPShared_2.
