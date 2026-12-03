(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_multf3_norm.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 3 of its 194 lines of code are new or changed and 4 lines of the source are left out. *)
(* reloc-zl14g5 baf27a28cc2d643ff5a65cb0b05c36d9 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (inv3) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import F_f128_mul_core1 F_sf_helpers F_sf_helpers2 F_f128_mul F_f128_mul_top.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import F_multf3_core F_multf3_tail.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac flia ::= flia_fast.
Local Ltac unfold_sf_in H ::= unfold_sf_in_recast H.
Local Ltac blia ::= blia_fast.

Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.


Lemma sra63_K_neg : forall x, 9223372036854775808 <= Z.land x 18446744073709551615 ->
  Z.shiftr (bv_signed (Z_to_bv 64 x)) 63 = -1.
Proof.
  intros x K. rewrite land_W64 in K. rewrite <- Z_to_bv_mod64. apply sra63_negw.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)). lia.
Qed.
Lemma sra63_K_pos : forall x, Z.land x 18446744073709551615 < 9223372036854775808 ->
  Z.shiftr (bv_signed (Z_to_bv 64 x)) 63 = 0.
Proof.
  intros x K. rewrite land_W64 in K. rewrite <- Z_to_bv_mod64. apply sra63_pos.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)). lia.
Qed.


Lemma ndr_lt64 : forall hi lo c,
  0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= c < 2^64 -> clz128_mirror hi lo = c ->
  9223372036854775808 <= Z.land (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 + -64) 18446744073709551615 ->
  nd_hi hi lo = Z.lor (Z.land (hi ≪ Z.land (Z.land (c - 15) 18446744073709551615) 63) 18446744073709551615)
                      (Z.land ((lo ≫ 1) ≫ Z.land (Z.lxor (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295) 18446744073709551615) 63) 18446744073709551615)
  /\ nd_lo hi lo = Z.land 18446744073709551615 (Z.land (lo ≪ Z.land (Z.land (c - 15) 18446744073709551615) 63) 18446744073709551615).
Proof.
  intros hi lo c Hhi Hlo Hc E K2.
  unfold nd_hi, nd_lo, norm_denormal. rewrite E. cbv beta zeta iota delta [shl128_mirror].
  change b2z with Z.b2z. unfold_sf. zb_fold_lits.
  replace (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 - 64) with (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 + -64) by lia.
  decide_tests_b. split; [| reflexivity]. strip_lands. reflexivity.
Qed.
Lemma ndr_ge64 : forall hi lo c,
  0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= c < 2^64 -> clz128_mirror hi lo = c ->
  Z.land (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 + -64) 18446744073709551615 < 9223372036854775808 ->
  nd_hi hi lo = Z.land (lo ≪ Z.land (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295) 63) 18446744073709551615
  /\ nd_lo hi lo = Z.land 0 (Z.land (lo ≪ Z.land (Z.land (c - 15) 18446744073709551615) 63) 18446744073709551615).
Proof.
  intros hi lo c Hhi Hlo Hc E K2.
  unfold nd_hi, nd_lo, norm_denormal. rewrite E. cbv beta zeta iota delta [shl128_mirror].
  change b2z with Z.b2z. unfold_sf. zb_fold_lits.
  replace (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 - 64) with (Z.land (Z.land (c - 15) 18446744073709551615) 4294967295 + -64) by lia.
  decide_tests_b. split; reflexivity.
Qed.

Section Norm.
  Variables (sp : word).
  Notation spw := (Z_to_bv 64 (bv_unsigned sp + -80)).
  Notation ONES := (Z_to_bv 64 18446744073709551615).
  Notation M48 := (Z_to_bv 64 281474976710655).


  Ltac norm_tail HQ E clz sh n32 hi lo :=
    let K2 := fresh "K2" in let E1 := fresh "E" in let E2 := fresh "E" in
    zstep; if_cases K2; zify_cond K2;
    [ rewrite (sra63_K_neg _ K2); do 9 zstep; subst n32 sh;
      destruct (ndr_lt64 hi lo clz ltac:(zrange) ltac:(zrange) ltac:(assumption) E K2) as [E1 E2];
      rewrite <- E1, <- E2; rewrite <- nd_clz_eq in E; rewrite <- E; eapply HQ
    | rewrite (sra63_K_pos _ K2); do 6 zstep; subst n32 sh;
      destruct (ndr_ge64 hi lo clz ltac:(zrange) ltac:(zrange) ltac:(assumption) E K2) as [E1 E2];

      match type of E1 with _ = Z.land ?v _ => rewrite <- (Z_to_bv_land64 v) end;
      rewrite <- E1, <- E2; rewrite <- nd_clz_eq in E; rewrite <- E; eapply HQ ].


  Lemma LnormA : forall (Q : machine_state -> Prop) ra gp tp t0 (h : Z) t2 s0 s1 wlo a1' a2' a3' a4 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t5 t6
      (F : bvmap 5 word) fc (m1 : word -> option byte),
    (0 <= h < 2^64)%Z ->
    (forall y13 y30 y31 y8 y9,
      evt psegs Q
        (MS (mkR ra spw gp tp t0 (Z_to_bv 64 (nd_hi h (bv_unsigned wlo))) t2 y8 y9
                 (Z_to_bv 64 (16 - nd_clz h (bv_unsigned wlo))) a1' a2' y13 a4 ONES M48 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 (Z_to_bv 64 (Z.shiftr (nd_hi h (bv_unsigned wlo)) 32)) (Z_to_bv 64 (nd_lo h (bv_unsigned wlo))) y30 y31)
            F (Z_to_bv 64 0x2a120) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra spw gp tp t0 (Z_to_bv 64 h) t2 s0 s1 wlo a1' a2' a3' a4 ONES M48 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 wlo t5 t6)
          F (Z_to_bv 64 0x29f10) fc None m1 (seg_rom psegs)).
  Proof.
    intros until m1. intros Rh HQ.
    pose_word_ranges.
    zstep. zstep. if_cases K; zify_cond K.
    -
      set (x := bv_unsigned wlo).
  do 6 zstep. model_reg 28 x1 (Z.lor x (Z.shiftr x 1)).
  do 6 zstep. model_reg 28 x2 (Z.lor x1 (Z.shiftr x1 2)).
  do 10 zstep. model_reg 28 x3 (Z.lor x2 (Z.shiftr x2 4)).
  do 2 zstep. model_reg 28 x4 (Z.lor x3 (Z.shiftr x3 8)).
  do 2 zstep. model_reg 28 x5 (Z.lor x4 (Z.shiftr x4 16)).
  do 2 zstep. model_reg 28 x6 (Z.lor x5 (Z.shiftr x5 32)).
  do 1 zstep. model_reg 28 y (Z.lxor x6 18446744073709551615).
  do 4 zstep. model_reg 28 c1 (Z.land (y - (Z.land (Z.shiftr y 1) 6148914691236517205)) 18446744073709551615).
  do 4 zstep. model_reg 28 c2 (Z.land ((Z.land c1 3689348814741910323) + (Z.land (Z.shiftr c1 2) 3689348814741910323)) 18446744073709551615).
  do 3 zstep. model_reg 28 c3 (Z.land (Z.land (c2 + (Z.shiftr c2 4)) 18446744073709551615) 1085102592571150095).
  do 2 zstep. model_reg 28 c4 (Z.shiftr (Z.land (c3 * 72340172838076673) 18446744073709551615) 56).
      assert (Ec4 : c4 = clz64_mirror x). { symmetry. cbv delta [clz64_mirror]. sf_vocab. fold_model_lets. reflexivity. }
      zstep. decide_tests_b. change (Z.b2z true) with 1. zb_fold_lits.
      model_reg 13 clz (Z.lor (clz64_mirror x) 64).
      pose proof (clz128_hi_z h x K) as E. fold clz in E.
      zstep. model_reg 30 sh (Z.land (clz - 15) 18446744073709551615).
      do 3 zstep. model_reg 31 n32 (Z.land sh 4294967295).
      do 2 zstep. subst x. norm_tail HQ E clz sh n32 h (bv_unsigned wlo).
    - zstep.
  do 6 zstep. model_reg 28 x1 (Z.lor h (Z.shiftr h 1)).
  do 6 zstep. model_reg 28 x2 (Z.lor x1 (Z.shiftr x1 2)).
  do 10 zstep. model_reg 28 x3 (Z.lor x2 (Z.shiftr x2 4)).
  do 2 zstep. model_reg 28 x4 (Z.lor x3 (Z.shiftr x3 8)).
  do 2 zstep. model_reg 28 x5 (Z.lor x4 (Z.shiftr x4 16)).
  do 2 zstep. model_reg 28 x6 (Z.lor x5 (Z.shiftr x5 32)).
  do 1 zstep. model_reg 28 y (Z.lxor x6 18446744073709551615).
  do 4 zstep. model_reg 28 c1 (Z.land (y - (Z.land (Z.shiftr y 1) 6148914691236517205)) 18446744073709551615).
  do 4 zstep. model_reg 28 c2 (Z.land ((Z.land c1 3689348814741910323) + (Z.land (Z.shiftr c1 2) 3689348814741910323)) 18446744073709551615).
  do 3 zstep. model_reg 28 c3 (Z.land (Z.land (c2 + (Z.shiftr c2 4)) 18446744073709551615) 1085102592571150095).
  do 2 zstep. model_reg 28 c4 (Z.shiftr (Z.land (c3 * 72340172838076673) 18446744073709551615) 56).
      assert (Ec4 : c4 = clz64_mirror h). { symmetry. cbv delta [clz64_mirror]. sf_vocab. fold_model_lets. reflexivity. }
      zstep. decide_tests_b. change (Z.b2z false) with 0. zb_fold_lits. rewrite Z.lor_0_r.
      model_reg 13 clz (clz64_mirror h).
      pose proof (clz128_hi_nz h (bv_unsigned wlo) K) as E. fold clz in E.
      zstep. model_reg 30 sh (Z.land (clz - 15) 18446744073709551615).
      do 3 zstep. model_reg 31 n32 (Z.land sh 4294967295).
      do 2 zstep. norm_tail HQ E clz sh n32 h (bv_unsigned wlo).
  Qed.



  Ltac norm_tailB HQ E clz sh n32 hi lo sc1 :=
    let K2 := fresh "K2" in let E1 := fresh "E" in let E2 := fresh "E" in
    zstep; if_cases K2; zify_cond K2;
    [ do 5 zstep; do 6 zstep; rewrite (sra63_K_neg _ K2); zb_fold_lits; subst n32 sh;
      destruct (ndr_lt64 hi lo clz ltac:(zrange) ltac:(zrange) ltac:(assumption) E K2) as [E1 E2];
      rewrite <- E1, <- E2
    | do 2 zstep; do 6 zstep; rewrite (sra63_K_pos _ K2); zb_fold_lits; subst n32 sh;
      destruct (ndr_ge64 hi lo clz ltac:(zrange) ltac:(zrange) ltac:(assumption) E K2) as [E1 E2];
      match type of E1 with _ = Z.land ?v _ => rewrite <- (Z_to_bv_land64 v) end;
      rewrite <- E1, <- E2 ];
    match goal with |- context [Z_to_bv 64 (Z.land sc1 18446744073709551615 - clz + 16)] =>
      replace (Z_to_bv 64 (Z.land sc1 18446744073709551615 - clz + 16)) with (Z_to_bv 64 (sc1 - clz + 16))
        by (apply Z_to_bv_eqm; rewrite land_W64; Z.div_mod_to_equations; lia) end;
    rewrite <- nd_clz_eq in E; rewrite <- E; eapply HQ.


  Lemma LnormB : forall (Q : machine_state -> Prop) ra gp tp t0 t1 (h sc1 : Z) s0 s1 wlo a1' y13 y14 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m1 : word -> option byte),
    (0 <= h < 2^64)%Z -> (-1024 <= sc1 <= 1024)%Z ->
    (forall y13' y14' y30 y31 y8 y9,
      evt psegs Q
        (MS (mkR ra spw gp tp t0 t1 (Z_to_bv 64 (nd_hi h (bv_unsigned wlo))) y8 y9
                 (Z_to_bv 64 (sc1 - nd_clz h (bv_unsigned wlo) + 16)) a1' (Z_to_bv 64 (nd_lo h (bv_unsigned wlo))) y13' y14' ONES M48 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 y30 y31)
            F (Z_to_bv 64 0x29bac) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra spw gp tp t0 t1 (Z_to_bv 64 h) s0 s1 (Z_to_bv 64 sc1) a1' wlo y13 y14 ONES M48 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x2a128) fc None m1 (seg_rom psegs)).
  Proof.
    intros until m1. intros Rh Rsc HQ.
    pose_word_ranges.
    do 2 zstep. zstep. if_cases K; zify_cond K.
    -
      set (x := bv_unsigned wlo).
  do 5 zstep. model_reg 14 x1 (Z.lor x (Z.shiftr x 1)).
  do 5 zstep. model_reg 14 x2 (Z.lor x1 (Z.shiftr x1 2)).
  do 8 zstep. model_reg 14 x3 (Z.lor x2 (Z.shiftr x2 4)).
  do 2 zstep. model_reg 14 x4 (Z.lor x3 (Z.shiftr x3 8)).
  do 2 zstep. model_reg 14 x5 (Z.lor x4 (Z.shiftr x4 16)).
  do 2 zstep. model_reg 14 x6 (Z.lor x5 (Z.shiftr x5 32)).
  do 1 zstep. model_reg 14 y (Z.lxor x6 18446744073709551615).
  do 4 zstep. model_reg 14 c1 (Z.land (y - (Z.land (Z.shiftr y 1) 6148914691236517205)) 18446744073709551615).
  do 6 zstep. model_reg 14 c2 (Z.land ((Z.land c1 3689348814741910323) + (Z.land (Z.shiftr c1 2) 3689348814741910323)) 18446744073709551615).
  do 4 zstep. model_reg 14 c3 (Z.land (Z.land (c2 + (Z.shiftr c2 4)) 18446744073709551615) 1085102592571150095).
  do 3 zstep. model_reg 14 c4 (Z.shiftr (Z.land (c3 * 72340172838076673) 18446744073709551615) 56).
      assert (Ec4 : c4 = clz64_mirror x). { symmetry. cbv delta [clz64_mirror]. sf_vocab. fold_model_lets. reflexivity. }
      zstep. decide_tests_b. change (Z.b2z true) with 1. zb_fold_lits.
      model_reg 13 clz (Z.lor (clz64_mirror x) 64).
      pose proof (clz128_hi_z h x K) as E. fold clz in E.
      zstep. model_reg 14 sh (Z.land (clz - 15) 18446744073709551615).
      do 2 zstep. model_reg 31 n32 (Z.land sh 4294967295).
      zstep. subst x. norm_tailB HQ E clz sh n32 h (bv_unsigned wlo) sc1.
    - zstep.
  do 5 zstep. model_reg 14 x1 (Z.lor h (Z.shiftr h 1)).
  do 5 zstep. model_reg 14 x2 (Z.lor x1 (Z.shiftr x1 2)).
  do 8 zstep. model_reg 14 x3 (Z.lor x2 (Z.shiftr x2 4)).
  do 2 zstep. model_reg 14 x4 (Z.lor x3 (Z.shiftr x3 8)).
  do 2 zstep. model_reg 14 x5 (Z.lor x4 (Z.shiftr x4 16)).
  do 2 zstep. model_reg 14 x6 (Z.lor x5 (Z.shiftr x5 32)).
  do 1 zstep. model_reg 14 y (Z.lxor x6 18446744073709551615).
  do 4 zstep. model_reg 14 c1 (Z.land (y - (Z.land (Z.shiftr y 1) 6148914691236517205)) 18446744073709551615).
  do 6 zstep. model_reg 14 c2 (Z.land ((Z.land c1 3689348814741910323) + (Z.land (Z.shiftr c1 2) 3689348814741910323)) 18446744073709551615).
  do 4 zstep. model_reg 14 c3 (Z.land (Z.land (c2 + (Z.shiftr c2 4)) 18446744073709551615) 1085102592571150095).
  do 3 zstep. model_reg 14 c4 (Z.shiftr (Z.land (c3 * 72340172838076673) 18446744073709551615) 56).
      assert (Ec4 : c4 = clz64_mirror h). { symmetry. cbv delta [clz64_mirror]. sf_vocab. fold_model_lets. reflexivity. }
      zstep. decide_tests_b. change (Z.b2z false) with 0. zb_fold_lits. rewrite Z.lor_0_r.
      model_reg 13 clz (clz64_mirror h).
      pose proof (clz128_hi_nz h (bv_unsigned wlo) K) as E. fold clz in E.
      zstep. model_reg 14 sh (Z.land (clz - 15) 18446744073709551615).
      do 2 zstep. model_reg 31 n32 (Z.land sh 4294967295).
      zstep. norm_tailB HQ E clz sh n32 h (bv_unsigned wlo) sc1.
  Qed.


End Norm.
