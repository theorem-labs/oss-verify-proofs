(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/R_m2s.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta fd84241aa537c8d2478d89555bab9f78 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition kLowMemEnd : Z := 0x7fff7fff.
Definition kHighShadowEnd : Z := 0x10007fff7fff.
Definition kHighMemEnd : Z := 0x7fffffffffff.

Definition m2s_cells (m : mem) : Prop :=
  rw_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x60)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s___asan_shadow_memory_dynamic_address)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemBegE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemEndE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan11kHighMemEndE))]
  /\ rw_cells asegs m (symaddr Symbols.Asan.s___asan_shadow_memory_dynamic_address) [C8 (Z_to_bv 64 SHB)]
  /\ rw_cells asegs m (symaddr Symbols.Asan.s__ZN6__asan11kHighMemEndE) [C8 (Z_to_bv 64 kHighMemEnd); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].

Definition addr_in_mem (p : Z) : Prop := (0 <= p <= kLowMemEnd)%Z \/ (kHighShadowEnd < p <= kHighMemEnd)%Z.

Definition m2s_stmt (entry : Z) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (p : Z),
  a0 = Z_to_bv 64 p -> addr_in_mem p ->
  m2s_cells m -> mem_inv asegs m ->
  evt asegs (leaf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (shad p) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 entry) fc None m (seg_rom asegs)).

Lemma m2s_54d48_spec : m2s_stmt (symaddr (Symbols.Asan.Sec.s_text + 0x23e00)%Z).
Proof.
  unfold m2s_stmt. intros until p. intros -> HP [GOT [SH HM]] MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold SHB, kHighMemEnd in *. unfold addr_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in HP.
  do 8 zstep.
  if_cases K; zify_cond K.
  -
    do 3 zstep.
    replace (Z_to_bv 64 (2147450880 + p ≫ 3)) with (Z_to_bv 64 (shad p))
      by (f_equal; unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3)%Z with 8%Z; lia).
    finish.
  -
    assert (HH : (17594333495295 < p <= 140737488355327)%Z).
    { assert (E : (Z.land ((Z.b2z (2147450880 <? 2147450879) + -1) mod 18446744073709551616) 2147450879 = 2147450879)%Z)
        by reflexivity.
      rewrite E in K. destruct HP as [HP|HP]; [lia|exact HP]. }
    clear HP K.
    do 8 zstep.
    assert (C1 : negb (bv_ltu (Z_to_bv 64 (-1)) (Z_to_bv 64 p)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit_wrap (-1)), (unsigned_lit p) by lia.
      change ((-1) mod 2^64)%Z with 18446744073709551615%Z. apply negb_true_iff, Z.ltb_ge. lia. }
    rewrite C1; cbv iota.
    do 6 zstep.
    assert (C2 : bv_ltu (Z_to_bv 64 140737488355327) (Z_to_bv 64 p) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite C2; cbv iota.
    do 1 zstep.
    assert (C3 : negb (bv_ltu (Z_to_bv 64 17594333495295) (Z_to_bv 64 p)) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by lia. apply negb_false_iff, Z.ltb_lt. lia. }
    rewrite C3; cbv iota.
    do 3 zstep.
    replace (Z_to_bv 64 (2147450880 + p ≫ 3)) with (Z_to_bv 64 (shad p))
      by (f_equal; unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3)%Z with 8%Z; lia).
    finish.
Qed.

Lemma m2s_3d1d8_spec : m2s_stmt (symaddr (Symbols.Asan.Sec.s_text + 0xcd28)%Z).
Proof.
  unfold m2s_stmt. intros until p. intros -> HP [GOT [SH HM]] MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold SHB, kHighMemEnd in *. unfold addr_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in HP.
  do 8 zstep.
  if_cases K; zify_cond K.
  -
    do 3 zstep.
    replace (Z_to_bv 64 (2147450880 + p ≫ 3)) with (Z_to_bv 64 (shad p))
      by (f_equal; unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3)%Z with 8%Z; lia).
    finish.
  -
    assert (HH : (17594333495295 < p <= 140737488355327)%Z).
    { assert (E : (Z.land ((Z.b2z (2147450880 <? 2147450879) + -1) mod 18446744073709551616) 2147450879 = 2147450879)%Z)
        by reflexivity.
      rewrite E in K. destruct HP as [HP|HP]; [lia|exact HP]. }
    clear HP K.
    do 8 zstep.
    assert (C1 : negb (bv_ltu (Z_to_bv 64 (-1)) (Z_to_bv 64 p)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit_wrap (-1)), (unsigned_lit p) by lia.
      change ((-1) mod 2^64)%Z with 18446744073709551615%Z. apply negb_true_iff, Z.ltb_ge. lia. }
    rewrite C1; cbv iota.
    do 6 zstep.
    assert (C2 : bv_ltu (Z_to_bv 64 140737488355327) (Z_to_bv 64 p) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite C2; cbv iota.
    do 1 zstep.
    assert (C3 : negb (bv_ltu (Z_to_bv 64 17594333495295) (Z_to_bv 64 p)) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by lia. apply negb_false_iff, Z.ltb_lt. lia. }
    rewrite C3; cbv iota.
    do 3 zstep.
    replace (Z_to_bv 64 (2147450880 + p ≫ 3)) with (Z_to_bv 64 (shad p))
      by (f_equal; unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3)%Z with 8%Z; lia).
    finish.
Qed.

Lemma m2s_53700_spec : m2s_stmt (symaddr (Symbols.Asan.Sec.s_text + 0x227b8)%Z).
Proof.
  unfold m2s_stmt. intros until p. intros -> HP [GOT [SH HM]] MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold SHB, kHighMemEnd in *. unfold addr_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in HP.
  do 8 zstep.
  if_cases K; zify_cond K.
  -
    do 3 zstep.
    replace (Z_to_bv 64 (2147450880 + p ≫ 3)) with (Z_to_bv 64 (shad p))
      by (f_equal; unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3)%Z with 8%Z; lia).
    finish.
  -
    assert (HH : (17594333495295 < p <= 140737488355327)%Z).
    { assert (E : (Z.land ((Z.b2z (2147450880 <? 2147450879) + -1) mod 18446744073709551616) 2147450879 = 2147450879)%Z)
        by reflexivity.
      rewrite E in K. destruct HP as [HP|HP]; [lia|exact HP]. }
    clear HP K.
    do 8 zstep.
    assert (C1 : negb (bv_ltu (Z_to_bv 64 (-1)) (Z_to_bv 64 p)) = true).
    { unfold bv_ltu. rewrite (unsigned_lit_wrap (-1)), (unsigned_lit p) by lia.
      change ((-1) mod 2^64)%Z with 18446744073709551615%Z. apply negb_true_iff, Z.ltb_ge. lia. }
    rewrite C1; cbv iota.
    do 6 zstep.
    assert (C2 : bv_ltu (Z_to_bv 64 140737488355327) (Z_to_bv 64 p) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite C2; cbv iota.
    do 1 zstep.
    assert (C3 : negb (bv_ltu (Z_to_bv 64 17594333495295) (Z_to_bv 64 p)) = false).
    { unfold bv_ltu. rewrite !unsigned_lit by lia. apply negb_false_iff, Z.ltb_lt. lia. }
    rewrite C3; cbv iota.
    do 3 zstep.
    replace (Z_to_bv 64 (2147450880 + p ≫ 3)) with (Z_to_bv 64 (shad p))
      by (f_equal; unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3)%Z with 8%Z; lia).
    finish.
Qed.

