(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/R_leaves.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta bfb4ae0b904917744a0dddbb81196811 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Walk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition rss_entry : Z := (symaddr Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv).
Definition can_poison_entry : Z := (symaddr Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv).
Definition stack_top_entry : Z := (symaddr Symbols.Asan.s__ZN6__asan10AsanThread9stack_topEv).
Definition stack_bottom_entry : Z := (symaddr Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv).
Definition istrnlen_entry : Z := (symaddr Symbols.Asan.s__ZN11__sanitizer16internal_strnlenEPKcm).

Lemma rss_limit_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem),
  rw_cells asegs m g_rss_limit_exceeded [C1 (Z_to_bv 8 0)] ->
  mem_inv asegs m ->
  evt asegs (leaf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 rss_entry) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros CI MI. unfold g_rss_limit_exceeded, rss_entry in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 4 zstep.
  finish.
Qed.

Lemma can_poison_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem),
  rw_cells asegs m g_can_poison_memory [C1 (Z_to_bv 8 1)] ->
  mem_inv asegs m ->
  evt asegs (leaf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 can_poison_entry) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros CI MI. unfold g_can_poison_memory, can_poison_entry in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 5 zstep.
  finish.
Qed.

Definition stack_cells (T top bottom : Z) (m : mem) : Prop :=
  rw_cells asegs m (T + off_t_stack_top) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bottom)]
  /\ rw_cells asegs m (T + off_t_stack_switching) [C1 (Z_to_bv 8 0)].

Lemma stack_top_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (T top bottom : Z),
  stack_cells T top bottom m -> (0 <= bottom < top)%Z -> (top < 2^64)%Z ->
  mem_inv asegs m ->
  evt asegs (leaf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc top m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 stack_top_entry) fc None m (seg_rom asegs)).
Proof.
  intros until bottom. intros [C1 C2] Hb Ht MI. unfold off_t_stack_top, off_t_stack_switching, stack_top_entry in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 3 zstep. ifT.
  do 6 zstep.
  rewrite (proj2 (Z.ltb_lt bottom top)) by lia. change (Z.b2z true) with 1%Z.
  change ((0 - 1) mod 18446744073709551616)%Z with (Z.ones 64). rewrite Z.land_comm, Z.land_ones, Z.mod_small by lia.
  finish.
Qed.

Lemma stack_bottom_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (T top bottom : Z),
  stack_cells T top bottom m -> (0 <= bottom < top)%Z -> (top < 2^64)%Z ->
  mem_inv asegs m ->
  evt asegs (leaf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bottom m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 stack_bottom_entry) fc None m (seg_rom asegs)).
Proof.
  intros until bottom. intros [C1 C2] Hb Ht MI. unfold off_t_stack_top, off_t_stack_switching, stack_bottom_entry in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  do 3 zstep. ifT.
  do 6 zstep.
  rewrite (proj2 (Z.ltb_lt bottom top)) by lia. change (Z.b2z true) with 1%Z.
  change ((0 - 1) mod 18446744073709551616)%Z with (Z.ones 64). rewrite Z.land_comm, Z.land_ones, Z.mod_small by lia.
  finish.
Qed.

Fixpoint istrnlen_res (buf : list byte) (n : nat) {struct n} : nat :=
  match n, buf with
  | O, _ => O
  | S _, [] => O
  | S n', b :: buf' => if Z.eqb (bv_unsigned b) 0 then O else S (istrnlen_res buf' n')
  end.

Definition istrnlen_ok (n : nat) (buf : list byte) : Prop := (n <= length buf)%nat \/ In z8 buf.

Section ISTRNLEN.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (s : Z) (N : nat) (buf : list byte).
Hypothesis BA : bytes_at asegs m s buf.
Hypothesis HOK : istrnlen_ok N buf.
Hypothesis HN : (1 <= N)%nat.
Hypothesis HNr : (Z.of_nat N < 2^64)%Z.
Hypothesis MI : mem_inv asegs m.
Hypothesis MU : munch [] m m.
Hypothesis WM : wmono asegs m m.

Definition istrnlen_Q := leaf_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.of_nat (istrnlen_res buf N)) m.

End ISTRNLEN.

