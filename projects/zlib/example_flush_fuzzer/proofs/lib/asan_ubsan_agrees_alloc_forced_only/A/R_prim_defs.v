(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 10 lemmas that no proof uses are taken out; comments that say nothing about the
   proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small R_m2s R_thread R_cache_defs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).

Definition rb (SB c : Z) : Z := SB + c * 2^32.
Definition fa (SB c : Z) : Z := rb SB c + 0xE0000000.
Definition RIS_of (SB : Z) : Z := SB + 2^37.
Definition rinfo (RIS c : Z) : Z := RIS + 128 * c.
Definition zw (z : Z) : word := Z_to_bv 64 z.
Definition cp_ok (z : Z) : Prop := 0 <= z < 2^28.

Definition inst_cells (SB : Z) (m : mem) : Prop :=
  rw_cells asegs m i_spacebeg [C8 (Z_to_bv 64 SB); C8 (Z_to_bv 64 0xffffffff); C8 (Z_to_bv 64 (RIS_of SB))]
  /\ rw_cells asegs m i_premapped [C1 (Z_to_bv 8 0)].

Definition mm_gcells (m : mem) : Prop :=
  rw_cells asegs m 0xbbbf0 [C8 (Z_to_bv 64 0x1546e0)]
  /\ rw_cells asegs m 0xbbc00 [C8 (Z_to_bv 64 0x156768)]
  /\ rw_cells asegs m 0x1546e0 [C8 (Z_to_bv 64 4096)]
  /\ rw_cells asegs m 0x1567f8 [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m 0x15686c [C1 (Z_to_bv 8 0)].

Definition ri_lock (m : mem) (R lk : Z) : Prop := rw_cells asegs m R [C8 (Z_to_bv 64 lk)].
Definition ri_core (m : mem) (R nfree mfa auser muser : Z) : Prop :=
  rw_cells asegs m (R + 16) [C8 (Z_to_bv 64 nfree); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 auser); C8 (Z_to_bv 64 0);
                             C8 (Z_to_bv 64 muser); C8 (Z_to_bv 64 0)].
Definition ri_tail (m : mem) (R : Z) (rand : word) (exh : byte) (pad : list byte) (nalloc nfreed r0 r1 r2 r3 : Z) : Prop :=
  rw_cells asegs m (R + 64) [C4 rand; C1 exh; CB 3 pad; C8 (Z_to_bv 64 nalloc); C8 (Z_to_bv 64 nfreed);
                             C8 (Z_to_bv 64 r0); C8 (Z_to_bv 64 r1); C8 (Z_to_bv 64 r2); C8 (Z_to_bv 64 r3)].

Definition fl_arr (m : mem) (SB c : Z) (ws : list word) : Prop := u32arr asegs m (fa SB c) ws.

Definition round_fa (x : Z) : Z := ((x + 0x3ffff) / 0x40000) * 0x40000.

Definition poison_entry : Z := 0x57ae4.

Definition poison_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a n lo : Z) (m : mem) (PC : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(shad a, shad a + n / 8); (bv_unsigned sp - 64, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (shad a) [CB (Z.to_nat (n / 8)) (repeat (Z_to_bv 8 250) (Z.to_nat (n / 8)))]
    /\ stk asegs m' lo (bv_unsigned sp) /\ PC m'.

Definition poison_stmt (PC : mem -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (a n lo : Z) (shj : list byte),
  a mod 8 = 0 -> n mod 8 = 0 -> 0 < n -> kHighShadowEnd < a -> a + n <= 2^47 ->
  rw_cells asegs m (shad a) [CB (Z.to_nat (n / 8)) shj] ->
  PC m ->
  stk asegs m lo (bv_unsigned sp) -> kHighShadowEnd + 8 <= lo -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp <= 2^47 ->
  mem_inv asegs m ->
  evt asegs (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a n lo m PC)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 n) (Z_to_bv 64 250) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 poison_entry) fc None m (seg_rom asegs)).

Definition PC_framed (PC : mem -> Prop) : Prop :=
  forall m m' W, PC m -> munch W m m' -> wmono asegs m m' -> disjoint_from W img_hull_lo (img_hull_hi - img_hull_lo) -> PC m'.

Ltac sp_facts :=
  repeat match goal with
  | |- context [Z_to_bv 64 (bv_unsigned ?sp + ?k)] =>
      lazymatch goal with
      | _ : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = _ |- _ => fail
      | _ => let E := fresh "Esp" in
             assert (E : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = bv_unsigned sp + k)
               by (apply unsigned_lit; pose proof (bv_unsigned_in_range 64 sp) as Hr; unfold bv_modulus in Hr; cbn [Z.of_N] in Hr; lia)
      end
  end.

Definition gcts_entry : Z := 0x5f51c.

Definition boxed (P : Prop) : Prop := P.
Lemma box : forall P : Prop, P -> boxed P. Proof. intros P H. exact H. Qed.
Lemma unbox : forall P : Prop, boxed P -> P. Proof. intros P H. exact H. Qed.

Lemma shad_range : forall a n, 0 <= a -> 0 <= n -> a mod 8 = 0 -> n mod 8 = 0 -> a + n <= 2^47 ->
  0x7fff8000 <= shad a /\ shad a + n / 8 <= kHighShadowEnd + 1 /\ 8 * (n / 8) = n.
Proof.
  intros a n Ha Hn Hal Hnl Hend. unfold shad, SHB, kHighShadowEnd.
  assert (E1 : a = 8 * (a / 8)) by (apply Z.div_exact; lia).
  assert (E2 : n = 8 * (n / 8)) by (apply Z.div_exact; lia).
  lia.
Qed.

Definition tsep (ACEIL SB T TCX : Z) : Prop :=
  T_ok ACEIL T /\ 0 < TCX /\ TCX + 0xa0 <= ACEIL /\ (TCX + 0xa0 <= img_hull_lo \/ img_hull_hi <= TCX)
  /\ (T + 4096 <= SB \/ SB + 2^37 + 4096 <= T) /\ (TCX + 0xa0 <= SB \/ SB + 2^37 + 4096 <= TCX)
  /\ (TCX + 0xa0 <= T \/ T + 4096 <= TCX)
  /\ (T + 4096 <= 0x7fff8000 \/ kHighShadowEnd < T) /\ (TCX + 0xa0 <= 0x7fff8000 \/ kHighShadowEnd < TCX).
