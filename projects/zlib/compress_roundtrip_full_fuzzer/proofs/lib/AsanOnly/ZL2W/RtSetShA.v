(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtSetShA — g-residue            (      's ASan composition): gzio's A/R_setshadow.set_shadow_00_spec
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      relocated to the round-trip ASan image.  __asan_set_shadow_00 (the real arm's shadow clear) is at         here,
      gzio's         less 0x185c (                      49 exact, 26 equal up to relocation, 0 different).  It loads
      the runtime's REAL(memset) pointer through its GOT slot and tail-calls musl's memset with value 0:
        mv a2,a1; auipc a1,0x65; ld a1,-20(a1) [GOT        ]; ld t1,0(a1) [       ]; li a1,0; jr t1 [       ].
    One change from gzio's statement: [n < 2^64 /\ sa + n <= 2^64] in place of [sa + n < 2^64] (musl memset's
    walk asks no more). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA
  AsanOnly.ZL2W.RtMemsetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).

Definition rta_got_real_memset : Z := (symaddr (Symbols.Asan.Sec.s_got + 0x80)%Z).
Definition rta_real_memset : Z := (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE).
Definition rta_musl_memset_entry : Z := (symaddr Symbols.Asan.s_memset).
Definition rta_set_shadow_00 : Z := (symaddr Symbols.Asan.s___asan_set_shadow_00).

(** the runtime's two cells the shadow clear reads: its GOT slot of REAL(memset), and REAL(memset) itself *)
Definition rta_setshadow_cells (m : mem) : Prop :=
  rw_cells psegs m rta_got_real_memset [C8 (Z_to_bv 64 rta_real_memset)]
  /\ rw_cells psegs m rta_real_memset [C8 (Z_to_bv 64 rta_musl_memset_entry)].

Definition rta_set_shadow_stmt (entry v : Z) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (sa n : Z) (junk : list byte),
  a0 = Z_to_bv 64 sa -> a1 = Z_to_bv 64 n ->
  (0 <= sa)%Z -> (0 <= n < 2^64)%Z -> (sa + n <= 2^64)%Z ->
  rw_cells psegs m sa [CB (Z.to_nat n) junk] ->
  rta_setshadow_cells m ->
  mem_inv psegs m ->
  evt psegs (rta_memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc sa v n m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 entry) fc None m (seg_rom psegs)).

Lemma rta_set_shadow_00_spec : rta_set_shadow_stmt rta_set_shadow_00 0.
Proof.
  unfold rta_set_shadow_stmt, rta_set_shadow_00. intros until junk. intros -> -> H0 Hn Hsn DST [GOT RM] MI.
  unfold rta_got_real_memset, rta_real_memset, rta_musl_memset_entry in *.
  do 6 zstep.
  eapply rta_memset_callZ with (junk := junk); [exact DST| exact MI| lia| lia| lia| lia].
Qed.
