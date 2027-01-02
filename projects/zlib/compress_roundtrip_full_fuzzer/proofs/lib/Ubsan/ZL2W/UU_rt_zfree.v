(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (the UBSan bridge): the UBSan twin of           's                   md5                                   the same instructions at the UBSan image's addresses (                ). NEW file. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * ZL2W.UU_rt_zfree — G-W unit (UBSan 1.3.1 image): rt_zfree(opaque, address) at        , 2 instructions
      (          ,           ).  zlib's zfree: a tail call free(address), so free returns to rt_zfree's caller.
      Its statement ends at free's entry (       ) with a0 = address and every other register as it came. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rt_zfree_entry0 : Z := (symaddr Symbols.Ubsan.s_rt_zfree).
Definition rt_zfree_free_entry : Z := (symaddr Symbols.Ubsan.s_free).

Definition rt_zfree_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rt_zfree_free_entry) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rt_zfree_entry0) fc None m (seg_rom psegs)).

Theorem rt_zfree_proof : rt_zfree_stmt.
Proof.
  unfold rt_zfree_stmt, rt_zfree_entry0, rt_zfree_free_entry. intros until m.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.
