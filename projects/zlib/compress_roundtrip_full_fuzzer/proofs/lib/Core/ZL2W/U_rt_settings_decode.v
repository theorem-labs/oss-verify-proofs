(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_rt_settings_decode — G-W unit (plain 1.3.1 image): rt_settings_decode(c, s) at        , 164
      instructions, a leaf with no frame (          ,           ).  RtLoop's [settings_decode].

    It reads the six settings bytes from the cursor [c] (a read past the end gives 0 and leaves the cursor where it
    is) and writes the seven ints of rt_settings at [s]: level @0, strategy @4, format @8, window @12,
    window_bits @16, mem_level @20, inf_window_bits @24.  The compiler turns each [b % k] into a multiply and shift
    (k = 11, 5, 3, 7, 9; [b % 8] into an and), reads strategy from a five-entry table in .rodata (       ), and
    computes inf_window_bits with remuw.

    The statement is frozen.  Its proof is U_rt_settings_decode_pf.rt_settings_decode_proof_h (one state
    after each byte read). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImage.rt_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rt_settings_decode_entry0 : Z := (symaddr Symbols.Plain.s_rt_settings_decode).

(** rt_settings as it lies in memory: seven ints *)
Definition settings_cells (st : rt_settings) : list cell :=
  [C4 (wz (s_level st)); C4 (wz (s_strategy st)); C4 (wz (s_format st)); C4 (wz (s_window st));
   C4 (wz (s_wbits st)); C4 (wz (s_mem st)); C4 (wz (s_iwbits st))].

Definition rt_settings_decode_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C S p n : Z) (bs junk : list byte),
    a0 = wz C -> a1 = wz S ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 <= p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(C, C + 16); (S, S + 28)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S (settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rt_settings_decode_entry0) fc None m (seg_rom psegs)).
