(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_settings_decode — G-W unit (ASan 1.3.1 image): rt_settings_decode(c, s) at        , 412
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      instructions, a 16-byte frame (          ,           ).  RtLoop's [settings_decode], as in
      U_rt_settings_decode, with the six reads inlined and every access checked by ASan: the cursor's fields
      against their zero granules, each input byte and each 4-byte settings store by the partial-granule test, and
      the strategy table (       , five ints) likewise; a poisoned byte calls a report function.

    The shadow premises: the cursor is fully addressable ([zshR psegs m C 2]); the input bytes, the 28 settings
    bytes and the table are [acc]; every shadow region used lies below [lo], and the cursor and settings lie at or
    above [sp] (they are the caller's locals), so stores to the frame, cursor and settings never touch a shadow
    byte read later.  Kit: RtKitA / RtKitA2 (load hooks first, literal shadow bytes, see UA_rt_u16).

    The statement is frozen; its proof is UA_rt_settings_decode_pf.rta_settings_decode_proof_h (          ,
                the placeholder theorem of the OPEN unit is removed for the lay). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  Asan.ZL2W.UA_run_end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rta_strategy_table : Z := 0x21080.

Definition rta_settings_decode_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rta_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 <= C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 <= S -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 <= p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UA_run_end.rta_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 -> acc psegs m rta_strategy_table 20 ->
    bv_unsigned sp <= C -> bv_unsigned sp <= S ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad rta_strategy_table + 4 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_settings_decode_entry) fc None m (seg_rom psegs)).

