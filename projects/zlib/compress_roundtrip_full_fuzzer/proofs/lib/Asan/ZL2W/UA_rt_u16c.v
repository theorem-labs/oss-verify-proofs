(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UA_rt_u16c — the ASan rt_u16 walk restated for callers (          ,           ): the cursor C and the
      stack pointer SP are Zs held in a0 / sp, so `call` finds them by unification and the callee's footprint
      [(SP - 16, SP); (C, C + 16)] is in the caller's terms.  A corollary of UA_rt_u16.rta_u16_proof. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_u16 Asan.ZL2W.UA_run_end
  Asan.ZL2W.UA_rt_u16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma rta_u16c_spec :
  forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo C p n : Z) (bs : list byte),
    0 <= SP < 2 ^ 64 ->
    stk psegs m lo SP -> lo <= SP - 16 -> rta_shadow_dyn + 8 <= lo ->
    0 <= C -> C + 16 <= 2 ^ 64 -> C mod 8 = 0 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 2) ->
    0 <= p -> p + 2 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UA_run_end.rta_shadow_cells m -> zshR psegs m C 2 -> acc psegs m p (Z.min n 2) ->
    (C + 16 <= p \/ p + 2 <= C) ->
    (SP <= C \/ C + 16 <= lo) -> (SP <= p \/ p + 2 <= lo) ->
    (SP <= shad C \/ shad C + 2 <= lo) -> (SP <= shad p \/ shad p + 2 <= lo) ->
    (shad C + 2 <= C \/ C + 16 <= shad C) -> (shad p + 2 <= C \/ C + 16 <= shad p) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra (wz SP) gp tp t0' t1' t2' s0 s1 (wz (U_rt_u16.u16_of bs)) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(SP - 16, SP); (C, C + 16)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo SP
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 2)); C8 (wz (n - Z.min n 2))])
      (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_u16_entry) fc None m (seg_rom psegs)).
Proof.
  intros until bs. intros HSP. intros.
  pose proof (UA_rt_u16.rta_u16_proof ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C p n bs) as HU.
  rewrite (unsigned_lit SP) in HU by lia.
  apply HU; auto.
Qed.
