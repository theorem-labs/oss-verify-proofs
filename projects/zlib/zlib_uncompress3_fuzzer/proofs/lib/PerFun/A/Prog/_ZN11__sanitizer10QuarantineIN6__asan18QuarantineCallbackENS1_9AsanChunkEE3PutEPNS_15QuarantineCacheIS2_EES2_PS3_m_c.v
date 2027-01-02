(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 18, 31-32, 36-40, 79: amem, AIMG_LO, AIMG_HI, KLS, sclr and 3 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AQConst.v (lines 12-14, 27: AQUAR_Q, AQ_MAX, qsz with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aput.v (lines 20-31, 33-46: putA_post, putA_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 19-28: poison_cells with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tail.v (lines 98, 105-111, 113-140, 142-156, 158-169, 171-180, 182-198, 200-222: ek_nb, ek_fst, ek_lst, ek_delta, ek_b and 8 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tailR.v (lines 99-115, 117-143: put_to_refill_post, put_to_refill_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afreeC_iface.v (lines 19-30, 32-36, 38-39, 41-59, 61-83: dk_preC, dk_postC, put_frame, put_torec_post, put_torec_stmt with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c.v,
   SHA-256 b82a83ddf2eb914b41398140b353b611c04d12a3af68cb94d9196116442dc8c6; the end of the image is a variable or a
   field, not a number; a contract that is stated only; names of files that are joined now; comments added or reworded.
   *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c.v,
   SHA-256 8b0ddd6e12e81c8d6873c1befaf4b10f318da8752b94641be155990b9f773a09; with the module paths of this target. *)
(** * Contracts of
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m,
    ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the family's
    symbol record [SY] and, where the builds differ, parameters ([fr] a frame size, [k<n>]
    a numeral that lies in a section but is no symbol's address); the sentences about the image that the contract uses
    are stated over the same.
    Framework: OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Specs.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More.
Import MemAnd3More.Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More.
Import RegsEquivAnd2More.Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  KitCore_general
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.
Import ListNotations.
Local Coercion zw : Z >-> bv.

Module putA.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition AQUAR_Q : Z := (AsanS.s__ZN6__asanL8instanceE SY + 728)%Z.
  Definition AQ_MAX : Z := (AsanS.s__ZN6__asanL8instanceE SY + 792)%Z.
End B1.
Section B2.
  Local Open Scope Z_scope.
  Definition AFLAGS : Z := (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY).
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
End B2.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition putA_post (sp gp tp s7 s8 s9 s10 s11 ra s0 s1 s2 s3 s4 s5 s6 a2 a3 : word) (F : bvmap 5 word) (fc : bv 32)
      (t hm n lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
      ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                    (Z_to_bv 64 (AsanS.s__ZN6__asanL8instanceE SY + 728)%Z) (Z_to_bv 64 (t + 80))
                    (Z_to_bv 64 (hm + 16)) (Z_to_bv 64 (rup n 8)) (Z_to_bv 64 253) (Z_to_bv 64 0) a4 a5 a6 a7
                    (Z_to_bv 64 n) a3 a2 (Z_to_bv 64 hm) (Z_to_bv 64 (2^20)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m SY + 392)%Z) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp + -80)
      /\ rw_cells segs m' (bv_unsigned sp + -80) [C8 a2; C8 a3; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Definition putA_c : Prop :=
    forall (t hm n : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : amem) (lo stb b1 ctx : Z),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 80 ->
    mem_inv segs m ->
    a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 (t + 80) -> a4 = Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
    rw_cells segs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
    rw_cells segs m (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY) [C8 (Z_to_bv 64 AFLAGS)] ->
    rw_cells segs m (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY + 44)%Z [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
    rw_cells segs m hm [C1 (Z_to_bv 8 stb); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)] ->
    0 <= n <= Q_MAX -> AIMG_HI <= hm -> hm + 16 <= ATOP ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG hm 16 ->
    evtF segs RNG (putA_post sp gp tp s7 s8 s9 s10 s11 ra s0 s1 s2 s3 s4 s5 s6 a2 a3 F fc t hm n lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m SY)) fc None m (seg_rom segs)).
End B3.
End Img.
End putA.

Module put_tail.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Import BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition AFLAGS : Z := (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY).
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
  Definition AIMG_LO : Z := 0x10000.
  Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
End B1.
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition poison_cells (m : amem) : Prop :=
       rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                                 C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]
    /\ rw_cells segs m (AsanS.g__ZN14__interception11real_memsetE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN14__interception11real_memsetE SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_memcpyE SY) [C8 (Z_to_bv 64 (AsanS.s_memcpy SY)); C8 (Z_to_bv 64 (AsanS.s_memset SY))]
    /\ rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]
    /\ rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL17can_poison_memoryE SY) [C1 (Z_to_bv 8 1)]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 120)%Z [C8 (Z_to_bv 64 18446744073709551615)].
End B2.
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ablk (lo hi : Z) : Prop := (AIMG_HI <= lo /\ hi <= KLS) \/ (0x10007fff8000 <= lo /\ hi <= ATOP).
End B3.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B5.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ek_pre (ek : enq_kind) (RNG : footprint) (t nb lst n hm : Z) (m : amem) : Prop :=
    match ek with
    | EkAppend nx bsz cnt hs cnt24 maxc csz stj =>
           0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)]
        /\ 0 <= cnt < 1021 /\ 0 <= bsz /\ bsz + n < 2^63 /\ 0 <= nx < 2^64
        /\ u64arr segs m (lst + 24) hs /\ length hs = Z.to_nat cnt
        /\ (exists bs, rw_cells segs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (8192 - 24 - 8 * cnt)) bs])
        /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP /\ (t + 4096 <= lst \/ lst + 8192 <= t) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
        /\ rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] /\ rw_cells segs m (t + 2784) [C8 stj]
        /\ rng RNG lst 8192
    | EkNew full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs =>
           (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
                      /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP
                      /\ u64arr segs m (lst + 24) hs /\ length hs = 1021%nat
                      /\ rng RNG lst 8192
            else nb = 0 /\ lst = 0)
        /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 32)%Z [C8 (Z_to_bv 64 spacebeg)]
        /\ rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz]
        /\ u32arr segs m (t + 2128 + 16) chunks /\ length chunks = 16%nat
        /\ 0 < cnt24 <= 16 /\ nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw /\ bv_unsigned idxw < 2^32
        /\ rw_cells segs m (t + 2784) [C8 stj]
        /\ b = spacebeg + 24 * 2^32 + 16 * bv_unsigned idxw
        /\ (exists bs, rw_cells segs m b [CB (Z.to_nat 8192) bs])
        /\ 0 < spacebeg /\ 0x10007fff8000 <= b /\ b + 8192 <= ATOP
        /\ (t + 4096 <= b \/ b + 8192 <= t) /\ (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) /\ (b + 8192 <= lst \/ lst + 8192 <= b)
        /\ (hm + 16 <= b \/ b + 8192 <= hm) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
        /\ rng RNG b 8192
    end.
  Definition dk_pre (ek : enq_kind) (g : gqd) (RNG : footprint) (t lst hm qb' : Z) (m : amem) : Prop :=
       rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 880)%Z [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 888)%Z [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))]
    /\ 0 <= g_nb g < 2^62 /\ 0 <= g_qb g /\ 0 <= g_fst g < 2^64 /\ 0 <= g_lst g < 2^64
    /\ if g_drain g then
            Q_CACHE < qb' /\ g_qb g + qb' <= Q_MAX
         /\ (if g_full g then 0 < g_nb g /\ rw_cells segs m (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <= g_lst g /\ g_lst g + 8192 <= ATOP
                            /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ (hm + 16 <= g_lst g \/ g_lst g + 8 <= hm)
                            /\ (lst + 8192 <= g_lst g \/ g_lst g + 8192 <= lst) /\ (ek_b ek lst + 8192 <= g_lst g \/ g_lst g + 8192 <= ek_b ek lst)
                            /\ rng RNG (g_lst g) 8192
             else g_nb g = 0 /\ g_lst g = 0)
       else qb' <= Q_CACHE.
  Definition ek_post (ek : enq_kind) (t lst hm n : Z) (m' : amem) : Prop :=
    match ek with
    | EkAppend nx bsz cnt hs cnt24 maxc csz stj =>
           rw_cells segs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
        /\ u64arr segs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
        /\ (exists bs, rw_cells segs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs])
        /\ rw_cells segs m' (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] /\ rw_cells segs m' (t + 2784) [C8 stj]
    | EkNew full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs =>
           rw_cells segs m' (t + 2128) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
        /\ (exists stj' : word, rw_cells segs m' (t + 2784) [C8 stj'])
        /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
        /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
        /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
        /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] /\ u64arr segs m' (lst + 24) hs else True)
    end.
  Definition dk_post (g : gqd) (nb' fst' lst' qb' : Z) (m' : amem) : Prop :=
       rw_cells segs m' (AsanS.s__ZN6__asanL8instanceE SY + 880)%Z [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ if g_drain g then
            rw_cells segs m' (AsanS.s__ZN6__asanL8instanceE SY + 888)%Z [C8 (Z_to_bv 64 (g_nb g + nb')); C8 (Z_to_bv 64 (if g_full g then g_fst g else fst'));
                                  C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 (g_qb g + qb'))]
         /\ (if g_full g then rw_cells segs m' (g_lst g) [C8 (Z_to_bv 64 fst')] else True)
       else rw_cells segs m' (AsanS.s__ZN6__asanL8instanceE SY + 888)%Z [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))].
  Definition put_tail_post (ek : enq_kind) (g : gqd)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (t hm n nb fst0 lst qb b1 actx lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
                (lst, lst + qsz lst); (ek_b ek lst, ek_b ek lst + 8192);
                ((AsanS.s__ZN6__asanL8instanceE SY + 880)%Z, (AsanS.s__ZN6__asanL8instanceE SY + 880)%Z + 4); ((AsanS.s__ZN6__asanL8instanceE SY + 888)%Z, (AsanS.s__ZN6__asanL8instanceE SY + 888)%Z + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup n 8))))]
      /\ rw_cells segs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
      /\ rw_cells segs m' (t + 80) (tcache_post g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n))
      /\ ek_post ek t lst hm n m'
      /\ dk_post g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n) m'.
  Definition put_tail_c : Prop :=
    forall (ek : enq_kind) (g : gqd) (t hm lst : Z) RNG
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo : Z) (sjunk : list byte),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
    mem_inv segs m ->
    a0 = Z_to_bv 64 (AsanS.s__ZN6__asanL8instanceE SY + 728)%Z -> a1 = Z_to_bv 64 (t + 80) -> a2 = Z_to_bv 64 (t + 208) -> a4 = Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
    rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 792)%Z [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
    rw_cells segs m (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY) [C8 (Z_to_bv 64 AFLAGS)] ->
    rw_cells segs m (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY + 44)%Z [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
    poison_cells m ->
    rw_cells segs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)] ->
    1 <= n <= Q_MAX -> 0 <= b1 < 256 -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
    rw_cells segs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
    rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
    0 <= nb < 2^62 -> 0 <= qb -> qb + n + 8192 < 2^62 -> 0 <= fst0 < 2^64 -> 0 <= lst < 2^64 ->
    BothRuntimeState_general2And3More.ABase_general.ABase.sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16
      <= t \/ t + 4096 <= hm) ->
    ek_pre ek RNG t nb lst n hm m ->
    dk_pre ek g RNG t lst hm (qb + ek_delta ek n) m ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG (shad (hm + 16)) (shlen (rup n 8)) ->
    iclr t 4096 ->
    evtF segs RNG (put_tail_post ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n nb fst0 lst qb b1 actx lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m SY)) fc None m (seg_rom segs)).
End B5.
End Img.
End put_tail.

Module put_to_refill.
Import BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition AFLAGS : Z := (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY).
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
  Definition AIMG_LO : Z := 0x10000.
  Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
End B1.
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition poison_cells (m : amem) : Prop :=
       rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                                 C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]
    /\ rw_cells segs m (AsanS.g__ZN14__interception11real_memsetE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN14__interception11real_memsetE SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_memcpyE SY) [C8 (Z_to_bv 64 (AsanS.s_memcpy SY)); C8 (Z_to_bv 64 (AsanS.s_memset SY))]
    /\ rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]
    /\ rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL17can_poison_memoryE SY) [C1 (Z_to_bv 8 1)]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 120)%Z [C8 (Z_to_bv 64 18446744073709551615)].
End B2.
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ablk (lo hi : Z) : Prop := (AIMG_HI <= lo /\ hi <= KLS) \/ (0x10007fff8000 <= lo /\ hi <= ATOP).
End B3.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B4.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition put_to_refill_post (full : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 a3 : word) (F : bvmap 5 word) (fc : bv 32)
      (t hm n lo lst nx bsz : Z) (hs : list word) (m : amem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) m' (j0 : list byte),
      ms' = MS (mkR (Z_to_bv 64 (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY + 340)%Z) (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2
                    (Z_to_bv 64 (t + 2128)) (Z_to_bv 64 (t + 208))
                    (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (t + 2128)) (Z_to_bv 64 (AsanS.s__ZN6__asanL8instanceE SY)) (Z_to_bv 64 K_BATCH_CLASS) a4 a5 a6 a7
                    (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a3 (Z_to_bv 64 n) (Z_to_bv 64 Q_CACHE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m SY)) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8))]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp + -144)
      /\ rw_cells segs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup n 8))))]
      /\ rw_cells segs m' (bv_unsigned sp + -80) [C8 a2; C8 a3; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      /\ rw_cells segs m' (bv_unsigned sp + -144)
           [CB 8 j0; C8 (Z_to_bv 64 hm); C8 a2; C8 a3; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (t + 80)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asanL8instanceE SY + 728)%Z); C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m SY + 420)%Z)]
      /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] /\ u64arr segs m' (lst + 24) hs else True).
  Definition put_to_refill_c : Prop :=
    forall (full : bool) (t hm lst : Z) RNG
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo nx bsz : Z) (maxc csz : word) (hs : list word) (sjunk : list byte),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
    mem_inv segs m ->
    a0 = Z_to_bv 64 (AsanS.s__ZN6__asanL8instanceE SY + 728)%Z -> a1 = Z_to_bv 64 (t + 80) -> a2 = Z_to_bv 64 (t + 208) -> a4 = Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
    rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 792)%Z [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
    rw_cells segs m (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY) [C8 (Z_to_bv 64 AFLAGS)] ->
    rw_cells segs m (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY + 44)%Z [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
    poison_cells m ->
    rw_cells segs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)] ->
    1 <= n <= Q_MAX -> 0 <= b1 < 256 -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
    rw_cells segs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
    rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
    0 <= nb < 2^62 -> 0 <= lst < 2^64 ->
    BothRuntimeState_general2And3More.ABase_general.ABase.sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16
      <= t \/ t + 4096 <= hm) ->
    (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
               /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP
               /\ u64arr segs m (lst + 24) hs /\ length hs = 1021%nat /\ rng RNG lst 8192
     else nb = 0 /\ lst = 0) ->
    rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
    (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) -> (hm + 16 <= lst \/ lst + 8192 <= hm) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG (shad (hm + 16)) (shlen (rup n 8)) ->
    iclr t 4096 ->
    evtF segs RNG (put_to_refill_post full ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 a3 F fc t hm n lo lst nx bsz hs m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m SY)) fc None m (seg_rom segs)).
End B4.
End Img.
End put_to_refill.

Module put_torec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Import BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Definition AFLAGS : Z := (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY).
  Definition AIMG_HI : Z := (@img_top (AsanS.top SY)).
  Definition AIMG_LO : Z := 0x10000.
  Definition iclr (a n : Z) : Prop := 4096 <= a /\ (a + n <= AIMG_LO \/ AIMG_HI <= a).
End B1.
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition poison_cells (m : amem) : Prop :=
       rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                                 C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]
    /\ rw_cells segs m (AsanS.g__ZN14__interception11real_memsetE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN14__interception11real_memsetE SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_memcpyE SY) [C8 (Z_to_bv 64 (AsanS.s_memcpy SY)); C8 (Z_to_bv 64 (AsanS.s_memset SY))]
    /\ rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]
    /\ rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL17can_poison_memoryE SY) [C1 (Z_to_bv 8 1)]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 120)%Z [C8 (Z_to_bv 64 18446744073709551615)].
End B2.
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ablk (lo hi : Z) : Prop := (AIMG_HI <= lo /\ hi <= KLS) \/ (0x10007fff8000 <= lo /\ hi <= ATOP).
End B3.
Section B4.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ek_pre (ek : enq_kind) (RNG : footprint) (t nb lst n hm : Z) (m : amem) : Prop :=
    match ek with
    | EkAppend nx bsz cnt hs cnt24 maxc csz stj =>
           0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)]
        /\ 0 <= cnt < 1021 /\ 0 <= bsz /\ bsz + n < 2^63 /\ 0 <= nx < 2^64
        /\ u64arr segs m (lst + 24) hs /\ length hs = Z.to_nat cnt
        /\ (exists bs, rw_cells segs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (8192 - 24 - 8 * cnt)) bs])
        /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP /\ (t + 4096 <= lst \/ lst + 8192 <= t) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
        /\ rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] /\ rw_cells segs m (t + 2784) [C8 stj]
        /\ rng RNG lst 8192
    | EkNew full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs =>
           (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
                      /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP
                      /\ u64arr segs m (lst + 24) hs /\ length hs = 1021%nat
                      /\ rng RNG lst 8192
            else nb = 0 /\ lst = 0)
        /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 32)%Z [C8 (Z_to_bv 64 spacebeg)]
        /\ rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz]
        /\ u32arr segs m (t + 2128 + 16) chunks /\ length chunks = 16%nat
        /\ 0 < cnt24 <= 16 /\ nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw /\ bv_unsigned idxw < 2^32
        /\ rw_cells segs m (t + 2784) [C8 stj]
        /\ b = spacebeg + 24 * 2^32 + 16 * bv_unsigned idxw
        /\ (exists bs, rw_cells segs m b [CB (Z.to_nat 8192) bs])
        /\ 0 < spacebeg /\ 0x10007fff8000 <= b /\ b + 8192 <= ATOP
        /\ (t + 4096 <= b \/ b + 8192 <= t) /\ (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) /\ (b + 8192 <= lst \/ lst + 8192 <= b)
        /\ (hm + 16 <= b \/ b + 8192 <= hm) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
        /\ rng RNG b 8192
    end.
  Definition ek_post (ek : enq_kind) (t lst hm n : Z) (m' : amem) : Prop :=
    match ek with
    | EkAppend nx bsz cnt hs cnt24 maxc csz stj =>
           rw_cells segs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
        /\ u64arr segs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
        /\ (exists bs, rw_cells segs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs])
        /\ rw_cells segs m' (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] /\ rw_cells segs m' (t + 2784) [C8 stj]
    | EkNew full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs =>
           rw_cells segs m' (t + 2128) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
        /\ (exists stj' : word, rw_cells segs m' (t + 2784) [C8 stj'])
        /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
        /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
        /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
        /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] /\ u64arr segs m' (lst + 24) hs else True)
    end.
End B4.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B5.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition AQUAR_Q : Z := (AsanS.s__ZN6__asanL8instanceE SY + 728)%Z.
End B5.
Section B7.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition dk_preC (ek : enq_kind) (g : gqd) (RNG : footprint) (t lst hm qb' : Z) (m : amem) : Prop :=
       g_drain g = true
    /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 880)%Z [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 888)%Z [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))]
    /\ 0 <= g_nb g < 2^62 /\ 0 <= g_qb g /\ 0 <= g_fst g < 2^64 /\ 0 <= g_lst g < 2^64
    /\ Q_CACHE < qb' /\ Q_MAX < g_qb g + qb' /\ g_qb g + qb' < 2^63
    /\ (if g_full g then 0 < g_nb g /\ rw_cells segs m (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <= g_lst g /\ g_lst g + 8192 <= ATOP
                       /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ (hm + 16 <= g_lst g \/ g_lst g + 8 <= hm)
                       /\ (lst + 8192 <= g_lst g \/ g_lst g + 8192 <= lst) /\ (ek_b ek lst + 8192 <= g_lst g \/ g_lst g + 8192 <= ek_b ek lst)
                       /\ rng RNG (g_lst g) 8192
        else g_nb g = 0 /\ g_lst g = 0).
  Definition put_frame (cbc cbs s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
    [C8 cbc; C8 cbs; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Definition dk_postC (g : gqd) (nb' fst' lst' qb' : Z) (m' : amem) : Prop :=
       rw_cells segs m' (AsanS.s__ZN6__asanL8instanceE SY + 880)%Z [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m' (AsanS.s__ZN6__asanL8instanceE SY + 888)%Z [C8 (Z_to_bv 64 (g_nb g + nb')); C8 (Z_to_bv 64 (if g_full g then g_fst g else fst'));
                                   C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 (g_qb g + qb'))]
    /\ (if g_full g then rw_cells segs m' (g_lst g) [C8 (Z_to_bv 64 fst')] else True).
  Definition put_torec_post (ek : enq_kind) (g : gqd)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 : word) (F : bvmap 5 word) (fc : bv 32)
      (t hm n nb fst0 lst qb b1 actx lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 xs0 xs1 xs2 xs3 xs4 xs5 xs6 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
      ms' = MS (mkR (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m SY + 220)%Z) (Z_to_bv 64 (bv_unsigned sp - 80)) gp tp t0 t1 t2 xs0 xs1
                    (Z_to_bv 64 AQUAR_Q) (Z_to_bv 64 Q_MIN) (Z_to_bv 64 (t + 208)) a3 a4 a5 a6 a7 xs2 xs3 xs4 xs5 xs6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ SY)) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
                (lst, lst + qsz lst); (ek_b ek lst, ek_b ek lst + 8192);
                ((AsanS.s__ZN6__asanL8instanceE SY + 880)%Z, (AsanS.s__ZN6__asanL8instanceE SY + 880)%Z + 4); ((AsanS.s__ZN6__asanL8instanceE SY + 888)%Z, (AsanS.s__ZN6__asanL8instanceE SY + 888)%Z + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp - 80)
      /\ rw_cells segs m' (bv_unsigned sp - 80) (put_frame (Z_to_bv 64 (t + 208)) a3 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells segs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup n 8))))]
      /\ rw_cells segs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
      /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
      /\ ek_post ek t lst hm n m'
      /\ dk_postC g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n) m'.
  (* Stated, not proved: no proof of this library uses it. *)
  Definition put_torec_c : Prop := forall (ek : enq_kind) (g : gqd) (t hm lst : Z) RNG
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo : Z) (sjunk : list byte),
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
    mem_inv segs m ->
    a0 = Z_to_bv 64 (AsanS.s__ZN6__asanL8instanceE SY + 728)%Z -> a1 = Z_to_bv 64 (t + 80) -> a2 = Z_to_bv 64 (t + 208) -> a4 = Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
    rw_cells segs m (AsanS.s__ZN6__asanL8instanceE SY + 792)%Z [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
    rw_cells segs m (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY) [C8 (Z_to_bv 64 AFLAGS)] ->
    rw_cells segs m (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY + 44)%Z [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
    poison_cells m ->
    rw_cells segs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)] ->
    1 <= n <= Q_MAX -> 0 <= b1 < 256 -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
    rw_cells segs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
    rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
    0 <= nb < 2^62 -> 0 <= qb -> qb + n + 8192 < 2^62 -> 0 <= fst0 < 2^64 -> 0 <= lst < 2^64 ->
    BothRuntimeState_general2And3More.ABase_general.ABase.sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16
      <= t \/ t + 4096 <= hm) ->
    ek_pre ek RNG t nb lst n hm m ->
    dk_preC ek g RNG t lst hm (qb + ek_delta ek n) m ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG (shad (hm + 16)) (shlen (rup n 8)) ->
    iclr t 4096 ->
    evtF segs RNG (put_torec_post ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc t hm n nb fst0 lst qb b1 actx lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m SY)) fc None m (seg_rom segs)).
End B7.
End Img.
End put_torec.
