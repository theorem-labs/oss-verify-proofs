(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AExit.v (lines 23, 78, 93-95, 97-104, 106-115, 117-118, 121-134, 137-140, 143-163: mem, MDTOR_DEPTH, MDTOR_W, module_dtor_post, module_dtor_stmt and 3 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (lines 18-19: z64, RTP); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (line 18: amem); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit.v (lines 18, 20-24, 28-30, 32-39, 41-50, 52, 54, 125-131, 133-145: AFUNCS_ON_EXIT, AATX_CALL, AAEF_GUARD, AAEF_INCB, AATX and 9 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/exit_c.v, SHA-256
   4d3e49b323ce0f94b5c123cae83e3d1cc1461b5b8427e226d1aeb3ead66e0260; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/exit_c.v,
   SHA-256 d12e88653ececad589507e5a4e6f0edc21e14b50b91c9dc32e781faf7e781e6a; with the module paths of this target. *)
(** * Contracts of exit, ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and [k1] to [k6], the bounds of the three ranges of shadow memory that ASan's
    module destructor may write ((k1, k2), (k3, k4) and (k5, k6) in [MDTOR_W]); the sentences about the image that
    the contract uses are stated over the same.
    Framework: OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import StackLayout.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Specs.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From stdpp Require Import gmap.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_Iface_general2And3More.
Import ListNotations.
Import ITree.Exc.
Local Coercion zw : Z >-> bv.
(* a parameter that stands for a nat numeral (a byte count) *)
Local Coercion Z.to_nat : Z >-> nat.

Module aexit_prefix.
Import C8_Iface_general2And3More.AExit_general.AExit.
Section Img.
Context (segs : list Segment) (SY : AsanS.t) (k1 k2 k3 k4 k5 k6 : Z).
Local Open Scope Z_scope.
Notation mem := (word -> option byte).
Local Open Scope Z_scope.
Notation z64 := (Z_to_bv 64 0) (only parsing).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Local Open Scope Z_scope.
Notation RTP := (AsanS.s____environ SY + 208)%Z%Z (only parsing).
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B1.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition AATX : Z := (AsanS.s_finished_atexit SY).
  Definition AATX_CALL : Z := (AsanS.s_call SY).
  Definition ACOV_HOOK : Z := (AsanS.s___sanitizer_cov_dump SY).
  Definition atx_cells1 (m : amem) : Prop :=
       rw_cells segs m AATX [C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m (AATX + 4) [C4 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AATX + 8) [C4 (Z_to_bv 64 1)]
    /\ rw_cells segs m (AATX + 16) [C8 (Z_to_bv 64 (AATX + 24))]
    /\ rw_cells segs m (AATX + 24) [C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AATX + 32) [C8 (Z_to_bv 64 AATX_CALL)]
    /\ rw_cells segs m (AATX + 288) [C8 (Z_to_bv 64 ACOV_HOOK)].
  Definition AAEF_GUARD : Z := (AsanS.s_oft_exit_guard SY).
  Definition atx_cells2 (m : amem) : Prop :=
       rw_cells segs m AATX [C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m (AATX + 4) [C4 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AATX + 8) [C4 (Z_to_bv 64 2)]
    /\ rw_cells segs m (AATX + 16) [C8 (Z_to_bv 64 (AATX + 24))]
    /\ rw_cells segs m (AATX + 24) [C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (AATX + 32) [C8 (Z_to_bv 64 AATX_CALL)]
    /\ rw_cells segs m (AATX + 288) [C8 (Z_to_bv 64 ACOV_HOOK)]
    /\ rw_cells segs m (AATX + 40) [C8 (Z_to_bv 64 AATX_CALL)]
    /\ rw_cells segs m (AATX + 296) [C8 (Z_to_bv 64 AAEF_GUARD)].
  Definition AAEF_INCB : Z := (AsanS.s_oft_in_callback SY).
  Definition atx_cellsR (m : amem) : Prop := atx_cells2 m /\ rw_cells segs m AAEF_INCB [C1 (Z_to_bv 8 0)].
  Definition atx_exit (m : amem) : Prop := atx_cells1 m \/ atx_cellsR m.
  Definition ALIBC : Z := (AsanS.s___libc SY).
  Definition ACOV_FLAG : Z := (AsanS.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE SY).
  Definition funcs_on_exitA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (AATX, AATX + 24)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
  Definition AFUNCS_ON_EXIT : Z := (AsanS.s___funcs_on_exit SY).
  Definition funcs_on_exit_specA_stmt : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (cdt thr sec : byte) (tm1 : word),
      stk segs m lo (bv_unsigned sp) ->
      atx_exit m ->
      rw_cells segs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
      rw_cells segs m ACOV_FLAG [C1 (Z_to_bv 8 0)] ->
      mem_inv segs m ->
      (lo <= bv_unsigned sp - 48)%Z -> (KHIGH <= lo)%Z ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG ->
      evtF segs RNG (funcs_on_exitA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 AFUNCS_ON_EXIT) fc None m (seg_rom segs)).
End B1.
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition MDTOR_W : list (Z * Z) :=
    [((AsanS.s____asan_globals_registered SY), (AsanS.s___do_init___initialized SY)); ((AsanS.s_allow_after_dynamic_init SY + 64)%Z, (AsanS.s_allow_after_dynamic_init SY + 72)%Z); (k1, k2); (k3, k4); (k5, k6)]%Z.
  Definition aexit_prefix_post (sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo code t : Z) (ra : word) (m : mem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR (Z_to_bv 64 (AsanS.s_exit SY + 108)%Z) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 RTP) t0 t1 t2 (Z_to_bv 64 code) s1
                   a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AsanS.s___stdio_exit SY)) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 48 - 1024, bv_unsigned sp); ((AsanS.s_exit_exit_lock SY), (AsanS.s_exit_exit_lock SY + 4)%Z); ((AsanS.s_finished_atexit SY), (AsanS.s_finished_atexit SY + 24)%Z); ((AsanS.s___do_fini___finalized SY), (AsanS.s___do_fini___finalized SY + 1)%Z);
                ((AsanS.s____asan_globals_registered SY), (AsanS.s___do_init___initialized SY)); ((AsanS.s_allow_after_dynamic_init SY + 64)%Z, (AsanS.s_allow_after_dynamic_init SY + 72)%Z); (k1, k2); (k3, k4); (k5, k6)]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp + -16)
      /\ rw_cells segs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
      /\ rw_cells segs m' (AsanS.s____environ SY + 40)%Z [C4 (Z_to_bv 64 t)]
      /\ rw_cells segs m' (AsanS.s_exit_exit_lock SY) [C4 (Z_to_bv 64 t)]
      /\ rw_cells segs m' (AsanS.s___do_fini___finalized SY) [C1 (Z_to_bv 8 1)].
  Definition module_dtor_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 1024, bv_unsigned sp); ((AsanS.s____asan_globals_registered SY), (AsanS.s___do_init___initialized SY)); ((AsanS.s_allow_after_dynamic_init SY + 64)%Z, (AsanS.s_allow_after_dynamic_init SY + 72)%Z); (k1, k2); (k3, k4); (k5, k6)]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp).
  Definition module_dtor_stmt (PRE : mem -> Prop) : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
      PRE m ->
      stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - MDTOR_DEPTH) -> (KHIGH <= lo) ->
      mem_inv segs m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W ->
      evtF segs RNG (module_dtor_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AsanS.s_asan_module_dtor SY)) fc None m (seg_rom segs)).
  Definition AEXIT_W1 (sp : Z) : list (Z * Z) :=
    [(sp - 48 - MDTOR_DEPTH, sp); ((AsanS.s_exit_exit_lock SY), (AsanS.s_exit_exit_lock SY + 4)%Z); ((AsanS.s_finished_atexit SY), (AsanS.s_finished_atexit SY + 24)%Z); ((AsanS.s___do_fini___finalized SY), (AsanS.s___do_fini___finalized SY + 1)%Z)]%Z.
End B2.
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Variable PRE : mem -> Prop.
  Definition aexit_prefix_c : Prop :=
    forall (MDTOR : module_dtor_stmt PRE) (PRE_frame : forall sp m m', PRE m -> (KHIGH <= sp - 48 - MDTOR_DEPTH)%Z -> munch (AEXIT_W1 sp) m m' -> wmono segs m m' -> PRE m') (FOE : funcs_on_exit_specA_stmt),
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : mem) (lo : Z) (code t : Z) (cdt thr sec : byte) (tm1 dso : word),
    PRE m ->
    stk segs m lo (bv_unsigned sp) ->
    rw_cells segs m (AsanS.s____environ SY + 40)%Z [C4 (Z_to_bv 64 t)] ->
    rw_cells segs m (AsanS.s_exit_exit_lock SY) [C4 z64] ->
    rw_cells segs m (AsanS.s___libc SY) [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    atx_exit m ->
    rw_cells segs m (AsanS.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE SY) [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m (AsanS.g__ZL7preinit SY) [C8 (Z_to_bv 64 (AsanS.s__ZL7preinit SY)); C8 (Z_to_bv 64 (AsanS.x_fini_array SY))] ->
    rw_cells segs m (AsanS.x_fini_array SY) [C8 (Z_to_bv 64 (AsanS.s_asan_module_dtor SY)); C8 (Z_to_bv 64 (AsanS.s___do_fini SY))] ->
    rw_cells segs m (AsanS.s___do_fini___finalized SY) [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m (AsanS.g___cxa_finalize SY) [C8 (Z_to_bv 64 (AsanS.s___cxa_finalize SY)); C8 z64] ->
    rw_cells segs m (AsanS.s___dso_handle SY) [C8 dso] ->
    mem_inv segs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < (2^22))%Z -> (lo <= bv_unsigned sp - 48 - MDTOR_DEPTH)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W ->
    evtF segs RNG (aexit_prefix_post sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo code t ra m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AsanS.s_exit SY)) fc None m (seg_rom segs)).
End B3.
End Img.
End aexit_prefix.
