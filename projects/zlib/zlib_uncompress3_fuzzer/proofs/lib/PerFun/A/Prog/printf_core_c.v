(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_printf_iface.v (lines 24, 26-28, 30, 33-39, 41, 43-48, 50-51, 53, 55-64, 66-90, 197-204, 206-224: mem, OUT_DEPTH, PC_DEPTH, STATIC_SPLIT, SR and 7 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (lines 20-21, 38, 59-60: GLOBALS_TOP, ssp_cells with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_syscalls.v (lines 18, 212-213: got_ssp, ssp_guard with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-31: rt_got, rt_got_ric, rt_shbase, rt_inited, rt_layout and 4 more); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/Stdio_kit.v (lines 19, 27-34, 62-63, 65-66, 124-127: ashenv, hull64, shclean, rclean, rrng and 1 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadF.v (lines 17, 112-113, 116-117, 119-120: M, postF, implAM with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AProto.v (lines 19, 24-26, 44, 46-57, 83: fp_bw, MAP_NORESERVE, fstepS, implS with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/Strnlen_iface.v (lines 16-18, 20-21, 38-45, 47-59: strnlen_i_entry, STRNLEN_I_DEPTH, strnlen_rl, strnlen_a_post, strnlen_a_stmt with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_printf_core_common.v (lines 374, 493-537, 540-542, 544, 546, 588-589, 591-594, 596-602, 1843-1860: ctx_all, W, SPv, hi_cells, lo_cells and 2 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_pop_arg.v (lines 22, 25-26: va_area with its section's context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; its Require of SFModel dropped. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/printf_core_c.v, SHA-256
   a6d35c77aa216b84dd075b22dc8444824c830a742f6e0381db923431e9498231; the end of the image is a variable or a field, not
   a number; offsets and lengths of one binary became fields of the record, or went to the build's own file; a contract
   that is stated only; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/A/Prog/printf_core_c.v,
   SHA-256 ba9bacf8bcd7e7d63c9f42cafb8dfaffd8d3259fa2420abeb70f3ffc0a58d487; with the module paths of this target. *)
(** * Contracts of printf_core, ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs], the
    family's symbol record [SY] and, where the builds differ, parameters ([fr] a frame size, [k<n>] a numeral
    that lies in a section but is no symbol's address); the sentences about the image that the contract uses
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
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
Import StdioAnd5More.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  Printf_model.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.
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
Import StepFAndExecF.StepF.
From LinuxProcessSemantics.LinuxProcessSem Require Import Specs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C7_3_general
  StwPShared_generalAndF_printf_iface_general KitCore_general BothRuntimeState_general2And3More.
Import ListNotations.
Import ITree.Exc.
Import Exc.
Local Coercion zw : Z >-> bv.

Module S_PRO.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Import KitCore_general.AProto BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Notation mem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Local Open Scope mspec_scope.
  Context {rc : runConstT}.
  Definition OUT_DEPTH : Z := 2368.
  Definition PC_DEPTH : Z := 5184.
End B1.
Section B2.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition GLOBALS_TOP : Z := (@img_top (AsanS.top SY)).
End B2.
Section B3.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition got_ssp := (AsanS.g___stack_chk_guard SY)%Z.
  Definition ssp_guard := (AsanS.s___stack_chk_guard SY)%Z.
End B3.
Section B4.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
    rw_cells segs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells segs m ssp_guard [C8 canary].
End B4.
Local Open Scope Z_scope.
Notation rt_got m :=
  (rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                              C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]).
Local Open Scope Z_scope.
Notation rt_got_ric m := (rw_cells segs m (AsanS.g__ZN6__asan21replace_intrin_cachedE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN6__asan21replace_intrin_cachedE SY))]).
Local Open Scope Z_scope.
Notation rt_shbase m := (rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]).
Local Open Scope Z_scope.
Notation rt_inited m := (rw_cells segs m (AsanS.s__ZN6__asanL11asan_initedE SY) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Open Scope Z_scope.
Notation rt_layout m := (rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Open Scope Z_scope.
Notation rt_real_mem m := (rw_cells segs m (AsanS.s__ZN14__interception11real_memcpyE SY) [C8 (Z_to_bv 64 (AsanS.s_memcpy SY)); C8 (Z_to_bv 64 (AsanS.s_memset SY))]).
Local Open Scope Z_scope.
Notation rt_real_printf m := (rw_cells segs m (AsanS.s__ZN14__interception12real_vprintfE SY) [C8 (Z_to_bv 64 (AsanS.s_vprintf SY)); C8 (Z_to_bv 64 (AsanS.s_vfprintf SY))]).
Local Open Scope Z_scope.
Notation rt_real_wcslen m := (rw_cells segs m (AsanS.s__ZN14__interception11real_memchrE SY) [C8 (Z_to_bv 64 (AsanS.s_memchr SY))]).
Local Open Scope Z_scope.
Notation rt_real_read m := (rw_cells segs m (AsanS.s__ZN14__interception9real_readE SY) [C8 (Z_to_bv 64 (AsanS.s_read SY))]).
Section B5.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ashenv (m : word -> option byte) : Prop :=
    rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m
    /\ rt_real_printf m /\ rt_real_wcslen m /\ rt_real_read m
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_fwriteE SY) [C8 (Z_to_bv 64 (AsanS.s_fwrite SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception12real_strnlenE SY) [C8 (Z_to_bv 64 (AsanS.s_strnlen SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_memchrE SY) [C8 (Z_to_bv 64 (AsanS.s_memchr SY))]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 80)%Z [C8 (Z_to_bv 64 4294967296)]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 248)%Z [C8 (Z_to_bv 64 0x101010101010101)].
  Definition shclean (m : word -> option byte) (lo hi RLO RHI : Z) : Prop :=
    unpoisoned m lo hi /\ hull64 lo hi RLO RHI /\ wr_at segs m (shad RLO) (shad RHI - shad RLO) /\ app_blk lo hi.
  Definition rclean (m : word -> option byte) (r : region) : Prop :=
    shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r) /\ r_lo r < r_hi r.
End B5.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B6.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition fstepS (n : node) (rsp : resp) (R R' : footprint) : Prop :=
    fstepA n rsp R R' /\
    match n with
    | NMmap addr len prot flags =>
        (Z.land flags MAP_NORESERVE = 0 ->
         prot = PROT_READ + PROT_WRITE ->
         bv_unsigned (eff_ret rsp) mod page_size = 0 ->
         rng R' (shad (bv_unsigned (eff_ret rsp))) (shlen (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))))
        /\ fp_bw R'
    | NMunmap _ _ => fp_le R R'
    | _ => True
    end.
End B6.
Local Open Scope Z_scope.
Notation implS segs RNG t Q ms := (@implF node segs (at_nodeA segs) fstepS _ RNG t Q ms).
Section B7.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Context {St : Type}.
  Local Notation M := (StdioAnd5More.Monad.M St).
  Definition postF {A} (RNG : footprint) (Q : A -> St -> machine_state -> Prop) : A * St -> footprint -> machine_state -> Prop :=
    fun p RNG' ms' => RNG' = RNG /\ Q (fst p) (snd p) ms'.
  Definition implAM {A} (RNG : footprint) (c : M A) (s : St) (Q : A -> St -> machine_state -> Prop) (ms : machine_state) : Prop :=
    implS segs RNG (c s) (epostF (postF RNG Q)) ms.
End B7.
Section B8.
  Local Open Scope Z_scope.
  Local Open Scope mspec_scope.
  Context {rc : runConstT}.
  Context {St : Type}.
  Variables (Fp B BS : Z).
  Variable RB : region.
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.
  Definition sink_flags_stmt : Prop :=
    forall m st, SINK m st -> exists fl : byte, rw_cells segs m Fp [CB 1 [fl]] /\ Z.land (bv_unsigned fl) 32 = 0.
  Local Abbreviation SR := (StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface.SR Fp B
    BS).
  Definition out_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (S : Z) (bs : list Z) (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch ((lo, bv_unsigned sp) :: SR) m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at segs m' S (zb bs).
  Definition out_stmt : Prop :=
    forall RNG (rs : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word),
      SINK m st ->
      bytes_at segs m (bv_unsigned a0) (zb bs) ->
      Forall (fun c => 0 <= c < 256) bs -> zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) ->
      a2 = Z_to_bv 64 Fp ->
      stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv segs m ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= Fp \/ Fp + 232 <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= B \/ B + BS <= bv_unsigned a0) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rs -> inreg rs (bv_unsigned a0) (zlength bs) -> rclean m RB -> inreg RB B BS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a0) (zlength bs) -> rng RNG Fp 232 -> rng RNG B BS ->
      rrng RNG rs -> rrng RNG RB ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->
      implAM RNG (OUT bs) st
            (out_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) bs lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (AsanS.s___fwritex SY)) fc None m (seg_rom segs)).
End B8.
Section B9.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition STRNLEN_I_DEPTH : Z := 4400.
  Definition strnlen_rl (n : Z) (buf : list byte) : Z :=
    match find_byte 0 (firstn (Z.to_nat n) buf) with Some j => Z.of_nat j + 1 | None => n end.
  Definition strnlen_a_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (P n : Z) (buf : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - STRNLEN_I_DEPTH, bv_unsigned sp)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ bytes_at segs m' P buf.
  Definition strnlen_i_entry : Z := (AsanS.s____interceptor_strnlen SY).
  Definition strnlen_a_stmt : Prop :=
    forall (RNG : footprint) (r : region)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (P n : Z) (buf : list byte) (lo : Z),
      a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> 0 < P -> 0 <= n < 2^64 ->
      bytes_at segs m P buf -> memchr_ok P 0 n buf ->
      mem_inv segs m -> stk segs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - STRNLEN_I_DEPTH -> KHIGH <= lo ->
      (P + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= P) ->
      ashenv m -> rclean m r -> inreg r P (strnlen_rl n buf) -> strnlen_rl n buf <= 2^40 ->
      rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG P (Z.of_nat (length buf)) -> rrng RNG r ->
      evtF segs RNG (strnlen_a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P n buf lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 strnlen_i_entry) fc None m (seg_rom segs)).
End B9.
Section B10.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition va_area (m : word -> option byte) (VA : Z) (slots : list word) : Prop :=
    bytes_at segs m VA (u64s slots).
End B10.
Section B11.
  Local Open Scope Z_scope.
  Local Open Scope mspec_scope.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Context {St : Type}.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop) (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Variables (RNG : footprint) (rstk rfmt : region).
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word) (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte) (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Local Abbreviation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e
  s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Abbreviation W := (C7_3_general.F_printf_core_common.W Fp B BS q lo AP).
  Local Abbreviation hi_cells := (C7_3_general.F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
  s10e s11e canary).
  Definition finv (m : word -> option byte) : Prop :=
    mem_inv segs m /\ munch W m0 m /\ wmono segs m0 m
    /\ rw_cells segs m (q + -112) hi_cells
    /\ stk segs m lo (q + -544)
    /\ bytes_at segs m A (zb fmt)
    /\ va_area m VA slots
    /\ rw_cells segs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells segs m ssp_guard [C8 canary].
  Definition lo_cells (pfx s2s za pl plp l10n alo ahi : word) (j128 : list byte) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 (2^16 + 2^13 + 2^11 + 2^7 + 2^3 + 2^0) (* musl's FLAGMASK *));
       C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364);
     C8 alo; C8 ahi; CB 24 j128].
  Notation SPv := (Z_to_bv 64 (q + -544)).
  (* Stated, not proved: no proof of this library uses it. *)
  Definition S_PRO_c : Prop :=
    forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (f : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      stk segs m0 lo q -> mem_inv segs m0 -> bytes_at segs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      (0 <= f < 2^64)%Z ->
      (forall (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte) (a0 a1 a2 a3 : word),
         finv m -> munch [(q + -544, q)]%Z m0 m ->
         rw_cells segs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells segs m (q + -392) [CB 24 digs] ->
         rw_cells segs m (q + -368) [CB 256 pad] ->
         evtF segs RNG Q
           (MS (mkR ra SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 nlt x15 x16 x17
                    s2e (Z_to_bv 64 0) (Z_to_bv 64 f) (Z_to_bv 64 A) s6e s7e s8e s9e (Z_to_bv 64 0) s11e x28 x29 x30 x31)
               F (Z_to_bv 64 (AsanS.s_printf_core SY + 176)%Z) fc0 None m (seg_rom segs))) ->
      evtF segs RNG Q
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 f) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 (AsanS.s_printf_core SY)) fc0 None m0 (seg_rom segs)).
End B11.
End Img.
End S_PRO.

Module printf_core1.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.ATypes.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Section Img.
Context (segs : list Segment) (SY : AsanS.t).
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Notation mem := (word -> option byte).
Section B1.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition GLOBALS_TOP : Z := (@img_top (AsanS.top SY)).
End B1.
Section B2.
  Local Open Scope bv_scope.
  Context {rc : runConstT}.
  Definition got_ssp := (AsanS.g___stack_chk_guard SY)%Z.
  Definition ssp_guard := (AsanS.s___stack_chk_guard SY)%Z.
End B2.
Section B3.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
    rw_cells segs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells segs m ssp_guard [C8 canary].
End B3.
Local Open Scope Z_scope.
Notation rt_got m :=
  (rw_cells segs m (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)); C8 (Z_to_bv 64 (AsanS.s___asan_shadow_memory_dynamic_address SY));
                              C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemBegE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan10kMidMemEndE SY)); C8 (Z_to_bv 64 (AsanS.s__ZN6__asan11kHighMemEndE SY))]).
Local Open Scope Z_scope.
Notation rt_got_ric m := (rw_cells segs m (AsanS.g__ZN6__asan21replace_intrin_cachedE SY) [C8 (Z_to_bv 64 (AsanS.s__ZN6__asan21replace_intrin_cachedE SY))]).
Local Open Scope Z_scope.
Notation rt_shbase m := (rw_cells segs m (AsanS.s___asan_shadow_memory_dynamic_address SY) [C8 (Z_to_bv 64 0x7fff8000)]).
Local Open Scope Z_scope.
Notation rt_inited m := (rw_cells segs m (AsanS.s__ZN6__asanL11asan_initedE SY) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Open Scope Z_scope.
Notation rt_layout m := (rw_cells segs m (AsanS.s__ZN6__asan11kHighMemEndE SY) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Open Scope Z_scope.
Notation rt_real_mem m := (rw_cells segs m (AsanS.s__ZN14__interception11real_memcpyE SY) [C8 (Z_to_bv 64 (AsanS.s_memcpy SY)); C8 (Z_to_bv 64 (AsanS.s_memset SY))]).
Local Open Scope Z_scope.
Notation rt_real_printf m := (rw_cells segs m (AsanS.s__ZN14__interception12real_vprintfE SY) [C8 (Z_to_bv 64 (AsanS.s_vprintf SY)); C8 (Z_to_bv 64 (AsanS.s_vfprintf SY))]).
Local Open Scope Z_scope.
Notation rt_real_wcslen m := (rw_cells segs m (AsanS.s__ZN14__interception11real_memchrE SY) [C8 (Z_to_bv 64 (AsanS.s_memchr SY))]).
Local Open Scope Z_scope.
Notation rt_real_read m := (rw_cells segs m (AsanS.s__ZN14__interception9real_readE SY) [C8 (Z_to_bv 64 (AsanS.s_read SY))]).
Section B4.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition ashenv (m : word -> option byte) : Prop :=
    rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m
    /\ rt_real_printf m /\ rt_real_wcslen m /\ rt_real_read m
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_fwriteE SY) [C8 (Z_to_bv 64 (AsanS.s_fwrite SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception12real_strnlenE SY) [C8 (Z_to_bv 64 (AsanS.s_strnlen SY))]
    /\ rw_cells segs m (AsanS.s__ZN14__interception11real_memchrE SY) [C8 (Z_to_bv 64 (AsanS.s_memchr SY))]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 80)%Z [C8 (Z_to_bv 64 4294967296)]
    /\ rw_cells segs m (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY + 248)%Z [C8 (Z_to_bv 64 0x101010101010101)].
  Definition shclean (m : word -> option byte) (lo hi RLO RHI : Z) : Prop :=
    unpoisoned m lo hi /\ hull64 lo hi RLO RHI /\ wr_at segs m (shad RLO) (shad RHI - shad RLO) /\ app_blk lo hi.
  Definition rclean (m : word -> option byte) (r : region) : Prop :=
    shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r) /\ r_lo r < r_hi r.
End B4.
Local Open Scope Z_scope.
Notation rng_aimg RNG := (rng RNG 0x10000 (AsanS.img_hi segs - AsanS.img_lo segs)).
Section B5.
  Local Open Scope Z_scope.
  Local Open Scope mspec_scope.
  Context {rc : runConstT}.
  Definition PC_DEPTH : Z := 5184.
  Definition STATIC_SPLIT : Z := AsanS.x_split SY.
  Definition printf_core1_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ ssp_cells m' canary.
  (* Stated, not proved: no proof of this library uses it. *)
  Definition printf_core1_c : Prop :=
    forall RNG (rstk rfmt : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (canary : word) (fmt : list Z),
      bytes_at segs m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
      pass1_ok fmt = true ->
      a0 = Z_to_bv 64 0 ->
      stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv segs m ->
      (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) ->
      (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= 2^64) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
      rclean m rfmt -> inreg rfmt (bv_unsigned a1) (zlength fmt) -> inreg rfmt (AsanS.x_flags SY) 9 ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a1) (zlength fmt) -> rng RNG (bv_unsigned a2) 8 ->
      rrng RNG rstk -> rrng RNG rfmt ->
      evtF segs RNG (printf_core1_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (AsanS.s_printf_core SY)) fc None m (seg_rom segs)).
End B5.
End Img.
End printf_core1.
