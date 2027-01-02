(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2BIface.v, SHA-256
   689c02d70c9fe421024dd0487cb32cfa75ca4d604492a24e624cbcc34233a5e5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2BIfaceS.v, SHA-256
   61c96ed0bc3243a9c47f88464016ac1d606a5d7d8b308c1d4a2815fd43397dc9 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/AdlUBIface.v, SHA-256
   67e25c9fa6ca613d59529aed4c8e6b26f18ffed6de7d05ff2e92d9bdafd44d7a; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2BIfaceAnd2More.v, SHA-256
   fb088ade63c41ec45ae5b9862ee89e0e23fc8e63b82017cbbe319368067e6ce3; 3 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U2IfaceAnd2More.v, SHA-256
   3fcc39913be44a329aba0cf16650064d8a5be9ea52bc27eed28b00008f7566aa and
   projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U1B/U2BIface.v, SHA-256
   3a4d659f3d80cf5c94da8b9b156e6c243ef96f7a726d5495231e1519156822e8; with the module paths, addresses and sizes of this
   target; the harness may hold a fake stack frame of class 0 when inflate asks for one, as in the second file, and
   class 1 is gone. *)
(* 3 modules, each named after the file that it was; other files name them U2IfaceAnd2More.<module>: U2BIface,
   U2BIfaceS, AdlUBIface. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More LiaTuning ZifyLit
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More Harness.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells AProtoAnd2More ABase BothStatementsAndWalkKit BothRuntimeState_factsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  AsanStatementsAndWalkKit_general C8_Iface_general KitCore_general AsanMemset_code_generalAndC8_2_general2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AArrAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More STRW_memsetAndRunDraw.

Module U2BIface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import BothRuntimeState_general2And3More.ABase_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface
  C8_Iface_general.ABase
  KitCore_general.ABase
  BothStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_general.AUri_kit BothRuntimeState_factsAnd2More.BothStatementsAndWalkKit_facts.AUri_kit
  BothStatementsAndWalkKit.AUri_kit.
Import U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation rng_aimg_sh RNG := (rng RNG 0x7fffa000 0xcde00).

Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.U2AIface.
Section CANSEC1. Context {rc : runConstT}.
Definition AVERSION : Z := 0x22760.
Definition AGOT_SUAR : Z := 0xd1388.
Definition ASUAR : Z := 0xd9b40.
Definition AGOT_ZCALLOC : Z := 0xd1948.
Definition ASM0 : Z := 0x487a0.
Definition ASM2 : Z := 0x48914.

Definition RA_INIT_ZALLOC : Z := 0x8dc18.

Definition INIT_STACK : Z := 112 + 4096.

Definition rt_suar (m : amem) : Prop := rw_cells bsegs m ASUAR [C4 (Z_to_bv 64 1)].

Definition u2_img (m : amem) : Prop :=
     rw_cells bsegs m AGOT_SUAR [C8 (Z_to_bv 64 ASUAR)]
  (* the second conjunct is True at 1.4, as in the twin U2AIface. 1.3.1 inflateInit_ loaded zcalloc / zcfree from GOT
     words at AGOT_ZCALLOC; the 1.4 combined inflateInit_ forms them pc-relative (auipc + add), and the 1.4 image does
     not hold these words. The conjunct is kept, as True, so every (GSU & GZC) pattern still parses. *)
  /\ True.

(* the 1.4 version string is "1.4" + NUL (4 bytes), so its partial-granule shadow byte is 4 (1.3.1: "1.3.1" + NUL, 6);
   as the twin U2AIface *)
Definition ver_sh (m : amem) : Prop := shadow_bytes m 2147468524 2147468525 (fun _ => 4).

Definition u2_tabsh (m : amem) : Prop :=
     shadow_bytes m 2147469580 2147469836 (fun _ => 0) /\ shadow_bytes m 2147469900 2147469916 (fun _ => 0)
  /\ shadow_bytes m 2147468552 2147468556 (fun _ => 0) /\ shadow_bytes m 2147468556 2147468557 (fun _ => 6)
  /\ shadow_bytes m 2147469532 2147469539 (fun _ => 0) /\ shadow_bytes m 2147469539 2147469540 (fun _ => 6)
  /\ shadow_bytes m 2147469544 2147469551 (fun _ => 0) /\ shadow_bytes m 2147469551 2147469552 (fun _ => 6)
  /\ shadow_bytes m 2147469556 2147469564 (fun _ => 0) /\ shadow_bytes m 2147469568 2147469576 (fun _ => 0).

Section Stmts.
Variable AI : AMallocIface.
Notation CI := (aci AI).

Variable fflag : alayout -> Z -> Z -> Z.
Variable rng_fs : alayout -> footprint -> Prop.
Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.

Notation FB2 F := (mkABlock (ABFake 2) F 256).

Hypothesis AI_fake_flag : forall L RNG st LB m cls F N,
  AHEAP AI L RNG st LB m -> In (mkABlock (ABFake cls) F N) LB ->
  rw_cells bsegs m (fflag L cls F) [C1 (Z_to_bv 8 1)] /\ rng RNG (fflag L cls F) 1
  /\ ablk (fflag L cls F) (fflag L cls F + 1) /\ fflag L cls F + 1 <= ATOP
  /\ (forall b, In b LB -> fflag L cls F + 1 <= ab_addr b \/ ab_addr b + ab_size b <= fflag L cls F)
  /\ ~ in_ranges CI (fflag L cls F).
Hypothesis AI_fake_release : forall L RNG st LB m cls F N,
  AHEAP AI L RNG st (mkABlock (ABFake cls) F N :: LB) m ->
  AHEAP AI L RNG st LB (write_to_mem m (wa (fflag L cls F)) [Z_to_bv 8 0]).

Definition sm_post (cls SIZE : Z) (shw : list cell) (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (st : astate) (LB : list ablock) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (F : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (j0 j1 j2 : word) (junk : list byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 F) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ aheap_pres CI LB (bv_unsigned sp) m m'
    /\ AHEAP AI L RNG st (mkABlock (ABFake cls) F SIZE :: LB) m'
    /\ F mod SIZE = 0 /\ ablk F (F + SIZE) /\ F + SIZE <= ATOP
    /\ rw_cells bsegs m' F [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (SIZE - 32)) junk; C8 (Z_to_bv 64 (fflag L cls F))]
    /\ rw_cells bsegs m' (shad F) shw
    /\ rng RNG F SIZE /\ rng RNG (shad F) (SIZE / 8).

Definition sm_stmt (ENTRY cls SIZE : Z) (shw : list cell) (NOLIVE : list ablock -> Prop) : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
  AHEAP AI L RNG st LB m ->
  NOLIVE LB ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - SM_STACK ->
  bv_unsigned sp <= al_top L ->
  tp = Z_to_bv 64 ATP ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_fs L RNG ->
  evtF bsegs RNG (sm_post cls SIZE shw L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 ENTRY) fc None m (seg_rom bsegs)).

Notation Z64 := (C8 (Z_to_bv 64 0)).
Definition no_live (cls : Z) (LB : list ablock) : Prop := forall F n, ~ In (mkABlock (ABFake cls) F n) LB.
Definition atmost1_c2 (LB : list ablock) : Prop :=
  forall F1 n1 F2 n2, In (mkABlock (ABFake 2) F1 n1) LB -> In (mkABlock (ABFake 2) F2 n2) LB -> F1 = F2.

Definition atmost1_c0 (LB : list ablock) : Prop :=
  forall F1 n1 F2 n2, In (mkABlock (ABFake 0) F1 n1) LB -> In (mkABlock (ABFake 0) F2 n2) LB -> F1 = F2.
Definition SM0_stmt : Prop := sm_stmt ASM0 0 64 [Z64] atmost1_c0.
Definition SM2_stmt : Prop := sm_stmt ASM2 2 256 [Z64; Z64; Z64; Z64] atmost1_c2.


Definition strm_home (LB : list ablock) (Fu Zs : Z) : Prop :=
  In (FB2 Fu) LB /\ Zs = Fu + 32 /\ Fu mod 256 = 0 /\ ablk Fu (Fu + 256).
Definition strm_sh (RNG : footprint) (m : amem) (Fu Zs : Z) : Prop :=
  shadow_bytes m (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14) (fun _ => 0)
  /\ rng RNG Zs 112
  /\ wr_at bsegs m (shad Fu) 32 /\ rng RNG (shad Fu) 32.

Definition state_sh (RNG : footprint) (m : amem) (S : Z) : Prop :=
  shadow_bytes m (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0)
  /\ rng RNG S 7176 /\ rng RNG (Z.shiftr S 3 + 2147450880) 897.

Definition client_agree (LB : list ablock) (SP : Z) (WR : list (Z * Z)) (m m' : amem) : Prop :=
  magree bsegs (fun a => aclient_addr CI LB SP a /\ ~ in_ranges WR a) m m'.

Definition init_post (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (s : APS) (LB : list ablock) (Zs lo : Z) (m : amem)
    (next_in avail_in next_out avail_out data_type reserved p1 p2 p3 : word)
    (r : option AsanCtrl.aptr) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG RNG' /\
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ aps_rest s' = aps_rest s
    /\ client_agree LB (bv_unsigned sp) [(Zs, Zs + 112)] m m'
    /\ match r with
       | None => False
       | Some p => exists S (check len off ext lb db ncode nlen ndist have sane_pad : word) (jarr : list byte) (was pad : word),
           AHEAP AI L RNG' (aps_m s') (HB p S 7176 :: LB) m'
           /\ S mod 16 = 0 /\ ablk S (S + 7176)
           /\ rw_cells bsegs m' Zs (strm_cells next_in avail_in (Z_to_bv 64 0) next_out avail_out (Z_to_bv 64 0) (Z_to_bv 64 0)
                                      (Z_to_bv 64 S) (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE) (Z_to_bv 64 0)
                                      (* zlib 1.4's inflateResetKeep sets strm->data_type = 0 (1.3.1 kept the caller's
                                         value). The binder data_type stays. *)
                                      (Z_to_bv 64 0)
                                      (Z_to_bv 64 1) reserved p1 p2 p3)
           /\ rw_cells bsegs m' S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 16180) (Z_to_bv 64 0) (Z_to_bv 64 5) (Z_to_bv 64 0)
                                      (Z_to_bv 64 (-1)) (Z_to_bv 64 32768) check (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 15)
                                      (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                                      len off ext (Z_to_bv 64 (S + 1384)) (Z_to_bv 64 (S + 1384)) lb db ncode nlen ndist have
                                      (Z_to_bv 64 (S + 1384)))
           /\ rw_cells bsegs m' (S + 168) [CB (Z.to_nat 6992) jarr]
           /\ rw_cells bsegs m' (S + 7160) (itail_cells (Z_to_bv 64 1) (Z_to_bv 64 (-1)) was pad)
       end.

Definition inflateInit_stmtA : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem)
         (s : APS) (LB : list ablock) (Fu Zs lo : Z) (tr : list Z)
         (next_in avail_in total_in next_out avail_out total_out msg state opaque data_type adler reserved p1 p2 p3 : word),
  AHEAP AI L RNG (aps_m s) LB m ->
  strm_home LB Fu Zs -> strm_sh RNG m Fu Zs ->
  rw_cells bsegs m Zs (strm_cells next_in avail_in total_in next_out avail_out total_out msg state
                                  (Z_to_bv 64 0) (Z_to_bv 64 0) opaque data_type adler reserved p1 p2 p3) ->
  u2_img m -> ver_sh m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - INIT_STACK ->
  bv_unsigned sp mod 16 = 0 ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 Zs -> a1 = Z_to_bv 64 AVERSION -> a2 = Z_to_bv 64 112 ->
  4096 <= bv_unsigned ra ->
  bv_unsigned sp + 16 < al_top L ->
  In [AMALLOC_PC; RA_INIT_ZALLOC] (al_U L) ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG ->
  aps_ok L s ->
  implMA RNG (amalloc_M 7176) s
         (init_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc s LB Zs lo m
                    next_in avail_in next_out avail_out data_type reserved p1 p2 p3)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (Z_to_bv 64 A_INFLATEINIT) fc None m (seg_rom bsegs)).

Definition RA_END_ZFREE_W : Z := 0x94bec.
Definition RA_END_ZFREE_S : Z := 0x94c1c.
Definition END_STACK : Z := 64 + 4096.

Definition end_post (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (s : APS) (LB' : list ablock) (Zs lo : Z) (m : amem)
    (next_in avail_in total_in next_out avail_out total_out msg opaque data_type adler reserved p1 p2 p3 : word)
    (r : unit) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG RNG' /\
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ aps_rest s' = aps_rest s
    /\ client_agree LB' (bv_unsigned sp) [(Zs, Zs + 112)] m m'
    /\ AHEAP AI L RNG' (aps_m s') LB' m'
    /\ rw_cells bsegs m' Zs (strm_cells next_in avail_in total_in next_out avail_out total_out msg (Z_to_bv 64 0)
                                        (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE) opaque data_type adler reserved p1 p2 p3).

Definition inflateEnd_stmtA (withwin : bool) : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem)
         (s : APS) (LB : list ablock) (Fu Zs S Wd lo : Z) (pw ps : AsanCtrl.aptr) (mode : Z)
         (next_in avail_in total_in next_out avail_out total_out msg opaque data_type adler reserved p1 p2 p3 : word)
         (last wrap havedict flags dmax check total head wbits wsize whave wnext hold bits
          length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word),
  AHEAP AI L RNG (aps_m s) LB m ->
  strm_home LB Fu Zs -> strm_sh RNG m Fu Zs ->
  In (HB ps S 7176) LB ->
  (if withwin then In (HB pw Wd 32768) LB else Wd = 0) ->
  rw_cells bsegs m Zs (strm_cells next_in avail_in total_in next_out avail_out total_out msg (Z_to_bv 64 S)
                                  (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE) opaque data_type adler reserved p1 p2 p3) ->
  rw_cells bsegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head wbits wsize whave wnext
                                   (Z_to_bv 64 Wd) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next) ->
  16180 <= mode <= 16211 ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - END_STACK ->
  bv_unsigned sp mod 16 = 0 ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 Zs ->
  bv_unsigned sp + 16 < al_top L ->
  (if withwin then In [AFREE_PC; RA_END_ZFREE_W] (al_U L) else True) -> In [AFREE_PC; RA_END_ZFREE_S] (al_U L) ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG ->
  aps_ok L s ->
  implMA RNG (free_all afree_M (if withwin then [pw; ps] else [ps])) s
         (end_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc s
                   (if withwin then lb_remove ps (lb_remove pw LB) else lb_remove ps LB) Zs lo m
                   next_in avail_in total_in next_out avail_out total_out msg opaque data_type adler reserved p1 p2 p3)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (Z_to_bv 64 A_INFLATEEND) fc None m (seg_rom bsegs)).

End Stmts.
End CANSEC1.
End U2BIface.

Module U2BIfaceS.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import C8_Iface_general.ABase KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_general.AUri_kit BothRuntimeState_factsAnd2More.BothStatementsAndWalkKit_facts.AUri_kit
  BothStatementsAndWalkKit.AUri_kit.
Import U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj U2BIface.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition uw_next (wsize wnext whave copy : Z) : Z * Z :=
  let wn := if wsize =? 0 then 0 else wnext in
  let wh := if wsize =? 0 then 0 else whave in
  if 32768 <=? copy then (0, 32768)
  else let dist := Z.min (32768 - wn) copy in
       if copy - dist =? 0
       then ((if wn + dist =? 32768 then 0 else wn + dist), (if wh <? 32768 then wh + dist else wh))
       else (copy - dist, 32768).

Section CANSEC1. Context {rc : runConstT}.
Definition RA_UW_ZALLOC : Z := 0x94680.
Definition UW_STACK : Z := 112 + 4096.

Definition outbuf_ok (m : amem) : Prop :=
  (exists obs, rw_cells bsegs m A_OUTBUF [CB (Z.to_nat 262144) obs])
  /\ shadow_bytes m (Z.shiftr A_OUTBUF 3 + 2147450880) (Z.shiftr A_OUTBUF 3 + 2147450880 + 32768) (fun _ => 0)
  /\ wr_at bsegs m (shad A_OUTBUF) 32768.

Section Stmts.
Variable AI : AMallocIface.
Notation CI := (aci AI).

Definition outbuf_client : Prop := exists iv, In iv CI /\ fst iv <= A_OUTBUF /\ A_OUTBUF + 262144 <= snd iv.

Definition uw_post_core (L : alayout) (RNG' : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (st' : astate) (LB' : list ablock) (S Wd Zs lo : Z) (m : amem) (LB : list ablock)
    (mode : Z) (last wrap havedict flags dmax check total head hold bits
     length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word)
    (wn' wh' : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (wbytes' : list byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ client_agree AI LB (bv_unsigned sp) [(S + 68, S + 96); (Wd, Wd + 32768)] m m'
    /\ AHEAP AI L RNG' st' LB' m'
    /\ rw_cells bsegs m' S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                        (Z_to_bv 64 32768) (Z_to_bv 64 wh') (Z_to_bv 64 wn')
                                        (Z_to_bv 64 Wd) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next)
    /\ rw_cells bsegs m' Wd [CB (Z.to_nat 32768) wbytes'].

Definition updatewindow_old_stmtA : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem)
         (st : astate) (LB : list ablock) (Fu Zs S Wd lo : Z) (pw ps : AsanCtrl.aptr) (mode cout copy wn wh : Z)
         (next_in avail_in total_in next_out avail_out total_out msg opaque data_type adler reserved p1 p2 p3 : word)
         (last wrap havedict flags dmax check total head hold bits
          length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word) (wbytes : list byte),
  AHEAP AI L RNG st LB m ->
  strm_home LB Fu Zs -> strm_sh RNG m Fu Zs ->
  In (HB ps S 7176) LB -> In (HB pw Wd 32768) LB ->
  rw_cells bsegs m Zs (strm_cells next_in avail_in total_in next_out avail_out total_out msg (Z_to_bv 64 S)
                                  (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE) opaque data_type adler reserved p1 p2 p3) ->
  rw_cells bsegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                   (Z_to_bv 64 32768) (Z_to_bv 64 wh) (Z_to_bv 64 wn)
                                   (Z_to_bv 64 Wd) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next) ->
  rw_cells bsegs m Wd [CB (Z.to_nat 32768) wbytes] ->
  outbuf_ok m ->
  0 <= copy <= cout -> cout <= 262144 -> 0 <= wn < 32768 -> 0 <= wh <= 32768 ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - UW_STACK ->
  bv_unsigned sp mod 16 = 0 -> bv_unsigned sp + 16 < al_top L ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 Zs -> a1 = Z_to_bv 64 (A_OUTBUF + cout) -> a2 = Z_to_bv 64 copy ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG ->
  evtF bsegs RNG (uw_post_core L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB S Wd Zs lo m LB
                               mode last wrap havedict flags dmax check total head hold bits
                               length offset extra lencode distcode lenbits distbits ncode nlen ndist have next
                               (fst (uw_next 32768 wn wh copy)) (snd (uw_next 32768 wn wh copy)))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 A_UPDATEWINDOW) fc None m (seg_rom bsegs)).

Definition uw_new_post (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (s : APS) (LB : list ablock) (S Zs lo : Z) (m : amem)
    (mode : Z) (last wrap havedict flags dmax check total head hold bits
     length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word) (copy : Z)
    (r : option AsanCtrl.aptr) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG RNG' /\ aps_rest s' = aps_rest s /\
    match r with
    | None => False
    | Some pw => exists Wd,
        Wd mod 16 = 0 /\ ablk Wd (Wd + 32768)
        /\ uw_post_core L RNG' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (aps_m s') (HB pw Wd 32768 :: LB) S Wd Zs lo m LB
                        mode last wrap havedict flags dmax check total head hold bits
                        length offset extra lencode distcode lenbits distbits ncode nlen ndist have next
                        (fst (uw_next 0 0 0 copy)) (snd (uw_next 0 0 0 copy)) ms'
    end.

Definition updatewindow_new_stmtA : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem)
         (s : APS) (LB : list ablock) (Fu Zs S lo : Z) (ps : AsanCtrl.aptr) (mode cout copy : Z) (tr : list Z)
         (next_in avail_in total_in next_out avail_out total_out msg opaque data_type adler reserved p1 p2 p3 : word)
         (last wrap havedict flags dmax check total head whave wnext hold bits
          length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word),
  AHEAP AI L RNG (aps_m s) LB m ->
  strm_home LB Fu Zs -> strm_sh RNG m Fu Zs ->
  In (HB ps S 7176) LB ->
  outbuf_client ->
  rw_cells bsegs m Zs (strm_cells next_in avail_in total_in next_out avail_out total_out msg (Z_to_bv 64 S)
                                  (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE) opaque data_type adler reserved p1 p2 p3) ->
  rw_cells bsegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                   (Z_to_bv 64 0) whave wnext
                                   (Z_to_bv 64 0) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next) ->
  outbuf_ok m ->
  0 <= copy <= cout -> cout <= 262144 ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - UW_STACK ->
  bv_unsigned sp mod 16 = 0 ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 Zs -> a1 = Z_to_bv 64 (A_OUTBUF + cout) -> a2 = Z_to_bv 64 copy ->
  bv_unsigned sp + 16 < al_top L ->
  In [AMALLOC_PC; RA_UW_ZALLOC] (al_U L) ->
  rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG ->
  aps_ok L s ->
  implMA RNG (amalloc_M 32768) s
         (uw_new_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc s LB S Zs lo m
                      mode last wrap havedict flags dmax check total head hold bits
                      length offset extra lencode distcode lenbits distbits ncode nlen ndist have next copy)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (Z_to_bv 64 A_UPDATEWINDOW) fc None m (seg_rom bsegs)).

End Stmts.
End CANSEC1.
End U2BIfaceS.

Module AdlUBIface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ADL_STACK : Z := 176.

Section CANSEC1. Context {rc : runConstT}.

Definition adl_postU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (FR : bvmap 5 word) (fc : bv 32) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (res : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - ADL_STACK, bv_unsigned sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).

Definition adler32_stmtU : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A v : Z) (bs : list Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - ADL_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m ->
  a0 = Z_to_bv 64 adler -> 0 <= adler < 2^64 ->
  a1 = Z_to_bv 64 A -> 1 <= A -> A + Z.of_nat (length bs) <= lo ->
  a2 = Z_to_bv 64 v -> 0 <= v < 2^64 -> v mod 2^32 = Z.of_nat (length bs) ->
  bytes_at bsegs m A (map (Z_to_bv 8) bs) -> Forall (fun b => 0 <= b < 256) bs ->
  unpoisoned m A (A + Z.of_nat (length bs)) ->
  rng RNG A (Z.of_nat (length bs)) ->
  (A < A + Z.of_nat (length bs) -> rng RNG (shad A) (shad (A + Z.of_nat (length bs) - 1) + 1 - shad A)) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF bsegs RNG (adl_postU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 A_ADLER32) fc None m (seg_rom bsegs)).

Definition adler32_null_stmtU : Prop :=
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - ADL_STACK -> KHIGH <= lo ->
  rt_got m -> rt_shbase m ->
  a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 0 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF bsegs RNG (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
       ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                FR (ret_pc ra) fc None m' (seg_rom bsegs)
       /\ munch [(bv_unsigned sp - ADL_STACK, bv_unsigned sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
       /\ stk bsegs m' lo (bv_unsigned sp))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 A_ADLER32) fc None m (seg_rom bsegs)).
End CANSEC1.
End AdlUBIface.
