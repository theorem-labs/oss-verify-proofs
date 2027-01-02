(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AFreeStore.v (release lines
   20-25, 28-41, 43-74, 76-84, 86-87, 89-102, 104-114, 116-133, 135-142, 144, 146-161, 163-176, 178-182, 184-185,
   187-193, 205-1200, 1202; addresses written as Symbols names), AFreeMid.v (release lines 20-23, 25-33, 51-64, 68-76,
   84-117, 120-151, 153-184, 196-552; addresses written as Symbols names), AFreeStoreR.v (release lines 20-25, 28-41,
   43-49, 51-55, 57-61, 63-67, 69-98, 110-138, 141-189, 201-1028; addresses written as Symbols names), F_amalloc_pre.v
   (release lines 25-46, 48-218), F_amalloc_preS.v (release lines 25-46, 48-218), F_amalloc_tailg.v (release lines
   18-26, 74-76, 90-94, 96-113, 115-295; addresses written as Symbols names), ARepStoreG.v (release lines 19-22, 25-41,
   44-53, 60-62, 64-66, 68-70, 72-75, 77-82, 84-89, 91-97, 99-103, 106-134, 136-145, 147-153, 158-177, 186-628),
   ARepInit_kit.v (release lines 16-38, 41-64, 85-89, 91-95, 97-105, 107-112, 114-119, 121-124, 126-135, 137-148,
   150-160, 162-163, 165-172, 174-186, 189, 191, 193-194, 196-207, 209-224, 226-236, 259-265, 267-268, 270-271, 273-282,
   284-290, 292-298, 300-306, 321-336, 344-353); in the 8 modules made from release files, these sentences that the
   release texts do not have: 30 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in all 8 modules); 41 Local redefinitions that set the
   tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release
   bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 8 other Local redefinitions, of
   transport_chunks, each with the body that a release file gives that tactic, but with names in each body written with
   a longer module path in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 97
   lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section variables
   that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all stay; in
   those modules, besides the Requires of ZArithSel, 152 Require, Import and Export sentences that the release texts do
   not have (57 Import sentences of modules of the merged ck/ files (for example Import C8_5.ASecFacts); 52 release
   sentences with some of their names only; 32 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 7 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 4 Requires of lib/Symbols.v), in place of 43 of theirs; besides the cited lines,
   the modules with cited lines copy word for word these lines of the same release files (each release line counted
   once): 39 lines of Require and Import sentences; 57 lines of Section, Variable, Variables, Hypothesis and End
   sentences; 3 lines of Let definitions; 8 lines of Unset sentences; 8 lines of Open Scope sentences; and 86 lines of
   Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 11 release lines
   whose only change is white space (line breaks or indentation), 9 whose only change, apart from white space, is that
   numbers are written as Symbols names, and 31 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (31 lines of Require
   sentences). *)
(* Modified by Theorem Labs, 2026-12: 23 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 8 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the lemmas KG_ctx, KG_t, KG_res and KG_obj name, for each
   written range, the one hypothesis that keeps it apart, with the tactics kpre_store and kws of that file; the tactic
   kind of the section KindsG starts with kpre_store too, through the new tactic kpre, in place of its own first step;
   the disjointness goals of store_prim use lia_d1 of that file, which first gives lia at most one "or" hypothesis,
   after its d1_flat has split the "and" hypotheses; in mid_kit the proof that the call's writes miss the fake stack
   names the hypotheses for each range, with krange of ck/CellLia.v, in place of trying five fixed sets of hypotheses in
   turn; each of store_free and store_freeR splits the cases of the list block and of the global list only for the goals
   that name them, after the goal is split, with kfact_cases of ck/CellLia.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_6.v, SHA-256
   8eff6b382c2bf360095792de45f630dcfbdb1beab0f49a3beca9a30d51dc29ec; items without data of ck/C8_6.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_6_facts.v,
   SHA-256 106b0cc0ed0abff2a706a1672f7b6d8162d69776dc77bc32fa404c4fad20e053; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from C8_6
   (F_amalloc_tailg, ARepStoreG). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_5.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  BothStatementsAndWalkKit BothRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C78_general3And7More.

Module F_amalloc_tailg.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr AsanCtrl AsanEmbed BImg BothRuntimeState_general2And3More.ABase_general.ABase
    ATypes C8_Iface.ABase
  AGen.G_ADepotIface BothRuntimeState.ADepot_iface Cells Common.PropExec RegsEquivAnd2More.Frame
    MachineStepsAndNumberGoals.Step
  MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem C78_general3And7More.C7_4_general.F_aalloc2g RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Section WithDepot.
Context {rc : runConstT}.
Variable DI : ADepotIface.
Local Notation malloc_W L sp t c AB UB PG pgw n :=
  ([(bv_unsigned sp - 4096, bv_unsigned sp); (t + 208 + c * 80, t + 208 + c * 80 + 4); (t + 2784, t + 2792);
    (t + 2800, t + 3168); (t + 3168, t + 3169); (UB - 16, UB + n); (AB, AB + 16);
    (shad UB, shad UB + shlen (n - n mod 8)); (PG, PG + pgw);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) (only parsing).
Definition malloc_post_gen (L : alayout) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n t c cnt AB UB PG pgw lo b1 : Z) (maxc csz : word) (uj : list byte) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (sj' : list word) (stj' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 UB) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch (malloc_W L sp t c AB UB PG pgw n) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ 0 < id < 2^31
    /\ rw_cells bsegs m' (t + 208 + c * 80) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ rw_cells bsegs m' (t + 2784) [C8 stj']
    /\ u64arr bsegs m' (t + 2800) sj' /\ length sj' = 46%nat
    /\ rw_cells bsegs m' (t + 3168) [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m' (UB + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 (Z.lor (Z.land (hdr_b1_mid b1) 243) 0)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)]
    /\ rw_cells bsegs m' UB [CB (Z.to_nat n) (repeat (Z_to_bv 8 0xbe) (Z.to_nat (Z.min n 4096)) ++ skipn (Z.to_nat (Z.min n 4096)) uj)]
    /\ (16 < rz_size n -> rw_cells bsegs m' AB [C8 (Z_to_bv 64 0xCC6E96B9CC6E96B9); C8 (Z_to_bv 64 (UB + -16))])
    /\ rw_cells bsegs m' (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))]
    /\ (n mod 8 <> 0 -> rw_cells bsegs m' PG [C1 (Z_to_bv 8 (n mod 8))])
    /\ ADEPOT DI L m'.
End WithDepot.
End F_amalloc_tailg.

Module ARepStoreG.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.ExecF AsanCtrl_data.AsanCtrl AsanCtrl AsanEmbed BImg
    BothRuntimeState_general2And3More.ABase_general.ABase
  BothStatementsAndWalkKit.AMalloc_iface ATypes C8_Iface.ABase BothRuntimeState.ADepot_iface
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep BothRuntimeState.ALayout
    C8_Iface.AHeapP C8_5.F_amalloc_arep
  F_amalloc_tailg RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Section CANSEC1.
Context {rc : runConstT}.
Definition store_prim_stmt (DI : ADepotIface) (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop)
    (CI : list (Z * Z)) : Prop :=
  forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (n lo c cnt k b1 : Z) (maxc csz : word) (uj : list byte),
  let S := size_of_class c in let AB := aslot_addr L c k in let UB := AB + rz_size n in let PG := shad UB + shlen (n - n mod 8) in
  alayout_ok L -> arng L RNG st -> AREP (AH DI AQ ASEC AFK) L st X m -> ablocks L st X LB -> AFK L LB m ->
  1 <= n -> is_primary n = true -> class_id (needed_size n) = c -> c_count (get_cls st c) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k -> busy_of X c k = None -> 0 <= k < ndist st c ->
  maxc = Z_to_bv 64 (max_count st c) -> csz = Z_to_bv 64 S -> 0 <= b1 < 256 ->
  ATOP <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  (16 < rz_size n -> junk_at m (AB + 16) (rz_size n - 32)) ->
  junk_at m (UB + n) (S - rz_size n - n) ->
  fill_at m (shad AB + 1) (shlen (rz_size n) - 1) 0xfa ->
  fill_at m (PG + (if n mod 8 =? 0 then 0 else 1)) (shlen S - shlen (rz_size n) - shlen (n - n mod 8) - (if n mod 8 =? 0 then 0 else 1)) 0xfa ->
  junk_at m (al_t L + 2768) 16 -> junk_at m (al_t L + 2792) 8 ->
  forall ms',
    malloc_post_gen DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (al_t L) c cnt AB UB PG (if n mod 8 =? 0 then 0 else 1) lo b1 maxc csz uj m ms' ->
    amalloc_post CI (AHEAP_P (AH DI AQ ASEC AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m
      (set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st))
         (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)), Some (a_next st)) RNG ms'.
End CANSEC1.
End ARepStoreG.
