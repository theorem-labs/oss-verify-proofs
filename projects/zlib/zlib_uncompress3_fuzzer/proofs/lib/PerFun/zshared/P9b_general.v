(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: the walk of __malloc_alloc_meta, and the walks of __munmap, __mprotect and __mmap
   with the brk nodes of __malloc_alloc_meta, written once for the plain and UBSan builds, over their code facts (each
   build's addresses and kit definitions as section variables, each kit theorem that a walk uses as a section hypothesis
   with its statement, memcpy_spec and sysret_spec over their contract files' posts, lemmas and definitions renamed
   with the prefix p9_), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_A.v
   (lines 23-26, 30-36, 44-63, 65-72, 74-75, 77-165: ram_fp, ram_fp_stack, ram_fp_ctx, ram_fp_region, ram_fp_meta,
   ram_fp_area, ram_fp_same, ram_ret_post, ram_frame, ram_tail, ram_b0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 62-68, 73-79, 81-86,
   88-95, 119-131, 133-134, 211-221, 283-288, 411-419, 709-748: the bodies of rsecw, rctx_head_cells; parts of the
   bodies of rmrep_ctx, rmrep_globals, rarea_rep, rmrep_areas, rregions_wf, rmrep; the statements of rmrep_meta_chunk,
   rarea_lr_lo, rarea_conc, rmrep_transport_high);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 26-32, 55-61,
   74-116, 118-204, 347-357, 425-427, 457-481: the body of rrepfoot; the statements of rrw_cells_agree,
   rmrep_transport_unowned, rmrep_put_meta_frame, rmeta_slot_bounds, rpres_except_of_munch_cov, rmrep_ctx_frameW);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 300-307, 309-315,
   363-366: the bodies of rauxv_list, rauxv_ok; the statements of rpres_except_trans, rpres_except_mono);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A3.v (lines 82-97: the
   statement of rconc_meta_inj); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_memcpy.v
   (lines 450-466: the statement of memcpy_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_fp.v (lines 296-306: the
   statement of rregion_facts); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_K.v
   (lines 30-39, 42-107, 110-140, 143-175: the statements of rrw_cells_of_zeros, rmrep_set_area_next, rmrep_new_area,
   rfresh_page_avoids); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_A.v (lines
   27-30, 32-37, 39-46: adapted from the Ltacs rmeta_open, rmeta_close, rmeta_chunk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_C.v (lines 22-30: adapted from
   the Ltac rmeta_close2); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_F.v (lines
   25-55, 57-68, 70-80: ram_disp_fin, ram_to_mprotect, ram_mp_ok0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_G.v (lines 24-42, 44-65, 67-93,
   95-156: ram_disp_dead, ram_to_mmap, ram_mm_fail, ram_mm_ok);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_E.v (lines 24-49, 51-63, 65-74,
   76-86, 88-97, 99-312: rmemcpy_callZ3, ru64s_read, rrw_cells_app_split, rrw_cells_app_join, ram_entry_post,
   ram_entry); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_H.v (lines 25-44,
   46-73, 76-100, 102-118, 120-141, 143-161, 163-201, 203-221, 223-243: ram_disp_untried, ram_disp_live, ram_bu_mid,
   ram_bu_ok, ram_b_store, ram_bl_ok, ram_brk_dead, ram_bl_fail, ram_bu_fail);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_C.v (lines 28-121, 123-266:
   ram_carve2, ram_carve_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_D.v
   (lines 22-24, 27-167, 169-198, 200-214: ctx_cells_cbn, ram_deq, ram_take_walk, ram_disp0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/SysStepF.v (lines 164-173: adapted from
   the Ltac sys_nret_raw); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_mm_syscalls.v
   (lines 33-78, 80-90, 109-159, 161-162, 188-271, 287-337, 346-354, 356-369: rmunmap_spec, rmprotect_args,
   rmprotect_spec, land_ones64, rmmap_anon_spec, rmmap_fixed_spec, ram_brk0_node, ram_brk_node_at);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v (lines 84-86: the statement of
   ref_ro_addr_false); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_syscalls.v (lines
   31-56: the statement of sysret_spec), at theorem-labs/oss-verify-proofs@07c9dc0b0c67;
   and copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_C.v (lines 23-27:
   the Local redefinition of simpl_sizes); projects/zlib/checksum_fuzzer/proofs/lib/zshared/SysPShared.v (the Local
   redefinitions of StepF.post_call, StepF.step, step_ecall, sys_nret and
   if_cases; the statement of sysret_ok_spec); lia on goals with no variable and no evar replaced by a boolean
   computation over their numerals (Local Ltac zg9); Local aliases for the tactics sys_mem_unmaps, sys_mem_write and
   sys_nret_raw, renamed in SysStepF; its Local ::= of sys_nret_raw now names sys_nret_raw_SysStepF. *)
(* Modified by Theorem Labs, 2026-12: 19 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: in p9_ram_entry the walk is made once for both kernels up to the entry after
   AT_RANDOM, and the case split on the CONFIG_RSEQ pair comes there; before, the whole walk was made twice; 1 comment
   is removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   22 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_ntf_H.v, SHA-256
   5085ff83732a9acb60abd4d5330f262b7ab43cf467adc745ee90b26f32ee65b8 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9b.v, SHA-256
   62d687cadc1a653834c74cb0f7129ba725b0038044fdeb555336dc8fe90fb24f; 2 files joined in one, each a module with its old
   name; items without data of asan_agrees_alloc_forced_only/Malloc/F_ntf_H.v; items without data of zshared/P9b.v. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P9b_generalAndF_ntf_H_general.v, SHA-256
   13e40a1b16d2024f955b3bc59a5633e639c7c33b6b8837baac2deedc2a0a9aaa and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/HeapAllocMeta_AmDAndAmE.v,
   SHA-256 ad48f896a18118eb9c3e90e0211b6358695cb5bec92c453997a76c0bebd756fd; one module of it, as a file of its own;
   items that other files hold now left out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P9b_general.v,
   SHA-256 8cdd66971cb48e5ad0dccd63ddff11263965bc630735179a4eb9ff0018beb41a; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from P9b (P9b). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.Fs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals Cells LiaTuning MemAnd3More ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  F_malloc_free.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module P9b.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu F_malloc_free MallocAnd3More.Malloc LinuxProcessSemantics.LinuxProcessSem.Fs
    Plain.RunDraw Cells
  MachineStepsAndNumberGoals.Step ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section P9AM.
Variables (segs : list Segment).
Lemma p9_rrw_cells_app_split : forall m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof using segs.
  ltac2:(PinC.pin_clear [@segs]).
  intros m A cs1 cs2 H. split; [eapply rw_cells_prefix; exact H|].
  destruct H as [[WF B] W].
  apply cells_wf_app in WF. destruct WF as [WF1 WF2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B. destruct B as [_ B2]. rewrite cells_bytes_length in B2 by exact WF1.
  split; [split; [exact WF2 | exact B2] |].
  rewrite cells_size_app in W. eapply wr_at_sub; [exact W | lia | lia].
Qed.
End P9AM.
(* computes the context's fields after its setters *)
Ltac ctx_cells_cbn :=
  cbn [ctx set_head upd_ctx s_ctx set_free_meta_head set_avail_meta set_avail_meta_count c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
       c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
End P9b.
