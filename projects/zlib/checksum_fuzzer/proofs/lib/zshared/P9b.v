(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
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
(* The walk of __malloc_alloc_meta over its code facts, in one Section over its addresses and the malloc kit's
   definitions and theorems; after it, the walks of __munmap, __mprotect and __mmap and the brk nodes of
   __malloc_alloc_meta, in two Sections of their own. Each build's Link file proves the build's lemmas about
   __malloc_alloc_meta from the first Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image
  MachineStepsAndNumberGoals SysStep Walk ITree Nodes Decode Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep Walk ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free
  F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocFacts_A MallocKit_A MallocKit_AB MallocKit_A2
  MallocKit_A3 MallocKit_B MallocKit_B3 MallocModel_B F_malloc_bigw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require F_ntf_A F_ntf_B F_ntf_C
  F_am_A F_am_K HeapAllocMeta_AmC HeapAllocMeta_AmDAndAmE F_am_H.
Import F_ntf_A F_ntf_B F_ntf_C F_am_A F_am_K HeapAllocMeta_AmC.F_am_C HeapAllocMeta_AmDAndAmE.F_am_D
  HeapAllocMeta_AmDAndAmE.F_am_E HeapAllocMeta_AmC.F_am_F HeapAllocMeta_AmC.F_am_G F_am_H.
From LinuxProcessSemantics.LinuxProcessSem Require Import Fs.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require KStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymPlain.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymPlain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import P9h.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SymTab SymCall SymRet SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require memcpy_c __syscall_ret_c.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb,
   Nat.leb, Nat.ltb), not by lia; any other goal goes to lia. *)
Local Ltac zg9_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg9_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  | |- @eq Z _ _ => apply (proj1 (Z.eqb_eq _ _)); reflexivity
  | |- (_ <= _)%nat => apply (proj1 (Nat.leb_le _ _)); reflexivity
  | |- (_ < _)%nat => apply (proj1 (Nat.ltb_lt _ _)); reflexivity
  end.
Local Ltac zg9 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg9_go else lia
  end.

(* __malloc_alloc_meta's code: 728 bytes, 182 instructions; the parameters are the record's fields *)
Definition p9_alloc_meta_items (g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect
    s____errno_location s___stack_chk_fail_local : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IA 10 g___stack_chk_guard; IL (load_word 3 18 10) g___stack_chk_guard 4; IW 0x00093503; IA 11 s___malloc_lock;
   IW 0x00a13423; IL (addi_word 19 11) s___malloc_lock 8; IW 0x0109a503; IA 11 s___libc;
   IL (addi_word 8 11) s___libc 4; IW 0x06051263;
   IW 0x00000493; IW 0x41c655b7; IW 0x00010613; IW 0x00843503; IW 0xe6d5859b; IW 0x02b605b3; IW 0x00b13023;
   IW 0x01900a13; IW 0x0200006f; IW 0x00863583; IW 0x00858593; IW 0x00010513; IW 0x00800613; IJ 1 s_memcpy;
   IW 0x00843503; IW 0x01048493; IW 0x00950633; IW 0x00063583; IW 0xfd458ee3; IW 0xfe0598e3; IW 0x00013503;
   IW 0x00100593; IW 0x00a9b423; IW 0x00b9a823; IW 0x03043403; IW 0x00001537; IW 0x00856463; IW 0x00001437;
   IW 0x0189b503; IW 0x02050a63; IW 0x00853583; IW 0x04a58063; IW 0x00053603; IW 0x00b63423; IW 0x00053583;
   IW 0x00853603; IW 0x00b63023; IW 0x0189b583; IW 0x18a59c63; IW 0x00853583; IW 0x00b9bc23; IW 0x18c0006f;
   IW 0x0289b583; IW 0x00058c63; IW 0x0209b503; IW 0xfff58593; IW 0x16c0006f; IW 0x0009bc23; IW 0x1700006f;
   IW 0x0309b503; IW 0x0a051063; IW 0x3a09b483; IW 0xfff00593; IW 0x08b48a63; IW 0x00048e63; IW 0x008484b3;
   IW 0x0d600893; IW 0x00048513; IW 0x00000073; IW 0x04950e63; IW 0x06c0006f; IW 0x00000513; IW 0x0d600893;
   IW 0xfff40593; IW 0x00000073; IW 0x40a00633; IW 0x00c5f5b3; IW 0x00141493; IW 0x00a58533; IW 0x3aa9b023;
   IW 0x009504b3; IW 0x0d600893; IW 0x00048513; IW 0x00000073; IW 0x02951a63; IW 0x3a09b503; IW 0x03200693;
   IW 0xfff00713; IW 0x00040593; IW 0x00000613; IW 0x00000793; IJ 1 s___mmap; IW 0x3a99b023; IW 0x408484b3;
   IW 0x00c45413; IW 0x0289b823; IW 0x07c0006f; IW 0x0309b503; IW 0xfff00593; IW 0x3ab9b023; IW 0x00050663;
   IW 0x0509b483; IW 0x0580006f; IW 0x0389b503; IW 0x00200593; IW 0x00a594b3; IW 0x028485b3; IW 0x02200693;
   IW 0xfff00713; IW 0xfff00a13; IW 0x00000513; IW 0x00000613; IW 0x00000793; IJ 1 s___mmap; IW 0x0f450463;
   IW 0xfff48493; IW 0x0389b583; IW 0x00c45613; IW 0x02c48633; IW 0x008504b3; IW 0x00158593; IW 0x02c9b823;
   IW 0x02b9bc23; IW 0x0499b823; IW 0xfff40513; IW 0x00957533; IW 0x08050a63; IW 0x0309b583; IW 0x00001637;
   IW 0x0489b503; IW 0x00c48633; IW 0xfff58593; IW 0x02b9b823; IW 0x04c9b823; IW 0x00050663; IW 0x00953423;
   IW 0x0080006f; IW 0x0499b023; IW 0x0089b503; IW 0x0499b423; IW 0x00a4b023; IW 0x0489b503; IW 0x06500593;
   IW 0x00b52823; IW 0x0489b503; IW 0x01850513; IW 0x06400593; IW 0x02850613; IW 0x02c9b023; IW 0x02b9b423;
   IW 0x00053423; IW 0x00053023; IW 0x00093583; IW 0x00813603; IW 0x04c59863; IW 0x03813083; IW 0x03013403;
   IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x04010113; IW 0x00008067; IW 0x00300613;
   IW 0x00048513; IW 0x00040593; IJ 1 s___mprotect; IW 0xf60500e3; IJ 1 s____errno_location; IW 0x00052503;
   IW 0x02600593; IW 0xf4b508e3; IW 0x00000513; IW 0xfadff06f; IJ 1 s___stack_chk_fail_local].

Section P9AM_RC. Context {rc : runConstT}.

(* p9_ram_frame has the body of ram_frame (module RF_am_A of the build's link (W_Plain_P9b or W_Ubsan_P9b)); it uses
   only the Context (CAN) *)
Definition p9_ram_frame (junk : list byte) (s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 junk; C8 CAN; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section P9AM.
Variables (segs : list Segment) (za : Z).
Variables (g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
           s___stack_chk_fail_local : Z).
Variables (s___stack_chk_guard s___malloc_context d_520 : Z).
Variables (img_lo img_hi img_rw img_top : Z).
Hypothesis ZCAm : code_at segs za (fill za (p9_alloc_meta_items g___stack_chk_guard s___malloc_lock s___libc
  s_memcpy s___mmap s___mprotect s____errno_location s___stack_chk_fail_local)).
Hypothesis ZOKm : items_okb za 0 (p9_alloc_meta_items g___stack_chk_guard s___malloc_lock s___libc
  s_memcpy s___mmap s___mprotect s____errno_location s___stack_chk_fail_local) = true.
Hypothesis ZRG_g___stack_chk_guard : img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x1000 <= img_hi.
Hypothesis ZRG_s___stack_chk_guard : img_lo <= s___stack_chk_guard /\ s___stack_chk_guard + 0x1000 <= img_hi.
Hypothesis ZRG_s___malloc_lock : img_lo <= s___malloc_lock /\ s___malloc_lock + 0x1000 <= img_hi.
Hypothesis ZRG_s___malloc_context : img_lo <= s___malloc_context /\ s___malloc_context + 0x1000 <= img_hi.
Hypothesis ZRG_s___libc : img_lo <= s___libc /\ s___libc + 0x1000 <= img_hi.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
(* address facts, proved in each link by computation: the lock word sits 8 bytes below the
   context, the page-size word is __libc's word at offset 48 (the code reads it from s0 = __libc), and
   the malloc globals lie in [img_rw, img_top) *)
Hypothesis ZORD : ((s___malloc_lock + 8 =? s___malloc_context) && (d_520 =? s___libc + 48)
  && (img_rw <=? s___malloc_context) && (s___malloc_context + 928 <=? img_top)
  && (img_rw <=? s___malloc_lock) && (s___malloc_lock + 4 <=? img_top) && (img_rw <=? s___libc + 3)
  && (s___libc + 4 <=? img_top) && (img_rw <=? d_520) && (d_520 + 8 <=? img_top)
  && (img_rw <=? g___stack_chk_guard) && (g___stack_chk_guard + 8 <=? img_top)
  && (img_rw <=? s___stack_chk_guard) && (s___stack_chk_guard + 8 <=? img_top))%bool = true.
Lemma p9_am_lock_ctx : s___malloc_lock + 8 = s___malloc_context.
Proof using g___stack_chk_guard s___malloc_lock s___libc s___stack_chk_guard s___malloc_context d_520 img_rw img_top
  ZORD.
  ltac2:(PinC.pin_clear [@g___stack_chk_guard; @s___malloc_lock; @s___libc; @s___stack_chk_guard; @s___malloc_context;
  @d_520; @img_rw; @img_top; @ZORD]).
  lia.
Qed.
Lemma p9_am_pg : d_520 = s___libc + 48.
Proof using g___stack_chk_guard s___malloc_lock s___libc s___stack_chk_guard s___malloc_context d_520 img_rw img_top
  ZORD.
  ltac2:(PinC.pin_clear [@g___stack_chk_guard; @s___malloc_lock; @s___libc; @s___stack_chk_guard; @s___malloc_context;
  @d_520; @img_rw; @img_top; @ZORD]).
  lia.
Qed.
(* kit definitions as Variables *)
Variable RMREP : mstate -> mem -> Prop.
Variables (RWF : mstate -> Prop) (RREPFOOT : mstate -> Z -> Prop).
Variable RPRES : (Z -> Prop) -> mem -> mem -> Prop.
Variable RCTXHEAD : mstate -> list cell.
(* rmrep's parts (each closed in the link by a projection of rmrep's body) *)
Hypothesis K_guard : forall st m, RMREP st m -> rw_cells segs m s___stack_chk_guard [C8 CAN].
Hypothesis K_got : forall st m, RMREP st m -> rw_cells segs m g___stack_chk_guard [C8 (wz s___stack_chk_guard)].
Hypothesis K_ctxhead : forall st m, RMREP st m -> rw_cells segs m s___malloc_context (RCTXHEAD st).
Hypothesis K_ctxtail : forall st m, RMREP st m -> rw_cells segs m (s___malloc_context + 912) (ctx_tail_cells st).
Hypothesis K_wf : forall st m, RMREP st m -> RWF st.
(* rmrep's page-size word (a projection of rmrep's body) *)
Hypothesis K_pgsz : forall st m, RMREP st m -> rw_cells segs m d_520 [C8 (wz 4096)].
(* rregions_wf's region disjointness (one-line projection) *)
Hypothesis K_wf_dj : forall st, RWF st -> forall rid1 r1 rid2 r2, s_regions st !! rid1 = Some r1 ->
  s_regions st !! rid2 = Some r2 -> rid1 <> rid2 ->
  r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1.
(* rmrep_areas: an area's header cells (one-line projection of rarea_rep) *)
Hypothesis K_area_hdr : forall st m, RMREP st m -> forall a ar, s_areas st !! a = Some ar ->
  rw_cells segs m (conc st a) [C8 (wz SECRET); C8 (pw st (a_next ar)); C4 (wz (a_nslots ar)); C4 (wz 0)].
(* kit definitions by their defining equations (each closed in the link by reflexivity); rctx_head_cells names the
   kit definition rsecw, whose body names no build constant and no kit definition: unfolded here *)
Hypothesis K_rctx_head_eq : forall st, RCTXHEAD st =
  [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
   C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st)));
   C8 (wz (c_avail_meta_count (ctx st))); C8 (wz (c_avail_meta_area_count (ctx st)));
   C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
   C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))].
Hypothesis K_rrepfoot_eq : forall st a, RREPFOOT st a =
  ((s___malloc_context <= a < s___malloc_context + 928) \/ (s___malloc_lock <= a < s___malloc_lock + 4)
   \/ (s___libc + 3 <= a < s___libc + 3 + 1) \/ (d_520 <= a < d_520 + 8)
   \/ (exists ak ar, (s_areas st) !! ak = Some ar /\ conc st ak <= a < conc st ak + 4096)
   \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9)
   \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
         /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v)
   \/ (g___stack_chk_guard <= a < g___stack_chk_guard + 8) \/ (s___stack_chk_guard <= a < s___stack_chk_guard + 8)).
(* theorems of the malloc kit *)
Hypothesis K_rmrep_transport_high : forall (st : mstate) (m m' : word -> option byte) (W : list ivl),
  RMREP st m -> munch W m m' -> wmono segs m m' -> W_high W -> RMREP st m'.
Hypothesis K_rmeta_slot_bounds : forall (st : mstate) (m : word -> option byte) (g : aptr),
  RMREP st m -> meta_slot st g -> 0 < conc st g /\ conc st g + 40 <= RunConst.ATOP /\
  (conc st g + 40 <= img_lo \/ img_top <= conc st g) /\ conc st g mod 4 = 0 /\ conc st g mod 4096 >= 24.
Hypothesis K_rmrep_meta_chunk : forall (st : mstate) (m : word -> option byte) (g : aptr),
  RMREP st m -> meta_slot st g -> rw_cells segs m (conc st g) (meta_cells st (get_meta_rec st g)).
Hypothesis K_rmrep_put_meta_frame : forall (st : mstate) (m m' : word -> option byte) (g : aptr) (mr' : meta),
  RMREP st m -> meta_slot st g -> munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono segs m m' ->
  rw_cells segs m' (conc st g) (meta_cells st mr') -> RMREP (put_meta g mr' st) m'.
Hypothesis K_rconc_meta_inj : forall (st : mstate) (m : word -> option byte) (g q : aptr),
  RMREP st m -> meta_slot st g -> meta_slot st q -> conc st q = conc st g -> q = g.
Hypothesis K_rmrep_transport_unowned : forall (st : mstate) (m m' : word -> option byte) (W : list ivl), RMREP st m
  -> munch W m m' -> wmono segs m m' -> ivs_avoid W (RREPFOOT st) -> RMREP st m'.
Hypothesis K_rarea_conc : forall (st : mstate) (a : N * Z) (ar : area), RWF st -> s_areas st !! a = Some ar
  -> exists r : region, s_regions st !! a.1 = Some r /\ conc st a = r_base r + a.2 /\ 0 <= a.2 /\ a.2 + 4096 <=
  round_up_pg (r_len r) /\ a.2 mod 4096 = 0 /\ r_kind r <> RKGroup /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\
  r_base r + round_up_pg (r_len r) <= RunConst.ATOP.
Hypothesis K_rarea_lr_lo : forall (st : mstate) (a : N * Z) (ar : area) (r : region), RWF st -> s_areas st
  !! a = Some ar -> s_regions st !! a.1 = Some r -> lr_lo r <= r_base r + a.2.
(* s_statics unfolded *)
Hypothesis K_rmrep_ctx_frameW : forall (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)),
  RMREP st m -> munch W m m' -> wmono segs m m' -> s_regions st' = s_regions st -> s_metas st' = s_metas st ->
  s_areas st' = s_areas st -> s_groups st' = s_groups st -> s_shadow st' = s_shadow st ->
  (s_atop st', s_secret st', s_reserved st') = (s_atop st, s_secret st, s_reserved st) ->
  (forall lo hi : Z, In (lo, hi) W -> s___malloc_context <= lo /\ hi <= s___malloc_context + 928) ->
  rw_cells segs m' s___malloc_context (RCTXHEAD st') \/ RCTXHEAD st' = RCTXHEAD st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 80 <= lo \/ hi <= s___malloc_context) ->
  u64arr segs m' (s___malloc_context + 80) (actives st') \/ actives st' = actives st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 464 <= lo \/ hi <= s___malloc_context + 80) ->
  u64arr segs m' (s___malloc_context + 464) (usages st') \/ usages st' = usages st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 848 <= lo \/ hi <= s___malloc_context + 464) ->
  u8arr segs m' (s___malloc_context + 848) (unmap_seqs st') \/ unmap_seqs st' = unmap_seqs st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 880 <= lo \/ hi <= s___malloc_context + 848) ->
  u8arr segs m' (s___malloc_context + 880) (bouncess st') \/ bouncess st' = bouncess st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 912 <= lo \/ hi <= s___malloc_context + 880) ->
  rw_cells segs m' (s___malloc_context + 912) (ctx_tail_cells st') \/ ctx_tail_cells st' = ctx_tail_cells st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 928 <= lo \/ hi <= s___malloc_context + 912) ->
  RMREP st' m'.
Hypothesis K_rpres_except_of_munch_cov : forall (C : Z -> Prop) (W : list ivl) (m m' : word -> option byte),
  munch W m m' -> wmono segs m m' -> ivs_covered C W -> RPRES C m m'.
Hypothesis K_rpres_except_mono : forall (C C' : Z -> Prop) (m m' : mem),
  RPRES C m m' -> (forall a : Z, C a -> C' a) -> RPRES C' m m'.
Hypothesis K_rpres_except_trans : forall (C : Z -> Prop) (m1 m2 m3 : mem),
  RPRES C m1 m2 -> RPRES C m2 m3 -> RPRES C m1 m3.
Hypothesis K_rrw_cells_agree : forall (m m' : word -> option byte) (A : Z) (cs : list cell),
  rw_cells segs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> wmono segs m m' -> rw_cells segs m' A cs.
(* memcpy's contract: the statement of memcpy_spec (Plain/F_memcpy.v, PlainUT/F_memcpy.v), over the post of its contract
   file (Prog/memcpy_c.v) at the Section's s_memcpy; the link closes it by one exact of memcpy_spec *)
Hypothesis K_memcpy_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (src junk : list byte),
  bytes_at segs m (bv_unsigned a1) src -> length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells segs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1 ->
  mem_inv segs m ->
  evt segs (memcpy_c.memcpy.memcpy_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
        (Z_to_bv 64 s_memcpy) fc None m (seg_rom segs)).
(* the malloc kit's theorem rregion_facts (module RMalloc_fp of Plain/PlainHeapStateAndMalloc.v, module RMalloc_fp of
   PlainUT/UbsanHeapStateAndMalloc.v) *)
Hypothesis K_rregion_facts : forall (st : mstate) (m : word -> option byte) (rid : N) (r : region), RMREP st m ->
  s_regions st !! rid = Some r -> 4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <=
  RunConst.ATOP /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= img_lo \/ img_rw <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= img_rw \/ img_top <= r_base r).
(* theorems of the malloc kit (Plain/RF_am_K.v, PlainUT/RF_am_K.v) *)
Hypothesis K_rrw_cells_of_zeros : forall m A n off cs,
  bytes_at segs m A (zeros n) -> wr_at segs m A (Z.of_nat n) ->
  cells_wf cs -> cells_bytes cs = zeros (cells_size cs) ->
  0 <= off -> off + Z.of_nat (cells_size cs) <= Z.of_nat n ->
  rw_cells segs m (A + off) cs.
Hypothesis K_rmrep_set_area_next : forall st m m' a ar p,
  RMREP st m -> (s_areas st) !! a = Some ar -> is_Some ((s_regions st) !! (fst p)) ->
  munch [(conc st a + 8, conc st a + 16)]%Z m m' -> wmono segs m m' ->
  rw_cells segs m' (conc st a) [C8 (wz SECRET); C8 (wz (conc st p)); C4 (wz (a_nslots ar)); C4 (wz 0)] ->
  RMREP (set_areas (<[a := mkArea (a_check ar) (Some p) (a_nslots ar)]> (s_areas st)) st) m'.
Hypothesis K_rmrep_new_area : forall st m (p : aptr) r chk,
  RMREP st m -> (s_areas st) !! p = None ->
  (s_regions st) !! (fst p) = Some r -> r_kind r <> RKGroup -> 0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) ->
  snd p mod 4096 = 0 -> lr_lo r <= r_base r + snd p ->
  (forall k, 0 <= k < NSLOTS -> (s_metas st) !! (aadd p (AREA_HDR + META_SIZE * k)) = None) ->
  rw_cells segs m (conc st p) [C8 (wz SECRET); C8 (wz 0); C4 (wz NSLOTS); C4 (wz 0)] ->
  (forall k, 0 <= k < NSLOTS -> rw_cells segs m (conc st p + AREA_HDR + META_SIZE * k) (meta_cells st meta0)) ->
  rw_cells segs m (conc st p + 4064) [CB 32 (zeros 32)] ->
  RMREP (set_areas (<[p := mkArea chk None NSLOTS]> (s_areas st)) st) m.
Hypothesis K_rfresh_page_avoids : forall st m (p : aptr) r a,
  RMREP st m -> (s_regions st) !! (fst p) = Some r -> r_kind r <> RKGroup ->
  0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) -> snd p mod 4096 = 0 -> lr_lo r <= r_base r + snd p ->
  (s_areas st) !! p = None ->
  conc st p <= a < conc st p + 4096 -> ~ RREPFOOT st a.

(* the context's head cells, written out (rctx_head_cells and rsecw unfolded), from K_ctxhead and K_rctx_head_eq *)
Lemma p9_am_ctxhead : forall st m, RMREP st m -> rw_cells segs m s___malloc_context
  [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
   C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st)));
   C8 (wz (c_avail_meta_count (ctx st))); C8 (wz (c_avail_meta_area_count (ctx st)));
   C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
   C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))].
Proof using segs s___malloc_context RMREP RCTXHEAD K_ctxhead K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @s___malloc_context; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq]).
  intros st m MR. rewrite <- K_rctx_head_eq. exact (K_ctxhead st m MR).
Qed.
Lemma p9_am_ctx_frameW : forall (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)),
  RMREP st m -> munch W m m' -> wmono segs m m' -> s_regions st' = s_regions st -> s_metas st' = s_metas st ->
  s_areas st' = s_areas st -> s_groups st' = s_groups st -> s_shadow st' = s_shadow st ->
  (s_atop st', s_secret st', s_reserved st') = (s_atop st, s_secret st, s_reserved st) ->
  (forall lo hi : Z, In (lo, hi) W -> s___malloc_context <= lo /\ hi <= s___malloc_context + 928) ->
  rw_cells segs m' s___malloc_context
  [C8 (wz (SECRET * c_init_done (ctx st'))); C4 (wz (c_init_done (ctx st'))); C4 (wz (c_mmap_counter (ctx st')));
   C8 (pw st' (c_free_meta_head (ctx st'))); C8 (pw st' (c_avail_meta (ctx st')));
   C8 (wz (c_avail_meta_count (ctx st'))); C8 (wz (c_avail_meta_area_count (ctx st')));
   C8 (wz (c_meta_alloc_shift (ctx st'))); C8 (pw st' (c_meta_area_head (ctx st')));
   C8 (pw st' (c_meta_area_tail (ctx st'))); C8 (pw st' (c_avail_meta_areas (ctx st')))] \/
  [C8 (wz (SECRET * c_init_done (ctx st'))); C4 (wz (c_init_done (ctx st'))); C4 (wz (c_mmap_counter (ctx st')));
   C8 (pw st' (c_free_meta_head (ctx st'))); C8 (pw st' (c_avail_meta (ctx st')));
   C8 (wz (c_avail_meta_count (ctx st'))); C8 (wz (c_avail_meta_area_count (ctx st')));
   C8 (wz (c_meta_alloc_shift (ctx st'))); C8 (pw st' (c_meta_area_head (ctx st')));
   C8 (pw st' (c_meta_area_tail (ctx st'))); C8 (pw st' (c_avail_meta_areas (ctx st')))] =
  [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
   C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st)));
   C8 (wz (c_avail_meta_count (ctx st))); C8 (wz (c_avail_meta_area_count (ctx st)));
   C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
   C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))] /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 80 <= lo \/ hi <= s___malloc_context) ->
  u64arr segs m' (s___malloc_context + 80) (actives st') \/ actives st' = actives st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 464 <= lo \/ hi <= s___malloc_context + 80) ->
  u64arr segs m' (s___malloc_context + 464) (usages st') \/ usages st' = usages st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 848 <= lo \/ hi <= s___malloc_context + 464) ->
  u8arr segs m' (s___malloc_context + 848) (unmap_seqs st') \/ unmap_seqs st' = unmap_seqs st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 880 <= lo \/ hi <= s___malloc_context + 848) ->
  u8arr segs m' (s___malloc_context + 880) (bouncess st') \/ bouncess st' = bouncess st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 912 <= lo \/ hi <= s___malloc_context + 880) ->
  rw_cells segs m' (s___malloc_context + 912) (ctx_tail_cells st') \/ ctx_tail_cells st' = ctx_tail_cells st /\
    (forall lo hi : Z, In (lo, hi) W -> s___malloc_context + 928 <= lo \/ hi <= s___malloc_context + 912) ->
  RMREP st' m'.
Proof using segs s___malloc_context RMREP RCTXHEAD K_rctx_head_eq K_rmrep_ctx_frameW.
  ltac2:(PinC.pin_clear [@segs; @s___malloc_context; @RMREP; @RCTXHEAD; @K_rctx_head_eq; @K_rmrep_ctx_frameW]).
  intros st st' m m' W MR MU WM E1 E2 E3 E4 E5 E6 HW HH HA HU HS HB HT.
  apply (K_rmrep_ctx_frameW st st' m m' W MR MU WM E1 E2 E3 E4 E5 E6 HW);
    [rewrite !K_rctx_head_eq; exact HH | exact HA | exact HU | exact HS | exact HB | exact HT].
Qed.

Local Ltac acc_hint ::= acc_allF.
Local Ltac amo_rng ::= first [ assumption | apply rng_allF; lia ].
Local Ltac MachineStepsAndNumberGoals.Step.step ::= pcnorm; sstep8_1 ZCAm ZOKm.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCAm ZOKm.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments p9_alloc_meta_items : simpl never.

(* the plain build's tactics of Plain/RF_ntf_A.v (rmeta_open, rmeta_close, rmeta_chunk), over the Section's names and
   on evtF goals *)
Local Ltac rmeta_open cq MUq WMq :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(cq, cq + 40)]%Z mX) as MUq;
    pose proof (wmono_refl segs mX) as WMq end.
Local Ltac rmeta_close MRold MSq MUq WMq CH st' MRnew :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : RMREP st' mX)
      by (eapply K_rmrep_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear MUq WMq CH end.
Local Ltac rmeta_chunk MR MSq CH :=
  pose proof (K_rmrep_meta_chunk _ _ _ MR MSq) as CH;
  rewrite ?meta_cells_put_meta in CH; unfold meta_cells in CH;
  rewrite ?get_meta_rec_put_same in CH;
  rewrite ?conc_put_meta, ?pw_put_meta in CH;
  cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta_word meta0
       m_set_prev m_set_next m_set_mem m_set_avail m_set_freed Z.mul Z.add] in CH;
  rewrite ?meta_word_meta0 in CH; unfold pw in CH; cbn [oconc] in CH; unfold wz in CH.
(* the plain build's tactic rmeta_close2 of Plain/RF_ntf_C.v, over the Section's names and on evtF goals *)
Local Ltac rmeta_close2 MRold MSq MUq WMq CH st' MRnew E1 E2 :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : RMREP st' mX)
      by (eapply K_rmrep_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH];
          [ unfold meta_cells; unfold pw;
            cbn [oconc m_prev m_next m_mem m_avail m_freed meta_word m_last_idx m_freeable m_sizeclass m_maplen
                 m_set_prev m_set_next];
            unfold wz; rewrite ?E1, ?E2; cbn [oconc]; reflexivity
          | reflexivity | cbn; ftauto]);
    clear MUq WMq CH end.

(* Definitions of module RF_am_A of the build's link (W_Plain_P9b or W_Ubsan_P9b), with segs for psegs,
   s___malloc_context for RCTX, RPRES for rpres_except and RMREP for rmrep; and lemmas about the footprint [p9_ram_fp]
   that name no kit theorem but the Section's (RF_am_A has two of them, ram_fp_stack and ram_fp_same) *)
Definition p9_ram_fp (st : mstate) (lo sp : Z) (a : Z) : Prop :=
  lo <= a < sp
  \/ s___malloc_context <= a < s___malloc_context + 928
  \/ exists rid r, (s_regions st) !! rid = Some r /\ r_kind r <> RKGroup /\ lr_lo r <= a < r_base r + round_up_pg (r_len r).

Lemma p9_ram_fp_stack st lo sp a : lo <= a < sp -> p9_ram_fp st lo sp a.
Proof using s___malloc_context.
  ltac2:(PinC.pin_clear [@s___malloc_context]).
  intros; left; assumption.
Qed.
Lemma p9_ram_fp_ctx st lo sp a : s___malloc_context <= a < s___malloc_context + 928 -> p9_ram_fp st lo sp a.
Proof using s___malloc_context.
  ltac2:(PinC.pin_clear [@s___malloc_context]).
  intros; right; left; assumption.
Qed.
Lemma p9_ram_fp_region st lo sp a rid r : (s_regions st) !! rid = Some r -> r_kind r <> RKGroup ->
  lr_lo r <= a < r_base r + round_up_pg (r_len r) -> p9_ram_fp st lo sp a.
Proof using s___malloc_context.
  ltac2:(PinC.pin_clear [@s___malloc_context]).
  intros; right; right. exists rid, r. auto.
Qed.
Lemma p9_ram_fp_meta : forall st m lo sp q a, RMREP st m -> meta_slot st q ->
  conc st q <= a < conc st q + 40 -> p9_ram_fp st lo sp a.
Proof using rc s___malloc_context RMREP RWF K_wf K_rarea_conc K_rarea_lr_lo.
  ltac2:(PinC.pin_clear [@rc; @s___malloc_context; @RMREP; @RWF; @K_wf; @K_rarea_conc; @K_rarea_lr_lo]).
  intros st m lo sp q a MR (ar & arr & k & Har & Hk & Eq) Ha. pose proof (K_wf _ _ MR) as WF.
  destruct (K_rarea_conc st ar arr WF Har) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  assert (HG : conc st q = conc st ar + (AREA_HDR + META_SIZE * k)) by (rewrite Eq, conc_aadd by (rewrite Hra; eauto); reflexivity).
  pose proof (K_rarea_lr_lo st ar arr ra WF Har Hra).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  eapply p9_ram_fp_region; [exact Hra | exact NK | lia].
Qed.
Lemma p9_ram_fp_area : forall st m lo sp ak ar a, RMREP st m -> (s_areas st) !! ak = Some ar ->
  conc st ak <= a < conc st ak + 4096 -> p9_ram_fp st lo sp a.
Proof using rc s___malloc_context RMREP RWF K_wf K_rarea_conc K_rarea_lr_lo.
  ltac2:(PinC.pin_clear [@rc; @s___malloc_context; @RMREP; @RWF; @K_wf; @K_rarea_conc; @K_rarea_lr_lo]).
  intros st m lo sp ak ar a MR Har Ha. pose proof (K_wf _ _ MR) as WF.
  destruct (K_rarea_conc st ak ar WF Har) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  pose proof (K_rarea_lr_lo st ak ar ra WF Har Hra).
  eapply p9_ram_fp_region; [exact Hra | exact NK | lia].
Qed.
Lemma p9_ram_fp_same st st' lo sp a : s_regions st' = s_regions st -> p9_ram_fp st' lo sp a <-> p9_ram_fp st lo sp a.
Proof using g___stack_chk_guard s___malloc_lock s___libc s___stack_chk_guard s___malloc_context img_lo img_hi
  ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock ZRG_s___malloc_context ZRG_s___libc ZIMG.
  ltac2:(PinC.pin_clear [@g___stack_chk_guard; @s___malloc_lock; @s___libc; @s___stack_chk_guard; @s___malloc_context;
  @img_lo; @img_hi; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard; @ZRG_s___malloc_lock; @ZRG_s___malloc_context;
  @ZRG_s___libc; @ZIMG]).
  intros ER. unfold p9_ram_fp. rewrite ER. tauto.
Qed.

Definition p9_ram_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (stF : mstate) (m : word -> option byte) (st' : mstate) (rv : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 rv a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ RPRES (p9_ram_fp stF lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ RMREP st' m'.

Lemma p9_ram_tail : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw
  s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (q : aptr),
  RMREP st m -> mem_inv segs m -> meta_slot st q ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt segs (p9_ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m (upd_meta q clr_links
    st) (Z_to_bv 64 (conc st q)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st q)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x274)) fc
                 None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_s___stack_chk_guard ZORD RMREP RWF RPRES K_guard K_wf K_rmrep_transport_high K_rmeta_slot_bounds
  K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rarea_conc K_rarea_lr_lo K_rpres_except_of_munch_cov.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_s___stack_chk_guard; @ZORD; @RMREP; @RWF; @RPRES; @K_guard;
  @K_wf; @K_rmrep_transport_high; @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rarea_conc;
  @K_rarea_lr_lo; @K_rpres_except_of_munch_cov]).
  intros until q. intros MR MI MSq FR ST LO LOLE. apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_rmeta_slot_bounds st _ q MR MSq) as (GB0 & GB1 & GB2 & GB4 & _).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (conc st q, conc st q + 40)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (K_guard _ _ MR) as GUARD.
  rmeta_chunk MR MSq CH.
  unfold p9_ram_frame in *. atop_facts.
  rmeta_open (conc st q) MUq WMq.
  st1. st1.
  rmeta_close MR MSq MUq WMq CH (put_meta q (clr_links (get_meta_rec st q)) st) MR2.
  rewrite <- upd_meta_put in MR2.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z mX) as MUs; pose proof (wmono_refl segs mX) as WMs
      end.
  st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR3 : RMREP (upd_meta q clr_links st) mX)
      by (eapply K_rmrep_transport_high; [exact MR2 | exact MUs | exact WMs | intros l h [E|[]]; inversion E; subst;
        atop_facts; lia]) end.
  clear MUs WMs.
  release_frame FR ST (bv_unsigned sp).
  apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU; [|exact WM|].
  2:{ cbn [ivs_covered]. split; [|split; [|exact I]].
      - intros x Hx. apply p9_ram_fp_stack. lia.
      - intros x Hx. eapply p9_ram_fp_meta; [exact MR | exact MSq | lia]. }
  apply evtF_done. unfold p9_ram_ret_post. do 15 eexists.
  split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. exact MR3.
Qed.
Lemma p9_ram_b0 : forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o s1o
  s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo cnt : Z) (st : mstate) (q : aptr),
  RMREP st m -> mem_inv segs m -> meta_slot st q -> 0 <= cnt < 2^64 ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt segs (p9_ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m (am_took st q cnt)
    (Z_to_bv 64 (conc st q)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st q)) (Z_to_bv 64 cnt) a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x268)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock ZRG_s___malloc_context ZRG_s___libc ZIMG ZORD
  RMREP RWF RREPFOOT RPRES RCTXHEAD K_guard K_ctxhead K_ctxtail K_wf K_rctx_head_eq K_rrepfoot_eq K_rmrep_transport_high
  K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rarea_conc K_rarea_lr_lo K_rmrep_ctx_frameW
  K_rpres_except_of_munch_cov K_rpres_except_mono K_rpres_except_trans.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZRG_s___libc; @ZIMG; @ZORD; @RMREP; @RWF; @RREPFOOT; @RPRES;
  @RCTXHEAD; @K_guard; @K_ctxhead; @K_ctxtail; @K_wf; @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmrep_transport_high;
  @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rarea_conc; @K_rarea_lr_lo;
  @K_rmrep_ctx_frameW; @K_rpres_except_of_munch_cov; @K_rpres_except_mono; @K_rpres_except_trans]).
  intros until q. intros MR MI MSq HC FR ST LO LOLE. apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_rmeta_slot_bounds st _ q MR MSq) as (GB0 & GB1 & GB2 & GB4 & _).
  (* the code addresses the context from the lock word (s3 = lock): the store facts at lock + 8 *)
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (s___malloc_lock + 8, s___malloc_lock + 936)]%Z m) as
    MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (K_wf _ _ MR) as WF. pose proof (p9_am_ctxhead _ _ MR) as C1.
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1. atop_facts.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(s___malloc_lock + 32, s___malloc_lock + 48)]%Z mX) as MUc; pose proof (wmono_refl segs mX)
      as WMc end.
  st1. st1. st1.
  set (st1 := upd_ctx (fun c => set_avail_meta (Some (aadd q META_SIZE)) (set_avail_meta_count cnt c)) st).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR1 : RMREP st1 mX) end.
  { eapply (p9_am_ctx_frameW st st1 _ _ _ MR MUc WMc); try reflexivity.
    - intros lo' hi' [E|[]]; inversion E; subst. lia.
    - left. rewrite <- LC. cbn [ctx st1 upd_ctx s_ctx set_avail_meta set_avail_meta_count c_secret c_init_done
      c_mmap_counter c_free_meta_head c_avail_meta
            c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
      unfold pw at 2. cbn [oconc]. change (conc st1 (aadd q META_SIZE)) with (conc st (aadd q META_SIZE)).
      rewrite (conc_aadd st q META_SIZE) by (destruct MSq as (a & ar & k & Ha & Hk & ->); cbn; pose proof (K_wf _ _ MR)
        as WF';
          destruct (K_rarea_conc st a ar WF' Ha) as (ra & Hra & _); rewrite Hra; eauto).
      unfold META_SIZE, wz. exact C1.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia. }
  clear MUc WMc C1.
  change (conc st q) with (conc st1 q).
  apply evt_evtF_allF. eapply evt_mono.
  { eapply (p9_ram_tail sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o
    s4o F fc _ junk lo st1 q);
      [exact MR1 | assumption | exact MSq | exact FR | exact ST | atop_facts; lia | lia]. }
  intros ms' RP. unfold p9_ram_ret_post in RP |- *.
  destruct RP as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & m' & -> & PE' & WM' & MI' & ST' & MR').
  do 15 eexists. split; [reflexivity|].
  split.
  { apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU; [|exact WM|].
    - eapply K_rpres_except_trans; [exact MU|]. eapply K_rpres_except_mono; [exact PE'|]. intros a Ha. apply (proj1
      (p9_ram_fp_same st st1 lo _ a eq_refl)). exact Ha.
    - cbn [ivs_covered]. split; [|split; [|exact I]].
      + intros x Hx. apply p9_ram_fp_stack. lia.
      + intros x Hx. apply p9_ram_fp_ctx. lia. }
  split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
Qed.

Lemma p9_ram_disp_fin : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate) (p : aptr) (r : region),
  RMREP st m -> c_avail_meta_area_count (ctx st) <> 0 -> 0 <= c_avail_meta_area_count (ctx st) < 2^64 ->
  c_avail_meta_areas (ctx st) = Some p -> (s_regions st) !! (fst p) = Some r -> pgal (snd p) -> 0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) ->
  evt segs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st p)) (Z_to_bv 64 0) a1
    a2 a3 a4 a5 a6 a7
                                   (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10
                                     s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x2a8)) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x108)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_rw img_top ZCAm ZOKm ZORD RMREP
  RCTXHEAD K_ctxhead K_rctx_head_eq K_rregion_facts.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq; @K_rregion_facts]).
  intros until r. intros MR CNT CR AMA Hr SAL S0 S1. apply (evtF_evt segs allF).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite AMA in C1.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  (* the code addresses the context from the lock word (s3 = lock): the fact at lock + 8 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  destruct (K_rregion_facts _ _ _ _ MR Hr) as (RB0 & RBAL & RBC & _). atop_facts.
  pose proof (conc_region' st p r Hr) as Cp. pose proof (round_up_pg_ge (r_len r)) as RU.
  assert (AL : Z.land (conc st p) 4095 = 0).
  { rewrite Cp. unfold pgal in SAL. change 4095 with (Z.ones 12). rewrite Z.land_ones by zg9. change (2 ^ 12) with 4096.
    clear - RBAL SAL S0 RB0. Z.div_mod_to_equations. lia. }
  assert (AL' : Z.land 4095 (conc st p) = 0) by (rewrite Z.land_comm; exact AL).
  assert (PB : 0 <= conc st p < 2^64) by lia.
  clear RBAL RU RBC.
  st1. st1.
  assert (CF : negb (bv_eqb (Z_to_bv 64 (c_avail_meta_area_count (ctx st))) (Z_to_bv 64 0)) = true)
    by (unfold bv_eqb; rewrite !unsigned_lit by zg9; apply Bool.negb_true_iff; apply Z.eqb_neq; exact CNT).
  rewrite CF.
  st1. apply Bool.negb_true_iff in CF. rewrite CF. clear CF.
  st1. st1.
  st1. st1. rewrite ?AL, ?AL'. st1.
  change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true. cbv iota. pcnorm.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_ram_to_mprotect : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  x1 : word) F fc
    (m : word -> option byte) (P : Z),
  evt segs (fun ms' => ms' = MS (mkR (Z_to_bv 64 (za + 0x2b8)) sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 P)
                                   (Z_to_bv 64 P) (Z_to_bv 64 4096) (Z_to_bv 64 3) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 s___mprotect) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 P) a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x2a8)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local ZCAm ZOKm.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @ZCAm; @ZOKm]).
  intros. apply (evtF_evt segs allF).
  st1. st1. st1. st1.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_ram_mp_ok0 : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  x1 : word) F fc
    (m : word -> option byte),
  evt segs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x218)) fc None m
                                     (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x2b8)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local ZCAm ZOKm.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @ZCAm; @ZOKm]).
  intros. apply (evtF_evt segs allF).
  st1. rewrite bv_eqb_refl. cbv iota. pcnorm.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_ram_disp_dead : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate),
  RMREP st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkDead ->
  evt segs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (2^64 - 1)) (Z_to_bv 64 0)
    (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7
                                   (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10
                                     s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x1b8)) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x108)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD RMREP RCTXHEAD
  K_ctxhead K_ctxtail K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_ctxtail; @K_rctx_head_eq]).
  intros until st. intros MR CNT BRK. apply (evtF_evt segs allF).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite CNT in C1.
  pose proof (K_ctxtail _ _ MR) as C6.
  unfold ctx_tail_cells, brk_word in C6. rewrite BRK in C6.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1, C6.
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 and lock + 920 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in C6 by lia.
  st1. st1. rewrite bv_eqb_refl. cbn [negb]. cbv iota.
  st1. st1. st1.
  change (bv_eqb (Z_to_bv 64 18446744073709551615) (Z_to_bv 64 (-1))) with true. cbv iota.
  st1. rewrite bv_eqb_refl. cbv iota. pcnorm.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_ram_to_mmap : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate),
  RMREP st m -> 0 <= c_meta_alloc_shift (ctx st) <= 40 ->
  let n := Z.shiftl 2 (c_meta_alloc_shift (ctx st)) in
  evt segs (fun ms' => ms' = MS (mkR (Z_to_bv 64 (za + 0x1e4)) sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 n)
                                   (Z_to_bv 64 0) (Z_to_bv 64 (n * 4096)) (Z_to_bv 64 0) (Z_to_bv 64 34) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) a6 a7
                                   (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (-1)) s5 s6
                                     s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 s___mmap) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x1b8)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD RMREP RCTXHEAD
  K_ctxhead K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq]).
  intros until st. intros MR SH n. apply (evtF_evt segs allF).
  pose proof (p9_am_ctxhead _ _ MR) as C1. unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  st1. st1. st1.
  (* the stepper writes the shift amount as [Z.land _ 63] *)
  replace (Z.land (c_meta_alloc_shift (ctx st)) 63) with (c_meta_alloc_shift (ctx st))
    by (change 63 with (Z.ones 6); rewrite Z.land_ones by zg9; rewrite Z.mod_small by (cbn; lia); reflexivity).
  assert (NR : 0 < Z.shiftl 2 (c_meta_alloc_shift (ctx st)) <= 2^41).
  { rewrite Z.shiftl_mul_pow2 by lia. split; [apply Z.mul_pos_pos; [zg9| apply Z.pow_pos_nonneg; zg9]|].
    change (2^41) with (2 * 2^40). apply Z.mul_le_mono_nonneg_l; [zg9|]. apply Z.pow_le_mono_r; zg9. }
  st1. st1. st1. st1. st1. st1. st1. st1.
  apply evtF_done. subst n. reflexivity.
Qed.

Lemma p9_ram_mm_fail : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw
  s0o s1o s2o s3o s4o : word) F fc
    (m0 m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate),
  RMREP st m -> mem_inv segs m ->
  RPRES (p9_ram_fp st lo (bv_unsigned sp)) m0 m -> wmono segs m0 m ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt segs (p9_ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m0 st (Z_to_bv 64 0))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3
                 t4 t5 t6) F (Z_to_bv 64 (za + 0x1e4)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context ZCAm ZOKm RMREP RPRES K_guard K_rmrep_transport_high
  K_rpres_except_of_munch_cov K_rpres_except_trans.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @ZCAm;
  @ZOKm; @RMREP; @RPRES; @K_guard; @K_rmrep_transport_high; @K_rpres_except_of_munch_cov; @K_rpres_except_trans]).
  intros until st. intros MR MI PE0 WM0 FR ST LO LOLE. apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  pose proof (K_guard _ _ MR) as GUARD.
  unfold p9_ram_frame in *. atop_facts.
  st1. rewrite bv_eqb_refl. cbv iota. st1. st1. st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MRX : RMREP st mX) end.
  { eapply K_rmrep_transport_high; [exact MR| exact MU| exact WM|]. intros l h [E|[]]; inversion E; subst; atop_facts;
    lia. }
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. unfold p9_ram_ret_post. do 15 eexists. split; [reflexivity|].
  split.
  { eapply K_rpres_except_trans; [exact PE0|].
    apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
    cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply p9_ram_fp_stack. lia. }
  split; [eapply wmono_trans; [exact WM0| exact WM]|]. split; [assumption|]. split; [exact ST|]. exact MRX.
Qed.

Lemma p9_ram_mm_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o s1o
  s2o s3o s4o : word) F fc
    (m0 m : word -> option byte) (junk : list byte) (lo x n : Z) (st0 st : mstate) (rid : N) (r : region),
  RMREP st m -> mem_inv segs m -> (forall a, p9_ram_fp st0 lo (bv_unsigned sp) a -> p9_ram_fp st lo (bv_unsigned sp) a)
    ->
  (s_regions st) !! rid = Some r -> r_base r = x -> x mod 4096 = 0 -> 0 < x -> x + 8192 <= ATOP -> 1 <= n < 2^62 ->
  0 <= c_meta_alloc_shift (ctx st) < 2^62 ->
  RPRES (p9_ram_fp st0 lo (bv_unsigned sp)) m0 m -> wmono segs m0 m ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt segs (fun ms' => exists m',
        ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (x + 4096)) (Z_to_bv 64 0)
                      (Z_to_bv 64 (c_meta_alloc_shift (ctx st) + 1)) (Z_to_bv 64 (n - 1)) a3 a4 a5 a6 a7
                      (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10
                        s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x2a8)) fc None m' (seg_rom segs)
        /\ RPRES (p9_ram_fp st lo (bv_unsigned sp)) m0 m' /\ wmono segs m0 m' /\ mem_inv segs m'
        /\ rw_cells segs m' (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw)
        /\ stk segs m' lo (bv_unsigned sp + -64)
        /\ RMREP (mm_ok_st st rid n) m')
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 n) (Z_to_bv 64 x) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (-1)) s5 s6 s7 s8 s9 s10 s11 t3
                 t4 t5 t6) F (Z_to_bv 64 (za + 0x1e4)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_s___malloc_context ZIMG ZORD RMREP RPRES RCTXHEAD K_ctxhead K_rctx_head_eq K_rmrep_ctx_frameW
  K_rpres_except_of_munch_cov K_rpres_except_mono K_rpres_except_trans.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RPRES; @RCTXHEAD;
  @K_ctxhead; @K_rctx_head_eq; @K_rmrep_ctx_frameW; @K_rpres_except_of_munch_cov; @K_rpres_except_mono;
  @K_rpres_except_trans]).
  intros until r. intros MR MI FP0 Hr RB XAL X0 XC NR SH PE0 WM0 FR ST LO LOLE. apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  (* the code addresses the context from the lock word (s3 = lock): the store facts at lock + 8 *)
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (s___malloc_lock + 8, s___malloc_lock + 936)]%Z m)
    as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (p9_am_ctxhead _ _ MR) as C1. unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  assert (AL : Z.land (x + 4096) 4095 = 0).
  { change 4095 with (Z.ones 12). rewrite Z.land_ones by zg9. change (2 ^ 12) with 4096. clear - XAL X0.
    Z.div_mod_to_equations. lia. }
  assert (AL' : Z.land 4095 (x + 4096) = 0) by (rewrite Z.land_comm; exact AL).
  change (x mod 4096 = 0) with (pgal x) in XAL.
  unfold p9_ram_frame in *. atop_facts.
  st1.
  assert (CF : bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 (-1)) = false)
    by (unfold bv_eqb; rewrite (unsigned_lit x) by lia; change (bv_unsigned (Z_to_bv 64 (-1))) with (2^64 - 1)%Z; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  st1. st1. st1. st1. st1. st1.
  replace ((n + -1) * 1) with (n - 1) by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(s___malloc_lock + 48, s___malloc_lock + 64);
                            (s___malloc_lock + 80, s___malloc_lock + 88)]%Z mX) as MUc; pose proof (wmono_refl segs mX)
                              as WMc end.
  st1. st1. st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR2 : RMREP (mm_ok_st st rid n) mX) end.
  { eapply (p9_am_ctx_frameW st _ _ _ _ MR MUc WMc); try reflexivity.
    - intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - left. rewrite <- LC. cbn [ctx mm_ok_st upd_ctx s_ctx set_meta_alloc_shift set_avail_meta_area_count
      set_avail_meta_areas c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
            c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
      change (pw (mm_ok_st st rid n) ?q) with (pw st q). unfold pw. cbn [oconc]. change (conc (mm_ok_st st rid n) ?q) with (conc st q).
      rewrite (conc_region' st (rid, 4096) r Hr). cbn [snd]. rewrite RB. unfold wz.
      lazymatch goal with H : rw_cells segs ?mX (s___malloc_lock + 8) _ |- _ => exact H end.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia. }
  clear MUc WMc.
  st1. st1. rewrite ?AL, ?AL'. st1. rewrite bv_eqb_refl. cbv iota. pcnorm.
  apply evtF_done. eexists. split; [reflexivity|].
  split.
  { eapply K_rpres_except_trans; [eapply K_rpres_except_mono; [exact PE0| exact FP0]|].
    apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
    cbn [ivs_covered]. split; [|split; [|exact I]].
    - intros y Hy. apply p9_ram_fp_stack. lia.
    - intros y Hy. apply p9_ram_fp_ctx. lia. }
  split; [first [exact WM0 | eapply wmono_trans; [exact WM0| exact WM]]|]. split; [assumption|]. split; [exact FR|]. split; [exact ST|]. exact MR2.
Qed.

Lemma p9_rmemcpy_callZ3 : forall ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (D S n : Z) (src junk : list byte),
  bytes_at segs m S src -> length src = Z.to_nat n ->
  rw_cells segs m D [CB (Z.to_nat n) junk] ->
  0 <= D -> D + n <= 2^64 -> 0 <= S -> S + n <= 2^64 -> 0 < n ->
  (S + n <= D \/ D + n <= S) ->
  mem_inv segs m ->
  evt segs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(D, D + n)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ rw_cells segs m' D [CB (Z.to_nat n) src])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s_memcpy) fc None m (seg_rom segs)).
Proof using segs s_memcpy K_memcpy_spec.
  ltac2:(PinC.pin_clear [@segs; @s_memcpy; @K_memcpy_spec]).
  intros until junk. intros SRC LEN DST D0 D1 S0 S1 N0 SEP MI.
  assert (ED : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  assert (EN : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  eapply evt_mono.
  { eapply (K_memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n)); rewrite ?ED, ?ES,
    ?EN;
      [exact SRC | exact LEN | exact DST | exact SEP | exact MI]. }
  intros ms' P. unfold memcpy_c.memcpy.memcpy_post in P. rewrite !ED, !EN in P.
  destruct P as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & m' & -> & MU & WM & MI' & DST' & _).
  do 15 eexists. split; [reflexivity|]. auto.
Qed.

Lemma p9_ru64s_read : forall m A ws (i : Z) w a,
  bytes_at segs m A (u64s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 8 * i) ->
  ov_read_bytes segs m a 8 = Some (le8 w).
Proof using segs.
  ltac2:(PinC.pin_clear [@segs]).
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u64s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (8 * i)%Z with (Z.of_nat (8 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m A (u64s ws) (8 * Z.to_nat i) 8 Hb).
  2:{ rewrite Eu, !length_app, length_le8, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le8; zg9).
  rewrite length_le8, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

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

Lemma p9_rrw_cells_app_join : forall m A cs1 cs2,
  rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof using segs.
  ltac2:(PinC.pin_clear [@segs]).
  intros m A cs1 cs2 [[WF1 B1] W1] [[WF2 B2] W2]. split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite cells_bytes_length by exact WF1. exact B2.
  - rewrite cells_size_app. destruct W1 as (H0 & H1 & X1). destruct W2 as (H2 & H3 & X2). split; [lia|]. split; [lia|].
    intros i Hi. destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))).
    + apply X1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply X2. lia.
Qed.

Definition p9_ram_entry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 s1x s4x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' junk,
    ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) s1x a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 0xb4)) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (s___malloc_context, s___malloc_context + 16)]%Z m m' /\ wmono segs
      m m' /\ mem_inv segs m'
    /\ rw_cells segs m' (bv_unsigned sp + -64) (p9_ram_frame junk s4 s3 s2 s1 s0 ra)
    /\ stk segs m' lo (bv_unsigned sp + -64)
    /\ RMREP (am_init_st st) m'.

(* skip_iter i key HB: one turn of __malloc_alloc_meta's scan of the auxiliary vector, at the pair whose key is word
   [i]; [key] is neither 25 (AT_RANDOM) nor 0 (AT_NULL, the end); HB gives the vector's bytes *)
Local Ltac skip_iter i key HB :=
    let RD := fresh "RD" in
    st1;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (p9_ru64s_read mX _ _ i (wz key) (wa (_ + 8 * i)) HB eq_refl ltac:(zg9) eq_refl) as RD end;
    st1; try clear RD;
    st1; change (bv_eqb (wz key) (Z_to_bv 64 25)) with false; cbv iota;
    st1; change (negb (bv_eqb (wz key) (Z_to_bv 64 0))) with true; cbv iota;
    st1.

Lemma p9_ram_entry : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
  t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate),
  RMREP st m -> mem_inv segs m ->
  (* rauxv_ok m (bv_unsigned sp), with the bodies of rauxv_ok and rauxv_list written out (the link's lemma ram_entry has
     rauxv_ok itself as its premise) *)
  (exists av (vs : list Z) (r : bool) rnd,
    rw_cells segs m (s___libc + 8) [C8 (wz av)]
    /\ bytes_at segs m av (u64s (map wz ([33; nth 0 vs 0; 40; nth 1 vs 0; 41; nth 2 vs 0; 42; nth 3 vs 0;
           43; nth 4 vs 0; 44; nth 5 vs 0; 45; nth 6 vs 0; 46; nth 7 vs 0; 47; nth 8 vs 0; 51; nth 9 vs 0;
           16; nth 10 vs 0; 6; nth 11 vs 0; 17; nth 12 vs 0; 3; nth 13 vs 0; 4; nth 14 vs 0;
           5; nth 15 vs 0; 7; nth 16 vs 0; 8; nth 17 vs 0; 9; nth 18 vs 0; 11; nth 19 vs 0;
           12; nth 20 vs 0; 13; nth 21 vs 0; 14; nth 22 vs 0; 23; nth 23 vs 0; 25; rnd;
           31; nth 24 vs 0]
          ++ (if r then [27; 28; 28; 32] else []) ++ [0; 0])))
    /\ bytes_at segs m (rnd + 8) (le8 (wz SECRET))
    /\ ATOP <= bv_unsigned sp /\ bv_unsigned sp <= av
    /\ av + 8 * Z.of_nat (length (map wz ([33; nth 0 vs 0; 40; nth 1 vs 0; 41; nth 2 vs 0; 42; nth 3 vs 0; 43;
           nth 4 vs 0; 44; nth 5 vs 0; 45; nth 6 vs 0; 46; nth 7 vs 0; 47; nth 8 vs 0; 51; nth 9 vs 0;
           16; nth 10 vs 0; 6; nth 11 vs 0; 17; nth 12 vs 0; 3; nth 13 vs 0; 4; nth 14 vs 0;
           5; nth 15 vs 0; 7; nth 16 vs 0; 8; nth 17 vs 0; 9; nth 18 vs 0; 11; nth 19 vs 0;
           12; nth 20 vs 0; 13; nth 21 vs 0; 14; nth 22 vs 0; 23; nth 23 vs 0; 25; rnd;
           31; nth 24 vs 0]
          ++ (if r then [27; 28; 28; 32] else []) ++ [0; 0]))) <= 2^64 /\ bv_unsigned sp <= rnd + 8 /\ rnd + 16 <= 2^64
    /\ 0 <= rnd < 2^64) ->
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  (c_init_done (ctx st) = 0 \/ c_init_done (ctx st) = 1) -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 ->
  evt segs (p9_ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock ZRG_s___malloc_context ZRG_s___libc ZIMG ZORD
  RMREP RREPFOOT RCTXHEAD K_guard K_got K_ctxhead K_ctxtail K_pgsz K_rctx_head_eq K_rrepfoot_eq
  K_rmrep_transport_high K_rmrep_ctx_frameW K_memcpy_spec.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZRG_s___libc; @ZIMG; @ZORD; @RMREP; @RREPFOOT; @RCTXHEAD;
  @K_guard; @K_got; @K_ctxhead; @K_ctxtail; @K_pgsz; @K_rctx_head_eq; @K_rrepfoot_eq;
  @K_rmrep_transport_high; @K_rmrep_ctx_frameW; @K_memcpy_spec]).
  intros until st. intros MR MI AUX ST LO LOLE INIT SEC0 SECR. apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (p9_am_ctxhead _ _ MR) as C1. pose proof (K_pgsz _ _ MR) as PGS.
  pose proof (K_got _ _ MR) as G4. pose proof (K_guard _ _ MR) as G5.
  atop_facts. unfold wz in G4.
  (* the code addresses the context from the lock word (s3 = lock) and the page-size word from __libc (s0 = __libc):
     the facts at lock + 8 and __libc + 48, the written cells at lock + 8 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  pose proof p9_am_pg as PG. rewrite PG in PGS.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (s___malloc_lock + 8, s___malloc_lock + 24)]%Z m)
    as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MUh.
  destruct AUX as (av & vs & r & rnd & AVC & AVL & RND & AB & BAV & AVH & BR & RH & XR).
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  (* The scan is the same for both kernels up to AT_EXECFN; a CONFIG_RSEQ
     kernel lays two more pairs before AT_NULL. *)
  assert (AVHr : r = true -> av + 8 * 58 <= 2^64)
    by (intros ->; rewrite length_map in AVH; cbn [length app] in AVH; lia).
  assert (AVH0 : av + 8 * 54 <= 2^64)
    by (clear AVHr; destruct r; rewrite length_map in AVH; cbn [length app] in AVH; lia).
  clear AVH. rename AVH0 into AVH.
  pose proof sec_range as SECR'.
  st1. carve_frame 64%nat ST. st1. st1. st1. st1. st1. st1.
  st1. st1. st1. st1. st1. st1.
  st1. rewrite sx32_wz by lia. st1. st1.
  st1.
  lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -64) (CB 8 ?j :: _) |- _ => set (junk8 := j) in H;
    clearbody junk8 end.
  destruct INIT as [I0|I1].
  2:{
      rewrite I1. change (negb (bv_eqb (wz 1) (Z_to_bv 64 0))) with true. cbv iota.
      st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1. pcnorm.
      rewrite LC in MU. replace (s___malloc_lock + 24) with (s___malloc_context + 16) in MU by lia.
      apply evtF_done. unfold p9_ram_entry_post. do 20 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FR|]. split; [exact ST|].
      unfold am_init_st. rewrite I1. cbn [Z.eqb Pos.eqb].
      eapply K_rmrep_transport_high; [exact MR| exact MUh| exact WM|]. intros l h [E|[]]; inversion E; subst;
        atop_facts; lia. }
  rewrite I0. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
  st1. st1. st1. st1. st1. st1. st1. st1. st1.
  skip_iter 0 33 AVL.
  skip_iter 2 40 AVL. skip_iter 4 41 AVL. skip_iter 6 42 AVL. skip_iter 8 43 AVL.
  skip_iter 10 44 AVL. skip_iter 12 45 AVL. skip_iter 14 46 AVL. skip_iter 16 47 AVL.
  skip_iter 18 51 AVL. skip_iter 20 16 AVL. skip_iter 22 6 AVL. skip_iter 24 17 AVL.
  skip_iter 26 3 AVL. skip_iter 28 4 AVL. skip_iter 30 5 AVL. skip_iter 32 7 AVL.
  skip_iter 34 8 AVL. skip_iter 36 9 AVL. skip_iter 38 11 AVL. skip_iter 40 12 AVL.
  skip_iter 42 13 AVL. skip_iter 44 14 AVL. skip_iter 46 23 AVL.
  st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (p9_ru64s_read mX _ _ 48 (wz 25) (wa (_ + 8 * 48)) AVL eq_refl ltac:(zg9) eq_refl) as RD end.
  st1. try clear RD.
  st1. change (bv_eqb (wz 25) (Z_to_bv 64 25)) with true. cbv iota.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (p9_ru64s_read mX _ _ 49 (wz rnd) (wa (_ + 8 * 49)) AVL eq_refl ltac:(zg9) eq_refl) as RD end.
  st1. try clear RD. st1. st1. st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    lazymatch type of FR with rw_cells _ _ _ (?c1 :: ?rest) =>
      destruct (p9_rrw_cells_app_split mX _ [c1] rest FR) as [FRm FRc];
      cbn [cells_size csize Nat.add] in FRc;
      replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) in FRc by lia;
      apply (rw_cells_merge segs mX _ [] [c1] []) in FRm; cbn [cells_size csize Nat.add cells_bytes cbytes app] in
        FRm;
      rewrite app_nil_r in FRm; clear FR
    end end.
  st1.
  pcall p9_rmemcpy_callZ3.
  1:{ exact RND. } 1:{ reflexivity. } 1:{ exact FRm. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ zg9. } 1:{ lia.
    }
  1:{ lazymatch goal with H : mem_inv segs ?mX |- mem_inv segs ?mX => exact H end. }
  (* the return pc: za is even (ZCAm) *)
  rewrite (ret_pc_even (za + 124)).
  2:{ pose proof ZCAm as (A0 & A1 & _). unfold fill in A1. rewrite fill_from_length in A1.
      change (length (p9_alloc_meta_items _ _ _ _ _ _ _ _)) with 182%nat in A1. lia. }
  2:{ pose proof ZCAm as (_ & _ & A2 & _). rewrite Zplus_mod, A2. reflexivity. }
  lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -64) [CB _ (le8 (wz SECRET))] |- _ => rename H into DST
    end.
  st1. st1.
  destruct r.
  - specialize (AVHr eq_refl).
    (* AT_EXECFN and the CONFIG_RSEQ pair follow AT_RANDOM. *)
    skip_iter 50 31 AVL. skip_iter 52 27 AVL. skip_iter 54 28 AVL.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (p9_ru64s_read mX _ _ 56 (wz 0) (wa (_ + 8 * 56)) AVL eq_refl ltac:(zg9) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 0) (Z_to_bv 64 25)) with false. cbv iota.
    st1. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    lazymatch type of DST with rw_cells _ ?mX _ _ =>
      assert (DST8 : rw_cells segs mX (bv_unsigned sp + -64) [C8 (wz SECRET)])
        by (destruct DST as [[_ B] W]; cbn [cells_bytes cbytes app] in B; rewrite app_nil_r in B;
            split; [split; [cbn; tauto| cbn [cells_bytes cbytes app]; rewrite app_nil_r; exact B]| exact W]);
      clear DST end.
    st1.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRX : RMREP st mX) by (eapply K_rmrep_transport_high; [exact MR| exact MUh| exact WM|]; intros l h [E|[]];
        inversion E; subst; atop_facts; lia);
      pose proof (munch_refl [(s___malloc_lock + 8, s___malloc_lock + 24)]%Z mX) as MUc;
      pose proof (wmono_refl segs mX) as WMc end.
    (* the stores at lock + 8 would drop the facts at __libc and the guard words (no fact orders them and the lock) *)
    clear MUh G4 G5 AVC PGS.
    st1. st1.
    set (stI := upd_ctx (fun c => set_init_done 1 (set_secret 0 c)) st).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MRI : RMREP stI mX) end.
    { eapply (p9_am_ctx_frameW st stI _ _ _ MRX MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst; lia.
      - left. rewrite <- LC.
        cbn [ctx stI upd_ctx s_ctx set_init_done set_secret c_secret c_init_done c_mmap_counter c_free_meta_head
              c_avail_meta c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head
              c_meta_area_tail c_avail_meta_areas].
        change (pw stI ?q) with (pw st q). unfold wz at 2. rewrite Z.mul_1_r.
        lazymatch goal with H : rw_cells segs ?mX (s___malloc_lock + 8) _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia. }
    clear MUc WMc MRX.
    (* the page-size word, for the read after the stores: again from MRI *)
    pose proof (K_pgsz _ _ MRI) as PGS. rewrite PG in PGS.
    st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1. pcnorm.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch goal with Hm : rw_cells segs mX (bv_unsigned sp + -64) ?csm, Hc : rw_cells segs mX (bv_unsigned sp +
        -56) ?csc |- _ =>
        pose proof (p9_rrw_cells_app_join mX _ csm csc Hm ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp
          + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) by lia; exact Hc)) as J2;
        cbn [app] in J2; clear Hm Hc;
        lazymatch type of J2 with rw_cells _ _ _ (?c1 :: ?rest) =>
          apply (rw_cells_merge segs mX _ [] [c1] rest) in J2; cbn [cells_size csize Nat.add cells_bytes cbytes app] in
            J2; rewrite app_nil_r in J2 end
      end end.
    rewrite LC in MU. replace (s___malloc_lock + 24) with (s___malloc_context + 16) in MU by lia.
    apply evtF_done. unfold p9_ram_entry_post. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact J2|]. split; [exact ST|].
    unfold am_init_st. rewrite I0, SEC0. cbn [Z.eqb]. exact MRI.
  - clear AVHr.
    (* AT_EXECFN follows AT_RANDOM; this kernel lays no CONFIG_RSEQ pair. *)
    skip_iter 50 31 AVL.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (p9_ru64s_read mX _ _ 52 (wz 0) (wa (_ + 8 * 52)) AVL eq_refl ltac:(zg9) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 0) (Z_to_bv 64 25)) with false. cbv iota.
    st1. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    lazymatch type of DST with rw_cells _ ?mX _ _ =>
      assert (DST8 : rw_cells segs mX (bv_unsigned sp + -64) [C8 (wz SECRET)])
        by (destruct DST as [[_ B] W]; cbn [cells_bytes cbytes app] in B; rewrite app_nil_r in B;
            split; [split; [cbn; tauto| cbn [cells_bytes cbytes app]; rewrite app_nil_r; exact B]| exact W]);
      clear DST end.
    st1.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRX : RMREP st mX) by (eapply K_rmrep_transport_high; [exact MR| exact MUh| exact WM|]; intros l h [E|[]];
        inversion E; subst; atop_facts; lia);
      pose proof (munch_refl [(s___malloc_lock + 8, s___malloc_lock + 24)]%Z mX) as MUc;
      pose proof (wmono_refl segs mX) as WMc end.
    (* the stores at lock + 8 would drop the facts at __libc and the guard words (no fact orders them and the lock) *)
    clear MUh G4 G5 AVC PGS.
    st1. st1.
    set (stI := upd_ctx (fun c => set_init_done 1 (set_secret 0 c)) st).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MRI : RMREP stI mX) end.
    { eapply (p9_am_ctx_frameW st stI _ _ _ MRX MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst; lia.
      - left. rewrite <- LC.
        cbn [ctx stI upd_ctx s_ctx set_init_done set_secret c_secret c_init_done c_mmap_counter c_free_meta_head
              c_avail_meta c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head
              c_meta_area_tail c_avail_meta_areas].
        change (pw stI ?q) with (pw st q). unfold wz at 2. rewrite Z.mul_1_r.
        lazymatch goal with H : rw_cells segs ?mX (s___malloc_lock + 8) _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia. }
    clear MUc WMc MRX.
    (* the page-size word, for the read after the stores: again from MRI *)
    pose proof (K_pgsz _ _ MRI) as PGS. rewrite PG in PGS.
    st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1. pcnorm.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch goal with Hm : rw_cells segs mX (bv_unsigned sp + -64) ?csm, Hc : rw_cells segs mX (bv_unsigned sp +
        -56) ?csc |- _ =>
        pose proof (p9_rrw_cells_app_join mX _ csm csc Hm ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp
          + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) by lia; exact Hc)) as J2;
        cbn [app] in J2; clear Hm Hc;
        lazymatch type of J2 with rw_cells _ _ _ (?c1 :: ?rest) =>
          apply (rw_cells_merge segs mX _ [] [c1] rest) in J2; cbn [cells_size csize Nat.add cells_bytes cbytes app] in
            J2; rewrite app_nil_r in J2 end
      end end.
    rewrite LC in MU. replace (s___malloc_lock + 24) with (s___malloc_context + 16) in MU by lia.
    apply evtF_done. unfold p9_ram_entry_post. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact J2|]. split; [exact ST|].
    unfold am_init_st. rewrite I0, SEC0. cbn [Z.eqb]. exact MRI.
Qed.

Lemma p9_ram_disp_untried : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  x1 : word) F fc
    (m : word -> option byte) (st : mstate),
  RMREP st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkUntried ->
  evt segs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64
    4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10
                                     s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x144)) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x108)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD RMREP RCTXHEAD
  K_ctxhead K_ctxtail K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_ctxtail; @K_rctx_head_eq]).
  intros until st. intros MR CNT BRK. apply (evtF_evt segs allF).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite CNT in C1.
  pose proof (K_ctxtail _ _ MR) as C6.
  unfold ctx_tail_cells, brk_word in C6. rewrite BRK in C6.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1, C6.
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 and lock + 920 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in C6 by lia.
  st1. st1. rewrite bv_eqb_refl. cbn [negb]. cbv iota.
  st1. st1. st1.
  change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 (-1))) with false. cbv iota.
  st1. rewrite bv_eqb_refl. cbv iota.
  st1. st1. st1. pcnorm.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_ram_disp_live : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word) F fc
    (m : word -> option byte) (st : mstate) (rid : N) (off : Z),
  RMREP st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkLive rid off ->
  0 < conc st (rid, off) -> conc st (rid, off) + 4096 < 2^64 ->
  evt segs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st (rid, off) + 4096))
                                   (Z_to_bv 64 (conc st (rid, off) + 4096)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10
                                     s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 (za + 0x12c)) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x108)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD RMREP RCTXHEAD
  K_ctxhead K_ctxtail K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_ctxtail; @K_rctx_head_eq]).
  intros until off. intros MR CNT BRK C0 C1b. apply (evtF_evt segs allF).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite CNT in C1.
  pose proof (K_ctxtail _ _ MR) as C6.
  unfold ctx_tail_cells, brk_word in C6. rewrite BRK in C6.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1, C6.
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 and lock + 920 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in C6 by lia.
  st1. st1. rewrite bv_eqb_refl. cbn [negb]. cbv iota.
  st1. st1. st1.
  assert (CF : bv_eqb (Z_to_bv 64 (conc st (rid, off))) (Z_to_bv 64 (-1)) = false)
    by (unfold bv_eqb; rewrite (unsigned_lit (conc st (rid, off))) by lia;
        change (bv_unsigned (Z_to_bv 64 (-1))) with (2^64 - 1)%Z; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  st1.
  assert (CF : bv_eqb (Z_to_bv 64 (conc st (rid, off))) (Z_to_bv 64 0) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by zg9; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  st1. st1. st1. pcnorm.
  apply evtF_done. reflexivity.
Qed.


Lemma p9_ram_bu_mid : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 :
  byte) (q1 : list byte) (q2 : word) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur < 2^64 -> cur mod 4096 = 0 ->
  rw_cells segs m (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv segs m ->
  evt segs (fun ms' => exists a2' m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) a2' a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                        t6)
                 F (Z_to_bv 64 (za + 0x168)) fc None m' (seg_rom segs)
        /\ munch [(s___malloc_context + 920, s___malloc_context + 928)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ rw_cells segs m' (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 cur) (Z_to_bv 64 4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x148)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD]).
  intros until cur. intros CR CAL TC MI. apply (evtF_evt segs allF).
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 920 and lock + 928 *)
  pose proof p9_am_lock_ctx as LC.
  pose proof (munch_refl [(s___malloc_lock + 928, s___malloc_lock + 936)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (land_neg_aligned cur CR CAL) as AL.
  assert (AL' : Z.land 4095 (bv_unsigned (Z_to_bv 64 (0 + - cur))) = 0) by (rewrite Z.land_comm; exact AL).
  change (cur mod 4096 = 0) with (pgal cur) in CAL.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in TC by lia.
  st1. st1. rewrite ?p9_land_ones_bv, ?AL, ?AL'. st1. st1.
  replace (0 + cur) with cur by lia.
  st1. st1. st1. st1.
  replace (s___malloc_lock + 920) with (s___malloc_context + 912) in TC by lia.
  replace (s___malloc_lock + 928) with (s___malloc_context + 920) in MU by lia.
  replace (s___malloc_lock + 936) with (s___malloc_context + 928) in MU by lia.
  pcnorm.
  apply evtF_done. do 2 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    exact TC.
Qed.

Lemma p9_ram_bu_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 :
  byte) (q1 : list byte) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur -> cur + 8192 < 2^64 ->
  rw_cells segs m (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] ->
  evt segs (fun ms' => ms' = MS (mkR (Z_to_bv 64 (za + 0x18c)) sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur +
    8192))
                                   (Z_to_bv 64 cur) (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 50) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10
                                     s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 s___mmap) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x16c)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD]).
  intros until cur. intros C0 C1b TC. apply (evtF_evt segs allF).
  (* the code addresses the context from the lock word (s3 = lock): the fact at lock + 920 *)
  pose proof p9_am_lock_ctx as LC.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in TC by lia.
  st1. rewrite bv_eqb_refl. cbn [negb]. cbv iota.
  st1. st1. st1. st1. st1. st1. st1.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_ram_b_store : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells segs m s___malloc_context [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells segs m (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv segs m ->
  evt segs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) a0 a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                        t6)
                 F (Z_to_bv 64 (za + 0x218)) fc None m' (seg_rom segs)
        /\ munch [(s___malloc_context + 40, s___malloc_context + 48); (s___malloc_context + 920, s___malloc_context +
          928)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ rw_cells segs m' s___malloc_context [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8
          w8; C8 w9; C8 w10]
        /\ rw_cells segs m' (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x18c)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD]).
  intros until nw. intros NW HC TC MI. apply (evtF_evt segs allF).
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 and lock + 920, the
     written cells at lock + 48 and lock + 928 *)
  pose proof p9_am_lock_ctx as LC.
  pose proof (munch_refl [(s___malloc_lock + 48, s___malloc_lock + 56);
                          (s___malloc_lock + 928, s___malloc_lock + 936)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  rewrite <- LC in HC.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in TC by lia.
  st1. st1. rewrite ?(unsigned_lit nw) by lia. replace (nw + - (4096)) with (nw - 4096) by lia.
  st1. change (Z.shiftr 4096 12) with 1. st1. st1.
  rewrite LC in HC.
  replace (s___malloc_lock + 920) with (s___malloc_context + 912) in TC by lia.
  replace (s___malloc_lock + 48) with (s___malloc_context + 40) in MU by lia.
  replace (s___malloc_lock + 56) with (s___malloc_context + 48) in MU by lia.
  replace (s___malloc_lock + 928) with (s___malloc_context + 920) in MU by lia.
  replace (s___malloc_lock + 936) with (s___malloc_context + 928) in MU by lia.
  pcnorm.
  apply evtF_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split;
    [exact HC| exact TC].
Qed.

Lemma p9_ram_bl_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells segs m s___malloc_context [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells segs m (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv segs m ->
  evt segs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                        t6)
                 F (Z_to_bv 64 (za + 0x218)) fc None m' (seg_rom segs)
        /\ munch [(s___malloc_context + 40, s___malloc_context + 48); (s___malloc_context + 920, s___malloc_context +
          928)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ rw_cells segs m' s___malloc_context [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8
          w8; C8 w9; C8 w10]
        /\ rw_cells segs m' (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x130)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD]).
  intros until nw. intros NW HC TC MI. apply (evtF_evt segs allF).
  st1. rewrite bv_eqb_refl. cbv iota. pcnorm.
  apply evt_evtF_allF.
  eapply (p9_ram_b_store sp gp tp t0 t1 t2 _ a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 w0 w1 w2 w3
    w4 w5 w6 w7 w8 w9 w10 q0 q1 q2 F fc m nw NW HC TC MI).
Qed.

Lemma p9_ram_brk_dead : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1
  : word)
    (q0 : byte) (q1 : list byte) (q2 : word) F fc (m0 m : word -> option byte) (st : mstate),
  RMREP st m0 -> munch [(s___malloc_context + 920, s___malloc_context + 928)]%Z m0 m -> wmono segs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 ->
  rw_cells segs m (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 q2] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 ->
    mem_inv segs m ->
  evt segs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                        t6) F (Z_to_bv 64 (za + 0x1b8)) fc None m' (seg_rom segs)
        /\ munch [(s___malloc_context + 920, s___malloc_context + 928)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ RMREP (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x1a0)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RREPFOOT RCTXHEAD K_ctxhead K_ctxtail K_rctx_head_eq
  K_rrepfoot_eq K_rmrep_ctx_frameW K_rrw_cells_agree.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD;
  @RMREP; @RREPFOOT; @RCTXHEAD; @K_ctxhead; @K_ctxtail; @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmrep_ctx_frameW;
  @K_rrw_cells_agree]).
  intros until st. intros MR MU0 WM0 CNT TC -> -> MI. apply (evtF_evt segs allF).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite CNT in C1. unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  lazymatch type of C1 with rw_cells _ _ _ ?cs =>
    assert (C1' : rw_cells segs m s___malloc_context cs)
      by (eapply K_rrw_cells_agree; [exact C1| | exact WM0]; cbn [cells_size csize Nat.add]; intros y Hy; apply MU0;
          rewrite wa_unsigned by lia; cbn; lia) end.
  clear C1.
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 and lock + 920, the
     written cell at lock + 928 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1'.
  pose proof (munch_refl [(s___malloc_lock + 928, s___malloc_lock + 936)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in TC by lia.
  st1. st1. st1. st1. rewrite bv_eqb_refl. cbv iota. pcnorm.
  replace (s___malloc_lock + 920) with (s___malloc_context + 912) in TC by lia.
  replace (s___malloc_lock + 928) with (s___malloc_context + 920) in MU by lia.
  replace (s___malloc_lock + 936) with (s___malloc_context + 928) in MU by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR' : RMREP (upd_ctx (set_brk BrkDead) st) mX) end.
  { eapply (p9_am_ctx_frameW st _ m0 _ [(s___malloc_context + 920, s___malloc_context + 928)]%Z MR); try reflexivity.
    - first [exact MU0 | eapply munch_trans; [exact MU0| exact MU]].
    - first [exact WM0 | eapply wmono_trans; [exact WM0| exact WM]].
    - intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - left. unfold ctx_tail_cells, brk_word. cbn [ctx upd_ctx s_ctx set_brk c_brk c_seq].
      replace (wz (2 ^ 64 - 1)) with (Z_to_bv 64 (-1)) by (apply Z_to_bv_eqm; reflexivity).
      lazymatch goal with H : rw_cells segs ?mX (s___malloc_context + 912) _ |- _ => exact H end. }
  apply evtF_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact
    MR'.
Qed.

Lemma p9_ram_bl_fail : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    F fc (m : word -> option byte) (st : mstate) (old : Z),
  RMREP st m -> c_avail_meta_area_count (ctx st) = 0 -> 0 < old -> old + 4096 < 2^64 -> mem_inv segs m ->
  evt segs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                        t6) F (Z_to_bv 64 (za + 0x1b8)) fc None m' (seg_rom segs)
        /\ munch [(s___malloc_context + 920, s___malloc_context + 928)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ RMREP (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 old) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x130)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RREPFOOT RCTXHEAD K_ctxhead K_ctxtail K_rctx_head_eq
  K_rrepfoot_eq K_rmrep_ctx_frameW K_rrw_cells_agree.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD;
  @RMREP; @RREPFOOT; @RCTXHEAD; @K_ctxhead; @K_ctxtail; @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmrep_ctx_frameW;
  @K_rrw_cells_agree]).
  intros until old. intros MR CNT O0 O1 MI. apply (evtF_evt segs allF).
  pose proof (K_ctxtail _ _ MR) as C6. unfold ctx_tail_cells in C6.
  st1.
  assert (CF : bv_eqb (Z_to_bv 64 old) (Z_to_bv 64 (old + 4096)) = false) by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  st1. pcnorm.
  apply evt_evtF_allF.
  eapply (p9_ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc
    m m st MR (munch_refl _ m) (wmono_refl segs m) CNT C6 eq_refl eq_refl MI).
Qed.

Lemma p9_ram_bu_fail : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) F fc (m0 m : word -> option byte) (st : mstate) (cur : Z),
  RMREP st m0 -> munch [(s___malloc_context + 920, s___malloc_context + 928)]%Z m0 m -> wmono segs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 -> 0 < cur -> cur < 2^64 ->
  rw_cells segs m (s___malloc_context + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] -> q0 = b8 (c_seq (ctx st)) -> q1 =
    zeros 7 -> mem_inv segs m ->
  evt segs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                        t6) F (Z_to_bv 64 (za + 0x1b8)) fc None m' (seg_rom segs)
        /\ munch [(s___malloc_context + 920, s___malloc_context + 928)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ RMREP (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 cur) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x16c)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RREPFOOT RCTXHEAD K_ctxhead K_ctxtail K_rctx_head_eq
  K_rrepfoot_eq K_rmrep_ctx_frameW K_rrw_cells_agree.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD;
  @RMREP; @RREPFOOT; @RCTXHEAD; @K_ctxhead; @K_ctxtail; @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmrep_ctx_frameW;
  @K_rrw_cells_agree]).
  intros until cur. intros MR MU0 WM0 CNT C0 C1b TC -> -> MI. apply (evtF_evt segs allF).
  st1.
  assert (CF : negb (bv_eqb (Z_to_bv 64 cur) (Z_to_bv 64 (cur + 8192))) = true).
  { apply Bool.negb_true_iff. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
    apply Z.eqb_neq. rewrite (Z.mod_small cur) by lia. Z.div_mod_to_equations. lia. }
  rewrite CF; clear CF. cbv iota. pcnorm.
  apply evt_evtF_allF.
  eapply (p9_ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc
    m0 m st MR MU0 WM0 CNT TC eq_refl eq_refl MI).
Qed.

(* simpl_sizes for the walks below: Lib/MachineStepsAndNumberGoals.Step's, with the size of a cell of 4072 zeros written
   as 4072 first *)
Local Ltac MachineStepsAndNumberGoals.Step.simpl_sizes ::=
  rewrite ?app_length;
  try change (Z.of_nat (cells_size [CB 4072 (zeros 4072)])) with 4072;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1, ?app_length; cbn [length].

Lemma p9_ram_carve2 : forall (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw
  s0o s1o s2o s3o s4o : word) F fc
    (m0 m : word -> option byte) (junk : list byte) (lo : Z) (st0 st : mstate) (p : aptr) (r : region),
  RMREP st m -> mem_inv segs m -> s_regions st = s_regions st0 ->
  (s_regions st) !! (fst p) = Some r -> r_kind r <> RKGroup -> 0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) ->
  pgal (snd p) -> lr_lo r <= r_base r + snd p ->
  (s_areas st) !! p = None -> (forall k, 0 <= k < NSLOTS -> (s_metas st) !! (aadd p (AREA_HDR + META_SIZE * k)) = None) ->
  0 <= c_secret (ctx st) < 2^64 -> c_init_done (ctx st) = 1 ->
  rw_cells segs m (conc st p) [C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0)] ->
  rw_cells segs m (conc st p + 24) [CB 4072 (zeros 4072)] ->
  RPRES (p9_ram_fp st0 lo (bv_unsigned sp)) m0 m -> wmono segs m0 m ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  let stC := upd_ctx (set_meta_area_tail (Some p)) st in
  let stD := set_areas (<[p := mkArea (c_secret (ctx st)) None NSLOTS]> (s_areas stC)) stC in
  evt segs (p9_ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
               (am_took stD (aadd p AREA_HDR) 100) (Z_to_bv 64 (conc st p + 24)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (conc st p)) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x244)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock ZRG_s___malloc_context ZRG_s___libc ZIMG ZORD
  RMREP RWF RREPFOOT RPRES RCTXHEAD K_guard K_ctxhead K_ctxtail K_wf K_rctx_head_eq K_rrepfoot_eq K_rmrep_transport_high
  K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rmrep_transport_unowned K_rarea_conc K_rarea_lr_lo
  K_rmrep_ctx_frameW K_rpres_except_of_munch_cov K_rpres_except_mono K_rpres_except_trans K_rregion_facts
  K_rrw_cells_of_zeros K_rmrep_new_area K_rfresh_page_avoids.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZRG_s___libc; @ZIMG; @ZORD; @RMREP; @RWF; @RREPFOOT; @RPRES;
  @RCTXHEAD; @K_guard; @K_ctxhead; @K_ctxtail; @K_wf; @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmrep_transport_high;
  @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rmrep_transport_unowned; @K_rarea_conc;
  @K_rarea_lr_lo; @K_rmrep_ctx_frameW; @K_rpres_except_of_munch_cov; @K_rpres_except_mono; @K_rpres_except_trans;
  @K_rregion_facts; @K_rrw_cells_of_zeros; @K_rmrep_new_area; @K_rfresh_page_avoids]).
  intros until r. intros MR MI ER0 Hr NK S0 S1 SAL SLR ANone FRESH SEC HID HDR0 REST PE0 WM0 FR ST LO LOLE stC stD.
  apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (p9_am_ctxhead _ _ MR) as C1.
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  pose proof (conc_region' st p r Hr) as Cp.
  destruct (K_rregion_facts _ _ _ _ MR Hr) as (RB0 & RBAL & RBC & _ & RF). atop_facts.
  pose proof (lr_lo_ge r) as LRG. pose proof (round_up_pg_ge (r_len r)) as RU.
  specialize (RF ltac:(lia)).
  assert (PD : conc st p + 4096 <= img_rw \/ img_top <= conc st p) by lia.
  assert (PB : 0 <= conc st p /\ conc st p + 4096 <= lo) by lia.
  clear RBAL RB0 RF LRG RU.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (s___malloc_lock + 8, s___malloc_lock + 936);
                          (conc st p, conc st p + 4096)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(s___malloc_lock + 72, s___malloc_lock + 80)]%Z mX) as MUc;
    pose proof (wmono_refl segs mX) as WMc end.
  st1. st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MRC : RMREP stC mX) end.
  { eapply (p9_am_ctx_frameW st stC _ _ _ MR MUc WMc); try reflexivity.
    - intros lo' hi' [E|[]]; inversion E; subst; lia.
    - left. rewrite <- LC.
      cbn [ctx stC upd_ctx s_ctx set_meta_area_tail c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
            c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
      unfold pw at 4. cbn [oconc]. change (conc stC p) with (conc st p). exact C1.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia. }
  clear MUc WMc.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(conc st p, conc st p + 4096)]%Z mX) as MUp; pose proof (wmono_refl segs mX) as WMp end.
  st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MRC3 : RMREP stC mX) end.
  { eapply K_rmrep_transport_unowned; [exact MRC | exact MUp | exact WMp |].
    intros lo' hi' a [E|[]] Ha. inversion E; subst lo' hi'. eapply (K_rfresh_page_avoids stC _ p r a MRC); try
      assumption. }
  clear MUp WMp MRC.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MRD : RMREP stD mX) end.
  { unfold stD. eapply (K_rmrep_new_area stC _ p r (c_secret (ctx st))); try first [exact MRC3 | exact Hr | exact NK |
    exact S0 | exact S1 | exact SLR | exact ANone | exact FRESH | idtac].
    - exact SAL.
    - change (conc stC p) with (conc st p). rewrite HID, Z.mul_1_r in HDR0. exact HDR0.
    - intros k Hk. change (conc stC p) with (conc st p). rewrite meta_cells_meta0.
      destruct REST as [[_ B] W]. change (cells_size [CB 4072 (zeros 4072)]) with 4072%nat in W. cbn [cells_bytes cbytes cells_size csize Nat.add] in B, W. rewrite app_nil_r in B.
      replace (conc st p + AREA_HDR + META_SIZE * k) with ((conc st p + 24) + 40 * k) by (unfold AREA_HDR, META_SIZE; lia).
      eapply (K_rrw_cells_of_zeros _ (conc st p + 24) 4072%nat (40 * k));
        [exact B| exact W| cbn; ftauto| reflexivity| lia| cbn [cells_size csize Nat.add]; unfold NSLOTS in Hk; lia].
    - change (conc stC p) with (conc st p).
      destruct REST as [[_ B] W]. change (cells_size [CB 4072 (zeros 4072)]) with 4072%nat in W. cbn [cells_bytes cbytes cells_size csize Nat.add] in B, W. rewrite app_nil_r in B.
      replace (conc st p + 4064) with ((conc st p + 24) + 4040) by lia.
      eapply (K_rrw_cells_of_zeros _ (conc st p + 24) 4072%nat 4040);
        [exact B| exact W| cbn; split; [reflexivity| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; reflexivity|
         zg9| cbn [cells_size csize Nat.add]; zg9]. }
  clear MRC3 HDR0 REST.
  assert (MSq : meta_slot stD (aadd p AREA_HDR)).
  { exists p, (mkArea (c_secret (ctx st)) None NSLOTS), 0. split; [| split; [unfold NSLOTS; zg9| unfold AREA_HDR,
    META_SIZE; rewrite Z.mul_0_r, Z.add_0_r; reflexivity]].
    unfold stD. cbn [s_areas set_areas]. rewrite lookup_insert_eq. reflexivity. }
  assert (CQ : conc st p + 24 = conc stD (aadd p AREA_HDR)).
  { change (conc stD (aadd p AREA_HDR)) with (conc st (aadd p AREA_HDR)). rewrite (conc_aadd st p AREA_HDR) by (rewrite Hr; eauto). reflexivity. }
  rewrite CQ.
  apply evt_evtF_allF. eapply evt_mono.
  { eapply (p9_ram_b0 sp gp tp _ _ _ s0 _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o s4o F fc
    _ junk lo 100 stD (aadd p AREA_HDR));
      [exact MRD | assumption | exact MSq | zg9 | | | atop_facts; lia | lia].
    - lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -64) _ |- _ => exact H end.
    - lazymatch goal with H : stk segs ?mX lo _ |- _ => exact H end. }
  intros ms' RP. unfold p9_ram_ret_post in RP |- *.
  destruct RP as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & m' & -> & PE' & WM' & MI' & ST' & MR').
  do 15 eexists. split; [reflexivity|].
  split.
  { eapply K_rpres_except_trans; [exact PE0|].
    apply (K_rpres_except_of_munch_cov (p9_ram_fp st0 lo (bv_unsigned sp))) in MU; [|exact WM|].
    - eapply K_rpres_except_trans; [exact MU|]. eapply K_rpres_except_mono; [exact PE'|]. intros a Ha.
      apply (proj1 (p9_ram_fp_same st0 stD lo _ a ltac:(rewrite <- ER0; reflexivity))). exact Ha.
    - cbn [ivs_covered]. split; [|split; [|split; [|exact I]]].
      + intros x Hx. apply p9_ram_fp_stack. lia.
      + intros x Hx. apply p9_ram_fp_ctx. lia.
      + intros x Hx. eapply (p9_ram_fp_region st0 lo _ x (fst p) r); [rewrite <- ER0; exact Hr| exact NK|].
        pose proof (lr_lo_ge r). lia. }
  split; [eapply wmono_trans; [exact WM0| exact WM']|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
Qed.

Lemma p9_ram_carve_walk : forall (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1
  raw s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (p : aptr) (r : region),
  RMREP st m -> mem_inv segs m ->
  (s_regions st) !! (fst p) = Some r -> r_kind r <> RKGroup -> 0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) ->
  pgal (snd p) -> lr_lo r <= r_base r + snd p ->
  (s_areas st) !! p = None -> (forall k, 0 <= k < NSLOTS -> (s_metas st) !! (aadd p (AREA_HDR + META_SIZE * k)) = None) ->
  (forall tl, c_meta_area_tail (ctx st) = Some tl -> is_Some ((s_areas st) !! tl)) ->
  1 <= c_avail_meta_area_count (ctx st) < 2^64 -> 0 <= c_secret (ctx st) < 2^64 -> c_init_done (ctx st) = 1 ->
  bytes_at segs m (conc st p) (zeros 4096) -> wr_at segs m (conc st p) 4096 ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt segs (p9_ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo (carve_st st p) m
               (am_took (carve_st st p) (aadd p AREA_HDR) 100) (Z_to_bv 64 (conc st p + 24)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (conc st p)) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x218)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock ZRG_s___malloc_context ZRG_s___libc ZIMG ZORD
  RMREP RWF RREPFOOT RPRES RCTXHEAD K_guard K_ctxhead K_ctxtail K_wf K_wf_dj K_area_hdr K_rctx_head_eq K_rrepfoot_eq
  K_rmrep_transport_high K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rmrep_transport_unowned
  K_rarea_conc K_rarea_lr_lo K_rmrep_ctx_frameW K_rpres_except_of_munch_cov K_rpres_except_mono K_rpres_except_trans
  K_rregion_facts K_rrw_cells_of_zeros K_rmrep_set_area_next K_rmrep_new_area K_rfresh_page_avoids.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZRG_s___libc; @ZIMG; @ZORD; @RMREP; @RWF; @RREPFOOT; @RPRES;
  @RCTXHEAD; @K_guard; @K_ctxhead; @K_ctxtail; @K_wf; @K_wf_dj; @K_area_hdr; @K_rctx_head_eq; @K_rrepfoot_eq;
  @K_rmrep_transport_high; @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame;
  @K_rmrep_transport_unowned; @K_rarea_conc; @K_rarea_lr_lo; @K_rmrep_ctx_frameW; @K_rpres_except_of_munch_cov;
  @K_rpres_except_mono; @K_rpres_except_trans; @K_rregion_facts; @K_rrw_cells_of_zeros; @K_rmrep_set_area_next;
  @K_rmrep_new_area; @K_rfresh_page_avoids]).
  intros until r. intros MR MI Hr NK S0 S1 SAL SLR ANone FRESH TL CNT SEC HID ZB ZW FR ST LO LOLE.
  apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_wf _ _ MR) as WF. pose proof (p9_am_ctxhead _ _ MR) as C1.
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  pose proof (conc_region' st p r Hr) as Cp.
  destruct (K_rregion_facts _ _ _ _ MR Hr) as (RB0 & RBAL & RBC & _ & RF). atop_facts.
  pose proof (lr_lo_ge r) as LRG. pose proof (round_up_pg_ge (r_len r)) as RU.
  specialize (RF ltac:(lia)).
  assert (HDR0 : rw_cells segs m (conc st p) [C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0)]).
  { rewrite <- (Z.add_0_r (conc st p)).
    eapply (K_rrw_cells_of_zeros m (conc st p) 4096%nat 0);
      [exact ZB| exact ZW| cbn; ftauto| reflexivity| zg9| cbn; zg9]. }
  assert (REST : rw_cells segs m (conc st p + 24) [CB 4072 (zeros 4072)]).
  { eapply (K_rrw_cells_of_zeros m (conc st p) 4096%nat 24);
      [exact ZB| exact ZW| cbn [cells_wf]; split; [first [reflexivity | apply zeros_length]| exact I] |
       change (cells_size [CB 4072 (zeros 4072)]) with 4072%nat; cbn [cells_bytes cbytes cells_size csize Nat.add];
       rewrite app_nil_r; reflexivity| zg9|
       change (cells_size [CB 4072 (zeros 4072)]) with 4072%nat; cbn; zg9]. }
  clear ZB ZW.
  atop_facts.
  assert (PD : conc st p + 4096 <= img_rw \/ img_top <= conc st p) by lia.
  assert (PB : 0 <= conc st p /\ conc st p + 4096 <= lo) by lia.
  clear RBAL RF RU.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (s___malloc_lock + 8, s___malloc_lock + 936);
                          (conc st p, conc st p + 4096)]%Z m) as MU0.
  pose proof (wmono_refl segs m) as WM0.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(s___malloc_lock + 48, s___malloc_lock + 56);
                            (s___malloc_lock + 80, s___malloc_lock + 88)]%Z mX) as MUc;
    pose proof (wmono_refl segs mX) as WMc end.
  st1. st1. st1. st1. st1. st1. st1.
  set (st1 := upd_ctx (fun c => set_avail_meta_areas (Some (aadd p 4096)) (set_avail_meta_area_count (c_avail_meta_area_count c - 1) c)) st).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR1 : RMREP st1 mX) end.
  { eapply (p9_am_ctx_frameW st st1 _ _ _ MR MUc WMc); try reflexivity.
    - intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - left. rewrite <- LC.
      cbn [ctx st1 upd_ctx s_ctx set_avail_meta_areas set_avail_meta_area_count c_secret c_init_done c_mmap_counter
            c_free_meta_head c_avail_meta
            c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
      unfold pw at 5. cbn [oconc]. change (conc st1 (aadd p 4096)) with (conc st (aadd p 4096)).
      rewrite (conc_aadd st p 4096) by (rewrite Hr; eauto). unfold wz at 6 7.
      lazymatch goal with H : rw_cells segs ?mX (s___malloc_lock + 8) _ |- _ => exact H end.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[E|[]]]; inversion E; subst; lia. }
  clear MUc WMc.
  st1.
  destruct (c_meta_area_tail (ctx st)) as [tl|] eqn:HT.
  -
    destruct (TL tl eq_refl) as [ar Har].
    destruct (K_rarea_conc st tl ar WF Har) as (rt & Hrt & Ct & St0 & St1 & StL & NKt & RBt & RBAt & RBCt). atop_facts.
    pose proof (K_rarea_lr_lo st tl ar rt WF Har Hrt) as LRt.
    destruct (K_rregion_facts _ _ _ _ MR Hrt) as (_ & _ & _ & _ & RFt). specialize (RFt ltac:(lia)).
    assert (TD : conc st tl + 4096 <= img_rw \/ img_top <= conc st tl) by lia.
    assert (TB : 0 < conc st tl /\ conc st tl + 4096 <= lo) by lia.
    assert (TP : conc st tl + 4096 <= conc st p \/ conc st p + 4096 <= conc st tl).
    { destruct (N.eq_dec (fst tl) (fst p)) as [E|NE].
      - rewrite E, Hr in Hrt. assert (rt = r) by congruence. subst rt.
        assert (NEo : snd tl <> snd p) by (intros E2; assert (tl = p) by (clear - E E2; destruct tl, p; cbn in *; congruence); subst tl; rewrite ANone in Har; discriminate).
        unfold pgal in SAL. clear - Ct Cp NEo SAL StL E. Z.div_mod_to_equations. lia.
      - destruct (K_wf_dj _ WF _ _ _ _ Hrt Hr NE); lia. }
    clear RBAt StL RFt St0 St1 LRt RBt RBCt.
    unfold pw. cbn [oconc]. unfold wz.
    assert (CF : bv_eqb (Z_to_bv 64 (conc st tl)) (Z_to_bv 64 0) = false) by (unfold bv_eqb; rewrite !unsigned_lit by
      zg9; apply Z.eqb_neq; lia).
    rewrite CF. clear CF.
    pose proof (K_area_hdr _ _ MR1 tl ar Har) as ARh.
    change (conc st1 tl) with (conc st tl) in ARh.
    apply (munch_grow2 _ (conc st tl, conc st tl + 4096)) in MU0.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(conc st tl + 8, conc st tl + 16)]%Z mX) as MUa; pose proof (wmono_refl segs mX) as WMa
        end.
    st1. st1.
    set (st2 := set_areas (<[tl := mkArea (a_check ar) (Some p) (a_nslots ar)]> (s_areas st1)) st1).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR2 : RMREP st2 mX) end.
    { eapply (K_rmrep_set_area_next st1 _ _ tl ar p MR1 Har); [cbn; rewrite Hr; eauto| exact MUa| exact WMa|].
      change (conc st1 tl) with (conc st tl). change (conc st1 p) with (conc st p). unfold wz at 2. exact ARh. }
    clear MUa WMa ARh MR1.
    rewrite (carve_st_some st p tl ar HT Har ANone). cbv zeta. fold st1. fold st2.
    apply evt_evtF_allF. eapply evt_mono.
    { eapply (p9_ram_carve2 sp gp tp _ _ _ s0 _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o
      s4o F fc m _ junk lo st st2 p r);
        first [exact MR2 | reflexivity | exact Hr | exact NK | exact S0 | exact S1 | exact SAL | exact SLR | exact FRESH | exact SEC | exact HID | exact WM0 | idtac].
      - lazymatch goal with H : mem_inv segs ?mX |- _ => exact H end.
      - cbn [s_areas set_areas upd_ctx st2 st1]. rewrite lookup_insert_ne; [exact ANone|]. intros ->. rewrite ANone in Har; discriminate.
      - lazymatch goal with H : rw_cells segs ?mX (conc st p) _ |- _ => exact H end.
      - lazymatch goal with H : rw_cells segs ?mX (conc st p + 24) _ |- _ => exact H end.
      - apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU0; [exact MU0|exact WM0|].
        cbn [ivs_covered]. split; [|split; [|split; [|split; [|exact I]]]].
        + intros x Hx. apply p9_ram_fp_stack. lia.
        + intros x Hx. eapply p9_ram_fp_area; [exact MR| exact Har| lia].
        + intros x Hx. apply p9_ram_fp_ctx. lia.
        + intros x Hx. eapply (p9_ram_fp_region st lo _ x (fst p) r); [exact Hr| exact NK| lia].
      - lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -64) _ |- _ => exact H end.
      - lazymatch goal with H : stk segs ?mX lo _ |- _ => exact H end.
      - atop_facts; lia.
      - lia. }
    intros ms' RP. exact RP.
  -
    unfold pw. cbn [oconc]. unfold wz.
    change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true. cbv iota. pcnorm.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(s___malloc_lock + 64, s___malloc_lock + 72)]%Z mX) as MUc;
      pose proof (wmono_refl segs mX) as WMc end.
    st1.
    set (st2 := upd_ctx (set_meta_area_head (Some p)) st1).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR2 : RMREP st2 mX) end.
    { eapply (p9_am_ctx_frameW st1 st2 _ _ _ MR1 MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst; lia.
      - left. rewrite <- LC.
        cbn [ctx st2 st1 upd_ctx s_ctx set_meta_area_head set_avail_meta_areas set_avail_meta_area_count c_secret
              c_init_done c_mmap_counter c_free_meta_head c_avail_meta
              c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        rewrite HT. unfold pw. cbn [oconc]. change (conc st2 ?q) with (conc st q). change (conc st2 p) with (conc st p).
        rewrite (conc_aadd st p 4096) by (rewrite Hr; eauto). unfold wz.
        lazymatch goal with H : rw_cells segs ?mX (s___malloc_lock + 8) _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; lia. }
    clear MUc WMc MR1.
    rewrite (carve_st_none st p HT ANone). cbv zeta. fold st1. fold st2.
    apply evt_evtF_allF. eapply evt_mono.
    { eapply (p9_ram_carve2 sp gp tp _ _ _ s0 _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o
      s4o F fc m _ junk lo st st2 p r);
        first [exact MR2 | reflexivity | exact Hr | exact NK | exact S0 | exact S1 | exact SAL | exact SLR | exact ANone | exact FRESH | exact SEC | exact HID | exact WM0 | idtac].
      - lazymatch goal with H : mem_inv segs ?mX |- _ => exact H end.
      - lazymatch goal with H : rw_cells segs ?mX (conc st p) _ |- _ => exact H end.
      - lazymatch goal with H : rw_cells segs ?mX (conc st p + 24) _ |- _ => exact H end.
      - apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU0; [exact MU0|exact WM0|].
        cbn [ivs_covered]. split; [|split; [|split; [|exact I]]].
        + intros x Hx. apply p9_ram_fp_stack. lia.
        + intros x Hx. apply p9_ram_fp_ctx. lia.
        + intros x Hx. eapply (p9_ram_fp_region st lo _ x (fst p) r); [exact Hr| exact NK| lia].
      - lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -64) _ |- _ => exact H end.
      - lazymatch goal with H : stk segs ?mX lo _ |- _ => exact H end.
      - atop_facts; lia.
      - lia. }
    intros ms' RP. exact RP.
Qed.

(* computes the context's fields after its setters *)
Local Ltac ctx_cells_cbn :=
  cbn [ctx set_head upd_ctx s_ctx set_free_meta_head set_avail_meta set_avail_meta_count c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
       c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].

Lemma p9_ram_deq : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw
  s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (h nx pv : aptr),
  RMREP st m -> mem_inv segs m ->
  c_free_meta_head (ctx st) = Some h -> meta_slot st h ->
  m_next (get_meta_rec st h) = Some nx -> m_prev (get_meta_rec st h) = Some pv ->
  meta_slot st nx -> meta_slot st pv -> (nx = h <-> pv = h) ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt segs (p9_ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m (dequeue LFree h st)
    (Z_to_bv 64 (conc st h)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0xb4)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock ZRG_s___malloc_context ZRG_s___libc ZIMG ZORD
  RMREP RWF RREPFOOT RPRES RCTXHEAD K_guard K_ctxhead K_ctxtail K_wf K_rctx_head_eq K_rrepfoot_eq K_rmrep_transport_high
  K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rconc_meta_inj K_rarea_conc K_rarea_lr_lo
  K_rmrep_ctx_frameW K_rpres_except_of_munch_cov K_rpres_except_mono K_rpres_except_trans.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZRG_s___libc; @ZIMG; @ZORD; @RMREP; @RWF; @RREPFOOT; @RPRES;
  @RCTXHEAD; @K_guard; @K_ctxhead; @K_ctxtail; @K_wf; @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmrep_transport_high;
  @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rconc_meta_inj; @K_rarea_conc; @K_rarea_lr_lo;
  @K_rmrep_ctx_frameW; @K_rpres_except_of_munch_cov; @K_rpres_except_mono; @K_rpres_except_trans]).
  intros until pv. intros MR MI FMH MSh HN HP MSn MSp SELF FR ST LO LOLE. apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_rmeta_slot_bounds st m h MR MSh) as (HB0 & HB1 & HB2 & _).
  pose proof (K_rmeta_slot_bounds st m nx MR MSn) as (NB0 & NB1 & NB2 & _).
  pose proof (K_rmeta_slot_bounds st m pv MR MSp) as (PB0 & PB1 & PB2 & _).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite FMH in C1.
  (* the code addresses the context from the lock word (s3 = lock): the facts at lock + 8 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (conc st h, conc st h + 40);
                          (conc st pv, conc st pv + 40); (conc st nx, conc st nx + 40);
                          (s___malloc_lock + 8, s___malloc_lock + 936)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  st1. st1.
  assert (CF : bv_eqb (Z_to_bv 64 (conc st h)) (Z_to_bv 64 0) = false) by (unfold bv_eqb; rewrite !unsigned_lit by zg9;
    apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  rmeta_chunk MR MSh CH. rewrite HN, HP in CH. cbn [oconc] in CH.
  st1. clear CH.
  st1. if_cases K; zify_cond K.
  -
    assert (Enx : nx = h).
    { rewrite ?unsigned_lit in K by lia. exact (K_rconc_meta_inj st m h nx MR MSh MSn ltac:(first [exact K | symmetry;
      exact K])). }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(s___malloc_lock + 24, s___malloc_lock + 32)]%Z mX) as MUc;
      pose proof (wmono_refl segs mX) as WMc end.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR1 : RMREP (set_head LFree None st) mX) end.
    { eapply (p9_am_ctx_frameW st _ _ _ _ MR MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. lia.
      - left. rewrite <- LC. ctx_cells_cbn. unfold pw at 1. cbn [oconc]. unfold pw. unfold wz at 4.
        lazymatch goal with H : rw_cells segs ?mX (s___malloc_lock + 8) _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia. }
    clear MUc WMc C1.
    st1.
    assert (EQ : dequeue LFree h st = upd_meta h clr_links (set_head LFree None st)).
    { rewrite dequeue_mid. unfold deq_mid. rewrite HN, <- Enx, optr_eqb_refl. reflexivity. }
    rewrite EQ.
    change (conc st h) with (conc (set_head LFree None st) h).
    apply evt_evtF_allF. eapply evt_mono.
    { eapply (p9_ram_tail sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o
      s4o F fc _ junk lo (set_head LFree None st) h);
        [exact MR1 | | apply meta_slot_same_areas with st; [reflexivity| exact MSh] | | | atop_facts; lia | lia].
      - lazymatch goal with H : mem_inv segs ?mX |- _ => exact H end.
      - lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -64) _ |- _ => exact H end.
      - lazymatch goal with H : stk segs ?mX lo _ |- _ => exact H end. }
    intros ms' RP. unfold p9_ram_ret_post in RP |- *.
    destruct RP as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & m' & -> & PE' & WM' & MI' & ST' & MR').
    do 15 eexists. split; [reflexivity|].
    split.
    { apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU; [|exact WM|].
      - eapply K_rpres_except_trans; [exact MU|]. eapply K_rpres_except_mono; [exact PE'|]. intros a Ha. apply (proj1
        (p9_ram_fp_same st _ lo _ a eq_refl)). exact Ha.
      - cbn [ivs_covered]. repeat split; intros x Hx.
        + apply p9_ram_fp_stack. lia.
        + eapply p9_ram_fp_meta; [exact MR | exact MSh | lia].
        + eapply p9_ram_fp_meta; [exact MR | exact MSp | lia].
        + eapply p9_ram_fp_meta; [exact MR | exact MSn | lia].
        + apply p9_ram_fp_ctx. lia. }
    split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
  -
    assert (NEn : nx <> h) by (intros ->; apply K; reflexivity).
    assert (NEp : pv <> h) by (intros E; apply NEn; apply (proj2 SELF); exact E).
    rmeta_chunk MR MSh CH. rewrite HN, HP in CH. cbn [oconc] in CH.
    st1. clear CH.
    rmeta_open (conc st pv) MUp WMp.
    rmeta_chunk MR MSp CH.
    st1.
    rmeta_close2 MR MSp MUp WMp CH (put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st) MR1 HP HN.
    set (st1 := put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st) in MR1.
    assert (MSh1 : meta_slot st1 h) by (apply meta_slot_put_meta; exact MSh).
    assert (MSn1 : meta_slot st1 nx) by (apply meta_slot_put_meta; exact MSn).
    rmeta_chunk MR1 MSh1 CH. unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    rewrite HN, HP in CH. cbn [oconc] in CH.
    st1. st1. clear CH.
    rmeta_open (conc st nx) MUn WMn.
    rmeta_chunk MR1 MSn1 CH.
    st1.
    rmeta_close2 MR1 MSn1 MUn WMn CH (put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1) MR2 HP HN.
    set (st2 := put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1) in MR2.
    assert (MSh2 : meta_slot st2 h) by (apply meta_slot_put_meta; exact MSh1).
    st1. st1.
    rewrite bv_eqb_refl. cbn [negb]. cbv iota. pcnorm.
    rmeta_chunk MR2 MSh2 CH. unfold st2 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEn; symmetry; exact E).
    unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    rewrite HN, HP in CH. cbn [oconc] in CH.
    st1. clear CH.
    clear C1. pose proof (p9_am_ctxhead _ _ MR2) as C1. rewrite <- LC in C1.
    replace (c_free_meta_head (ctx st2)) with (Some h) in C1 by (symmetry; exact FMH).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(s___malloc_lock + 24, s___malloc_lock + 32)]%Z mX) as MUc;
      pose proof (wmono_refl segs mX) as WMc end.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR3 : RMREP (set_head LFree (Some nx) st2) mX) end.
    { eapply (p9_am_ctx_frameW st2 _ _ _ _ MR2 MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. lia.
      - left. rewrite <- LC. ctx_cells_cbn. unfold pw at 1. cbn [oconc].
        change (conc (set_head LFree (Some nx) st2) nx) with (conc st nx).
        unfold pw. unfold wz at 4.
        lazymatch goal with H : rw_cells segs ?mX (s___malloc_lock + 8) _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia. }
    clear MUc WMc C1.
    st1.
    assert (EQ : dequeue LFree h st = upd_meta h clr_links (set_head LFree (Some nx) st2)).
    { rewrite dequeue_mid. unfold deq_mid. rewrite HN, HP. cbn [optr_eqb negb]. rewrite (aptr_eqb_neq nx h NEn). cbn [negb get_head].
      rewrite !upd_meta_put. fold st1. fold st2. rewrite ctx_put_meta. unfold st1. rewrite ctx_put_meta. rewrite FMH, optr_eqb_refl. reflexivity. }
    rewrite EQ.
    change (conc st h) with (conc (set_head LFree (Some nx) st2) h).
    apply evt_evtF_allF. eapply evt_mono.
    { eapply (p9_ram_tail sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o
      s4o F fc _ junk lo (set_head LFree (Some nx) st2) h);
        [exact MR3 | | apply meta_slot_same_areas with st; [reflexivity| exact MSh] | | | atop_facts; lia | lia].
      - lazymatch goal with H : mem_inv segs ?mX |- _ => exact H end.
      - lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -64) _ |- _ => exact H end.
      - lazymatch goal with H : stk segs ?mX lo _ |- _ => exact H end. }
    intros ms' RP. unfold p9_ram_ret_post in RP |- *.
    destruct RP as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & m' & -> & PE' & WM' & MI' & ST' & MR').
    do 15 eexists. split; [reflexivity|].
    split.
    { apply (K_rpres_except_of_munch_cov (p9_ram_fp st lo (bv_unsigned sp))) in MU; [|exact WM|].
      - eapply K_rpres_except_trans; [exact MU|]. eapply K_rpres_except_mono; [exact PE'|]. intros a Ha. apply (proj1
        (p9_ram_fp_same st _ lo _ a eq_refl)). exact Ha.
      - cbn [ivs_covered]. repeat split; intros x Hx.
        + apply p9_ram_fp_stack. lia.
        + eapply p9_ram_fp_meta; [exact MR | exact MSh | lia].
        + eapply p9_ram_fp_meta; [exact MR | exact MSp | lia].
        + eapply p9_ram_fp_meta; [exact MR | exact MSn | lia].
        + apply p9_ram_fp_ctx. lia. }
    split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
Qed.

Lemma p9_ram_take_walk : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
  x1 raw s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (q : aptr),
  RMREP st m -> mem_inv segs m ->
  c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) <> 0 -> 0 <= c_avail_meta_count (ctx st) < 2^64 ->
  c_avail_meta (ctx st) = Some q -> meta_slot st q ->
  rw_cells segs m (bv_unsigned sp + -64) (p9_ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt segs (p9_ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m
               (am_took st q (c_avail_meta_count (ctx st) - 1)) (Z_to_bv 64 (conc st q)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0xb4)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_lo img_hi img_rw img_top ZCAm ZOKm
  ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock ZRG_s___malloc_context ZRG_s___libc ZIMG ZORD
  RMREP RWF RREPFOOT RPRES RCTXHEAD K_guard K_ctxhead K_ctxtail K_wf K_rctx_head_eq K_rrepfoot_eq K_rmrep_transport_high
  K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rarea_conc K_rarea_lr_lo K_rmrep_ctx_frameW
  K_rpres_except_of_munch_cov K_rpres_except_mono K_rpres_except_trans.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_lo; @img_hi; @img_rw; @img_top; @ZCAm; @ZOKm; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZRG_s___libc; @ZIMG; @ZORD; @RMREP; @RWF; @RREPFOOT; @RPRES;
  @RCTXHEAD; @K_guard; @K_ctxhead; @K_ctxtail; @K_wf; @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmrep_transport_high;
  @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rarea_conc; @K_rarea_lr_lo;
  @K_rmrep_ctx_frameW; @K_rpres_except_of_munch_cov; @K_rpres_except_mono; @K_rpres_except_trans]).
  intros until q. intros MR MI FMH CNT CR AVM MSq FR ST LO LOLE. apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_rmeta_slot_bounds st m q MR MSq) as (QB0 & QB1 & QB2 & _).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite FMH, AVM in C1.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  (* the code addresses the context from the lock word (s3 = lock): the fact at lock + 8 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1. atop_facts.
  st1. st1.
  rewrite bv_eqb_refl. cbv iota. pcnorm.
  st1. st1.
  assert (CF : bv_eqb (Z_to_bv 64 (c_avail_meta_count (ctx st))) (Z_to_bv 64 0) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by zg9; apply Z.eqb_neq; exact CNT).
  rewrite CF; clear CF.
  st1. st1. st1. rewrite ?(unsigned_lit (c_avail_meta_count (ctx st))) by lia.
  replace (c_avail_meta_count (ctx st) + -1) with (c_avail_meta_count (ctx st) - 1) by lia.
  apply evt_evtF_allF.
  eapply (p9_ram_b0 sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o s4o F fc m
    junk lo _ st q);
    [exact MR | exact MI | exact MSq | lia | exact FR | exact ST | atop_facts; lia | lia].
Qed.

Lemma p9_ram_disp0 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1
  : word) F fc
    (m : word -> option byte) (st : mstate),
  RMREP st m -> c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) = 0 ->
  evt segs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                                   s2 (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64
                                     (za + 0x108)) fc None m (seg_rom segs))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 (Z_to_bv 64 s___malloc_lock) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0xb4)) fc None
                 m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local s___stack_chk_guard s___malloc_context d_520 img_rw img_top ZCAm ZOKm ZORD RMREP RCTXHEAD
  K_ctxhead K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @s___stack_chk_guard; @s___malloc_context; @d_520;
  @img_rw; @img_top; @ZCAm; @ZOKm; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq]).
  intros until st. intros MR FMH CNT. apply (evtF_evt segs allF).
  pose proof (p9_am_ctxhead _ _ MR) as C1. rewrite FMH, CNT in C1.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  (* the code addresses the context from the lock word (s3 = lock): the fact at lock + 8 *)
  pose proof p9_am_lock_ctx as LC. rewrite <- LC in C1.
  st1. st1. rewrite bv_eqb_refl. cbv iota. pcnorm.
  st1. st1. rewrite bv_eqb_refl. cbv iota. pcnorm.
  apply evtF_done. reflexivity.
Qed.

End P9AM.
End P9AM_RC.

(* The walks of __munmap, __mprotect and __mmap, and the brk nodes of __malloc_alloc_meta, over their code
   facts, in K form. Keyed unification is off for them: with it on, `rewrite apply_mem_none` also matches
   the memory of an unmap. *)
Import SysStepF SymTab SymCall SymRet SymAcc SymStore.
Import Exc.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Local Ltac sys_mem_write := asan_agrees_alloc_forced_only.LibA.SysStepF.sys_mem_write_SysStepF.
Local Ltac sys_mem_unmaps := asan_agrees_alloc_forced_only.LibA.SysStepF.sys_mem_unmaps_SysStepF.
Local Ltac sys_nret_raw := asan_agrees_alloc_forced_only.LibA.SysStepF.sys_nret_raw_SysStepF.
Local Unset Keyed Unification.

Definition p9_munmap_items (s___vm_wait s___syscall_ret : Z) : list item :=
  [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IW 0x00913423; IW 0x00058413; IW 0x00050493; IJ 1 s___vm_wait;
   IW 0x0d700893; IW 0x00048513; IW 0x00040593; IW 0x00000073; IJ 1 s___syscall_ret; IW 0x0005051b; IW 0x01813083;
   IW 0x01013403; IW 0x00813483; IW 0x02010113; IW 0x00008067].
Definition p9_vm_wait_items : list item := [IW 0x00008067].
Definition p9_mprotect_items (s___libc_p30 s___syscall_ret : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IA 13 s___libc_p30; IL (load_word 3 13 13) s___libc_p30 4; IW 0x00b505b3;
   IW 0x40d00733; IW 0x00d585b3; IW 0x00a77533; IW 0xfff58593; IW 0x00e5f5b3; IW 0x40a585b3; IW 0x0e200893;
   IW 0x00000073; IJ 1 s___syscall_ret; IW 0x0005051b; IW 0x00813083; IW 0x01010113; IW 0x00008067].
Definition p9_mmap_items (s____errno_location s___vm_wait s___syscall_ret : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x03479813; IW 0x00080863; IJ 1 s____errno_location; IW 0x01600593; IW 0x0180006f;
   IW 0xfff00813; IW 0x00185813; IW 0x0305ec63; IJ 1 s____errno_location; IW 0x00c00593; IW 0x00b52023;
   IW 0xfff00513; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03;
   IW 0x00813a83; IW 0x04010113; IW 0x00008067; IW 0x0106f813; IW 0x00081663; IW 0xff400293; IW 0x03c0006f;
   IW 0x00068413; IW 0x00078993; IW 0x00050493; IW 0x00070a13; IW 0x00060913; IW 0x00058a93; IJ 1 s___vm_wait;
   IW 0x000a8593; IW 0x00090613; IW 0x000a0713; IW 0x00048513; IW 0x00098793; IW 0x00040693; IW 0xfff00293;
   IW 0x0de00893; IW 0x00050813; IW 0x00000073; IW 0xfff54593; IW 0x00b865b3; IW 0x00059a63; IW 0x03a69313;
   IW 0x03f35513; IW 0xfff50513; IW 0x00556533; IJ 1 s___syscall_ret; IW 0xf69ff06f].

Local Ltac acc_hint ::= acc_allF.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ apply rng_allF; lia | assumption ].
Local Ltac StepF.solve_rng ::= first [ apply rng_allF; lia | solve_rng_sym ].
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac MachineStepsAndNumberGoals.Step.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1
  CA OK | zswap; sstep8_1 CA
  OK ]).
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK | zswap; sstep8_1 CA OK ]).
Local Ltac step_ecall ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; let HF := fresh "ZHF" in sfetchq CA OK HF;
  eapply (evtF_ecall _ _ _ _ _ _ _ _ _ _ _ HF); [vm_compute; reflexivity | clear HF; simp_regs]).
Local Ltac sys_nret ::=
  cbv beta delta [efferr_ci eff0_ci efferr eff0];
  rewrite nret_MSsvc; rewrite ?mkR_set_a0; simp_regs;
  (lazymatch goal with
   | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?p + Z_to_bv 64 4)%bv _ _ _ _) =>
       replace ((Z_to_bv 64 p + Z_to_bv 64 4)%bv : word) with (Z_to_bv 64 (p + 4) : word)
         by (rewrite lit_add_lit; reflexivity); pcnorm
   | _ => idtac
   end);
  first [ rewrite apply_mem_none
        | rewrite apply_mem_delivered; sys_mem_write
        | rewrite apply_mem_write; sys_mem_write
        | rewrite apply_mem_zeros; sys_mem_zeros
        | rewrite apply_mem_unmaps; sys_mem_unmaps
        | idtac ].
Local Ltac asan_agrees_alloc_forced_only.LibA.SysStepF.sys_nret_raw_SysStepF ::=
  cbv beta delta [efferr_ci eff0_ci efferr eff0];
  rewrite nret_MSsvc; rewrite ?mkR_set_a0; simp_regs;
  (lazymatch goal with
   | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?p + Z_to_bv 64 4)%bv _ _ _ _) =>
       replace ((Z_to_bv 64 p + Z_to_bv 64 4)%bv : word) with (Z_to_bv 64 (p + 4) : word)
         by (rewrite lit_add_lit; reflexivity); pcnorm
   | _ => idtac
   end);
  first [ rewrite apply_mem_zeros | rewrite apply_mem_unmaps | rewrite apply_mem_none | idtac ].
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments p9_munmap_items : simpl never.
Local Arguments p9_vm_wait_items : simpl never.
Local Arguments p9_mprotect_items : simpl never.
Local Arguments p9_mmap_items : simpl never.
Local Arguments p9_alloc_meta_items : simpl never.

(* rmprotect_args (Plain/RF_mm_syscalls.v) for the registers as the shared stepper leaves them *)
Lemma p9_mprotect_args : forall A L, A mod 4096 = 0 -> L mod 4096 = 0 -> 0 <= A -> 0 <= L -> A + L + 4096 <= 2^64 ->
  Z.land 18446744073709547520 A = A
  /\ Z.land (A + L + 4095) 18446744073709547520 - Z.land 18446744073709547520 A = L.
Proof.
  intros A L HA HL A0 L0 B. rewrite (Z.land_comm 18446744073709547520). rewrite !land_m4096 by lia.
  assert (E1 : (A - A mod 4096 = A)%Z) by lia.
  assert (E2 : ((A + L + 4095) - (A + L + 4095) mod 4096 = A + L)%Z) by (Z.div_mod_to_equations; lia).
  rewrite E1, E2. split; lia.
Qed.

(* land_ones64 (Plain/RF_mm_syscalls.v) *)
Lemma p9_land_ones64 y : 0 <= y < 2^64 -> Z.land y 18446744073709551615 = y.
Proof. intros. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by zg9. apply Z.mod_small. lia. Qed.

Section P9SYS.
Context {rc : runConstT}.
Variables (segs : list Segment) (za_mu s___vm_wait s___syscall_ret : Z).
Hypothesis ZCA_mu : code_at segs za_mu (fill za_mu (p9_munmap_items s___vm_wait s___syscall_ret)).
Hypothesis ZOK_mu : items_okb za_mu 0 (p9_munmap_items s___vm_wait s___syscall_ret) = true.
Hypothesis ZCA_vw : code_at segs s___vm_wait (fill s___vm_wait p9_vm_wait_items).
Hypothesis ZOK_vw : items_okb s___vm_wait 0 p9_vm_wait_items = true.
Variables (za_mp s___libc_p30 img_lo img_top : Z).
Hypothesis ZCA_mp : code_at segs za_mp (fill za_mp (p9_mprotect_items s___libc_p30 s___syscall_ret)).
Hypothesis ZOK_mp : items_okb za_mp 0 (p9_mprotect_items s___libc_p30 s___syscall_ret) = true.
(* address fact: the page-size word, at [s___libc_p30], lies in [img_lo, img_top) *)
Hypothesis ZORD_mp : ((img_lo <=? s___libc_p30) && (s___libc_p30 + 8 <=? img_top))%bool = true.
Variables (za_mm s____errno_location : Z).
Hypothesis ZCA_mm : code_at segs za_mm (fill za_mm (p9_mmap_items s____errno_location s___vm_wait s___syscall_ret)).
Hypothesis ZOK_mm : items_okb za_mm 0 (p9_mmap_items s____errno_location s___vm_wait s___syscall_ret) = true.
(* __syscall_ret's success path, where the memory must stay named: the statement of sysret_ok_spec
   (zshared/SysPShared.v) *)
Hypothesis K_sysret_ok : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m,
  (bv_unsigned a0 < 18446744073709547521)%Z ->
  evtF segs RNG (fun ms' => exists a1', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                                    s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom
                                                      segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (s___syscall_ret + 0x0)) fc None m (seg_rom segs)).
(* the statement of ref_ro_addr_false (Plain/PImg.v, PlainU0/PImg.v), with its two bounds as img_lo and img_top *)
Hypothesis K_ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= img_lo \/ img_top <= bv_unsigned x)%Z -> ro_addr segs x = false.

(* __syscall_ret's contract: the statement of sysret_spec (Plain/F_syscalls.v, PlainUT/F_syscalls.v), over the post of
   its contract file (Prog/__syscall_ret_c.v) at the Section's s___syscall_ret *)
Hypothesis K_sysret_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 F fc m (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  evt segs (__syscall_ret_c.sysret.sysret_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 errv F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s___syscall_ret) fc None m (seg_rom segs)).

(* the call of __syscall_ret, its post written out *)
Lemma p9_sysret_call : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 F fc m (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  lo <= bv_unsigned sp - 16 ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp) ->
  164 <= bv_unsigned tp ->
  evt segs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (sysret_val a0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6) F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (errno_addr tp) [C4 (sysret_errno a0 errv)])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s___syscall_ret) fc None m (seg_rom segs)).
Proof using segs s___syscall_ret K_sysret_spec.
  ltac2:(PinC.pin_clear [@segs; @s___syscall_ret; @K_sysret_spec]).
  intros until lo. intros ST ERR MI LO SEP TP.
  eapply K_sysret_spec; eassumption.
Qed.

(* a call of __syscall_ret inside a frame: the caller's sp named as in SysStep's call_sp *)
Local Ltac p9_srcall :=
  lazymatch goal with
  | |- evtF _ _ _ (MS (TNode _ None (TNode _ (Some (Z_to_bv 64 (bv_unsigned ?sp + ?k))) _)) _ _ _ _ _ _) =>
      name_sp sp k; pcall p9_sysret_call; unname_sp
  end.

(* __munmap: carves 32 bytes, calls __vm_wait (a return), makes the munmap syscall and passes its answer to
   __syscall_ret; the walk ends in K at the return, for each answer of the node *)
Lemma p9_munmap_walk (K : range_ans -> machine_state -> Prop) :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (A L : Z) (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 L ->
  0 < A -> A + mmap_len L <= 2^64 -> 0 < L < 2^64 ->
  lo <= bv_unsigned sp - 48 ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp) ->
  (A + mmap_len L <= lo \/ bv_unsigned sp <= A) ->
  (A + mmap_len L <= errno_addr tp \/ errno_addr tp + 4 <= A) ->
  164 <= bv_unsigned tp ->
  (forall (a : range_ans) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
     munch [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + mmap_len L)] m m' ->
     (match a with RgDone true => True | _ => wmono segs m m' end) ->
     mem_inv segs m' ->
     stk segs m' lo (bv_unsigned sp) ->
     rw_cells segs m' (errno_addr tp) [C4 (rg_errno a errv)] ->
     (match a with RgErr e => 1 <= e <= 4095 | _ => True end) ->
     K a (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (munmap_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  impl segs (at_node segs) (enode (NMunmap A L) (dec_munmap A L)) (epost K)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 za_mu) fc None m (seg_rom segs)).
Proof using segs za_mu s___vm_wait s___syscall_ret ZCA_mu ZOK_mu ZCA_vw ZOK_vw K_sysret_spec.
  ltac2:(PinC.pin_clear [@segs; @za_mu; @s___vm_wait; @s___syscall_ret; @ZCA_mu; @ZOK_mu; @ZCA_vw; @ZOK_vw;
  @K_sysret_spec]).
  intros until lo. intros ST ERR MI -> -> A0 AL L0 LO SEP1 SEP2 SEP3 TP HK.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (A, A + mmap_len L)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (mmap_len_ge L) as ML.
  apply impl_enode. apply (evtF_evt segs allF).
  carve_frame 32%nat ST.
  do 6 step.
  step. step.
  do 3 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. pose proof (dec_munmap_Some _ _ _ _ Hdec) as [ci D]. clear Hdec.
  apply (evtF_evt segs allF).
  destruct ans as [e|[|]].
  - destruct D as [-> He]. sys_nret.
    step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    step. step. step. step. step. step. release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply HK; first [eassumption | exact I | cbn [rg_errno]; eassumption].
  - rewrite D. sys_nret.
    step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by zg9.
    step. try rewrite sextw_small by lia. step. step. step. step. step. release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply HK; first [eassumption | exact I | cbn [rg_errno]; eassumption].
  - rewrite D. sys_nret.
    step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by zg9.
    step. try rewrite sextw_small by lia. step. step. step. step. step. release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply HK; first [eassumption | exact I | cbn [rg_errno]; eassumption].
Qed.

(* __mprotect: carves 16 bytes, reads the page size, rounds the range out to pages, makes the mprotect syscall and
   passes its answer to __syscall_ret *)
Lemma p9_mprotect_walk (K : range_ans -> machine_state -> Prop) :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (A L P : Z) (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  rw_cells segs m s___libc_p30 [C8 (Z_to_bv 64 4096)] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 L -> a2 = Z_to_bv 64 P ->
  A mod 4096 = 0 -> L mod 4096 = 0 -> 0 < A -> 0 < L -> A + L + 4096 <= 2^64 -> 0 <= P < 2^64 ->
  lo <= bv_unsigned sp - 32 ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp) ->
  (A + L <= lo \/ bv_unsigned sp <= A) ->
  (A + L <= errno_addr tp \/ errno_addr tp + 4 <= A) ->
  (A + L <= img_lo \/ img_top <= A) ->
  img_top <= lo -> (errno_addr tp + 4 <= s___libc_p30 \/ s___libc_p30 + 8 <= errno_addr tp) ->
  164 <= bv_unsigned tp ->
  (forall (a : range_ans) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + L)] m m' ->
     wmono segs m m' -> mem_inv segs m' ->
     stk segs m' lo (bv_unsigned sp) ->
     rw_cells segs m' (errno_addr tp) [C4 (rg_errno a errv)] ->
     rw_cells segs m' s___libc_p30 [C8 (Z_to_bv 64 4096)] ->
     (match a with
      | RgErr e => 1 <= e <= 4095
      | RgDone true => rw_cells segs m' A [CB (Z.to_nat L) (repeat (Z_to_bv 8 0) (Z.to_nat L))]
      | RgDone false => True
      end) ->
     K a (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (munmap_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  impl segs (at_node segs) (enode (NMprotect A L P) (dec_mprotect A L)) (epost K)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 za_mp) fc None m (seg_rom segs)).
Proof using segs s___syscall_ret za_mp s___libc_p30 img_lo img_top ZCA_mp ZOK_mp ZORD_mp K_ref_ro_addr_false
  K_sysret_spec.
  ltac2:(PinC.pin_clear [@segs; @s___syscall_ret; @za_mp; @s___libc_p30; @img_lo; @img_top; @ZCA_mp; @ZOK_mp;
  @ZORD_mp; @K_ref_ro_addr_false; @K_sysret_spec]).
  intros until lo. intros ST ERR PG MI -> -> -> AA LA A0 L0 AL PR LO SEP1 SEP2 SEP3 SEP4 SLO SEP5 TP HK.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + L)] m)
    as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof ZORD_mp as RG. apply andb_prop in RG. destruct RG as [RG1 RG2].
  apply Z.leb_le in RG1. apply Z.leb_le in RG2.
  apply impl_enode. apply (evtF_evt segs allF).
  carve_frame 16%nat ST.
  step. step. step. step.
  do 7 step.
  destruct (p9_mprotect_args A L AA LA ltac:(lia) ltac:(lia) AL) as [E1 E2]. rewrite E2, E1.
  step. step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. pose proof (dec_mprotect_Some _ _ _ _ Hdec) as [ci D]. clear Hdec.
  rewrite (mmap_len_aligned L LA) in D.
  apply (evtF_evt segs allF).
  destruct ans as [e|[|]].
  - destruct D as [-> He]. sys_nret.
    step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    step. step. step. step. release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply HK; first [eassumption | exact I | cbn [rg_errno]; eassumption].
  - rewrite D.
    assert (ROF : forall x : word, (A <= bv_unsigned x < A + L)%Z -> ro_addr segs x = false)
      by (intros x Hx; apply K_ref_ro_addr_false; lia).
    sys_nret. lazymatch goal with H : mem_inv _ _ |- _ => rename H into MI end.
    step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by zg9.
    step. try rewrite sextw_small by lia. step. step. step. release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply HK; first [eassumption | exact I | cbn [rg_errno]; eassumption].
  - rewrite D. sys_nret.
    step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by zg9.
    step. try rewrite sextw_small by lia. step. step. step. release_frame FR ST (bv_unsigned sp).
    apply evtF_done. eapply HK; first [eassumption | exact I | cbn [rg_errno]; eassumption].
Qed.

(* __mmap, anonymous (address 0, flags MAP_PRIVATE|MAP_ANONYMOUS): carves 64 bytes, checks offset and length, makes
   the mmap syscall; an error goes to __syscall_ret (EPERM read as ENOMEM), an address returns as it is *)
Lemma p9_mmap_anon_walk (isnone : bool) (K : mmap_ans -> machine_state -> Prop) :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (len : Z) (avoid : list (Z * Z)) (errv : word) (lo : Z),
  let prot := (if isnone then 0 else 3) in
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 0 -> a1 = Z_to_bv 64 len -> a2 = Z_to_bv 64 prot -> a3 = Z_to_bv 64 34 ->
  a4 = Z_to_bv 64 (-1) -> a5 = Z_to_bv 64 0 ->
  0 < len <= 2^62 ->
  lo <= bv_unsigned sp - 80 -> ATOP <= lo ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp) ->
  164 <= bv_unsigned tp ->
  (forall (e : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
     munch [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m' ->
     wmono segs m m' -> mem_inv segs m' ->
     stk segs m' lo (bv_unsigned sp) ->
     rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 (mmap_fix_errno e))] ->
     1 <= e <= 4095 ->
     K (MmErr e) (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                          s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  (forall (x : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m2 : word -> option byte),
     munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m2 ->
     wmono segs m m2 -> mem_inv segs m2 ->
     stk segs (mmap_raw isnone x len m2) lo (bv_unsigned sp) ->
     rw_cells segs m2 (errno_addr tp) [C4 errv] ->
     mmap_addr_ok ATOP len avoid x = true ->
     K (MmOk x) (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 x) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                         s11 t3 t4 t5 t6) F (ret_pc ra) fc None (mmap_raw isnone x len m2) (seg_rom segs))) ->
  impl segs (at_node segs)
       (enode (NMmap 0 len prot 34) (if isnone then dec_mmap_none ATOP len avoid else dec_mmap ATOP len avoid))
       (epost K)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 za_mm) fc None m (seg_rom segs)).
Proof using rc segs s___vm_wait s___syscall_ret za_mm s____errno_location ZCA_mm ZOK_mm K_sysret_ok
  K_sysret_spec.
  ltac2:(PinC.pin_clear [@rc; @segs; @s___vm_wait; @s___syscall_ret; @za_mm; @s____errno_location; @ZCA_mm; @ZOK_mm;
  @K_sysret_ok; @K_sysret_spec]).
  intros until lo. intros prot ST ERR MI -> -> -> -> -> -> LEN LO CEIL SEP1 TP HKE HKO.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU1.
  pose proof (wmono_refl segs m) as WM.
  atop_facts.
  assert (PR : 0 <= prot < 4) by (destruct isnone; subst prot; zg9). clearbody prot.
  apply impl_enode. apply (evtF_evt segs allF).
  carve_frame 64%nat ST.
  do 8 step.
  step. step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. } clear K0.
  step. step. step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?unsigned_lit in K1 by lia. lia. } clear K1.
  step. step. if_cases K2; zify_cond K2. { exfalso. rewrite ?unsigned_lit in K2 by lia. lia. } clear K2.
  step. step.
  step. step. step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec.
  assert (D : exists ci, match ans with
              | MmErr e => rsp = efferr_ci ci e /\ 1 <= e <= 4095
              | MmOk a => rsp = (if isnone then mkEffectU (Z_to_bv 64 a) [] [] [(wa a, Z_to_bv 64 (mmap_len len))] [] ci
                                 else mkEffectU (Z_to_bv 64 a) [] [(wa a, Z_to_bv 64 (mmap_len len))] [] [] ci)
                          /\ mmap_addr_ok ATOP len avoid a = true
              end).
  { destruct isnone; [pose proof (dec_mmap_none_Some _ _ _ _ _ Hdec) as [ci D]
                     | pose proof (dec_mmap_Some _ _ _ _ _ Hdec) as [ci D]];
      exists ci; destruct ans; exact D. }
  clear Hdec. destruct D as [ci D]. apply (evtF_evt segs allF). destruct ans as [e|x].
  - clear MU1. destruct D as [-> He]. sys_nret.
    step. step. step.
    rewrite unsigned_errno_ret, zb_lxor_ones, Z.lor_0_l by lia.
    if_cases CK; zify_cond CK.
    + step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
      unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
      do 10 step. release_frame FR ST (bv_unsigned sp).
      apply evtF_done. eapply HKE; first [eassumption | lia | unfold mmap_fix_errno;
        replace (e =? 1) with false by (symmetry; apply Z.eqb_neq; lia); eassumption].
    + rewrite ?unsigned_lit in CK by lia.
      step. step. step. step.
      replace (Z_to_bv 64 18446744073709551604) with (errno_ret 12) by (apply bv_eq; reflexivity).
      step. p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
      unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by zg9.
      do 10 step. release_frame FR ST (bv_unsigned sp).
      apply evtF_done. eapply HKE; first [eassumption | lia | unfold mmap_fix_errno;
        replace (e =? 1) with true by (symmetry; apply Z.eqb_eq; lia); eassumption].
  - clear MU. destruct D as [-> Hok]. pose proof (mmap_addr_ok_true _ _ _ _ Hok) as ((XA & X0 & XC) & XAV).
    pose proof (mmap_len_ge len) as ML.
    lazymatch goal with |- context [nret (MSsvc _ _ _ _ _ _ ?mc _) _] => rename mc into m2 end || idtac.
    destruct isnone; sys_nret_raw.
    all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
           set (m' := mm);
           assert (Hza : 0 <= x < 2^64) by lia; assert (Hzn : 0 <= mmap_len len < 2^64) by lia;
           assert (Hzan : x + mmap_len len <= 2^64) by lia
         end.
    1: pose proof (rw_cells_unmaps_other segs _ x (mmap_len len) Hza Hzn Hzan _ _ FR ltac:(cbn; lia)) as FR';
       pose proof (stk_unmaps_other segs _ x (mmap_len len) Hza Hzn Hzan _ _ ST ltac:(lia)) as ST'.
    2: pose proof (rw_cells_zeros_other segs _ x (mmap_len len) Hza Hzn Hzan _ _ FR ltac:(cbn; lia)) as FR';
       pose proof (stk_zeros segs _ x (mmap_len len) Hza Hzn Hzan _ _ ST) as ST'.
    all: fold m' in FR', ST'; clear FR; rename ST into ST0.
    all: step; step; step.
    all: rewrite zb_lxor_ones, Z.lor_0_l by (rewrite ?unsigned_lit by lia; lia); rewrite ?unsigned_lit by lia.
    all: if_cases CK; zify_cond CK; rewrite ?p9_land_ones64 in CK by lia; [| exfalso; lia].
    all: step; apply evtF_pc0.
    all: eapply evtF_cut; [apply K_sysret_ok;
           rewrite unsigned_lit by lia; lia | intros ms1 [a1x ->]].
    all: do 9 step; release_frame FR' ST' (bv_unsigned sp); step.
    all: apply evtF_done; subst m'; eapply HKO; eassumption.
Qed.

(* __mmap at a fixed address (flags MAP_PRIVATE|MAP_FIXED|MAP_ANONYMOUS): as above, with the call of __vm_wait that
   MAP_FIXED makes before the syscall; every answer goes through __syscall_ret *)
Lemma p9_mmap_fixed_walk {X} (dec : resp -> option X) (R : X -> word -> bool -> Prop) (K : X -> machine_state -> Prop) :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (A L P : Z) (errv : word) (lo : Z),
  (forall rsp a, dec rsp = Some a -> exists r u, R a r u /\ rstrip rsp = fixed_shape A L r u) ->
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 L -> a2 = Z_to_bv 64 P -> a3 = Z_to_bv 64 50 ->
  a4 = Z_to_bv 64 (-1) -> a5 = Z_to_bv 64 0 ->
  0 < A -> 0 < L <= 2^62 -> A + mmap_len L < 2^64 -> 0 <= P < 4 ->
  lo <= bv_unsigned sp - 80 ->
  (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp) ->
  (A + mmap_len L <= lo \/ bv_unsigned sp <= A) ->
  (A + mmap_len L <= errno_addr tp \/ errno_addr tp + 4 <= A) ->
  164 <= bv_unsigned tp ->
  (forall (a : X) (r : word) (u : bool) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (m' : word -> option byte),
     R a r u ->
     munch [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4); (A, A + mmap_len L)] m m' ->
     (u = false -> wmono segs m m') ->
     mem_inv segs m' ->
     stk segs m' lo (bv_unsigned sp) ->
     rw_cells segs m' (errno_addr tp) [C4 (sysret_errno r errv)] ->
     K a (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (sysret_val r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  impl segs (at_node segs) (enode (NMmap A L P 50) dec) (epost K)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 za_mm) fc None m (seg_rom segs)).
Proof using segs s___vm_wait s___syscall_ret ZCA_vw ZOK_vw za_mm s____errno_location ZCA_mm ZOK_mm
  K_sysret_spec.
  ltac2:(PinC.pin_clear [@segs; @s___vm_wait; @s___syscall_ret; @ZCA_vw; @ZOK_vw; @za_mm; @s____errno_location; @ZCA_mm;
  @ZOK_mm; @K_sysret_spec]).
  intros until lo. intros DEC ST ERR MI -> -> -> -> -> -> A0 LEN AL PR LO SEP1 SEP2 SEP3 TP HK.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4);
                          (A, A + mmap_len L)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (mmap_len_ge L) as ML.
  apply impl_enode. apply (evtF_evt segs allF).
  carve_frame 64%nat ST.
  do 8 step.
  step. step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. } clear K0.
  step. step. step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?unsigned_lit in K1 by lia. lia. } clear K1.
  step. step. if_cases K2; zify_cond K2. 2:{ exfalso. rewrite ?unsigned_lit in K2 by lia. lia. } clear K2.
  do 6 step. step. step. do 6 step. step.
  step. step. step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. destruct (DEC rsp ans Hdec) as (r & u & HR & E). clear Hdec. rewrite <- nret_rstrip, E. clear E.
  pose proof (bv_unsigned_in_range 64 r) as RR. change (bv_modulus 64) with (2^64) in RR.
  apply (evtF_evt segs allF).
  destruct u; unfold fixed_shape; cbv iota.
  all: sys_nret.
  all: step; step; step.
  all: if_cases CK; zify_cond CK; [| exfalso; apply Z.lor_eq_0_iff in CK; lia ].
  all: step; p9_srcall; [exact ST | exact ERR | exact MI | lia | lia | lia |]; rename PC into ST; rename POST into ERR.
  all: do 10 step; release_frame FR ST (bv_unsigned sp).
  all: apply evtF_done; eapply (HK ans r); [exact HR | eapply munch_weaken; [|exact MU]; intros y; cbn; lia
                                          | first [intros; discriminate | intros _; assumption] | .. ];
       first [eassumption | idtac].
Qed.
End P9SYS.

Section P9BRK.
Variables (segs : list Segment) (za : Z).
Variables (g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
           s___stack_chk_fail_local : Z).
Hypothesis ZCAm : code_at segs za (fill za (p9_alloc_meta_items g___stack_chk_guard s___malloc_lock s___libc
  s_memcpy s___mmap s___mprotect s____errno_location s___stack_chk_fail_local)).
Hypothesis ZOKm : items_okb za 0 (p9_alloc_meta_items g___stack_chk_guard s___malloc_lock s___libc
  s_memcpy s___mmap s___mprotect s____errno_location s___stack_chk_fail_local) = true.
Variables (x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
          (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).

(* the brk(0) at alloc_meta + 0x144: the answer r comes back in a0 *)
Lemma p9_brk0_node (K : Z -> machine_state -> Prop) :
  (forall r, 0 <= r < 2^64 ->
     K r (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214) s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x148)) fc None m (seg_rom segs))) ->
  impl segs (at_node segs) (enode (NBrk 0) dec_brk0) (epost K)
       (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214) s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x144)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local ZCAm ZOKm x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
  t5 t6 F fc m.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @ZCAm; @ZOKm; @x1; @sp; @gp; @tp; @t0; @t1; @t2; @s0;
  @s1; @a1; @a2; @a3; @a4; @a5; @a6; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc;
  @m]).
  intros HK. apply impl_enode. apply (evtF_evt segs allF). step_ecall. split. { at_node_solve. }
  intros rsp r Hdec. apply dec_brk0_Some in Hdec. destruct Hdec as (ci & -> & Hr).
  apply (evtF_evt segs allF). sys_nret.
  apply evtF_done. exact (HK r Hr).
Qed.

(* the brk(req) at alloc_meta + 0x12c and + 0x168: the answer's break in a0, the memory as brk_mem leaves it *)
Lemma p9_brk_node_at (pc : Z) (cur req : Z) (K : brk_ans -> machine_state -> Prop) :
  (pc = za + 0x12c \/ pc = za + 0x168) -> req <> 0 ->
  (forall a, K a (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (brk_res cur req a)) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (pc + 4)) fc None
                   (brk_mem m cur req a) (seg_rom segs))) ->
  impl segs (at_node segs) (enode (NBrk req) (dec_brk cur req)) (epost K)
       (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 req) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214) s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 pc) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect s____errno_location
  s___stack_chk_fail_local ZCAm ZOKm x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
  t5 t6 F fc m.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @s___libc; @s_memcpy; @s___mmap;
  @s___mprotect; @s____errno_location; @s___stack_chk_fail_local; @ZCAm; @ZOKm; @x1; @sp; @gp; @tp; @t0; @t1; @t2; @s0;
  @s1; @a1; @a2; @a3; @a4; @a5; @a6; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc;
  @m]).
  intros Hpc NZ HK.
  destruct Hpc as [-> | ->]; (apply impl_enode; apply (evtF_evt segs allF); step_ecall; split; [at_node_solve|]);
    intros rsp a Hdec; apply dec_brk_Some in Hdec; destruct Hdec as [ci Hdec]; apply (evtF_evt segs allF);
    specialize (HK a);
    (destruct a; rewrite Hdec; unfold eff0_ci, brk_res, brk_mem, zeros_of in *;
      [ destruct (brk_new_pages cur req) as [[lo n]|]; [sys_nret_raw | sys_nret] | sys_nret ];
      apply evtF_done).
  all: lazymatch goal with |- ?G (MS _ _ (Z_to_bv 64 ?p) _ _ _ _) =>
         lazymatch type of HK with ?H (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => replace p with q by lia end end;
       exact HK.
Qed.
End P9BRK.
