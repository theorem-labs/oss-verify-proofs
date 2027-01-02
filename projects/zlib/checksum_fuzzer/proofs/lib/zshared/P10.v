(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the walks of __libc_free and nontrivial_free written once over each function's
   code facts (each function's code as an item list computed from the plain image; the build's addresses and kit
   definitions as section variables; each kit theorem that a walk uses as a section hypothesis with its statement, and
   the parts of the representation that the walks read as section hypotheses closed by projection; ___errno_location's
   effect as a section hypothesis; the definitions that the walks' statements use renamed with the prefix p10_; lemmas
   renamed with the prefix fw_; helper lemmas carried or adapted to the form that the walk's steps leave; a boolean
   computation (p10_zl) in place of lia on goals with no variable),
   from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_D.v (lines 24-29, 31-39,
   41-56, 58-66, 68-136: testbit_false_ge, lor_lxor_ones64, rfg_post, rntf_fg; adapted from usage_sub_word);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_E.v (lines 22-39, 42-50, 52-88,
   90-186, 188-193, 195-206, 208-216, 218-331: land_mod_pow2, act_mask_le4, rat9c_post, rntf_deqself, rntf_deq,
   rat00_post, rntf_postdeq; adapted from the Ltac rraw_store_finish);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_F.v (lines 23-111, 113-114,
   116-180: zeros32_cells, rntf_seq, rntf_top);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_H.v (lines 33, 36-37, 39-59,
   62-69, 71-81, 83-89, 94-104, 111-113, 115-118, 120-121, 124-144, 146-186, 188-319, 321-372: meta_word_mod32, mr, sc,
   mask, maskw, sp', G, G28, SELF, HD, GUARD, CTXW, PHEAD, POST, RAT, rentry_cases, rentry_post, rmid_ctx, rmaskw_range,
   rpost_common, rntf_notall, rntf_fge, rntf_okchk, rntf_entry; adapted from meta_word_sc52, rmaskw_zero);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 62-70, 73-79, 81-86,
   97-102, 104-110, 119-131, 133-134, 161-170, 197-208, 211-221, 223-233, 235-242, 244-249, 411-419, 421-429, 431-475,
   478-502, 595-643, 709-748: the bodies of rsecw, rctx_head_cells; parts of the bodies of rmrep_ctx, rmrep_globals,
   rgroup_rep, rmrep_groups, rshadow_rep, rmrep_shadow, rregions_wf, rmrep; the statements of rctx_head_cells_tl,
   rmrep_meta_chunk, rmrep_wr8, rmrep_wr16, rmrep_shadow_read, rmrep_transport_high, rsize_classes_read, rarea_conc,
   rmrep_set_active, rmrep_group_read, rgroup_conc, rmrep_area_check_read, rmrep_ctx_secret_read);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 118-204, 295-300,
   347-357, 371-377, 379-382, 386-387, 389-398, 400-414, 425-427, 457-481, 484-491: the body of rntf_ret_post; part of
   the body of rfree_fp; the statements of rmeta_slot_bounds, rpres_except_of_munch_cov, rfree_fp_stack,
   rmrep_put_meta_frame, rfree_fp_meta, rfree_fp_ctx, rmrep_ctx_frameW, rmrep_seq_read, rfree_fp_mono, rfree_fp_group);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 363-366: the
   statements of rpres_except_trans, rpres_except_mono);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 35-36, 143-210,
   218-228: the statements of sllw1_word', rget_meta_spec, runlock_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_B.v (lines 23-32, 34-41, 43-123,
   125-180: rftriv_post, rfree_triv, rfree_tocall; the statement of rfree_fp_meta0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_A.v (lines 24-25, 27-40, 42-48,
   50-60, 62-143, 145-222, 224-359: zx32_wz, meta_word_sc2, meta_word_pg, rfhead_post, rfree_head3, rfree_head2,
   rfree_head); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_C.v (lines 23-31,
   33-66, 68-78, 80-114, 136-156, 158-186: rffin_post, rfree_fin0, rfmun_post, rfree_tomunmap, rfree_fin1; the statement
   of rmrep_transport_frame_errno);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_A.v (lines 23-24, 27-30, 32-37,
   39-46, 49-76, 78-126, 128-137, 139-283: rntf_frame, rntf_ret, rntf_aor, rntf_frame_remerge, rntf_fm; adapted from the
   Ltacs rmeta_open, rmeta_close, rmeta_chunk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B3.v (lines 25-44, 46-65,
   67-85, 87-130, 132-133: the statements of rmrep_set_usage, rmrep_set_seq, rmrep_set_unmap_seq, rmrep_group_hdr_zero,
   rmrep_grp_del_eq); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_C.v (lines
   22-30, 33-41, 43-58, 60-201: rqpath_post, rntf_qpath; the statement of rconc_meta_inj; adapted from the Ltac
   rmeta_close2); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_ntf_F.v (lines 28-30,
   32-43, 45-46: the statements of fm_facts_ctx, seq_range_test, unmap_seqs_empty);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_ntf_H.v (lines 37-51, 73-75, 77-85:
   part of the body of entry_hyps; the statements of ntf_cond_unfold, okf_unfold);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_G.v (lines 23-32, 34-162,
   164-182: rnest_call_post, rntf_nest_call, rntf_nest_ret), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; and the
   statement of p9_get_meta_walk from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9.v. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 13 comments are reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals SysStep Walk Arr.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep Walk Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocRep MallocTree
  F_malloc_free MallocKit_AB MallocKit_B3 MallocModel_B F_ntf_B F_ntf_C.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc
  MallocCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require Import get_meta_c __unlock_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymStep1 SymPlain SymRet.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymStep1 SymPlain SymRet.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_f_malloc_free.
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
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac ulia := unfold UNIT, IB; lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
(* p10_zb closes a goal with no variable and no evar by a boolean over its numerals (stdpp's bool_decide); p10_zl sends
   every other goal to lia. *)
Local Ltac p10_zb :=
  lazymatch goal with
  | |- ?G =>
      tryif (match G with context [?x] => is_var x end) then fail else
      tryif has_evar G then fail else
      let D := constr:(_ : Decision G) in refine (@bool_decide_eq_true_1 G D _); vm_compute; reflexivity
  end.
Local Ltac p10_zl := first [ p10_zb | lia ].

(** __libc_free's code (an item list computed from the plain image; equal in the plain and UBSan builds). *)
Definition __libc_free_items (s_get_meta s___malloc_size_classes s___libc_p3 s___malloc_lock s___lock
    s_nontrivial_free s___unlock s____errno_location s___munmap : Z) : list item :=
  [IW 0x1c050463; IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423;
   IW 0x00050493; IJ 1 s_get_meta; IW 0x02053583; IW 0xffd4c683; IW 0x00c5d613; IW 0x01f6f413; IW 0x00060e63;
   IW 0x01f5f613; IW 0x00061a63; IW 0xfffff637; IW 0x00c5f633; IW 0xff060613; IW 0x0200006f; IW 0x0055d613;
   IA 14 s___malloc_size_classes; IW 0x07e67613; IL (addi_word 14 14) s___malloc_size_classes 8; IW 0x00c70633;
   IW 0x00065603; IW 0x00461613; IW 0x01053703; IW 0x028607b3; IW 0x0a000813; IW 0x00c70633; IW 0x00f607b3;
   IW 0x00c78613; IW 0x0056d713; IW 0x0306e663; IW 0x00500693; IW 0x00d70463; IW 0x00000023; IW 0x0087e703;
   IW 0x00400693; IW 0x00e6e463; IW 0x00000023; IW 0x0077c683; IW 0x00068463; IW 0x00000023; IW 0x409606b3;
   IW 0x00e6f463; IW 0x00000023; IW 0x40e606b3; IW 0x0006c683; IW 0x00068463; IW 0x00000023; IW 0x00064603;
   IW 0x00060463; IW 0x00000023; IW 0x00100613; IW 0x00200693; IW 0xfff00713; IW 0x00b696bb; IW 0x01c50593;
   IW 0x0086163b; IW 0xfee48ea3; IW 0xfe049f23; IW 0xfff6869b; IA 14 s___libc_p3; IW 0x01c52783; IW 0x01852803;
   IW 0x00f86833; IW 0x00c878b3; IW 0x00088463; IW 0x00000023; IL (load_word 4 17 14) s___libc_p3 28;
   IW 0x02078863; IW 0x00c8083b; IW 0x02d80463; IW 0x00c7883b; IW 0x06088e63; IW 0x1605a8af; IW 0x00f89663;
   IW 0x1f05a2af; IW 0xfe029ae3; IW 0x0008889b; IW 0xfaf89ee3; IW 0x0640006f; IW 0x00088e63; IA 11 s___malloc_lock;
   IL (addi_word 11 11) s___malloc_lock 4; IW 0x00050493; IW 0x00058513; IJ 1 s___lock; IW 0x00048513;
   IW 0x00040593; IJ 1 s_nontrivial_free; IW 0x00050413; IW 0x00058493; IA 10 s___malloc_lock;
   IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___unlock; IW 0x02048463; IJ 1 s____errno_location; IW 0x00050913;
   IW 0x00052983; IW 0x00040513; IW 0x00048593; IJ 1 s___munmap; IW 0x01392023; IW 0x0080006f; IW 0x0105a023;
   IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x03010113; IW 0x00008067].

(** nontrivial_free's code (an item list computed from the plain image; equal in the plain and UBSan builds). *)
Definition nontrivial_free_items (d_24 s___malloc_context s___malloc_size_classes s_get_meta
    s___stack_chk_fail_local : Z) : list item :=
  [IW 0xfa010113; IW 0x04113c23; IW 0x04813823; IW 0x04913423; IW 0x05213023; IW 0x03313c23; IA 12 d_24;
   IL (load_word 3 9 12) d_24 4; IW 0x0004b603; IW 0x02c13823; IW 0x02053783; IW 0x01c52603; IW 0x01852683;
   IW 0x00100713; IW 0x00b715bb; IW 0x03479713; IW 0x00c6e6b3; IW 0x0207f813; IW 0x03a75613; IW 0x10080863;
   IW 0x00b6873b; IW 0x00200813; IW 0x00f8183b; IW 0xfff8081b; IW 0x0f071e63; IW 0x02f00713;
   IA 16 s___malloc_context; IL (addi_word 18 16) s___malloc_context 4; IW 0x0ac76263; IW 0x01f7f713;
   IW 0x00c7d893; IA 16 s___malloc_size_classes; IL (addi_word 16 16) s___malloc_size_classes 4; IW 0x00088e63;
   IW 0x00071c63; IW 0xfffff2b7; IW 0x0057f7b3; IW 0xff078793; IW 0x02089063; IW 0x0780006f; IW 0x0057d793;
   IW 0x07e7f793; IW 0x00f807b3; IW 0x0007d783; IW 0x00479793; IW 0x06088063; IW 0x00161893; IW 0x01180833;
   IW 0x00085803; IW 0x00481813; IW 0x0507e663; IW 0x00853783; IW 0x04a79263; IW 0xff960793; IW 0x01f00813;
   IW 0x02f86c63; IW 0x00f907b3; IW 0x3707c783; IW 0x06400813; IW 0x0307e463; IW 0x00361793; IW 0x00f907b3;
   IW 0x1d07b783; IW 0x00371813; IW 0x00e80833; IW 0x00980813; IW 0x0507ea63; IW 0x01200793; IW 0x04e7e663;
   IW 0x00853683; IW 0x10068863; IW 0x03000593; IW 0x00b66463; IW 0x00000023; IW 0x00361593; IW 0x00b905b3;
   IW 0x0505b603; IW 0x08a68463; IW 0x00053703; IW 0x00d73423; IW 0x00053683; IW 0x00853703; IW 0x00d73023;
   IW 0x0505b683; IW 0x06a69a63; IW 0x00853683; IW 0x0680006f; IW 0x01c50713; IW 0x22069063; IW 0x03000693;
   IW 0x00d66463; IW 0x00000023; IW 0x00361613; IA 13 s___malloc_context;
   IL (addi_word 13 13) s___malloc_context 4; IW 0x00c686b3; IW 0x0506b603; IW 0x1ea60e63; IW 0x00853783;
   IW 0x00078463; IW 0x00000023; IW 0x00053783; IW 0x00078463; IW 0x00000023; IW 0x1c060863; IW 0x00c53423;
   IW 0x00063603; IW 0x00c53023; IW 0x00a63423; IW 0x00853603; IW 0x1c40006f; IW 0x00000693; IW 0x04d5b823;
   IW 0x00053023; IW 0x00053423; IW 0x04a61e63; IW 0x0505b583; IW 0x04058a63; IW 0x0185a603; IW 0x00060463;
   IW 0x00000023; IW 0x0105b603; IW 0x00864603; IW 0x00200693; IW 0x00c6963b; IW 0x01c58693; IW 0x40c0073b;
   IW 0x0006a783; IW 0x00e7f833; IW 0x1606a8af; IW 0x00f89663; IW 0x1f06a2af; IW 0xfe029ae3; IW 0x0008889b;
   IW 0xfef892e3; IW 0xfff60613; IW 0x00c7f633; IW 0x00c5ac23; IW 0x02053603; IW 0x03461593; IW 0x03a5d593;
   IW 0x02f00693; IW 0x02b6e263; IW 0x00359693; IW 0x00d906b3; IW 0x1d06b703; IW 0xfff64613; IW 0xfe066613;
   IW 0x00c70633; IW 0x1cc6b823; IW 0x02053603; IW 0x00c65613; IW 0x02061a63; IW 0x01053403; IW 0x00050993;
   IW 0x00040513; IJ 1 s_get_meta; IW 0x0109b583; IW 0xffd44603; IW 0x0005b023; IW 0x01f67593; IW 0xd7dff0ef;
   IW 0x00050613; IW 0x00098513; IW 0x0540006f; IW 0x39094603; IW 0x0ff00693; IW 0x00d61e63; IW 0x34093823;
   IW 0x34093c23; IW 0x36093023; IW 0x36093423; IW 0x00100613; IW 0x0080006f; IW 0x00160613; IW 0xff958593;
   IW 0x01f00693; IW 0x38c90823; IW 0x00b6e663; IW 0x00b905b3; IW 0x34c58823; IW 0x02053583; IW 0x01053603;
   IW 0xfffff6b7; IW 0x00d5f5b3; IW 0x00013423; IW 0x00013823; IW 0x00013c23; IW 0x02013023; IW 0x02013423;
   IW 0x01013683; IW 0x00d53423; IW 0x00813683; IW 0x00d53023; IW 0x01813683; IW 0x00d53823; IW 0x02013683;
   IW 0x00d53c23; IW 0x02813683; IW 0x02d53023; IW 0x00853683; IW 0x00068463; IW 0x00000023; IW 0x00053683;
   IW 0x00068463; IW 0x00000023; IW 0x01093683; IW 0x02068063; IW 0x00d53423; IW 0x0006b683; IW 0x00d53023;
   IW 0x00a6b423; IW 0x00853903; IW 0x00a93023; IW 0x0500006f; IW 0x00a53023; IW 0x00a53423; IW 0x01090913;
   IW 0x00a93023; IW 0x03c0006f; IW 0x05068613; IW 0x00a53023; IW 0x00a53423; IW 0x00a63023; IW 0x00072503;
   IW 0x00b56633; IW 0x160726af; IW 0x00a69663; IW 0x1ec727af; IW 0xfe079ae3; IW 0x0006869b; IW 0xfea692e3;
   IW 0x00000613; IW 0x00000593; IW 0x0004b503; IW 0x03013683; IW 0x02d51263; IW 0x00060513; IW 0x05813083;
   IW 0x05013403; IW 0x04813483; IW 0x04013903; IW 0x03813983; IW 0x06010113; IW 0x00008067;
   IJ 1 s___stack_chk_fail_local].

(* RF_ntf_D.v's helper lemmas testbit_false_ge and lor_lxor_ones64, carried word for word (they name no section
   variable) except p10_zl for lia where a goal has no variable; fw_usage_sub_word is its usage_sub_word for the
   form the walk's step leaves (no bv_unsigned around the lxor) *)
Lemma testbit_false_ge a n : 0 <= a < 2^n -> 0 <= n -> forall k, n <= k -> Z.testbit a k = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros Ha Hn k Hk. destruct (Z.eq_dec a 0) as [->|NE]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|].
  assert (Z.log2 a < n) by (apply Z.log2_lt_pow2; lia). lia.
Qed.

Lemma lor_lxor_ones64 a b : 0 <= a < 2^64 -> 0 <= b < 2^64 ->
  Z.lor (Z.lxor a 18446744073709551615) (Z.lxor b 18446744073709551615) = Z.lxor (Z.land a b) 18446744073709551615.
Proof using . ltac2:(PinC.pin_clear []).
  intros Ha Hb. change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec, !Z.lxor_spec, Z.land_spec.
  destruct (Z.lt_ge_cases n 64) as [L|G].
  - rewrite Z.ones_spec_low by lia. destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite (testbit_false_ge a 64), (testbit_false_ge b 64) by p10_zl. reflexivity.
Qed.

Lemma fw_usage_sub_word u w : 0 <= u < 2^64 -> 0 <= w < 2^64 ->
  Z_to_bv 64 (u + Z.lor (Z.lxor w 18446744073709551615) 18446744073709551584) = wz (u - (Z.land w 31 + 1)).
Proof using . ltac2:(PinC.pin_clear []).
  intros Hu Hw.
  change 18446744073709551584 with (Z.lxor 31 18446744073709551615).
  rewrite lor_lxor_ones64 by p10_zl.
  assert (HL : 0 <= Z.land w 31 < 32).
  { split; [apply Z.land_nonneg; lia|].
    change 31 with (Z.ones 5). rewrite Z.land_ones by p10_zl. apply Z.mod_pos_bound. p10_zl. }
  rewrite zb_lxor_ones by lia. unfold wz.
  rewrite <- (Z_to_bv_mod64 (u + _)), <- (Z_to_bv_mod64 (u - _)). f_equal.
  replace (u + (18446744073709551615 - Z.land w 31)) with ((u - (Z.land w 31 + 1)) + 1 * 2^64) by lia.
  rewrite Z.mod_add by p10_zl. reflexivity.
Qed.

(* RF_ntf_E.v's helper lemmas land_mod_pow2 and act_mask_le4, carried word for word (they name no section variable)
   except p10_zl for lia where a goal has no variable *)
Lemma land_mod_pow2 a b n : 0 <= n -> (Z.land a b) mod 2^n = Z.land (a mod 2^n) (b mod 2^n).
Proof using . ltac2:(PinC.pin_clear []).
  intros Hn. rewrite <- !Z.land_ones by lia.
  apply Z.bits_inj'. intros k Hk. rewrite !Z.land_spec.
  destruct (Z.testbit a k), (Z.testbit b k), (Z.testbit (Z.ones n) k); reflexivity.
Qed.

Lemma act_mask_le4 f y z : 0 <= f < 2^32 -> 1 <= y <= 2^32 -> z mod 2^32 = (y - 1) mod 2^32 ->
  le4 (Z_to_bv 64 (Z.land (sxv f) (bv_unsigned (Z_to_bv 64 z)))) = le4 (wz (Z.land f (y - 1))).
Proof using . ltac2:(PinC.pin_clear []).
  intros Hf Hy Hz. apply le4_congr.
  pose proof (sxv_range f). rewrite (unsigned_lit_wrap z). pose proof (Z.mod_pos_bound z (2^64) ltac:(p10_zl)).
  assert (R1 : 0 <= Z.land (sxv f) (z mod 2^64) < 2^64) by (apply land_range64; lia).
  assert (R2 : 0 <= Z.land f (y - 1) < 2^32).
  { split; [apply Z.land_nonneg; lia|]. pose proof (land_upper f (y - 1) ltac:(lia) ltac:(lia)). lia. }
  rewrite unsigned_lit, wz_unsigned by lia.
  rewrite land_mod_pow2, sxv_mod32, mod64_mod32, Hz by p10_zl.
  rewrite !Z.mod_small by lia. reflexivity.
Qed.

(* Module RF_ntf_F's helper lemma zeros32_cells, carried word for word (it names no section variable) *)
Lemma zeros32_cells : cells_bytes [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    = zeros 32.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.

(* Module RF_ntf_H's helper lemma meta_word_mod32, carried word for word (it names no section variable) except p10_zl
   for lia where a goal has no variable, and its meta_word_sc52 for the form the walk's step leaves (a Z.land with
   2^64 - 1 in place of bv_unsigned) *)
Lemma fw_meta_word_sc52 mr : mw_ok mr ->
  Z.shiftr (Z.land (Z.shiftl (meta_word mr) 52) 18446744073709551615) 58 = m_sizeclass mr.
Proof using . ltac2:(PinC.pin_clear []).
  intros MW. pose proof (meta_word_range mr MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by p10_zl. unfold meta_word.
  replace ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr) * 2 ^ 52)
    with ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) * 2^52 + m_maplen mr * 2^64) by lia.
  rewrite Z.mod_add by p10_zl. rewrite Z.mod_small by lia.
  replace ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) * 2 ^ 52)
    with ((m_last_idx mr + 32 * m_freeable mr) * 2^52 + m_sizeclass mr * 2^58) by lia.
  rewrite Z.div_add by p10_zl. rewrite Z.div_small by lia. lia.
Qed.

Lemma meta_word_mod32 mr : mw_ok mr -> meta_word mr mod 32 = m_last_idx mr.
Proof using . ltac2:(PinC.pin_clear [@m1]).
  intros MW. pose proof MW as (LI & FB & SCR & ML). unfold meta_word.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with (m_last_idx mr + (m_freeable mr + 2 * m_sizeclass mr + 128 * m_maplen mr) * 32) by lia.
  rewrite Z.mod_add by p10_zl. apply Z.mod_small. lia.
Qed.

Section ZFREE.
Variable segs : list Segment.
Variable za : Z.
Variables (s_get_meta s___malloc_size_classes s___libc_p3 s___malloc_lock s___lock s_nontrivial_free s___unlock
  s____errno_location s___munmap : Z).
Hypothesis ZCA : code_at segs za (fill za (__libc_free_items s_get_meta s___malloc_size_classes s___libc_p3
  s___malloc_lock s___lock s_nontrivial_free s___unlock s____errno_location s___munmap)).
Hypothesis ZOK : items_okb za 0 (__libc_free_items s_get_meta s___malloc_size_classes s___libc_p3 s___malloc_lock
  s___lock s_nontrivial_free s___unlock s____errno_location s___munmap) = true.
Variables (d_24 s___malloc_context s___stack_chk_fail_local : Z).
Hypothesis ZCN : code_at segs s_nontrivial_free (fill s_nontrivial_free (nontrivial_free_items d_24
  s___malloc_context s___malloc_size_classes s_get_meta s___stack_chk_fail_local)).
Hypothesis ZOKN : items_okb s_nontrivial_free 0 (nontrivial_free_items d_24 s___malloc_context s___malloc_size_classes
  s_get_meta s___stack_chk_fail_local) = true.
Local Ltac StepF.zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StepF.acc_hint ::= acc_allF.
(* one instruction over the code hypothesis, from an evt goal back to an evt goal *)
Local Ltac MachineStepsAndNumberGoals.Step.step ::= apply (evtF_evt segs allF); pcnorm; sstep8_1 ZCA ZOK; apply
  evt_evtF_allF.
(** After a taken branch the pc reads [za + k + d]; [pcn] writes it [za + k'] before a walk's goal meets a lemma. *)
Local Ltac pcn := apply (evtF_evt segs allF); pcnorm; apply evt_evtF_allF.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __libc_free_items : simpl never.
Local Arguments nontrivial_free_items : simpl never.

Section CANSEC1. Context {rc : runConstT}.
(** The plain malloc kit, in the form of zshared/P9.v: its definitions as Variables, its theorems as Hypotheses with
    the kit's statements (segs for psegs); the parts of rmrep's body that the walk reads, as projections. *)
Variable RMREP : mstate -> (word -> option byte) -> Prop.
Variable RFP : mstate -> Z -> Z -> Z -> Prop.
Variable RPRES : (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
Variable RRES : list (Z * Z).
Variables (IMG_LO SEG_TOP : Z).
Hypothesis H_regions : forall st m, RMREP st m -> forall rid r, (s_regions st) !! rid = Some r ->
  0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ ranges_free RRES (r_base r) (round_up_pg (r_len r)) = true.
Hypothesis H_shadow : forall st m, RMREP st m -> forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  wr_at segs m (r_base r) (round_up_pg (r_len r))
  /\ forall o v, 0 <= o < round_up_pg (r_len r) -> cell_read (get_shadow st rid) o = Known v ->
       bytes_at segs m (r_base r + o) [b8 v] /\ 0 <= v < 256.
Hypothesis H_meta_bounds : forall st m g, RMREP st m -> meta_slot st g ->
  0 < conc st g /\ conc st g + 40 <= ATOP /\ (conc st g + 40 <= IMG_LO \/ SEG_TOP <= conc st g) /\ conc st g mod 4 = 0
  /\ conc st g mod 4096 >= 24.
Hypothesis H_meta_chunk : forall st m g, RMREP st m -> meta_slot st g ->
  rw_cells segs m (conc st g) (meta_cells st (get_meta_rec st g)).
Hypothesis H_rmrep_wr8 : forall st m p v r,
  RMREP st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p < round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> ~ (snd b <= snd p < snd b + 9)) ->
  0 <= v < 256 ->
  RMREP (wr8 p v st) (write_to_mem m (wa (r_base r + snd p)) [b8 v]).
Hypothesis H_rmrep_wr16 : forall st m p v r,
  RMREP st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p -> snd p + 2 <= round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> snd p + 2 <= snd b \/ snd b + 9 <= snd p) ->
  0 <= v < 65536 ->
  RMREP (wr16 p v st) (write_to_mem m (wa (r_base r + snd p)) (le2 (wz v))).
Hypothesis H_munch_cov : forall C W m m',
  munch W m m' -> wmono segs m m' -> ivs_covered C W -> RPRES C m m'.
Hypothesis H_fp_cell : forall st lo sp a rid r v, (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  r_base r <= a < r_base r + round_up_pg (r_len r) -> cell_read (get_shadow st rid) (a - r_base r) = Known v ->
  RFP st lo sp a.
Hypothesis H_fp_stack : forall st lo sp a, lo <= a < sp -> RFP st lo sp a.
Hypothesis H_shadow_read : forall st m rid r o v,
  RMREP st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o < round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v ->
  ov_read_bytes segs m (wa (r_base r + o)) 1 = Some [b8 v] /\ 0 <= v < 256.
Hypothesis H_transport_high : forall st m m' W,
  RMREP st m -> munch W m m' -> wmono segs m m' -> W_high W -> RMREP st m'.
Hypothesis H_size_classes : forall m sc, mem_inv segs m -> 0 <= sc < 48 ->
  ov_read_bytes segs m (wa (s___malloc_size_classes + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Hypothesis H_pres_trans : forall C m1 m2 m3, RPRES C m1 m2 -> RPRES C m2 m3 -> RPRES C m1 m3.
Hypothesis H_sllw1 : forall i, 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 1 (i mod 32))) = wz (sxv (2 ^ i)).
Hypothesis H_need_locks : forall st m, RMREP st m -> rw_cells segs m s___libc_p3 [C1 (b8 0)].
Hypothesis H_put_meta_frame : forall st m m' g mr',
  RMREP st m -> meta_slot st g ->
  munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono segs m m' ->
  rw_cells segs m' (conc st g) (meta_cells st mr') ->
  RMREP (put_meta g mr' st) m'.
Hypothesis H_fp_meta0 : forall st st0 m lo sp q a, RMREP st m -> meta_slot st q -> s_regions st0 = s_regions st ->
  conc st q <= a < conc st q + 40 -> RFP st0 lo sp a.

(** get_meta's contract (Prog/get_meta_c.v's rget_meta_c), with the kit's RMREP in place of the contract file's
    rmrep. *)
Hypothesis H_get_meta : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m st (p : aptr) r g gh ar (b3 lo hi : Z),
  let sh := get_shadow st (fst p) in
  let po := snd p in
  let off16 := lo + 256 * hi in
  let idx := Z.land b3 31 in
  let base := aadd p (- (UNIT * off16) - UNIT) in
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup ->
  bv_unsigned a0 = r_base r + po -> po mod 16 = 0 ->
  16 <= po -> 16 * off16 + 16 <= po -> po + 16 <= round_up_pg (r_len r) ->
  cell_read sh (po - 4) = Known 0 -> cell_read sh (po - 3) = Known b3 ->
  cell_read sh (po - 2) = Known lo -> cell_read sh (po - 1) = Known hi ->
  (s_groups st) !! base = Some gh -> g_meta gh = Some g -> meta_slot st g -> 0 <= snd g ->
  m_mem mr = Some base ->
  (s_areas st) !! (area_of g) = Some ar -> a_check ar = c_secret (ctx st) ->
  c_init_done (ctx st) = 1 ->
  0 <= m_avail mr < 2^32 -> 0 <= m_freed mr < 2^32 -> 0 <= c_secret (ctx st) < 2^64 ->
  0 <= m_last_idx mr < 32 -> 0 <= m_freeable mr < 2 -> 0 <= m_sizeclass mr < 64 -> 0 <= m_maplen mr < 2^40 ->
  idx <= m_last_idx mr -> Z.testbit (m_avail mr) idx = false -> Z.testbit (m_freed mr) idx = false ->
  (m_sizeclass mr < 48 -> size_class (m_sizeclass mr) * idx <= off16 < size_class (m_sizeclass mr) * (idx + 1)) ->
  (48 <= m_sizeclass mr -> m_sizeclass mr = 63) ->
  (m_maplen mr <> 0 -> off16 <= m_maplen mr * 256 - 1) ->
  evt segs (rget_meta.rget_meta_post segs ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a6 a7
                                     (wz (conc st g)) off16 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s_get_meta) fc None m (seg_rom segs)).

(** Module RF_free_A's lemmas, over the code hypothesis. *)
Lemma zx32_wz x : 0 <= x < 2^32 -> zx32 (wz x) = wz x.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zx32, wz. rewrite unsigned_lit by lia. rewrite Z.mod_small by
  lia. reflexivity. Qed.

Lemma meta_word_sc2 mr : mw_ok mr -> Z.land (Z.shiftr (meta_word mr) 5) 126 = 2 * m_sizeclass mr.
Proof using . ltac2:(PinC.pin_clear []).
  intros (LI & FB & SCR & ML).
  assert (E : 126 = Z.ldiff (Z.ones 7) (Z.ones 1)) by reflexivity. rewrite E, land_ldiff_distr.
  rewrite Z.land_ones, Z.ldiff_ones_r, Z.shiftl_mul_pow2, !Z.shiftr_div_pow2 by p10_zl.
  change (2^7) with 128. change (2^1) with 2. change (2^5) with 32. unfold meta_word.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with (m_last_idx mr + (m_freeable mr + 2 * m_sizeclass mr + 128 * m_maplen mr) * 32) by lia.
  rewrite Z.div_add, (Z.div_small (m_last_idx mr)) by p10_zl.
  replace (0 + (m_freeable mr + 2 * m_sizeclass mr + 128 * m_maplen mr))
    with ((m_freeable mr + 2 * m_sizeclass mr) + m_maplen mr * 128) by lia.
  rewrite Z.mod_add, Z.mod_small by p10_zl.
  replace (m_freeable mr + 2 * m_sizeclass mr) with (m_freeable mr + m_sizeclass mr * 2) by lia.
  rewrite Z.div_add, Z.div_small by p10_zl. lia.
Qed.

Lemma meta_word_pg mr : mw_ok mr -> meta_word mr - meta_word mr mod 4096 = 4096 * m_maplen mr.
Proof using . ltac2:(PinC.pin_clear []).
  intros (LI & FB & SCR & ML). unfold meta_word.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) + m_maplen mr * 4096) by lia.
  rewrite Z.mod_add, Z.mod_small by p10_zl. lia.
Qed.

Definition p10_rfhead_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 : word)
    (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) (st1 : mstate) (g : aptr) (idx li : Z) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 junk m',
    ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0
                  (wz (conc st g)) (Z_to_bv 64 (conc st g + 28)) (wz (sxv (2 ^ idx))) (wz (sxv (2 ^ (li + 1) - 1)))
                  (Z_to_bv 64 (za + 0x100 + hi20 (s___libc_p3 - (za + 0x100)) * 4096)) x5 x6 x7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 0x104)) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -48)
    /\ rw_cells segs m' (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ RMREP st1 m'.

Lemma fw_head3 : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (x1 : word) F fc
    (m m0 : word -> option byte) (junk : list byte) (lo : Z) st (p : aptr) r g (b3 lo8 hi E rsv : Z),
  let po := snd p in
  let idx := Z.land b3 31 in
  let mr := get_meta_rec st g in
  let st1 := wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st) in
  RMREP st m0 -> mem_inv segs m0 -> ticks_ok st ->
  stk segs m0 lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  rw_cells segs m0 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  RPRES (RFP st lo (bv_unsigned sp)) m m0 -> wmono segs m m0 ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup ->
  bv_unsigned a0 = r_base r + po -> po mod 16 = 0 -> 16 <= po -> po + 16 <= round_up_pg (r_len r) ->
  meta_slot st g ->
  cell_read (get_shadow st (fst p)) (po - 3) = Known b3 -> cell_read (get_shadow st (fst p)) (po - 2) = Known lo8 ->
  cell_read (get_shadow st (fst p)) (po - 1) = Known hi ->
  0 <= m_last_idx mr < 32 -> 0 <= m_freeable mr < 2 -> 0 <= m_sizeclass mr < 64 -> 0 <= m_maplen mr < 2^40 ->
  0 <= b3 < 256 ->
  r_base r + po <= E -> E + 1 <= r_base r + round_up_pg (r_len r) ->
  0 <= rsv <= E - (r_base r + po) -> bytes_at segs m0 (E - rsv) [b8 0] -> bytes_at segs m0 E [b8 0] ->
  (forall b gh', (s_groups st) !! b = Some gh' -> fst b = fst p -> po <= snd b \/ snd b + 16 <= po) ->
  evt segs (p10_rfhead_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 F fc lo st m st1
                        g idx (m_last_idx mr))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0 (wz (conc st g))
                (wz (meta_word mr)) (Z_to_bv 64 E) a3 (wz rsv) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0xb4)) fc None m0 (seg_rom segs)).
Proof using rc RMREP RFP RPRES RRES IMG_LO SEG_TOP ZCA ZOK H_regions H_shadow H_meta_bounds H_rmrep_wr8
    H_rmrep_wr16 H_munch_cov H_fp_cell H_pres_trans H_sllw1.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @RRES; @IMG_LO; @SEG_TOP; @ZCA; @ZOK; @H_regions; @H_shadow;
    @H_meta_bounds; @H_rmrep_wr8; @H_rmrep_wr16; @H_munch_cov; @H_fp_cell; @H_pres_trans; @H_sllw1]).
  intros until rsv. intros po idx mr st1 MR1 MI TK ST LO SLO FR PE0 WM0 Hr Hk HP AL P16 PHI MSL HK3 HK2 HK1 LI FBL SC
    ML B3 ELO EHI RSV RB0r RE0 HCLR.
  pose proof (H_regions st m0 MR1) as WR. pose proof (H_shadow st m0 MR1) as SH.
  destruct (WR (fst p) r Hr) as (B0 & BAL & L0 & BC & RFr).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  assert (IDX : 0 <= idx < 32).
  { unfold idx. change 31 with (Z.ones 5). rewrite Z.land_ones by p10_zl. pose proof (Z.mod_pos_bound b3 (2^5)). lia. }
  unfold UNIT, IB in *. atop_facts.
  pose proof (H_meta_bounds st _ g MR1 MSL) as (GB0 & GB1 & GB2 & GB4 & _).
  set (gw := wz (conc st g)) in *. assert (HG : bv_unsigned gw = conc st g) by (subst gw; apply wz_unsigned; lia).
  pose proof (munch_refl [(r_base r + po - 3, r_base r + po)]%Z m0) as MU. pose proof (wmono_refl segs m0) as WM.
  pose proof (bytes_at_read segs m0 _ _ 0 1 RB0r ltac:(p10_zl) ltac:(cbn; p10_zl)) as RDr.
  cbn [firstn skipn Z.to_nat] in RDr. rewrite Z.add_0_r in RDr.
  pose proof (bytes_at_read segs m0 _ _ 0 1 RE0 ltac:(p10_zl) ltac:(cbn; p10_zl)) as RDe.
  cbn [firstn skipn Z.to_nat] in RDe. rewrite Z.add_0_r in RDe.
  st1. st1. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K1 by lia. lia. }
  st1. replace (E + - rsv) with (E - rsv) by lia. change (Z_to_bv 64 (E - rsv)) with (wa (E - rsv)).
  st1. st1. if_cases K2; zify_cond K2. 2:{ exfalso. apply K2. reflexivity. }
  change (Z_to_bv 64 E) with (wa E).
  st1. st1. if_cases K3; zify_cond K3. 2:{ exfalso. apply K3. reflexivity. }
  st1. st1. st1. st1. st1. st1.
  rewrite H_sllw1 by lia. rewrite (wz_unsigned (meta_word mr)) by (unfold meta_word; lia).
  destruct (SH (fst p) r Hr Hk) as [HWr _].
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (SOK3 : store_ok segs mX (wa (bv_unsigned a0 + -3)) 1 = true)
      by (replace (bv_unsigned a0 + -3) with (r_base r + (po - 3)) by lia;
          apply (wr_at_store_ok segs mX _ _ (po - 3) 1 HWr); cbn; lia) end.
  st1.
  pose proof (H_rmrep_wr8 st _ (aadd p (-3)) 255 r MR1 TK Hr Hk ltac:(cbn; lia)
                ltac:(intros b gh' Hb Hfb; cbn [aadd snd]; destruct (HCLR b gh' Hb Hfb); lia) ltac:(p10_zl)) as MR2.
  cbn [aadd snd] in MR2. fold po in MR2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa (r_base r + (po + -3))) [b8 255])
      by (rewrite le1_neg1; f_equal; unfold wa; f_equal; lia) end.
  store_done.
  pose proof (ticks_ok_wr8 st (aadd p (-3)) 255 TK) as TK2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    destruct (H_shadow _ _ MR2 (fst p) r Hr Hk) as [HWr2 _];
    assert (SOK2 : store_ok segs mX (wa (bv_unsigned a0 + -2)) 2 = true)
      by (replace (bv_unsigned a0 + -2) with (r_base r + (po - 2)) by lia;
          apply (wr_at_store_ok segs mX _ _ (po - 2) 2 HWr2); cbn; lia) end.
  st1.
  pose proof (H_rmrep_wr16 _ _ (aadd p (-2)) 0 r MR2 TK2 Hr Hk ltac:(cbn; lia) ltac:(cbn; lia)
                ltac:(intros b gh' Hb Hfb; cbn [aadd snd]; destruct (HCLR b gh' Hb Hfb); lia) ltac:(p10_zl)) as MR3.
  cbn [aadd snd] in MR3. fold po in MR3. fold st1 in MR3.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa (r_base r + (po + -2))) (le2 (wz 0)))
      by (f_equal; unfold wa; f_equal; lia) end.
  store_done. clear MR2 TK2 HWr HWr2.
  st1. rewrite <- (unsigned_lit_land (bv_swrap 32 (Z.shiftl 2 (meta_word mr mod 32)))).
  rewrite (all_word (meta_word mr)) by (unfold meta_word; lia).
  replace (meta_word mr mod 32) with (m_last_idx mr) by (unfold meta_word; Z.div_mod_to_equations; lia).
  st1.
  apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [|exact WM|].
  2:{ cbn [ivs_covered]. split; [|exact I].
      intros x Hx.
      assert (CASES : x - r_base r = po - 3 \/ x - r_base r = po - 2 \/ x - r_base r = po - 1) by lia.
      destruct CASES as [E1|[E1|E1]]; (eapply H_fp_cell; [exact Hr|exact Hk|lia|rewrite E1; eassumption]). }
  apply evt_done. unfold p10_rfhead_post.
  assert (Egw : gw = wz (conc st g)) by (rewrite <- HG; unfold wz; symmetry; apply Z_to_bv_bv_unsigned). rewrite Egw.
  do 6 eexists.
  split; [cbv delta [mkR]; reflexivity|].
  split; [eapply H_pres_trans; [exact PE0| exact MU]|]. split; [exact WM0|]. split; [assumption|]. split; [exact ST|].
  split; [exact FR|]. exact MR3.
Qed.

Lemma fw_head2 : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (x1 : word) F fc
    (m m0 : word -> option byte) (junk : list byte) (lo : Z) st (p : aptr) r g (base : aptr) (b3 lo8 hi r32 : Z),
  let po := snd p in
  let idx := Z.land b3 31 in
  let mr := get_meta_rec st g in
  let st1 := wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st) in
  let stride := get_stride mr in
  let E := conc st base + UNIT + stride * idx + stride - IB in
  let rsv0 := Z.shiftr b3 5 in
  let rsv := if 160 <=? b3 then r32 else rsv0 in
  RMREP st m0 -> mem_inv segs m0 -> ticks_ok st ->
  stk segs m0 lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  rw_cells segs m0 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  RPRES (RFP st lo (bv_unsigned sp)) m m0 -> wmono segs m m0 ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup ->
  bv_unsigned a0 = r_base r + po -> po mod 16 = 0 -> 16 <= po -> po + 16 <= round_up_pg (r_len r) ->
  meta_slot st g -> m_mem mr = Some base -> fst base = fst p -> 0 <= snd base ->
  cell_read (get_shadow st (fst p)) (po - 3) = Known b3 -> cell_read (get_shadow st (fst p)) (po - 2) = Known lo8 ->
  cell_read (get_shadow st (fst p)) (po - 1) = Known hi ->
  0 <= m_avail mr < 2^32 -> 0 <= m_freed mr < 2^32 ->
  0 <= m_last_idx mr < 32 -> 0 <= m_freeable mr < 2 -> 0 <= m_sizeclass mr < 64 -> 0 <= m_maplen mr < 2^40 ->
  0 <= b3 < 256 -> idx <= m_last_idx mr ->
  UNIT <= stride -> r_base r + po <= E -> E + 1 <= r_base r + round_up_pg (r_len r) ->
  (160 <= b3 -> rsv0 = 5 /\ 5 <= r32 < 2^32 /\ bytes_at segs m0 (E - 4) (le4 (wz r32))
                /\ bytes_at segs m0 (E - 5) [b8 0]) ->
  rsv <= E - (r_base r + po) -> bytes_at segs m0 (E - rsv) [b8 0] -> bytes_at segs m0 E [b8 0] ->
  (forall b gh', (s_groups st) !! b = Some gh' -> fst b = fst p -> po <= snd b \/ snd b + 16 <= po) ->
  evt segs (p10_rfhead_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 F fc lo st m st1
                        g idx (m_last_idx mr))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0 (wz (conc st g))
                (wz (meta_word mr)) (Z_to_bv 64 stride) (wz b3) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x6c)) fc None m0 (seg_rom segs)).
Proof using rc RMREP RFP RPRES RRES IMG_LO SEG_TOP ZCA ZOK H_regions H_shadow H_meta_bounds H_meta_chunk
    H_rmrep_wr8 H_rmrep_wr16 H_munch_cov H_fp_cell H_pres_trans H_sllw1.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @RRES; @IMG_LO; @SEG_TOP; @ZCA; @ZOK; @H_regions; @H_shadow;
    @H_meta_bounds; @H_meta_chunk; @H_rmrep_wr8; @H_rmrep_wr16; @H_munch_cov; @H_fp_cell; @H_pres_trans; @H_sllw1]).
  intros until r32. intros po idx mr st1 stride E rsv0 rsv MR1 MI TK ST LO SLO FR PE0 WM0 Hr Hk HP AL P16 PHI MSL
    Hmem FB SB0 HK3 HK2 HK1 AV FRD LI FBL SC ML B3 Hidx S16 ELO EHI BIG RSVLE RB0r RE0 HCLR.
  pose proof (H_regions st m0 MR1) as WR.
  destruct (WR (fst p) r Hr) as (B0 & BAL & L0 & BC & RFr).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  assert (IDX : 0 <= idx < 32).
  { unfold idx. change 31 with (Z.ones 5). rewrite Z.land_ones by p10_zl. pose proof (Z.mod_pos_bound b3 (2^5)). lia. }
  assert (RSV0 : 0 <= rsv0 < 8).
  { unfold rsv0. rewrite Z.shiftr_div_pow2 by p10_zl. change (2^5) with 32.
    split; [apply Z.div_pos; p10_zl| apply Z.div_lt_upper_bound; p10_zl]. }
  assert (RSVR : 0 <= rsv < 2^32).
  { unfold rsv. destruct (Z.leb_spec 160 b3); [destruct (BIG ltac:(lia)) as (_ & ? & _); lia| lia]. }
  assert (HB : conc st base = r_base r + snd base) by (apply conc_region'; rewrite FB; exact Hr).
  assert (SI0 : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; unfold UNIT in S16; lia).
  unfold UNIT, IB in *. atop_facts.
  pose proof (H_meta_bounds st _ g MR1 MSL) as (GB0 & GB1 & GB2 & GB4 & _).
  pose proof (H_meta_chunk st m0 g MR1 MSL) as MM.
  fold mr in MM. unfold meta_cells in MM. rewrite Hmem in MM. cbn [pw oconc] in MM.
  set (gw := wz (conc st g)) in *. assert (HG : bv_unsigned gw = conc st g) by (subst gw; apply wz_unsigned; lia).
  rewrite <- HG in MM. clearbody gw.
  st1. st1. st1. st1. st1. st1. st1. cbn [oconc].
  replace (conc st base + stride + stride * idx + 12) with E by (unfold E; lia).
  fold rsv0.
  st1. if_cases Kb; zify_cond Kb; rewrite ?wz_unsigned in Kb by lia.
  -
    replace (Z_to_bv 64 rsv0) with (wz rsv) by (unfold rsv; destruct (Z.leb_spec 160 b3); [lia| reflexivity]).
    assert (Egw : gw = wz (conc st g)) by (rewrite <- HG; unfold wz; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Egw. subst mr. pcn.
    eapply (fw_head3 ra sp gp tp t0 t1 t2 s0 s1 a0 _ _ _ a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 F fc m m0
              junk lo st p r g b3 lo8 hi E rsv);
      [exact MR1| exact MI| exact TK| exact ST| atop_facts; lia| lia| exact FR| exact PE0| exact WM0| exact Hr| exact Hk
      | exact HP| exact AL| lia| lia
      | exact MSL| exact HK3| exact HK2| exact HK1| lia| lia| lia| lia| lia| lia| lia| lia| exact RB0r| exact RE0
      | exact HCLR].
  -
    destruct (BIG ltac:(lia)) as (R5 & R32 & RB4 & RB5).
    pose proof (bytes_at_read segs m0 _ _ 0 4 RB4 ltac:(p10_zl) ltac:(rewrite length_le4; cbn; p10_zl)) as RD4.
    cbn [skipn Z.to_nat] in RD4. rewrite firstn_all2 in RD4 by (rewrite length_le4; p10_zl). rewrite Z.add_0_r in RD4.
    replace (E - 4) with (conc st base + stride + stride * idx + 8) in RD4 by (unfold E; lia).
    pose proof (bytes_at_read segs m0 _ _ 0 1 RB5 ltac:(p10_zl) ltac:(cbn; p10_zl)) as RD5.
    cbn [firstn skipn Z.to_nat] in RD5. rewrite Z.add_0_r in RD5.
    replace (E - 5) with (conc st base + stride + stride * idx + 7) in RD5 by (unfold E; lia).
    st1. st1. if_cases K5; zify_cond K5. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K5 by lia. lia. }
    st1.
    rewrite zx32_wz by lia. st1. st1. if_cases K6; zify_cond K6.
    2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K6 by lia. lia. }
    st1. st1. if_cases K7; zify_cond K7. 2:{ exfalso. apply K7. rewrite ?wz_unsigned by lia. reflexivity. }
    replace (wz r32) with (wz rsv) by (unfold rsv; destruct (Z.leb_spec 160 b3); [reflexivity| lia]).
    assert (Egw : gw = wz (conc st g)) by (rewrite <- HG; unfold wz; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Egw. subst mr. pcn.
    eapply (fw_head3 ra sp gp tp t0 t1 t2 s0 s1 a0 _ _ _ a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 F fc m m0
              junk lo st p r g b3 lo8 hi E rsv);
      [exact MR1| exact MI| exact TK| exact ST| atop_facts; lia| lia| exact FR| exact PE0| exact WM0| exact Hr| exact Hk
      | exact HP| exact AL| lia| lia
      | exact MSL| exact HK3| exact HK2| exact HK1| lia| lia| lia| lia| lia| lia| lia| lia| exact RB0r| exact RE0
      | exact HCLR].
Qed.

Lemma fw_head : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m (lo : Z) st (p : aptr) r g gh ar (b3 lo8 hi r32 : Z),
  let sh := get_shadow st (fst p) in
  let po := snd p in
  let off16 := lo8 + 256 * hi in
  let idx := Z.land b3 31 in
  let base := aadd p (- (UNIT * off16) - UNIT) in
  let mr := get_meta_rec st g in
  let st1 := wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st) in
  let stride := get_stride mr in
  let E := conc st base + UNIT + stride * idx + stride - IB in
  let rsv0 := Z.shiftr b3 5 in
  let rsv := if 160 <=? b3 then r32 else rsv0 in
  RMREP st m -> mem_inv segs m -> ticks_ok st ->
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup ->
  bv_unsigned a0 = r_base r + po -> po mod 16 = 0 ->
  16 <= po -> 16 * off16 + 16 <= po -> po + 16 <= round_up_pg (r_len r) ->
  cell_read sh (po - 4) = Known 0 -> cell_read sh (po - 3) = Known b3 ->
  cell_read sh (po - 2) = Known lo8 -> cell_read sh (po - 1) = Known hi ->
  (s_groups st) !! base = Some gh -> g_meta gh = Some g -> meta_slot st g -> 0 <= snd g ->
  m_mem mr = Some base ->
  (s_areas st) !! (area_of g) = Some ar -> a_check ar = c_secret (ctx st) ->
  c_init_done (ctx st) = 1 ->
  0 <= m_avail mr < 2^32 -> 0 <= m_freed mr < 2^32 -> 0 <= c_secret (ctx st) < 2^64 ->
  0 <= m_last_idx mr < 32 -> 0 <= m_freeable mr < 2 -> 0 <= m_sizeclass mr < 64 -> 0 <= m_maplen mr < 2^40 ->
  idx <= m_last_idx mr -> Z.testbit (m_avail mr) idx = false -> Z.testbit (m_freed mr) idx = false ->
  (m_sizeclass mr < 48 -> size_class (m_sizeclass mr) * idx <= off16 < size_class (m_sizeclass mr) * (idx + 1)) ->
  (48 <= m_sizeclass mr -> m_sizeclass mr = 63) ->
  (m_maplen mr <> 0 -> off16 <= m_maplen mr * 256 - 1) ->
  (m_maplen mr = 0 \/ m_last_idx mr <> 0 -> m_sizeclass mr < 48) ->
  UNIT <= stride -> r_base r + po <= E -> E + 1 <= r_base r + round_up_pg (r_len r) ->
  (160 <= b3 -> rsv0 = 5 /\ 5 <= r32 < 2^32 /\ bytes_at segs m (E - 4) (le4 (wz r32))
                /\ bytes_at segs m (E - 5) [b8 0]) ->
  rsv <= E - (r_base r + po) -> bytes_at segs m (E - rsv) [b8 0] -> bytes_at segs m E [b8 0] ->
  (forall b gh', (s_groups st) !! b = Some gh' -> fst b = fst p -> po <= snd b \/ snd b + 16 <= po) ->
  evt segs (p10_rfhead_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 F fc lo st m st1
                        g idx (m_last_idx mr))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES RRES IMG_LO SEG_TOP ZCA ZOK H_regions H_shadow H_meta_bounds H_meta_chunk H_rmrep_wr8
    H_rmrep_wr16 H_munch_cov H_fp_cell H_fp_stack H_shadow_read H_transport_high H_size_classes H_pres_trans H_sllw1
    H_get_meta.
  intros until r32. intros sh po off16 idx base mr st1 stride E rsv0 rsv MR MI TK ST LO SLO Hr Hk HP AL P16 PLO PHI HK4
    HK3 HK2 HK1 Hgh Hg MSL G0 Hmem Har Hchk HID AV FRD SE LI FBL SC ML Hidx Hav Hfr Hsc Hsc63 Hml SC48 S16 ELO EHI BIG
    RSVLE RB0r RE0 HCLR.
  pose proof (H_regions st m MR) as WR.
  destruct (WR (fst p) r Hr) as (B0 & BAL & L0 & BC & RFr).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MUs.
  pose proof (wmono_refl segs m) as WM.
  assert (IDX : 0 <= idx < 32).
  { unfold idx. change 31 with (Z.ones 5). rewrite Z.land_ones by p10_zl. pose proof (Z.mod_pos_bound b3 (2^5)). lia. }
  destruct (H_shadow_read st m (fst p) r (po - 3) b3 MR Hr Hk ltac:(lia) HK3) as [_ B3].
  assert (RSV0 : 0 <= rsv0 < 8).
  { unfold rsv0. rewrite Z.shiftr_div_pow2 by p10_zl. change (2^5) with 32.
    split; [apply Z.div_pos; p10_zl| apply Z.div_lt_upper_bound; p10_zl]. }
  assert (RSVR : 0 <= rsv < 2^32).
  { unfold rsv. destruct (Z.leb_spec 160 b3); [destruct (BIG ltac:(lia)) as (_ & ? & _); lia| lia]. }
  assert (FB : fst base = fst p) by reflexivity.
  assert (HB : conc st base = r_base r + snd base) by (apply conc_region'; rewrite FB; exact Hr).
  assert (SB0 : 0 <= snd base) by (unfold base; cbn; unfold UNIT; lia).
  revert BIG RB0r RE0.
  unfold UNIT, IB in *. atop_facts. intros BIG RB0r RE0. rewrite <- (Z.add_0_r za).
  st1. if_cases K0; zify_cond K0. { exfalso. lia. }
  carve_frame 48%nat ST.
  st1. st1. st1. st1. st1. st1. st1.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR1 : RMREP st mX)
      by (eapply H_transport_high; [exact MR | exact MUs | exact WM |]; intros l h [E1|[]]; inversion E1; subst;
          atop_facts; lia) end.
  eapply evt_cut.
  { eapply H_get_meta with (st := st) (p := p) (r := r) (g := g) (gh := gh) (ar := ar)
      (b3 := b3) (lo := lo8) (hi := hi).
    all: try eassumption. all: try lia. }
  intros ms' (ga2 & ga3 & ga4 & ga5 & ->).
  apply (evtF_evt segs allF). ret_norm. apply evt_evtF_allF.
  pose proof (H_meta_bounds st _ g MR1 MSL) as (GB0 & GB1 & GB2 & GB4 & _).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (H_meta_chunk st mX g MR1 MSL) as MM;
    destruct (H_shadow_read st mX (fst p) r (po - 3) b3 MR1 Hr Hk ltac:(lia) HK3) as [R3 _] end.
  fold mr in MM. unfold meta_cells in MM. rewrite Hmem in MM. cbn [pw oconc] in MM.
  replace (r_base r + (po - 3)) with (bv_unsigned a0 + -3) in R3 by lia.
  set (gw := wz (conc st g)) in *. assert (HG : bv_unsigned gw = conc st g) by (subst gw; apply wz_unsigned; lia).
  rewrite <- HG in MM. clearbody gw.
  assert (MW : mw_ok mr) by (unfold mw_ok; lia).
  pose proof (meta_word_range mr MW) as MWR. pose proof (meta_word_maplen mr MW) as MW12.
  pose proof (meta_word_last_idx mr MW) as MW31. pose proof (meta_word_sc2 mr MW) as MWS.
  pose proof (meta_word_pg mr MW) as MWP.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  assert (K2 : forall a4v a5v a6v,
    evt segs (p10_rfhead_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 F fc lo st m st1
                          g idx (m_last_idx mr))
      (MS (mkR (Z_to_bv 64 (za + 36)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0
                (wz (conc st g)) (wz (meta_word mr)) (Z_to_bv 64 stride) (wz b3) a4v a5v a6v a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x6c)) fc None mX (seg_rom segs))) end.
  { intros a4v a5v a6v.
    lazymatch type of MUs with munch ?W _ _ =>
      assert (DJ : forall A n, A + n <= lo -> disjoint_from W A n) by (intros A n HA; cbn; lia) end.
    lazymatch type of MUs with munch ?W m ?mY =>
      assert (PE0 : RPRES (RFP st lo (bv_unsigned sp)) m mY)
        by (apply (H_munch_cov (RFP st lo (bv_unsigned sp)) W); [exact MUs| exact WM|];
            cbn [ivs_covered]; split; [|exact I]; intros x Hx; apply H_fp_stack; lia) end.
    subst rsv rsv0 E stride mr.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    eapply (fw_head2 ra sp gp tp t0 t1 t2 s0 s1 a0 a4v a5v a6v a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ F fc
              m mX _ lo st p r g base b3 lo8 hi r32) end;
      [exact MR1| assumption| exact TK| exact ST| ulia| ulia| exact FR| exact PE0| exact WM| exact Hr| exact Hk
      | exact HP| exact AL| ulia| ulia
      | exact MSL| exact Hmem| exact FB| exact SB0| exact HK3| exact HK2| exact HK1| ulia| ulia| ulia| ulia| ulia| ulia
      | ulia| ulia| ulia| ulia| ulia
      | intros Hb3; destruct (BIG Hb3) as (X1 & X2 & X3 & X4); split; [exact X1|]; split; [exact X2|]; split;
          (eapply bytes_at_transport; [eassumption| exact MUs| apply DJ; cbn; try rewrite length_le4; ulia])
      | ulia
      | exact RB0r
      | exact RE0
      | exact HCLR]. }
  st1. st1. st1. st1. fold idx. rewrite MW12.
  assert (Egw : gw = wz (conc st g)) by (rewrite <- HG; unfold wz; symmetry; apply Z_to_bv_bv_unsigned).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  assert (KS : forall a2v a4v, (m_maplen mr = 0 \/ m_last_idx mr <> 0) ->
    evt segs (p10_rfhead_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 F fc lo st m st1
                          g idx (m_last_idx mr))
      (MS (mkR (Z_to_bv 64 (za + 36)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0 gw
                (wz (meta_word mr)) a2v (wz b3) a4v ga5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x50)) fc None mX (seg_rom segs))) end.
  { intros a2v a4v COND. specialize (SC48 COND).
    assert (STR : stride = 16 * size_class (m_sizeclass mr)).
    { unfold stride, get_stride. destruct COND as [C|C]; [rewrite (proj2 (Z.eqb_eq _ _) C), andb_false_r; reflexivity|].
      rewrite (proj2 (Z.eqb_neq _ _) C). reflexivity. }
    assert (MW5R : 0 <= Z.shiftr (meta_word mr) 5 < 2^64)
      by (rewrite Z.shiftr_div_pow2 by p10_zl; split; [apply Z.div_pos; p10_zl| apply Z.div_lt_upper_bound; p10_zl]).
    st1. st1. st1. try rewrite (unsigned_lit (Z.shiftr (meta_word mr) 5)) by lia. rewrite MWS. st1. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (RS' : ov_read_bytes segs mX (Z_to_bv 64 (s___malloc_size_classes + 2 * m_sizeclass mr)) 2
                  = Some (le2 (wz (size_class (m_sizeclass mr))))) end.
    { apply H_size_classes; [assumption| lia]. }
    pose proof (size_class_range (m_sizeclass mr) ltac:(lia)) as SZ.
    st1. try rewrite (Z.mod_small (size_class (m_sizeclass mr))) by lia.
    st1. rewrite Z.shiftl_mul_pow2 by p10_zl. change (2^4) with 16.
    replace (Z_to_bv 64 (size_class (m_sizeclass mr) * 16)) with (Z_to_bv 64 stride) by (rewrite STR; f_equal; lia).
    rewrite Egw. pcn. apply K2. }
  st1. if_cases Km; zify_cond Km; rewrite ?unsigned_lit in Km by lia.
  - pcn. apply KS. left. exact Km.
  -
    st1. rewrite MW31. st1. if_cases Kl; zify_cond Kl; rewrite ?unsigned_lit in Kl by lia.
    + pcn. apply KS. right. exact Kl.
    +
      st1. st1. rewrite land_pgmask by lia. rewrite MWP. st1. st1.
      replace (Z_to_bv 64 (4096 * m_maplen mr + -16)) with (Z_to_bv 64 stride).
      2:{ unfold stride, get_stride. rewrite (proj2 (Z.eqb_eq _ _) Kl).
          replace (m_maplen mr =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb negb]. f_equal.
          unfold UNIT. lia. }
      rewrite Egw. pcn. apply K2.
Qed.

(** Module RF_free_B's lemmas, over the code hypothesis. *)
Definition p10_rftriv_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (C : Z -> Prop) (m : word -> option byte) (st' : mstate) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ RPRES C m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ RMREP st' m'.

Lemma fw_triv : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    F fc (m : word -> option byte) (junk : list byte) (lo : Z) (st0 st : mstate) (g : aptr) (idx : Z),
  let mr := get_meta_rec st g in
  let st' := upd_meta g (m_set_freed (m_freed mr + bit idx)) st in
  RMREP st m -> mem_inv segs m -> meta_slot st g ->
  s_regions st = s_regions st0 -> s_areas st = s_areas st0 ->
  0 <= m_freed mr < 2^32 -> 0 <= m_avail mr < 2^32 -> 0 <= m_last_idx mr < 32 -> 0 <= idx <= m_last_idx mr ->
  Z.testbit (m_freed mr) idx = false -> Z.testbit (m_avail mr) idx = false ->
  m_freed mr <> 0 -> Z.lor (m_freed mr) (m_avail mr) + bit idx <> mask_upto (m_last_idx mr) ->
  rw_cells segs m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk segs m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  evt segs (p10_rftriv_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (RFP st0 lo (bv_unsigned sp))
              m st')
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0
               (wz (conc st g)) (Z_to_bv 64 (conc st g + 28)) (wz (sxv (2 ^ idx)))
               (wz (sxv (2 ^ (m_last_idx mr + 1) - 1)))
               (Z_to_bv 64 (za + 0x100 + hi20 (s___libc_p3 - (za + 0x100)) * 4096)) a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x104)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES ZCA ZOK H_meta_bounds H_meta_chunk H_munch_cov H_fp_stack H_transport_high
    H_need_locks H_put_meta_frame H_fp_meta0.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @ZCA; @ZOK; @H_meta_bounds; @H_meta_chunk; @H_munch_cov;
    @H_fp_stack; @H_transport_high; @H_need_locks; @H_put_meta_frame; @H_fp_meta0]).
  intros until idx. intros mr st' MR MI MSL ER EA HF HA HL HI TF TA Hfz Hall FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st _ g MR MSL) as (GB0 & GB1 & GB2 & GB4 & _).
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (conc st g, conc st g + 40)]%Z m) as MU.
  pose proof (munch_refl [(conc st g, conc st g + META_SIZE)]%Z m) as MUg. unfold META_SIZE in MUg.
  pose proof (wmono_refl segs m) as WM.
  pose proof (H_meta_chunk st m g MR MSL) as MM. fold mr in MM. unfold meta_cells in MM.
  set (gw := wz (conc st g)) in *. assert (HG : bv_unsigned gw = conc st g) by (subst gw; apply wz_unsigned; lia).
  rewrite <- HG in MM.
  replace (Z_to_bv 64 (conc st g + 28)) with (Z_to_bv 64 (bv_unsigned gw + 28)) by (rewrite HG; reflexivity).
  clearbody gw.
  pose proof (H_need_locks st m MR) as NL.
  pose proof (sxv_range (2 ^ idx)) as RS. pose proof (sxv_range (m_freed mr)) as RF.
  pose proof (sxv_range (m_avail mr)) as RA'.
  pose proof (sxv_range (2 ^ (m_last_idx mr + 1) - 1)) as RALL.
  atop_facts.
  step. step. rewrite !sx32_wz_sxv by lia.
  step. rewrite (wz_unsigned (sxv (m_freed mr))), (wz_unsigned (sxv (m_avail mr))) by assumption.
  rewrite (Z.lor_comm (sxv (m_avail mr)) (sxv (m_freed mr))).
  pose proof (lor_range64 (sxv (m_freed mr)) (sxv (m_avail mr)) RF RA') as RL.
  step. rewrite (wz_unsigned (sxv (2 ^ idx))) by assumption.
  rewrite (Z.land_comm _ (sxv (2 ^ idx))).
  rewrite (free_assert_ok (m_freed mr) (m_avail mr) idx) by (assumption || lia).
  step. if_true.
  st1.
  step. if_cases K2; zify_cond K2.
  { exfalso. apply Hfz. apply (proj1 (sxv_zero (m_freed mr) ltac:(lia))).
    first [exact K2 | rewrite wz_unsigned in K2 by assumption; exact K2]. }
  clear K2.
  step. rewrite (wz_unsigned (sxv (2 ^ idx))) by assumption.
  rewrite (Z.add_comm (Z.lor _ _) (sxv (2 ^ idx))). rewrite addw_word.
  pose proof (sxv_range (sxv (2 ^ idx) + Z.lor (sxv (m_freed mr)) (sxv (m_avail mr)))) as RSUM.
  step. if_cases K3; zify_cond K3.
  { exfalso. apply Hall. unfold bit, mask_upto.
    apply (proj1 (free_all_test (m_freed mr) (m_avail mr) idx (m_last_idx mr) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(lia))).
    rewrite !wz_unsigned in K3 by apply sxv_range. exact K3. }
  clear K3 RSUM.
  step. rewrite (wz_unsigned (sxv (2 ^ idx))), (wz_unsigned (sxv (m_freed mr))) by assumption.
  rewrite (Z.add_comm (sxv (m_freed mr)) (sxv (2 ^ idx))). rewrite addw_word.
  step. if_cases K4; zify_cond K4.
  2:{ exfalso. first [apply K4; reflexivity | rewrite wz_unsigned in K4 by lia; lia]. }
  clear K4 RL.
  step.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  assert (MR' : RMREP st' mX) end.
  { unfold st'. rewrite upd_meta_put. eapply H_put_meta_frame; [exact MR | exact MSL | exact MUg | exact WM |].
    rewrite HG in MM.
    eapply rw_cells_congr; [ | | | exact MM].
    - unfold meta_cells.
      cbn [cells_bytes cbytes m_set_freed m_prev m_next m_mem m_avail m_freed meta_word m_last_idx m_freeable
           m_sizeclass m_maplen].
      unfold bit. rewrite (free_store_val (m_freed mr) idx) by (assumption || lia). reflexivity.
    - reflexivity.
    - cbn. tauto. }
  clear MUg MM.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z mX) as MUs;
    pose proof (wmono_refl segs mX) as WMs end.
  step. step. step. step. step. step. step.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP st' mX)
      by (eapply H_transport_high; [exact MR' | exact MUs | exact WMs | intros l h [E|[]]; inversion E; subst;
          atop_facts; lia]) end.
  clear MR' MUs WMs.
  release_frame FR ST (bv_unsigned sp).
  apply (H_munch_cov (RFP st0 lo (bv_unsigned sp))) in MU; [|exact WM|].
  2:{ cbn [ivs_covered]. split; [|split; [|exact I]].
      - intros x Hx. apply H_fp_stack. lia.
      - intros x Hx. eapply (H_fp_meta0 st st0 m lo (bv_unsigned sp) g); [exact MR | exact MSL | symmetry; exact ER
        | lia]. }
  finish.
Qed.

Lemma fw_tocall : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    F fc (m : word -> option byte) (st : mstate) (g : aptr) (idx : Z),
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m -> meta_slot st g ->
  0 <= m_freed mr < 2^32 -> 0 <= m_avail mr < 2^32 -> 0 <= m_last_idx mr < 32 -> 0 <= idx <= m_last_idx mr ->
  Z.testbit (m_freed mr) idx = false -> Z.testbit (m_avail mr) idx = false ->
  (m_freed mr = 0 \/ Z.lor (m_freed mr) (m_avail mr) + bit idx = mask_upto (m_last_idx mr)) ->
  evt segs (fun ms' => exists x2 x3 x4 x5 x6 x7,
       ms' = MS (mkR (Z_to_bv 64 (za + 0x174)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0
                     (Z_to_bv 64 (conc st g)) (Z_to_bv 64 idx) x2 x3 x4 x5 x6 x7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 s_nontrivial_free) fc None m
                (seg_rom segs))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 idx) a0
               (wz (conc st g)) (Z_to_bv 64 (conc st g + 28)) (wz (sxv (2 ^ idx)))
               (wz (sxv (2 ^ (m_last_idx mr + 1) - 1)))
               (Z_to_bv 64 (za + 0x100 + hi20 (s___libc_p3 - (za + 0x100)) * 4096)) a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x104)) fc None m (seg_rom segs)).
Proof using rc RMREP ZCA ZOK H_meta_bounds H_meta_chunk H_need_locks.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @ZCA; @ZOK; @H_meta_bounds; @H_meta_chunk; @H_need_locks]).
  intros until idx. intros mr MR MI MSL HF HA HL HI TF TA HNT.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st _ g MR MSL) as (GB0 & GB1 & GB2 & GB4 & _).
  pose proof (H_meta_chunk st m g MR MSL) as MM. fold mr in MM. unfold meta_cells in MM.
  set (gw := wz (conc st g)) in *. assert (HG : bv_unsigned gw = conc st g) by (subst gw; apply wz_unsigned; lia).
  rewrite <- HG in MM.
  replace (Z_to_bv 64 (conc st g + 28)) with (Z_to_bv 64 (bv_unsigned gw + 28)) by (rewrite HG; reflexivity).
  replace (Z_to_bv 64 (conc st g)) with gw by (rewrite <- HG; symmetry; apply Z_to_bv_bv_unsigned).
  clearbody gw.
  pose proof (H_need_locks st m MR) as NL.
  pose proof (sxv_range (2 ^ idx)) as RS. pose proof (sxv_range (m_freed mr)) as RF.
  pose proof (sxv_range (m_avail mr)) as RA'.
  pose proof (sxv_range (2 ^ (m_last_idx mr + 1) - 1)) as RALL.
  atop_facts.
  step. step. rewrite !sx32_wz_sxv by lia.
  step. rewrite (wz_unsigned (sxv (m_freed mr))), (wz_unsigned (sxv (m_avail mr))) by assumption.
  rewrite (Z.lor_comm (sxv (m_avail mr)) (sxv (m_freed mr))).
  pose proof (lor_range64 (sxv (m_freed mr)) (sxv (m_avail mr)) RF RA') as RL.
  step. rewrite (wz_unsigned (sxv (2 ^ idx))) by assumption.
  rewrite (Z.land_comm _ (sxv (2 ^ idx))).
  rewrite (free_assert_ok (m_freed mr) (m_avail mr) idx) by (assumption || lia).
  step. if_true. st1.
  step. if_cases K2; zify_cond K2.
  -
    st1. if_cases K4; zify_cond K4.
    2:{ exfalso. first [apply K4; reflexivity | rewrite wz_unsigned in K4 by lia; lia]. }
    st1. st1.
    apply evt_done. do 6 eexists. reflexivity.
  -
    step. rewrite (wz_unsigned (sxv (2 ^ idx))) by assumption.
    rewrite (Z.add_comm (Z.lor _ _) (sxv (2 ^ idx))). rewrite addw_word.
    pose proof (sxv_range (sxv (2 ^ idx) + Z.lor (sxv (m_freed mr)) (sxv (m_avail mr)))) as RSUM.
    step. if_cases K3; zify_cond K3.
    + st1. if_cases K4; zify_cond K4.
      2:{ exfalso. first [apply K4; reflexivity | rewrite wz_unsigned in K4 by lia; lia]. }
      st1. st1.
      apply evt_done. do 6 eexists. reflexivity.
    + exfalso. destruct HNT as [Hz|Hall].
      * apply K2. rewrite ?wz_unsigned by apply sxv_range. rewrite Hz. reflexivity.
      * apply K3. rewrite ?wz_unsigned by apply sxv_range.
        apply (proj2 (free_all_test (m_freed mr) (m_avail mr) idx (m_last_idx mr) ltac:(lia) ltac:(lia) ltac:(lia)
                        ltac:(lia))).
        unfold bit, mask_upto in Hall. exact Hall.
Qed.

(** The thread pointer's value [RATP] and the stack guard's address [RSSP] are parameters; [H_ord] holds the order
    facts of the address parameters (one boolean, which a link proves by computation). *)
Variables (RATP RSSP : Z).
Hypothesis H_ord : (164 <=? RATP) && (RATP <=? ATOP_MIN) && (0 <=? s___malloc_lock) && (s___malloc_lock <? 2^64)
  && (0 <=? RSSP) && (RSSP <? 2^64) && (0 <=? s___malloc_context) && (s___malloc_context + 928 <=? ATOP_MIN)
  && (IMG_LO <=? s___malloc_context) && (s___malloc_context + 928 <=? SEG_TOP) = true.
(* [H_ord] as Props, once for all the walks below *)
Lemma fw_ord : 164 <= RATP /\ RATP <= ATOP_MIN /\ 0 <= s___malloc_lock /\ s___malloc_lock < 2^64 /\ 0 <= RSSP
  /\ RSSP < 2^64 /\ 0 <= s___malloc_context /\ s___malloc_context + 928 <= ATOP_MIN
  /\ IMG_LO <= s___malloc_context /\ s___malloc_context + 928 <= SEG_TOP.
Proof using H_ord.
  ltac2:(PinC.pin_clear [@RATP; @s___malloc_lock; @RSSP; @s___malloc_context; @IMG_LO; @SEG_TOP; @H_ord]).
  pose proof H_ord as RT. rewrite !andb_true_iff in RT.
  destruct RT as [[[[[[[[[R1 R2] R3] R4] R5] R6] R7] R8] R9] R10].
  apply Z.leb_le in R1, R2, R3, R5, R7, R8, R9, R10. apply Z.ltb_lt in R4, R6.
  repeat split; assumption.
Qed.

(** Module RF_free_C's lemmas, over the code hypothesis.  __unlock's contract (Prog/__unlock_c.v's runlock_c),
    ___errno_location's contract and the kit's frame-and-errno transport are hypotheses, and so is the lock word of
    rmrep's globals. *)
Local Ltac ord_facts := pose proof fw_ord as (RT1 & RT2 & RT3 & RT4 & _); unfold ATOP_MIN in RT2.
Hypothesis H_lock : forall st m, RMREP st m -> rw_cells segs m s___malloc_lock [C4 (wz 0)].
Hypothesis H_transport_frame_errno : forall st m m' (sp : Z),
  RMREP st m -> munch [(sp - 48, sp); (RATP - 164, RATP - 160)]%Z m m' -> wmono segs m m' -> ATOP <= sp - 48 ->
  RMREP st m'.
Hypothesis H_unlock : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m,
  bv_unsigned a0 = s___malloc_lock ->
  rw_cells segs m (bv_unsigned a0) [C4 (wz 0)] ->
  evt segs (runlock.runlock_post segs ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s___unlock) fc None m (seg_rom segs)).
(* ___errno_location's contract, a callee's: from the call it returns to ra with a0 the thread's errno address, the
   other registers and the memory as they were *)
Hypothesis H_errno : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m,
  evt segs (fun ms' => exists a0' pc',
                ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                              t5 t6) F pc' fc None m (seg_rom segs)
                /\ a0' = Z_to_bv 64 (errno_addr tp) /\ pc' = ret_pc ra)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s____errno_location) fc None m (seg_rom segs)).
(* From here a step takes the code hypotheses of the function the pc is in (SymRet's mpc and with_code). *)
Local Ltac MachineStepsAndNumberGoals.Step.step ::= apply (evtF_evt segs allF); mpc; pcnorm; with_code ltac:(fun CA OK
  => sstep8_1 CA OK);
  apply evt_evtF_allF.

Definition p10_rffin_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (W : list (Z * Z)) (m : word -> option byte) (st : mstate) (errv : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch W m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (errno_addr tp) [C4 errv]
    /\ RMREP st m'.

Lemma fw_fin0 : forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra bw
    q0 q1 : word) F fc (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  RMREP st m -> mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  stk segs m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  evt segs (p10_rffin_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
              [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m st errv)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 q0 q1 bw (wz 0) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x174)) fc None m (seg_rom segs)).
Proof using rc RMREP ZCA ZOK H_ord H_lock H_unlock H_transport_high.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @ZCA; @ZOK; @H_ord; @H_lock; @H_unlock; @H_transport_high]).
  intros until errv. intros TP MR MI FR ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (H_lock st m MR) as LK.
  ord_facts.
  atop_facts. subst tp.
  rewrite (unsigned_lit RATP) in ERR by lia.
  st1. st1. st1. st1.
  st1.
  eapply evt_cut.
  { eapply H_unlock; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  st1. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP st mX)
      by (eapply H_transport_high; [exact MR | exact MU | exact WM | intros l h [E|[]]; inversion E; subst; atop_facts;
          lia]) end.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold p10_rffin_post. do 16 eexists. split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [| exact MR2].
  rewrite (unsigned_lit RATP) by lia. exact ERR.
Qed.

Definition p10_rfmun_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (junk : list byte) (m : word -> option byte) (st : mstate) (errv bw lw : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 (za + 0x1a4)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw bw lw a2 a3 a4 a5
                  a6 a7 (Z_to_bv 64 (errno_addr tp)) (sx32 errv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s___munmap) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -48)
    /\ rw_cells segs m' (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rw_cells segs m' (errno_addr tp) [C4 errv]
    /\ RMREP st m'.

Lemma fw_tomunmap : forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra
    bw q0 q1 : word) F fc (m : word -> option byte) (junk : list byte) (lo len : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  RMREP st m -> mem_inv segs m -> 0 < len < 2^64 ->
  rw_cells segs m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  stk segs m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  evt segs (p10_rfmun_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo junk m st errv bw (wz len))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 q0 q1 bw (wz len) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x174)) fc None m (seg_rom segs)).
Proof using rc RMREP ZCA ZOK H_ord H_lock H_unlock H_errno H_transport_high.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @ZCA; @ZOK; @H_ord; @H_lock; @H_unlock; @H_errno; @H_transport_high]).
  intros until errv. intros TP MR MI HL FR ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (H_lock st m MR) as LK.
  ord_facts.
  atop_facts. subst tp.
  rewrite (unsigned_lit RATP) in ERR by lia.
  st1. st1. st1. st1.
  st1.
  eapply evt_cut.
  { eapply H_unlock; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  st1. if_cases K; zify_cond K. { exfalso. rewrite wz_unsigned in K by lia. lia. }
  st1.
  eapply evt_cut; [eapply H_errno|].
  intros ms' (a0' & pc' & -> & -> & ->).
  rewrite (unsigned_lit RATP) by lia.
  apply (evtF_evt segs allF). ret_norm. apply evt_evtF_allF.
  st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP st mX)
      by (eapply H_transport_high; [exact MR | exact MU | exact WM | intros l h [E|[]]; inversion E; subst; atop_facts;
          lia]) end.
  apply evt_done. unfold p10_rfmun_post. do 14 eexists.
  split; [rewrite (unsigned_lit RATP) by lia; cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [rewrite (unsigned_lit RATP) by lia; exact ERR| exact MR2].
Qed.

Lemma fw_fin1 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1
    ra ew bw lw e' : word) F fc (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  RMREP st m -> mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  le4 ew = le4 errv ->
  rw_cells segs m (errno_addr tp) [C4 e'] ->
  stk segs m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  evt segs (p10_rffin_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
              [(bv_unsigned sp - 48, bv_unsigned sp); (RATP - 164, RATP - 160)]%Z m st errv)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (errno_addr tp)) ew s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x1a4)) fc
          None m (seg_rom segs)).
Proof using rc RMREP ZCA ZOK H_ord H_transport_frame_errno.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @ZCA; @ZOK; @H_ord; @H_transport_frame_errno]).
  intros until errv. intros TP MR MI FR EW ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (RATP - 164, RATP - 160)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  ord_facts.
  atop_facts. subst tp.
  rewrite (unsigned_lit RATP) in ERR by lia.
  rewrite (unsigned_lit RATP) by lia.
  st1.
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP st mX) by (eapply (H_transport_frame_errno st m mX (bv_unsigned sp)); [exact MR | exact MU
                                   | exact WM | atop_facts; lia]) end.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold p10_rffin_post. do 16 eexists. split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [| exact MR2].
  rewrite (unsigned_lit RATP) by lia.
  eapply rw_cells_congr; [| | | exact ERR]; [cbn [cells_bytes cbytes app]; rewrite EW; reflexivity| reflexivity
                                            | cbn; tauto].
Qed.

(** RF_ntf_A.v's lemmas (nontrivial_free), over nontrivial_free's code hypothesis.  The regions' well-formedness
    [RWF] is a parameter; the guard word, the context's head cells and [RWF] are projections of RMREP; the kit's
    theorems are hypotheses with the kit's statements. *)
Variable RWF : mstate -> Prop.
Local Ltac ord2_facts := pose proof fw_ord as (_ & _ & _ & _ & RS1 & RS2 & RC1 & RC2 & RC3 & RC4);
  unfold ATOP_MIN in RC2.
Local Ltac SymAmo.amo_rng ::= first [ apply rng_allF; lia | assumption ].
Hypothesis H_guard : forall st m, RMREP st m -> rw_cells segs m RSSP [C8 CAN].
Hypothesis H_wf : forall st m, RMREP st m -> RWF st.
Hypothesis H_area_conc : forall st a ar, RWF st -> (s_areas st) !! a = Some ar ->
  exists r, (s_regions st) !! (fst a) = Some r /\ conc st a = r_base r + snd a
            /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0 /\ r_kind r <> RKGroup
            /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP.
Hypothesis H_ctx_head : forall st m, RMREP st m ->
  rw_cells segs m s___malloc_context (C8 (wz (SECRET * c_init_done (ctx st))) :: tl (ctx_head_cells st)).
Hypothesis H_fp_meta : forall st m lo sp q a, RMREP st m -> meta_slot st q ->
  conc st q <= a < conc st q + 40 -> RFP st lo sp a.
Hypothesis H_fp_ctx : forall st lo sp a, s___malloc_context <= a < s___malloc_context + 928 -> RFP st lo sp a.
Hypothesis H_ctx_frameW : forall st st' m m' W, RMREP st m -> munch W m m' -> wmono segs m m' ->
  s_regions st' = s_regions st -> s_metas st' = s_metas st -> s_areas st' = s_areas st -> s_groups st' = s_groups st ->
  s_shadow st' = s_shadow st -> (s_atop st', s_secret st', s_reserved st') = (s_atop st, s_secret st, s_reserved st) ->
  (forall lo hi, In (lo, hi) W -> s___malloc_context <= lo /\ hi <= s___malloc_context + 928) ->
  (rw_cells segs m' s___malloc_context (C8 (wz (SECRET * c_init_done (ctx st'))) :: tl (ctx_head_cells st'))
   \/ (C8 (wz (SECRET * c_init_done (ctx st'))) :: tl (ctx_head_cells st')
         = C8 (wz (SECRET * c_init_done (ctx st))) :: tl (ctx_head_cells st)
       /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 80 <= lo \/ hi <= s___malloc_context)) ->
  (u64arr segs m' (s___malloc_context + 80) (actives st') \/ (actives st' = actives st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 464 <= lo \/ hi <= s___malloc_context + 80)) ->
  (u64arr segs m' (s___malloc_context + 464) (usages st') \/ (usages st' = usages st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 848 <= lo \/ hi <= s___malloc_context + 464)) ->
  (u8arr segs m' (s___malloc_context + 848) (unmap_seqs st') \/ (unmap_seqs st' = unmap_seqs st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 880 <= lo \/ hi <= s___malloc_context + 848)) ->
  (u8arr segs m' (s___malloc_context + 880) (bouncess st') \/ (bouncess st' = bouncess st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 912 <= lo \/ hi <= s___malloc_context + 880)) ->
  (rw_cells segs m' (s___malloc_context + 912) (ctx_tail_cells st') \/ (ctx_tail_cells st' = ctx_tail_cells st
     /\ forall lo hi, In (lo, hi) W -> s___malloc_context + 928 <= lo \/ hi <= s___malloc_context + 912)) ->
  RMREP st' m'.
(* RF_ntf_A.v's rmeta_open, rmeta_close and rmeta_chunk over segs and the kit hypotheses *)
Local Ltac fw_meta_open cq MUq WMq :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(cq, cq + 40)]%Z mX) as MUq;
    pose proof (wmono_refl segs mX) as WMq end.
Local Ltac fw_meta_close MRold MSq MUq WMq CH st' MRnew :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : RMREP st' mX)
      by (eapply H_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear MUq WMq CH end.
Local Ltac fw_meta_chunk MR MSq CH :=
  pose proof (H_meta_chunk _ _ _ MR MSq) as CH;
  rewrite ?meta_cells_put_meta in CH; unfold meta_cells in CH;
  rewrite ?get_meta_rec_put_same in CH;
  rewrite ?conc_put_meta, ?pw_put_meta in CH;
  cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta_word meta0
       m_set_prev m_set_next m_set_mem m_set_avail m_set_freed Z.mul Z.add] in CH;
  rewrite ?meta_word_meta0 in CH; unfold pw in CH; cbn [oconc] in CH; unfold wz in CH.

(* The post at nontrivial_free's return is a kit definition (rntf_ret_post): a Variable here, with its defining
   equation over the kit's Variables. *)
Variable RRETP : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> bvmap 5 word -> bv 32 -> Z -> mstate -> (word -> option byte) -> mstate -> word -> word ->
  machine_state -> Prop.
Hypothesis H_rretp : RRETP = fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (a0v a1v : word) =>
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1v a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ RMREP st' m'.

Lemma fw_ntf_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 : word) F fc (m0 m : word -> option byte) (W : list (Z * Z)) (junk : list byte) (raw s0o s1o s2o s3o : word)
    st st' (lo : Z),
  RMREP st' m -> mem_inv segs m ->
  s1 = Z_to_bv 64 RSSP ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  munch ((bv_unsigned sp - 96, bv_unsigned sp) :: W) m0 m -> wmono segs m0 m ->
  ivs_covered (RFP st lo (bv_unsigned sp)) W ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m0 st' a2 a1)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x3a8)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov H_fp_stack RRETP H_rretp.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard; @H_transport_high;
    @H_munch_cov; @H_fp_stack; @RRETP; @H_rretp]).
  intros until lo. intros MR' MI S1 FR ST LO LOLE MU WM COV.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_guard st' m MR') as GUARD.
  ord2_facts. atop_facts. subst s1.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)]%Z m) as MUs. pose proof (wmono_refl segs m) as WMs.
  st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP st' mX)
      by (eapply H_transport_high; [exact MR' | exact MUs | exact WMs | intros l h [E|[]]; inversion E; subst;
          atop_facts; lia]) end.
  clear MR' MUs WMs.
  release_frame FR ST (bv_unsigned sp).
  apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [|exact WM|].
  2:{ cbn [ivs_covered]. split; [|exact COV]. intros x Hx. apply H_fp_stack. lia. }
  rewrite H_rretp. finish.
Qed.

Lemma fw_ntf_aor : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st (g : aptr) (i lo : Z),
  RMREP st m -> mem_inv segs m -> meta_slot st g ->
  a1 = wz (sxv (2 ^ i)) -> 0 <= i < 32 ->
  s1 = Z_to_bv 64 RSSP ->
  0 <= m_freed (get_meta_rec st g) < 2^32 ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m (aor_st st g i) (wz 0) (wz 0))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (Z_to_bv 64 (conc st g + 28))
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x380)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES RWF RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov H_fp_stack H_wf
    H_area_conc H_meta_chunk H_put_meta_frame H_fp_meta RRETP H_rretp.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @RWF; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard; @H_transport_high;
    @H_munch_cov; @H_fp_stack; @H_wf; @H_area_conc; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta; @RRETP; @H_rretp]).
  intros until lo. intros MR MI MSL A1 HI S1 HF FR ST LO LOLE.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st g, conc st g + 40)]%Z m) as MU.
  pose proof (munch_refl [(conc st g, conc st g + META_SIZE)]%Z m) as MUg. unfold META_SIZE in MUg.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_wf st m MR) as WF. pose proof MSL as MS0. destruct MS0 as (ar0 & arr0 & k0 & Har0 & Hk0 & Eg0).
  destruct (H_area_conc st ar0 arr0 WF Har0) as (ra0 & Hra0 & Ca0 & Sa00 & Sa01 & SaL0 & NK0 & RB00 & RBAL0 & RBC0).
  assert (HGA : conc st g = conc st ar0 + (24 + 40 * k0)) by (rewrite Eg0, conc_aadd by (rewrite Hra0; eauto);
    reflexivity).
  unfold NSLOTS in *. atop_facts.
  assert (GB : 0 <= conc st g /\ conc st g + 40 <= lo) by lia.
  pose proof (H_meta_chunk st m g MR MSL) as MM. unfold meta_cells in MM.
  set (mr := get_meta_rec st g) in *.
  pose proof (sxv_range (2 ^ i)) as RS. pose proof (sxv_range (m_freed mr)) as RF.
  assert (AL4 : (conc st g + 28) mod 4 = 0) by (rewrite HGA, Ca0; Z.div_mod_to_equations; lia).
  subst a1.
  st1. rewrite sx32_wz_sxv by lia. st1.
  st1. rewrite ?sx32_wz_sxv by lia.
  st1. if_false.
  st1.
  st1. if_false.
  st1. rewrite ?MallocKit_B.sextw_sxv0, ?MallocKit_B.sextw_sxv1. st1. if_false.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  assert (MR' : RMREP (aor_st st g i) mX) end.
  { unfold aor_st. rewrite upd_meta_put. eapply H_put_meta_frame; [exact MR | exact MSL | exact MUg | exact WM |].
    eapply rw_cells_congr; [ | | | exact MM].
    - unfold meta_cells. cbn [cells_bytes cbytes m_set_freed m_prev m_next m_mem m_avail m_freed meta_word m_last_idx
        m_freeable m_sizeclass m_maplen].
      rewrite (Z.lor_comm (sxv (m_freed mr)) (sxv (2 ^ i))).
      rewrite (MallocKit_B.le4_lor_sxv (m_freed mr) (2 ^ i)); [reflexivity | lia |].
      split; [apply Z.pow_nonneg; p10_zl | apply Z.pow_lt_mono_r; p10_zl].
    - reflexivity.
    - cbn. ftauto. }
  clear MUg MM.
  st1. st1.
  eapply fw_ntf_ret; [exact MR' | assumption | exact S1 | exact FR | exact ST | atop_facts; lia | lia | exact MU
                     | exact WM |].
  cbn [ivs_covered]. split; [|exact I]. intros x Hx. eapply H_fp_meta; [exact MR | exact MSL | lia].
Qed.

Lemma fw_frame_remerge : forall m A (j0 : list byte) (z1 z2 z3 z4 z5 : word) rest,
  rw_cells segs m A (CB 8 j0 :: C8 z1 :: C8 z2 :: C8 z3 :: C8 z4 :: C8 z5 :: rest) ->
  rw_cells segs m A (CB 48 (j0 ++ le8 z1 ++ le8 z2 ++ le8 z3 ++ le8 z4 ++ le8 z5) :: rest).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A j0 z1 z2 z3 z4 z5 rest H. pose proof H as [[WF _] _]. destruct WF as [L0 WFr]. cbn in L0.
  eapply rw_cells_congr; [| | | exact H].
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
  - reflexivity.
  - split; [| destruct WFr as (_ & _ & _ & _ & _ & X); exact X]. cbn [cell_wf].
    rewrite !length_app, !length_le8, L0. reflexivity.
Qed.

Lemma fw_ntf_fm : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st (g : aptr) (lo : Z),
  RMREP st m -> mem_inv segs m -> meta_slot st g ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m (MallocKit_B.fm_st st g) a2 a1)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1 a2 a3 a4 a5 a6
               a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x2e4)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov
    H_fp_stack H_meta_bounds H_meta_chunk H_put_meta_frame H_fp_meta H_ctx_head H_fp_ctx H_ctx_frameW RRETP H_rretp.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard;
    @H_transport_high; @H_munch_cov; @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta;
    @H_ctx_head; @H_fp_ctx; @H_ctx_frameW; @RRETP; @H_rretp]).
  intros until lo. intros MR MI MSL FMF S1 FR ST LO LOLE.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st g, conc st g + 40);
    (s___malloc_context, s___malloc_context + 928)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st m g MR MSL) as GB.
  pose proof FR as [[[LJ _] _] _]. cbn in LJ.
  ord2_facts. atop_facts.
  fw_meta_chunk MR MSL CH.
  pose proof (H_ctx_head st m MR) as C1. unfold ctx_head_cells in C1. cbn [tl] in C1.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)]%Z m) as MUs.
  st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRf : RMREP st mX)
      by (eapply H_transport_high; [exact MR | exact MUs | exact WM | intros l h [E|[]]; inversion E; subst;
          atop_facts; lia]) end.
  clear MUs.
  fw_meta_open (conc st g) MUg WMg.
  st1. st1.
  st1. st1.
  st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  lazymatch type of CH with rw_cells _ _ ?A [?c0; ?c1; ?c2; C4 ?va; C4 ?vf; ?c5] =>
    assert (CH' : rw_cells segs mX A [c0; c1; c2; CB 8 (le4 va ++ le4 vf); c5])
      by (eapply rw_cells_congr; [ | | | exact CH]; [cbn [cells_bytes cbytes app]; rewrite <- ?app_assoc; reflexivity
          | reflexivity | cbn -[le4 app]; rewrite ?length_app, ?length_le4; cbn; ftauto]);
    clear CH; rename CH' into CH
  end end.
  st1. st1.
  st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
  lazymatch type of CH with rw_cells _ _ ?A [?c0; ?c1; ?c2; C8 ?z; ?c5] =>
    assert (CH' : rw_cells segs mX A [c0; c1; c2; C4 (wz 0); C4 (wz 0); c5])
      by (eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear CH; rename CH' into CH
  end end.
  fw_meta_close MRf MSL MUg WMg CH (put_meta g meta0 st) MR0.
  set (st0 := put_meta g meta0 st) in MR0.
  assert (MSL0 : meta_slot st0 g) by (apply meta_slot_put_meta; exact MSL).
  fw_meta_chunk MR0 MSL0 CH0.
  st1. st1. if_cases K1; zify_cond K1. 2:{ exfalso. apply K1. reflexivity. }
  st1. st1. if_cases K2; zify_cond K2. 2:{ exfalso. apply K2. reflexivity. }
  clear CH0 K1 K2.
  st1. destruct (c_free_meta_head (ctx st)) as [head|] eqn:FMH.
  -
    destruct (FMF head FMH) as (NEh & MSh & pv & Hpv & NEp & MSp).
    pose proof (H_meta_bounds st m head MR MSh) as HB. pose proof (H_meta_bounds st m pv MR MSp) as PB.
    unfold pw, wz; cbn [oconc]. st1. if_cases K; zify_cond K. { exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MR0 MSL0 CH.
    st1.
    fw_meta_close MR0 MSL0 MUg WMg CH (put_meta g (m_set_next (Some head) meta0) st0) MRa.
    set (stA := put_meta g (m_set_next (Some head) meta0) st0) in MRa.
    assert (MSha : meta_slot stA head) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSh).
    assert (MSga : meta_slot stA g) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSL).
    assert (MSpa : meta_slot stA pv) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSp).
    fw_meta_chunk MRa MSha CHh. rewrite get_meta_rec_put_other in CHh by exact NEh.
    unfold st0 in CHh. rewrite get_meta_rec_put_other in CHh by exact NEh. rewrite Hpv in CHh. cbn [oconc] in CHh.
    st1.
    clear CHh.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MRa MSga CH.
    st1.
    fw_meta_close MRa MSga MUg WMg CH (put_meta g (m_set_prev (Some pv) (m_set_next (Some head) meta0)) stA) MR1.
    unfold stA in MR1. rewrite put_meta_put_meta_same in MR1. clear MRa MSha MSga MSpa stA.
    set (st1 := put_meta g (m_set_prev (Some pv) (m_set_next (Some head) meta0)) st0) in MR1.
    assert (MSh1 : meta_slot st1 head) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSh).
    assert (MSg1 : meta_slot st1 g) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSL).
    assert (MSp1 : meta_slot st1 pv) by (apply meta_slot_put_meta, meta_slot_put_meta; exact MSp).
    munch_grow MU (conc st pv, conc st pv + 40). munch_grow MU (conc st head, conc st head + 40).
    fw_meta_open (conc st pv) MUp WMp.
    fw_meta_chunk MR1 MSp1 CH. unfold st1, st0 in CH. rewrite !get_meta_rec_put_other in CH by (exact NEp).
    st1.
    fw_meta_close MR1 MSp1 MUp WMp CH (put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) MR2.
    set (st2 := put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) in MR2.
    assert (MSh2 : meta_slot st2 head) by (apply meta_slot_put_meta; exact MSh1).
    assert (MSg2 : meta_slot st2 g) by (apply meta_slot_put_meta; exact MSg1).
    fw_meta_chunk MR2 MSg2 CH. unfold st2 in CH.
    rewrite get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    unfold st1 in CH. rewrite get_meta_rec_put_same in CH.
    cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen meta_word meta0 m_set_prev
         m_set_next Z.mul Z.add oconc] in CH.
    st1. clear CH.
    fw_meta_open (conc st head) MUh WMh.
    fw_meta_chunk MR2 MSh2 CH.
    st1.
    fw_meta_close MR2 MSh2 MUh WMh CH (put_meta head (m_set_prev (Some g) (get_meta_rec st2 head)) st2) MR3.
    assert (EQ3 : MallocKit_B.fm_st st g = put_meta head (m_set_prev (Some g) (get_meta_rec st2 head)) st2).
    { unfold MallocKit_B.fm_st, MallocKit_B.queue_st. cbn [get_head]. rewrite ctx_put_meta, FMH.
      unfold MallocKit_B.fm_link.
      rewrite !upd_meta_put. rewrite (get_meta_rec_put_other st g meta0 head NEh), Hpv. cbn iota. rewrite !upd_meta_put.
      rewrite get_meta_rec_put_same.
      rewrite (get_meta_rec_put_other (put_meta g meta0 st) g _ pv NEp).
      rewrite (get_meta_rec_put_other st g meta0 pv NEp).
      reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3.
    st1.
    lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -96) _ |- _ =>
      apply fw_frame_remerge in H; rename H into FR' end.
    eapply fw_ntf_ret; [exact MR3 | assumption | exact S1 | exact FR' | exact ST | atop_facts; lia | lia | exact MU
                       | exact WM |].
    cbn [ivs_covered]. repeat split; intros x Hx.
    + eapply H_fp_meta; [exact MR | exact MSh | lia].
    + eapply H_fp_meta; [exact MR | exact MSp | lia].
    + eapply H_fp_meta; [exact MR | exact MSL | lia].
    + apply H_fp_ctx. lia.
  -
    unfold pw, wz; cbn [oconc]. st1. if_cases K; zify_cond K. 2:{ exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MR0 MSL0 CH.
    st1. st1.
    fw_meta_close MR0 MSL0 MUg WMg CH (put_meta g (m_set_prev (Some g) (m_set_next (Some g) meta0)) st0) MRb.
    set (stB := put_meta g (m_set_prev (Some g) (m_set_next (Some g) meta0)) st0) in MRb.
    clear C1. pose proof (H_ctx_head stB _ MRb) as C1. unfold ctx_head_cells in C1. cbn [tl] in C1.
    rewrite FMH in C1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(s___malloc_context + 16, s___malloc_context + 24)]%Z mX) as MUc;
      pose proof (wmono_refl segs mX) as WMc end.
    st1. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR3 : RMREP (set_head LFree (Some g) stB) mX) end.
    { eapply (H_ctx_frameW stB _ _ _ _ MRb MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. lia.
      - left. unfold ctx_head_cells. cbn [tl ctx set_head upd_ctx s_ctx set_free_meta_head c_secret c_init_done
          c_mmap_counter c_free_meta_head c_avail_meta c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift
          c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        unfold pw at 4. cbn [oconc]. unfold wz at 4. exact C1.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. lia. }
    clear MUc WMc C1.
    assert (EQ3 : MallocKit_B.fm_st st g = set_head LFree (Some g) stB).
    { unfold MallocKit_B.fm_st, MallocKit_B.queue_st. cbn [get_head]. rewrite ctx_put_meta, FMH.
      unfold MallocKit_B.fm_single. rewrite upd_meta_put. fold st0. rewrite get_meta_rec_put_same. reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3.
    st1.
    lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -96) _ |- _ =>
      apply fw_frame_remerge in H; rename H into FR' end.
    eapply fw_ntf_ret; [exact MR3 | assumption | exact S1 | exact FR' | exact ST | atop_facts; lia | lia | exact MU
                       | exact WM |].
    cbn [ivs_covered]. repeat split; intros x Hx.
    + eapply H_fp_meta; [exact MR | exact MSL | lia].
    + apply H_fp_ctx. lia.
Qed.

(** RF_ntf_C.v's queue path (nontrivial_free), over nontrivial_free's code hypothesis.  The active-list array is a
    projection of RMREP; the kit's set_active theorem and rconc_meta_inj are hypotheses with the kit's statements. *)
Hypothesis H_actives : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 80) (actives st).
Hypothesis H_set_active : forall st m sc v,
  RMREP st m -> 0 <= sc < 48 ->
  RMREP (set_active sc v st) (write_to_mem m (wa (s___malloc_context + 80 + 8 * sc)) (le8 (pw st v))).
Hypothesis H_conc_inj : forall st m g q, RMREP st m -> meta_slot st g -> meta_slot st q ->
  conc st q = conc st g -> q = g.
(* RF_ntf_C.v's rmeta_close2 over segs and the kit hypotheses *)
Local Ltac fw_meta_close2 MRold MSq MUq WMq CH st' MRnew E1 E2 :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : RMREP st' mX)
      by (eapply H_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH];
          [ unfold meta_cells; unfold pw; cbn [oconc m_prev m_next m_mem m_avail m_freed meta_word m_last_idx
              m_freeable m_sizeclass m_maplen m_set_prev m_set_next];
            unfold wz; rewrite ?E1, ?E2; cbn [oconc]; reflexivity
          | reflexivity | cbn; ftauto]);
    clear MUq WMq CH end.

Definition p10_rqpath_post (ra sp gp tp s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (st : mstate) (g : aptr) (m : word -> option byte) (st' : mstate)
    (fr : list cell) : machine_state -> Prop :=
  fun ms' => exists a0 a2 a3 a5 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (Z_to_bv 64 (conc st g + 28))
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (s_nontrivial_free + 0x380)) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -96)
    /\ rw_cells segs m' (bv_unsigned sp + -96) fr
    /\ RMREP st' m'.

Lemma fw_ntf_qpath : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (fr : list cell) st (g : aptr) (sc lo : Z),
  RMREP st m -> mem_inv segs m -> meta_slot st g -> 0 <= sc < 48 ->
  (active st sc = None \/ exists q, active st sc = Some q /\ meta_slot st q) ->
  (active st sc <> Some g -> m_next (get_meta_rec st g) = None /\ m_prev (get_meta_rec st g) = None) ->
  qa_facts st sc g ->
  rw_cells segs m (bv_unsigned sp + -96) fr -> cells_size fr = 96%nat ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (p10_rqpath_post ra sp gp tp s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a6 a7 t3 t4 t5 t6 F fc lo st g
              m (qpath_st st sc g) fr)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1
               (Z_to_bv 64 sc) a3 (Z_to_bv 64 (conc st g + 28)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x164)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_munch_cov H_fp_stack H_meta_bounds H_meta_chunk
    H_put_meta_frame H_fp_meta H_fp_ctx H_actives H_set_active H_conc_inj.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_munch_cov;
    @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta; @H_fp_ctx; @H_actives; @H_set_active;
    @H_conc_inj]).
  intros until lo. intros MR MI MSL SC ACT GNP QF FR FRL ST LO LOLE.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st m g MR MSL) as GB.
  ord2_facts. atop_facts.
  st1. st1. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. } clear K0.
  pose proof (u64arr_read segs m _ _ sc _ (wa (s___malloc_context + sc * 8 + 80)) (H_actives st m MR)
    (actives_nth st sc SC) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDA.
  st1. rewrite ?(unsigned_lit sc), ?Z.shiftl_mul_pow2 by p10_zl. change (2 ^ 3) with 8. st1. st1. st1.
  st1. clear RDA.
  st1. if_cases K; zify_cond K.
  {
    assert (HA : active st sc = Some g).
    { destruct ACT as [A0|(q & Aq & MSq)].
      - exfalso. rewrite A0 in K. unfold pw, wz in K; cbn [oconc] in K. rewrite ?unsigned_lit in K by p10_zl. lia.
      - rewrite Aq in K |- *. unfold pw, wz in K; cbn [oconc] in K.
        pose proof (H_meta_bounds st m q MR MSq) as QB. rewrite ?unsigned_lit in K by lia.
        rewrite (H_conc_inj st m g q MR MSL MSq K). reflexivity. }
    unfold qpath_st. rewrite HA, optr_eqb_refl.
    pcn. apply evt_done. unfold p10_rqpath_post. do 5 eexists. split; [cbv delta [mkR]; reflexivity|].
    split; [eapply H_munch_cov; [exact (munch_refl [] m) | exact WM | exact I]|].
    split; [exact WM|]. split; [exact MI|]. split; [exact ST|]. split; [exact FR|exact MR]. }
  assert (HA : active st sc <> Some g).
  { intros E. apply K. rewrite E. unfold pw, wz; cbn [oconc]. rewrite ?unsigned_lit by lia. reflexivity. }
  destruct (GNP HA) as [GN GP].
  assert (QS : qpath_st st sc g = MallocKit_B.queue_st (LActive sc) g st).
  { unfold qpath_st. destruct (active st sc) as [h|]; [|reflexivity].
    replace (optr_eqb (Some h) (Some g)) with false; [reflexivity|]. symmetry. cbn [optr_eqb]. apply aptr_eqb_neq.
    congruence. }
  rewrite QS. clear QS K.
  fw_meta_chunk MR MSL CH. rewrite GN, GP in CH. cbn [oconc] in CH.
  st1. st1. if_cases K; zify_cond K. 2:{ exfalso. apply K. rewrite ?unsigned_lit by lia. reflexivity. } clear K.
  st1. st1. if_cases K; zify_cond K. 2:{ exfalso. apply K. rewrite ?unsigned_lit by lia. reflexivity. } clear K.
  clear CH.
  st1. destruct (active st sc) as [hd|] eqn:HD.
  -
    destruct (QF hd HD ltac:(congruence)) as (MSh & pv & Hpv & NEp & MSp).
    assert (NEh : hd <> g) by congruence.
    pose proof (H_meta_bounds st m hd MR MSh) as HB. pose proof (H_meta_bounds st m pv MR MSp) as PB.
    unfold pw, wz; cbn [oconc]. if_cases K; zify_cond K. { exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st g, conc st g + 40);
      (conc st pv, conc st pv + 40); (conc st hd, conc st hd + 40)]%Z m) as MU.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MR MSL CH. rewrite GN, GP in CH. cbn [oconc] in CH.
    st1.
    fw_meta_close2 MR MSL MUg WMg CH (put_meta g (m_set_next (Some hd) (get_meta_rec st g)) st) MRa GP GN.
    set (stA := put_meta g (m_set_next (Some hd) (get_meta_rec st g)) st) in MRa.
    assert (MSha : meta_slot stA hd) by (apply meta_slot_put_meta; exact MSh).
    assert (MSga : meta_slot stA g) by (apply meta_slot_put_meta; exact MSL).
    fw_meta_chunk MRa MSha CHh. unfold stA in CHh. rewrite get_meta_rec_put_other in CHh by exact NEh.
    rewrite Hpv in CHh. cbn [oconc] in CHh.
    st1. clear CHh.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MRa MSga CH. unfold stA in CH. rewrite ?get_meta_rec_put_same in CH.
    cbn [m_prev m_next m_mem m_avail m_freed meta_word m_set_next] in CH. rewrite ?GP in CH. cbn [oconc] in CH.
    st1.
    fw_meta_close2 MRa MSga MUg WMg CH (put_meta g (m_set_prev (Some pv) (m_set_next (Some hd) (get_meta_rec st g)))
      stA) MR1 GP GN.
    unfold stA in MR1. rewrite put_meta_put_meta_same in MR1. clear MRa MSha MSga stA.
    set (st1 := put_meta g (m_set_prev (Some pv) (m_set_next (Some hd) (get_meta_rec st g))) st) in MR1.
    assert (MSh1 : meta_slot st1 hd) by (apply meta_slot_put_meta; exact MSh).
    assert (MSg1 : meta_slot st1 g) by (apply meta_slot_put_meta; exact MSL).
    assert (MSp1 : meta_slot st1 pv) by (apply meta_slot_put_meta; exact MSp).
    fw_meta_open (conc st pv) MUp WMp.
    fw_meta_chunk MR1 MSp1 CH. unfold st1 in CH. rewrite !get_meta_rec_put_other in CH by (exact NEp).
    st1.
    fw_meta_close2 MR1 MSp1 MUp WMp CH (put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) MR2 GP GN.
    set (st2 := put_meta pv (m_set_next (Some g) (get_meta_rec st pv)) st1) in MR2.
    assert (MSh2 : meta_slot st2 hd) by (apply meta_slot_put_meta; exact MSh1).
    assert (MSg2 : meta_slot st2 g) by (apply meta_slot_put_meta; exact MSg1).
    fw_meta_chunk MR2 MSg2 CH. unfold st2 in CH.
    rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    unfold st1 in CH. rewrite ?get_meta_rec_put_same in CH.
    cbn [m_prev m_next m_mem m_avail m_freed meta_word m_set_prev m_set_next oconc] in CH.
    st1. clear CH. st1.
    fw_meta_open (conc st hd) MUh WMh.
    fw_meta_chunk MR2 MSh2 CH.
    st1.
    fw_meta_close2 MR2 MSh2 MUh WMh CH (put_meta hd (m_set_prev (Some g) (get_meta_rec st2 hd)) st2) MR3 GP GN.
    assert (EQ3 : MallocKit_B.queue_st (LActive sc) g st
                  = put_meta hd (m_set_prev (Some g) (get_meta_rec st2 hd)) st2).
    { unfold MallocKit_B.queue_st. cbn [get_head]. rewrite HD. unfold MallocKit_B.fm_link.
      rewrite !upd_meta_put, Hpv. cbn iota. rewrite !upd_meta_put.
      unfold st2, st1. rewrite (get_meta_rec_put_other st g _ pv NEp). reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3.
    apply evt_done. unfold p10_rqpath_post. do 5 eexists. split; [cbv delta [mkR]; reflexivity|].
    split.
    { apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
      cbn [ivs_covered]. repeat split; intros x Hx.
      + apply H_fp_stack. lia.
      + eapply H_fp_meta; [exact MR | exact MSL | lia].
      + eapply H_fp_meta; [exact MR | exact MSp | lia].
      + eapply H_fp_meta; [exact MR | exact MSh | lia]. }
    split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|exact MR3].
  -
    unfold pw, wz; cbn [oconc]. if_cases K; zify_cond K. 2:{ exfalso. rewrite ?unsigned_lit in K by lia. lia. }
    clear K.
    pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st g, conc st g + 40);
      (s___malloc_context, s___malloc_context + 928)]%Z m) as MU.
    st1.
    fw_meta_open (conc st g) MUg WMg.
    fw_meta_chunk MR MSL CH. rewrite GN, GP in CH. cbn [oconc] in CH.
    st1. st1.
    fw_meta_close2 MR MSL MUg WMg CH (put_meta g (m_set_prev (Some g) (m_set_next (Some g) (get_meta_rec st g))) st)
      MRb GP GN.
    set (stB := put_meta g (m_set_prev (Some g) (m_set_next (Some g) (get_meta_rec st g))) st) in MRb.
    pose proof (H_actives stB _ MRb) as ACTS.
    pose proof (u64arr_store_ok segs _ _ (actives stB) sc (Z_to_bv 64 (s___malloc_context + sc * 8 + 80)) ACTS
                  ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
      replace (write_to_mem mX a bs)
        with (write_to_mem mX (wa (s___malloc_context + 80 + 8 * sc)) (le8 (pw stB (Some g))))
        by (unfold pw, wz; cbn [oconc]; f_equal; unfold wa; f_equal; lia);
      pose proof (H_set_active stB mX sc (Some g) MRb SC) as MR3
    end.
    assert (EQ3 : MallocKit_B.queue_st (LActive sc) g st = set_active sc (Some g) stB).
    { unfold MallocKit_B.queue_st. cbn [get_head]. rewrite HD. unfold MallocKit_B.fm_single. rewrite upd_meta_put.
      reflexivity. }
    rewrite <- EQ3 in MR3. clear EQ3 SOK.
    pose proof FR as [[WFfr _] _]. pose proof (cells_bytes_length _ WFfr) as LFR. rewrite FRL in LFR.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX (wa ?A) ?bs) _) =>
      pose proof (length_le8 (pw stB (Some g))) as L8;
      apply (rw_cells_frame segs mX _ _ A bs) in FR; [|lia|rewrite L8; lia|rewrite L8, FRL; cbn; lia];
      apply (stk_write segs mX _ _ A bs) in ST; [|lia|rewrite L8; lia];
      apply (munch_write _ _ mX A bs) in MU; [|lia|rewrite L8; lia|rewrite L8; cbn [inside]; lia];
      apply (wmono_write segs _ mX (wa A) bs) in WM;
      lazymatch goal with HI : mem_inv segs mX |- _ =>
        apply (mem_inv_store segs mX (wa A) bs) in HI;
        [| rewrite L8; destruct ACTS as [_ AW];
           apply (wr_at_store_ok segs mX _ _ (8 * sc) 8 AW); [lia| rewrite actives_length; lia] ]
      end;
      remember (write_to_mem mX (wa A) bs) as m3 eqn:Em3; clear Em3 L8 ACTS
    end.
    apply evt_done. unfold p10_rqpath_post. do 5 eexists. split; [cbv delta [mkR]; reflexivity|].
    split.
    { apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
      cbn [ivs_covered]. repeat split; intros x Hx.
      + apply H_fp_stack. lia.
      + eapply H_fp_meta; [exact MR | exact MSL | lia].
      + apply H_fp_ctx. lia. }
    split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|exact MR3].
Qed.

(** RF_ntf_D.v's size-class usage update (nontrivial_free).  The usage array is a projection of RMREP; the kit's
    set_usage theorem is a hypothesis with the kit's statement. *)
Hypothesis H_usages : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 464) (usages st).
Hypothesis H_set_usage : forall st m sc v,
  RMREP st m -> 0 <= sc < 48 ->
  RMREP (set_usage sc v st) (write_to_mem m (wa (s___malloc_context + 464 + 8 * sc)) (le8 (wz v))).
(* RF_ntf_E.v's rraw_store_finish over segs, with the context's address a Variable *)
Local Ltac fw_raw_store_finish A bs' FR ST MU WM SOK :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (rw_cells_frame segs mX _ _ A bs') in FR;
      [| lia | rewrite <- L; lia | rewrite <- L; cbn [cells_size csize Nat.add]; lia];
    apply (stk_write segs mX _ _ A bs') in ST; [| lia | rewrite <- L; lia];
    apply (munch_write _ _ mX A bs') in MU; [| lia | rewrite <- L; lia | rewrite <- L; cbn [inside]; lia];
    apply (wmono_write segs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv segs mX |- _ =>
      apply (mem_inv_store segs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.

Definition p10_rfg_post (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (g : aptr)
    (sc W : Z) (fr : list cell) : machine_state -> Prop :=
  fun ms' => exists a3 a4 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) (Z_to_bv 64 sc)
               (wz W) a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (s_nontrivial_free + 0x25c)) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -96)
    /\ rw_cells segs m' (bv_unsigned sp + -96) fr
    /\ RMREP st' m'.

Lemma fw_ntf_fg : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (fr : list cell) st (g : aptr) (lo : Z),
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m -> meta_slot st g ->
  mw_ok mr ->
  (m_sizeclass mr < 48 -> 0 <= usage st (m_sizeclass mr) < 2^64) ->
  rw_cells segs m (bv_unsigned sp + -96) fr -> cells_size fr = 96%nat ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (p10_rfg_post ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 F fc lo st m
               (fg_usage_st st g) g (m_sizeclass mr) (meta_word mr) fr)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x228)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_munch_cov H_fp_stack H_meta_bounds H_meta_chunk
    H_fp_ctx H_usages H_set_usage.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_munch_cov;
    @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_fp_ctx; @H_usages; @H_set_usage]).
  intros until lo. intros mr MR MI MSL MW UR FR FRL ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st m g MR MSL) as GB.
  pose proof (meta_word_range mr MW) as MWR.
  pose proof MW as (LI & FB & SCR & ML).
  pose proof FR as [[WFfr _] _]. pose proof (cells_bytes_length _ WFfr) as LFR. rewrite FRL in LFR.
  ord2_facts. atop_facts.
  assert (MW2 : Z.shiftr (Z.land (Z.shiftl (meta_word mr) 52) 18446744073709551615) 58 = m_sizeclass mr).
  { change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_ones, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by p10_zl. unfold meta_word.
    replace ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr) * 2 ^ 52)
      with ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) * 2^52 + m_maplen mr * 2^64) by lia.
    rewrite Z.mod_add by p10_zl. rewrite Z.mod_small by lia.
    replace ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) * 2 ^ 52)
      with ((m_last_idx mr + 32 * m_freeable mr) * 2^52 + m_sizeclass mr * 2^58) by lia.
    rewrite Z.div_add by p10_zl. rewrite Z.div_small by lia. lia. }
  fw_meta_chunk MR MSL CH. fold mr in CH.
  st1. st1. st1. rewrite MW2. st1. st1. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    clear CH.
    unfold fg_usage_st. fold mr. replace (m_sizeclass mr <? 48) with false by (symmetry; apply Z.ltb_ge; lia).
    pcn. apply evt_done. unfold p10_rfg_post. do 3 eexists. split; [cbv delta [mkR]; reflexivity|].
    split; [eapply H_munch_cov; [exact (munch_refl [] m) | exact (wmono_refl segs m) | exact I]|].
    split; [apply wmono_refl|]. split; [exact MI|]. split; [exact ST|]. split; [exact FR|exact MR].
  - unfold fg_usage_st. fold mr. replace (m_sizeclass mr <? 48) with true by (symmetry; apply Z.ltb_lt; lia).
    specialize (UR ltac:(lia)).
    pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp);
      (s___malloc_context, s___malloc_context + 928)]%Z m) as MU.
    pose proof (wmono_refl segs m) as WM.
    pose proof (u64arr_read segs m _ _ (m_sizeclass mr) _ (wa (s___malloc_context + m_sizeclass mr * 8 + 464))
      (H_usages st m MR) (usages_nth st (m_sizeclass mr) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDU.
    st1. rewrite ?(unsigned_lit (m_sizeclass mr)), ?Z.shiftl_mul_pow2 by p10_zl. change (2 ^ 3) with 8.
    st1.
    st1. clear RDU.
    st1. st1. st1.
    rewrite (fw_usage_sub_word (usage st (m_sizeclass mr)) (meta_word mr)) by lia. rewrite (meta_word_last_idx mr MW).
    pose proof (H_usages st m MR) as USG.
    pose proof (u64arr_store_ok segs _ _ (usages st) (m_sizeclass mr)
                  (Z_to_bv 64 (s___malloc_context + m_sizeclass mr * 8 + 464)) USG
                  ltac:(rewrite usages_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (H_set_usage st mX (m_sizeclass mr) (usage st (m_sizeclass mr) - (m_last_idx mr + 1)) MR
        ltac:(lia)) as MR2 end.
    clear USG.
    (* SOK at the store's address in the form of the Ltac's: a failing exact on two open sums costs 1.3 s *)
    replace (Z_to_bv 64 (s___malloc_context + m_sizeclass mr * 8 + 464))
      with (wa (s___malloc_context + 464 + 8 * m_sizeclass mr)) in SOK by (unfold wa; f_equal; lia).
    fw_raw_store_finish (s___malloc_context + 464 + 8 * m_sizeclass mr)
      (le8 (wz (usage st (m_sizeclass mr) - (m_last_idx mr + 1)))) FR ST MU WM SOK.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (CH' : rw_cells segs mX (conc st g) (meta_cells st mr)) end.
    { pose proof (H_meta_chunk _ _ _ MR2 (meta_slot_set_usage _ _ _ _ MSL)) as X.
      rewrite conc_set_usage, rec_set_usage in X. fold mr in X.
      replace (meta_cells (set_usage (m_sizeclass mr) (usage st (m_sizeclass mr) - (m_last_idx mr + 1)) st) mr)
        with (meta_cells st mr) in X; [exact X|].
      unfold meta_cells, pw. rewrite !oconc_set_usage. reflexivity. }
    clear CH. unfold meta_cells in CH'.
    st1. clear CH'.
    apply evt_done. unfold p10_rfg_post. do 3 eexists. split; [cbv delta [mkR]; reflexivity|].
    split.
    { apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
      cbn [ivs_covered]. repeat split; intros x Hx.
      + apply H_fp_stack. lia.
      + apply H_fp_ctx. lia. }
    split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|exact MR2].
Qed.

(** RF_ntf_E.v's dequeue walks (nontrivial_free).  The kit's group read theorem is a hypothesis with the kit's
    statement. *)
Hypothesis H_group_read : forall st m b gh,
  RMREP st m -> (s_groups st) !! b = Some gh ->
  ov_read_bytes segs m (wa (conc st b)) 8 = Some (le8 (pw st (g_meta gh)))
  /\ exists w8 : byte, ov_read_bytes segs m (wa (conc st b + 8)) 1 = Some [w8]
                       /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.

Definition p10_rat9c_post (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (g : aptr)
    (sc : Z) (fr : list cell) : machine_state -> Prop :=
  fun ms' => exists a3 a4 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g))
               (Z_to_bv 64 (s___malloc_context + sc * 8)) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (s_nontrivial_free + 0x1c4)) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -96)
    /\ rw_cells segs m' (bv_unsigned sp + -96) fr
    /\ RMREP st' m'.

Lemma fw_ntf_deqself : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (fr : list cell) st (g : aptr) (sc lo : Z),
  RMREP st m -> mem_inv segs m -> meta_slot st g -> 0 <= sc < 48 ->
  m_next (get_meta_rec st g) = Some g ->
  rw_cells segs m (bv_unsigned sp + -96) fr -> cells_size fr = 96%nat ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (p10_rat9c_post ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 F fc lo st m
               (deq_mid (LActive sc) g st) g sc fr)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g))
               (Z_to_bv 64 (s___malloc_context + sc * 8)) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x1bc)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_munch_cov H_fp_stack H_fp_ctx H_actives
    H_set_active.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_munch_cov;
    @H_fp_stack; @H_fp_ctx; @H_actives; @H_set_active]).
  intros until lo. intros MR MI MSL SC GN FR FRL ST LO LOLE.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp);
    (s___malloc_context, s___malloc_context + 928)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof FR as [[WFfr _] _]. pose proof (cells_bytes_length _ WFfr) as LFR. rewrite FRL in LFR.
  ord2_facts. atop_facts.
  st1.
  pose proof (H_actives st m MR) as ACTS.
  pose proof (u64arr_store_ok segs _ _ (actives st) sc (Z_to_bv 64 (s___malloc_context + sc * 8 + 80)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (H_set_active st mX sc None MR SC) as MR2 end.
  clear ACTS.
  replace (Z_to_bv 64 (s___malloc_context + sc * 8 + 80))
    with (wa (s___malloc_context + 80 + 8 * sc)) in SOK by (unfold wa; f_equal; lia).
  fw_raw_store_finish (s___malloc_context + 80 + 8 * sc) (le8 (pw st None)) FR ST MU WM SOK.
  assert (EQ : deq_mid (LActive sc) g st = set_active sc None st).
  { unfold deq_mid. rewrite GN, optr_eqb_refl. reflexivity. }
  rewrite EQ.
  apply evt_done. unfold p10_rat9c_post. do 3 eexists. split; [cbv delta [mkR]; reflexivity|].
  split.
  { apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
    cbn [ivs_covered]. repeat split; intros x Hx.
    + apply H_fp_stack. lia.
    + apply H_fp_ctx. lia. }
  split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|exact MR2].
Qed.

Lemma fw_ntf_deq : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte) (fr : list cell) st (g nx pv : aptr) (sc lo : Z),
  RMREP st m -> mem_inv segs m -> meta_slot st g -> 0 <= sc < 48 ->
  m_next (get_meta_rec st g) = Some nx -> m_prev (get_meta_rec st g) = Some pv ->
  nx <> g -> pv <> g -> meta_slot st nx -> meta_slot st pv ->
  (active st sc = None \/ exists q, active st sc = Some q /\ meta_slot st q) ->
  a2 = pw st (active st sc) ->
  rw_cells segs m (bv_unsigned sp + -96) fr -> cells_size fr = 96%nat ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (p10_rat9c_post ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 F fc lo st m
               (deq_mid (LActive sc) g st) g sc fr)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g))
               (Z_to_bv 64 (s___malloc_context + sc * 8)) a2 (Z_to_bv 64 (conc st nx)) a4 a5 a6 a7
               (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x138)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_munch_cov H_fp_stack H_meta_bounds H_meta_chunk
    H_put_meta_frame H_fp_meta H_fp_ctx H_actives H_set_active H_conc_inj.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_munch_cov;
    @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta; @H_fp_ctx; @H_actives; @H_set_active;
    @H_conc_inj]).
  intros until lo. intros MR MI MSL SC GN GP NEn NEp MSn MSp ACT HA2 FR FRL ST LO LOLE.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st m g MR MSL) as GB.
  pose proof (H_meta_bounds st m nx MR MSn) as NB. pose proof (H_meta_bounds st m pv MR MSp) as PB.
  pose proof FR as [[WFfr _] _]. pose proof (cells_bytes_length _ WFfr) as LFR. rewrite FRL in LFR.
  ord2_facts. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st g, conc st g + 40);
    (conc st pv, conc st pv + 40); (conc st nx, conc st nx + 40);
    (s___malloc_context, s___malloc_context + 928)]%Z m) as MU.
  fw_meta_chunk MR MSL CH. rewrite GN, GP in CH. cbn [oconc] in CH.
  st1. clear CH.
  fw_meta_open (conc st pv) MUp WMp.
  fw_meta_chunk MR MSp CH.
  st1.
  fw_meta_close2 MR MSp MUp WMp CH (put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st) MR1 GP GN.
  set (st1 := put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st) in MR1.
  assert (MSg1 : meta_slot st1 g) by (apply meta_slot_put_meta; exact MSL).
  assert (MSn1 : meta_slot st1 nx) by (apply meta_slot_put_meta; exact MSn).
  fw_meta_chunk MR1 MSg1 CH. unfold st1 in CH.
  rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
  rewrite GN, GP in CH. cbn [oconc] in CH.
  st1. st1. clear CH.
  fw_meta_open (conc st nx) MUn WMn.
  fw_meta_chunk MR1 MSn1 CH.
  st1.
  fw_meta_close2 MR1 MSn1 MUn WMn CH (put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1) MR2 GP GN.
  set (st2 := put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1) in MR2.
  assert (MSg2 : meta_slot st2 g) by (apply meta_slot_put_meta; exact MSg1).
  pose proof (u64arr_read segs _ _ _ sc _ (wa (s___malloc_context + sc * 8 + 80)) (H_actives st2 _ MR2)
    (actives_nth st2 sc SC) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDA.
  assert (HACT : active st2 sc = active st sc) by reflexivity. rewrite HACT in RDA.
  assert (HPW : forall q, pw st2 q = pw st q) by (intros [q|]; reflexivity). rewrite HPW in RDA.
  st1. clear RDA.
  assert (EQmid : deq_mid (LActive sc) g st =
                  if optr_eqb (active st sc) (Some g) then set_active sc (Some nx) st2 else st2).
  { unfold deq_mid. rewrite GN, GP. cbn [optr_eqb negb]. rewrite (aptr_eqb_neq nx g NEn). cbn [negb get_head].
    rewrite !upd_meta_put. fold st1. fold st2. rewrite HACT. reflexivity. }
  st1. if_cases K; zify_cond K.
  -
    assert (HA : optr_eqb (active st sc) (Some g) = false).
    { destruct (active st sc) as [q|]; [|reflexivity]. cbn [optr_eqb]. apply aptr_eqb_neq. intros ->. apply K.
      unfold pw, wz; cbn [oconc]. rewrite ?unsigned_lit by lia. reflexivity. }
    rewrite HA in EQmid. rewrite <- EQmid in MR2. subst a2.
    pcn. apply evt_done. unfold p10_rat9c_post. do 3 eexists. split; [cbv delta [mkR]; reflexivity|].
    split.
    { apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
      cbn [ivs_covered]. repeat split; intros x Hx.
      + apply H_fp_stack. lia.
      + eapply H_fp_meta; [exact MR | exact MSL | lia].
      + eapply H_fp_meta; [exact MR | exact MSp | lia].
      + eapply H_fp_meta; [exact MR | exact MSn | lia].
      + apply H_fp_ctx. lia. }
    split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR| exact MR2].
  -
    assert (HA : active st sc = Some g).
    { destruct ACT as [A0|(q & Aq & MSq)].
      - exfalso. rewrite A0 in K. unfold pw, wz in K; cbn [oconc] in K. rewrite ?unsigned_lit in K by p10_zl. lia.
      - rewrite Aq in K |- *. unfold pw, wz in K; cbn [oconc] in K.
        pose proof (H_meta_bounds st m q MR MSq) as QB. rewrite ?unsigned_lit in K by lia.
        rewrite (H_conc_inj st m g q MR MSL MSq ltac:(lia)). reflexivity. }
    rewrite HA, optr_eqb_refl in EQmid.
    fw_meta_chunk MR2 MSg2 CH. unfold st2 in CH.
    rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEn; symmetry; exact E).
    unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    rewrite GN, GP in CH. cbn [oconc] in CH.
    st1. clear CH. st1.
    pose proof (H_actives st2 _ MR2) as ACTS.
    pose proof (u64arr_store_ok segs _ _ (actives st2) sc (Z_to_bv 64 (s___malloc_context + sc * 8 + 80)) ACTS
                  ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (H_set_active st2 mX sc (Some nx) MR2 SC) as MR3 end.
    clear ACTS.
    replace (Z_to_bv 64 (s___malloc_context + sc * 8 + 80))
      with (wa (s___malloc_context + 80 + 8 * sc)) in SOK by (unfold wa; f_equal; lia).
    fw_raw_store_finish (s___malloc_context + 80 + 8 * sc) (le8 (pw st2 (Some nx))) FR ST MU WM SOK.
    rewrite <- EQmid in MR3. subst a2.
    apply evt_done. unfold p10_rat9c_post. do 3 eexists. split; [cbv delta [mkR]; reflexivity|].
    split.
    { apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
      cbn [ivs_covered]. repeat split; intros x Hx.
      + apply H_fp_stack. lia.
      + eapply H_fp_meta; [exact MR | exact MSL | lia].
      + eapply H_fp_meta; [exact MR | exact MSp | lia].
      + eapply H_fp_meta; [exact MR | exact MSn | lia].
      + apply H_fp_ctx. lia. }
    split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR| exact MR3].
Qed.

Definition p10_rat00_post (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t1 t2 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (g : aptr) (fr : list cell)
    : machine_state -> Prop :=
  fun ms' => exists t0 a1 a2 a3 a4 a5 a6 a7 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1 a2 a3 a4 a5
               a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (s_nontrivial_free + 0x228)) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -96)
    /\ rw_cells segs m' (bv_unsigned sp + -96) fr
    /\ RMREP st' m'.

Lemma fw_ntf_postdeq : forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (fr : list cell) stm (g : aptr) (sc lo : Z) (an : bool),
  let st1 := upd_meta g clr_links stm in
  RMREP stm m -> mem_inv segs m -> meta_slot stm g -> 0 <= sc < 48 ->
  (if an then bv_unsigned a2 = conc stm g else bv_unsigned a2 <> conc stm g) ->
  (an = true -> forall a, active st1 sc = Some a ->
     meta_slot st1 a /\ a <> g /\ m_avail (get_meta_rec st1 a) = 0 /\ 0 <= m_freed (get_meta_rec st1 a) < 2^32
     /\ exists ba gh, m_mem (get_meta_rec st1 a) = Some ba /\ (s_groups st1) !! ba = Some gh
                      /\ 0 <= g_active_idx gh <= 31) ->
  rw_cells segs m (bv_unsigned sp + -96) fr -> cells_size fr = 96%nat ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (p10_rat00_post ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t1 t2 t3 t4 t5 t6 F fc lo stm m
               (pd_st an st1 sc) g fr)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc stm g))
               (Z_to_bv 64 (s___malloc_context + sc * 8)) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x1c4)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_munch_cov H_fp_stack H_meta_bounds H_meta_chunk
    H_put_meta_frame H_fp_meta H_actives H_group_read.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_munch_cov;
    @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta; @H_actives; @H_group_read]).
  intros until an. intros st1 MR MI MSL SC HA2 HACT FR FRL ST LO LOLE.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (bv_unsigned_in_range _ a2) as A2R. change (bv_modulus 64) with (2^64) in A2R.
  pose proof (H_meta_bounds stm m g MR MSL) as GB.
  pose proof FR as [[WFfr _] _]. pose proof (cells_bytes_length _ WFfr) as LFR. rewrite FRL in LFR.
  ord2_facts. atop_facts.
  pose proof (munch_refl [(conc stm g, conc stm g + 40); (conc stm g, conc stm g + 40)]%Z m) as MU.
  fw_meta_open (conc stm g) MUg WMg.
  fw_meta_chunk MR MSL CH.
  st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR1 : RMREP st1 mX)
      by (unfold st1; rewrite upd_meta_put; eapply H_put_meta_frame; [exact MR | exact MSL | exact MUg | exact WMg |];
          eapply rw_cells_congr; [ | | | exact CH]; [reflexivity | reflexivity | cbn; ftauto]);
    clear MUg WMg CH
  end.
  assert (COV : forall m', munch [(conc stm g, conc stm g + 40); (conc stm g, conc stm g + 40)]%Z m m' ->
                 wmono segs m m' -> RPRES (RFP stm lo (bv_unsigned sp)) m m').
  { intros m' MU' WM'. apply (H_munch_cov (RFP stm lo (bv_unsigned sp))) in MU'; [exact MU'|exact WM'|].
    cbn [ivs_covered]. repeat split; intros x Hx; (eapply H_fp_meta; [exact MR | exact MSL | lia]). }
  assert (MSg1 : meta_slot st1 g) by (unfold st1; rewrite upd_meta_put; apply meta_slot_put_meta; exact MSL).
  assert (Hconc : forall q, conc st1 q = conc stm q) by (intros; reflexivity).
  st1. if_cases K; zify_cond K.
  -
    destruct an. { exfalso. apply K. rewrite ?unsigned_lit by lia. lia. }
    cbn [pd_st].
    pcn. apply evt_done. unfold p10_rat00_post. do 9 eexists. split; [cbv delta [mkR]; reflexivity|].
    split; [apply COV; [exact MU|exact WM]|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    split; [exact FR|exact MR1].
  -
    destruct an. 2:{ exfalso. apply HA2. rewrite ?unsigned_lit in K by lia. lia. }
    cbn [pd_st].
    pose proof (u64arr_read segs _ _ _ sc _ (wa (s___malloc_context + sc * 8 + 80)) (H_actives st1 _ MR1)
      (actives_nth st1 sc SC) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDA.
    assert (HPW : forall q, pw st1 q = pw stm q) by (intros [q|]; reflexivity). rewrite HPW in RDA.
    st1. clear RDA.
    st1. destruct (active st1 sc) as [a|] eqn:HA1.
    + destruct (HACT eq_refl a eq_refl) as (MSa & NEa & AV0 & FRR & ba & gh & Hmem & Hgh & AI).
      pose proof (H_meta_bounds st1 _ a MR1 MSa) as AB. rewrite !Hconc in AB.
      munch_grow MU (conc stm a, conc stm a + 40).
      unfold pw, wz; cbn [oconc]. if_cases K2; zify_cond K2. { exfalso. rewrite ?unsigned_lit in K2 by lia. lia. }
      clear K2.
      fw_meta_chunk MR1 MSa CHa. rewrite AV0, Hmem in CHa. cbn [oconc] in CHa.
      st1. st1. if_cases K3; zify_cond K3. 2:{ exfalso. apply K3. rewrite ?unsigned_lit by lia. reflexivity. }
      clear K3.
      st1.
      destruct (H_group_read st1 _ ba gh MR1 Hgh) as [_ (w8 & RD8 & Hw8)].
      rewrite Hconc in RD8.
      st1.
      pose proof (bv_unsigned_in_range _ w8) as W8R. change (bv_modulus 8) with 256 in W8R.
      assert (MOD8 : bv_unsigned w8 mod 32 = g_active_idx gh).
      { rewrite <- Hw8. change 31 with (Z.ones 5). rewrite Z.land_ones by p10_zl. reflexivity. }
      st1. st1. rewrite (sllw2_word (bv_unsigned w8)) by lia. rewrite MOD8.
      set (y := 2 ^ (g_active_idx gh + 1)).
      st1. st1. rewrite negw_word.
      clear CHa. fw_meta_open (conc stm a) MUa WMa.
      fw_meta_chunk MR1 MSa CHa. rewrite Hmem in CHa. cbn [oconc] in CHa.
      pose proof (sxv_range (m_freed (get_meta_rec st1 a))) as RF. pose proof (sxv_range (- y)) as RY.
      pose proof (sxv_range y) as RY1.
      st1. rewrite sx32_wz_sxv by lia.
      st1.
      assert (AL4 : (conc stm a + 28) mod 4 = 0)
        by (rewrite <- Zplus_mod_idemp_l, (proj1 (proj2 (proj2 (proj2 AB)))); reflexivity).
      st1. rewrite ?sx32_wz_sxv by lia.
      st1. if_false.
      st1.
      st1. if_false.
      st1. rewrite ?sextw_sxv, ?sextw_sxv', ?MallocKit_B.sextw_sxv0, ?MallocKit_B.sextw_sxv1. st1. if_false.
      st1. st1. st1.
      set (f := m_freed (get_meta_rec st1 a)) in *.
      assert (AI31 : Z.land (g_active_idx gh) 31 = g_active_idx gh).
      { change 31 with (Z.ones 5). rewrite Z.land_ones by p10_zl. apply Z.mod_small. lia. }
      assert (ACT : act_of st1 a = y - 1).
      { unfold act_of. rewrite Hmem. cbn [default]. unfold group_active_idx, get_group. rewrite Hgh, AI31.
        unfold mask_upto, y. reflexivity. }
      assert (E1 : Z.land f (- y) = Z.ldiff f (y - 1)) by (unfold y; apply land_neg_pow2; lia).
      assert (Y1 : 1 <= y <= 2^32).
      { unfold y. split; [pose proof (Z.pow_pos_nonneg 2 (g_active_idx gh + 1)); lia| apply Z.pow_le_mono_r; p10_zl]. }
      pose proof (land_upper f (y - 1) ltac:(lia) ltac:(lia)) as R1.
      pose proof (ldiff_le f (y - 1) ltac:(lia) ltac:(lia)) as R2.
      pose proof (Z.ldiff_nonneg f (y - 1)) as R3.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
        assert (MR2 : RMREP (act_st st1 a (act_of st1 a)) mX)
      end.
      { unfold act_st. rewrite upd_meta_put, ACT.
        eapply H_put_meta_frame; [exact MR1 | exact MSa | exact MUa | exact WMa |].
        eapply rw_cells_congr; [ | | | exact CHa]; [ | reflexivity | cbn; ftauto].
        unfold meta_cells. unfold pw. cbn [cells_bytes cbytes m_prev m_next m_mem m_avail m_freed m_set_avail
          m_set_freed meta_word m_last_idx m_freeable m_sizeclass m_maplen oconc].
        fold f. rewrite Hmem. cbn [oconc].
        assert (CA : le4 (Z_to_bv 64 (Z.land (sxv f) (Z.land (bv_swrap 32 y + -1) 18446744073709551615)))
                     = le4 (wz (Z.land f (y - 1)))).
        { rewrite <- (act_mask_le4 f y (bv_swrap 32 y + -1)); [| lia | exact Y1
            | rewrite <- Zplus_mod_idemp_l, swrap32_mod32, Zplus_mod_idemp_l; reflexivity].
          rewrite unsigned_lit_wrap. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by p10_zl.
          reflexivity. }
        assert (CF : le4 (Z_to_bv 64 (Z.land (sxv f) (sxv (- y)))) = le4 (wz (Z.ldiff f (y - 1)))).
        { apply le4_congr. rewrite unsigned_lit_wrap, mod64_mod32, land_mod_pow2, !sxv_mod32, <- land_mod_pow2, E1
            by p10_zl.
          rewrite wz_unsigned by lia. reflexivity. }
        rewrite CA, CF. reflexivity. }
      clear MUa WMa CHa.
      apply evt_done. unfold p10_rat00_post. do 9 eexists. split; [cbv delta [mkR]; reflexivity|].
      split. { apply (H_munch_cov (RFP stm lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
               cbn [ivs_covered]. repeat split; intros x Hx.
               - eapply H_fp_meta; [exact MR | exact MSL | lia].
               - eapply H_fp_meta; [exact MR | exact MSa | lia].
               - eapply H_fp_meta; [exact MR | exact MSL | lia]. }
      split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
      unfold pd_st. rewrite ?HA1. exact MR2.
    +
      unfold pw, wz; cbn [oconc]. if_cases K2; zify_cond K2. 2:{ exfalso. apply K2. rewrite ?unsigned_lit by lia.
        reflexivity. }
      clear K2.
      pcn. apply evt_done. unfold p10_rat00_post. do 9 eexists. split; [cbv delta [mkR]; reflexivity|].
      split; [apply COV; [exact MU|exact WM]|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
      split; [exact FR|].
      unfold pd_st. rewrite ?HA1. exact MR1.
Qed.

(** Module RF_ntf_F's walks (nontrivial_free's sequence counts).  The kit's theorems are hypotheses with the kit's
    statements, and so are three lemmas of Malloc/F_ntf_F.v (fm_facts_ctx, seq_range_test and unmap_seqs_empty) with
    theirs: this file does not import Malloc/F_ntf_F.v. *)
Hypothesis H_unmap_seqs : forall st m, RMREP st m -> u8arr segs m (s___malloc_context + 848) (unmap_seqs st).
Hypothesis H_ctx_tail : forall st m, RMREP st m -> rw_cells segs m (s___malloc_context + 912) (ctx_tail_cells st).
Hypothesis H_set_seq : forall st m v,
  RMREP st m -> 0 <= v < 256 ->
  RMREP (upd_ctx (set_seq v) st) (write_to_mem m (wa (s___malloc_context + 912)) [b8 v]).
Hypothesis H_set_unmap_seq : forall st m i v,
  RMREP st m -> 0 <= i < 32 ->
  RMREP (upd_ctx (fun c => set_unmap_seq_map (<[i := v]> (c_unmap_seq c)) c) st)
    (write_to_mem m (wa (s___malloc_context + 848 + i)) [b8 v]).
Hypothesis H_seq_read : forall st m a, RMREP st m -> a = wa (s___malloc_context + 912) ->
  ov_read_bytes segs m a 1 = Some [b8 (c_seq (ctx st))].
Hypothesis H_pres_mono : forall (C C' : Z -> Prop) m m', RPRES C m m' -> (forall a, C a -> C' a) -> RPRES C' m m'.
Hypothesis H_fp_mono : forall st st' lo sp sp' a,
  s_regions st' = s_regions st -> s_shadow st' = s_shadow st ->
  (forall b gh, (s_groups st') !! b = Some gh -> (s_groups st) !! b = Some gh) ->
  sp' <= sp ->
  RFP st' lo sp' a -> RFP st lo sp a.
Hypothesis H_fm_facts_ctx : forall st f g,
  c_free_meta_head (f (s_ctx st)) = c_free_meta_head (s_ctx st) -> fm_facts st g -> fm_facts (upd_ctx f st) g.
Hypothesis H_seq_range_test : forall sc, 0 <= sc <= 63 ->
  (31 < Z.land (sc + -7) 18446744073709551615 <-> sc_in_seq_range sc = false).
Hypothesis H_unmap_seqs_empty : forall st, unmap_seqs (upd_ctx (fun c => set_unmap_seq_map ∅ c) st) = zeros 32.

Lemma fw_ntf_seq : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F
    fc (m0 m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st0 st (g p : aptr) (sc ns lo : Z),
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m -> meta_slot st g -> mw_ok mr ->
  sc = m_sizeclass mr -> m_mem mr = Some p -> 0 <= ns < 256 ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP ->
  s_regions st = s_regions st0 -> s_shadow st = s_shadow st0 -> s_groups st = s_groups st0 ->
  munch [(bv_unsigned sp - 96, bv_unsigned sp); (s___malloc_context, s___malloc_context + 928)] m0 m ->
  wmono segs m0 m ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
              (MallocKit_B.fm_st (record_seq sc (upd_ctx (set_seq ns) st)) g) (Z_to_bv 64 (conc st p))
              (Z_to_bv 64 (m_maplen mr * 4096)))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) (Z_to_bv 64 sc)
               (Z_to_bv 64 ns) a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x2bc)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov H_fp_stack
    H_meta_bounds H_meta_chunk H_put_meta_frame H_fp_meta H_ctx_head H_fp_ctx H_ctx_frameW RRETP H_rretp H_pres_trans
    H_unmap_seqs H_ctx_tail H_set_seq H_set_unmap_seq H_pres_mono H_fp_mono H_fm_facts_ctx H_seq_range_test.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard;
    @H_transport_high; @H_munch_cov; @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta;
    @H_ctx_head; @H_fp_ctx; @H_ctx_frameW; @RRETP; @H_rretp; @H_pres_trans; @H_unmap_seqs; @H_ctx_tail; @H_set_seq;
    @H_set_unmap_seq; @H_pres_mono; @H_fp_mono; @H_fm_facts_ctx; @H_seq_range_test]).
  intros until lo. intros mr MR MI MSL MW HSC Hmem NS FMF S1 ER ES EG MU WM FR ST LO LOLE. subst mr.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (H_meta_bounds st m g MR MSL) as GB.
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  pose proof FR as [[[LJ _] _] _]. cbn in LJ.
  ord2_facts. atop_facts.
  st1. rewrite ?(unsigned_lit sc) by lia. st1.
  pose proof (H_ctx_tail st m MR) as C6.
  pose proof (rw_cells_store_ok_at segs m _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (s___malloc_context + 912))
                C6 eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as SOK.
  clear C6.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (H_set_seq st mX ns MR NS) as MR1 end.
  fw_raw_store_finish (s___malloc_context + 912) [b8 ns] FR ST MU WM SOK.
  set (st1 := upd_ctx (set_seq ns) st) in MR1.
  st1.
  assert (JOIN : forall m2 (a1' : word),
    RMREP (record_seq sc (upd_ctx (set_seq ns) st)) m2 -> mem_inv segs m2 ->
    munch [(bv_unsigned sp - 96, bv_unsigned sp); (s___malloc_context, s___malloc_context + 928)] m0 m2 ->
    wmono segs m0 m2 -> stk segs m2 lo (bv_unsigned sp + -96) ->
    rw_cells segs m2 (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
    evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
                (MallocKit_B.fm_st (record_seq sc (upd_ctx (set_seq ns) st)) g) (Z_to_bv 64 (conc st p))
                (Z_to_bv 64 (m_maplen (get_meta_rec st g) * 4096)))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1'
               (Z_to_bv 64 ns) (Z_to_bv 64 31) a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x2d4)) fc None m2 (seg_rom segs))).
  { intros m2 a1' MR2 MI2 MU2 WM2 ST2 FR2.
    assert (MS2 : meta_slot (record_seq sc (upd_ctx (set_seq ns) st)) g)
      by (rewrite record_seq_eq; destruct (sc_in_seq_range sc); exact MSL).
    fw_meta_chunk MR2 MS2 CH.
    assert (Hc2 : forall q, conc (record_seq sc (upd_ctx (set_seq ns) st)) q = conc st q)
      by (intros; rewrite record_seq_eq; destruct (sc_in_seq_range sc); reflexivity).
    assert (Hr2 : forall q, get_meta_rec (record_seq sc (upd_ctx (set_seq ns) st)) q = get_meta_rec st q)
      by (intros; rewrite record_seq_eq; destruct (sc_in_seq_range sc); reflexivity).
    assert (Ho2 : forall q, oconc (record_seq sc (upd_ctx (set_seq ns) st)) q = oconc st q)
      by (intros [q|]; [apply Hc2|reflexivity]).
    rewrite !Hc2, !Hr2, !Ho2 in CH. rewrite Hmem in CH. cbn [oconc] in CH.
    st1. st1. st1. st1. clear CH.
    rewrite ?(unsigned_lit (meta_word _)) by lia. rewrite land_pgmask by lia. rewrite (meta_word_pg _ MW).
    replace (4096 * m_maplen (get_meta_rec st g)) with (m_maplen (get_meta_rec st g) * 4096) by lia.
    replace (Z_to_bv 64 (conc st g)) with (Z_to_bv 64 (conc (record_seq sc (upd_ctx (set_seq ns) st)) g))
      by (f_equal; apply Hc2).
    eapply evt_mono.
    { eapply (fw_ntf_fm ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2
                junk raw s0o s1o s2o s3o (record_seq sc (upd_ctx (set_seq ns) st)) g lo);
        first [exact MR2 | exact MI2 | exact MS2 | exact S1 | exact FR2 | exact ST2 | atop_facts; lia | lia | idtac].
      rewrite record_seq_eq. destruct (sc_in_seq_range sc); repeat apply H_fm_facts_ctx; try reflexivity; exact FMF. }
    intros ms' PO. rewrite H_rretp in PO |- *.
    destruct PO as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & m' & -> & PE & WM' & MI' & ST'
                    & MR').
    do 14 eexists. split; [cbv delta [mkR]; reflexivity|].
    split.
    { eapply H_pres_trans.
      - apply (H_munch_cov (RFP st0 lo (bv_unsigned sp))) in MU2; [exact MU2|exact WM2|].
        cbn [ivs_covered]. repeat split; intros x Hx; [apply H_fp_stack; lia | apply H_fp_ctx; lia].
      - eapply H_pres_mono; [exact PE|]. intros a Ha.
        eapply (H_fp_mono st0 (record_seq sc (upd_ctx (set_seq ns) st)) lo (bv_unsigned sp) (bv_unsigned sp) a);
          try exact Ha; try lia;
          rewrite record_seq_eq; destruct (sc_in_seq_range sc); cbn; rewrite <- ?ER, <- ?ES, <- ?EG; try reflexivity;
          auto. }
    split; [eapply wmono_trans; [exact WM2|exact WM']|]. split; [exact MI'|]. split; [exact ST'|exact MR']. }
  if_cases K; zify_cond K.
  -
    assert (NR : sc_in_seq_range sc = false) by (apply (proj1 (H_seq_range_test sc ltac:(lia))); exact K).
    pcn. eapply JOIN; try eassumption. rewrite record_seq_eq, NR. exact MR1.
  - assert (SR : sc_in_seq_range sc = true).
    { destruct (sc_in_seq_range sc) eqn:E; [reflexivity|]. exfalso.
      apply (proj2 (H_seq_range_test sc ltac:(lia))) in E. lia. }
    assert (SR' : 7 <= sc < 39).
    { unfold sc_in_seq_range in SR. apply andb_true_iff in SR. destruct SR as [Sa Sb]. apply Z.leb_le in Sa.
      apply Z.ltb_lt in Sb. lia. }
    st1.
    pose proof (H_unmap_seqs _ _ MR1) as US.
    pose proof (u8arr_store_ok segs _ _ (unmap_seqs st1) (sc - 7) (Z_to_bv 64 (s___malloc_context + (sc + -7) + 848))
                  US ltac:(rewrite unmap_seqs_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK.
    clear US.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (H_set_unmap_seq st1 mX (sc - 7) ns MR1 ltac:(lia)) as MR2 end.
    fw_raw_store_finish (s___malloc_context + 848 + (sc - 7)) [b8 ns] FR ST MU WM SOK.
    eapply JOIN; try eassumption.
    rewrite record_seq_eq, SR. unfold st1 in MR2.
    match type of MR2 with RMREP ?S _ => replace (upd_ctx _ (upd_ctx (set_seq ns) st)) with S; [exact MR2|] end.
    unfold upd_ctx. cbn. reflexivity.
Qed.

Lemma fw_ntf_top : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m0 m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st0 st (g p : aptr) (sc lo : Z),
  let mr := get_meta_rec st g in
  RMREP st m -> mem_inv segs m -> meta_slot st g -> mw_ok mr ->
  sc = m_sizeclass mr -> m_mem mr = Some p -> m_maplen mr <> 0 ->
  0 <= c_seq (ctx st) < 256 ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP ->
  s_regions st = s_regions st0 -> s_shadow st = s_shadow st0 -> s_groups st = s_groups st0 ->
  munch [(bv_unsigned sp - 96, bv_unsigned sp); (s___malloc_context, s___malloc_context + 928)] m0 m ->
  wmono segs m0 m ->
  rw_cells segs m (bv_unsigned sp + -96) [CB 48 junk; C8 CAN; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 raw] ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
              (MallocKit_B.fm_st (record_seq sc (step_seq st)) g) (Z_to_bv 64 (conc st p))
              (Z_to_bv 64 (m_maplen mr * 4096)))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) (Z_to_bv 64 sc)
               (wz (meta_word mr)) a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x25c)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov H_fp_stack
    H_meta_bounds H_meta_chunk H_put_meta_frame H_fp_meta H_ctx_head H_fp_ctx H_ctx_frameW RRETP H_rretp H_pres_trans
    H_unmap_seqs H_ctx_tail H_set_seq H_set_unmap_seq H_pres_mono H_fp_mono H_fm_facts_ctx H_seq_range_test
    H_seq_read H_unmap_seqs_empty.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard;
    @H_transport_high; @H_munch_cov; @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta;
    @H_ctx_head; @H_fp_ctx; @H_ctx_frameW; @RRETP; @H_rretp; @H_pres_trans; @H_unmap_seqs; @H_ctx_tail; @H_set_seq;
    @H_set_unmap_seq; @H_pres_mono; @H_fp_mono; @H_fm_facts_ctx; @H_seq_range_test; @H_seq_read;
    @H_unmap_seqs_empty]).
  intros until lo. intros mr MR MI MSL MW HSC Hmem HML SEQ FMF S1 ER ES EG MU WM FR ST LO LOLE. subst mr.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  pose proof (meta_word_maplen _ MW) as M12.
  pose proof FR as [[[LJ _] _] _]. cbn in LJ.
  ord2_facts. atop_facts.
  st1. rewrite M12. st1. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. 2:{ exfalso. lia. } clear K.
  pose proof (H_seq_read st m (wa (s___malloc_context + 912)) MR eq_refl) as RDS. unfold wa in RDS.
  st1. clear RDS. st1.
  st1. if_cases K; zify_cond K; rewrite ?wz_unsigned in K by lia.
  -
    st1.
    replace (record_seq sc (step_seq st)) with (record_seq sc (upd_ctx (set_seq (c_seq (ctx st) + 1)) st)).
    2:{ rewrite (step_seq_eq st). replace (c_seq (ctx st) =? 255) with false by (symmetry; apply Z.eqb_neq; lia).
        reflexivity. }
    eapply (fw_ntf_seq ra sp gp tp t0 t1 t2 s0 s1 _ a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 m junk
              raw s0o s1o s2o s3o st0 st g p sc (c_seq (ctx st) + 1) lo);
      first [exact MR | exact MI | exact MSL | exact MW | exact HSC | exact Hmem | exact FMF | exact S1 | exact ER
            | exact ES | exact EG | exact MU | exact WM | exact FR | exact ST | atop_facts; lia].
  -
    pose proof (H_unmap_seqs st m MR) as US.
    pose proof (rw_cells_of_u8arr segs m _ _ US) as UB. rewrite unmap_seqs_length in UB. clear US.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(s___malloc_context + 848, s___malloc_context + 880)]%Z mX) as MUz;
      pose proof (wmono_refl segs mX) as WMz end.
    st1. st1. st1. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (UA' : u8arr segs mX (s___malloc_context + 848) (zeros 32))
        by (apply (u8arr_of_rw_cells segs mX _ 32); eapply rw_cells_congr; [| | | exact UB];
            [exact zeros32_cells| reflexivity| cbn; tauto]) end.
    clear UB.
    set (stz := upd_ctx (fun c => set_unmap_seq_map ∅ c) st).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRz : RMREP stz mX) end.
    { eapply (H_ctx_frameW st stz m _ _ MR MUz WMz); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. lia.
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - left. unfold stz. rewrite H_unmap_seqs_empty. exact UA'.
      - right. split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia].
      - right. split; [| intros lo' hi' [E|[]]; inversion E; subst; lia].
        unfold ctx_tail_cells, brk_word, ctx, stz. cbn [s_ctx upd_ctx c_seq c_brk set_unmap_seq_map]. reflexivity. }
    st1. st1.
    replace (record_seq sc (step_seq st)) with (record_seq sc (upd_ctx (set_seq 1) stz)).
    2:{ unfold stz. rewrite (step_seq_eq st). fold (ctx st).
        replace (c_seq (ctx st) =? 255) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
    replace (Z_to_bv 64 (conc st g)) with (Z_to_bv 64 (conc stz g)) by reflexivity.
    replace (conc st p) with (conc stz p) by reflexivity.
    change (get_meta_rec st g) with (get_meta_rec stz g).
    eapply (fw_ntf_seq ra sp gp tp t0 t1 t2 s0 s1 _ a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 _ junk
              raw s0o s1o s2o s3o st0 stz g p sc 1 lo);
      first [exact MRz | assumption | exact MSL | exact MW | exact HSC | exact Hmem | exact S1 | exact ER | exact ES
            | exact EG | exact FR | exact ST | atop_facts; p10_zl
            | apply H_fm_facts_ctx; [reflexivity| exact FMF] ].
Qed.

(** Module RF_ntf_H's walks (nontrivial_free's entry).  This file does not import Malloc/F_ntf_H.v: its definitions
    ntf_cond and entry_hyps are parameters here ([NTFC], [EHP]), and its lemmas ntf_cond_unfold and okf_unfold and the
    fields of entry_hyps that the walks use are hypotheses.  The stack guard's GOT slot and the context's bounce counts
    are projections of RMREP. *)
Variable NTFC : mstate -> aptr -> Z -> bool.
Variable EHP : mstate -> aptr -> Z -> Prop.
Hypothesis H_ntf_cond_unfold : forall st g i,
  NTFC st g i = ((Z.lor (m_freed (get_meta_rec st g)) (m_avail (get_meta_rec st g)) + bit i
                  =? mask_upto (m_last_idx (get_meta_rec st g))) && okay_to_free st g)%bool.
Hypothesis H_okf_unfold : forall st g,
  okay_to_free st g =
    if m_freeable (get_meta_rec st g) =? 0 then false
    else if (48 <=? m_sizeclass (get_meta_rec st g))
            || (get_stride (get_meta_rec st g) <? UNIT * size_class (m_sizeclass (get_meta_rec st g))) then true
    else if m_maplen (get_meta_rec st g) =? 0 then true
    else if negb (optr_eqb (m_next (get_meta_rec st g)) (Some g)) then true
    else if negb (is_bouncing (m_sizeclass (get_meta_rec st g)) st) then true
    else if (9 * (m_last_idx (get_meta_rec st g) + 1) <=? usage st (m_sizeclass (get_meta_rec st g)))
            && (m_last_idx (get_meta_rec st g) + 1 <? 20) then true else false.
Hypothesis H_eh_slot : forall st g i, EHP st g i -> meta_slot st g.
Hypothesis H_eh_mw : forall st g i, EHP st g i -> mw_ok (get_meta_rec st g).
Hypothesis H_eh_avail : forall st g i, EHP st g i -> 0 <= m_avail (get_meta_rec st g) < 2^32.
Hypothesis H_eh_freed : forall st g i, EHP st g i -> 0 <= m_freed (get_meta_rec st g) < 2^32.
Hypothesis H_eh_i : forall st g i, EHP st g i -> 0 <= i <= m_last_idx (get_meta_rec st g).
Hypothesis H_eh_sc : forall st g i, EHP st g i ->
  m_sizeclass (get_meta_rec st g) < 48 \/ m_sizeclass (get_meta_rec st g) = 63.
Hypothesis H_eh_next : forall st g i, EHP st g i ->
  forall nx, m_next (get_meta_rec st g) = Some nx -> meta_slot st nx.
Hypothesis H_eh_ctx : forall st g i, EHP st g i ->
  (forall j, 0 <= bounces st j < 256)
  /\ (m_sizeclass (get_meta_rec st g) < 48 -> 0 <= usage st (m_sizeclass (get_meta_rec st g)) < 2^64).
Hypothesis H_eh_g50 : forall st g i, EHP st g i ->
  NTFC st g i = true -> m_next (get_meta_rec st g) <> None -> m_sizeclass (get_meta_rec st g) < 48.
Hypothesis H_got : forall st m, RMREP st m -> rw_cells segs m d_24 [C8 (wz RSSP)].
Hypothesis H_bounces : forall st m, RMREP st m -> u8arr segs m (s___malloc_context + 880) (bouncess st).

(** Order facts on the stack guard's GOT slot [d_24] and on the guard's end: a second boolean, which a link proves by
    computation, so that the walks above (which do not take [d_24]) keep [H_ord] as it is *)
Hypothesis H_ord3 : (0 <=? d_24) && (d_24 + 8 <=? ATOP_MIN) && (RSSP + 8 <=? ATOP_MIN) = true.
Lemma fw_ord3 : 0 <= d_24 /\ d_24 + 8 <= ATOP_MIN /\ RSSP + 8 <= ATOP_MIN.
Proof using H_ord3.
  ltac2:(PinC.pin_clear [@RSSP; @d_24; @H_ord3]).
  pose proof H_ord3 as RT. rewrite !andb_true_iff in RT.
  destruct RT as [[R11 R12] R13].
  apply Z.leb_le in R11, R12, R13. repeat split; assumption.
Qed.
Local Ltac ord3_facts := pose proof fw_ord3 as (RG1 & RG2 & RG3); unfold ATOP_MIN in RG2, RG3.

(* RF_ntf_A.v's rntf_frame, under another name *)
Definition p10_rntf_frame (junk : list byte) (s3 s2 s1 s0 ra : word) : list cell :=
  [CB 48 junk; C8 CAN; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section P10POST.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (st : mstate) (g : aptr) (i : Z) (m1 : word -> option byte).
Local Notation mr := (get_meta_rec st g).
Local Notation sc := (m_sizeclass mr).
Local Notation mask := (Z.lor (m_freed mr) (m_avail mr)).
Local Notation sp' := (Z_to_bv 64 (bv_unsigned sp + -96)).
Local Notation G := (Z_to_bv 64 (conc st g)).
Local Notation G28 := (Z_to_bv 64 (conc st g + 28)).
Local Notation SELF := (wz (sxv (2 ^ i))).
Local Notation HD := (pw st (active st sc)).
Local Notation GUARD := (Z_to_bv 64 RSSP).
Local Notation CTXW := (Z_to_bv 64 s___malloc_context).
Local Notation PHEAD := (Z_to_bv 64 (s___malloc_context + sc * 8)).
Definition p10_RAT (pc : Z) (R : bvmap 5 word) (ms' : machine_state) : Prop :=
  ms' = MS R F (Z_to_bv 64 pc) fc None m1 (seg_rom segs).

Definition p10_rentry_cases (ms' : machine_state) : Prop :=
  (NTFC st g i = false /\ mask <> 0 /\
   exists t0 t1 t2 a0 a2 a3 a5 a6 a7 s2x t3 t4 t5 t6,
     p10_RAT (s_nontrivial_free + 0x380) (mkR ra sp' gp tp t0 t1 t2 s0 GUARD a0 SELF a2 a3 G28 a5 a6 a7 s2x s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6) ms')
  \/
  (NTFC st g i = false /\ mask = 0 /\
   exists t0 t1 t2 a3 a5 a6 a7 s2x t3 t4 t5 t6,
     p10_RAT (s_nontrivial_free + 0x164) (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G SELF (Z_to_bv 64 sc) a3 G28 a5 a6 a7 s2x
                                              s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) ms')
  \/
  (NTFC st g i = true /\ m_next mr = None /\
   exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
     p10_RAT (s_nontrivial_free + 0x228) (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G a1 a2 a3 a4 a5 a6 a7 CTXW s3 s4 s5 s6 s7
                                              s8 s9 s10 s11 t3 t4 t5 t6) ms')
  \/
  (NTFC st g i = true /\ m_next mr = Some g /\ sc < 48 /\
   exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
     p10_RAT (s_nontrivial_free + 0x1bc) (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G PHEAD HD a3 a4 a5 a6 a7 CTXW s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6) ms')
  \/
  (NTFC st g i = true /\ sc < 48 /\
   exists nx, m_next mr = Some nx /\ nx <> g /\
   exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6,
     p10_RAT (s_nontrivial_free + 0x138) (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G PHEAD HD (Z_to_bv 64 (conc st nx)) a4 a5
                                              a6 a7 CTXW s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) ms').
End P10POST.

Definition p10_rentry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : mstate) (g : aptr) (i lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists m1 junk,
    p10_rentry_cases ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st g i m1 ms'
    /\ munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1 /\ wmono segs m m1 /\ mem_inv segs m1
    /\ stk segs m1 lo (bv_unsigned sp + -96)
    /\ rw_cells segs m1 (bv_unsigned sp + -96) (p10_rntf_frame junk s3 s2 s1 s0 ra)
    /\ RMREP st m1.

Section FW_ENTRY.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : word -> option byte) (st : mstate) (g : aptr) (i lo : Z).
Local Notation mr := (get_meta_rec st g).
Local Notation sc := (m_sizeclass mr).
Local Notation mask := (Z.lor (m_freed mr) (m_avail mr)).
Local Notation maskw := (Z.lor (sxv (m_freed mr)) (sxv (m_avail mr))).
Local Notation sp' := (Z_to_bv 64 (bv_unsigned sp + -96)).
Local Notation G := (Z_to_bv 64 (conc st g)).
Local Notation G28 := (Z_to_bv 64 (conc st g + 28)).
Local Notation SELF := (wz (sxv (2 ^ i))).
Local Notation GUARD := (Z_to_bv 64 RSSP).
Local Notation CTXW := (Z_to_bv 64 s___malloc_context).
Local Notation POST := (p10_rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st g i lo m).

Hypothesis EH : EHP st g i.
Hypothesis MI0 : mem_inv segs m.
Hypothesis LO : ATOP <= lo.
Hypothesis LOLE : lo <= bv_unsigned sp - 96.

Definition fw_mid_ctx (m1 : word -> option byte) (junk : list byte) : Prop :=
  munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1 /\ wmono segs m m1 /\ mem_inv segs m1
  /\ stk segs m1 lo (bv_unsigned sp + -96)
  /\ rw_cells segs m1 (bv_unsigned sp + -96) (p10_rntf_frame junk s3 s2 s1 s0 ra) /\ RMREP st m1.

(* the fields of entry_hyps (Malloc/F_ntf_H.v) that the walks use, by name, from the hypotheses H_eh_slot to H_eh_g50 *)
Local Ltac fw_eh_facts :=
  pose proof (H_eh_slot _ _ _ EH) as MSL; pose proof (H_eh_mw _ _ _ EH) as MW; pose proof (H_eh_avail _ _ _ EH) as AV;
  pose proof (H_eh_freed _ _ _ EH) as FRD; pose proof (H_eh_i _ _ _ EH) as HI; pose proof (H_eh_sc _ _ _ EH) as SC63;
  pose proof (H_eh_next _ _ _ EH) as HNX; pose proof (H_eh_ctx _ _ _ EH) as [BND USG];
  pose proof (H_eh_g50 _ _ _ EH) as G50.

(* maskw is 0 exactly when mask is (rmaskw_zero of module RF_ntf_H of Plain/PlainNontrivialFreeAndFree.v), from the two
   fields of entry_hyps that this needs *)
Lemma fw_maskw_zero : maskw = 0 <-> mask = 0.
Proof using st g i EHP EH H_eh_avail H_eh_freed.
  ltac2:(PinC.pin_clear [@st; @g; @i; @EHP; @EH; @H_eh_avail; @H_eh_freed]).
  apply lor_sxv_zero; [apply (H_eh_freed _ _ _ EH) | apply (H_eh_avail _ _ _ EH)]. Qed.
(* Module RF_ntf_H's rmaskw_range and rpost_common, carried word for word *)
Lemma rmaskw_range : 0 <= maskw < 2^64.
Proof using st g. ltac2:(PinC.pin_clear [@st; @g; @m1]). apply lor_range64; apply sxv_range. Qed.

Local Ltac rpost_common MU WM MI ST FR MR m1 junk :=
  apply evt_done; exists m1, junk; split; [| exact (conj MU (conj WM (conj MI (conj ST (conj FR MR)))))].

Lemma fw_ntf_notall : forall (t0 t1 t2 a4 a5 a6 a7 s2x t3 t4 t5 t6 : word) m1 junk,
  fw_mid_ctx m1 junk -> NTFC st g i = false ->
  evt segs POST
    (MS (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G SELF (Z_to_bv 64 sc) (Z_to_bv 64 maskw) a4 a5 a6 a7 s2x s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (s_nontrivial_free + 0x15c)) fc None m1 (seg_rom segs)).
Proof using rc RMREP RSSP ZCN ZOKN H_meta_bounds NTFC EHP H_eh_slot H_eh_avail H_eh_freed ra sp gp tp s0 s1 s2 s3 s4
    s5 s6 s7 s8 s9 s10 s11 F fc m st g i lo EH.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RSSP; @ZCN; @ZOKN; @H_meta_bounds; @NTFC; @EHP; @H_eh_slot; @H_eh_avail;
    @H_eh_freed; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @st;
    @g; @i; @lo; @EH]).
  intros until junk. intros (MU & WM & MI & ST & FR & MR) HC.
  pose proof rmaskw_range as MWR'. pose proof fw_maskw_zero as MZ.
  pose proof (H_meta_bounds st m1 g MR (H_eh_slot _ _ _ EH)) as (GB0 & GB1 & GB2 & _). atop_facts.
  st1. rewrite ?(unsigned_lit (conc st g)) by lia.
  st1. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; unmask64 K.
  -
    pcn. rpost_common MU WM MI ST FR MR m1 junk.
    left. split; [exact HC|]. split; [intros E; apply K, MZ, E|].
    do 14 eexists. unfold p10_RAT. cbv delta [mkR]. reflexivity.
  -
    assert (M0 : mask = 0) by (apply MZ; lia).
    pcn. rpost_common MU WM MI ST FR MR m1 junk.
    right; left. split; [exact HC|]. split; [exact M0|].
    do 12 eexists. unfold p10_RAT. cbv delta [mkR]. reflexivity.
Qed.

Lemma fw_ntf_fge : forall (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) m1 junk,
  fw_mid_ctx m1 junk -> mask + bit i = mask_upto (m_last_idx mr) -> okay_to_free st g = true ->
  evt segs POST
    (MS (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G SELF (Z_to_bv 64 sc) (Z_to_bv 64 maskw) a4 a5 a6 a7 CTXW s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (s_nontrivial_free + 0x114)) fc None m1 (seg_rom segs)).
Proof using rc RMREP IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_meta_bounds H_meta_chunk H_actives H_conc_inj NTFC
    EHP H_ntf_cond_unfold H_eh_slot H_eh_mw H_eh_avail H_eh_freed H_eh_i H_eh_sc H_eh_next H_eh_ctx H_eh_g50 ra sp gp
    tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st g i lo EH.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_meta_bounds;
    @H_meta_chunk; @H_actives; @H_conc_inj; @NTFC; @EHP; @H_ntf_cond_unfold; @H_eh_slot; @H_eh_mw; @H_eh_avail;
    @H_eh_freed; @H_eh_i; @H_eh_sc; @H_eh_next; @H_eh_ctx; @H_eh_g50; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4;
    @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @st; @g; @i; @lo; @EH]).
  intros until junk. intros (MU & WM & MI & ST & FR & MR) HALL OKT.
  fw_eh_facts.
  pose proof MW as (LI & FB & SCR & ML).
  pose proof (H_meta_bounds st m1 g MR MSL) as (GB0 & GB1 & GB2 & _).
  ord2_facts. atop_facts.
  assert (HALLb : (mask + bit i =? mask_upto (m_last_idx mr)) = true) by (apply Z.eqb_eq; exact HALL).
  assert (HC : NTFC st g i = true) by (rewrite H_ntf_cond_unfold, HALLb, OKT; reflexivity).
  assert (NXW : forall nx, m_next mr = Some nx -> 0 < conc st nx /\ conc st nx < 2^64
                                                 /\ (conc st nx = conc st g -> nx = g)).
  { intros nx Hnx. pose proof (HNX nx Hnx) as MSn. pose proof (H_meta_bounds st m1 nx MR MSn) as (B0 & B1 & _).
    split; [lia|]. split; [lia|]. intros E. apply (H_conc_inj st m1 g nx MR MSL MSn). exact E. }
  fw_meta_chunk MR MSL CH.
  st1. clear CH.
  destruct (m_next mr) as [nx|] eqn:NX; unfold pw; cbn [oconc]; unfold wz.
  - destruct (NXW nx eq_refl) as (N0 & N1 & NINJ).
    st1. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia. { exfalso. lia. }
    specialize (G50 HC ltac:(congruence)).
    st1. st1. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia. 2:{ exfalso. lia. }
    st1. rewrite ?(unsigned_lit sc), ?Z.shiftl_mul_pow2 by p10_zl. change (2 ^ 3) with 8. st1.
    pose proof (u64arr_read segs m1 _ _ sc _ (Z_to_bv 64 (s___malloc_context + sc * 8 + 80)) (H_actives st m1 MR)
      (actives_nth st sc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDA.
    st1. clear RDA.
    st1. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    + pose proof (NINJ ltac:(lia)) as ->.
      pcn. rpost_common MU WM MI ST FR MR m1 junk.
      do 3 right; left. split; [exact HC|]. split; [exact NX|]. split; [lia|].
      do 12 eexists. unfold p10_RAT. cbv delta [mkR]. reflexivity.
    + assert (NE : nx <> g) by (intros ->; apply K5; reflexivity).
      pcn. rpost_common MU WM MI ST FR MR m1 junk.
      do 4 right. split; [exact HC|]. split; [lia|]. exists nx. split; [exact NX|]. split; [exact NE|].
      do 11 eexists. unfold p10_RAT. cbv delta [mkR]. reflexivity.
  - st1. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia. 2:{ exfalso. lia. }
    pcn. rpost_common MU WM MI ST FR MR m1 junk.
    do 2 right; left. split; [exact HC|]. split; [exact NX|].
    do 14 eexists. unfold p10_RAT. cbv delta [mkR]. reflexivity.
Qed.

Lemma fw_ntf_okchk : forall (t0 t1 t2 a4 a6 a7 t3 t4 t5 t6 : word) m1 junk,
  fw_mid_ctx m1 junk -> mask + bit i = mask_upto (m_last_idx mr) -> m_freeable mr <> 0 ->
  evt segs POST
    (MS (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G SELF (Z_to_bv 64 sc) (Z_to_bv 64 maskw) a4 (Z_to_bv 64 (meta_word mr)) a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (s_nontrivial_free + 0x64)) fc None m1 (seg_rom segs)).
Proof using rc RMREP IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_meta_bounds H_meta_chunk H_actives H_conc_inj
    H_size_classes H_usages H_seq_range_test NTFC EHP H_ntf_cond_unfold H_okf_unfold H_eh_slot H_eh_mw H_eh_avail
    H_eh_freed H_eh_i H_eh_sc H_eh_next H_eh_ctx H_eh_g50 H_bounces ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
    fc m st g i lo EH.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_meta_bounds;
    @H_meta_chunk; @H_actives; @H_conc_inj; @H_size_classes; @H_usages; @H_seq_range_test; @NTFC; @EHP;
    @H_ntf_cond_unfold; @H_okf_unfold; @H_eh_slot; @H_eh_mw; @H_eh_avail; @H_eh_freed; @H_eh_i; @H_eh_sc; @H_eh_next;
    @H_eh_ctx; @H_eh_g50; @H_bounces; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10;
    @s11; @F; @fc; @m; @st; @g; @i; @lo; @EH]).
  intros until junk. intros MC HALL FRNZ. pose proof MC as (MU & WM & MI & ST & FR & MR).
  pose proof rmaskw_range as MWR'. pose proof fw_maskw_zero as MZ.
  fw_eh_facts.
  pose proof MW as (LI & FB & SCR & ML).
  pose proof (meta_word_range _ MW) as MWR. pose proof (meta_word_lt4096 _ MW) as M4.
  pose proof (H_meta_bounds st m1 g MR MSL) as (GB0 & GB1 & GB2 & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  ord2_facts. atop_facts.
  assert (HALLb : (mask + bit i =? mask_upto (m_last_idx mr)) = true) by (apply Z.eqb_eq; exact HALL).
  assert (FRZ : (m_freeable mr =? 0) = false) by (apply Z.eqb_neq; lia).
  st1. st1. st1.
  st1. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  {
    pcn. eapply (fw_ntf_fge t0 t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL).
    rewrite H_okf_unfold, FRZ. replace (48 <=? sc) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  assert (SC48 : sc < 48) by lia. clear K2.
  assert (NB48 : (48 <=? sc) = false) by (apply Z.leb_gt; lia).
  specialize (USG SC48).
  pose proof (size_class_range sc ltac:(lia)) as SZ.
  assert (RS' : ov_read_bytes segs m1 (Z_to_bv 64 (s___malloc_size_classes + 2 * sc)) 2
                = Some (le2 (wz (size_class sc)))).
  { apply H_size_classes; [assumption| lia]. }
  st1. rewrite (meta_word_last_idx _ MW). st1. rewrite (meta_word_maplen _ MW). st1. st1.
  assert (K690 : forall (t0' : word),
    m_maplen mr <> 0 ->
    evt segs POST
      (MS (mkR ra sp' gp tp t0' t1 t2 s0 GUARD G SELF (Z_to_bv 64 sc) (Z_to_bv 64 maskw) (Z_to_bv 64 (m_last_idx mr))
               (Z_to_bv 64 (get_stride mr)) (Z_to_bv 64 s___malloc_size_classes) (Z_to_bv 64 (m_maplen mr))
               (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0xb8)) fc None m1 (seg_rom segs))).
  { intros t0' MLNZ.
    assert (MLF : (m_maplen mr =? 0) = false) by (apply Z.eqb_neq; exact MLNZ).
    assert (GSR : 0 < get_stride mr < 2^64).
    { unfold get_stride. destruct (m_last_idx mr =? 0), (m_maplen mr =? 0); cbn [andb negb]; unfold UNIT; lia. }
    st1. rewrite ?(unsigned_lit sc), ?(Z.shiftl_mul_pow2 sc 1) by p10_zl. change (2 ^ 1) with 2. st1.
    replace (s___malloc_size_classes + sc * 2) with (s___malloc_size_classes + 2 * sc) by lia.
    st1. try rewrite (Z.mod_small (size_class sc)) by lia.
    st1. rewrite ?(unsigned_lit (size_class sc)), ?Z.shiftl_mul_pow2 by p10_zl. change (2 ^ 4) with 16.
    st1. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
    { pcn. eapply (fw_ntf_fge _ t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL).
      rewrite H_okf_unfold, FRZ, NB48. cbn [orb].
      replace (get_stride mr <? UNIT * size_class sc) with true by (symmetry; apply Z.ltb_lt; unfold UNIT; lia).
      reflexivity. }
    assert (STRF : (get_stride mr <? UNIT * size_class sc) = false) by (apply Z.ltb_ge; unfold UNIT; lia).
    assert (OKF : okay_to_free st g =
              if negb (optr_eqb (m_next mr) (Some g)) then true
              else if negb (is_bouncing sc st) then true
              else if (9 * (m_last_idx mr + 1) <=? usage st sc) && (m_last_idx mr + 1 <? 20) then true else false).
    { rewrite H_okf_unfold, FRZ, NB48, STRF, MLF. reflexivity. }
    fw_meta_chunk MR MSL CH.
    st1. clear CH.
    assert (NXW : forall nx, m_next mr = Some nx -> 0 < conc st nx /\ conc st nx < 2^64
                                                   /\ (conc st nx = conc st g -> nx = g)).
    { intros nx Hnx. pose proof (HNX nx Hnx) as MSn. pose proof (H_meta_bounds st m1 nx MR MSn) as (B0 & B1 & _).
      split; [lia|]. split; [lia|]. intros E. apply (H_conc_inj st m1 g nx MR MSL MSn). exact E. }
    destruct (m_next mr) as [nx|] eqn:NX; unfold pw; cbn [oconc]; unfold wz.
    2:{ st1. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia. 2:{ exfalso. lia. }
        pcn. eapply (fw_ntf_fge _ t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL). rewrite OKF. reflexivity. }
    destruct (NXW nx eq_refl) as (N0 & N1 & NINJ).
    st1. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
    { assert (NE : nx <> g) by (intros ->; apply K6; reflexivity).
      pcn. eapply (fw_ntf_fge _ t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL). rewrite OKF.
      cbn [optr_eqb]. rewrite (aptr_eqb_neq nx g NE). reflexivity. }
    pose proof (NINJ ltac:(lia)) as Enx. subst nx.
    rewrite optr_eqb_refl in OKF. cbn [negb] in OKF.
    st1. rewrite ?(unsigned_lit sc) by lia. st1.
    st1. if_cases K7; zify_cond K7.
    { assert (NR : sc_in_seq_range sc = false) by (apply (proj1 (H_seq_range_test sc ltac:(lia))); exact K7).
      unfold is_bouncing in OKF. rewrite NR in OKF. cbn [andb negb] in OKF.
      pcn. eapply (fw_ntf_fge _ t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL). exact OKF. }
    assert (SR : sc_in_seq_range sc = true).
    { destruct (sc_in_seq_range sc) eqn:E; [reflexivity|]. exfalso.
      apply (proj2 (H_seq_range_test sc ltac:(lia))) in E. lia. }
    assert (SR' : 7 <= sc < 39).
    { unfold sc_in_seq_range in SR. apply andb_true_iff in SR. destruct SR as [Sa Sb]. apply Z.leb_le in Sa.
      apply Z.ltb_lt in Sb. lia. }
    unfold is_bouncing in OKF. rewrite SR in OKF. cbn [andb] in OKF.
    st1.
    pose proof (u8arr_read segs m1 _ _ (sc - 7) _ (Z_to_bv 64 (s___malloc_context + (sc + -7) + 880))
      (H_bounces st m1 MR) (bouncess_nth st (sc - 7) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDB.
    pose proof (BND (sc - 7)) as BR.
    st1. clear RDB. st1.
    st1. if_cases K8; zify_cond K8; rewrite ?b8_unsigned, ?unsigned_lit in K8 by lia.
    { replace (100 <=? bounces st (sc - 7)) with false in OKF by (symmetry; apply Z.leb_gt; lia).
      cbn [negb] in OKF.
      pcn. eapply (fw_ntf_fge _ t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL). exact OKF. }
    replace (100 <=? bounces st (sc - 7)) with true in OKF by (symmetry; apply Z.leb_le; lia). cbn [negb] in OKF.
    st1. rewrite ?(unsigned_lit sc), ?Z.shiftl_mul_pow2 by p10_zl. change (2 ^ 3) with 8. st1.
    pose proof (u64arr_read segs m1 _ _ sc _ (Z_to_bv 64 (s___malloc_context + sc * 8 + 464)) (H_usages st m1 MR)
      (usages_nth st sc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDU.
    st1. clear RDU.
    st1. rewrite ?(unsigned_lit (m_last_idx mr)), ?Z.shiftl_mul_pow2 by p10_zl. change (2 ^ 3) with 8. st1. st1.
    st1. if_cases K9; zify_cond K9; rewrite ?wz_unsigned, ?unsigned_lit in K9 by lia.
    { replace (9 * (m_last_idx mr + 1) <=? usage st sc) with false in OKF by (symmetry; apply Z.leb_gt; lia).
      cbn [andb] in OKF.
      assert (HC : NTFC st g i = false) by (rewrite H_ntf_cond_unfold, HALLb, OKF; reflexivity).
      pcn. eapply (fw_ntf_notall _ t1 t2 _ _ _ _ _ t3 t4 t5 t6 m1 junk MC HC). }
    replace (9 * (m_last_idx mr + 1) <=? usage st sc) with true in OKF by (symmetry; apply Z.leb_le; lia).
    cbn [andb] in OKF.
    st1. st1. if_cases K10; zify_cond K10; rewrite ?unsigned_lit in K10 by lia.
    - replace (m_last_idx mr + 1 <? 20) with false in OKF by (symmetry; apply Z.ltb_ge; lia).
      assert (HC : NTFC st g i = false) by (rewrite H_ntf_cond_unfold, HALLb, OKF; reflexivity).
      pcn. eapply (fw_ntf_notall _ t1 t2 _ _ _ _ _ t3 t4 t5 t6 m1 junk MC HC).
    - replace (m_last_idx mr + 1 <? 20) with true in OKF by (symmetry; apply Z.ltb_lt; lia).
      pcn. eapply (fw_ntf_fge _ t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL). exact OKF. }
  assert (K678 :
    (m_maplen mr = 0 \/ m_last_idx mr <> 0) ->
    evt segs POST
      (MS (mkR ra sp' gp tp t0 t1 t2 s0 GUARD G SELF (Z_to_bv 64 sc) (Z_to_bv 64 maskw) (Z_to_bv 64 (m_last_idx mr))
               (Z_to_bv 64 (meta_word mr)) (Z_to_bv 64 s___malloc_size_classes) (Z_to_bv 64 (m_maplen mr))
               (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0xa0)) fc None m1 (seg_rom segs))).
  { intros COND.
    assert (STR : get_stride mr = 16 * size_class sc).
    { unfold get_stride. destruct COND as [C|C]; [rewrite (proj2 (Z.eqb_eq _ _) C), andb_false_r; reflexivity|].
      rewrite (proj2 (Z.eqb_neq _ _) C). reflexivity. }
    assert (MW5R : 0 <= Z.shiftr (meta_word mr) 5 < 2^64)
      by (rewrite Z.shiftr_div_pow2 by p10_zl; split; [apply Z.div_pos; p10_zl| apply Z.div_lt_upper_bound; p10_zl]).
    st1. st1. try rewrite (unsigned_lit (Z.shiftr (meta_word mr) 5)) by lia. rewrite (meta_word_sc2 _ MW). st1.
    st1. try rewrite (Z.mod_small (size_class sc)) by lia.
    st1. rewrite ?(unsigned_lit (size_class sc)), ?Z.shiftl_mul_pow2 by p10_zl. change (2 ^ 4) with 16.
    st1. if_cases Km; zify_cond Km; rewrite ?unsigned_lit in Km by lia.
    - pcn. eapply (fw_ntf_fge t0 t1 t2 _ _ _ _ t3 t4 t5 t6 m1 junk MC HALL).
      rewrite H_okf_unfold, FRZ, NB48. cbn [orb].
      replace (m_maplen mr =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      destruct (get_stride mr <? UNIT * size_class sc); reflexivity.
    - replace (Z_to_bv 64 (size_class sc * 16)) with (Z_to_bv 64 (get_stride mr)) by (rewrite STR; f_equal; lia).
      pcn. apply K690. lia. }
  st1. if_cases Km; zify_cond Km; rewrite ?unsigned_lit in Km by lia.
  { pcn. apply K678. left. lia. }
  st1. if_cases Kl; zify_cond Kl; rewrite ?unsigned_lit in Kl by lia.
  { pcn. apply K678. right. lia. }
  st1. st1. rewrite ?(unsigned_lit (meta_word mr)) by lia. rewrite land_pgmask by lia. rewrite (meta_word_pg _ MW). st1.
  st1. if_cases Km2; zify_cond Km2; rewrite ?unsigned_lit in Km2 by lia. 2:{ exfalso. lia. }
  replace (Z_to_bv 64 (4096 * m_maplen mr + -16)) with (Z_to_bv 64 (get_stride mr)).
  2:{ unfold get_stride. rewrite (proj2 (Z.eqb_eq _ _) Kl).
      replace (m_maplen mr =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb negb]. f_equal.
      unfold UNIT. lia. }
  pcn. apply K690. lia.
Qed.

Lemma fw_ntf_entry : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  RMREP st m -> stk segs m lo (bv_unsigned sp) ->
  evt segs POST
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 G (Z_to_bv 64 i) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s_nontrivial_free) fc None m (seg_rom segs)).
Proof using rc RMREP IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_ord3 H_guard H_transport_high H_meta_bounds H_meta_chunk
    H_actives H_conc_inj H_size_classes H_usages H_seq_range_test NTFC EHP H_ntf_cond_unfold H_okf_unfold H_eh_slot
    H_eh_mw H_eh_avail H_eh_freed H_eh_i H_eh_sc H_eh_next H_eh_ctx H_eh_g50 H_got H_bounces ra sp gp tp s0 s1 s2 s3 s4
    s5 s6 s7 s8 s9 s10 s11 F fc m st g i lo EH MI0 LO LOLE.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_ord3; @H_guard;
    @H_transport_high; @H_meta_bounds; @H_meta_chunk; @H_actives; @H_conc_inj; @H_size_classes; @H_usages;
    @H_seq_range_test; @NTFC; @EHP; @H_ntf_cond_unfold; @H_okf_unfold; @H_eh_slot; @H_eh_mw; @H_eh_avail; @H_eh_freed;
    @H_eh_i; @H_eh_sc; @H_eh_next; @H_eh_ctx; @H_eh_g50; @H_got; @H_bounces; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3;
    @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @st; @g; @i; @lo; @EH; @MI0; @LO; @LOLE]).
  intros until t6. intros MR ST.
  fw_eh_facts.
  pose proof MW as (LI & FB & SCR & ML).
  pose proof (meta_word_range _ MW) as MWR.
  pose proof (H_meta_bounds st m g MR MSL) as (GB0 & GB1 & GB2 & _).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof rmaskw_range as MWR'.
  pose proof (H_got st m MR) as G4. pose proof (H_guard st m MR) as G5.
  ord2_facts. ord3_facts. atop_facts. unfold wz in G4.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  st1. carve_frame 96%nat ST. st1. st1. st1. st1. st1.
  st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR1 : RMREP st mX)
      by (eapply H_transport_high; [exact MR | exact MU | exact WM | intros l h [E|[]]; inversion E; subst; atop_facts;
          lia]) end.
  clear MR G4 G5.
  lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -96) (CB 48 ?j :: _) |- _ =>
    set (junk48 := j) in H; clearbody junk48; rename H into FR end.
  fw_meta_chunk MR1 MSL CH.
  st1. st1. st1. rewrite ?sx32_wz_sxv by lia. st1.
  st1. rewrite ?(unsigned_lit i) by lia. rewrite (sllw1_word i) by lia.
  st1. rewrite ?(unsigned_lit (meta_word mr)) by lia.
  st1. rewrite ?(wz_unsigned (sxv _)) by (apply sxv_range). rewrite (Z.lor_comm (sxv (m_avail mr)) (sxv (m_freed mr))).
  st1. rewrite (meta_word_freeable _ MW).
  st1. rewrite (fw_meta_word_sc52 _ MW).
  clear CH.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MC : fw_mid_ctx mX junk48)
      by (split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact ST|]; split; [exact FR|exact MR1])
  end.
  st1. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  { assert (HC : NTFC st g i = false).
    { rewrite H_ntf_cond_unfold, H_okf_unfold.
      replace (m_freeable mr =? 0) with true by (symmetry; apply Z.eqb_eq; lia). apply andb_false_r. }
    pcn. eapply (fw_ntf_notall t0 t1 t2 _ _ _ _ _ t3 t4 t5 t6 _ junk48 MC HC). }
  st1. rewrite ?(wz_unsigned (sxv _)) by (apply sxv_range).
  rewrite ?(unsigned_lit (Z.lor _ _)) by (apply lor_range64; apply sxv_range).
  rewrite addw_word.
  replace (Z.land maskw 18446744073709551615) with maskw
    by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by p10_zl; symmetry; apply Z.mod_small; lia).
  replace (maskw + sxv (2 ^ i)) with (sxv (2 ^ i) + maskw) by lia.
  st1. st1. rewrite ?(unsigned_lit (meta_word mr)) by lia. rewrite (sllw2_word (meta_word mr)) by lia.
  rewrite (meta_word_mod32 _ MW).
  st1. rewrite addiw_m1_word.
  pose proof (sxv_range (sxv (2 ^ i) + maskw)) as R1. pose proof (sxv_range (2 ^ (m_last_idx mr + 1) - 1)) as R2.
  st1. if_cases K2; zify_cond K2; rewrite ?wz_unsigned in K2 by (apply sxv_range).
  - assert (HC : NTFC st g i = false).
    { rewrite H_ntf_cond_unfold. replace (mask + bit i =? mask_upto (m_last_idx mr)) with false; [reflexivity|].
      symmetry. apply Z.eqb_neq. unfold bit, mask_upto. intros E. apply K2.
      apply (proj2 (free_all_test (m_freed mr) (m_avail mr) i (m_last_idx mr) FRD AV HI ltac:(lia))). exact E. }
    pcn. eapply (fw_ntf_notall t0 t1 t2 _ _ _ _ _ t3 t4 t5 t6 _ junk48 MC HC).
  -
    apply (proj1 (free_all_test (m_freed mr) (m_avail mr) i (m_last_idx mr) FRD AV HI ltac:(lia))) in K2.
    pcn. eapply (fw_ntf_okchk t0 t1 t2 _ _ _ t3 t4 t5 t6 _ junk48 MC); [unfold bit, mask_upto; exact K2 | lia].
Qed.
End FW_ENTRY.

(** Module RF_ntf_G's walks (nontrivial_free's nested call through get_meta, and its return).  get_meta's walk is
    p9_get_meta_walk of zshared/P9.v: a hypothesis here with its statement (get_meta's address for its za).  The kit's
    group, area and context theorems are hypotheses with the kit's statements; the groups' header cells are a projection
    of RMREP. *)
Hypothesis H_get_meta_walk : forall (Kc : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (P G B A : Z)
    (b3 off16 avail freed last_idx freeable sc maplen secret : Z) (prev next : word),
  let idx := Z.land b3 31 in
  let mword := last_idx + 32 * freeable + 64 * sc + 4096 * maplen in
  bv_unsigned a0 = P -> P mod 16 = 0 -> 16 * off16 + 16 <= P -> P + 16 <= 2^64 ->
  B = P - 16 * off16 - 16 -> A = G - G mod 4096 -> 0 <= G -> G + 40 <= 2^64 ->
  ov_read_bytes segs m (wa (P - 4)) 1 = Some [b8 0] ->
  ov_read_bytes segs m (wa (P - 3)) 1 = Some [b8 b3] ->
  ov_read_bytes segs m (wa (P - 2)) 2 = Some (le2 (wz off16)) ->
  ov_read_bytes segs m (wa B) 8 = Some (le8 (wz G)) ->
  rw_cells segs m G [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  ov_read_bytes segs m (wa A) 8 = Some (le8 (wz secret)) ->
  ov_read_bytes segs m (wa s___malloc_context) 8 = Some (le8 (wz secret)) ->
  (sc < 48 -> ov_read_bytes segs m (wa (s___malloc_size_classes + 2 * sc)) 2 = Some (le2 (wz (size_class sc)))) ->
  0 <= b3 < 256 -> 0 <= off16 < 65536 -> 0 <= avail < 2^32 -> 0 <= freed < 2^32 -> 0 <= secret < 2^64 ->
  0 <= last_idx < 32 -> 0 <= freeable < 2 -> 0 <= sc < 64 -> 0 <= maplen < 2^40 ->
  idx <= last_idx -> Z.testbit avail idx = false -> Z.testbit freed idx = false ->
  (sc < 48 -> size_class sc * idx <= off16 < size_class sc * (idx + 1)) ->
  (48 <= sc -> sc = 63) ->
  (maplen <> 0 -> off16 <= maplen * 256 - 1) ->
  (forall a2 a3 a4 a5 : word,
     Kc (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) (wz off16) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
              t6) F (ret_pc ra) fc None m (seg_rom segs))) ->
  evt segs Kc
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
          (Z_to_bv 64 s_get_meta) fc None m (seg_rom segs)).
Hypothesis H_group_conc : forall st b gh, RWF st -> (s_groups st) !! b = Some gh ->
  exists r, (s_regions st) !! (fst b) = Some r /\ conc st b = r_base r + snd b
            /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0
            /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <= ATOP.
Hypothesis H_groups : forall st m, RMREP st m -> forall b gh, (s_groups st) !! b = Some gh ->
  exists w8 : byte, rw_cells segs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8]
                    /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Hypothesis H_area_check_read : forall st m a ar,
  RMREP st m -> (s_areas st) !! a = Some ar ->
  ov_read_bytes segs m (wa (conc st a)) 8 = Some (le8 (wz SECRET)).
Hypothesis H_ctx_secret_read : forall st m,
  RMREP st m -> ov_read_bytes segs m (wa s___malloc_context) 8 = Some (le8 (wz (SECRET * c_init_done (ctx st)))).
Hypothesis H_group_hdr_zero : forall st m p gh bs,
  RMREP st m -> (s_groups st) !! p = Some gh ->
  (forall o, 0 <= o < 12 -> exists h, cell_read (get_shadow st (fst p)) (snd p + o) = Unknown h) ->
  length bs = 8%nat ->
  RMREP (del_group p st) (write_to_mem m (wa (conc st p)) bs).
Hypothesis H_grp_del_eq : forall st m g p, RMREP (del_group p st) m -> RMREP (grp_del st g p) m.
Hypothesis H_fp_group : forall st lo sp a b gh, (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 8 ->
  RFP st lo sp a.

(* rnest_call_post of Plain/PlainNontrivialFreeAndFree.v (module RF_ntf_G), with segs, the kit's Variables,
   s___malloc_context for the context's address and nontrivial_free's own addresses as sums over s_nontrivial_free *)
Definition p10_rnest_call_post (sp gp tp s1 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (g p : aptr) (G1 idx : Z) (fr : list cell)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 (s_nontrivial_free + 0x288)) (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2
                  (Z_to_bv 64 (conc st p)) s1 (Z_to_bv 64 G1) (Z_to_bv 64 idx) a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 s___malloc_context) (Z_to_bv 64 (conc st g)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s_nontrivial_free) fc None m' (seg_rom segs)
    /\ RPRES (RFP st lo (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -96)
    /\ rw_cells segs m' (bv_unsigned sp + -96) fr
    /\ RMREP st' m'.

Lemma fw_ntf_nest_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (fr : list cell) st (g p base1 g1 : aptr) (ghp gh1 : ghdr) (ar1 : area)
    (b3 lo8 hi8 off16 lo : Z),
  let mr := get_meta_rec st g in
  let mr1 := get_meta_rec st g1 in
  let idx1 := Z.land b3 31 in
  RMREP st m -> mem_inv segs m -> meta_slot st g -> mw_ok mr -> m_maplen mr = 0 -> m_mem mr = Some p ->
  (s_groups st) !! p = Some ghp ->
  (forall o, 0 <= o < 12 -> exists h, cell_read (get_shadow st (fst p)) (snd p + o) = Unknown h) ->
  bytes_at segs m (conc st p - 4) [b8 0; b8 b3; b8 lo8; b8 hi8] ->
  0 <= b3 < 256 -> 0 <= lo8 < 256 -> 0 <= hi8 < 256 -> off16 = lo8 + 256 * hi8 ->
  base1 = aadd p (- (UNIT * off16) - UNIT) ->
  (s_groups st) !! base1 = Some gh1 -> g_meta gh1 = Some g1 -> meta_slot st g1 -> m_mem mr1 = Some base1 ->
  0 <= m_avail mr1 < 2^32 -> 0 <= m_freed mr1 < 2^32 -> 0 <= m_last_idx mr1 < 32 -> 0 <= m_freeable mr1 < 2 ->
  0 <= m_sizeclass mr1 < 64 -> 0 <= m_maplen mr1 < 2^40 ->
  (s_areas st) !! (area_of g1) = Some ar1 -> a_check ar1 = c_secret (ctx st) -> 0 <= c_secret (ctx st) < 2^64 ->
  c_init_done (ctx st) = 1 ->
  idx1 <= m_last_idx mr1 -> Z.testbit (m_avail mr1) idx1 = false -> Z.testbit (m_freed mr1) idx1 = false ->
  (m_sizeclass mr1 < 48 -> size_class (m_sizeclass mr1) * idx1 <= off16 < size_class (m_sizeclass mr1) * (idx1 + 1)) ->
  (48 <= m_sizeclass mr1 -> m_sizeclass mr1 = 63) ->
  (m_maplen mr1 <> 0 -> off16 <= m_maplen mr1 * 256 - 1) ->
  rw_cells segs m (bv_unsigned sp + -96) fr -> cells_size fr = 96%nat ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (p10_rnest_call_post sp gp tp s1 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m (grp_del st g p) g p (conc st g1)
              idx1 fr)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) a1
               (wz (meta_word mr)) a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x25c)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES RWF IMG_LO SEG_TOP ZCN ZOKN H_regions H_wf H_area_conc H_group_conc H_groups
    H_meta_bounds H_meta_chunk H_group_read H_area_check_read H_ctx_secret_read H_size_classes H_get_meta_walk
    H_group_hdr_zero H_grp_del_eq H_munch_cov H_fp_stack H_fp_group.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @RWF; @IMG_LO; @SEG_TOP; @ZCN; @ZOKN; @H_regions; @H_wf;
    @H_area_conc; @H_group_conc; @H_groups; @H_meta_bounds; @H_meta_chunk; @H_group_read; @H_area_check_read;
    @H_ctx_secret_read; @H_size_classes; @H_get_meta_walk; @H_group_hdr_zero; @H_grp_del_eq; @H_munch_cov; @H_fp_stack;
    @H_fp_group]).
  intros until lo. intros mr mr1 idx1 MR MI MSL MW HML Hmem Hp UNK HDR B3 LO8 HI8 O16 Hb1 Hgh1 Hg1 MS1 Hmem1
         AV1 FR1 LI1 FB1 SC1 ML1 Har1 Hchk SEC HID Hidx Hav Hfr Hsc Hsc63 Hml FR FRL ST LO LOLE. subst mr mr1.
  pose proof sec_range as SECR.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  pose proof (meta_word_maplen _ MW) as M12.
  pose proof (H_meta_bounds st m g MR MSL) as GB. pose proof (H_meta_bounds st m g1 MR MS1) as G1B.
  pose proof FR as [[WFfr _] _]. pose proof (cells_bytes_length _ WFfr) as LFR. rewrite FRL in LFR.
  pose proof (H_wf st m MR) as WF.
  destruct (H_group_conc st p ghp WF Hp) as (r & Hr & Cp & Kr & Sp0 & Sp1 & SpA & RB0 & RBC).
  destruct (H_regions st m MR _ r Hr) as (_ & RBAL & _ & _ & _). pose proof (round_up_pg_ge (r_len r)) as RU.
  destruct (H_group_conc st base1 gh1 WF Hgh1) as (rb & Hrb & _ & _ & Bb0 & Bb1 & BbA & _ & _).
  rewrite Hb1 in Hrb. cbn [aadd fst] in Hrb. rewrite Hr in Hrb. inversion Hrb; subst rb. clear Hrb.
  assert (HBc : conc st base1 = conc st p - 16 * off16 - 16).
  { rewrite Hb1. rewrite conc_aadd by (cbn; rewrite Hr; eauto). unfold UNIT. lia. }
  rewrite Hb1 in Bb0. cbn [aadd snd] in Bb0.
  pose proof MS1 as (a & ara & k & Ha & Hkk & Eg).
  destruct (H_area_conc st a ara WF Ha) as (rg & Hrg & Ca & Sa0 & Sa1 & AAL & ANG & RgB0 & RgBAL & RgBC).
  assert (HG : conc st g1 = r_base rg + snd a + (AREA_HDR + META_SIZE * k)).
  { rewrite Eg, conc_aadd by (rewrite Hrg; eauto). rewrite Ca. reflexivity. }
  assert (Hao : area_of g1 = a).
  { rewrite Eg. unfold AREA_HDR, META_SIZE. apply area_of_slot; [exact AAL | unfold NSLOTS in Hkk; lia]. }
  assert (HGm : conc st g1 mod 4096 = AREA_HDR + META_SIZE * k).
  { rewrite HG. apply page_off_mod; [exact RgBAL | exact AAL | unfold AREA_HDR, META_SIZE, NSLOTS in *; lia]. }
  assert (P16m : conc st p mod 16 = 0) by (rewrite Cp; apply base16_mod; assumption).
  unfold AREA_HDR, META_SIZE, NSLOTS in *. atop_facts.
  assert (HAeq : r_base rg + snd a = conc st g1 - conc st g1 mod 4096) by lia.
  change (frozen (conc st p mod 16 = 0)) in P16m.
  change (frozen (r_base rg + snd a = conc st g1 - conc st g1 mod 4096)) in HAeq.
  clear HGm AAL RBAL RgBAL SpA BbA.
  destruct GB as (GB0 & GB1 & GB2 & _). destruct G1B as (G1B0 & G1B1 & G1B2 & _).
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (conc st p, conc st p + 8)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  st1. rewrite ?(unsigned_lit (meta_word _)) by lia. rewrite M12, HML. st1. if_cases K; zify_cond K.
  { exfalso. apply K. reflexivity. } clear K.
  fw_meta_chunk MR MSL CH. rewrite Hmem in CH. cbn [oconc] in CH.
  st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (H_group_read st mX base1 gh1 MR Hgh1) as [RG _];
    pose proof (H_meta_chunk st mX g1 MR MS1) as MM;
    pose proof (H_area_check_read st mX (area_of g1) ar1 MR Har1) as RA;
    pose proof (H_ctx_secret_read st mX MR) as RC;
    pose proof (bytes_at_read segs mX _ _ 0 1 HDR ltac:(p10_zl) ltac:(cbn; p10_zl)) as R4;
    pose proof (bytes_at_read segs mX _ _ 1 1 HDR ltac:(p10_zl) ltac:(cbn; p10_zl)) as R3;
    pose proof (bytes_at_read segs mX _ _ 2 2 HDR ltac:(p10_zl) ltac:(cbn; p10_zl)) as R2
  end.
  rewrite Hg1 in RG. unfold pw in RG. cbn [oconc] in RG.
  unfold meta_cells in MM. rewrite Hmem1 in MM. unfold pw in MM. cbn [oconc] in MM. unfold meta_word in MM.
  rewrite Hao, Ca in RA. rewrite HID, Z.mul_1_r in RC.
  change (firstn 1 (skipn (Z.to_nat 0) [b8 0; b8 b3; b8 lo8; b8 hi8])) with [b8 0] in R4.
  change (firstn 1 (skipn (Z.to_nat 1) [b8 0; b8 b3; b8 lo8; b8 hi8])) with [b8 b3] in R3.
  change (firstn 2 (skipn (Z.to_nat 2) [b8 0; b8 b3; b8 lo8; b8 hi8])) with [b8 lo8; b8 hi8] in R2.
  replace (conc st p - 4 + 0) with (conc st p - 4) in R4 by lia.
  replace (conc st p - 4 + 1) with (conc st p - 3) in R3 by lia.
  replace (conc st p - 4 + 2) with (conc st p - 2) in R2 by lia.
  rewrite <- (le2_lohi lo8 hi8) in R2 by lia. rewrite <- O16 in R2.
  st1.
  lazymatch goal with |- evt _ ?Q _ => apply (evt_cut segs (evt segs Q) Q); [| intros ms' HK; exact HK] end.
  eapply H_get_meta_walk with (P := conc st p) (G := conc st g1) (B := conc st base1) (A := r_base rg + snd a)
      (b3 := b3) (off16 := off16) (avail := m_avail (get_meta_rec st g1)) (freed := m_freed (get_meta_rec st g1))
      (last_idx := m_last_idx (get_meta_rec st g1)) (freeable := m_freeable (get_meta_rec st g1))
      (sc := m_sizeclass (get_meta_rec st g1)) (maplen := m_maplen (get_meta_rec st g1)) (secret := SECRET);
    [ lazymatch goal with
      | |- ov_read_bytes _ _ (wa (_ - 4)) 1 = _ => exact R4
      | |- ov_read_bytes _ _ (wa (_ - 3)) 1 = _ => exact R3
      | |- ov_read_bytes _ _ (wa (_ - 2)) 2 = _ => exact R2
      | |- ov_read_bytes _ _ (wa (conc _ _)) 8 = _ => exact RG
      | |- ov_read_bytes _ _ (wa s___malloc_context) 8 = _ => exact RC
      | |- ov_read_bytes _ _ (wa (r_base _ + snd _)) 8 = _ => exact RA
      | |- rw_cells _ _ (conc _ _) _ => exact MM
      | |- _ -> ov_read_bytes _ _ _ 2 = _ => intros Hlt; apply H_size_classes; [assumption | lia]
      | |- _ =>
        clear - Cp Sp0 Sp1 RB0 RBC P16m Bb0 HBc HAeq G1B0 G1B1 B3 LO8 HI8 O16 AV1 FR1 SECR LI1 FB1 SC1 ML1 Hidx Hav Hfr
          Hsc Hsc63 Hml;
        first [ exact P16m | exact HAeq | exact Hidx | exact Hav | exact Hfr | exact Hsc | exact Hsc63 | exact Hml
              | lia | unfold wz; rewrite ?unsigned_lit by lia; lia | unfold UNIT in *; lia ]
      end ..
    | intros ga2 ga3 ga4 ga5 ].
  apply (evtF_evt segs allF). ret_norm. apply evt_evtF_allF.
  st1.
  unfold wa in R3. unfold wz. replace (conc st p - 3) with (conc st p + -3) in R3 by lia.
  st1.
  clear CH MM RG RA RC R4 R2.
  destruct (H_groups st m MR p ghp Hp) as (w8 & RWp & _).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (rw_cells_store_ok_at segs mX _ _ 0 (C8 (pw st (g_meta ghp))) 8 (Z_to_bv 64 (conc st p)) RWp eq_refl
                  eq_refl ltac:(unfold wa; f_equal; lia)) as SOK end.
  clear RWp.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (H_group_hdr_zero st mX p ghp (le8 (Z_to_bv 64 0)) MR Hp UNK (length_le8 _)) as MR2
  end.
  fw_raw_store_finish (conc st p) (le8 (Z_to_bv 64 0)) FR ST MU WM SOK.
  apply (H_grp_del_eq st _ g p) in MR2.
  st1. st1. rewrite Z.add_0_r.
  apply evt_done. unfold p10_rnest_call_post. do 14 eexists.
  split. { unfold idx1. rewrite ?zxb_b8 by lia. unfold wz. rewrite ?(wz_unsigned b3), ?(unsigned_lit b3) by lia.
           cbv delta [mkR]. reflexivity. }
  split.
  { apply (H_munch_cov (RFP st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
    cbn [ivs_covered]. repeat split; intros x Hx.
    + apply H_fp_stack. lia.
    + eapply H_fp_group; [exact Hp | lia]. }
  split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR| exact MR2].
Qed.

Lemma fw_ntf_nest_ret : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) F fc (m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) (st0 st : mstate) (g : aptr)
    (lo : Z),
  RMREP st m -> mem_inv segs m -> meta_slot st g -> fm_facts st g ->
  conc st g = conc st0 g ->
  s1 = Z_to_bv 64 RSSP ->
  rw_cells segs m (bv_unsigned sp + -96) (p10_rntf_frame junk s3o s2o s1o s0o raw) ->
  stk segs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt segs (RRETP raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m (MallocKit_B.fm_st st g) a0 a1)
      (MS (mkR (Z_to_bv 64 (s_nontrivial_free + 0x288)) (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 a0 a1
               a2 a3 a4 a5 a6 a7 (Z_to_bv 64 s___malloc_context) (Z_to_bv 64 (conc st0 g)) s4 s5 s6 s7 s8 s9 s10 s11 t3
               t4 t5 t6)
          F (Z_to_bv 64 (s_nontrivial_free + 0x288)) fc None m (seg_rom segs)).
Proof using rc RMREP RFP RPRES IMG_LO SEG_TOP RSSP ZCN ZOKN H_ord H_guard H_transport_high H_munch_cov
    H_fp_stack H_meta_bounds H_meta_chunk H_put_meta_frame H_fp_meta H_ctx_head H_fp_ctx H_ctx_frameW RRETP H_rretp.
  ltac2:(PinC.pin_clear [@rc; @RMREP; @RFP; @RPRES; @IMG_LO; @SEG_TOP; @RSSP; @ZCN; @ZOKN; @H_ord; @H_guard;
    @H_transport_high; @H_munch_cov; @H_fp_stack; @H_meta_bounds; @H_meta_chunk; @H_put_meta_frame; @H_fp_meta;
    @H_ctx_head; @H_fp_ctx; @H_ctx_frameW; @RRETP; @H_rretp]).
  intros until lo. intros MR MI MSL FMF Hcg S1 FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  atop_facts.
  st1. st1. st1.
  rewrite <- Hcg.
  eapply (fw_ntf_fm _ sp gp tp _ _ _ s0 s1 a1 a0 _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ F fc m junk raw s0o s1o
            s2o s3o st g lo);
    first [exact MR | assumption | exact MSL | exact FMF | exact S1 | exact FR | exact ST | atop_facts; lia].
Qed.
End CANSEC1.
End ZFREE.
