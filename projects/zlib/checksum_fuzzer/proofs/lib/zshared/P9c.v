(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the walks of __libc_malloc_impl written once for the plain and UBSan builds, over
   its code facts (each build's addresses and kit definitions as section variables, each kit theorem that the walks use
   as a section hypothesis with its statement, lemmas and definitions renamed with the prefix p9_), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_bigw.v (lines 35-52, 55-63,
   65-76, 78-91, 108-124, 126-141, 143-158, 160-170, 172-243, 247-259, 261-384: adapted from the Ltac raw_store_finishR;
   rzeros_bytes_at, lor_land_2048_4064, rbig_word_eq, rbig_fail1_walk, rbig_fail2b_walk, rbig_fail2a_walk, rseq_post,
   rbig_seq_walk, G, MR, TK, G0, MSL, RR, GN, AN, SHN, HC, CR, NR, CLO, rbig_succ_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v (lines 25-26, 28-29,
   37-48, 50-60, 62-68, 72-78, 89-97, 99-228, 230-238, 240-261: the bodies of rDB32, rdbi, rclz_v4, rclz_pow; the
   statements of rdbi_range, rdebruijn_read, mul_srliw27, rclz_pow_eq; rentry_post, rmalloc_entry_walk, rentry_big_post,
   rentry_big_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines
   62-68, 73-79, 81-86, 104-110, 119-131, 133-134, 197-208, 283-288, 411-419, 421-429, 698-705: the bodies of rsecw,
   rctx_head_cells; parts of the bodies of rmrep_ctx, rmrep_globals, rshadow_rep, rmrep_shadow, rregions_wf, rmrep; the
   statements of rsize_classes_read, rarea_lr_lo, rarea_conc, rgroup_conc, rmrep_hdr_havoc);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 26-32, 74-116,
   118-204, 457-481: the body of rrepfoot; the statements of rmrep_transport_unowned, rmrep_put_meta_frame,
   rmrep_ctx_frameW); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_fp.v (lines
   24-26, 267-294, 296-306, 399-414: the statements of rreserved_disjoint2, rmeta_chunk_facts, rregion_facts,
   rmalloc_fp_mono); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A2.v (lines
   385-403, 406-433: the statements of rmrep_put_group_new, rmrep_set_mmap_counter);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B3.v (lines 46-65: the
   statement of rmrep_set_seq);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_join.v (lines 26-46, 48-58,
   78-85, 87-90, 92-93, 118-127: the bodies of renf_hyp, rfail_hyp; the statements of rframe_after_call,
   rmalloc_fp_sp_mono, rmalloc_fp_st_mono, rauxv_ok_malloc_fp);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RAllocSlot_iface.v (lines 24-25, 28-29,
   33-53, 55-73: the statements of RAS_STACK_ge, RAS_STACK_mono; the bodies of ras_post, ralloc_slot_stmt);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 136-138, 317-321,
   363-366: the statements of rimplT_from_evt, rauxv_ok_weaken, rpres_except_trans, rpres_except_mono);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 218-228: the
   statement of runlock_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_enf.v (lines 25-48:
   renf_glue_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_small.v
   (lines 26-31, 35-36, 38, 40-54, 58-234, 239-270, 273-282, 284-292, 294-341, 344-374, 377-387, 395-397, 399, 401-402,
   404, 507-512, 514, 516-517, 519, 521-611, 621-626, 628, 630-631, 633: rcoarse_post, st1, MF, MI, ractive_ptr_facts,
   rcoarse_walk, mul_srliw27_sxv, rfc_post, rfast_walk, rcore0_walk, HENF, TP, LO, NT, BL, RAS, HFAIL, MR0,
   ras_call_implT; adapted from the Ltac mem_after_store), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia on
   goals with no variable and no evar replaced by a boolean computation over their numerals (Local Ltac zg9). *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 12 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   13 comments are reworded. *)
(* The walks of __libc_malloc_impl over its code facts, in one Section over its addresses and the malloc kit's
   definitions and theorems. Each build's Link files prove the build's lemmas about __libc_malloc_impl from them. *)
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require MallocBlocks MallocHINV
  Malloc_iface Malloc_fp HeapMalloc_MallocJoinAndMallocEnf HeapMalloc_MallocSmallAndMallocCore F_malloc_big
  F_malloc_top MallocFacts_AM MallocFacts_AMP.
Import MallocBlocks MallocHINV Malloc_iface Malloc_fp HeapMalloc_MallocJoinAndMallocEnf.F_malloc_enf
  HeapMalloc_MallocJoinAndMallocEnf.F_malloc_join HeapMalloc_MallocSmallAndMallocCore.F_malloc_small
  HeapMalloc_MallocSmallAndMallocCore.F_malloc_core F_malloc_big F_malloc_top MallocFacts_AM MallocFacts_AMP.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require MallocFacts_inv4
  MallocFacts_inv2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymPlain.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymPlain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import P9h.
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
Local Unset Keyed Unification.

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

(* __libc_malloc_impl's code: 880 bytes, 220 instructions; the parameters are the record's fields *)
Definition p9_malloc_impl_items (s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228
    s___malloc_size_classes s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe : Z) : list item :=
  [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x01413023;
   IW 0xffffe5b7; IW 0xfff5859b; IW 0x0015d593; IW 0x02b56a63; IJ 1 s____errno_location; IW 0x00c00593;
   IW 0x00b52023; IW 0x00000513; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983;
   IW 0x00013a03; IW 0x03010113; IW 0x00008067; IW 0x00050413; IW 0x00020537; IW 0xfec5051b; IA 11 s___malloc_lock;
   IL (addi_word 9 11) s___malloc_lock 4; IW 0x06a46663; IW 0x01440993; IW 0x00300613; IW 0x02200693;
   IW 0xfff00713; IW 0xfff00913; IW 0x00000513; IW 0x00098593; IW 0x00000793; IJ 1 s___mmap; IW 0xfb2500e3;
   IW 0x00050a13; IA 10 s___libc_p3; IL (load_word 4 10 10) s___libc_p3 4; IW 0x00050863; IA 10 s___malloc_lock;
   IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___lock; IW 0x3984c503; IW 0x0ff00593; IW 0x0cb51063;
   IW 0x3404bc23; IW 0x3604b023; IW 0x3604b423; IW 0x3604b823; IW 0x00100513; IW 0x0ac0006f; IW 0x00340513;
   IW 0x09d00593; IA 12 d_228; IW 0x00455a13; IL (addi_word 19 12) d_228 8; IW 0x10b46263; IW 0x001a0513;
   IW 0x077cb5b7; IW 0x0025561b; IW 0x00a66633; IW 0x0015551b; IW 0x53158593; IW 0x00a66633; IW 0x0026561b;
   IW 0x00a66533; IW 0x00455613; IW 0x00a66533; IW 0x00855613; IW 0x00a66533; IW 0x02151613; IW 0x03165613;
   IW 0x00a66533; IW 0x00150613; IW 0xfff54513; IW 0x00a67533; IW 0x02b50533; IW 0x01b5551b; IW 0x00a98533;
   IW 0x00054503; IW 0x07900593; IA 12 s___malloc_size_classes; IW 0x00251513; IW 0x07c54513; IW 0x40a585b3;
   IW 0x00159693; IL (addi_word 11 12) s___malloc_size_classes 20; IW 0x00d586b3; IW 0x0006d603; IW 0x06ca6063;
   IW 0x07a00613; IW 0x05c0006f; IW 0x00150513; IW 0x38a48c23; IJ 1 s___malloc_alloc_meta; IW 0x0c050063;
   IW 0x00050913; IW 0x00000993; IW 0x01453823; IW 0x00aa3023; IW 0x00001537; IW 0xfe05051b; IW 0x00a405b3;
   IW 0x03358593; IW 0x8005f593; IW 0x00a5e533; IW 0x02a93023; IW 0x00092e23; IW 0x00092c23; IW 0x0144a503;
   IW 0x00150513; IW 0x00a4aa23; IW 0x1540006f; IW 0x07800613; IW 0x40a60633; IW 0x00161513; IW 0x00a58533;
   IW 0x00055503; IW 0x00aa3533; IW 0x00154513; IW 0x00a66a33; IA 10 s___libc_p3;
   IL (load_word 4 10 10) s___libc_p3 4; IW 0x00050863; IA 10 s___malloc_lock;
   IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___lock; IW 0x000a059b; IW 0x00359513; IW 0x00a48533;
   IW 0x05853903; IW 0x08091e63; IW 0x00600613; IW 0x08c58a63; IW 0xffca059b; IW 0x01b00613; IW 0x08b66463;
   IW 0x001a7593; IW 0x00059663; IW 0x1d853503; IW 0x02050463; IW 0x00000913; IW 0x07c0006f; IA 10 s___malloc_lock;
   IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___unlock; IW 0x000a0513; IW 0x00098593; IJ 1 s___munmap;
   IW 0xdd5ff06f; IW 0x001a6513; IW 0x0005059b; IW 0x00359593; IW 0x00b485b3; IW 0x0585b603; IW 0x1d85b583;
   IW 0x00060a63; IW 0x01862683; IW 0x00069863; IW 0x01c62603; IW 0x00061463; IW 0x00358593; IW 0x00d00613;
   IW 0x00c5e463; IW 0x000a0513; IW 0x0005059b; IW 0x00359593; IW 0x00b485b3; IW 0x0585b903; IW 0x00050a13;
   IW 0x00090663; IW 0x01892503; IW 0x0080006f; IW 0x00000513; IW 0x40a005bb; IW 0x00b575b3; IW 0x02058863;
   IW 0x40a0063b; IW 0x077cb6b7; IW 0x00c57633; IW 0x53168693; IW 0x02d60633; IW 0x01b6561b; IW 0x00c98633;
   IW 0x00064983; IW 0x40b5053b; IW 0x00a92c23; IW 0x0280006f; IW 0x000a091b; IW 0x00090513; IW 0x00040593;
   IJ 1 s_alloc_slot; IW 0x04054863; IW 0x00050993; IW 0x00391913; IW 0x01248933; IW 0x05893903; IW 0x0144aa03;
   IW 0x00048513; IJ 1 s___unlock; IW 0x00090513; IW 0x00098593; IW 0x00040613; IW 0x000a0693; IW 0x02813083;
   IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x00013a03; IW 0x03010113; IJ 0 s_enframe;
   IA 10 s___malloc_lock; IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___unlock; IW 0xccdff06f].

(* own helpers of the walks that name no field *)
Lemma p9_lor_land_2048_4064 x : 0 <= x -> Z.lor (Z.land x 18446744073709549568) 4064 = Z.lor (Z.land x
  18446744073709547520) 4064.
Proof.
  intros Hx. apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec, !Z.land_spec.
  change 18446744073709549568 with (Z.ldiff (Z.ones 64) (Z.ones 11)). change 18446744073709547520 with (Z.ldiff (Z.ones 64) (Z.ones 12)).
  rewrite !Z.ldiff_spec, !Z.testbit_ones by zg9.
  assert (T4064 : Z.testbit 4064 i = ((5 <=? i) && (i <? 12))).
  { change 4064 with (Z.ldiff (Z.ones 12) (Z.ones 5)). rewrite Z.ldiff_spec, !Z.testbit_ones by zg9.
    destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i 12); destruct (Z.ltb_spec i 5); destruct (Z.leb_spec 5 i); cbn; try reflexivity; lia. }
  rewrite T4064.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i 64); destruct (Z.ltb_spec i 11); destruct (Z.ltb_spec i 12); destruct (Z.leb_spec 5 i); cbn;
    rewrite ?andb_true_r, ?andb_false_r, ?orb_true_r, ?orb_false_r; try reflexivity; try lia.
Qed.

Lemma p9_rbig_word_eq rid n : 0 <= n < 2^32 ->
  Z.lor (Z.land (n + 4064 + 51) 18446744073709549568) 4064 = meta_word (big_meta rid n).
Proof.
  intros Hn. rewrite p9_lor_land_2048_4064 by lia. rewrite p9_land_m4096 by lia.
  unfold meta_word, big_meta. cbn [m_last_idx m_freeable m_sizeclass m_maplen]. rewrite big_ml_eq by lia.
  replace (n + 4064 + 51) with (n + 4115) by lia.
  assert (D : Z.land (n + 4115 - (n + 4115) mod 4096) 4064 = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    replace (n + 4115 - (n + 4115) mod 4096) with (4096 * ((n + 4115) / 4096)) by (Z.div_mod_to_equations; lia).
    destruct (Z.lt_ge_cases i 12).
    - rewrite Z.mul_comm. change 4096 with (2 ^ 12). rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - replace (Z.testbit 4064 i) with false; [apply andb_false_r|]. symmetry. apply Z.bits_above_log2; [zg9|]. cbn. lia.
      }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D. Z.div_mod_to_equations. lia.
Qed.

Section P9IM_RC. Context {rc : runConstT}.

Section P9IM.
Variables (segs : list Segment) (za : Z).
Variables (s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
           s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe : Z).
Variables (s___malloc_context s___libc_p30 g___stack_chk_guard s___stack_chk_guard : Z).
Variables (img_lo img_hi img_rw img_top : Z).
Hypothesis ZCA : code_at segs za (fill za (p9_malloc_impl_items s____errno_location s___malloc_lock s___mmap
  s___libc_p3 s___lock d_228 s___malloc_size_classes s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot
  s_enframe)).
Hypothesis ZOK : items_okb za 0 (p9_malloc_impl_items s____errno_location s___malloc_lock s___mmap s___libc_p3
  s___lock d_228 s___malloc_size_classes s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe) = true.
Hypothesis ZRG_g___stack_chk_guard : img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x1000 <= img_hi.
Hypothesis ZRG_s___stack_chk_guard : img_lo <= s___stack_chk_guard /\ s___stack_chk_guard + 0x1000 <= img_hi.
Hypothesis ZRG_s___malloc_lock : img_lo <= s___malloc_lock /\ s___malloc_lock + 0x1000 <= img_hi.
Hypothesis ZRG_s___malloc_context : img_lo <= s___malloc_context /\ s___malloc_context + 0x1000 <= img_hi.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
(* address facts, proved in each link by computation: the lock word sits 8 bytes below the context,
   and the malloc globals lie in [img_rw, img_top) *)
Hypothesis ZORD : ((s___malloc_lock + 8 =? s___malloc_context)
  && (img_rw <=? s___malloc_context) && (s___malloc_context + 928 <=? img_top)
  && (img_rw <=? s___malloc_lock) && (s___malloc_lock + 4 <=? img_top) && (img_rw <=? s___libc_p3)
  && (s___libc_p3 + 1 <=? img_top) && (img_rw <=? s___libc_p30) && (s___libc_p30 + 8 <=? img_top)
  && (img_rw <=? g___stack_chk_guard) && (g___stack_chk_guard + 8 <=? img_top)
  && (img_rw <=? s___stack_chk_guard) && (s___stack_chk_guard + 8 <=? img_top)
  && (img_lo <=? img_rw) && (img_rw <=? img_top))%bool = true.
Lemma p9_im_lock_ctx : s___malloc_lock + 8 = s___malloc_context.
Proof using s___malloc_lock s___libc_p3 s___malloc_context s___libc_p30 g___stack_chk_guard s___stack_chk_guard img_lo
  img_rw img_top ZORD.
  ltac2:(PinC.pin_clear [@s___malloc_lock; @s___libc_p3; @s___malloc_context; @s___libc_p30; @g___stack_chk_guard;
  @s___stack_chk_guard; @img_lo; @img_rw; @img_top; @ZORD]).
  lia.
Qed.
Lemma p9_im_ord : img_rw <= s___malloc_context /\ s___malloc_context + 928 <= img_top /\ img_rw <= s___malloc_lock
  /\ s___malloc_lock + 4 <= img_top /\ img_rw <= s___libc_p3 /\ s___libc_p3 + 1 <= img_top
  /\ img_rw <= s___libc_p30 /\ s___libc_p30 + 8 <= img_top /\ img_rw <= g___stack_chk_guard
  /\ g___stack_chk_guard + 8 <= img_top /\ img_rw <= s___stack_chk_guard /\ s___stack_chk_guard + 8 <= img_top
  /\ img_lo <= img_rw /\ img_rw <= img_top.
Proof using s___malloc_lock s___libc_p3 s___malloc_context s___libc_p30 g___stack_chk_guard s___stack_chk_guard img_lo
  img_rw img_top ZORD.
  ltac2:(PinC.pin_clear [@s___malloc_lock; @s___libc_p3; @s___malloc_context; @s___libc_p30; @g___stack_chk_guard;
  @s___stack_chk_guard; @img_lo; @img_rw; @img_top; @ZORD]).
  lia.
Qed.
(* the return pc of a call inside __libc_malloc_impl is even and in range (from the code hypothesis) *)
Lemma p9_im_za_ret : forall k, 0 <= k < 880 -> k mod 2 = 0 -> ret_pc (Z_to_bv 64 (za + k)) = Z_to_bv 64 (za + k).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe ZCA.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock; @d_228;
  @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe; @ZCA]).
  intros k K1 K2. pose proof ZCA as (A0 & A1 & A2 & _). unfold fill in A1. rewrite fill_from_length in A1.
  change (length (p9_malloc_impl_items s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228
    s___malloc_size_classes s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe)) with 220%nat in A1.
  apply ret_pc_even; [lia|]. rewrite Zplus_mod, A2, K2. reflexivity.
Qed.

(* kit definitions as Variables *)
Variable RMREP : mstate -> mem -> Prop.
Variables (RWF : mstate -> Prop) (RREPFOOT : mstate -> Z -> Prop).
Variable RCTXHEAD : mstate -> list cell.
Variable REFRES : list (Z * Z).
Variables (rDB32 : Z) (rdbi : Z -> Z).
Hypothesis K_rDB32 : (rDB32 =? 125613361) = true.
Hypothesis K_rdbi_eq : forall k : Z, rdbi k = ((2 ^ k * rDB32) mod 2^32) / 2^27.
(* rmrep's parts (each closed in the link by a projection of rmrep's body) *)
Hypothesis K_ctxhead : forall st m, RMREP st m -> rw_cells segs m s___malloc_context (RCTXHEAD st).
Hypothesis K_actives : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 80) (actives st).
Hypothesis K_usages : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 464) (usages st).
Hypothesis K_unmap_seqs : forall st m, RMREP st m -> u8arr segs m (s___malloc_context + 848) (unmap_seqs st).
Hypothesis K_ctxtail : forall st m, RMREP st m -> rw_cells segs m (s___malloc_context + 912) (ctx_tail_cells st).
Hypothesis K_lock : forall st m, RMREP st m -> rw_cells segs m s___malloc_lock [C4 (wz 0)].
Hypothesis K_need_locks : forall st m, RMREP st m -> rw_cells segs m s___libc_p3 [C1 (b8 0)].
Hypothesis K_wf : forall st m, RMREP st m -> RWF st.
Hypothesis K_shadow : forall st m, RMREP st m -> forall rid r, s_regions st !! rid = Some r -> r_kind r = RKGroup ->
  wr_at segs m (r_base r) (round_up_pg (r_len r))
  /\ (forall o v, 0 <= o < round_up_pg (r_len r) -> cell_read (get_shadow st rid) o = Known v ->
        bytes_at segs m (r_base r + o) [b8 v] /\ 0 <= v < 256).
(* rregions_wf's parts (each closed in the link by a projection of rregions_wf's body) *)
Hypothesis K_wf_regs : forall st, RWF st -> forall rid r, s_regions st !! rid = Some r ->
  0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ ranges_free REFRES (r_base r) (round_up_pg (r_len r)) = true.
Hypothesis K_wf_dj : forall st, RWF st -> forall rid1 r1 rid2 r2, s_regions st !! rid1 = Some r1 ->
  s_regions st !! rid2 = Some r2 -> rid1 <> rid2 ->
  r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1.
(* kit definitions by their defining equations (each closed in the link by reflexivity); rctx_head_cells
   names the kit definition rsecw, whose body names no build constant and no kit definition: unfolded
   here *)
Hypothesis K_rctx_head_eq : forall st, RCTXHEAD st =
  [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
   C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st)));
   C8 (wz (c_avail_meta_count (ctx st))); C8 (wz (c_avail_meta_area_count (ctx st)));
   C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
   C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))].
Hypothesis K_rrepfoot_eq : forall st a, RREPFOOT st a =
  ((s___malloc_context <= a < s___malloc_context + 928) \/ (s___malloc_lock <= a < s___malloc_lock + 4)
   \/ (s___libc_p3 <= a < s___libc_p3 + 1) \/ (s___libc_p30 <= a < s___libc_p30 + 8)
   \/ (exists ak ar, (s_areas st) !! ak = Some ar /\ conc st ak <= a < conc st ak + 4096)
   \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9)
   \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
         /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v)
   \/ (g___stack_chk_guard <= a < g___stack_chk_guard + 8) \/ (s___stack_chk_guard <= a < s___stack_chk_guard + 8)).
(* rclz_v4 and rclz_pow: definitions of module RF_malloc_entry of the build's link (W_Plain_P9b or W_Ubsan_P9b), as
   Variables with their defining equations (each closed in the link by reflexivity) *)
Variables (rclz_v4 rclz_pow : Z -> Z).
Hypothesis K_rclz_v4_eq : forall x : Z, rclz_v4 x =
  (let v1 := Z.lor (Z.shiftr x 2) x in
   let v2 := Z.lor v1 (Z.shiftr x 1) in
   let w2 := Z.lor (Z.shiftr v2 2) (Z.shiftr x 1) in
   let w3 := Z.lor (Z.shiftr w2 4) w2 in
   Z.lor (Z.shiftr w3 8) w3).
Hypothesis K_rclz_pow_def : forall x : Z,
  rclz_pow x = Z.land (rclz_v4 x + 1) (Z.lxor (rclz_v4 x) 18446744073709551615).
(* theorems of module RF_malloc_entry of the build's link (W_Plain_P9b or
   W_Ubsan_P9b) *)
Hypothesis K_rclz_pow_eq : forall x : Z, 11 <= x < 8192 -> rclz_pow x = 2 ^ Z.log2 x /\ 0 <= rclz_v4 x < 2 ^ 13.
Hypothesis K_mul_srliw27 : forall k : Z, 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 (2 ^ k * rDB32)))) 27) = rdbi k.
Hypothesis K_rdebruijn_read : forall (m : word -> option byte) (k : Z), mem_inv segs m -> 0 <= k < 32 ->
  ov_read_bytes segs m (wa (d_228 + rdbi k)) 1 = Some [b8 k].
Hypothesis K_rdbi_range : forall k : Z, 0 <= rdbi k < 32.
(* theorems of the malloc kit *)
Hypothesis K_rsize_classes_read : forall (m : word -> option byte) (sc : Z), mem_inv segs m -> 0 <= sc < 48 ->
  ov_read_bytes segs m (wa (s___malloc_size_classes + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Hypothesis K_rmeta_chunk_facts : forall (st : mstate) (m : word -> option byte) (g : aptr),
  RMREP st m -> meta_slot st g -> let G := conc st g in
  rw_cells segs m G (meta_cells st (get_meta_rec st g)) /\ 0 < G /\ G + 40 <= RunConst.ATOP /\
  (G + 40 <= img_lo \/ img_rw <= G) /\ (G + 40 <= img_rw \/ img_top <= G) /\
  (forall (rid' : N) (r' : region), s_regions st !! rid' = Some r' -> r_kind r' = RKGroup ->
     G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G) /\
  exists (rid0 : N) (r0 : region), s_regions st !! rid0 = Some r0 /\ r_kind r0 <> RKGroup /\ lr_lo r0 <= G /\
    G + 40 <= r_base r0 + round_up_pg (r_len r0).
Hypothesis K_rreserved_disjoint2 : forall b n, ranges_free REFRES b n = true -> 0 < n ->
  (b + n <= img_lo \/ img_rw <= b) /\ (b + n <= img_rw \/ img_top <= b).
Hypothesis K_rmrep_put_meta_frame : forall (st : mstate) (m m' : word -> option byte) (g : aptr) (mr' : meta),
  RMREP st m -> meta_slot st g -> munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono segs m m' ->
  rw_cells segs m' (conc st g) (meta_cells st mr') -> RMREP (put_meta g mr' st) m'.
Hypothesis K_rmrep_hdr_havoc : forall (st : mstate) (m : word -> option byte) (b : aptr), RMREP st m -> ticks_ok st
  -> RMREP (hdr_havoc b st) m /\ ticks_ok (hdr_havoc b st).
Hypothesis K_rmrep_transport_unowned : forall (st : mstate) (m m' : word -> option byte) (W : list ivl), RMREP st m
  -> munch W m m' -> wmono segs m m' -> ivs_avoid W (RREPFOOT st) -> RMREP st m'.
Hypothesis K_rarea_conc : forall (st : mstate) (a : N * Z) (ar : area), RWF st -> s_areas st !! a = Some ar
  -> exists r : region, s_regions st !! a.1 = Some r /\ conc st a = r_base r + a.2 /\ 0 <= a.2 /\ a.2 + 4096 <=
  round_up_pg (r_len r) /\ a.2 mod 4096 = 0 /\ r_kind r <> RKGroup /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\
  r_base r + round_up_pg (r_len r) <= RunConst.ATOP.
Hypothesis K_rarea_lr_lo : forall (st : mstate) (a : N * Z) (ar : area) (r : region), RWF st -> s_areas st
  !! a = Some ar -> s_regions st !! a.1 = Some r -> lr_lo r <= r_base r + a.2.
Hypothesis K_rgroup_conc : forall (st : mstate) (b : N * Z) (gh : ghdr), RWF st -> s_groups st !! b = Some
  gh -> exists r : region, s_regions st !! b.1 = Some r /\ conc st b = r_base r + b.2 /\ r_kind r = RKGroup /\ 0 <=
  b.2 /\ b.2 + 16 <= round_up_pg (r_len r) /\ b.2 mod 16 = 0 /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <=
  RunConst.ATOP.
Hypothesis K_rmrep_put_group_new : forall (st : mstate) (m : word -> option byte) (b : N * Z) (g : aptr) (ai : Z) (r
  : region) (w8 : byte), RMREP st m -> s_groups st !! b = None -> s_regions st !! b.1 = Some r -> r_kind r = RKGroup
  -> 0 <= b.2 -> b.2 + 16 <= round_up_pg (r_len r) -> b.2 mod 16 = 0 -> rw_cells segs m (conc st b) [C8 (pw st (Some
  g)); C1 w8] -> Z.land (bv_unsigned w8) 31 = Z.land ai 31 -> RMREP (put_group b (Some g) ai st) m.
Hypothesis K_rmrep_set_mmap_counter : forall (st : mstate) (m : word -> option byte) (v : Z), RMREP st m ->
  0 <= v < 2 ^ 32 ->
  RMREP (upd_ctx (set_mmap_counter v) st) (write_to_mem m (wa (s___malloc_context + 12)) (le4 (wz v))).
Hypothesis K_rmrep_set_seq : forall (st : mstate) (m : word -> option byte) (v : Z), RMREP st m -> 0 <= v < 256 ->
  RMREP (upd_ctx (set_seq v) st) (write_to_mem m (wa (s___malloc_context + 912)) [b8 v]).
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
(* for ras_call_implT: the thread pointer's value, definitions of the malloc kit as Variables, and theorems of the
   malloc kit *)
Variable s_bss_p10150 : Z.
Hypothesis ZRG_s_bss_p10150 : img_lo <= s_bss_p10150 /\ s_bss_p10150 + 0x1000 <= img_hi.
Variable RIMPLT : forall {R : Type}, mem -> Malloc.M R -> PState -> (R -> PState -> machine_state -> Prop) ->
  machine_state -> Prop.
Variable RPRES : (Z -> Prop) -> mem -> mem -> Prop.
Variable RAUXV_OK : mem -> Z -> Prop.
Variable RMFP : mstate -> mstate -> Z -> Z -> Z -> Prop.
Variable RAS_STACK : Z -> Z.
Hypothesis K_rimplT_from_evt : forall (R : Type) (o : mem) (t : Malloc.M R) (s : PState)
    (Q : R -> PState -> machine_state -> Prop) (ms : machine_state),
  evt segs (fun ms' => RIMPLT o t s Q ms') ms -> RIMPLT o t s Q ms.
Hypothesis K_RAS_STACK_ge : forall sc : Z, 288 <= RAS_STACK sc.
Hypothesis K_RAS_STACK_mono : forall a b : Z, a <= b -> RAS_STACK b <= RAS_STACK a.
Hypothesis K_rregion_facts : forall (st : mstate) (m : word -> option byte) (rid : N) (r : region), RMREP st m ->
  s_regions st !! rid = Some r -> 4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <=
  RunConst.ATOP /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= img_lo \/ img_rw <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= img_rw \/ img_top <= r_base r).
Hypothesis K_rauxv_ok_weaken : forall (m : mem) (B B' : Z), RAUXV_OK m B -> ATOP <= B' <= B -> RAUXV_OK m B'.
Hypothesis K_rframe_after_call : forall (st st2 : mstate) (lo sp' : Z) (m0 m m' m2 : mem) (A : Z) (cs : list cell),
  RMREP st m0 -> RMREP st2 m2 ->
  RPRES (RMFP st st2 lo sp') m m' -> rw_cells segs m A cs ->
  sp' <= A -> ATOP <= A -> rw_cells segs m' A cs.
Hypothesis K_rauxv_ok_malloc_fp : forall (st st2 : mstate) (lo sp : Z) (m0 m2 m m' : mem) (B : Z),
  RMREP st m0 -> RMREP st2 m2 -> RAUXV_OK m B -> RPRES (RMFP st st2 lo sp) m m' ->
  ATOP <= lo -> sp <= B -> RAUXV_OK m' B.
Hypothesis K_rpres_except_trans : forall (C : Z -> Prop) (m1 m2 m3 : mem),
  RPRES C m1 m2 -> RPRES C m2 m3 -> RPRES C m1 m3.
Hypothesis K_rpres_except_mono : forall (C C' : Z -> Prop) (m m' : mem),
  RPRES C m m' -> (forall a : Z, C a -> C' a) -> RPRES C' m m'.
Hypothesis K_rmalloc_fp_sp_mono : forall (st st2 : mstate) (lo sp1 sp2 a : Z),
  sp1 <= sp2 -> RMFP st st2 lo sp1 a -> RMFP st st2 lo sp2 a.
Hypothesis K_rmalloc_fp_st_mono : forall (st sta stb : mstate) (lo sp a : Z),
  mrel sta stb -> RMFP st sta lo sp a -> RMFP st stb lo sp a.
Hypothesis K_rmalloc_fp_mono : forall (st sta stb : mstate) (lo sp a : Z),
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  RMFP st sta lo sp a -> RMFP st stb lo sp a.
(* __unlock at the Section's s___unlock, in K form; closed in each link by
   exact (p9_unlock_walk segs s___unlock s___malloc_lock CA OK), where CA and OK are the link's code facts of
   p9_unlock_items at s___unlock *)
Hypothesis ZB_unlock : forall (K : machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m,
  bv_unsigned a0 = s___malloc_lock ->
  rw_cells segs m (bv_unsigned a0) [C4 (wz 0)] ->
  K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc ra) fc None m (seg_rom segs)) ->
  evt segs K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 s___unlock) fc None m (seg_rom segs)).

(* the context's head cells, written out (rctx_head_cells and rsecw unfolded), from K_ctxhead and K_rctx_head_eq *)
Lemma p9_im_ctxhead : forall st m, RMREP st m -> rw_cells segs m s___malloc_context
  [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
   C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st)));
   C8 (wz (c_avail_meta_count (ctx st))); C8 (wz (c_avail_meta_area_count (ctx st)));
   C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
   C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))].
Proof using segs s___malloc_context RMREP RCTXHEAD K_ctxhead K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @s___malloc_context; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq]).
  intros st m MR. rewrite <- K_rctx_head_eq. exact (K_ctxhead st m MR).
Qed.
Lemma p9_im_ctx_frameW : forall (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)),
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
(* the call of __unlock, with the state after the return given by an equation *)
Lemma p9_im_unlock_eq : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m,
  bv_unsigned a0 = s___malloc_lock ->
  rw_cells segs m (bv_unsigned a0) [C4 (wz 0)] ->
  evt segs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                   s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s___unlock) fc None m (seg_rom segs)).
Proof using segs s___malloc_lock s___unlock ZB_unlock.
  ltac2:(PinC.pin_clear [@segs; @s___malloc_lock; @s___unlock; @ZB_unlock]).
  intros until m. intros HA LK. apply ZB_unlock; [exact HA | exact LK | reflexivity].
Qed.

Local Ltac acc_hint ::= acc_allF.
Local Ltac amo_rng ::= first [ assumption | apply rng_allF; lia ].
Local Ltac MachineStepsAndNumberGoals.Step.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
(* the entry pc [za] as the stepper's form [za + 0] *)
Local Ltac p9_at0 := replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments p9_malloc_impl_items : simpl never.

(* Module RF_malloc_entry's walks *)
Definition p9_rentry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F
  : bvmap 5 word) (fc : bv 32)
   (lo : Z) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock) a0
      a1 a2 a3 a4 a5 a6 a7
                  s2 (Z_to_bv 64 d_228) (Z_to_bv 64 (size_to_class n)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 0x20c)) fc None m' (seg_rom segs)
    /\ rw_cells segs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk segs m' lo (bv_unsigned sp + -48)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'.

Lemma p9_rmalloc_entry_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6 : word) F fc (m : mem) (lo n : Z),
  a0 = Z_to_bv 64 n -> 0 <= n < MMAP_THRESHOLD ->
  stk segs m lo (bv_unsigned sp) -> img_top <= lo -> lo <= bv_unsigned sp - 48 -> mem_inv segs m ->
  rw_cells segs m s___libc_p3 [C1 (b8 0)] ->
  evt segs (p9_rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo m
    n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context s___libc_p30 g___stack_chk_guard
  s___stack_chk_guard img_lo img_rw img_top ZCA ZOK ZORD rDB32 rdbi K_rDB32 rclz_v4 rclz_pow K_rclz_v4_eq K_rclz_pow_def
  K_rclz_pow_eq K_mul_srliw27 K_rdebruijn_read K_rdbi_range K_rsize_classes_read.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @s___libc_p30; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_rw; @img_top; @ZCA;
  @ZOK; @ZORD; @rDB32; @rdbi; @K_rDB32; @rclz_v4; @rclz_pow; @K_rclz_v4_eq; @K_rclz_pow_def; @K_rclz_pow_eq;
  @K_mul_srliw27; @K_rdebruijn_read; @K_rdbi_range; @K_rsize_classes_read]).
  intros until n. intros HA N ST ILO LO MI NL. subst a0.
  pose proof (size_to_class_props n N) as (SCR & SFIT & LG). unfold MMAP_THRESHOLD in N.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (proj1 (Z.eqb_eq _ _) K_rDB32) as EDB.
  apply (evtF_evt segs allF). p9_at0. step. carve_frame 48%nat ST. step. step. step. step. step. step.
  step. step. step.
  step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. }
  clear K0.
  step. step. step. step. step.
  step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?unsigned_lit in K1 by lia. lia. }
  clear K1.
  step. step. step. step. step.
  rewrite ?(unsigned_lit (n + 3)), Z.shiftr_div_pow2 by zg9. change (2 ^ 4) with 16.
  set (q := (n + 3) / 16) in *. assert (QR : 0 <= q < 8191) by (subst q; Z.div_mod_to_equations; lia).
  assert (STC : size_to_class n = stc_q q) by (apply size_to_class_q; lia).
  assert (LOCKJ : forall (a0' a1' a2' a3' : word) (sc : Z) (mj : mem),
    sc = size_to_class n ->
    mem_inv segs mj -> rw_cells segs mj (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> stk segs mj
      lo (bv_unsigned sp + -48) ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m mj -> wmono segs m mj -> rw_cells segs mj s___libc_p3 [C1 (b8 0)]
      ->
    evt segs (p9_rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc lo
      m n)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock) a0' a1'
        a2' a3' a4 a5 a6 a7
               s2 (Z_to_bv 64 d_228) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x1f4)) fc None mj (seg_rom segs))).
  { intros a0' a1' a2' a3' sc mj -> MIj FRj STj MUj WMj NLj.
    apply (evtF_evt segs allF). step. step. rewrite ?zxb_b8, ?b8_unsigned by zg9. step. if_cases KL; zify_cond KL. 2:{
      exfalso. rewrite ?wz_unsigned, ?unsigned_lit in KL by zg9. lia. }
    apply evtF_done. unfold p9_rentry_post. do 5 eexists. split; [reflexivity|].
    split; [exact FRj|]. split; [exact STj|]. split; [exact MUj|]. split; [exact WMj| exact MIj]. }
  step. if_cases K2; zify_cond K2; rewrite ?(unsigned_lit n) in K2 by lia.
  -
    apply evt_evtF_allF. apply LOCKJ; try assumption.
    rewrite STC. unfold stc_q. replace (q <? 10) with true by (symmetry; apply Z.ltb_lt; subst q; Z.div_mod_to_equations; lia). reflexivity.
  -
    assert (Q10 : 10 <= q) by (subst q; Z.div_mod_to_equations; lia).
    step. rewrite ?(unsigned_lit q) by lia. set (x := q + 1) in *. assert (XR : 11 <= x < 8192) by lia.
    destruct (K_rclz_pow_eq x XR) as [PW RV4].
    step.
    step. rewrite ?(unsigned_lit x), srliw_small by zg9.
    pose proof (shiftr_small 13 x 1 ltac:(lia) ltac:(zg9)) as R1. pose proof (shiftr_small 13 x 2 ltac:(lia) ltac:(zg9))
      as R2.
    step. rewrite ?(unsigned_lit (Z.shiftr x 2)), ?(unsigned_lit x) by lia.
    set (v1 := Z.lor (Z.shiftr x 2) x). assert (RX : 0 <= x < 2 ^ 13) by lia. pose proof (lor_small 13 _ _ ltac:(zg9) R2
      RX) as RV1. fold v1 in RV1.
    step. rewrite ?(unsigned_lit x), srliw_small by zg9.
    step.
    step. rewrite ?(unsigned_lit v1), ?(unsigned_lit (Z.shiftr x 1)) by lia.
    set (v2 := Z.lor v1 (Z.shiftr x 1)). pose proof (lor_small 13 _ _ ltac:(zg9) RV1 R1) as RV2. fold v2 in RV2.
    step. rewrite ?(unsigned_lit v2), srliw_small by zg9. pose proof (shiftr_small 13 v2 2 RV2 ltac:(zg9)) as R3.
    step. rewrite ?(unsigned_lit (Z.shiftr v2 2)), ?(unsigned_lit (Z.shiftr x 1)) by lia.
    set (w2 := Z.lor (Z.shiftr v2 2) (Z.shiftr x 1)). pose proof (lor_small 13 _ _ ltac:(zg9) R3 R1) as RW2. fold w2 in
      RW2.
    step. rewrite ?(unsigned_lit w2) by lia. pose proof (shiftr_small 13 w2 4 RW2 ltac:(zg9)) as R4.
    step. rewrite ?(unsigned_lit (Z.shiftr w2 4)), ?(unsigned_lit w2) by lia.
    set (w3 := Z.lor (Z.shiftr w2 4) w2). pose proof (lor_small 13 _ _ ltac:(zg9) R4 RW2) as RW3. fold w3 in RW3.
    step. rewrite ?(unsigned_lit w3) by lia. pose proof (shiftr_small 13 w3 8 RW3 ltac:(zg9)) as R5.
    step. rewrite ?(unsigned_lit (Z.shiftr w3 8)), ?(unsigned_lit w3) by lia.
    set (w4 := Z.lor (Z.shiftr w3 8) w3). pose proof (lor_small 13 _ _ ltac:(zg9) R5 RW3) as RW4. fold w4 in RW4.
    assert (EW4 : w4 = rclz_v4 x) by (rewrite K_rclz_v4_eq; reflexivity).
    assert (SH33 : 0 <= Z.shiftl w4 33 < 2 ^ 64) by (rewrite Z.shiftl_mul_pow2 by zg9; lia).
    step. step. step. clear SH33.
    rewrite ?(unsigned_lit w4), ?Z.shiftl_mul_pow2 by zg9. rewrite ?(unsigned_lit (w4 * 2 ^ 33)) by lia.
    replace ((w4 * 2 ^ 33) ≫ 49) with 0 by (rewrite Z.shiftr_div_pow2 by zg9; symmetry; apply Z.div_small; lia).
    rewrite ?(unsigned_lit 0), ?Z.lor_0_l by lia.
    step. step. rewrite ?(unsigned_lit w4) by lia.
    step. rewrite ?(unsigned_lit (w4 + 1)) by lia. rewrite ?(unsigned_lit (Z.lxor w4 18446744073709551615)) by (rewrite
      zb_lxor_ones by lia; lia).
    rewrite EW4, <- K_rclz_pow_def, PW.
    set (k := Z.log2 x) in *.
    assert (P2 : 0 < 2 ^ k < 2 ^ 13) by (split; [apply Z.pow_pos_nonneg; zg9| apply Z.pow_lt_mono_r; zg9]).
    assert (EK : k = Z.log2 x) by reflexivity. clearbody k. clear PW RV4 EW4 RW4 R5 RW3 R4 RW2 R3 RV2 RV1 R1 R2. subst w4 w3 w2 v2 v1.
    assert (EX : x = q + 1) by reflexivity. clearbody x.
    assert (K13 : 3 <= k <= 12) by (apply LG; lia).
    step. rewrite ?(unsigned_lit (2 ^ k)) by lia. rewrite <- EDB.
    step.
    replace (bv_swrap 32 (Z.shiftr (bv_wrap 32 (2 ^ k * rDB32)) 27)) with (rdbi k)
      by (rewrite <- (K_mul_srliw27 k) by lia; rewrite (unsigned_lit (2 ^ k * rDB32)) by (rewrite EDB; lia);
        reflexivity).
    pose proof (K_rdbi_range k) as DR.
    step. rewrite ?(unsigned_lit (rdbi k)) by lia.
    lazymatch goal with HI : mem_inv segs ?mc |- _ => pose proof (K_rdebruijn_read mc k HI ltac:(lia)) as DBR end.
    step. rewrite ?zxb_b8, ?b8_unsigned by lia. clear DBR.
    step. step. step. rewrite ?(wz_unsigned k), Z.shiftl_mul_pow2 by zg9. change (2 ^ 2) with 4.
    step.
    rewrite ?p9_land_ones_bv, ?b8_unsigned, ?(unsigned_lit (k * 4)), p9_lxor_4k_124 by lia.
    set (i := 4 * k - 4). assert (IR : 8 <= i <= 44) by lia.
    replace (124 - 4 * k) with (120 - i) by lia.
    assert (STQ : stc_q q = (let i1 := if size_class (i + 1) <? x then i + 2 else i in if size_class i1 <? x then i1 + 1 else i1)).
    { unfold stc_q. replace (q <? 10) with false by (symmetry; apply Z.ltb_ge; lia). rewrite <- EX, <- EK. reflexivity. }
    assert (IEV : Z.even i = true) by (subst i; rewrite Z.even_sub, Z.even_mul; reflexivity).
    clearbody i. clear EK.
    pose proof (size_class_range (i + 1) ltac:(lia)) as SR1.
    step. rewrite ?(unsigned_lit (120 - i)) by lia. replace (121 - (120 - i)) with (i + 1) by lia.
    step. rewrite ?(unsigned_lit (i + 1)), Z.shiftl_mul_pow2 by zg9. change (2 ^ 1) with 2.
    step. step. replace (s___malloc_size_classes + (i + 1) * 2) with (s___malloc_size_classes + 2 * (i + 1)) by lia.
    lazymatch goal with HI : mem_inv segs ?mc |- _ => pose proof (K_rsize_classes_read mc (i + 1) HI ltac:(lia)) as RS1
      end.
    step. rewrite ?zx16_wz by lia. clear RS1.
    assert (J1 : forall (i1 c : Z) (mj : mem),
      i1 = (if size_class (i + 1) <? x then i + 2 else i) -> c = i1 - i + 120 ->
      mem_inv segs mj -> rw_cells segs mj (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> stk segs
        mj lo (bv_unsigned sp + -48) ->
      munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m mj -> wmono segs m mj -> rw_cells segs mj s___libc_p3 [C1 (b8
        0)] ->
      evt segs (p9_rentry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc
        lo m n)
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock)
                 (Z_to_bv 64 (120 - i)) (Z_to_bv 64 s___malloc_size_classes) (Z_to_bv 64 c) (Z_to_bv 64
                   (s___malloc_size_classes + 2 * (i + 1))) a4 a5 a6 a7
                 s2 (Z_to_bv 64 d_228) (Z_to_bv 64 q) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x1d8)) fc None mj (seg_rom segs))).
    { intros i1 c mj Hi1 Hc MIj FRj STj MUj WMj NLj.
      apply (evtF_evt segs allF).
      assert (I1R : 8 <= i1 <= 46 /\ Z.even i1 = true).
      { subst i1. destruct (size_class (i + 1) <? x); (split; [lia|]); rewrite ?Z.even_add, ?IEV; reflexivity. }
      destruct I1R as [I1R I1E].
      pose proof (size_class_range i1 ltac:(lia)) as SR2.
      step. rewrite ?(unsigned_lit c), ?(unsigned_lit (120 - i)) by lia. replace (c - (120 - i)) with i1 by lia.
      step. rewrite ?(unsigned_lit i1), Z.shiftl_mul_pow2 by zg9. change (2 ^ 1) with 2.
      step. replace (s___malloc_size_classes + i1 * 2) with (s___malloc_size_classes + 2 * i1) by lia.
      pose proof (K_rsize_classes_read mj i1 MIj ltac:(lia)) as RS2.
      step. rewrite ?zx16_wz by lia. clear RS2.
      step. rewrite ?v_sltu_b2z, ?(unsigned_lit q), ?(wz_unsigned (size_class i1)) by lia.
      step. step.
      destruct (Z.ltb_spec q (size_class i1)) as [LT|GE]; cbn [Z.b2z].
      * rewrite ?(unsigned_lit 1), ?(unsigned_lit i1) by lia. change (Z.lxor 1 1) with 0. rewrite ?(unsigned_lit 0),
        Z.lor_0_r by lia.
        apply evt_evtF_allF. apply LOCKJ; try assumption. rewrite STC, STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
      * rewrite ?(unsigned_lit 0), ?(unsigned_lit i1) by lia. change (Z.lxor 0 1) with 1. rewrite ?(unsigned_lit 1),
        (p9_lor_even_1 i1 ltac:(lia) I1E) by lia.
        apply evt_evtF_allF. apply LOCKJ; try assumption. rewrite STC, STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    step. if_cases K3; zify_cond K3; rewrite ?(unsigned_lit q), ?(wz_unsigned (size_class (i + 1))) in K3 by lia.
    +
      step. apply evt_evtF_allF. eapply J1; try eassumption; [reflexivity|]. replace (size_class (i + 1) <? x) with
        false by (symmetry; apply Z.ltb_ge; lia). lia.
    +
      step. step. apply evt_evtF_allF. eapply J1; try eassumption; [reflexivity|]. replace (size_class (i + 1) <? x)
        with true by (symmetry; apply Z.ltb_lt; lia). lia.
Qed.

Definition p9_rentry_big_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
  : word) (F : bvmap 5 word) (fc : bv 32)
   (lo : Z) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists a1 m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock)
      (Z_to_bv 64 131052) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 0x74)) fc None m' (seg_rom segs)
    /\ rw_cells segs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk segs m' lo (bv_unsigned sp + -48)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'.

Lemma p9_rentry_big_walk : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
  t4 t5 t6 : word) F fc (m : mem) (lo n : Z),
  a0 = Z_to_bv 64 n -> MMAP_THRESHOLD <= n < 2^32 ->
  stk segs m lo (bv_unsigned sp) -> img_top <= lo -> lo <= bv_unsigned sp - 48 -> mem_inv segs m ->
  evt segs (p9_rentry_big_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    F fc lo m n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe img_top ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @img_top; @ZCA; @ZOK]).
  intros until n. intros HA N ST ILO LO MI. subst a0. unfold MMAP_THRESHOLD in N.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  apply (evtF_evt segs allF). p9_at0. step. carve_frame 48%nat ST. step. step. step. step. step. step.
  step. step. step.
  step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite ?unsigned_lit in K0 by lia. lia. }
  clear K0.
  step. step. step. step. step.
  step. if_cases K1; zify_cond K1. { exfalso. rewrite ?unsigned_lit in K1 by lia. lia. }
  clear K1.
  apply evtF_done. unfold p9_rentry_big_post. do 2 eexists. split; [reflexivity|].
  lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -48) _ |- _ => split; [exact H|] end.
  repeat match goal with |- _ /\ _ => split; [assumption|] end. assumption.
Qed.

(* Module RF_malloc_bigw's store tactic *)
(* Keyed Unification is on for the walks of module RF_malloc_bigw and off for the other walks of this file *)
Local Set Keyed Unification.
(* raw_store_finishR of module RF_malloc_bigw of the build's link (W_Plain_P9a or W_Ubsan_P9a), here for evtF goals and
   over the Section's segs, with the addresses' bounds from the Section's hypotheses *)
Local Ltac raw_store_finishR A bs' FR ST MU WM SOK :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (rw_cells_frame segs mX _ _ A bs') in FR;
      [| lia | try rewrite <- L; cbn [length]; lia | try rewrite <- L; cbn [length cells_size csize Nat.add]; lia];
    apply (stk_write segs mX _ _ A bs') in ST; [| lia | try rewrite <- L; cbn [length]; lia];
    apply (munch_write _ _ mX A bs') in MU;
      [| lia | try rewrite <- L; cbn [length]; lia | try rewrite <- L; cbn [length inside]; lia];
    apply (wmono_write segs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv segs mX |- _ =>
      apply (mem_inv_store segs mX (wa A) bs') in HI;
      [| first [ exact SOK | try rewrite <- L; replace (wa A) with a by (unfold wa; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.

(* Module RF_malloc_bigw's helpers *)
Lemma p9_rzeros_bytes_at : forall m x k, 0 <= x -> x + Z.of_nat k <= 2^64 ->
  (forall o, 0 <= o < Z.of_nat k -> bytes_at segs m (x + o) [b8 0]) -> bytes_at segs m x (zeros k).
Proof using segs.
  ltac2:(PinC.pin_clear [@segs]).
  intros m x k X0 XK H. split; [lia|]. split; [unfold zeros; rewrite repeat_length; lia|].
  intros i Hi. unfold zeros in Hi |- *. rewrite repeat_length in Hi.
  rewrite nth_error_repeat by exact Hi.
  destruct (H (Z.of_nat i) ltac:(lia)) as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; zg9)). cbn [nth_error] in HB.
  rewrite Z.add_0_r in HB. exact HB.
Qed.

(* Module RF_malloc_bigw's walks *)
Lemma p9_rbig_fail1_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw rav s0v s1v s2v s3v s4v : word) F fc (m : mem) (lo : Z),
  rw_cells segs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk segs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> 48 <= bv_unsigned sp ->
  evt segs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6)
                                F (ret_pc rav) fc None m (seg_rom segs)
                        /\ stk segs m lo (bv_unsigned sp))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (-1))
        a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x98)) fc None m (seg_rom
                 segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock; @d_228;
  @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe; @ZCA; @ZOK]).
  intros until lo. intros FR ST LO SP48.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  apply (evtF_evt segs allF). step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  step. step. step. step. step. step. step. step. step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. split; [reflexivity| exact ST].
Qed.

Lemma p9_rbig_fail2b_walk :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw s1w rav s0v s1v s2v s3v s4v : word) F fc (m : mem) (lo : Z),
  rw_cells segs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk segs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> 48 <= bv_unsigned sp ->
  evt segs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6)
                                F (ret_pc rav) fc None m (seg_rom segs)
                        /\ stk segs m lo (bv_unsigned sp))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw s1w a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x264)) fc None m (seg_rom segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock; @d_228;
  @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe; @ZCA; @ZOK]).
  intros until lo. intros FR ST LO SP48.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  apply (evtF_evt segs allF). step. step. step. step. step. step. step. step. step. step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. split; [reflexivity| exact ST].
Qed.

Lemma p9_rbig_fail2a_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw xw ndw : word) F fc (m : mem),
  rw_cells segs m s___malloc_lock [C4 (wz 0)] ->
  evt segs (fun ms' => ms' = MS (mkR (Z_to_bv 64 (za + 0x264)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw
    (Z_to_bv 64 s___malloc_lock) xw ndw a2 a3 a4 a5 a6 a7
                                     s2 ndw xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 s___munmap) fc None m
                                       (seg_rom segs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock) (wz 0) a1 a2 a3 a4
        a5 a6 a7
               s2 ndw xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x18c)) fc None m (seg_rom segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context s___libc_p30 g___stack_chk_guard
  s___stack_chk_guard img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_context ZIMG ZORD ZB_unlock.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @s___libc_p30; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_hi; @img_rw; @img_top;
  @ZCA; @ZOK; @ZRG_s___malloc_context; @ZIMG; @ZORD; @ZB_unlock]).
  intros until m. intros LK.
  apply (evtF_evt segs allF). step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  step. step. step.
  apply evt_evtF_allF.
  eapply evt_cut. { eapply p9_im_unlock_eq; rewrite ?unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  rewrite (p9_im_za_ret 0x258) by zg9.
  apply (evtF_evt segs allF). step. step. step. apply evtF_done. reflexivity.
Qed.

Definition p9_rseq_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v
  s3v s4v : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (st' : mstate) (m : mem) (n : Z) : machine_state -> Prop :=
  fun ms' => exists (a0 a1 : word) m',
    ms' = MS (mkR (Z_to_bv 64 (za + 0x18c)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64
      s___malloc_lock)
                  a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s___malloc_alloc_meta) fc None m' (seg_rom segs)
    /\ munch [(s___malloc_context + 848, s___malloc_context + 880); (s___malloc_context + 912, s___malloc_context +
      913)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -48)
    /\ rw_cells segs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
    /\ RMREP st' m'.

Lemma p9_rbig_seq_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw xw
  rav s0v s1v s2v s3v s4v : word) F fc (m : mem)
    (lo n : Z) (st : mstate),
  RMREP st m -> 0 <= c_seq (ctx st) < 256 ->
  bv_unsigned xw <> 2^64 - 1 ->
  rw_cells segs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk segs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> ATOP <= lo -> mem_inv segs m ->
  evt segs (p9_rseq_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v
    s3v s4v F fc lo (step_seq st) m n)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock)
               xw a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x98)) fc None m (seg_rom segs)).
Proof using rc segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context s___libc_p30 g___stack_chk_guard
  s___stack_chk_guard img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_context ZIMG ZORD RMREP RCTXHEAD K_unmap_seqs
  K_ctxtail K_need_locks K_rctx_head_eq K_rmrep_set_seq K_rmrep_ctx_frameW.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @s___libc_p30; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_hi; @img_rw; @img_top;
  @ZCA; @ZOK; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RCTXHEAD; @K_unmap_seqs; @K_ctxtail; @K_need_locks;
  @K_rctx_head_eq; @K_rmrep_set_seq; @K_rmrep_ctx_frameW]).
  intros until st. intros MR SEQ XNE FR ST LO ILO MI.
  pose proof (munch_refl [(s___malloc_context + 848, s___malloc_context + 880); (s___malloc_context + 912,
    s___malloc_context + 913)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (bv_unsigned_in_range _ xw) as XR. change (bv_modulus 64) with (2^64) in XR.
  pose proof (K_unmap_seqs _ _ MR) as US. pose proof (K_ctxtail _ _ MR) as C6. pose proof (K_need_locks _ _ MR) as NL.
  atop_facts. unfold ctx_tail_cells in C6.
  replace (s___malloc_context + 912) with (s___malloc_lock + 920) in C6 by lia.
  apply (evtF_evt segs allF). step. if_cases K0; zify_cond K0. { exfalso. apply XNE. rewrite K0. reflexivity. } clear
    K0.
  step. step. step. rewrite ?zxb_b8, ?b8_unsigned by lia. step. if_cases K1; zify_cond K1. 2:{ exfalso. rewrite
    ?wz_unsigned, ?unsigned_lit in K1 by lia. lia. } clear K1 NL.
  step. rewrite ?zxb_b8, ?b8_unsigned by lia. step.
  assert (TAIL : forall (a1' : word) (mj : mem) (stj : mstate) (ns : Z),
    0 <= ns < 256 -> RMREP stj mj -> ctx_tail_cells stj = ctx_tail_cells st ->
    rw_cells segs mj (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
    stk segs mj lo (bv_unsigned sp + -48) -> mem_inv segs mj ->
    munch [(s___malloc_context + 848, s___malloc_context + 880); (s___malloc_context + 912, s___malloc_context + 913)]%Z
      m mj -> wmono segs m mj ->
    evt segs (p9_rseq_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 nw xw rav s0v s1v s2v
      s3v s4v F fc lo (upd_ctx (set_seq ns) stj) m n)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock)
               (Z_to_bv 64 ns) a1' a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) (Z_to_bv 64 (n + 20)) xw s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x184)) fc None mj (seg_rom segs))).
  { intros a1' mj stj ns NS MRj CTj FRj STj MIj MUj WMj.
    pose proof (K_ctxtail _ _ MRj) as C6j. rewrite CTj in C6j. unfold ctx_tail_cells in C6j.
    pose proof (rw_cells_store_ok_at segs _ _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (s___malloc_lock + 920)) C6j
      eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK.
    clear C6j.
    apply (evtF_evt segs allF). st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (K_rmrep_set_seq stj mX ns MRj NS) as MR1 end.
    raw_store_finishR (s___malloc_context + 912) [b8 ns] FRj STj MUj WMj SOK.
    step.
    apply evtF_done. unfold p9_rseq_post. do 3 eexists. split; [reflexivity|].
    split; [exact MUj|]. split; [exact WMj|]. split; [assumption|]. split; [assumption|]. split; [exact FRj|]. exact MR1. }
  step. if_cases K2; zify_cond K2; rewrite ?wz_unsigned, ?unsigned_lit in K2 by lia.
  -
    step. rewrite ?(wz_unsigned (c_seq (ctx st))) by lia.
    apply evt_evtF_allF. eapply evt_mono; [eapply (TAIL _ m st (c_seq (ctx st) + 1)); [lia| exact MR| reflexivity| exact
      FR| exact ST| exact MI| exact MU| exact WM]|].
    intros ms' PO. rewrite (step_seq_eq st). replace (c_seq (ctx st) =? 255) with false by (symmetry; apply Z.eqb_neq; lia). exact PO.
  -
    pose proof (rw_cells_of_u8arr segs _ _ _ US) as USC. rewrite unmap_seqs_length in USC. clear US C6.
    replace (s___malloc_context + 848) with (s___malloc_lock + 856) in USC by lia.
    pose proof (munch_refl [(s___malloc_context + 848, s___malloc_context + 880)]%Z m) as MUz. pose proof (wmono_refl
      segs m) as WMz.
    step. fix_lit_store. step. fix_lit_store. step. fix_lit_store. step. fix_lit_store.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (UZ : u8arr segs mX (s___malloc_context + 848) (zeros 32));
    [ replace (s___malloc_context + 848) with (s___malloc_lock + 856) by lia;
      apply (u8arr_of_rw_cells segs mX (s___malloc_lock + 856) 32);
      lazymatch goal with H : rw_cells segs mX (s___malloc_lock + 856) _ |- _ =>
        apply (rw_cells_congr segs mX (s___malloc_lock + 856) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
          C8 (Z_to_bv 64 0)] [CB 32 (zeros 32)]); [reflexivity| reflexivity| cbn; split; [reflexivity| exact I]| exact
          H] end |] end.
    set (stz := upd_ctx (fun c => set_unmap_seq_map ∅ c) st).
    lazymatch goal with MUc : munch [(s___malloc_context + 848, s___malloc_context + 880)] m ?mX, WMc : wmono segs m ?mX
      |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRz : RMREP stz mX);
    [ eapply (p9_im_ctx_frameW st stz _ mX _ MR MUc WMc); try reflexivity;
      [ intros lo' hi' [E|[]]; inversion E; subst; lia
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia]
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia]
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia]
      | left; unfold stz; rewrite unmap_seqs_empty; exact UZ
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; lia]
      | right; split; [| intros lo' hi' [E|[]]; inversion E; subst; lia];
        unfold ctx_tail_cells, brk_word, ctx, stz; cbn [s_ctx upd_ctx c_seq c_brk set_unmap_seq_map]; reflexivity ]
    | clear MUc WMc ] end.
    step. step.
    lazymatch goal with MUc : munch _ m ?mX, WMc : wmono segs m ?mX, FRc : rw_cells segs ?mX (bv_unsigned sp + -48) _,
      STc : stk segs ?mX _ _, MIc : mem_inv segs ?mX |- _ =>
      apply evt_evtF_allF; eapply evt_mono; [eapply (TAIL _ mX stz 1); [zg9| exact MRz| reflexivity| exact FRc| exact
        STc| exact MIc| exact MUc| exact WMc]|] end.
    intros ms' PO. rewrite (step_seq_eq st). replace (c_seq (ctx st) =? 255) with true by (symmetry; apply Z.eqb_eq; lia). exact PO.
Qed.

Section SUCC.
Variables (st : mstate) (m : mem) (g : aptr) (rid : N) (x n c lo : Z).
Let G := conc st g.
Hypothesis MR : RMREP st m.
Hypothesis TK : ticks_ok st.
Hypothesis G0 : get_meta_rec st g = meta0.
Hypothesis MSL : meta_slot st g.
Hypothesis RR : (s_regions st) !! rid = Some (mkRegion RKGroup x (n + Spec.Malloc.IB + UNIT)).
Hypothesis GN : forall off, (s_groups st) !! (rid, off) = None.
Hypothesis AN : forall off, (s_areas st) !! (rid, off) = None.
Hypothesis SHN : (s_shadow st) !! rid = None.
Hypothesis HC : c_mmap_counter (ctx st) = c.
Hypothesis CR : 0 <= c < 2^32.
Hypothesis NR : MMAP_THRESHOLD <= n < 2^32.
Hypothesis CLO : ATOP <= lo.

Lemma p9_rbig_succ_walk :
  forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' gw s0v s1v s2v s3v s4v rav : word) F fc,
  bv_unsigned gw = G ->
  rw_cells segs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  stk segs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 48 -> mem_inv segs m ->
  evt segs (fun ms' => exists (a0' a1' : word) m',
      ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock)
                   a0' a1' a2 a3 a4 a5 a6 a7 gw (wz 0) (wz x) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x324)) fc None m' (seg_rom segs)
      /\ munch [(G, G + 40); (x, x + 8); (s___malloc_context + 12, s___malloc_context + 16)]%Z m m' /\ wmono segs m m'
        /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp + -48)
      /\ rw_cells segs m' (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
      /\ RMREP (big_st st g rid n (u32 (c + 1))) m' /\ ticks_ok (big_st st g rid n (u32 (c + 1))))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock)
             gw a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (n + 20)) (wz x) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x18c)) fc None m (seg_rom segs)).
Proof using rc segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context s___libc_p30 g___stack_chk_guard
  s___stack_chk_guard img_lo img_hi img_rw img_top ZCA ZOK ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
  ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RWF RREPFOOT RCTXHEAD REFRES K_ctxhead K_wf K_shadow
  K_wf_regs K_wf_dj K_rctx_head_eq K_rrepfoot_eq K_rmeta_chunk_facts K_rreserved_disjoint2 K_rmrep_put_meta_frame
  K_rmrep_hdr_havoc K_rmrep_transport_unowned K_rarea_conc K_rarea_lr_lo K_rgroup_conc K_rmrep_put_group_new
  K_rmrep_set_mmap_counter st m g rid x n c lo MR TK G0 MSL RR GN AN SHN HC CR NR CLO.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @s___libc_p30; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_hi; @img_rw; @img_top;
  @ZCA; @ZOK; @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard; @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG;
  @ZORD; @RMREP; @RWF; @RREPFOOT; @RCTXHEAD; @REFRES; @K_ctxhead; @K_wf; @K_shadow; @K_wf_regs; @K_wf_dj;
  @K_rctx_head_eq; @K_rrepfoot_eq; @K_rmeta_chunk_facts; @K_rreserved_disjoint2; @K_rmrep_put_meta_frame;
  @K_rmrep_hdr_havoc; @K_rmrep_transport_unowned; @K_rarea_conc; @K_rarea_lr_lo; @K_rgroup_conc; @K_rmrep_put_group_new;
  @K_rmrep_set_mmap_counter; @st; @m; @g; @rid; @x; @n; @c; @lo; @MR; @TK; @G0; @MSL; @RR; @GN; @AN; @SHN; @HC; @CR;
  @NR; @CLO]).
  intros until fc. intros HG FR ST LO MI. unfold MMAP_THRESHOLD in NR. unfold Spec.Malloc.IB, UNIT in RR.
  set (r0 := mkRegion RKGroup x (n + 4 + 16)) in RR.
  pose proof (munch_refl [(G, G + 40); (x, x + 8); (s___malloc_context + 12, s___malloc_context + 16)]%Z m) as MU. pose
    proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_wf _ _ MR) as WF. pose proof (K_wf_regs _ WF) as WR. pose proof (K_wf_dj _ WF) as DJ.
  pose proof (K_shadow _ _ MR) as SH. pose proof (p9_im_ctxhead _ _ MR) as CX1.
  pose proof (K_rmeta_chunk_facts st m g MR MSL) as (CH & Gpos & GC & GI1 & GI2 & GRG & (rid0 & rg0 & Hrg0 & Krg0 & GL0
    & GH0)).
  fold G in CH, Gpos, GC, GI1, GI2, GRG, GL0, GH0. rewrite G0 in CH. unfold meta_cells in CH. cbn [m_prev m_next m_mem m_avail m_freed meta0 pw oconc] in CH.
  change (meta_word meta0) with 0 in CH.
  destruct (WR rid r0 RR) as (X0 & _ & XL & XC & XRF). cbn [r_base r_len r0] in X0, XL, XC, XRF.
  pose proof (round_up_pg_ge (n + 4 + 16)) as XRU.
  destruct (K_rreserved_disjoint2 _ _ XRF ltac:(lia)) as [XI1 XI2].
  destruct (SH rid r0 RR eq_refl) as [XW XB]. cbn [r_base r_len r0] in XW, XB.
  assert (HDR : rw_cells segs m x [C8 (wz 0); C1 (b8 0)]).
  { apply rw_cells_of_bytes; [cbn; repeat split; reflexivity| |].
    - cbn [cells_bytes cbytes app]. change (le8 (wz 0) ++ [b8 0]) with (zeros 9).
      apply p9_rzeros_bytes_at; [lia| cbn; atop_facts; lia|].
      intros o Ho. cbn in Ho. refine (proj1 (XB o 0 ltac:(lia) _)).
      unfold get_shadow. rewrite SHN. apply cell_read_shadow0.
    - cbn. eapply wr_at_sub; [exact XW| lia| lia]. }
  pose proof (GRG rid r0 RR eq_refl) as GX. cbn [r_base r_len r0] in GX.
  rewrite <- HG in CH.
  atop_facts.
  apply (evtF_evt segs allF). step. if_cases K; zify_cond K; rewrite ?wz_unsigned in K by lia. { exfalso. lia. } clear
    K.
  rewrite HC in CX1.
  pose proof (rw_cells_prefix segs m _ [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz
    c)] _ CX1) as CX3. clear CX1.
  assert (GW0 : gw = wz G) by (rewrite <- HG; symmetry; apply Z_to_bv_bv_unsigned).
  step. step.
  pose proof (munch_refl [(G, G + 40)]%Z m) as MUa. pose proof (wmono_refl segs m) as WMa.
  step.
  assert (PWX : pw st (Some (rid, 0)) = wz x).
  { unfold pw, oconc, conc, get_region. cbn [fst snd]. rewrite RR. cbn [r_base r0]. rewrite Z.add_0_r. reflexivity. }
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (CHA : rw_cells segs mX (conc st g) (meta_cells st (big_metaA rid)));
    [ unfold meta_cells; cbn [m_prev m_next m_mem m_avail m_freed big_metaA]; rewrite PWX;
      change (meta_word (big_metaA rid)) with 0; change (pw st None) with (wz 0); fold G; rewrite <- HG; exact CH
    | pose proof (K_rmrep_put_meta_frame st m mX g (big_metaA rid) MR MSL MUa WMa CHA) as MRA ] end.
  clear MUa WMa CHA.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(x, x + 8)]%Z mX) as MUb; pose proof (wmono_refl segs mX) as WMb end.
  cbv delta [wz]. step.
  set (stA := put_meta g (big_metaA rid) st) in MRA.
  destruct (K_rmrep_hdr_havoc stA _ (rid, 0) MRA TK) as [MRB0 TKB].
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRB1 : RMREP (hdr_havoc (rid, 0) stA) mX) end.
  { eapply (K_rmrep_transport_unowned _ _ _ _ MRB0 MUb WMb).
    intros lo' hi' a [E|[]] Ha. inversion E; subst lo' hi'. intros RF. rewrite K_rrepfoot_eq in RF.
    destruct RF as [R1|[R2|[R3|[R4|[(ak & ar & Hak & Rak)|[(b & gh & Hb & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[R5|R6]]]]]]]].
    - lia.
    - lia.
    - lia.
    - lia.
    - change (s_areas (hdr_havoc (rid, 0) stA)) with (s_areas st) in Hak. change (conc (hdr_havoc (rid, 0) stA) ak) with (conc st ak) in Rak.
      destruct (K_rarea_conc st ak ar WF Hak) as (rga & Hra & Ca & Sa0 & Sa1 & _ & NK & _).
      assert (NE : fst ak <> rid) by (intros EQ; destruct ak as [ak1 ak2]; cbn in EQ; subst ak1; rewrite (AN ak2) in Hak; discriminate).
      pose proof (K_rarea_lr_lo st ak ar rga WF Hak Hra). destruct (DJ _ _ _ _ Hra RR NE) as [D|D]; cbn [r_base r_len r0
        lr_lo r_kind] in D; lia.
    - change (s_groups (hdr_havoc (rid, 0) stA)) with (s_groups st) in Hb. change (conc (hdr_havoc (rid, 0) stA) b) with (conc st b) in Rb.
      destruct (K_rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _).
      assert (NE : fst b <> rid) by (intros EQ; destruct b as [b1 b2]; cbn in EQ; subst b1; rewrite (GN b2) in Hb; discriminate).
      pose proof (lr_lo_group rb Kb). destruct (DJ _ _ _ _ Hrb RR NE) as [D|D]; cbn [r_base r_len r0 lr_lo r_kind] in D; lia.
    - change (s_regions (hdr_havoc (rid, 0) stA)) with (s_regions st) in Hq.
      destruct (N.eq_dec q rid) as [->|NE].
      + rewrite RR in Hq. inversion Hq; subst rq. cbn [r_base r0] in Cq.
        destruct (cell_read_hdr_havoc_fresh stA (rid, 0) (a - x) SHN ltac:(reflexivity) ltac:(cbn; lia)) as [h Hh].
        cbn [fst snd] in Hh. rewrite Z.add_0_l in Hh. rewrite Hh in Cq. discriminate.
      + pose proof (lr_lo_group rq Kq). destruct (DJ _ _ _ _ Hq RR NE) as [D|D]; cbn [r_base r_len r0 lr_lo r_kind] in D; lia.
    - lia.
    - lia. }
  clear MRB0 MUb WMb.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRB : RMREP (put_group (rid, 0) (Some g) 0 (hdr_havoc (rid, 0) stA)) mX) end.
  { eapply (K_rmrep_put_group_new _ _ (rid, 0) g 0 r0 (b8 0) MRB1); [apply GN| exact RR| reflexivity| cbn; zg9| cbn [snd
    r_len r0]; lia| reflexivity| |reflexivity].
    change (conc (hdr_havoc (rid, 0) stA) (rid, 0)) with (conc st (rid, 0)). change (pw (hdr_havoc (rid, 0) stA) (Some g)) with (wz G).
    unfold conc, get_region. cbn [fst snd]. rewrite RR. cbn [r_base r0]. rewrite Z.add_0_r. rewrite <- GW0. exact HDR. }
  clear MRB1.
  step. step. step. step. step. step.
  rewrite ?(unsigned_lit (n + 4115)) by lia.
  assert (LR : 0 <= Z.land (n + 4115) 18446744073709549568 <= n + 4115) by (split; [apply Z.land_nonneg; lia| apply
    land_le_l; zg9]).
  rewrite ?(unsigned_lit (Z.land (n + 4115) 18446744073709549568)) by lia.
  replace (n + 4115) with (n + 4064 + 51) by lia. rewrite (p9_rbig_word_eq rid n) by lia.
  pose proof (meta_word_big_range rid n ltac:(lia)) as MWR.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(G, G + 40)]%Z mX) as MUc; pose proof (wmono_refl segs mX) as WMc end.
  change (Z_to_bv 64 (meta_word (big_meta rid n))) with (wz (meta_word (big_meta rid n))).
  step. step. step.
  set (stB := put_group (rid, 0) (Some g) 0 (hdr_havoc (rid, 0) stA)) in MRB.
  lazymatch goal with H : rw_cells segs ?mX (bv_unsigned gw) _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (CHC : rw_cells segs mX (conc stB g) (meta_cells stB (big_meta rid n)));
    [ change (conc stB g) with G; rewrite <- HG; unfold meta_cells; cbn [m_prev m_next m_mem m_avail m_freed big_meta];
      change (pw stB (Some (rid, 0))) with (pw st (Some (rid, 0))); rewrite PWX; change (pw stB None) with (pw st None); exact H
    | pose proof (K_rmrep_put_meta_frame stB _ mX g (big_meta rid n) MRB MSL MUc WMc CHC) as MRC ] end.
  clear MUc WMc CHC MRB.
  lazymatch goal with H : rw_cells segs ?mX s___malloc_context _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (rw_cells_read_at segs _ _ _ 12 _ 4 (wa (s___malloc_lock + 20)) H eq_refl eq_refl
      ltac:(unfold wa; f_equal; lia)) as RDC end.
  step. rewrite ?(sx32_wz_sxv c) by lia. clear RDC. step.
  lazymatch goal with H : rw_cells segs ?mX s___malloc_context _ |- _ =>
    pose proof (rw_cells_store_ok_at segs _ _ _ 12 (C4 (wz c)) 4 (Z_to_bv 64 (s___malloc_lock + 20)) H eq_refl eq_refl
      ltac:(unfold wa; f_equal; lia)) as SOK;
    clear H end.
  st1. rewrite p9_le4_swrap_succ by lia.
  set (stC := put_meta g (big_meta rid n) stB) in MRC.
  assert (VR : 0 <= u32 (c + 1) < 2^32) by (unfold u32; Z.div_mod_to_equations; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_mmap_counter stC mX (u32 (c + 1)) MRC VR) as MRD end.
  clear MRC.
  raw_store_finishR (s___malloc_context + 12) (le4 (wz (u32 (c + 1)))) FR ST MU WM SOK.
  step.
  apply evtF_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [exact MRD| exact TKB].
Qed.
End SUCC.

(* Module RF_malloc_enf's glue walk *)
Local Unset Keyed Unification.
Lemma p9_renf_glue_walk : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw
  gw iw rav s0v s1v s2v s3v s4v : word)
    F fc (m : mem) (st : mstate),
  rw_cells segs m s___malloc_context (RCTXHEAD st) ->
  rw_cells segs m s___malloc_lock [C4 (wz 0)] ->
  rw_cells segs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  48 <= bv_unsigned sp ->
  0 <= c_mmap_counter (ctx st) < 2^32 ->
  evt segs (fun ms' => ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v gw iw nw (wz (sxv (c_mmap_counter (ctx st)))) a4 a5
    a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 s_enframe) fc None m (seg_rom segs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock) a0 a1 a2 a3 a4 a5
        a6 a7 gw iw s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x324)) fc None m (seg_rom segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context s___libc_p30 g___stack_chk_guard
  s___stack_chk_guard img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_context ZIMG ZORD RCTXHEAD K_rctx_head_eq
  ZB_unlock.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @s___libc_p30; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_hi; @img_rw; @img_top;
  @ZCA; @ZOK; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RCTXHEAD; @K_rctx_head_eq; @ZB_unlock]).
  intros until st. intros CH LK FR SP48 CTR.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  rewrite K_rctx_head_eq in CH.
  pose proof (rw_cells_read_at segs _ _ _ 12 _ 4 (wa (s___malloc_lock + 20)) CH eq_refl eq_refl
    ltac:(unfold wa; f_equal; lia)) as RDC.
  apply (evtF_evt segs allF). step. rewrite ?sx32_wz_sxv by lia. clear RDC.
  step. step.
  apply evt_evtF_allF. eapply evt_cut.
  { eapply p9_im_unlock_eq; rewrite ?unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->. rewrite (p9_im_za_ret 0x330) by zg9. apply (evtF_evt segs allF).
  do 12 step.
  apply evtF_done. reflexivity.
Qed.

(* Module RF_malloc_small's call of alloc_slot (ras_call_implT) *)
Local Unset Keyed Unification.
Section ASCALL.
Context {R : Type}.
Variables (K : mstate -> option (aptr * Z) -> Malloc.M R) (bail : Malloc.M R) (o m0 : mem) (st : mstate) (s : PState)
          (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t : N).
Variables (as_pre : mstate -> mstate -> Z -> Z -> nat -> Prop) (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop).
(* ralloc_slot_stmt as_pre as_inv, with the bodies of ralloc_slot_stmt and ras_post written out (the link's Section has
   ralloc_slot_stmt itself as its hypothesis RAS) *)
Hypothesis RAS :
  (forall (fuel : nat) (R : Type) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st0 st : mstate) (lo sc req : Z) (errv : word),
  as_pre st0 st sc req fuel ->
  RMREP st m -> ticks_ok st -> unk_agree st o m -> brk_link_ps st s ->
  RAUXV_OK m (bv_unsigned sp) ->
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RAS_STACK sc ->
  rw_cells segs m (errno_addr tp) [C4 errv] -> mem_inv segs m ->
  tp = Z_to_bv 64 s_bss_p10150 ->
  a0 = Z_to_bv 64 sc -> a1 = Z_to_bv 64 req ->
  (forall st1 idx s' ms',
     (exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (errv' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                    t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs)
      /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (errno_addr tp) [C4 errv'] /\ RAUXV_OK m' (bv_unsigned sp)
      /\ RMREP st1 m' /\ ticks_ok st1 /\ unk_agree st1 o m'
      /\ RPRES (RMFP st0 st1 lo (bv_unsigned sp)) m m'
      /\ mrel st st1 /\ brk_link_ps st1 s'
      /\ ps_m s' = ps_m s /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
      /\ as_inv st0 st st1 sc idx
      /\ 0 <= c_mmap_counter (ctx st1) < 2^32
      /\ (idx = -1
          \/ (0 <= idx /\ exists g b r, active st1 sc = Some g /\ slot_ok st1 g b r idx req
                /\ (forall a, r_base r + snd b + 16 + get_stride (get_meta_rec st1 g) * idx - 4 <= a
                             < r_base r + snd b + 16 + get_stride (get_meta_rec st1 g) * idx
                               + get_stride (get_meta_rec st1 g) - 4 ->
                      RMFP st0 st1 lo (bv_unsigned sp) a)
                /\ (s_regions st0 = ∅ -> rdv pans_mem o st1 (fst b, snd b + (16 + get_stride (get_meta_rec st1 g) * idx)
                      + -3) = 0)))) ->
     RIMPLT o (k st1 idx) s' Q ms') ->
  RIMPLT o (alloc_slot full_lay fuel st sc req k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s_alloc_slot) fc None m (seg_rom segs))).
(* renf_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo, its body written out *)
Hypothesis HENF :
  (forall (st2 : mstate) (g b : aptr) (r : region) (idx : Z) (m1 : mem) (s' : PState) (errv : word)
         (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 ra' : word),
    RMREP st2 m1 -> ticks_ok st2 -> unk_agree st2 o m1 -> mem_inv segs m1 ->
    stk segs m1 lo (bv_unsigned sp + -48) ->
    rw_cells segs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
    rw_cells segs m1 (errno_addr tp) [C4 errv] -> RAUXV_OK m1 (bv_unsigned sp) ->
    RPRES (RMFP st st2 lo (bv_unsigned sp)) m0 m1 ->
    (forall a, r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx - 4 <= a
                 < r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx + get_stride (get_meta_rec st2 g) - 4 ->
       RMFP st st2 lo (bv_unsigned sp) a) ->
    0 <= c_mmap_counter (ctx st2) < 2^32 ->
    slot_ok st2 g b r idx n ->
    (expo_cond st n -> rdv pans_mem o st2 (fst b, snd b + (16 + get_stride (get_meta_rec st2 g) * idx) + -3) = 0) ->
    mrel st st2 -> brk_link_ps st2 s' -> ps_m s' = ps_m s -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
    RIMPLT o (K st2 (Some (g, idx))) s' Q
          (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock)
                   a0 a1 a2 a3 a4 a5 a6 a7 (pw st2 (Some g)) (wz idx) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x324)) fc None m1 (seg_rom segs))).
(* rfail_hyp K o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc lo, its body written out *)
Hypothesis HFAIL :
  (forall (st2 : mstate) (m1 : mem) (s' : PState) (errv : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    RMREP st2 m1 -> ticks_ok st2 -> mem_inv segs m1 -> stk segs m1 lo (bv_unsigned sp) ->
    rw_cells segs m1 (errno_addr tp) [C4 errv] -> RAUXV_OK m1 (bv_unsigned sp) ->
    RPRES (RMFP st st2 lo (bv_unsigned sp)) m0 m1 ->
    mrel st st2 -> brk_link_ps st2 s' -> ps_m s' = ps_m s -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
    RIMPLT o (K st2 None) s' Q
          (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (ret_pc ra) fc None m1 (seg_rom segs))).
Hypothesis MR0 : RMREP st m0.
Hypothesis TP : tp = Z_to_bv 64 s_bss_p10150.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 48 - RAS_STACK 0.
Hypothesis NT : n < MMAP_THRESHOLD.
Hypothesis BL : brk_link_ps st s.

Let st1 := set_tick t st.

Lemma p9_ras_call_implT :
  forall (m1 : mem) (errv : word) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2r t3 t4 t5 t6 ra' : word) (sc : Z),
  as_pre st st1 sc n FUEL ->
  RMREP st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv segs m1 ->
  stk segs m1 lo (bv_unsigned sp + -48) ->
  rw_cells segs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells segs m1 (errno_addr tp) [C4 errv] -> RAUXV_OK m1 (bv_unsigned sp) ->
  RPRES (RMFP st st1 lo (bv_unsigned sp)) m0 m1 ->
  0 <= sc < 48 ->
  RIMPLT o (alloc_slot full_lay FUEL st1 sc n
             (fun st2 idx => if idx <? 0 then K st2 None
                             else match active st2 sc with
                                  | Some gp => K st2 (Some (gp, idx))
                                  | None => SVis (EUndef UBadPtr) (fun _ => bail)
                                  end) bail) s Q
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock) a0
          a1 a2 a3 a4 a5 a6 a7
                 s2r (Z_to_bv 64 d_228) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x300))
                   fc None m1 (seg_rom segs)).
Proof using rc segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context s___libc_p30 g___stack_chk_guard
  s___stack_chk_guard img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_context ZIMG ZORD RMREP K_actives K_lock
  s_bss_p10150 ZRG_s_bss_p10150 RIMPLT RPRES RAUXV_OK RMFP RAS_STACK
  K_rimplT_from_evt K_RAS_STACK_ge K_RAS_STACK_mono K_rregion_facts
  K_rauxv_ok_weaken K_rframe_after_call K_rauxv_ok_malloc_fp K_rpres_except_trans K_rpres_except_mono
  K_rmalloc_fp_sp_mono K_rmalloc_fp_st_mono K_rmalloc_fp_mono ZB_unlock R K bail o m0 st s Q ra sp gp tp s5 s6 s7 s8 s9
  s10 s11 s0v s1v s2v s3v s4v F fc n lo t as_pre as_inv RAS HENF HFAIL MR0 TP CLO LO NT BL.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @s___libc_p30; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_hi; @img_rw; @img_top;
  @ZCA; @ZOK; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @K_actives; @K_lock; @s_bss_p10150; @ZRG_s_bss_p10150;
  @RIMPLT; @RPRES; @RAUXV_OK; @RMFP; @RAS_STACK;
  @K_rimplT_from_evt; @K_RAS_STACK_ge; @K_RAS_STACK_mono; @K_rregion_facts; @K_rauxv_ok_weaken;
  @K_rframe_after_call; @K_rauxv_ok_malloc_fp; @K_rpres_except_trans; @K_rpres_except_mono; @K_rmalloc_fp_sp_mono;
  @K_rmalloc_fp_st_mono; @K_rmalloc_fp_mono; @ZB_unlock; @R; @K; @bail; @o; @m0; @st; @s; @Q; @ra; @sp; @gp; @tp; @s5;
  @s6; @s7; @s8; @s9; @s10; @s11; @s0v; @s1v; @s2v; @s3v; @s4v; @F; @fc; @n; @lo; @t; @as_pre; @as_inv; @RAS; @HENF;
  @HFAIL; @MR0; @TP; @CLO; @LO; @NT; @BL]).
  intros until sc. intros PRE MR TK UA MI ST FR ERR AUX PE SC48.
  pose proof RAS as RAS'. pose proof HENF as HENF'. pose proof HFAIL as HFAIL'.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  atop_facts. pose proof (K_RAS_STACK_ge sc) as ASG. pose proof (K_RAS_STACK_mono 0 sc ltac:(lia)) as ASM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m1) as MU. pose proof (wmono_refl segs m1) as WM.
  assert (RB0 : forall rid r1, (s_regions st1) !! rid = Some r1 -> 0 <= r_base r1 /\ r_base r1 + round_up_pg (r_len r1) <= ATOP).
  { intros rid r1 H1. pose proof (K_rregion_facts st1 m1 rid r1 MR H1) as (X1 & _ & X2 & _). atop_facts. lia. }
  subst tp. rewrite unsigned_lit in ERR by lia.
  apply K_rimplT_from_evt.
  apply (evtF_evt segs allF). step. rewrite ?(Z.add_0_r sc), ?(swrap32_small sc) by lia. step. step.
  step. apply evtF_done.
  eapply (RAS' FUEL) with (st0 := st) (lo := lo).
  all: lazymatch goal with
       | |- as_pre _ _ _ _ _ => try exact PRE
       | |- RMREP _ _ => try exact MR
       | |- ticks_ok _ => try exact TK
       | |- unk_agree _ _ _ => try exact UA
       | |- brk_link_ps _ _ => try exact BL
       | |- RAUXV_OK _ _ => try (rewrite unsigned_lit by lia; eapply K_rauxv_ok_weaken; [exact AUX| atop_facts; lia])
       | |- stk _ _ _ _ => try (rewrite unsigned_lit by lia; exact ST)
       | |- mem_inv _ _ => try assumption
       | |- rw_cells _ _ _ [C4 _] => try (rewrite unsigned_lit by lia; exact ERR)
       | |- _ => idtac
       end.
  all: try (rewrite ?unsigned_lit by lia; atop_facts; lia).
  all: try reflexivity.
  intros st2 idx s' ms' PO.
  destruct PO as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & MR' & TK' & UA' & PE' & MREL & BL' & PSM & PSF & PSO & INV' & CTR' & RES).
  rewrite (p9_im_za_ret 0x310) by zg9.
  rewrite ?unsigned_lit in ST', AUX', PE', RES by lia.
  pose proof (K_rframe_after_call st st2 lo _ m0 m1 m' m' _ _ MR0 MR' PE' FR ltac:(lia) ltac:(atop_facts; lia)) as FR'.
  assert (AUX2' : RAUXV_OK m' (bv_unsigned sp)) by (eapply (K_rauxv_ok_malloc_fp st st2 lo _ m0 m' m1 m'); [exact MR0|
    exact MR'| exact AUX| exact PE'| atop_facts; lia| lia]).
  assert (PE2 : RPRES (RMFP st st2 lo (bv_unsigned sp)) m0 m').
  { eapply K_rpres_except_trans; [| eapply K_rpres_except_mono; [exact PE'|]; intros a Ha; eapply K_rmalloc_fp_sp_mono;
    [|exact Ha]; lia].
    eapply K_rpres_except_mono; [exact PE|]. intros a Ha. eapply K_rmalloc_fp_st_mono; [exact MREL|].
    eapply K_rmalloc_fp_mono; [|exact Ha]. intros rid r1 H1. exists r1. repeat split; auto. lia. }
  assert (MREL2 : mrel st st2) by (eapply mrel_trans; [|exact MREL]; apply mrel_same; reflexivity).
  pose proof (K_actives _ _ MR') as CXA'. pose proof (K_lock _ _ MR') as ML'.
  clear MU WM PE AUX.
  destruct RES as [-> | (IDX0 & g & b & r & ACT2 & SO & SPANFP & EXPO)].
  -
    change (-1 <? 0) with true. cbv iota.
    apply K_rimplT_from_evt. apply (evtF_evt segs allF).
    step. if_cases KB; zify_cond KB. 2:{ exfalso. lia. }
    clear KB.
    step. step.
    step.
    apply evt_evtF_allF. eapply evt_cut.
    { eapply p9_im_unlock_eq; rewrite ?unsigned_lit by lia; [reflexivity| exact ML']. }
    intros ms'' ->. rewrite (p9_im_za_ret 0x36c) by zg9. apply (evtF_evt segs allF).
    step. step. step. step. step. step. step. step. step. step.
    release_frame FR' ST' (bv_unsigned sp).
    apply evtF_done. eapply (HFAIL' st2 m' s' errv').
    all: try assumption.
  -
    replace (idx <? 0) with false by (symmetry; apply Z.ltb_ge; lia). rewrite ACT2.
    pose proof SO as [Hmem Hr Hk B0 B16 IDX LI32 SPAN S16 SMOD S31 N0' NS NOGRP HDR0 Q16 SSL MSL AVr FRr FBr MPL SCr].
    apply K_rimplT_from_evt. apply (evtF_evt segs allF).
    step. if_cases KB; zify_cond KB. { exfalso. rewrite ?unsigned_lit in KB by lia. lia. }
    clear KB.
    step. step. rewrite ?(p9_land_ones_bv sc), ?(unsigned_lit sc), ?(Z.shiftl_mul_pow2 sc 3) by zg9. try change (2 ^ 3)
      with 8. step.
    pose proof (actives_nth st2 sc ltac:(lia)) as NTH. rewrite ACT2 in NTH.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (u64arr_read segs mc _ (actives st2) sc (pw st2 (Some g)) (Z_to_bv 64 (s___malloc_lock + sc * 8 + 88))
        CXA' NTH ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD end.
    step.
    apply evtF_done.
    change (Z_to_bv 64 idx) with (wz idx).
    eapply (HENF' st2 g b r idx m' s' errv').
    all: try assumption.
    + intros a Ha. eapply K_rmalloc_fp_sp_mono; [|apply SPANFP; exact Ha]. lia.
    + intros [X|X]; [exfalso; unfold MMAP_THRESHOLD in *; lia|]. apply EXPO. exact X.
Qed.
End ASCALL.

(* Module RF_malloc_small's walks *)
Local Unset Keyed Unification.
Definition p9_rcoarse_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' : word) (F : bvmap 5
  word) (fc : bv 32)
    (m : mem) (st : mstate) (n sc' : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3,
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock) a0
      a1 a2 a3 a4 a5 a6 a7
                  (pw st (active st sc')) (Z_to_bv 64 d_228) (Z_to_bv 64 sc') s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                    (Z_to_bv 64 (za + 0x2c8)) fc None m (seg_rom segs)
    /\ a0 = wz (sxv (match active st sc' with Some g => m_avail (get_meta_rec st g) | None => 0 end)).

Section COARSE.
Variables (st : mstate) (LB : list block) (m1 : mem) (t : N).
Let st1 := set_tick t st.
Hypothesis MF : @MFACTS_g _ REFRES st LB.
Hypothesis MR : RMREP st1 m1.
Hypothesis MI : mem_inv segs m1.

Lemma p9_ractive_ptr_facts sc g : active st sc = Some g -> 0 < conc st1 g /\ conc st1 g + 40 <= ATOP /\ meta_slot st1 g
  /\ (exists b, m_mem (get_meta_rec st g) = Some b)
  /\ 0 <= m_avail (get_meta_rec st g) < 2^32 /\ 0 <= m_freed (get_meta_rec st g) < 2^32
  /\ 0 <= m_last_idx (get_meta_rec st g) + 32 * m_freeable (get_meta_rec st g) + 64 * m_sizeclass (get_meta_rec st g) + 4096 * m_maplen (get_meta_rec st g) < 2^64.
Proof using rc segs img_lo img_rw img_top RMREP REFRES K_rmeta_chunk_facts st LB m1 t MF MR.
  ltac2:(PinC.pin_clear [@rc; @segs; @img_lo; @img_rw; @img_top; @RMREP; @REFRES; @K_rmeta_chunk_facts; @st; @LB; @m1;
  @t; @MF; @MR]).
  intros ACT.
  pose proof (mf_active _ _ MF) as FA. change (fact_active (strip st)) with (fact_active st) in FA.
  destruct (FA sc g ACT) as (SC48 & GSC & NN).
  destruct (m_mem (get_meta_rec st g)) as [b|] eqn:Hm; [|congruence].
  pose proof (mf_gmeta _ _ MF) as FG. change (fact_gmeta (strip st)) with (fact_gmeta st) in FG.
  specialize (FG g b Hm). cbv zeta in FG. destruct FG as (MSL & AV & FR & LI & FB & SC & ML & _).
  pose proof (K_rmeta_chunk_facts st1 m1 g MR MSL) as (_ & G0 & GC & _).
  split; [exact G0|]. split; [exact GC|]. split; [exact MSL|]. split; [exists b; reflexivity|]. split; [exact AV|]. split; [exact FR|].
  pose proof (mf_maplen _ _ MF g b Hm) as MP. change (get_meta_rec (strip st) g) with (get_meta_rec st g) in MP. lia.
Qed.

Lemma p9_rcoarse_walk : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' :
  word) F fc (n sc : Z),
  0 <= sc < 48 -> (sc < 32 -> 0 <= Z.lor sc 1 < 48) ->
  evt segs (p9_rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n
    (coarse_sc st sc))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock) a0 a1
        a2 a3 a4 a5 a6 a7
               s2 (Z_to_bv 64 d_228) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x20c)) fc
                 None m1 (seg_rom segs)).
Proof using rc segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context s___libc_p30 g___stack_chk_guard
  s___stack_chk_guard img_lo img_rw img_top ZCA ZOK ZORD RMREP REFRES K_actives K_usages K_rmeta_chunk_facts st LB m1 t
  MF MR.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @s___libc_p30; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_rw; @img_top; @ZCA;
  @ZOK; @ZORD; @RMREP; @REFRES; @K_actives; @K_usages; @K_rmeta_chunk_facts; @st; @LB; @m1; @t; @MF; @MR]).
  intros until sc. intros SC48 SC1.
  pose proof (K_actives _ _ MR) as CXA. pose proof (K_usages _ _ MR) as CXU.
  pose proof (mf_usage _ _ MF) as FU. change (fact_usage (strip st)) with (fact_usage st) in FU.
  atop_facts.
  apply (evtF_evt segs allF). step. rewrite ?(Z.add_0_r sc), ?(swrap32_small sc) by lia. step. rewrite ?(p9_land_ones_bv
    sc), ?(unsigned_lit sc), ?(Z.shiftl_mul_pow2 sc 3) by zg9. try change (2 ^ 3) with 8. step.
  pose proof (actives_nth st1 sc ltac:(lia)) as NTH. change (active st1 sc) with (active st sc) in NTH.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (u64arr_read segs mc _ (actives st1) sc _ (Z_to_bv 64 (s___malloc_lock + sc * 8 + 88)) CXA NTH ltac:(lia)
      ltac:(unfold wa; f_equal; lia)) as RD end.
  step.
  assert (J40 : forall (a0' a1' a2' a3' : word) (sc' : Z), 0 <= sc' < 48 ->
    evt segs (p9_rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n sc')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock) a0'
        a1' a2' a3' a4 a5 a6 a7
               (pw st1 (active st sc')) (Z_to_bv 64 d_228) (Z_to_bv 64 sc') s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                 (Z_to_bv 64 (za + 0x2b8)) fc None m1 (seg_rom segs))).
  { intros a0' a1' a2' a3' sc' SC'. apply (evtF_evt segs allF).
    destruct (active st sc') as [g|] eqn:ACT'.
    - destruct (p9_ractive_ptr_facts sc' g ACT') as (G0 & GC & MSL & _ & AV & FR & MW). atop_facts.
      pose proof (K_rmeta_chunk_facts st1 m1 g MR MSL) as (MM & _).
      change (get_meta_rec st1 g) with (get_meta_rec st g) in MM. unfold meta_cells, meta_word in MM.
      unfold pw. cbn [oconc]. set (gw := wz (conc st1 g)) in *.
      assert (HG : bv_unsigned gw = conc st1 g) by (subst gw; apply wz_unsigned; lia).
      rewrite <- HG in MM.
      step. if_cases K; zify_cond K. { exfalso. rewrite HG in K. lia. }
      step. rewrite (sx32_wz_sxv (m_avail (get_meta_rec st g))) by lia. step.
      apply evtF_done. unfold p9_rcoarse_post. change (active st1 sc') with (active st sc'). rewrite ACT'. do 4 eexists.
        split; [subst gw; reflexivity| reflexivity].
    - unfold pw. cbn [oconc].
      step. if_cases K; zify_cond K. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K by zg9. lia. }
      step.
      apply evtF_done. unfold p9_rcoarse_post. change (active st1 sc') with (active st sc'). rewrite ACT'. do 4 eexists.
        split; [reflexivity| reflexivity]. }
  assert (J4c : forall (a0' a1' a2' a3' : word) (sc' : Z), active st sc' = None ->
    evt segs (p9_rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n sc')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock) a0'
        a1' a2' a3' a4 a5 a6 a7
               (Z_to_bv 64 0) (Z_to_bv 64 d_228) (Z_to_bv 64 sc') s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za
                 + 0x2c4)) fc None m1 (seg_rom segs))).
  { intros a0' a1' a2' a3' sc' ACT'. apply (evtF_evt segs allF). step.
    apply evtF_done. unfold p9_rcoarse_post. change (active st1 sc') with (active st sc'). rewrite ACT'. do 4 eexists.
      split; [reflexivity| reflexivity]. }
  assert (J2c : forall (a1' a2' a3' s4' : word) (sc' : Z), 0 <= sc' < 48 ->
    evt segs (p9_rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1 st1 n sc')
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 s___malloc_lock)
        (Z_to_bv 64 sc') a1' a2' a3' a4 a5 a6 a7
               (Z_to_bv 64 0) (Z_to_bv 64 d_228) s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x2a4)) fc
                 None m1 (seg_rom segs))).
  { intros a1' a2' a3' s4' sc' SC'. apply (evtF_evt segs allF).
    step. rewrite ?(Z.add_0_r sc'), ?(swrap32_small sc') by lia. step. rewrite ?(p9_land_ones_bv sc'), ?(unsigned_lit
      sc'), ?(Z.shiftl_mul_pow2 sc' 3) by zg9. try change (2 ^ 3) with 8. step.
    pose proof (actives_nth st1 sc' ltac:(lia)) as NTH'. change (active st1 sc') with (active st sc') in NTH'.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (u64arr_read segs mc _ (actives st1) sc' _ (Z_to_bv 64 (s___malloc_lock + sc' * 8 + 88)) CXA NTH'
        ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD' end.
    step. step. apply evt_evtF_allF. apply J40. exact SC'. }
  step.
  destruct (active st sc) as [g|] eqn:ACT.
  -
    destruct (p9_ractive_ptr_facts sc g ACT) as (G0 & GC & _). atop_facts.
    unfold pw. cbn [oconc].
    if_cases K1; zify_cond K1. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K1 by lia. lia. }
    clear K1.
    replace (coarse_sc st sc) with sc by (unfold coarse_sc; rewrite ACT; reflexivity).
    change (wz (conc st1 g)) with (pw st1 (Some g)). rewrite <- ACT. apply evt_evtF_allF. apply J40. exact SC48.
  -
    unfold pw. cbn [oconc].
    if_cases K1; zify_cond K1. { exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K1 by zg9. lia. }
    clear K1.
    assert (CS : forall b : bool, (4 <=? sc) && (sc <? 32) && negb (sc =? 6) && Z.even sc && (usage st sc =? 0) = b ->
              coarse_sc st sc = if b then
                (let usage1 := usage st (Z.lor sc 1) in
                 let usage1 := match active st (Z.lor sc 1) with
                    | None => usage1 + 3
                    | Some _ => let ar := get_meta_rec st (default (0%N,-1) (active st (Z.lor sc 1))) in
                                if (m_avail ar =? 0) && (m_freed ar =? 0) then usage1 + 3 else usage1
                    end in
                 if usage1 <=? 12 then Z.lor sc 1 else sc) else sc).
    { intros b Hb. unfold coarse_sc. rewrite ACT, Hb. reflexivity. }
    step. step. if_cases K2; zify_cond K2; rewrite ?(unsigned_lit sc) in K2 by lia.
    +
      rewrite (CS false) by (subst sc; reflexivity).
      change (wz 0) with (pw st1 None). rewrite <- ACT. apply evt_evtF_allF. apply J40. exact SC48.
    +
      step. step. step. if_cases K3; zify_cond K3; rewrite (swrap32_small (sc + -4)), land_ones64 in K3 by lia.
      *
        rewrite (CS false). 2:{ destruct (Z.lt_ge_cases sc 4); [replace (4 <=? sc) with false by (symmetry; apply Z.leb_gt; lia); reflexivity|].
             replace (sc <? 32) with false by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia). destruct (4 <=? sc); reflexivity. }
        change (wz 0) with (pw st1 None). rewrite <- ACT. apply evt_evtF_allF. apply J40. exact SC48.
      * assert (SC432 : 4 <= sc < 32) by (Z.div_mod_to_equations; lia). clear K3. rename K2 into NE6.
        step. step. if_cases K4; zify_cond K4; rewrite ?(unsigned_lit sc) in K4 by lia.
        --
           rewrite (CS false).
           2:{ replace (4 <=? sc) with true by (symmetry; apply Z.leb_le; lia). replace (sc <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
               replace (sc =? 6) with false by (symmetry; apply Z.eqb_neq; lia).
               destruct (Z.even sc) eqn:EV; [|reflexivity]. exfalso. apply K4. apply (proj2 (land_1_even sc)). exact EV. }
           step. step. apply evt_evtF_allF. apply J4c. exact ACT.
        -- pose proof (proj1 (land_1_even sc) K4) as EV.
           pose proof (usages_nth st1 sc ltac:(lia)) as NTHU. change (usage st1 sc) with (usage st sc) in NTHU.
           lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
             pose proof (u64arr_read segs mc _ (usages st1) sc _ (Z_to_bv 64 (s___malloc_lock + sc * 8 + 472)) CXU NTHU
               ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDU end.
           step. pose proof (FU sc) as FUsc.
           step. if_cases K6; zify_cond K6; rewrite ?wz_unsigned in K6 by lia.
           **
              assert (COND : (4 <=? sc) && (sc <? 32) && negb (sc =? 6) && Z.even sc && (usage st sc =? 0) = true).
              { replace (4 <=? sc) with true by (symmetry; apply Z.leb_le; lia).
                replace (sc <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
                replace (sc =? 6) with false by (symmetry; apply Z.eqb_neq; lia).
                rewrite EV. replace (usage st sc =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
              specialize (SC1 ltac:(lia)). set (sc1 := Z.lor sc 1) in *.
              step. rewrite ?(unsigned_lit sc) by lia. fold sc1.
              step. rewrite ?(Z.add_0_r sc1), ?(swrap32_small sc1) by lia. step. rewrite ?(p9_land_ones_bv sc1),
                ?(unsigned_lit sc1), ?(Z.shiftl_mul_pow2 sc1 3) by zg9. try change (2 ^ 3) with 8. step.
              pose proof (actives_nth st1 sc1 ltac:(lia)) as NTH1. change (active st1 sc1) with (active st sc1) in NTH1.
              lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
                pose proof (u64arr_read segs mc _ (actives st1) sc1 _ (Z_to_bv 64 (s___malloc_lock + sc1 * 8 + 88)) CXA
                  NTH1 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD1 end.
              step.
              pose proof (usages_nth st1 sc1 ltac:(lia)) as NTHU1. change (usage st1 sc1) with (usage st sc1) in NTHU1.
              lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
                pose proof (u64arr_read segs mc _ (usages st1) sc1 _ (Z_to_bv 64 (s___malloc_lock + sc1 * 8 + 472)) CXU
                  NTHU1 ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDU1 end.
              step. pose proof (FU sc1) as FU1.
              set (u1 := match active st sc1 with
                         | None => usage st sc1 + 3
                         | Some _ => let ar := get_meta_rec st (default (0%N,-1) (active st sc1)) in
                                     if (m_avail ar =? 0) && (m_freed ar =? 0) then usage st sc1 + 3 else usage st sc1 end).
              assert (U1 : 0 <= u1 < 2^61).
              { unfold u1. destruct (active st sc1); [match goal with |- context [if ?c then _ else _] => destruct c end|]; lia. }
              assert (CS1 : coarse_sc st sc = if u1 <=? 12 then sc1 else sc).
              { rewrite (CS true COND). reflexivity. }
              clear CS.
              assert (J20 : forall (a2' a3' : word),
                evt segs (p9_rcoarse_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' F fc m1
                  st1 n (coarse_sc st sc))
                  (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64
                    s___malloc_lock) (Z_to_bv 64 sc1) (wz u1) a2' a3' a4 a5 a6 a7
                           (Z_to_bv 64 0) (Z_to_bv 64 d_228) (Z_to_bv 64 sc) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                             (Z_to_bv 64 (za + 0x298)) fc None m1 (seg_rom segs))).
              { intros a2' a3'. apply (evtF_evt segs allF). step. step. if_cases K9; zify_cond K9; rewrite ?wz_unsigned,
                ?unsigned_lit in K9 by lia.
                -
                  rewrite CS1. replace (u1 <=? 12) with true by (symmetry; apply Z.leb_le; lia). apply evt_evtF_allF.
                    apply J2c. exact SC1.
                -
                  step. rewrite CS1. replace (u1 <=? 12) with false by (symmetry; apply Z.leb_gt; lia). apply
                    evt_evtF_allF. apply J2c. exact SC48. }
              change (Z_to_bv 64 0) with (wz 0).
              destruct (active st sc1) as [g1|] eqn:ACT1.
              +++
                  destruct (p9_ractive_ptr_facts sc1 g1 ACT1) as (G10 & G1C & MSL1 & _ & AV1 & FR1 & MW1). atop_facts.
                  pose proof (K_rmeta_chunk_facts st1 m1 g1 MR MSL1) as (MM1 & _).
                  change (get_meta_rec st1 g1) with (get_meta_rec st g1) in MM1. unfold meta_cells, meta_word in MM1.
                  unfold pw. cbn [oconc]. set (gw := wz (conc st1 g1)) in *.
                  assert (HG : bv_unsigned gw = conc st1 g1) by (subst gw; apply wz_unsigned; lia).
                  rewrite <- HG in MM1.
                  step. if_cases K7; zify_cond K7. { exfalso. rewrite HG in K7. lia. } clear K7.
                  cbn [default from_option id] in u1.
                  step. rewrite (sx32_wz_sxv (m_avail (get_meta_rec st g1))) by lia.
                  pose proof (sxv_range (m_avail (get_meta_rec st g1))) as RA1.
                  step. if_cases K8; zify_cond K8; rewrite ?wz_unsigned in K8 by lia.
                  ***
                      assert (NA : m_avail (get_meta_rec st g1) <> 0) by (intros E; rewrite E in K8; apply K8; reflexivity).
                      replace (wz (usage st sc1)) with (wz u1).
                      2:{ unfold u1. replace (m_avail (get_meta_rec st g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact NA). reflexivity. }
                      apply evt_evtF_allF. apply J20.
                  *** apply (proj1 (sxv_zero (m_avail (get_meta_rec st g1)) ltac:(lia))) in K8.
                      step. rewrite (sx32_wz_sxv (m_freed (get_meta_rec st g1))) by lia.
                      pose proof (sxv_range (m_freed (get_meta_rec st g1))) as RF1.
                      step. if_cases K9; zify_cond K9; rewrite ?wz_unsigned in K9 by lia.
                      ---- assert (NF : m_freed (get_meta_rec st g1) <> 0) by (intros E; rewrite E in K9; apply K9; reflexivity).
                           replace (wz (usage st sc1)) with (wz u1).
                           2:{ unfold u1. rewrite K8. replace (m_freed (get_meta_rec st g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact NF). reflexivity. }
                           apply evt_evtF_allF. apply J20.
                      ---- apply (proj1 (sxv_zero (m_freed (get_meta_rec st g1)) ltac:(lia))) in K9.
                           step. rewrite ?(wz_unsigned (usage st sc1)) by lia.
                           replace (Z_to_bv 64 (usage st sc1 + 3)) with (wz u1).
                           2:{ unfold u1. rewrite K8, K9. reflexivity. }
                           apply evt_evtF_allF. apply J20.
              +++
                  unfold pw. cbn [oconc].
                  step. if_cases K7; zify_cond K7. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K7 by zg9. lia. }
                    clear K7.
                  step. rewrite ?(wz_unsigned (usage st sc1)) by lia.
                  replace (Z_to_bv 64 (usage st sc1 + 3)) with (wz u1) by reflexivity.
                  apply evt_evtF_allF. apply J20.
           **
              rewrite (CS false).
              2:{ replace (4 <=? sc) with true by (symmetry; apply Z.leb_le; lia). replace (sc <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
                  replace (sc =? 6) with false by (symmetry; apply Z.eqb_neq; lia). rewrite EV.
                  replace (usage st sc =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
              step. step. apply evt_evtF_allF. apply J4c. exact ACT.
Qed.
End COARSE.

(* the redefinition of mem_after_store in module RF_malloc_small of the build's link (W_Plain_P9a or W_Ubsan_P9a),
   here a Local override of StepF's tactic for evtF goals: the store keeps its equation `m' = write_to_mem m ...`,
   which p9_rfast_walk's post names. It acts on all text after it, so these walks go last. *)
Local Ltac StepF.mem_after_store ::=
  lazymatch goal with
  | |- evtF ?segs _ ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    let kz := eval vm_compute in (Z.of_nat kn) in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB; lit_of_nat_in HB;
          change (write_to_mem m (wa (A + Z.of_nat kn)) bs) with (write_to_mem m (wa (A + kz)) bs);
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + kz)) c') in HI;
              [ | exact I
                | change (wa (A + kz)) with (wa (A + Z.of_nat kn));
                  apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          change (wa (A + Z.of_nat kn)) with (wa (A + kz)) in H';
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + kz)%Z (cbytes c');
          footprint_after_store segs m (A + kz)%Z (cbytes c');
          let m' := fresh "m" in
          let E := fresh "EQ" m' in
          remember (write_to_mem m (wa (A + kz)) (cbytes c')) as m' eqn:E;
          clear HB; try rename H' into H
        end
    end
  end.

Lemma p9_mul_srliw27_sxv k : 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 (bv_unsigned (wz (sxv (2 ^ k))) * rDB32)))) 27) = rdbi k.
Proof using rDB32 rdbi K_rdbi_eq.
  ltac2:(PinC.pin_clear [@rDB32; @rdbi; @K_rdbi_eq]).
  intros Hk. rewrite K_rdbi_eq. rewrite (wz_unsigned (sxv (2 ^ k))) by apply sxv_range.
  rewrite unsigned_lit_wrap. change (bv_wrap 32 ((sxv (2 ^ k) * rDB32) mod 2 ^ 64)) with (((sxv (2 ^ k) * rDB32) mod 2^64) mod 2^32).
  rewrite (mod_mod_pow2 _ 32 64) by zg9. rewrite <- Z.mul_mod_idemp_l, sxv_mod32, Z.mul_mod_idemp_l by zg9.
  rewrite Z.shiftr_div_pow2 by zg9.
  pose proof (Z.mod_pos_bound (2 ^ k * rDB32) (2^32) ltac:(zg9)).
  apply swrap32_small. Z.div_mod_to_equations. nia.
Qed.

Definition p9_rfc_post (sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' nw gw s4v : word) (F :
  bvmap 5 word) (fc : bv 32)
   (m : word -> option byte) (G avail k : Z) (prev next memw : word) (freed mword : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 m3,
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock) a0 a1 a2 a3 a4
      a5 a6 a7
                  gw (wz k) s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 0x324)) fc None m3 (seg_rom segs)
    /\ m3 = write_to_mem m (wa (G + 24)) (le4 (wz (avail - 2 ^ k)))
    /\ munch [(G + 24, G + 28)]%Z m m3 /\ wmono segs m m3 /\ mem_inv segs m3
    /\ rw_cells segs m3 (bv_unsigned gw) [C8 prev; C8 next; C8 memw; C4 (wz (avail - 2 ^ k)); C4 (wz freed); C8 (wz
      mword)].

Lemma p9_rfast_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw gw
  prev next memw : word) F fc m
    (G avail k freed mword : Z),
  bv_unsigned gw = G ->
  rw_cells segs m (bv_unsigned gw) [C8 prev; C8 next; C8 memw; C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  mem_inv segs m -> (G + 40 <= img_lo \/ img_top <= G) ->
  0 < avail < 2^32 -> 0 <= freed < 2^32 -> 0 <= mword < 2^64 ->
  0 <= k < 32 -> lowbit avail = 2 ^ k ->
  evt segs (p9_rfc_post sp gp tp s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 ra' nw gw s4v F fc m G avail k
    prev next memw freed mword)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock) (wz (sxv avail))
        a1 a2 a3 a4 a5 a6 a7
               gw (Z_to_bv 64 d_228) s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x2c8)) fc None m
                 (seg_rom segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe s___malloc_context g___stack_chk_guard
  s___stack_chk_guard img_lo img_hi img_top ZCA ZOK ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock
  ZRG_s___malloc_context ZIMG rDB32 rdbi K_rDB32 K_rdbi_eq K_rdebruijn_read K_rdbi_range s_bss_p10150 ZRG_s_bss_p10150.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe;
  @s___malloc_context; @g___stack_chk_guard; @s___stack_chk_guard; @img_lo; @img_hi; @img_top; @ZCA; @ZOK;
  @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard; @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @rDB32;
  @rdbi; @K_rDB32; @K_rdbi_eq; @K_rdebruijn_read; @K_rdbi_range; @s_bss_p10150; @ZRG_s_bss_p10150]).
  intros until mword. intros HG MM MI GRES AV FRr MW HK LB. pose proof (proj1 (Z.eqb_eq _ _) K_rDB32) as EDB.
  pose proof (munch_refl [(G + 24, G + 28)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ gw) as GWR. change (bv_modulus 64) with (2^64) in GWR.
  assert (P2 : 0 < 2 ^ k <= avail).
  { destruct (lowbit_nonzero avail ltac:(lia)) as (k' & Hk' & E & L). rewrite LB in E.
    apply Z.pow_inj_r in E; [|zg9|lia|lia]. subst k'. split; [apply Z.pow_pos_nonneg; zg9| exact L]. }
  assert (P32 : 2 ^ k < 2 ^ 32) by (apply Z.pow_lt_mono_r; zg9).
  pose proof (sxv_range avail) as RA. pose proof (sxv_range (2 ^ k)) as RK.
  apply (evtF_evt segs allF). step. step. rewrite ?(p9_land_ones_bv (bv_swrap 32 (0 - bv_unsigned (wz (sxv avail))))).
    rewrite (Z.land_comm (bv_unsigned (wz (sxv avail)))). rewrite (negw_and_lowbit avail) by lia. rewrite LB.
  step. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?wz_unsigned in K0 by assumption. pose proof (proj1 (sxv_zero (2 ^ k) ltac:(lia)) K0). lia. }
  clear K0.
  step. step. step. rewrite ?(p9_land_ones_bv (bv_swrap 32 (0 - bv_unsigned (wz (sxv avail))))). rewrite (Z.land_comm
    (bv_unsigned (wz (sxv avail)))). rewrite (negw_and_lowbit avail) by lia. rewrite LB.
  step. step. rewrite <- EDB.
  step. rewrite ?(p9_land_ones_bv (_ * rDB32)), (p9_mul_srliw27_sxv k) by lia.
  pose proof (K_rdbi_range k) as DR.
  step. rewrite ?(unsigned_lit (rdbi k)) by lia.
  lazymatch goal with HI : mem_inv segs ?mc |- _ => pose proof (K_rdebruijn_read mc k HI ltac:(lia)) as DBR end.
  step. rewrite ?zxb_b8, ?b8_unsigned by lia. clear DBR.
  step. rewrite ?(wz_unsigned (sxv avail)), ?(wz_unsigned (sxv (2 ^ k))) by assumption.
  rewrite (swrap_word (sxv avail - sxv (2 ^ k))).
  step.
  lazymatch goal with H : rw_cells segs ?mc (bv_unsigned gw) ?cs |- evtF _ _ _ (MS _ _ _ _ _ ?mc' _) =>
    apply (rw_cells_congr segs mc (bv_unsigned gw) cs
             [C8 prev; C8 next; C8 memw; C4 (wz (avail - 2 ^ k)); C4 (wz freed); C8 (wz mword)]) in H;
    [| cbn [cells_bytes cbytes]; rewrite (le4_avail_sub avail (2 ^ k)) by lia; reflexivity | reflexivity | cbn; tauto ]
  end.
  step.
  apply evtF_done. unfold p9_rfc_post.
  do 4 eexists.
  lazymatch goal with E : ?mx = write_to_mem m _ _ |- _ => exists mx end.
  split; [reflexivity|].
  split. { lazymatch goal with E : ?mx = write_to_mem m _ _ |- _ => rewrite E end.
           f_equal; [unfold wa; f_equal; lia | cbn [cbytes]; apply le4_avail_sub; lia]. }
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. assumption.
Qed.

Lemma p9_rcore0_walk : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' nw
  : word) F fc (m : mem),
  evt segs (fun ms' => exists a1', ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64
    s___malloc_lock) (wz (sxv 0)) a1' a2 a3 a4 a5 a6 a7
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x300)) fc None m
                                        (seg_rom segs))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 nw (Z_to_bv 64 s___malloc_lock) (wz (sxv 0)) a1 a2
        a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (za + 0x2c8)) fc None m (seg_rom segs)).
Proof using segs za s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228 s___malloc_size_classes
  s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @s____errno_location; @s___malloc_lock; @s___mmap; @s___libc_p3; @s___lock;
  @d_228; @s___malloc_size_classes; @s___malloc_alloc_meta; @s___unlock; @s___munmap; @s_alloc_slot; @s_enframe; @ZCA;
  @ZOK]).
  intros.
  apply (evtF_evt segs allF). step. step. rewrite ?(p9_land_ones_bv (bv_swrap 32 (0 - bv_unsigned (wz (sxv 0))))).
    rewrite (Z.land_comm (bv_unsigned (wz (sxv 0)))). rewrite (negw_and_lowbit 0) by zg9. rewrite lowbit_0.
  step. if_cases KZ; zify_cond KZ. 2:{ exfalso. apply KZ. reflexivity. }
  apply evtF_done. eexists. reflexivity.
Qed.

End P9IM.
End P9IM_RC.
