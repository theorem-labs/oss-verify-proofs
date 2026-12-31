(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the walks of __unlock, get_meta, enframe and alloc_slot written once for the plain
   and UBSan builds, over each function's code facts (each build's addresses and kit definitions as section variables,
   each kit theorem that a walk uses as a section hypothesis with its statement, lemmas and definitions renamed with the
   prefix p9_, each walk ending in a continuation), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 24-33, 35-36,
   45-59, 61-141, 218-228: land_pow2_testbit, sllw1_word', rget_meta_tail, rget_meta_walk; the proof of runlock_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_enframe.v (lines 24-30, 40-52, 55-62,
   65-155, 157-160, 162-215, 217-223, 225-290, 311-450: renframe_tail_mem, lor_shl5, read_k, sok, renframe_tail_walk,
   renframe_off_mem, renframe_off_walk, swrap32_add_2p64, renframe_fold_walk, renframe_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 62-68, 73-79, 81-86,
   97-102, 104-110, 119-131, 133-134, 147-155, 161-170, 197-208, 211-221, 223-233, 283-288, 411-419, 421-429, 431-475,
   595-643, 698-705, 709-748, 762-781: the bodies of rsecw, rctx_head_cells; parts of the bodies of rmrep_ctx,
   rmrep_globals, rgroup_rep, rmrep_groups, rshadow_rep, rmrep_shadow, rregions_wf, rmrep; the statements of
   rregions_wf_restatics, rmrep_shadow_read, rsize_classes_read, rmrep_meta_chunk, rmrep_group_read, rarea_lr_lo,
   rarea_conc, rgroup_conc, rmrep_wr8, rmrep_set_active, rmrep_hdr_havoc, rmrep_transport_high, rwr_at_bytes_exist);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W3.v (lines 25-37, 42-48, 51-56,
   58-59, 61-76, 78-184, 189, 191-224, 226-237, 242-243, 246-250, 252-264, 266-288, 290-375, 377-458:
   lw_slli52_srli58_sc, mr, f, ai, act, mask, st4, st5, AV0, Hmem, Hgh, AI, FR32, MW, BNC, SC0, ravz_pre_walk,
   ravz_walk, SZ, rspan_loop_walk, ai_byte_land224, ai0, SC, AI0, MASKR, ract_prefix, ract_skip_walk, ract_next_walk,
   rspan_tail_walk, ract_span_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W11.v (lines 34-47, 49-57, 61,
   64-65, 67-96, 98-109, 113, 116-151, 153-172, 178-181, 183-191, 193-249, 254-256, 258-297: the statements of
   rsmall_cnt_read, rmed_cnt_read; UR, rcnt_regs, rhalve_big_walk, land2_half_parity, rhalve_even_loop,
   rhalve_even_walk, u, size, cnt0, rcnt0_range, rcount_walk, C0, cnt1, big, rcnt2_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W13.v (lines 27-30, 32-33, 37-40,
   42-152, 154-338: stride, B, P, N, UA, J, SCg, STR, SO, TK, rnenf_walk, lor_192, renfD_walk, rzero_loop_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W14.v (lines 24-29, 31-37, 39-64,
   70-71, 73, 75-86, 88, 91-92, 94-288: sx32_congr, unsigned_mod32_pred_sxv, unsigned_mod32_add_not,
   unsigned_mod32_swrap_add_not, land224_m32, AV, FR, CNT, ML, MST, REC, Hr, Hk, P0, P16, PEND, GNONE, NOGRP, OLD12,
   ACT, rtailW, rtail_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W2.v
   (lines 24-25, 27-55, 59-63, 65-123: rta_frame, ras_ret, G, MR, MSL, MASK, CLO, rfin_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v (lines 25, 28-29,
   37-48, 50-60, 62-68, 72-78: the bodies of rDB32, rclz_v4, rclz_pow; the statements of rdbi_range, rdebruijn_read,
   mul_srliw27, rclz_pow_eq);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 26-32, 74-116,
   118-204, 274-279, 281-286, 288-293, 295-300, 347-357, 359-367, 457-481: the body of rrepfoot; the statements of
   rmrep_transport_unowned, rmrep_put_meta_frame, rmrep_active_read, rmrep_usage_read, rmrep_bounces_read,
   rmrep_seq_read, rmeta_slot_bounds, rgroup_bounds, rmrep_ctx_frameW);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A3.v (lines 24-42, 64-79,
   82-97, 100-108, 110-117, 166-175: the statements of rmrep_set_bounce, rconc_meta_inj, rmrep_set_group_ai; adapted
   from the Ltacs rraw_store_finish0, rmeta_close2, rmchunk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_fp.v (lines 128-207, 267-294,
   296-306, 330-392: the statements of renframe_mrep, rmeta_chunk_facts, rregion_facts, rslot_facts);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B3.v (lines 25-44, 46-65: the
   statements of rmrep_set_usage, rmrep_set_seq);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A2.v (lines 385-403, 406-433:
   the statements of rmrep_put_group_new, rmrep_set_mmap_counter);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W18.v (lines 24-47, 49-64, 67-83,
   90-91, 93-99, 101-479: the statements of rmrep_set_free_head, rmrep_extW; rraw_store_finishF, FL, rfailW,
   rfailm1_walk, rfailm2_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_small.v (lines 273-282: the
   statement of mul_srliw27_sxv);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_A.v (lines 27-30: adapted from
   the Ltac rmeta_open); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W4.v (lines
   30, 32-73, 83-84, 86-88, 90-109, 111-129, 131-164, 174, 176, 178-214, 216-288, 299, 302-328, 330-371: AMS,
   ras_entry_walk, AVR, FRR, rt1_regs, rt1_fin_walk, rt1_deq_walk, rt1_next_walk, HA, FR0, rdeq_self_walk,
   rdeq_other_walk, rm_act_walk, rm_skip_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W12.v (lines 28-45, 48-61, 65-69,
   71-74, 77-196, 198-216: rag_entry_walk, rag_ret_walk, SZC, CR, SMALL, n', j, rstc_q_eq, rnest_call_walk,
   rnest_ret_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W15.v (lines 28,
   30-236: rseqW, rbounce_walk, rseq_walk, rmm_seq_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W16.v (lines 28, 30-34, 36-229,
   231-252: RQ, rmmc_post, rj2c_walk, rred_walk, rusage1_walk, rmmc_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W17.v (lines 24-36, 38-48, 56-59,
   62, 65-167: rmm_call_walk, rmm_ret_fail_walk, ND, NDA, XA, XA2, HC, rmm_ret_ok_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W19.v (lines 24-44: ras_ret0), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia on goals with no variable and no evar replaced by a boolean
   computation over their numerals (Local Ltac zg9). *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 18 comments are reworded. *)
(* The walks of __unlock, get_meta, enframe and alloc_slot over their code facts (the walk of
   __malloc_alloc_meta is in P9b.v, the walks of __libc_malloc_impl in P9c.v). Each build's Link files prove the build's
   lemmas about these functions from them. The malloc kit, below: the definitions and theorems about the allocator's
   memory that each build has in its own
   files (Plain/RMallocRep.v and others, PlainUT/RMallocRep.v and others), under the same names. *)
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocFacts_A MallocKit_A MallocKit_AB MallocKit_A2 MallocKit_A3 MallocKit_B MallocKit_B3 MallocModel_B F_malloc_bigw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Malloc_fp
  HeapRepresentationAndInvariant HeapAllocSlot_SlotW0 ASlot_W1 ASlot_I F_ntf_C ASlot_W11
  HeapAllocSlot_SlotW13AndSlotW12 ASlot_W14 HeapAllocSlot_SlotW16 ASlot_W18.
Import Malloc_fp HeapRepresentationAndInvariant.MallocNat HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0 ASlot_W1 ASlot_I HeapAllocSlot_SlotW0.ASlot_W2 HeapAllocSlot_SlotW0.ASlot_W3
  HeapAllocSlot_SlotW0.ASlot_W4 HeapAllocSlot_SlotW0.ASlot_W5 HeapAllocSlot_SlotW0.ASlot_W6
  HeapAllocSlot_SlotW0.ASlot_W7 HeapAllocSlot_SlotW0.ASlot_W8 F_ntf_C ASlot_W11
  HeapAllocSlot_SlotW13AndSlotW12.ASlot_W12 HeapAllocSlot_SlotW13AndSlotW12.ASlot_W13 ASlot_W14
  HeapAllocSlot_SlotW16.ASlot_W15 HeapAllocSlot_SlotW16.ASlot_W16 HeapAllocSlot_SlotW16.ASlot_W17 ASlot_W18.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymPlain.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymPlain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import P9h.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require Import HeapS __unlock_c.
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

(* __unlock: one walk for every lock word.  [p9_unlock_walkF] holds at any footprint [RNG] that holds the lock
   word; [p9_unlock_walk] is its plain form (at [allF], over [evt]), with the lock word's address [lk]. *)
Definition p9_unlock_items : list item :=
  [IW 0x00052583; IW 0x0005c463; IW 0x00008067; IW 0x80000637; IW 0xfff60613; IW 0x00052583; IW 0x00c586bb;
   IW 0x1605272f; IW 0x00b71663; IW 0x1ed527af; IW 0xfe079ae3; IW 0x0007071b; IW 0xfeb712e3; IW 0x80000637;
   IW 0x0016061b; IW 0xfcc586e3; IW 0x06200893; IW 0x08100593; IW 0x00100613; IW 0xfda00713; IW 0x00050693;
   IW 0x00000073; IW 0xfae518e3; IW 0x06200893; IW 0x00100593; IW 0x00100613; IW 0x00068513; IW 0x00000073;
   IW 0x00008067].

Section P9UNL.
Context {rc : runConstT}.
Variables (segs : list Segment) (za lk : Z).
Hypothesis ZCAu : code_at segs za (fill za p9_unlock_items).
Hypothesis ZOKu : items_okb za 0 p9_unlock_items = true.

Local Ltac MachineStepsAndNumberGoals.Step.step ::= pcnorm; sstep8_1 ZCAu ZOKu.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCAu ZOKu.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments p9_unlock_items : simpl never.

(* the lock word holds 0 (one thread): __unlock reads it once, finds it not negative and returns with a1 = 0; it
   stores nothing, so its one access is that read *)
Lemma p9_unlock_walkF (RNG : footprint) (K : machine_state -> Prop) :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m,
  rw_cells segs m (bv_unsigned a0) [C4 (Z_to_bv 64 0)] ->
  rng RNG (bv_unsigned a0) 4 ->
  K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
             t5 t6) F (ret_pc ra) fc None m (seg_rom segs)) ->
  evtF segs RNG K
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za ZCAu ZOKu.
  ltac2:(PinC.pin_clear [@segs; @za; @ZCAu; @ZOKu]).
  intros until m. intros LK RA HK.
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  step. rewrite sx32_wz by zg9. step. if_cases K0; zify_cond K0.
  { exfalso. rewrite wz_unsigned in K0 by zg9. lia. }
  step. apply evtF_done. exact HK.
Qed.

(* the plain form: at [allF], over [evt] *)
Lemma p9_unlock_walk (K : machine_state -> Prop) :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m,
  bv_unsigned a0 = lk ->
  rw_cells segs m (bv_unsigned a0) [C4 (wz 0)] ->
  K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc ra) fc None m (seg_rom segs)) ->
  evt segs K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za lk ZCAu ZOKu.
  ltac2:(PinC.pin_clear [@segs; @za; @lk; @ZCAu; @ZOKu]).
  intros until m. intros _ LK HK. apply (evtF_evt segs allF), p9_unlock_walkF; [exact LK | | exact HK].
  apply rng_allF; pose proof (rw_cells_bound segs _ _ _ LK) as B; cbn in B; lia.
Qed.
End P9UNL.

(* closing theorem: the contract runlock_c of Prog/__unlock_c.v, in each build from its code facts at
   HeapS.s___unlock; the lock word is HeapS.s___malloc_lock *)
Theorem p9_runlock_c {rc : runConstT} (segs : list Segment) (SY : HeapS.t) :
  code_at segs (HeapS.s___unlock SY) (fill (HeapS.s___unlock SY) p9_unlock_items) ->
  items_okb (HeapS.s___unlock SY) 0 p9_unlock_items = true ->
  runlock.runlock_c segs SY.
Proof.
  intros CA OK. unfold runlock.runlock_c, runlock.runlock_entry, runlock.RMLOCK. intros until m. intros HA LK.
  apply (p9_unlock_walk segs _ (HeapS.s___malloc_lock SY) CA OK); [exact HA | exact LK | reflexivity].
Qed.

(* get_meta: the walk over its code facts; the context and the size-class table as Section Variables *)
Definition p9_get_meta_items (s___malloc_context s___malloc_size_classes : Z) : list item :=
  [IW 0x00f57593; IW 0x00058463; IW 0x00000023; IW 0xffc54603; IW 0xffd54683; IW 0xffe55583; IW 0x00060e63;
   IW 0x00058463; IW 0x00000023; IW 0xff856583; IW 0x0105d613; IW 0x00061463; IW 0x00000023; IW 0x00459613;
   IW 0x40c50633; IW 0xff063503; IW 0x01053703; IW 0xff060613; IW 0x01f6f693; IW 0x00c70463; IW 0x00000023;
   IW 0x02053603; IW 0x01f67713; IW 0x00d77463; IW 0x00000023; IW 0x01852783; IW 0x00100713; IW 0x00d7173b;
   IW 0x00e7f7b3; IW 0x00078463; IW 0x00000023; IW 0x01c52783; IW 0x00e7f733; IW 0x00070463; IW 0x00000023;
   IW 0xfffff737; IA 15 s___malloc_context; IW 0x00e57733; IW 0x00073703;
   IL (load_word 3 15 15) s___malloc_context 12; IW 0x00f70463;
   IW 0x00000023; IW 0x03461713; IW 0x03a75713; IW 0x02f00793; IW 0x02e7ea63; IW 0x00171713;
   IA 15 s___malloc_size_classes; IL (addi_word 15 15) s___malloc_size_classes 4; IW 0x00e78733; IW 0x00075703;
   IW 0x02d707b3; IW 0x00f5f463; IW 0x00000023;
   IW 0x00168693; IW 0x02e686b3; IW 0x00d5f863; IW 0x0100006f; IW 0x03f00693; IW 0x00d70463; IW 0x00000023;
   IW 0x00c65613; IW 0x00060a63; IW 0x00861613; IW 0xfff60613; IW 0x00b67463; IW 0x00000023; IW 0x00008067].

Lemma p9_land_pow2_testbit a i : 0 <= a -> 0 <= i -> Z.land a (2 ^ i) = 0 <-> Z.testbit a i = false.
Proof.
  intros Ha Hi. split.
  - intros H. destruct (Z.testbit a i) eqn:E; [|reflexivity]. exfalso.
    assert (T : Z.testbit (Z.land a (2 ^ i)) i = true) by (rewrite Z.land_spec, E, Z.pow2_bits_true by lia; reflexivity).
    rewrite H, Z.bits_0 in T. discriminate.
  - intros H. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec n i) as [->|NE]; [rewrite H; reflexivity|].
    rewrite (Z.pow2_bits_false i n) by lia. apply andb_false_r.
Qed.

Lemma p9_sllw1_word i : 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 1 (i mod 32))) = wz (sxv (2 ^ i)).
Proof. intros Hi. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l. unfold wz, sxv.
  rewrite Z_to_bv_mod64. reflexivity. Qed.

Section P9GM.
Context {rc : runConstT}.
Variables (segs : list Segment) (za s___malloc_context s___malloc_size_classes : Z).
Hypothesis ZCAg : code_at segs za (fill za (p9_get_meta_items s___malloc_context s___malloc_size_classes)).
Hypothesis ZOKg : items_okb za 0 (p9_get_meta_items s___malloc_context s___malloc_size_classes) = true.

Local Ltac acc_hint ::= acc_allF.
Local Ltac MachineStepsAndNumberGoals.Step.step ::= pcnorm; sstep8_1 ZCAg ZOKg.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCAg ZOKg.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments p9_get_meta_items : simpl never.

Lemma p9_get_meta_tail (Kc : machine_state -> Prop) :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 gw : word) F fc m
   (off16 mword maplen : Z),
  0 <= off16 < 65536 -> 0 <= mword < 2^64 -> 0 <= maplen < 2^40 -> Z.shiftr mword 12 = maplen ->
  (maplen <> 0 -> off16 <= maplen * 256 - 1) ->
  (forall a2 a3 a4 a5 : word,
     Kc (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 gw (wz off16) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m (seg_rom segs))) ->
  evt segs Kc
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 gw (wz off16) (wz mword) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
             t5 t6) F (Z_to_bv 64 (za + 244)) fc None m (seg_rom segs)).
Proof using segs za s___malloc_context s___malloc_size_classes ZCAg ZOKg.
  ltac2:(PinC.pin_clear [@segs; @za; @s___malloc_context; @s___malloc_size_classes; @ZCAg; @ZOKg]).
  intros until maplen. intros O16 MW ML MW4 Hml HK.
  apply (evtF_evt segs allF).
  st1. rewrite MW4. st1. if_cases K0; zify_cond K0; rewrite ?wz_unsigned in K0 by lia.
  - st1. apply evtF_done. apply HK.
  - st1. st1. st1. if_cases K2; zify_cond K2.
    + st1. apply evtF_done. apply HK.
    + exfalso. rewrite Z.shiftl_mul_pow2 in K2 by zg9. change (2^8) with 256 in K2.
      change 18446744073709551615 with (Z.ones 64) in K2.
      rewrite Z.land_ones, wz_unsigned in K2 by zg9. rewrite Z.mod_small in K2 by lia. lia.
Qed.

Lemma p9_get_meta_walk (Kc : machine_state -> Prop) :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
   (P G B A : Z) (b3 off16 avail freed last_idx freeable sc maplen secret: Z) (prev next : word),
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
          (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za s___malloc_context s___malloc_size_classes ZCAg ZOKg.
  ltac2:(PinC.pin_clear [@segs; @za; @s___malloc_context; @s___malloc_size_classes; @ZCAg; @ZOKg]).
  intros until next. intros idx mword HP AL PLO PHI HB HA GLO GHI R4 R3 R2 RG MM RA RC RS B3 O16 AV FR SE LI FB SC ML
    Hidx Hav Hfr Hsc Hsc63 Hml HK.
  assert (MWR : 0 <= mword < 2^64) by (subst mword; lia).
  assert (IDX : 0 <= idx < 32). { subst idx. change 31 with (Z.ones 5). rewrite Z.land_ones by zg9. pose proof
    (Z.mod_pos_bound b3 (2^5)). lia. }
  apply (evtF_evt segs allF).
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  st1. st1. if_cases K; zify_cond K. 2:{ exfalso. change 15 with (2^4 - 1) in K. rewrite zb_land_mask in K by zg9. lia.
    }
  st1. st1. st1. st1. if_cases K2; zify_cond K2. 2:{ exfalso. lia. }
  st1. rewrite Z.shiftl_mul_pow2 by zg9. change (2^4) with 16.
  st1.
  assert (RG' : ov_read_bytes segs m (Z_to_bv 64 (P - off16 * 16 + -16)) 8 = Some (le8 (wz G))).
  { replace (P - off16 * 16 + -16) with B by lia. exact RG. }
  st1.
  set (gw := wz G) in *. assert (HG : bv_unsigned gw = G) by (subst gw; apply wz_unsigned; lia).
  rewrite <- HG in MM. clearbody gw.
  assert (GW : gw = wz G) by (rewrite <- HG; symmetry; apply Z_to_bv_bv_unsigned).
  st1. st1. st1. fold idx. st1. if_cases K3; zify_cond K3. 2:{ exfalso. rewrite wz_unsigned in K3 by lia. lia. }
  assert (MW1 : Z.land mword 31 = last_idx).
  { change 31 with (Z.ones 5). rewrite Z.land_ones by zg9. subst mword. change (2^5) with 32.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen) with (last_idx + (freeable + 2 * sc + 128 * maplen) * 32) by lia.
    rewrite Z.mod_add by zg9. apply Z.mod_small. lia. }
  st1. st1. rewrite MW1. st1. if_cases K4; zify_cond K4. 2:{ exfalso. lia. }
  st1. rewrite sx32_wz_sxv by lia. st1. st1.
  rewrite p9_sllw1_word by lia.
  assert (P2 : 0 <= 2 ^ idx < 2^32) by (split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
  pose proof (sxv_range avail) as SXA. pose proof (sxv_range (2 ^ idx)) as SXI.
  assert (LA : Z.land avail (2 ^ idx) = 0) by (apply (proj2 (p9_land_pow2_testbit avail idx ltac:(lia) ltac:(lia)));
    exact Hav).
  assert (LF : Z.land freed (2 ^ idx) = 0) by (apply (proj2 (p9_land_pow2_testbit freed idx ltac:(lia) ltac:(lia)));
    exact Hfr).
  st1. rewrite sxv_land, LA, (sxv_small 0) by lia. st1. if_cases K5; zify_cond K5. 2:{ exfalso. apply K5. reflexivity. }
  pose proof (sxv_range freed) as SXF.
  st1. rewrite sx32_wz_sxv by lia. st1. rewrite sxv_land, LF, (sxv_small 0) by lia. st1. if_cases K6; zify_cond K6. 2:{ exfalso. apply K6. reflexivity. }
  st1. st1. st1. rewrite land_pgmask by lia. rewrite HG, <- HA. st1. st1. st1.
  if_cases K7; zify_cond K7. 2:{ exfalso. rewrite ?wz_unsigned in K7 by lia. lia. }
  assert (MW2 : Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl mword 52))) 58 = sc).
  { rewrite unsigned_lit_wrap, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. subst mword.
    replace ((last_idx + 32 * freeable + 64 * sc + 4096 * maplen) * 2 ^ 52)
      with ((last_idx + 32 * freeable + 64 * sc) * 2^52 + maplen * 2^64) by lia.
    rewrite Z.mod_add by zg9. rewrite Z.mod_small by lia.
    replace ((last_idx + 32 * freeable + 64 * sc) * 2 ^ 52) with ((last_idx + 32 * freeable) * 2^52 + sc * 2^58) by lia.
    rewrite Z.div_add by zg9. rewrite Z.div_small by lia. lia. }
  st1. st1. rewrite ?p9_land_ones_bv, MW2. st1. st1. if_cases K8; zify_cond K8.
  - specialize (Hsc63 ltac:(rewrite ?wz_unsigned in K8 by lia; lia)).
    st1. st1. if_cases K9; zify_cond K9. 2:{ exfalso. rewrite ?wz_unsigned in K9 by lia. lia. }
    rewrite GW in HK |- *. apply evt_evtF_allF. eapply p9_get_meta_tail; eauto.
    subst mword. rewrite Z.shiftr_div_pow2 by zg9. change (2^12) with 4096.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen) with ((last_idx + 32 * freeable + 64 * sc) + maplen * 4096) by lia.
    rewrite Z.div_add, Z.div_small by zg9. lia.
  - specialize (RS ltac:(rewrite ?wz_unsigned in K8 by lia; lia)). specialize (Hsc ltac:(rewrite ?wz_unsigned in K8 by lia; lia)).
    st1. st1. st1. st1. rewrite (Z.shiftl_mul_pow2 sc 1) by lia. change (2^1) with 2.
    assert (RS' : ov_read_bytes segs m (Z_to_bv 64 (s___malloc_size_classes + sc * 2)) 2 = Some (le2 (wz (size_class
      sc)))).
    { replace (Z_to_bv 64 (s___malloc_size_classes + sc * 2)) with (wa (s___malloc_size_classes + 2 * sc)) by (unfold
      wa; f_equal; lia). exact RS. }
    clear RS. pose proof (size_class_range sc ltac:(lia)) as SZ. st1.
    try rewrite (Z.mod_small (size_class sc)) by lia. fold idx.
    st1. st1. if_cases K10; zify_cond K10. 2:{ exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K10 by nia. nia. }
    st1. st1. st1. if_cases K11; zify_cond K11. { exfalso. rewrite ?wz_unsigned, ?unsigned_lit in K11 by nia. nia. }
    st1. rewrite GW in HK |- *. apply evt_evtF_allF. eapply p9_get_meta_tail; eauto.
    subst mword. rewrite Z.shiftr_div_pow2 by zg9. change (2^12) with 4096.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen) with ((last_idx + 32 * freeable + 64 * sc) + maplen * 4096) by lia.
    rewrite Z.div_add, Z.div_small by zg9. lia.
Qed.
End P9GM.

(* enframe: the walk over its code facts; the size-class table as a Section Variable *)
Definition p9_enframe_items (s___malloc_size_classes : Z) : list item :=
  [IW 0x02053703; IW 0x00c75793; IW 0x00078e63; IW 0x01f77793; IW 0x00079a63; IW 0xfffff7b7; IW 0x00f77733;
   IW 0xff070713; IW 0x0200006f; IW 0x00575713; IA 15 s___malloc_size_classes; IW 0x07e77713;
   IL (addi_word 15 15) s___malloc_size_classes 8;
   IW 0x00e78733; IW 0x00075703; IW 0x00471713; IW 0x01053803; IW 0x02b707b3; IW 0x00f807b3; IW 0x00d7c883;
   IW 0x40c702b3; IW 0xffc28293; IW 0x01078793; IW 0x00088663; IW 0xffe7d683; IW 0x00168693; IW 0xffc7c383;
   IW 0x0042d313; IW 0x0ff6f893; IW 0x00038463; IW 0x00000023; IW 0x03137e63; IW 0x0052d693; IW 0x00d366b3;
   IW 0x0026d293; IW 0x00d2e6b3; IW 0x0046d293; IW 0x00d2e6b3; IW 0x00d8f6b3; IW 0x00d338b3; IW 0xfff34293;
   IW 0x411008bb; IW 0x0058f8b3; IW 0x00d888bb; IW 0x01137463; IW 0x00000023; IW 0x00078693; IW 0x02088063;
   IW 0xfe000813; IW 0x0048969b; IW 0x00d786b3; IW 0xff078ea3; IW 0xff179f23; IW 0xfe068e23; IW 0x01053803;
   IW 0x00e78733; IW 0x410687bb; IW 0x00d60633; IW 0xffc70513; IW 0xff078793; IW 0x0047d793; IW 0x40c5083b;
   IW 0xfeb68ea3; IW 0xfef69f23; IW 0x02080463; IW 0x40c505bb; IW 0x40b0063b; IW 0x00c50633; IW 0x00500513;
   IW 0x00060023; IW 0x00a5cc63; IW 0xfe070ba3; IW 0xfeb72c23; IW 0x0100006f; IW 0x00000513; IW 0x0080006f;
   IW 0x00058513; IW 0xffd6c583; IW 0x01f5f593; IW 0x00551513; IW 0x00b56533; IW 0xfea68ea3; IW 0x00068513;
   IW 0x00008067].

Definition p9_renframe_tail_mem (m : word -> option byte) (P E n k q : Z) : word -> option byte :=
  let m1 := write_to_mem m (wa (P - 3)) [b8 k] in
  let m2 := write_to_mem m1 (wa (P - 2)) (le2 (wz q)) in
  let r := E - P - n in
  let m3 := if r =? 0 then m2 else write_to_mem m2 (wa (E - r)) [b8 0] in
  let '(m4, r') := if 5 <=? r then (write_to_mem (write_to_mem m3 (wa (E - 5)) [b8 0]) (wa (E - 4)) (le4 (wz r)), 5)
                   else (m3, r) in
  write_to_mem m4 (wa (P - 3)) [b8 (Z.land k 31 + Z.shiftl r' 5)].

Definition p9_renframe_off_mem (m : word -> option byte) (P0 off : Z) : word -> option byte :=
  if off =? 0 then m
  else write_to_mem (write_to_mem (write_to_mem m (wa (P0 - 3)) [b8 224]) (wa (P0 - 2)) (le2 (wz off)))
                    (wa (P0 + 16 * off - 4)) [b8 0].

Lemma p9_lor_shl5 r k : 0 <= k < 32 -> 0 <= r -> Z.lor (r * 2 ^ 5) k = Z.land k 31 + Z.shiftl r 5.
Proof.
  intros Hk Hr.
  replace (Z.land k 31) with k
    by (change 31 with (Z.ones 5); rewrite Z.land_ones by zg9; symmetry; apply Z.mod_small; lia).
  rewrite Z.shiftl_mul_pow2 by zg9.
  assert (D : Z.land (r * 2 ^ 5) k = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 5).
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - replace (Z.testbit k i) with false; [apply andb_false_r|]. symmetry.
      destruct (Z.eq_dec k 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
      apply (Z.lt_le_trans _ 5); [|lia]. apply Z.log2_lt_pow2; lia. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- (Z.add_nocarry_lxor _ _ D). lia.
Qed.

Lemma p9_swrap32_add_2p64 d : -2^31 <= d < 2^31 -> bv_swrap 32 (18446744073709551616 + d) = d.
Proof.
  intros Hd. unfold bv_swrap, bv_wrap.
  change (bv_modulus 32) with 4294967296. change (bv_half_modulus 32) with 2147483648.
  replace (18446744073709551616 + d + 2147483648) with ((d + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

Section P9ENF.
Context {rc : runConstT}.
Variables (segs : list Segment) (za s___malloc_size_classes : Z).
Hypothesis ZCAe : code_at segs za (fill za (p9_enframe_items s___malloc_size_classes)).
Hypothesis ZOKe : items_okb za 0 (p9_enframe_items s___malloc_size_classes) = true.
(* the malloc kit's theorem rsize_classes_read (Plain/RMallocRep.v, PlainUT/RMallocRep.v) *)
Hypothesis K_rsize_classes_read : forall (m : word -> option byte) (sc : Z), mem_inv segs m -> 0 <= sc < 48 ->
  ov_read_bytes segs m (wa (s___malloc_size_classes + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).

Local Ltac acc_hint ::= acc_allF.
Local Ltac MachineStepsAndNumberGoals.Step.step ::= pcnorm; sstep8_1 ZCAe ZOKe.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCAe ZOKe.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments p9_enframe_items : simpl never.

(* the enframe walk's tactics, over the Section's segs. read_k: from the fact that byte k is at P - 3, the read of it at
   P + -3. sok: a store of len bytes at P - 3 + off, that is at addr, is allowed. *)
Local Ltac read_k := lazymatch goal with BKc : bytes_at segs ?mc (?P - 3) [b8 ?k] |- _ =>
      pose proof (bytes_at_read segs mc (P - 3) [b8 k] 0 1 BKc ltac:(zg9) ltac:(cbn; zg9)) as RK;
      cbv [take drop Z.to_nat] in RK; replace (P - 3 + 0) with (P + -3) in RK by lia;
      change (wa (P + -3)) with (Z_to_bv 64 (P + -3)) in RK end.
Local Ltac sok off len addr := lazymatch goal with W : wr_at segs ?mc (?P - 3) _ |- _ =>
    let H := fresh "SO" in
    pose proof (wr_at_store_ok segs mc _ _ off len W ltac:(zg9) ltac:(lia)) as H;
    replace (P - 3 + off) with addr in H by lia; change (wa addr) with (Z_to_bv 64 addr) in H end.
(* after a store: mem_inv and the byte facts carried to the new memory, which is named *)
Local Ltac p9e_sd :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?m ?a ?bs) _) =>
    let E := addr_expr a in
    lazymatch a with
    | wa _ => idtac
    | Z_to_bv 64 _ => change (write_to_mem m a bs) with (write_to_mem m (wa E) bs)
    end;
    lazymatch goal with HI : mem_inv segs m, HS : store_ok segs m ?a' _ = true |- _ =>
      apply (mem_inv_store segs m (wa E) bs) in HI;
      [| first [ constr_eq a' (Z_to_bv 64 E); exact HS
               | replace (wa E) with a' by (unfold wa; f_equal; lia); exact HS ] ] end;
    transport_chunks segs m E bs;
    repeat match goal with
    | H : store_ok segs m _ _ = true |- _ => clear H
    | H : ov_read_bytes segs m _ _ = Some _ |- _ => clear H
    end;
    let m' := fresh "m" in let Eq := fresh "EQ" m' in
    remember (write_to_mem m (wa E) bs) as m' eqn:Eq
  end.

Lemma p9_renframe_tail_walk (K : machine_state -> Prop) :
  forall (ra sp gp tp t0 t1 t2 s0 s1 gw a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p0w nw : word) F fc m
    (P0 P E B n k stride : Z),
  bv_unsigned p0w = P0 -> bv_unsigned nw = n -> E = P0 + stride - 4 ->
  mem_inv segs m ->
  wr_at segs m (P - 3) (E - P + 3) ->
  E + 1 <= 2^64 -> B + 16 <= P -> P0 <= P -> P + n <= E -> E - P - n < 2^31 -> P - B < 2^31 -> 16 <= P0 -> 0 <= B ->
  0 <= n -> 0 <= k < 32 -> 0 <= stride ->
  (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
     m' = p9_renframe_tail_mem m P E n k ((P - B - 16) / 16) -> mem_inv segs m' ->
     K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
              t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evt segs K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (Z_to_bv 64 P) (Z_to_bv 64 stride) p0w (wz B) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               t6) F (Z_to_bv 64 (za + 0xdc)) fc None m (seg_rom segs)).
Proof using segs za s___malloc_size_classes ZCAe ZOKe.
  ltac2:(PinC.pin_clear [@segs; @za; @s___malloc_size_classes; @ZCAe; @ZOKe]).
  intros until stride. intros HP0 HN HE MI WR ETOP BP P0P PNE EP PB P16 B0 N0 HK S0 HKc.
  pose proof (bv_unsigned_in_range _ p0w) as PWR. change (bv_modulus 64) with (2^64) in PWR.
  set (r := E - P - n).
  assert (K31 : Z.land k 31 = k) by (change 31 with (Z.ones 5); rewrite Z.land_ones by zg9; apply Z.mod_small; lia).
  apply (evtF_evt segs allF).
  step.
  step.
  rewrite ?(unsigned_lit P), ?(wz_unsigned B), ?(swrap32_small (P - B)) by lia.
  step. rewrite HN.
  step. rewrite HP0. replace (P0 + stride + -4) with E by lia.
  step. step. rewrite ?(unsigned_lit (P - B + -16)), ?Z.shiftr_div_pow2 by zg9.
  change (2 ^ 4) with 16. replace (P - B + -16) with (P - B - 16) by lia.
  step. rewrite ?(unsigned_lit E), ?(unsigned_lit (n + P)) by lia. rewrite ?(swrap32_small (E - (n + P))) by lia.
  replace (E - (n + P)) with r by lia.
  sok 0 1%nat (P + -3).
  step. rewrite (le1_wz k) by lia. p9e_sd.
  lazymatch goal with E2 : ?mc = write_to_mem ?mp (wa ?a) [b8 k] |- _ =>
    pose proof (bytes_at_write_same segs mp a [b8 k] ltac:(lia) ltac:(cbn; lia)) as BK; rewrite <- E2 in BK;
    replace a with (P - 3) in BK by lia end.
  sok 1 2%nat (P + -2).
  step. change (le2 (Z_to_bv 64 ((P - B - 16) / 16))) with (le2 (wz ((P - B - 16) / 16))). p9e_sd.
  step. if_cases KR; zify_cond KR; rewrite ?(unsigned_lit r) in KR by lia.
  -
    step. step.
    read_k. step. clear RK. rewrite ?zxb_b8, ?b8_unsigned by lia.
    step. rewrite ?(wz_unsigned k), ?b8_unsigned, ?K31 by lia. step. step.
    rewrite ?(unsigned_lit 0), ?(unsigned_lit k), ?b8_unsigned, ?K31 by lia.
    rewrite ?Z.lor_0_l.
    sok 0 1%nat (P + -3).
    step. change (le1 (Z_to_bv 64 k)) with (le1 (wz k)). rewrite (le1_wz k) by lia. p9e_sd.
    step. step.
    apply evtF_done. apply HKc; [|assumption].
    unfold p9_renframe_tail_mem. fold r. rewrite KR. change (0 =? 0) with true. change (5 <=? 0) with false.
    cbv beta iota zeta.
    rewrite K31. change (Z.shiftl 0 5) with 0. rewrite Z.add_0_r.
    repeat match goal with E : ?mx = write_to_mem _ _ _ |- _ => rewrite E end.
    repeat (f_equal; try (unfold wa; f_equal; lia)).
  -
    step. rewrite ?(unsigned_lit E), ?(unsigned_lit (n + P)) by lia. rewrite ?(swrap32_small (E - (n + P))) by lia.
    replace (E - (n + P)) with r by lia.
    step. rewrite ?(unsigned_lit r), ?(swrap32_small (0 - r)) by lia.
    step. replace (E + (0 - r)) with (E - r + 0) by lia.
    step.
    sok (n + 3) 1%nat (E - r).
    step. change (le1 (Z_to_bv 64 0)) with [b8 0]. p9e_sd.
    step. if_cases K5; zify_cond K5; rewrite ?signed_wz_small in K5 by lia.
    +
      step.
      read_k. step. clear RK. rewrite ?zxb_b8, ?b8_unsigned by lia.
      step. rewrite ?(wz_unsigned k), ?b8_unsigned, ?K31 by lia.
      step. rewrite ?(unsigned_lit r), ?Z.shiftl_mul_pow2 by zg9.
      step. rewrite ?(unsigned_lit (r * 2 ^ 5)), ?(unsigned_lit k) by lia. rewrite (p9_lor_shl5 r k) by lia.
      sok 0 1%nat (P + -3).
      step. rewrite (le1_wz (Z.land k 31 + Z.shiftl r 5)) by (rewrite K31, ?Z.shiftl_mul_pow2 by zg9; lia). p9e_sd.
      step. step.
      apply evtF_done. apply HKc; [|assumption].
      unfold p9_renframe_tail_mem. fold r.
      replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (5 <=? r) with false by (symmetry; apply Z.leb_gt; lia). cbv beta iota zeta.
      repeat match goal with E : ?mx = write_to_mem _ _ _ |- _ => rewrite E end.
      repeat (f_equal; try (unfold wa; f_equal; lia)).
    +
      sok (E - P - 2) 1%nat (P0 + stride + -9).
      step. change (le1 (Z_to_bv 64 0)) with [b8 0]. p9e_sd.
      sok (E - P - 1) 4%nat (P0 + stride + -8).
      step. change (le4 (Z_to_bv 64 r)) with (le4 (wz r)). p9e_sd.
      step.
      read_k. step. clear RK. rewrite ?zxb_b8, ?b8_unsigned by lia.
      step. rewrite ?(wz_unsigned k), ?b8_unsigned, ?K31 by lia.
      step. step. rewrite ?(unsigned_lit 5), ?(unsigned_lit k) by lia. change (5 ≪ 5) with (5 * 2 ^ 5).
      rewrite (p9_lor_shl5 5 k) by zg9.
      sok 0 1%nat (P + -3).
      step. rewrite (le1_wz (Z.land k 31 + Z.shiftl 5 5)) by (rewrite K31; change (Z.shiftl 5 5) with 160; lia). p9e_sd.
      step. step.
      apply evtF_done. apply HKc; [|assumption].
      unfold p9_renframe_tail_mem. fold r.
      replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (5 <=? r) with true by (symmetry; apply Z.leb_le; lia). cbv beta iota zeta.
      repeat match goal with E : ?mx = write_to_mem _ _ _ |- _ => rewrite E end.
      repeat (f_equal; try (unfold wa; f_equal; lia)).
Qed.

Lemma p9_renframe_off_walk (K : machine_state -> Prop) :
  forall (ra sp gp tp t0 t1 t2 s0 s1 gw a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p0w nw prev next : word) F fc m
    (P0 B stride n k off avail freed mword : Z),
  bv_unsigned p0w = P0 -> bv_unsigned nw = n ->
  mem_inv segs m ->
  rw_cells segs m (bv_unsigned gw) [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  wr_at segs m (P0 - 4) stride ->
  P0 + stride <= 2^64 -> (P0 + stride <= bv_unsigned gw \/ bv_unsigned gw + 40 <= P0 - 4) ->
  B + 16 <= P0 -> 0 <= B -> 0 <= n -> n + 4 <= stride -> stride - 4 - n < 2^31 -> P0 + 16 * off - B < 2^31 ->
  16 <= P0 -> 0 <= k < 32 -> 0 <= off -> 16 * off <= stride - 4 - n ->
  (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
     m' = p9_renframe_tail_mem (p9_renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k
            ((P0 + 16 * off - B - 16) / 16) -> mem_inv segs m' ->
     K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (P0 + 16 * off)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evt segs K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw a3 (Z_to_bv 64 stride) p0w (wz B) (Z_to_bv 64 off) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               t6) F (Z_to_bv 64 (za + 0xb8)) fc None m (seg_rom segs)).
Proof using segs za s___malloc_size_classes ZCAe ZOKe.
  ltac2:(PinC.pin_clear [@segs; @za; @s___malloc_size_classes; @ZCAe; @ZOKe]).
  intros until mword. intros HP HN MI MM WR PTOP SEPG BP B0 N0 NS SS PBS P16 HK OFF0 OFFS HKc.
  pose proof (bv_unsigned_in_range _ gw) as GWR. change (bv_modulus 64) with (2^64) in GWR.
  apply (evtF_evt segs allF).
  step. step. if_cases KO; zify_cond KO; rewrite ?(unsigned_lit off) in KO by lia.
  -
    subst off. unfold p9_renframe_off_mem in HKc. rewrite Z.eqb_refl in HKc.
    replace (P0 + 16 * 0) with P0 in HKc by lia.
    replace p0w with (Z_to_bv 64 P0) by (rewrite <- HP; apply Z_to_bv_bv_unsigned).
    apply evt_evtF_allF.
    eapply p9_renframe_tail_walk with (P0 := P0) (E := P0 + stride - 4); try eassumption; try lia.
    + apply unsigned_lit. lia.
    + eapply wr_at_sub; [exact WR | lia | lia].
  -
    step.
    step. rewrite ?(unsigned_lit off), ?Z.shiftl_mul_pow2, ?(swrap32_small (off * 2 ^ 4)) by zg9.
    step. rewrite HP.
    pose proof (wr_at_store_ok segs m _ _ 1 1 WR ltac:(zg9) ltac:(lia)) as SO1.
    replace (P0 - 4 + 1) with (bv_unsigned p0w + -3) in SO1 by lia.
    change (wa (bv_unsigned p0w + -3)) with (Z_to_bv 64 (bv_unsigned p0w + -3)) in SO1.
    step. rewrite le1_neg32. p9e_sd.
    lazymatch goal with W : wr_at segs ?mc (P0 - 4) _ |- _ =>
      pose proof (wr_at_store_ok segs mc _ _ 2 2 W ltac:(zg9) ltac:(lia)) as SO2;
      replace (P0 - 4 + 2) with (bv_unsigned p0w + -2) in SO2 by lia;
      change (wa (bv_unsigned p0w + -2)) with (Z_to_bv 64 (bv_unsigned p0w + -2)) in SO2 end.
    step. change (le2 (Z_to_bv 64 off)) with (le2 (wz off)). p9e_sd.
    lazymatch goal with W : wr_at segs ?mc (P0 - 4) _ |- _ =>
      pose proof (wr_at_store_ok segs mc _ _ (16 * off) 1 W ltac:(lia) ltac:(lia)) as SO3;
      replace (P0 - 4 + 16 * off) with (P0 + off * 16 + -4) in SO3 by lia;
      change (wa (P0 + off * 16 + -4)) with (Z_to_bv 64 (P0 + off * 16 + -4)) in SO3 end.
    step. change (le1 (Z_to_bv 64 0)) with [b8 0]. p9e_sd.
    step.
    replace (P0 + off * 2 ^ 4) with (P0 + 16 * off) by lia.
    unfold p9_renframe_off_mem in HKc. replace (off =? 0) with false in HKc by (symmetry; apply Z.eqb_neq; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      replace (write_to_mem (write_to_mem (write_to_mem m (wa (P0 - 3)) [b8 224]) (wa (P0 - 2)) (le2 (wz off)))
                 (wa (P0 + 16 * off - 4)) [b8 0])
        with mc in HKc end.
    2:{ repeat match goal with E : ?mx = write_to_mem _ _ _ |- _ => rewrite E end.
        repeat (f_equal; try (unfold wa; f_equal; lia)). }
    apply evt_evtF_allF.
    eapply p9_renframe_tail_walk with (P0 := P0) (E := P0 + stride - 4); try eassumption; try lia.
    eapply wr_at_sub; [exact WR | lia | lia].
Qed.

Lemma p9_renframe_fold_walk (K : machine_state -> Prop) :
  forall (ra sp gp tp t2 s0 s1 gw a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 p0w nw prev next : word) F fc m
    (P0 B stride n k off0 avail freed mword T0 : Z),
  let slack := (stride - 4 - n) / 16 in
  let off := fold_off off0 slack in
  bv_unsigned p0w = P0 -> bv_unsigned nw = n -> T0 = stride - 4 - n ->
  mem_inv segs m ->
  rw_cells segs m (bv_unsigned gw) [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  wr_at segs m (P0 - 4) stride ->
  P0 + stride <= 2^64 -> (P0 + stride <= bv_unsigned gw \/ bv_unsigned gw + 40 <= P0 - 4) ->
  B + 16 <= P0 -> 0 <= B -> 0 <= n -> n + 4 <= stride -> stride - 4 - n < 2^31 ->
  (forall off', 0 <= off' -> 16 * off' + n + 4 <= stride -> P0 + 16 * off' - B < 2^31) -> 16 <= P0 -> 0 <= k < 32 ->
  0 <= off0 < 256 ->
  (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
     m' = p9_renframe_tail_mem (p9_renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k
            ((P0 + 16 * off - B - 16) / 16) -> mem_inv segs m' ->
     K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (P0 + 16 * off)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evt segs K
      (MS (mkR ra sp gp tp (Z_to_bv 64 T0) (Z_to_bv 64 slack) t2 s0 s1
               gw (wz k) nw a3 (Z_to_bv 64 stride) p0w (wz B) (Z_to_bv 64 off0) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               t6) F (Z_to_bv 64 (za + 0x7c)) fc None m (seg_rom segs)).
Proof using segs za s___malloc_size_classes ZCAe ZOKe.
  ltac2:(PinC.pin_clear [@segs; @za; @s___malloc_size_classes; @ZCAe; @ZOKe]).
  intros until T0. intros slack off HP HN HT0 MI MM WR PTOP SEPG BP B0 N0 NS SS PBS P16 HK OF HKc.
  assert (SL : 0 <= slack <= stride) by (subst slack; Z.div_mod_to_equations; lia).
  pose proof (fold_off_le_slack off0 slack OF ltac:(lia)) as FO. fold off in FO.
  assert (S16 : 16 * slack <= stride - 4 - n) by (subst slack; Z.div_mod_to_equations; lia).
  apply (evtF_evt segs allF).
  step. if_cases K1; zify_cond K1; rewrite ?(unsigned_lit slack), ?(unsigned_lit off0) in K1 by lia.
  -
    assert (EO : off = off0)
      by (subst off; rewrite fold_off_eq; replace (slack <? off0) with false by (symmetry; apply Z.ltb_ge; lia);
          reflexivity).
    rewrite EO in HKc. apply evt_evtF_allF.
    eapply p9_renframe_off_walk; try eassumption; try lia; try (apply PBS; lia).
  -
    step. rewrite ?(unsigned_lit T0), HT0 by lia.
    replace ((stride - 4 - n) ≫ 5) with (slack ≫ 1)
      by (subst slack; rewrite <- (Z.shiftr_div_pow2 _ 4), Z.shiftr_shiftr by zg9; reflexivity).
    pose proof (Z_shiftr_range slack 1 ltac:(lia) ltac:(zg9)) as R1.
    step. rewrite ?(unsigned_lit (slack ≫ 1)), ?(unsigned_lit slack) by lia.
    set (m1 := Z.lor slack (slack ≫ 1)).
    pose proof (Z_lor_range slack (slack ≫ 1) ltac:(lia) R1) as RM1. fold m1 in RM1.
    step. rewrite ?(unsigned_lit m1) by lia. pose proof (Z_shiftr_range m1 2 RM1 ltac:(zg9)) as R2.
    step. rewrite ?(unsigned_lit m1), ?(unsigned_lit (m1 ≫ 2)) by lia. rewrite (Z.lor_comm (m1 ≫ 2) m1).
    set (m2 := Z.lor m1 (m1 ≫ 2)). pose proof (Z_lor_range m1 (m1 ≫ 2) RM1 R2) as RM2. fold m2 in RM2.
    step. rewrite ?(unsigned_lit m2) by lia. pose proof (Z_shiftr_range m2 4 RM2 ltac:(zg9)) as R3.
    step. rewrite ?(unsigned_lit m2), ?(unsigned_lit (m2 ≫ 4)) by lia. rewrite (Z.lor_comm (m2 ≫ 4) m2).
    set (m3 := Z.lor m2 (m2 ≫ 4)). pose proof (Z_lor_range m2 (m2 ≫ 4) RM2 R3) as RM3. fold m3 in RM3.
    assert (SM : m3 = smear slack) by reflexivity.
    step. rewrite ?(unsigned_lit off0), ?(unsigned_lit m3) by lia.
    set (x := Z.land off0 m3).
    assert (RX : 0 <= x <= off0) by (subst x; split; [apply Z.land_nonneg; lia | apply land_le_l; lia]).
    step. rewrite ?v_sltu_b2z, ?(unsigned_lit slack), ?(unsigned_lit x) by lia.
    step. rewrite ?(unsigned_lit slack) by lia.
    destruct (Z.ltb_spec slack x) as [LT|GE]; cbn [Z.b2z].
    + pose proof (fold_assert_ok off0 slack OF ltac:(lia) ltac:(rewrite <- SM; exact LT)) as FA.
      rewrite <- SM in FA. fold x in FA.
      step. step. rewrite (zb_lxor_ones slack) by lia. rewrite ?(unsigned_lit (18446744073709551615 - slack)) by lia.
      change 18446744073709551615 with (Z.ones 64) at 1. rewrite (Z.land_comm (Z.ones 64)), Z.land_ones by zg9.
      rewrite (Z.mod_small (18446744073709551615 - slack)) by lia.
      step. rewrite ?(unsigned_lit (18446744073709551615 - slack)), ?(unsigned_lit x) by lia.
      replace (18446744073709551615 - slack + x) with (18446744073709551616 + (x - (slack + 1))) by lia.
      rewrite p9_swrap32_add_2p64 by lia.
      step.
      if_cases K2; zify_cond K2; rewrite ?(unsigned_lit slack), ?(unsigned_lit (x - (slack + 1))) in K2 by lia;
        [|exfalso; lia].
      assert (EO : off = x - (slack + 1)).
      { subst off. rewrite fold_off_eq. replace (slack <? off0) with true by (symmetry; apply Z.ltb_lt; lia). cbv zeta.
        rewrite <- SM. fold x. replace (slack <? x) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
      rewrite EO in HKc. apply evt_evtF_allF.
      eapply p9_renframe_off_walk; try eassumption; try lia; try (apply PBS; lia).
    + step. step. change (Z.land 0 _) with 0.
      step. rewrite ?(unsigned_lit x), Z.add_0_l, ?(swrap32_small x) by lia.
      step. if_cases K2; zify_cond K2; rewrite ?(unsigned_lit slack), ?(unsigned_lit x) in K2 by lia; [|exfalso; lia].
      assert (EO : off = x).
      { subst off. rewrite fold_off_eq. replace (slack <? off0) with true by (symmetry; apply Z.ltb_lt; lia). cbv zeta.
        rewrite <- SM. fold x. replace (slack <? x) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      rewrite EO in HKc. apply evt_evtF_allF.
      eapply p9_renframe_off_walk; try eassumption; try lia; try (apply PBS; lia).
Qed.

Lemma p9_renframe_walk (K : machine_state -> Prop) :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 gw nw prev next : word)
    F fc m (B stride n k ctr avail freed last_idx freeable sc maplen vb3 v16 : Z),
  let mword := last_idx + 32 * freeable + 64 * sc + 4096 * maplen in
  let P0 := B + 16 + stride * k in
  let slack := (stride - 4 - n) / 16 in
  let off0 := (if vb3 =? 0 then Z.land ctr 255 else Z.land (v16 + 1) 255) in
  let off := fold_off off0 slack in
  bv_unsigned nw = n ->
  stride = (if (last_idx =? 0) && negb (maplen =? 0) then maplen * 4096 - 16 else 16 * size_class sc) ->
  ((last_idx =? 0) && negb (maplen =? 0) = false -> sc < 48) ->
  mem_inv segs m ->
  rw_cells segs m (bv_unsigned gw) [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  wr_at segs m (P0 - 4) stride ->
  ov_read_bytes segs m (wa (P0 - 3)) 1 = Some [b8 vb3] ->
  ov_read_bytes segs m (wa (P0 - 2)) 2 = Some (le2 (wz v16)) ->
  ov_read_bytes segs m (wa (P0 - 4)) 1 = Some [b8 0] ->
  P0 + stride <= 2^64 -> (P0 + stride <= bv_unsigned gw \/ bv_unsigned gw + 40 <= P0 - 4) ->
  0 <= B -> 0 <= n -> n + 4 <= stride -> stride - 4 - n < 2^31 ->
  (forall off', 0 <= off' -> 16 * off' + n + 4 <= stride -> P0 + 16 * off' - B < 2^31) -> 0 <= k < 32 ->
  0 <= ctr < 2^32 -> 0 <= last_idx < 32 -> 0 <= freeable < 2 -> 0 <= sc < 64 -> 0 <= maplen < 2^40 ->
  0 <= vb3 < 256 -> 0 <= v16 < 65536 ->
  (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
     m' = p9_renframe_tail_mem (p9_renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k
            ((P0 + 16 * off - B - 16) / 16) -> mem_inv segs m' ->
     K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (P0 + 16 * off)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evt segs K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (wz (sxv ctr)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za s___malloc_size_classes ZCAe ZOKe K_rsize_classes_read.
  ltac2:(PinC.pin_clear [@segs; @za; @s___malloc_size_classes; @ZCAe; @ZOKe; @K_rsize_classes_read]).
  intros until v16.
  intros mword P0 slack off0 off HN HS SC48 MI MM WR R3 R2 R4 PTOP SEPG B0 N0 NS SS PBS HK CT LI FB SC ML VB V16
    HKc.
  pose proof (bv_unsigned_in_range _ gw) as GWR. change (bv_modulus 64) with (2^64) in GWR.
  assert (MWR : 0 <= mword < 2^64) by (subst mword; lia).
  assert (MW1 : Z.land mword 31 = last_idx).
  { change 31 with (Z.ones 5). rewrite Z.land_ones by zg9. subst mword. change (2^5) with 32.
    replace (last_idx + 32 * freeable + 64 * sc + 4096 * maplen)
      with (last_idx + (freeable + 2 * sc + 128 * maplen) * 32) by lia.
    rewrite Z.mod_add by zg9. apply Z.mod_small. lia. }
  assert (MW5 : Z.land (Z.shiftr mword 5) 126 = 2 * sc) by (subst mword; apply mword_sc; lia).
  assert (MW12 : Z.land mword 18446744073709547520 = 4096 * maplen).
  { rewrite p9_land_m4096 by lia. subst mword. Z.div_mod_to_equations. lia. }
  assert (MZ : Z.shiftr mword 12 = maplen).
  { rewrite Z.shiftr_div_pow2 by lia. subst mword. change (2^12) with 4096. Z.div_mod_to_equations. lia. }
  assert (L255 : Z.land (sxv ctr) 255 = Z.land ctr 255).
  { change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
    rewrite <- (mod_mod_pow2 (sxv ctr) 8 32), sxv_mod32, (mod_mod_pow2 ctr 8 32) by lia. reflexivity. }
  assert (OF0 : 0 <= off0 < 256).
  { subst off0. destruct (vb3 =? 0); (split; [apply Z.land_nonneg; lia|]);
      change 255 with (Z.ones 8); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia. }
  assert (SK0 : 0 <= stride * k) by (apply Z.mul_nonneg_nonneg; lia).
  assert (ST16 : 16 <= stride /\ B + 16 <= P0).
  { split; [| subst P0; lia]. rewrite HS. destruct ((last_idx =? 0) && negb (maplen =? 0)) eqn:E.
    - apply andb_prop in E. destruct E as [_ E2]. destruct (Z.eqb_spec maplen 0); [discriminate|]. lia.
    - pose proof (size_class_range sc ltac:(specialize (SC48 eq_refl); lia)). lia. }
  destruct ST16 as [ST16 BP0].
  apply (evtF_evt segs allF).
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  step. step. rewrite ?(wz_unsigned mword), MZ by lia.
  assert (JOIN : forall a5',
    evtF segs allF K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (wz (sxv ctr)) (Z_to_bv 64 stride) a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x40)) fc None m (seg_rom segs))).
  { intros a5'.
    pose proof (sxv_range ctr) as RC.
    assert (Eoff0 : off0 = (if vb3 =? 0 then Z.land ctr 255 else Z.land (v16 + 1) 255)) by reflexivity.
    assert (EP0 : P0 = B + 16 + stride * k) by reflexivity.
    assert (Eoff : off = fold_off off0 slack) by reflexivity.
    assert (Esl : slack = (stride - 4 - n) / 16) by reflexivity.
    clearbody off slack off0 P0 mword. clear MW1 MW5 MW12 MZ HS SC48.
    step. step. step. rewrite ?(wz_unsigned k), ?(wz_unsigned B), ?(unsigned_lit stride) by lia.
    replace (wa (P0 - 3)) with (Z_to_bv 64 (B + stride * k + 13)) in R3 by (unfold wa; f_equal; lia).
    lazymatch type of R2 with ?T => change T with (frozen T) in R2 end.
    lazymatch type of R4 with ?T => change T with (frozen T) in R4 end.
    step. rewrite ?zxb_b8, ?b8_unsigned by lia. clear R3.
    step. rewrite HN. step. step. replace (B + stride * k + 16) with P0 by lia.
    set (p0w := Z_to_bv 64 P0). assert (HP0 : bv_unsigned p0w = P0) by (subst p0w; apply unsigned_lit; lia).
    clearbody p0w.
    replace (wa (P0 - 2)) with (Z_to_bv 64 (bv_unsigned p0w + -2)) in R2 by (unfold wa; f_equal; lia).
    replace (wa (P0 - 4)) with (Z_to_bv 64 (bv_unsigned p0w + -4)) in R4 by (unfold wa; f_equal; lia).
    step. if_cases KB; zify_cond KB; rewrite ?(wz_unsigned vb3), ?(unsigned_lit vb3) in KB by lia.
    -
      clear R2. unfold frozen in R4. step. rewrite ?zxb_b8, ?b8_unsigned by zg9. clear R4.
      step. rewrite ?(unsigned_lit (stride + - n + -4)), ?Z.shiftr_div_pow2 by zg9. change (2 ^ 4) with 16.
      replace ((stride + - n + -4) / 16) with ((stride - 4 - n) / 16) by (f_equal; lia).
      step. rewrite ?(wz_unsigned (sxv ctr)), ?L255 by lia.
      step. if_cases K4; zify_cond K4. 2:{ exfalso. rewrite ?(wz_unsigned 0), ?(unsigned_lit 0) in K4 by lia. lia. }
      replace (Z.land ctr 255) with off0 by (rewrite Eoff0, KB; reflexivity).
      rewrite Eoff, Esl in HKc. apply evt_evtF_allF. eapply p9_renframe_fold_walk.
      all: lazymatch goal with
           | |- rw_cells _ _ _ [_; _; _; _; _; _] => exact MM
           | |- mem_inv _ _ => exact MI
           | |- wr_at _ _ _ _ => exact WR
           | |- _ => idtac end.
      all: first [exact HKc | lia | exact PBS].
    -
      unfold frozen in R2.
      step. rewrite ?zx16_wz by lia. clear R2. step. rewrite ?(wz_unsigned v16) by lia.
      unfold frozen in R4. step. rewrite ?zxb_b8, ?b8_unsigned by zg9. clear R4.
      step. rewrite ?(unsigned_lit (stride + - n + -4)), ?Z.shiftr_div_pow2 by zg9. change (2 ^ 4) with 16.
      replace ((stride + - n + -4) / 16) with ((stride - 4 - n) / 16) by (f_equal; lia).
      step. rewrite ?(unsigned_lit (v16 + 1)) by lia.
      step. if_cases K4; zify_cond K4. 2:{ exfalso. rewrite ?(wz_unsigned 0), ?(unsigned_lit 0) in K4 by lia. lia. }
      replace (Z.land (v16 + 1) 255) with off0
        by (rewrite Eoff0; replace (vb3 =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
      rewrite Eoff, Esl in HKc. apply evt_evtF_allF. eapply p9_renframe_fold_walk.
      all: lazymatch goal with
           | |- rw_cells _ _ _ [_; _; _; _; _; _] => exact MM
           | |- mem_inv _ _ => exact MI
           | |- wr_at _ _ _ _ => exact WR
           | |- _ => idtac end.
      all: first [exact HKc | lia | exact PBS]. }
  assert (JOIN2 : forall a5', stride = 16 * size_class sc -> sc < 48 ->
    evtF segs allF K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (wz (sxv ctr)) (wz mword) a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x24)) fc None m (seg_rom segs))).
  { intros a5' HS16 SC'.
    lazymatch type of R2 with ?T => change T with (frozen T) in R2 end.
    lazymatch type of R3 with ?T => change T with (frozen T) in R3 end.
    lazymatch type of R4 with ?T => change T with (frozen T) in R4 end.
    pose proof (Z_shiftr_range mword 5 MWR ltac:(lia)) as R5.
    pose proof (size_class_range sc ltac:(lia)) as SZ.
    step. rewrite ?(wz_unsigned mword) by lia. step. step. rewrite ?(unsigned_lit (mword ≫ 5)), MW5 by lia.
    step. step. rewrite ?(unsigned_lit (2 * sc)) by lia.
    pose proof (K_rsize_classes_read m sc MI ltac:(lia)) as RS.
    step. rewrite ?zx16_wz by lia.
    step. rewrite ?(wz_unsigned (size_class sc)), ?Z.shiftl_mul_pow2 by lia.
    replace (size_class sc * 2 ^ 4) with stride by lia.
    apply JOIN. }
  step. if_cases KM; zify_cond KM; rewrite ?(unsigned_lit maplen) in KM by lia.
  -
    apply JOIN2; [| apply SC48]; rewrite ?HS; replace (maplen =? 0) with true by (symmetry; apply Z.eqb_eq; lia);
      rewrite ?andb_false_r; cbn [negb andb]; try reflexivity.
    all: destruct (last_idx =? 0); reflexivity.
  -
    step. rewrite ?(wz_unsigned mword), MW1 by lia.
    step. if_cases KL; zify_cond KL; rewrite ?(unsigned_lit last_idx) in KL by lia.
    +
      apply JOIN2; [| apply SC48]; rewrite ?HS;
        replace (last_idx =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity.
    +
      step. step. rewrite ?(wz_unsigned mword) by lia. rewrite MW12.
      step. replace (4096 * maplen + -16) with stride.
      2:{ rewrite HS. replace (last_idx =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
          replace (maplen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn. lia. }
      step. apply JOIN.
Qed.
End P9ENF.

Definition alloc_slot_items (g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta
    d_520 s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local : Z) : list item :=
  [IW 0xf7010113; IW 0x08113423; IW 0x08813023; IW 0x06913c23; IW 0x07213823; IW 0x07313423; IW 0x07413023;
   IW 0x05513c23; IW 0x05613823; IW 0x05713423; IW 0x05813023; IW 0x03913c23; IW 0x00058913; IW 0x00050413;
   IA 10 g___stack_chk_guard; IL (load_word 3 20 10) g___stack_chk_guard 4; IW 0x000a3503; IW 0x00341b93;
   IA 11 s___malloc_lock; IL (addi_word 22 11) s___malloc_lock 4; IW 0x02a13823; IW 0x017b0bb3; IW 0x058bb603;
   IW 0x058b8a93; IW 0x18060063;
   IW 0x01862583; IW 0x00058663; IW 0x00060513; IW 0x1300006f; IW 0x01c62583; IW 0x00863503; IW 0x00058663;
   IW 0x00aab023; IW 0x0440006f; IW 0x02c50463; IW 0x00063583; IW 0x00a5b423; IW 0x00063503; IW 0x00863583;
   IW 0x00a5b023; IW 0x000ab503; IW 0x00c51a63; IW 0x00863503; IW 0x0080006f; IW 0x00000513; IW 0x00aab023;
   IW 0x00063023; IW 0x00063423; IW 0x000ab503; IW 0x10050e63; IW 0x01c52683; IW 0x02053583; IW 0x0205f613;
   IW 0x00200713; IW 0x00060e63; IW 0x00b715bb; IW 0xfff5859b; IW 0x00b69863; IW 0x00853503; IW 0x00aab023;
   IW 0x01c52683; IW 0x01053583; IW 0x0085c603; IW 0x00c7173b; IW 0xfff7071b; IW 0x00d776b3; IW 0x00069a63;
   IW 0x00853683; IW 0x3ca68263; IW 0x00dab023; IW 0x00068513; IW 0x01852583; IW 0x00058463; IW 0x00000023;
   IW 0x01053583; IW 0x0085c583; IW 0x00200613; IW 0x00b615bb; IW 0x01c50613; IW 0x40b006bb; IW 0x00062703;
   IW 0x00d777b3; IW 0x1606282f; IW 0x00e81663; IW 0x1ef628af; IW 0xfe089ae3; IW 0x0008081b; IW 0xfee812e3;
   IW 0xfff5859b; IW 0x00b775b3; IW 0x00b52c23; IW 0x00059463; IW 0x00000023; IW 0x02052603; IW 0x03461613;
   IW 0x03a65613; IW 0xff960613; IW 0x01f00693; IW 0x00c6ec63; IW 0x00cb0633; IW 0x37864683; IW 0x00068663;
   IW 0xfff68693; IW 0x36d60c23; IW 0x40b0063b; IW 0x00c5f633; IW 0x40c586bb; IW 0x00d52c23; IW 0x02060863;
   IW 0x40b0053b; IW 0x00a5f533; IW 0x077cb5b7; IW 0x53158593; IW 0x02b50533; IA 11 d_456; IW 0x01b5551b;
   IL (addi_word 11 11) d_456 8; IW 0x00a58533; IW 0x00054503; IW 0x6840006f; IW 0x00141993;
   IA 10 s___malloc_size_classes; IL (addi_word 25 10) s___malloc_size_classes 4; IW 0x013c8533; IW 0x00055c03;
   IJ 1 s___malloc_alloc_meta; IW 0x00050493;
   IW 0xfff00513; IW 0x66048063; IW 0x1d8bb503; IA 11 d_520; IL (load_word 3 11 11) d_520 4; IW 0x00800613;
   IW 0x004c1c13; IW 0x02864a63; IW 0x00898633; IA 13 s_small_cnt_tab; IL (addi_word 13 13) s_small_cnt_tab 4;
   IW 0x00c68633;
   IW 0x00064983; IW 0x00299693; IW 0x06d57863; IW 0x00164983; IW 0x00299693; IW 0x06d57263; IW 0x00264983;
   IW 0x05c0006f; IW 0x00347613; IA 13 s_med_cnt_tab; IL (addi_word 13 13) s_med_cnt_tab 4; IW 0x00c68633;
   IW 0x00064683;
   IW 0x0016f613; IW 0x02061063; IW 0x0026961b; IW 0x02c57063; IW 0x0016d61b; IW 0x0026f713; IW 0x00060693;
   IW 0xfe0706e3; IW 0x0100006f; IW 0x00068613; IW 0x0080006f; IW 0x00068613; IW 0x00060993; IW 0x02cc0633;
   IW 0x01465693; IW 0x0019d61b; IW 0xfe0698e3; IW 0x010c0613; IW 0x00100713; IW 0x0015d693; IW 0x00e99863;
   IW 0x00c6b733; IW 0x00200793; IW 0x40e789bb; IW 0x033c0733; IW 0x01070793; IW 0x04f6f463; IW 0xff94079b;
   IW 0x01f00693; IW 0x0cf6ec63; IW 0x00fb07b3; IW 0x3787c883; IW 0x3587c283; IW 0x0648b693; IW 0x0016c693;
   IW 0x28028863; IW 0x398b4803; IW 0x405802b3; IW 0x00900313; IW 0x28534263; IW 0x06300813; IW 0x2708e863;
   IW 0x09600893; IW 0x26c0006f; IW 0x00c70593; IW 0x09d00513; IW 0x00475713; IW 0x0aa5ec63; IW 0x00170513;
   IW 0x077cb637; IW 0x0025569b; IW 0x00a6e6b3; IW 0x0015551b; IW 0x00a6e6b3; IW 0x0026d69b; IW 0x00a6e533;
   IW 0x00455693; IW 0x00a6e533; IW 0x00855693; IW 0x00a6e533; IW 0x02151693; IW 0x0316d693; IW 0x00a6e533;
   IW 0x00150693; IW 0xfff54513; IW 0x00a6f533; IA 13 d_456; IW 0x53160613; IL (addi_word 13 13) d_456 8;
   IW 0x02c50533; IW 0x01b5551b; IW 0x00a68533; IW 0x00054503; IW 0x00251513; IW 0x07c54513; IW 0x07900613;
   IW 0x40a60633; IW 0x00161613; IW 0x00cc8633; IW 0x00065603; IW 0x00c76a63; IW 0x07a00613; IW 0x0100006f;
   IW 0x00000693; IW 0x1cc0006f; IW 0x07800613; IW 0x40a60633; IW 0x00161513; IW 0x00ac8533; IW 0x00055503;
   IW 0x00a73533; IW 0x00154713; IW 0x00e66733; IW 0x0007091b; IW 0x00090513; IW 0xc25ff0ef; IW 0x06054c63;
   IW 0x00050593; IW 0x00391513; IW 0x00191913; IW 0x00ab0533; IW 0x012c8933; IW 0x00095603; IW 0x05853503;
   IW 0x014b2683; IW 0x00461613; IW 0xffc60613; IJ 1 s_enframe; IW 0x0204b583; IW 0x03459593; IW 0x0345d593;
   IW 0x02b4b023; IW 0xffd54603; IW 0x0019859b; IW 0x01f67613; IW 0x0c060613; IW 0xfec50ea3; IW 0x00c50613;
   IW 0x00060023; IW 0xfff58593; IW 0x01860633; IW 0xfe059ae3; IW 0xfff98593; IW 0x00098c93; IW 0x00058613;
   IW 0x2b40006f; IW 0x02013423; IW 0x00013423; IW 0x00013823; IW 0x00013c23; IW 0x02013023; IW 0x01013503;
   IW 0x00a4b423; IW 0x02813503; IW 0x02a4b023; IW 0x02013503; IW 0x00a4bc23; IW 0x01813503; IW 0x00a4b823;
   IW 0x00813503; IW 0x00a4b023; IW 0x0084b503; IW 0x00050463; IW 0x00000023; IW 0x0004b583; IW 0xfff00513;
   IW 0x00058463; IW 0x00000023; IW 0x018b3583; IW 0x0a058663; IW 0x00b4b423; IW 0x0005b583; IW 0x00b4b023;
   IW 0x0095b423; IW 0x0084bb03; IW 0x009b3023; IW 0x3900006f; IW 0x01f67793; IW 0x02053683;
   IA 14 s___malloc_size_classes;
   IW 0x00278813; IL (addi_word 14 14) s___malloc_size_classes 8; IW 0x0056d893; IW 0x07e8f893; IW 0x01170733;
   IW 0x00075883;
   IW 0x00178713; IW 0x00479793; IW 0x03078293; IW 0x00489793; IW 0x031288b3; IW 0x030782b3; IW 0x00f8881b;
   IW 0x0102829b; IW 0x000018b7; IW 0x00584333; IW 0x00f282bb; IW 0x0017071b; IW 0x00f8083b; IW 0xff1348e3;
   IW 0x01f6f693; IW 0x00168693; IW 0x00d76463; IW 0x00068713; IW 0xfff70713; IW 0x01f77713; IW 0x0e067613;
   IW 0x00c76633; IW 0x00c58423; IW 0x01852583; IW 0xbc0596e3; IW 0xbcdff06f; IW 0x0094b023; IW 0x0094b423;
   IW 0x018b0b13; IW 0x009b3023; IW 0x2f00006f; IW 0x00188893; IW 0x37178c23; IW 0x398b4803; IW 0x0ff00793;
   IW 0x00f81e63; IW 0x340b3c23; IW 0x360b3023; IW 0x360b3423; IW 0x360b3823; IW 0x00100813; IW 0x0080006f;
   IW 0x00180813; IW 0x01f00793; IW 0x390b0c23; IW 0x0087ca63; IW 0x00147793; IW 0x00079663; IW 0x1e0bb783;
   IW 0x00a78533; IW 0x0029979b; IW 0x06f57663; IW 0x06069463; IW 0x00347793; IW 0x00100893; IW 0x00359813;
   IW 0x01179863; IW 0x00e87663; IW 0x00200c93; IW 0x0500006f; IW 0x00200893; IW 0x01179a63; IW 0x00259893;
   IW 0x00e8f663; IW 0x00300c93; IW 0x0380006f; IW 0x00e838b3; IW 0x0017b293; IW 0x0112f8b3; IW 0x00089663;
   IW 0x00098c93; IW 0x0080006f; IW 0x00300c93; IW 0x00079c63; IW 0x00e86a63; IW 0x00159793; IW 0x00e7f463;
   IW 0x00500993; IW 0x00098c93; IW 0x039c07b3; IW 0xff000713; IW 0x40f70833; IW 0xfff58713; IW 0x00e87833;
   IW 0x010787b3; IW 0x01078993; IW 0x04069063; IW 0x00700693; IW 0x0396ec63; IW 0xfec00693; IW 0x412686b3;
   IW 0x00d776b3; IW 0x00d906b3; IW 0x01468693; IW 0x00c6f863; IW 0x00100c93; IW 0x00068993; IW 0x0140006f;
   IW 0x00259593; IW 0x00b6e663; IW 0x001c959b; IW 0xfeb564e3; IW 0x00300613; IW 0x02200693; IW 0xfff00713;
   IW 0xfff00913; IW 0x00000513; IW 0x00098593; IW 0x00000793; IJ 1 s___mmap; IW 0x13250463; IW 0xfffff5b7;
   IW 0x0204b603; IW 0x00b9f6b3; IW 0x000015b7; IW 0xff05859b; IW 0x0385d5b3; IW 0x014b2703; IW 0x03461613;
   IW 0x03465613; IW 0x00d66633; IW 0x00170713; IW 0x02c4b023; IW 0x00eb2a23; IW 0x000c8613; IW 0x00bce463;
   IW 0x00058613; IW 0xfff60593; IW 0x00b63633; IW 0xfff60613; IW 0x00b67633; IW 0xfffc8593; IW 0x1d8bb683;
   IW 0x019686b3; IW 0x00200713; IW 0x1cdbbc23; IW 0x00c716bb; IW 0xfff68693; IW 0x00d4ac23; IW 0x0184a683;
   IW 0x00b7173b; IW 0xfff6c693; IW 0x00d706b3; IW 0x00d4ae23; IW 0x00a4b823; IW 0x00953023; IW 0x0104b503;
   IW 0x00854683; IW 0x01f67613; IW 0x01f5f593; IW 0x0e06f693; IW 0x00c6e633; IW 0x00c50423; IW 0x0204b503;
   IW 0xfffff637; IW 0x03a41413; IW 0x03445413; IW 0x00c57533; IW 0x00b465b3; IW 0x00a5e533; IW 0x02050513;
   IW 0x02a4b023; IW 0x0184a503; IW 0xfff50513; IW 0x00a4ac23; IW 0x0084b503; IW 0x00050463; IW 0x00000023;
   IW 0x0004b503; IW 0x00050463; IW 0x00000023; IW 0x000ab503; IW 0x00050e63; IW 0x00a4b423; IW 0x00053503;
   IW 0x00a4b023; IW 0x00953423; IW 0x0084ba83; IW 0x00c0006f; IW 0x0094b023; IW 0x0094b423; IW 0x00000513;
   IW 0x009ab023; IW 0x08c0006f; IW 0x02013423; IW 0x00013423; IW 0x00013823; IW 0x00013c23; IW 0x02013023;
   IW 0x01013503; IW 0x00a4b423; IW 0x02813503; IW 0x02a4b023; IW 0x02013503; IW 0x00a4bc23; IW 0x01813503;
   IW 0x00a4b823; IW 0x00813503; IW 0x00a4b023; IW 0x0084b503; IW 0x00050463; IW 0x00000023; IW 0x0004b503;
   IW 0x00050463; IW 0x00000023; IW 0x018b3503; IW 0x00050e63; IW 0x00a4b423; IW 0x00053503; IW 0x00a4b023;
   IW 0x00953423; IW 0x0084bb03; IW 0x0100006f; IW 0x0094b023; IW 0x0094b423; IW 0x018b0b13; IW 0x009b3023;
   IW 0xfff00513; IW 0x000a3583; IW 0x03013603; IW 0x02c59c63; IW 0x08813083; IW 0x08013403; IW 0x07813483;
   IW 0x07013903; IW 0x06813983; IW 0x06013a03; IW 0x05813a83; IW 0x05013b03; IW 0x04813b83; IW 0x04013c03;
   IW 0x03813c83; IW 0x09010113; IW 0x00008067; IJ 1 s___stack_chk_fail_local].

(* own helpers of the alloc_slot walks, naming no field *)
Lemma p9_land_ones_4095 z : Z.land (Z.land z 18446744073709551615) 4095 = Z.land z 4095.
Proof. rewrite <- Z.land_assoc. reflexivity. Qed.

Lemma p9_lw_slli52_srli58_sc mq : mw_ok mq ->
  Z_to_bv 64 (Z.shiftr (bv_unsigned (Z_to_bv 64 (Z.shiftl (bv_unsigned (sx32 (Z_to_bv 64 (meta_word mq)))) 52))) 58)
  = Z_to_bv 64 (m_sizeclass mq).
Proof.
  intros MWq. pose proof (meta_word_range _ MWq) as WR. pose proof MWq as (LI & FB & SCR & ML).
  f_equal. unfold sx32. rewrite (unsigned_lit (meta_word mq)) by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by zg9.
  rewrite swrap32_eq'.
  unfold meta_word.
  Z.div_mod_to_equations. nia.
Qed.

Lemma p9_ai_byte_land224 w v : 0 <= w -> 0 <= v ->
  Z.land ((Z.lor (Z.land v 31) (Z.land w 224)) mod 256) 31 = Z.land v 31.
Proof.
  intros Hw Hv. apply Z.bits_inj'. intros n Hn.
  change 256 with (2^8). change 31 with (Z.ones 5).
  rewrite !Z.land_spec, Z.testbit_mod_pow2, Z.lor_spec, !Z.land_spec, !Z.testbit_ones by zg9.
  replace 224 with (Z.shiftl 7 5) by reflexivity.
  destruct (Z.ltb_spec n 5).
  - rewrite Z.shiftl_spec_low by lia. replace (n <? 8) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (0 <=? n) with true by (symmetry; apply Z.leb_le; lia). cbn [andb]. rewrite !andb_true_r, andb_false_r, orb_false_r. reflexivity.
  - replace (0 <=? n) with true by (symmetry; apply Z.leb_le; lia). cbn [andb]. rewrite !andb_false_r. reflexivity.
Qed.

Lemma p9_land2_half_parity cnt : 0 <= cnt -> Z.even (cnt / 2) = (Z.land cnt 2 =? 0).
Proof.
  intros H.
  assert (E : Z.land cnt 2 = (if Z.testbit cnt 1 then 2 else 0)).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec.
    destruct (Z.eq_dec n 1) as [->|NE].
    - change (Z.testbit 2 1) with true. rewrite andb_true_r. destruct (Z.testbit cnt 1); reflexivity.
    - replace (Z.testbit 2 n) with false by (symmetry; change 2 with (2^1); rewrite Z.pow2_bits_eqb by zg9; apply
      Z.eqb_neq; lia).
      rewrite andb_false_r. destruct (Z.testbit cnt 1); [| rewrite Z.bits_0; reflexivity]. symmetry. change 2 with
        (2^1). rewrite Z.pow2_bits_eqb by zg9. apply Z.eqb_neq. lia. }
  rewrite E. change 1 with (Z.succ 0) at 1. rewrite <- Z.div2_bits, Z.bit0_odd by zg9.
  rewrite <- Z.negb_odd. destruct (Z.odd (cnt / 2)); reflexivity.
Qed.

Lemma p9_lor_192 a : 0 <= a < 32 -> Z.lor a 192 = a + 192.
Proof. intros Ha. change 192 with (3 * 2 ^ 6).
  rewrite (lor_small_shl 3 6 a) by zg9. lia. Qed.

Lemma p9_sx32_congr (a : word) (b : Z) : bv_unsigned a mod 2^32 = b mod 2^32 -> sx32 a = wz (sxv b).
Proof.
  intros E. unfold sx32, wz, sxv. apply Z_to_bv_eqm. rewrite Z.mod_mod by zg9.
  f_equal. unfold bv_swrap, bv_wrap. change (bv_modulus 32) with (2^32). change (bv_half_modulus 32) with (2^31).
  rewrite <- (Zplus_mod_idemp_l (bv_unsigned a)), E, Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma p9_unsigned_mod32_pred_sxv y : bv_unsigned (Z_to_bv 64 (bv_unsigned (wz (sxv y)) + -1)) mod 2^32 = (y - 1) mod
  2^32.
Proof.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite (wz_unsigned (sxv y)) by (apply sxv_range).
  rewrite (mod_mod_pow2 _ 32 64) by zg9.
  rewrite <- Zplus_mod_idemp_l, sxv_mod32, Zplus_mod_idemp_l. f_equal. 
Qed.

Lemma p9_unsigned_mod32_add_not a b : 0 <= b < 2^64 ->
  (bv_unsigned (wz (sxv a)) + Z.lxor b 18446744073709551615) mod 2^32 = (a - 1 - b) mod 2^32.
Proof.
  intros Hb. rewrite zb_lxor_ones by lia. rewrite (wz_unsigned (sxv a)) by (apply sxv_range).
  rewrite <- Zplus_mod_idemp_l, sxv_mod32, Zplus_mod_idemp_l.
  replace (a + (18446744073709551615 - b)) with ((a - 1 - b) + 2^32 * 2^32) by lia.
  rewrite Z.mod_add by zg9. reflexivity.
Qed.

Lemma p9_unsigned_mod32_swrap_add_not a b :
  bv_unsigned (Z_to_bv 64 (bv_swrap 32 a + Z.lxor (bv_unsigned (wz (sxv b))) 18446744073709551615)) mod 2^32 = (a - 1 - b) mod 2^32.
Proof.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite (mod_mod_pow2 _ 32 64) by zg9.
  pose proof (sxv_range b) as RB.
  rewrite zb_lxor_ones by (rewrite wz_unsigned by lia; lia). rewrite (wz_unsigned (sxv b)) by lia.
  replace (bv_swrap 32 a + (18446744073709551615 - sxv b)) with ((bv_swrap 32 a - sxv b - 1) + 2^32 * 2^32) by lia.
  rewrite Z.mod_add by zg9.
  unfold sxv. unfold bv_swrap, bv_wrap. change (bv_modulus 32) with (2^32). change (bv_half_modulus 32) with (2^31).
  set (x := (a + 2^31) mod 2^32). set (y := ((b + 2^31) mod 2^32 - 2^31) mod 2^64).
  assert (Hx : x = (a + 2^31) mod 2^32) by reflexivity. assert (Hy : y = ((b + 2^31) mod 2^32 - 2^31) mod 2^64) by reflexivity.
  clearbody x y. Z.div_mod_to_equations. nia.
Qed.

Lemma p9_land224_m32 x : 0 <= x < 256 -> Z.land x 224 = Z.land x 18446744073709551584.
Proof.
  intros Hx. rewrite <- (Z.mod_small x 256) by lia. change 256 with (2^8). rewrite <- Z.land_ones by zg9.
  rewrite <- !Z.land_assoc. reflexivity.
Qed.

Section P9AS_RC. Context {rc : runConstT}.
Definition p9_rta_frame (junk : list byte) (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) : list cell :=
  [CB 48 junk; C8 CAN; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].

Section P9AS.
Variables (segs : list Segment) (za : Z).
Variables (g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
           s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local : Z).
Variables (s___stack_chk_guard s___malloc_context s___libc : Z).
Variables (img_lo img_hi img_rw img_top : Z).
Hypothesis ZCA : code_at segs za (fill za (alloc_slot_items g___stack_chk_guard s___malloc_lock d_456
  s___malloc_size_classes s___malloc_alloc_meta d_520 s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap
  s___stack_chk_fail_local)).
Hypothesis ZOK : items_okb za 0 (alloc_slot_items g___stack_chk_guard s___malloc_lock d_456
  s___malloc_size_classes s___malloc_alloc_meta d_520 s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap
  s___stack_chk_fail_local) = true.
Hypothesis ZRG_g___stack_chk_guard : img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x1000 <= img_hi.
Hypothesis ZRG_s___stack_chk_guard : img_lo <= s___stack_chk_guard /\ s___stack_chk_guard + 0x1000 <= img_hi.
Hypothesis ZRG_s___malloc_lock : img_lo <= s___malloc_lock /\ s___malloc_lock + 0x1000 <= img_hi.
Hypothesis ZRG_s___malloc_context : img_lo <= s___malloc_context /\ s___malloc_context + 0x1000 <= img_hi.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
(* address facts, proved in each link by computation: the lock word sits 8 bytes below the context,
   and the malloc globals lie in [img_rw, img_top) *)
Hypothesis ZORD : ((s___malloc_lock + 8 =? s___malloc_context)
  && (img_rw <=? s___malloc_context) && (s___malloc_context + 928 <=? img_top)
  && (img_rw <=? s___malloc_lock) && (s___malloc_lock + 4 <=? img_top) && (img_rw <=? s___libc + 3)
  && (s___libc + 4 <=? img_top) && (img_rw <=? d_520) && (d_520 + 8 <=? img_top)
  && (img_rw <=? g___stack_chk_guard) && (g___stack_chk_guard + 8 <=? img_top)
  && (img_rw <=? s___stack_chk_guard) && (s___stack_chk_guard + 8 <=? img_top))%bool = true.
Lemma p9_lock_ctx : s___malloc_lock + 8 = s___malloc_context.
Proof using g___stack_chk_guard s___malloc_lock d_520 s___stack_chk_guard s___malloc_context s___libc img_rw img_top
  ZORD.
  ltac2:(PinC.pin_clear [@g___stack_chk_guard; @s___malloc_lock; @d_520; @s___stack_chk_guard; @s___malloc_context;
  @s___libc; @img_rw; @img_top; @ZORD]).
  lia.
Qed.
Variable RMREP : mstate -> mem -> Prop.
Variables (RWF : mstate -> Prop) (RREPFOOT : mstate -> Z -> Prop).
Variable RCTXHEAD : mstate -> list cell.
Variables (rDB32 : Z) (rdbi : Z -> Z).
Hypothesis K_rDB32 : (rDB32 =? 125613361) = true.
(* rmrep's parts (each closed in the link by a projection of the body of rmrep or, for K_wf_dj, of rregions_wf) *)
Hypothesis K_guard : forall st m, RMREP st m -> rw_cells segs m s___stack_chk_guard [C8 CAN].
Hypothesis K_got : forall st m, RMREP st m -> rw_cells segs m g___stack_chk_guard [C8 (wz s___stack_chk_guard)].
Hypothesis K_actives : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 80) (actives st).
Hypothesis K_bouncess : forall st m, RMREP st m -> u8arr segs m (s___malloc_context + 880) (bouncess st).
Hypothesis K_groups : forall st m, RMREP st m -> forall b gh, s_groups st !! b = Some gh ->
  exists w8 : byte, rw_cells segs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8] /\ Z.land (bv_unsigned w8) 31 =
    g_active_idx gh.
Hypothesis K_ctxhead : forall st m, RMREP st m -> rw_cells segs m s___malloc_context (RCTXHEAD st).
Hypothesis K_usages : forall st m, RMREP st m -> u64arr segs m (s___malloc_context + 464) (usages st).
Hypothesis K_wf : forall st m, RMREP st m -> RWF st.
Hypothesis K_wf_dj : forall st, RWF st -> forall rid1 r1 rid2 r2, s_regions st !! rid1 = Some r1 ->
  s_regions st !! rid2 = Some r2 -> rid1 <> rid2 ->
  r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1.
Hypothesis K_shadow_wr : forall st m rid r, RMREP st m -> s_regions st !! rid = Some r -> r_kind r = RKGroup ->
  wr_at segs m (r_base r) (round_up_pg (r_len r)).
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
   \/ (s___libc + 3 <= a < s___libc + 3 + 1) \/ (d_520 <= a < d_520 + 8)
   \/ (exists ak ar, (s_areas st) !! ak = Some ar /\ conc st ak <= a < conc st ak + 4096)
   \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9)
   \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
         /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v)
   \/ (g___stack_chk_guard <= a < g___stack_chk_guard + 8) \/ (s___stack_chk_guard <= a < s___stack_chk_guard + 8)).
(* theorems of the malloc kit; K_rdebruijn_read and K_rdbi_range are of module RF_malloc_entry of the build's link
   (W_Plain_P9b or W_Ubsan_P9b) *)
Hypothesis K_rmrep_transport_high : forall (st : mstate) (m m' : word -> option byte) (W : list ivl),
  RMREP st m -> munch W m m' -> wmono segs m m' -> W_high W -> RMREP st m'.
Hypothesis K_rmrep_active_read : forall (st : mstate) (m : word -> option byte) (sc : Z) (a : word),
  RMREP st m -> 0 <= sc < 48 -> a = wa (s___malloc_context + 80 + 8 * sc) ->
  ov_read_bytes segs m a 8 = Some (le8 (pw st (active st sc))).
Hypothesis K_rmeta_slot_bounds : forall (st : mstate) (m : word -> option byte) (g : aptr),
  RMREP st m -> meta_slot st g -> 0 < conc st g /\ conc st g + 40 <= RunConst.ATOP /\
  (conc st g + 40 <= img_lo \/ img_top <= conc st g) /\ conc st g mod 4 = 0 /\ conc st g mod 4096 >= 24.
Hypothesis K_rmrep_meta_chunk : forall (st : mstate) (m : word -> option byte) (g : aptr),
  RMREP st m -> meta_slot st g -> rw_cells segs m (conc st g) (meta_cells st (get_meta_rec st g)).
Hypothesis K_rmrep_set_active : forall (st : mstate) (m : word -> option byte) (sc : Z) (v : optr),
  RMREP st m -> 0 <= sc < 48 ->
  RMREP (set_active sc v st) (write_to_mem m (wa (s___malloc_context + 80 + 8 * sc)) (le8 (pw st v))).
Hypothesis K_rmrep_put_meta_frame : forall (st : mstate) (m m' : word -> option byte) (g : aptr) (mr' : meta),
  RMREP st m -> meta_slot st g -> munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono segs m m' ->
  rw_cells segs m' (conc st g) (meta_cells st mr') -> RMREP (put_meta g mr' st) m'.
Hypothesis K_rconc_meta_inj : forall (st : mstate) (m : word -> option byte) (g q : aptr),
  RMREP st m -> meta_slot st g -> meta_slot st q -> conc st q = conc st g -> q = g.
Hypothesis K_rmeta_chunk_facts : forall (st : mstate) (m : word -> option byte) (g : aptr),
  RMREP st m -> meta_slot st g -> let G := conc st g in
  rw_cells segs m G (meta_cells st (get_meta_rec st g)) /\ 0 < G /\ G + 40 <= RunConst.ATOP /\
  (G + 40 <= img_lo \/ img_rw <= G) /\ (G + 40 <= img_rw \/ img_top <= G) /\
  (forall (rid' : N) (r' : region), s_regions st !! rid' = Some r' -> r_kind r' = RKGroup ->
     G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G) /\
  exists (rid0 : N) (r0 : region), s_regions st !! rid0 = Some r0 /\ r_kind r0 <> RKGroup /\ lr_lo r0 <= G /\
    G + 40 <= r_base r0 + round_up_pg (r_len r0).
Hypothesis K_rdebruijn_read : forall (m : word -> option byte) (k : Z), mem_inv segs m -> 0 <= k < 32 ->
  ov_read_bytes segs m (wa (d_456 + rdbi k)) 1 = Some [b8 k].
Hypothesis K_rdbi_range : forall k : Z, 0 <= rdbi k < 32.
Hypothesis K_rmrep_group_read : forall (st : mstate) (m : word -> option byte) (b : aptr) (gh : ghdr), RMREP st m ->
  s_groups st !! b = Some gh -> ov_read_bytes segs m (wa (conc st b)) 8 = Some (le8 (pw st (g_meta gh))) /\
  exists w8 : byte, ov_read_bytes segs m (wa (conc st b + 8)) 1 = Some [w8] /\ Z.land (bv_unsigned w8) 31 = g_active_idx
    gh.
Hypothesis K_rmrep_bounces_read : forall (st : mstate) (m : word -> option byte) (i : Z) (a : word), RMREP st m ->
  0 <= i < 32 -> a = wa (s___malloc_context + 880 + i) -> ov_read_bytes segs m a 1 = Some [b8 (bounces st i)].
Hypothesis K_rmrep_set_bounce : forall (st : mstate) (m : word -> option byte) (i v : Z), RMREP st m -> 0 <= i < 32 ->
  RMREP (set_bounce i v st) (write_to_mem m (wa (s___malloc_context + 880 + i)) [b8 v]).
Hypothesis K_rgroup_bounds : forall (st : mstate) (m : word -> option byte) (b : aptr) (gh : ghdr), RMREP st m ->
  s_groups st !! b = Some gh -> 0 <= conc st b /\ conc st b + 16 <= RunConst.ATOP /\
  (conc st b + 16 <= img_lo \/ img_top <= conc st b) /\ conc st b mod 16 = 0.
Hypothesis K_rmrep_set_group_ai : forall (st : mstate) (m m' : word -> option byte) (b : N * Z) (g : aptr)
    (ai0 ai : Z) (w8' : byte), RMREP st m -> s_groups st !! b = Some {| g_meta := Some g; g_active_idx := ai0 |} ->
  (forall o : Z, 0 <= o < 9 -> exists h : Z, cell_read (get_shadow st b.1) (b.2 + o) = Unknown h) ->
  munch [(conc st b, conc st b + 9)] m m' -> wmono segs m m' -> rw_cells segs m' (conc st b) [C8 (pw st (Some g)); C1
    w8'] ->
  Z.land (bv_unsigned w8') 31 = Z.land ai 31 -> RMREP (set_group_active_idx b ai st) m'.
Hypothesis K_rsize_classes_read : forall (m : word -> option byte) (sc : Z), mem_inv segs m -> 0 <= sc < 48 ->
  ov_read_bytes segs m (wa (s___malloc_size_classes + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Hypothesis K_rregion_facts : forall (st : mstate) (m : word -> option byte) (rid : N) (r : region), RMREP st m ->
  s_regions st !! rid = Some r -> 4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <=
  RunConst.ATOP /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= img_lo \/ img_rw <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= img_rw \/ img_top <= r_base r).
Hypothesis K_rmrep_hdr_havoc : forall (st : mstate) (m : word -> option byte) (b : aptr), RMREP st m -> ticks_ok st
  -> RMREP (hdr_havoc b st) m /\ ticks_ok (hdr_havoc b st).
Hypothesis K_rmrep_usage_read : forall (st : mstate) (m : word -> option byte) (sc : Z) (a : word), RMREP st m -> 0
  <= sc < 48 -> a = wa (s___malloc_context + 464 + 8 * sc) -> ov_read_bytes segs m a 8 = Some (le8 (wz (usage st
  sc))).
Hypothesis K_rmrep_set_usage : forall (st : mstate) (m : word -> option byte) (sc v : Z), RMREP st m -> 0 <= sc < 48
  -> RMREP (set_usage sc v st) (write_to_mem m (wa (s___malloc_context + 464 + 8 * sc)) (le8 (wz v))).
Hypothesis K_rwr_at_bytes_exist : forall (m : word -> option byte) (a n : Z), wr_at segs m a n -> 0 <= n -> a + n <=
  img_lo \/ img_top <= a -> exists bs : list byte, length bs = Z.to_nat n /\ bytes_at segs m a bs.
Hypothesis K_rmrep_transport_unowned : forall (st : mstate) (m m' : word -> option byte) (W : list ivl), RMREP st m
  -> munch W m m' -> wmono segs m m' -> ivs_avoid W (RREPFOOT st) -> RMREP st m'.
Hypothesis K_rmrep_put_group_new : forall (st : mstate) (m : word -> option byte) (b : N * Z) (g : aptr) (ai : Z) (r
  : region) (w8 : byte), RMREP st m -> s_groups st !! b = None -> s_regions st !! b.1 = Some r -> r_kind r = RKGroup
  -> 0 <= b.2 -> b.2 + 16 <= round_up_pg (r_len r) -> b.2 mod 16 = 0 -> rw_cells segs m (conc st b) [C8 (pw st (Some
  g)); C1 w8] -> Z.land (bv_unsigned w8) 31 = Z.land ai 31 -> RMREP (put_group b (Some g) ai st) m.
Hypothesis K_rarea_conc : forall (st : mstate) (a : N * Z) (ar : area), RWF st -> s_areas st !! a = Some ar
  -> exists r : region, s_regions st !! a.1 = Some r /\ conc st a = r_base r + a.2 /\ 0 <= a.2 /\ a.2 + 4096 <=
  round_up_pg (r_len r) /\ a.2 mod 4096 = 0 /\ r_kind r <> RKGroup /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\
  r_base r + round_up_pg (r_len r) <= RunConst.ATOP.
Hypothesis K_rarea_lr_lo : forall (st : mstate) (a : N * Z) (ar : area) (r : region), RWF st -> s_areas st
  !! a = Some ar -> s_regions st !! a.1 = Some r -> lr_lo r <= r_base r + a.2.
Hypothesis K_rregions_wf_restatics : forall st st' : mstate, s_regions st' = s_regions st -> s_areas st' = s_areas st ->
  s_groups st' = s_groups st -> (s_atop st', s_secret st', s_reserved st') = (s_atop st, s_secret st, s_reserved st) ->
  RWF st -> RWF st'.
Hypothesis K_rgroup_conc : forall (st : mstate) (b : N * Z) (gh : ghdr), RWF st -> s_groups st !! b = Some
  gh -> exists r : region, s_regions st !! b.1 = Some r /\ conc st b = r_base r + b.2 /\ r_kind r = RKGroup /\ 0 <=
  b.2 /\ b.2 + 16 <= round_up_pg (r_len r) /\ b.2 mod 16 = 0 /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <=
  RunConst.ATOP.
(* theorems of module RASlot_W18 of the build's link (W_Plain_P9a or W_Ubsan_P9a), and mul_srliw27_sxv of its module
   RF_malloc_small; s_statics unfolded *)
Hypothesis K_rmrep_set_free_head : forall st m v, RMREP st m ->
  RMREP (upd_ctx (set_free_meta_head v) st) (write_to_mem m (wa (s___malloc_context + 16)) (le8 (pw st v))).
Hypothesis K_rmrep_extW : forall stX stY m, RMREP stX m ->
  s_regions stY = s_regions stX -> ctx stY = ctx stX -> (forall q, get_meta_rec stY q = get_meta_rec stX q) ->
  s_areas stY = s_areas stX -> s_groups stY = s_groups stX -> (forall rid, get_shadow stY rid = get_shadow stX rid) ->
  (s_atop stY, s_secret stY, s_reserved stY) = (s_atop stX, s_secret stX, s_reserved stX) -> RMREP stY m.
Hypothesis K_mul_srliw27_sxv : forall k : Z, 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (Z_to_bv 64 (bv_unsigned (wz (sxv (2 ^ k))) * rDB32)))) 27) = rdbi k.

(* rmrep's part (closed in the link by a projection of rmrep's body) *)
Hypothesis K_pgsz : forall st m, RMREP st m -> rw_cells segs m d_520 [C8 (wz 4096)].
(* theorems of module RASlot_W11 of the build's link (W_Plain_P9a or
   W_Ubsan_P9a) *)
Hypothesis K_rsmall_cnt_read : forall m sc i, mem_inv segs m -> 0 <= sc < 9 -> 0 <= i < 3 ->
  ov_read_bytes segs m (wa (s_small_cnt_tab + 3 * sc + i)) 1 = Some [b8 (small_cnt sc i)].
Hypothesis K_rmed_cnt_read : forall m i, mem_inv segs m -> 0 <= i < 4 ->
  ov_read_bytes segs m (wa (s_med_cnt_tab + i)) 1 = Some [b8 (med_cnt i)].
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
(* the enframe walk p9_renframe_walk (P9.v) at the Section's s_enframe, in K form; closed in each link by
   exact (p9_renframe_walk segs s_enframe s___malloc_size_classes CA OK K_rsize_classes_read), where CA and
   OK are the link's code facts of p9_enframe_items s___malloc_size_classes at s_enframe *)
Hypothesis ZB_enframe : forall (K : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 gw nw prev next : word)
    F fc m (B stride n k ctr avail freed last_idx freeable sc maplen vb3 v16 : Z),
  let mword := last_idx + 32 * freeable + 64 * sc + 4096 * maplen in
  let P0 := B + 16 + stride * k in
  let slack := (stride - 4 - n) / 16 in
  let off0 := (if vb3 =? 0 then Z.land ctr 255 else Z.land (v16 + 1) 255) in
  let off := fold_off off0 slack in
  bv_unsigned nw = n ->
  stride = (if (last_idx =? 0) && negb (maplen =? 0) then maplen * 4096 - 16 else 16 * size_class sc) ->
  ((last_idx =? 0) && negb (maplen =? 0) = false -> sc < 48) ->
  mem_inv segs m ->
  rw_cells segs m (bv_unsigned gw) [C8 prev; C8 next; C8 (wz B); C4 (wz avail); C4 (wz freed); C8 (wz mword)] ->
  wr_at segs m (P0 - 4) stride ->
  ov_read_bytes segs m (wa (P0 - 3)) 1 = Some [b8 vb3] ->
  ov_read_bytes segs m (wa (P0 - 2)) 2 = Some (le2 (wz v16)) ->
  ov_read_bytes segs m (wa (P0 - 4)) 1 = Some [b8 0] ->
  P0 + stride <= 2^64 -> (P0 + stride <= bv_unsigned gw \/ bv_unsigned gw + 40 <= P0 - 4) ->
  0 <= B -> 0 <= n -> n + 4 <= stride -> stride - 4 - n < 2^31 ->
  (forall off', 0 <= off' -> 16 * off' + n + 4 <= stride -> P0 + 16 * off' - B < 2^31) -> 0 <= k < 32 ->
  0 <= ctr < 2^32 -> 0 <= last_idx < 32 -> 0 <= freeable < 2 -> 0 <= sc < 64 -> 0 <= maplen < 2^40 ->
  0 <= vb3 < 256 -> 0 <= v16 < 65536 ->
  (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
     m' = p9_renframe_tail_mem (p9_renframe_off_mem m P0 off) (P0 + 16 * off) (P0 + stride - 4) n k
            ((P0 + 16 * off - B - 16) / 16) -> mem_inv segs m' ->
     K (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (P0 + 16 * off)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom segs))) ->
  evt segs K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1
               gw (wz k) nw (wz (sxv ctr)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s_enframe) fc None m (seg_rom segs)).
(* the malloc kit's theorem renframe_mrep (module RMalloc_fp of Plain/PlainHeapStateAndMalloc.v, module RMalloc_fp of
   PlainUT/UbsanHeapStateAndMalloc.v), over p9_renframe_tail_mem and p9_renframe_off_mem, which have the bodies of
   renframe_tail_mem and renframe_off_mem (closed in each link by exact) *)
Hypothesis K_renframe_mrep : forall (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z), RMREP st2 m4
  -> ticks_ok st2 -> m_mem (get_meta_rec st2 g) = Some b -> s_regions st2 !! b.1 = Some r -> r_kind r = RKGroup -> 0
  <= b.2 -> 0 <= k < 32 -> b.2 + 16 + get_stride (get_meta_rec st2 g) * (k + 1) <= round_up_pg (r_len r) -> 16 <=
  get_stride (get_meta_rec st2 g) -> get_stride (get_meta_rec st2 g) - 4 - n < 2 ^ 31 -> (forall (b' : N * Z) (gh :
  ghdr), s_groups st2 !! b' = Some gh -> b'.1 = b.1 -> b'.2 + 9 <= b.2 + 16 + get_stride (get_meta_rec st2 g) * k -
  4 \/ b.2 + 16 + get_stride (get_meta_rec st2 g) * k + get_stride (get_meta_rec st2 g) - 4 <= b'.2) -> 0 <= off ->
  0 <= n -> 16 * off + n + 4 <= get_stride (get_meta_rec st2 g) -> (get_stride (get_meta_rec st2 g) * k + 16 * off)
  / 16 < 65536 -> let res := enframe_at st2 g k n off in RMREP res.1 (p9_renframe_tail_mem (p9_renframe_off_mem m4 (conc
  st2 b + 16 + get_stride (get_meta_rec st2 g) * k) off) (conc st2 b + 16 + get_stride (get_meta_rec st2 g) * k + 16
  * off) (conc st2 b + 16 + get_stride (get_meta_rec st2 g) * k + get_stride (get_meta_rec st2 g) - 4) n k ((conc
  st2 b + 16 + get_stride (get_meta_rec st2 g) * k + 16 * off - conc st2 b - 16) / 16)) /\ ticks_ok res.1 /\ conc
  st2 res.2 = conc st2 b + 16 + get_stride (get_meta_rec st2 g) * k + 16 * off /\ res.2.1 = b.1 /\ res.2.2 = b.2 +
  16 + get_stride (get_meta_rec st2 g) * k + 16 * off.
(* theorems of the malloc kit *)
Hypothesis K_rslot_facts : forall (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx : Z), RMREP st m1 ->
  unk_agree st o m1 -> s_regions st !! b.1 = Some r -> r_kind r = RKGroup -> 0 <= b.2 -> 0 <= idx -> b.2 + 16 +
  get_stride (get_meta_rec st g) * (idx + 1) <= round_up_pg (r_len r) -> 16 <= get_stride (get_meta_rec st g) -> b.2
  mod 16 = 0 -> get_stride (get_meta_rec st g) mod 16 = 0 -> cell_read (get_shadow st b.1) (b.2 + 16 + get_stride
  (get_meta_rec st g) * idx - 4) = Known 0 -> exists x3 x2 x1 : byte, wr_at segs m1 (conc st b + 16 + get_stride
  (get_meta_rec st g) * idx - 4) (get_stride (get_meta_rec st g)) /\ bytes_at segs m1 (conc st b + 16 + get_stride
  (get_meta_rec st g) * idx - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)] /\ rdv
  pans_mem o st (b.1, b.2 + (16 + get_stride (get_meta_rec st g) * idx) + -3) = bv_unsigned x3 /\ rdv pans_mem o st
  (b.1, b.2 + (16 + get_stride (get_meta_rec st g) * idx) + -2) = bv_unsigned x2 /\ rdv pans_mem o st (b.1, b.2 +
  (16 + get_stride (get_meta_rec st g) * idx) + -2 + 1) = bv_unsigned x1 /\ conc st b = r_base r + b.2 /\ 4096 <=
  r_base r /\ conc st b + 16 + get_stride (get_meta_rec st g) * idx + get_stride (get_meta_rec st g) <= r_base r +
  round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= RunConst.ATOP /\ (r_base r + round_up_pg (r_len r) <=
  img_lo \/ img_rw <= r_base r).
Hypothesis K_rmrep_shadow_read : forall (st : mstate) (m : word -> option byte) (rid : N) (r : region) (o v : Z),
  RMREP st m -> s_regions st !! rid = Some r -> r_kind r = RKGroup -> 0 <= o < round_up_pg (r_len r) -> cell_read
  (get_shadow st rid) o = Known v -> ov_read_bytes segs m (wa (r_base r + o)) 1 = Some [b8 v] /\ 0 <= v < 256.
Hypothesis K_rmrep_wr8 : forall (st : mstate) (m : word -> option byte) (p : N * Z) (v : Z) (r : region), RMREP st m
  -> ticks_ok st -> s_regions st !! p.1 = Some r -> r_kind r = RKGroup -> 0 <= p.2 < round_up_pg (r_len r) ->
  (forall (b : N * Z) (gh : ghdr), s_groups st !! b = Some gh -> b.1 = p.1 -> ~ b.2 <= p.2 < b.2 + 9) -> 0 <= v <
  256 -> RMREP (wr8 p v st) (write_to_mem m (wa (r_base r + p.2)) [b8 v]).
(* rmrep's parts (each closed in the link by a projection of rmrep's body) *)
Hypothesis K_unmap_seqs : forall st m, RMREP st m -> u8arr segs m (s___malloc_context + 848) (unmap_seqs st).
Hypothesis K_ctxtail : forall st m, RMREP st m -> rw_cells segs m (s___malloc_context + 912) (ctx_tail_cells st).
(* theorems of the malloc kit; s_statics unfolded *)
Hypothesis K_rmrep_seq_read : forall (st : mstate) (m : word -> option byte) (a : word), RMREP st m -> a = wa
  (s___malloc_context + 912) -> ov_read_bytes segs m a 1 = Some [b8 (c_seq (ctx st))].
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
(* the malloc kit's theorem rmrep_set_mmap_counter (Plain/RMallocKit_A2.v, PlainUT/RMallocKit_A2.v) *)
Hypothesis K_rmrep_set_mmap_counter : forall (st : mstate) (m : word -> option byte) (v : Z), RMREP st m ->
  0 <= v < 2 ^ 32 ->
  RMREP (upd_ctx (set_mmap_counter v) st) (write_to_mem m (wa (s___malloc_context + 12)) (le4 (wz v))).

(* the context's head cells, written out (rctx_head_cells and rsecw unfolded), from K_ctxhead and K_rctx_head_eq *)
Lemma p9_ctxhead : forall st m, RMREP st m -> rw_cells segs m s___malloc_context
  [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
   C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st)));
   C8 (wz (c_avail_meta_count (ctx st))); C8 (wz (c_avail_meta_area_count (ctx st)));
   C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
   C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))].
Proof using segs s___malloc_context RMREP RCTXHEAD K_ctxhead K_rctx_head_eq.
  ltac2:(PinC.pin_clear [@segs; @s___malloc_context; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq]).
  intros st m MR. rewrite <- K_rctx_head_eq. exact (K_ctxhead st m MR).
Qed.
Lemma p9_ctx_frameW : forall (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)),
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
Local Ltac MachineStepsAndNumberGoals.Step.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments alloc_slot_items : simpl never.

(* the malloc kit's tactics rmchunk, rmeta_open, rmeta_close2 and rraw_store_finish0, over the Section's names and for
   evtF goals *)
Local Ltac rmchunk MR MSq CH :=
  pose proof (K_rmrep_meta_chunk _ _ _ MR MSq) as CH;
  rewrite ?meta_cells_put_meta in CH; unfold meta_cells in CH;
  rewrite ?get_meta_rec_put_same in CH;
  rewrite ?conc_put_meta, ?pw_put_meta in CH;
  cbn [m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen
       m_set_prev m_set_next m_set_mem m_set_avail m_set_freed] in CH;
  unfold pw in CH; cbn [oconc] in CH; unfold wz in CH.
Local Ltac rmeta_open cq MUq WMq :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(cq, cq + 40)]%Z mX) as MUq;
    pose proof (wmono_refl segs mX) as WMq end.
Local Ltac rmeta_close2 MRold MSq MUq WMq CH st' MRnew E1 E2 :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRnew : RMREP st' mX)
      by (eapply K_rmrep_put_meta_frame; [exact MRold | exact MSq | exact MUq | exact WMq |];
          eapply rw_cells_congr; [ | | | exact CH];
          [ unfold meta_cells; unfold pw; cbn [oconc m_prev m_next m_mem m_avail m_freed meta_word m_last_idx m_freeable m_sizeclass m_maplen m_set_prev m_set_next];
            unfold wz; rewrite ?E1, ?E2; cbn [oconc]; reflexivity
          | reflexivity | cbn; ftauto]);
    clear MUq WMq CH end.
Local Ltac rraw_store_finish0 A bs' MU WM SOK :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (munch_write _ _ mX A bs') in MU; [| lia | rewrite <- L; lia | rewrite <- L; cbn [inside]; lia];
    apply (wmono_write segs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv segs mX |- _ =>
      apply (mem_inv_store segs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.

(* RASlot_W2 *)
Lemma p9_ras_ret : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 :
  word)
    (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc (m0 m : word -> option byte) (W : list (Z * Z)) (junk : list byte) (st' : mstate) (lo : Z),
  RMREP st' m -> mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp + -144) (p9_rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  stk segs m lo (bv_unsigned sp + -144) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  munch ((bv_unsigned sp - 144, bv_unsigned sp) :: W)%Z m0 m -> wmono segs m0 m ->
  evt segs (fun ms' => exists (a1' a2' : word) m',
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v a0 a1' a2' a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10 s11 t3 t4 t5 t6)
              F (ret_pc rav) fc None m' (seg_rom segs)
      /\ munch ((bv_unsigned sp - 144, bv_unsigned sp) :: W)%Z m0 m' /\ wmono segs m0 m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp) /\ RMREP st' m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64
      s___stack_chk_guard) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x860)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard ZCA ZOK RMREP K_guard
  K_rmrep_transport_high.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @ZCA; @ZOK; @RMREP; @K_guard; @K_rmrep_transport_high]).
  intros until lo. intros MR' MI FR ST LO LOLE MU WM.
  apply (evtF_evt segs allF).
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_guard st' m MR') as GUARD.
  unfold p9_rta_frame in *. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m) as MUs. pose proof (wmono_refl segs m) as WMs.
  st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP st' mX)
      by (eapply K_rmrep_transport_high; [exact MR' | exact MUs | exact WMs | intros l h [E|[]]; inversion E; subst;
        atop_facts; lia]) end.
  clear MUs WMs.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. exact MR2.
Qed.

Section FIN.
Variables (st : mstate) (m : mem) (g : aptr) (mask : Z) (lo : Z).
Let G := conc st g.
Hypothesis MR : RMREP st m.
Hypothesis MSL : meta_slot st g.
Hypothesis MASK : 0 < mask < 2^32.
Hypothesis CLO : ATOP <= lo.

Lemma p9_rfin_walk :
  forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 gw : word)
         (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc junk,
  bv_unsigned gw = G ->
  rw_cells segs m (bv_unsigned sp + -144) (p9_rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  stk segs m lo (bv_unsigned sp + -144) -> lo <= bv_unsigned sp - 144 -> mem_inv segs m ->
  evt segs (fun ms' => exists (a1' a2' a3' : word) m' k,
      0 <= k < 32 /\ lowbit mask = 2 ^ k /\
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (wz k) a1' a2' a3' a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10 s11 t3 t4 t5 t6)
              F (ret_pc rav) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ RMREP (upd_meta g (m_set_avail (mask - lowbit mask)) st) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 s1 gw (wz (sxv mask)) a2 a3 a4 a5 a6 a7 s2 s3
      (Z_to_bv 64 s___stack_chk_guard) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x1a0)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_hi img_rw img_top ZCA ZOK ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock
  ZRG_s___malloc_context ZIMG RMREP rDB32 rdbi K_rDB32 K_guard K_rmrep_transport_high K_rmrep_put_meta_frame
  K_rmeta_chunk_facts K_rdebruijn_read K_rdbi_range K_mul_srliw27_sxv st m g mask lo MR MSL MASK CLO.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK; @ZRG_g___stack_chk_guard;
  @ZRG_s___stack_chk_guard; @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @RMREP; @rDB32; @rdbi; @K_rDB32;
  @K_guard; @K_rmrep_transport_high; @K_rmrep_put_meta_frame; @K_rmeta_chunk_facts; @K_rdebruijn_read; @K_rdbi_range;
  @K_mul_srliw27_sxv; @st; @m; @g; @mask; @lo; @MR; @MSL; @MASK; @CLO]).
  intros until junk. intros HG FR ST LO MI.
  apply (evtF_evt segs allF).
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40)]%Z m) as MU. pose proof (wmono_refl segs
    m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_rmeta_chunk_facts st m g MR MSL) as (CH & Gpos & GC & GI1 & GI2 & _). fold G in CH, Gpos, GC, GI1, GI2.
  unfold meta_cells in CH. rewrite <- HG in CH.
  destruct (lowbit_facts mask ltac:(lia)) as (k & Hk & LB).
  assert (P2 : 0 < 2 ^ k <= mask).
  { destruct (lowbit_nonzero mask ltac:(lia)) as (k' & Hk' & E & L). rewrite LB in E.
    apply Z.pow_inj_r in E; [|zg9|lia|lia]. subst k'. split; [apply Z.pow_pos_nonneg; zg9| exact L]. }
  assert (P32 : 2 ^ k < 2 ^ 32) by (apply Z.pow_lt_mono_r; zg9).
  pose proof (sxv_range mask) as RA. pose proof (sxv_range (2 ^ k)) as RK.
  pose proof (proj1 (Z.eqb_eq _ _) K_rDB32) as EDB.
  unfold p9_rta_frame in *. atop_facts.
  step. step. rewrite (p9_land_ones_bv (bv_swrap 32 _)), (Z.land_comm (bv_unsigned (wz (sxv mask)))). rewrite
    (negw_and_lowbit mask) by lia. rewrite LB.
  step. rewrite (wz_unsigned (sxv mask)), (wz_unsigned (sxv (2 ^ k))) by assumption. rewrite (swrap_word (sxv mask - sxv (2 ^ k))).
  pose proof (munch_refl [(G, G + 40)]%Z m) as MUg. pose proof (wmono_refl segs m) as WMg.
  step.
  lazymatch goal with H : rw_cells segs ?mc (bv_unsigned gw) ?cs |- _ =>
    apply (rw_cells_congr segs mc (bv_unsigned gw) cs
             (meta_cells st (m_set_avail (mask - lowbit mask) (get_meta_rec st g)))) in H;
    [| unfold meta_cells; cbn [cells_bytes cbytes m_prev m_next m_mem m_avail m_freed m_set_avail]; rewrite LB, (le4_avail_sub mask (2 ^ k)) by lia; reflexivity
     | reflexivity | cbn; tauto ];
    rewrite HG in H;
    pose proof (K_rmrep_put_meta_frame st m mc g _ MR MSL MUg WMg H) as MR1; rewrite <- upd_meta_put in MR1; clear H MUg
      WMg
  end.
  step. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?wz_unsigned in K0 by assumption. pose proof (proj1 (sxv_zero (2 ^ k) ltac:(lia)) K0). lia. }
  clear K0.
  step. step. rewrite (p9_land_ones_bv (bv_swrap 32 _)), (Z.land_comm (bv_unsigned (wz (sxv mask)))). rewrite
    (negw_and_lowbit mask) by lia. rewrite LB.
  step. step. rewrite <- EDB.
  step. step. step. change (Z.land rDB32 18446744073709551615) with rDB32. rewrite (p9_land_ones_bv (_ * rDB32)),
    (K_mul_srliw27_sxv k) by lia.
  pose proof (K_rdbi_range k) as DR.
  step. step. rewrite ?(unsigned_lit (rdbi k)) by lia.
  lazymatch goal with HI : mem_inv segs ?mc |- _ => pose proof (K_rdebruijn_read mc k HI ltac:(lia)) as DBR end.
  step. rewrite ?zxb_b8, ?b8_unsigned, ?(wz_unsigned k) by lia. clear DBR.
  step.
  rewrite ?LB in MR1.
  apply evt_evtF_allF.
  eapply evt_mono.
  { eapply (p9_ras_ret sp gp tp t0 t1 t2 s0 s1 _ _ _ _ a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ s9v s8v
    s7v s6v s5v s4v s3v s2v s1v s0v rav F fc m _ _ junk _ lo);
      [exact MR1 | assumption | exact FR | exact ST | atop_facts; lia | lia | exact MU | exact WM]. }
  cbv beta. intros ms' (a1' & a2' & m' & -> & MU' & WM' & MI' & ST' & MR').
  do 4 eexists. exists k. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
Qed.
End FIN.

Section ENTRY.
Variables (st : mstate) (m : mem) (sc : Z) (lo : Z).
Hypothesis MR : RMREP st m.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CLO : ATOP <= lo.
Hypothesis AMS : forall g, active st sc = Some g -> meta_slot st g.

Lemma p9_ras_entry_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  a0 = Z_to_bv 64 sc ->
  stk segs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 144 -> mem_inv segs m ->
  evt segs (fun ms' => exists (a1' : word) m' junk,
      ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 CAN a1' (pw st (active st sc)) a3 a4 a5 a6 a7
                   a1 s3 (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) (Z_to_bv 64
                     s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (match active st sc with None => (za + 0x1e0) | Some _ => (za + 0x64) end)) fc None m'
                (seg_rom segs)
      /\ rw_cells segs m' (bv_unsigned sp + -144) (p9_rta_frame junk s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ stk segs m' lo (bv_unsigned sp + -144)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ RMREP st m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZIMG ZORD RMREP K_guard
  K_got K_rmrep_transport_high K_rmrep_active_read K_rmeta_slot_bounds st m sc lo MR SC CLO AMS.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard; @ZIMG; @ZORD; @RMREP; @K_guard; @K_got; @K_rmrep_transport_high;
  @K_rmrep_active_read; @K_rmeta_slot_bounds; @st; @m; @sc; @lo; @MR; @SC; @CLO; @AMS]).
  intros until fc. intros HA ST LO MI. subst a0.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_got st m MR) as G4. pose proof (K_guard st m MR) as G5. unfold wz in G4.
  atop_facts.
  apply (evtF_evt segs allF).
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  step. carve_frame 144%nat ST. step. step. step. step. step. step. step. step. step. step. step.
  step. step. step. step. step. step. step. step. step. step.
  rewrite ?(unsigned_lit sc), ?Z.shiftl_mul_pow2 by zg9. change (2 ^ 3) with 8.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR1 : RMREP st mX) by (eapply (K_rmrep_transport_high st m mX); [exact MR| exact MU| exact WM| intros lo'
      hi' [E|[]]; inversion E; atop_facts; lia]) end.
  pose proof (K_rmrep_active_read st _ sc (wa (s___malloc_context + 80 + 8 * sc)) MR1 SC eq_refl) as RDA.
  step. clear RDA.
  step.
  replace (s___malloc_lock + sc * 8 + 88) with (s___malloc_context + 80 + 8 * sc) by lia.
  replace (s___malloc_lock + sc * 8) with (s___malloc_lock + 8 * sc) by lia.
  lazymatch goal with H : rw_cells segs _ (bv_unsigned sp + -144) (CB 48 ?j :: _) |- _ => set (junk48 := j) in H;
    clearbody junk48; rename H into FR end.
  step. if_cases K; zify_cond K.
  - destruct (active st sc) as [g|] eqn:HA.
    { exfalso. pose proof (K_rmeta_slot_bounds st m g MR (AMS g eq_refl)) as (Gpos & GC & _).
      unfold pw, wz in K; cbn [oconc] in K. rewrite ?unsigned_lit in K by lia. lia. }
    apply evtF_done. do 3 eexists. split; [reflexivity|]. split; [exact FR|].
    repeat match goal with |- _ /\ _ => split; [assumption|] end. assumption.
  - destruct (active st sc) as [g|] eqn:HA.
    2:{ exfalso. apply K. reflexivity. }
    apply evtF_done. do 3 eexists. split; [reflexivity|]. split; [exact FR|].
    repeat match goal with |- _ /\ _ => split; [assumption|] end. assumption.
Qed.
End ENTRY.

Section T1.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Hypothesis MR : RMREP st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis AVR : 0 <= m_avail mr < 2^32.
Hypothesis FRR : 0 <= m_freed mr < 2^32.

Definition p9_rt1_regs (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64
    (s___malloc_context + 80 + 8 * sc))
      (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6.

Lemma p9_rt1_fin_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr <> 0 -> mem_inv segs m ->
  evt segs (fun ms' =>
      ms' = MS (p9_rt1_regs ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) (wz (sxv (m_avail mr))) (Z_to_bv 64 G) a3 a4 a5 a6 a7
        s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x1a0)) fc None m (seg_rom segs))
    (MS (p9_rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x64)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_top ZCA ZOK RMREP K_rmeta_slot_bounds K_rmrep_meta_chunk st m g sc MR MSL AVR.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_top; @ZCA; @ZOK; @RMREP; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @st; @m; @g; @sc; @MR; @MSL; @AVR]).
  intros until fc. intros AVNZ MI. unfold p9_rt1_regs.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  atop_facts.
  rmchunk MR MSL CH. fold mr G in CH. fold G in CH.
  pose proof (sxv_range (m_avail mr)) as RA.
  apply (evtF_evt segs allF). step. rewrite sx32_wz_sxv by lia.
  step. if_cases K; zify_cond K; rewrite ?(wz_unsigned (sxv (m_avail mr))), ?unsigned_lit in K by lia.
  { exfalso. apply AVNZ. apply (proj1 (sxv_zero (m_avail mr) AVR)). exact K. }
  step. step.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_rt1_deq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr = 0 -> m_freed mr = 0 -> mem_inv segs m ->
  evt segs (fun ms' =>
      ms' = MS (p9_rt1_regs ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) (wz 0) (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9
        s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x88)) fc None m (seg_rom segs))
    (MS (p9_rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x64)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_top ZCA ZOK RMREP K_rmeta_slot_bounds K_rmrep_meta_chunk st m g sc MR MSL.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_top; @ZCA; @ZOK; @RMREP; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @st; @m; @g; @sc; @MR; @MSL]).
  intros until fc. intros AV0 FR0 MI. unfold p9_rt1_regs.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  atop_facts.
  rmchunk MR MSL CH. fold mr G in CH. fold G in CH. rewrite AV0, FR0 in CH.
  apply (evtF_evt segs allF). step. rewrite sx32_wz_sxv by zg9. change (sxv 0) with 0.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  step. rewrite sx32_wz_sxv by zg9. change (sxv 0) with 0. step.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  apply evtF_done. unfold pw, wz. reflexivity.
Qed.

Lemma p9_rt1_next_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_avail mr = 0 -> m_freed mr <> 0 -> mem_inv segs m ->
  evt segs (fun ms' => exists m',
      ms' = MS (p9_rt1_regs ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) (wz (sxv (m_freed mr))) (Z_to_bv 64 G) a3 a4 a5
        a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0xc8)) fc None m' (seg_rom segs)
      /\ munch [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8)]%Z m m' /\ wmono segs m m' /\
        mem_inv segs m'
      /\ RMREP (set_active sc (m_next mr) st) m')
    (MS (p9_rt1_regs ra sp gp tp t0 t1 t2 s1 a0 a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x64)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP K_actives
  K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_set_active st m g sc MR MSL SC FRR.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @K_actives; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @K_rmrep_set_active; @st; @m; @g; @sc; @MR; @MSL; @SC; @FRR]).
  intros until fc. intros AV0 FRNZ MI. unfold p9_rt1_regs.
  pose proof (munch_refl [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8)]%Z m) as MU. pose
    proof (wmono_refl segs m) as WM.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  atop_facts.
  rmchunk MR MSL CH. fold mr G in CH. fold G in CH. rewrite AV0 in CH.
  pose proof (sxv_range (m_freed mr)) as RF.
  apply (evtF_evt segs allF). step. rewrite sx32_wz_sxv by zg9. change (sxv 0) with 0.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  step. rewrite sx32_wz_sxv by lia. step.
  step. if_cases K; zify_cond K; rewrite ?(wz_unsigned (sxv (m_freed mr))), ?unsigned_lit in K by lia.
  { exfalso. apply FRNZ. apply (proj1 (sxv_zero (m_freed mr) FRR)). exact K. } clear K.
  clear CH.
  pose proof (K_actives _ _ MR) as ACTS.
  pose proof (u64arr_store_ok segs _ _ (actives st) sc (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear ACTS.
  st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_active st mX sc (m_next mr) MR SC) as MR2; idtac end.
  rraw_store_finish0 (s___malloc_context + 80 + 8 * sc) (le8 (pw st (m_next mr))) MU WM SOK.
  step.
  apply evtF_done. eexists. split; [unfold pw, wz; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact MR2].
Qed.
End T1.

Section DEQ.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Hypothesis MR : RMREP st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis HA : active st sc = Some g.
Hypothesis AV0 : m_avail mr = 0.
Hypothesis FR0 : m_freed mr = 0.

Lemma p9_rdeq_self_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  m_next mr = Some g -> mem_inv segs m ->
  evt segs (fun ms' => exists m',
      ms' = MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (wz 0) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4
        t5 t6)
              F (Z_to_bv 64 (za + 0x1e0)) fc None m' (seg_rom segs)
      /\ munch [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8); (G, G + 40)]%Z m m' /\ wmono
        segs m m' /\ mem_inv segs m'
      /\ RMREP (put_meta g (clr mr) (set_active sc None st)) m')
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11
      t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x88)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP K_actives
  K_rmrep_active_read K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_set_active K_rmrep_put_meta_frame st m g sc MR MSL
  SC.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @K_actives; @K_rmrep_active_read;
  @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_set_active; @K_rmrep_put_meta_frame; @st; @m; @g; @sc; @MR; @MSL;
  @SC]).
  intros until fc. intros GN MI. unfold p9_rt1_regs. rewrite GN. unfold pw. cbn [oconc]. fold G. unfold wz.
  pose proof (munch_refl [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8); (G, G + 40)]%Z m) as
    MU. pose proof (wmono_refl segs m) as WM.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  atop_facts.
  apply (evtF_evt segs allF). step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  step.
  pose proof (K_actives _ _ MR) as ACTS.
  pose proof (u64arr_store_ok segs _ _ (actives st) sc (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear ACTS.
  st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_active st mX sc None MR SC) as MR1; idtac end.
  rraw_store_finish0 (s___malloc_context + 80 + 8 * sc) (le8 (pw st None)) MU WM SOK.
  set (st1 := set_active sc None st) in MR1.
  assert (MS1 : meta_slot st1 g) by (apply meta_slot_set_active; exact MSL).
  rmeta_open G MUg WMg.
  rmchunk MR1 MS1 CH. change (conc st1 g) with G in CH. change (get_meta_rec st1 g) with mr in CH.
  st1. st1.
  rmeta_close2 MR1 MS1 MUg WMg CH (put_meta g (clr mr) st1) MR2 GN GN.
  pose proof (K_rmrep_active_read _ _ sc (wa (s___malloc_context + 80 + 8 * sc)) MR2 SC eq_refl) as RDA.
  change (active _ sc) with (active st1 sc) in RDA. unfold st1 in RDA. rewrite active_set_active, Z.eqb_refl in RDA.
  step. clear RDA. unfold pw. cbn [oconc]. unfold wz.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  apply evtF_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact MR2].
Qed.

Lemma p9_rdeq_other_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (nx pv : aptr),
  m_next mr = Some nx -> m_prev mr = Some pv -> nx <> g -> pv <> g -> meta_slot st nx -> meta_slot st pv ->
  mem_inv segs m ->
  let st1 := put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st in
  let st2 := put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1 in
  let st3 := set_active sc (Some nx) st2 in
  let st4 := put_meta g (clr mr) st3 in
  evt segs (fun ms' => exists (a1' : word) m',
      ms' = MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st nx)) a1' (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3
        s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0xc8)) fc None m' (seg_rom segs)
      /\ munch [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8); (G, G + 40); (conc st pv, conc
        st pv + 40); (conc st nx, conc st nx + 40)]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ RMREP st4 m')
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (pw st (m_next mr)) a1 (Z_to_bv 64 G) a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11
      t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x88)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP K_actives
  K_rmrep_active_read K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_set_active K_rmrep_put_meta_frame K_rconc_meta_inj
  st m g sc MR MSL SC HA.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @K_actives; @K_rmrep_active_read;
  @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_set_active; @K_rmrep_put_meta_frame; @K_rconc_meta_inj; @st; @m;
  @g; @sc; @MR; @MSL; @SC; @HA]).
  intros until pv. intros GN GP NEn NEp MSn MSp MI st1 st2 st3 st4. unfold p9_rt1_regs. rewrite GN. unfold pw. cbn
    [oconc]. fold G. unfold wz.
  pose proof (munch_refl [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8); (G, G + 40); (conc
    st pv, conc st pv + 40); (conc st nx, conc st nx + 40)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (K_rmeta_slot_bounds st m nx MR MSn) as (Npos & NC & NI & _ & _).
  pose proof (K_rmeta_slot_bounds st m pv MR MSp) as (Ppos & PC & PI & _ & _).
  assert (NEG : conc st nx <> G) by (intros E; apply NEn; eapply K_rconc_meta_inj; [exact MR| exact MSL| exact MSn|
    exact E]).
  atop_facts.
  apply (evtF_evt segs allF). step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. apply NEG.
    exact K. } clear K.
  rmchunk MR MSL CH. fold mr G in CH. fold G in CH. rewrite GN, GP in CH. cbn [oconc] in CH.
  step. clear CH.
  rmeta_open (conc st pv) MUp WMp.
  rmchunk MR MSp CH.
  st1.
  rmeta_close2 MR MSp MUp WMp CH st1 MR1 GP GN.
  assert (MSg1 : meta_slot st1 g) by (apply meta_slot_put_meta; exact MSL).
  assert (MSn1 : meta_slot st1 nx) by (apply meta_slot_put_meta; exact MSn).
  rmchunk MR1 MSg1 CH. unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
  fold mr in CH. rewrite GN, GP in CH. cbn [oconc] in CH. fold G in CH.
  step. step. clear CH.
  rmeta_open (conc st nx) MUn WMn.
  rmchunk MR1 MSn1 CH.
  st1.
  rmeta_close2 MR1 MSn1 MUn WMn CH st2 MR2 GP GN.
  assert (MSg2 : meta_slot st2 g) by (apply meta_slot_put_meta; exact MSg1).
  pose proof (K_rmrep_active_read st2 _ sc (wa (s___malloc_context + 80 + 8 * sc)) MR2 SC eq_refl) as RDA.
  change (active st2 sc) with (active st sc) in RDA. rewrite HA in RDA.
  step. clear RDA. unfold pw. cbn [oconc]. change (conc st2 g) with G. unfold wz.
  step. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. } clear K.
  rmchunk MR2 MSg2 CH. unfold st2 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEn; symmetry; exact E).
  unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
  fold mr in CH. rewrite GN, GP in CH. cbn [oconc] in CH. fold G in CH.
  step. clear CH. step.
  pose proof (K_actives _ _ MR2) as ACTS.
  pose proof (u64arr_store_ok segs _ _ (actives st2) sc (wa (s___malloc_context + 80 + 8 * sc)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear ACTS.
  st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_active st2 mX sc (Some nx) MR2 SC) as MR3; idtac end.
  rraw_store_finish0 (s___malloc_context + 80 + 8 * sc) (le8 (pw st2 (Some nx))) MU WM SOK.
  fold st3 in MR3.
  assert (MSg3 : meta_slot st3 g) by (apply meta_slot_set_active; exact MSg2).
  rmeta_open G MUg WMg.
  rmchunk MR3 MSg3 CH. change (conc st3 g) with G in CH.
  replace (get_meta_rec st3 g) with mr in CH.
  2:{ unfold st3, st2, st1. rewrite rec_set_active. rewrite (get_meta_rec_put_other _ nx) by (intros E; apply NEn; symmetry; exact E). rewrite (get_meta_rec_put_other _ pv) by (intros E; apply NEp; symmetry; exact E). reflexivity. }
  rewrite GN, GP in CH. cbn [oconc] in CH.
  st1. st1.
  rmeta_close2 MR3 MSg3 MUg WMg CH st4 MR4 GN GN.
  pose proof (K_rmrep_active_read _ _ sc (wa (s___malloc_context + 80 + 8 * sc)) MR4 SC eq_refl) as RDA.
  change (active st4 sc) with (active st3 sc) in RDA. unfold st3 in RDA. rewrite active_set_active, Z.eqb_refl in RDA.
  step. clear RDA. unfold pw. cbn [oconc]. change (conc st4 nx) with (conc st nx). unfold wz.
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. lia. } clear K.
  apply evtF_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact MR4].
Qed.
End DEQ.

Section M.
Variables (st : mstate) (m : mem) (g : aptr) (sc : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Let p9_f := m_freed mr.
Hypothesis MR : RMREP st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis FRR : 0 <= p9_f < 2^32.
Hypothesis MW : mw_ok mr.

Lemma p9_rm_act_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  full_skip st g = false -> mem_inv segs m ->
  evt segs (fun ms' => exists (a1' a2' : word),
      ms' = MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1' a2' (wz (sxv p9_f)) (Z_to_bv 64 2) a5 a6 a7 s2
        s3
        s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0xf4)) fc None m (seg_rom segs))
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0xc8)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_top ZCA ZOK RMREP K_rmeta_slot_bounds K_rmrep_meta_chunk st m g sc MR MSL FRR MW.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_top; @ZCA; @ZOK; @RMREP; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @st; @m; @g; @sc; @MR; @MSL; @FRR; @MW]).
  intros until fc. intros NSK MI. unfold p9_rt1_regs.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  pose proof (MallocKit_A3.mask_upto_range (m_last_idx mr) ltac:(lia)) as MUR.
  atop_facts.
  rmchunk MR MSL CH. fold mr G in CH. fold G in CH. fold p9_f in CH.
  pose proof (sxv_range p9_f) as RF. pose proof (sxv_range (mask_upto (m_last_idx mr))) as RM.
  apply (evtF_evt segs allF). step. rewrite sx32_wz_sxv by lia. step. step. rewrite ?(unsigned_lit (meta_word mr)) by
    lia. rewrite (meta_word_freeable mr MW). step.
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  { apply evtF_done. do 2 eexists. reflexivity. }
  step. rewrite ?(unsigned_lit (meta_word mr)) by lia.
  rewrite (F_malloc_free.sllw2_word (meta_word mr)) by lia. rewrite (meta_word_mod32 mr MW).
  step. rewrite addiw_m1_word. change (2 ^ (m_last_idx mr + 1) - 1) with (mask_upto (m_last_idx mr)).
  step. if_cases K2; zify_cond K2; rewrite ?wz_unsigned, ?unsigned_lit in K2 by lia.
  { apply evtF_done. do 2 eexists. reflexivity. }
  exfalso. unfold full_skip in NSK. fold mr p9_f in NSK.
  assert (E : p9_f = mask_upto (m_last_idx mr)) by (apply sxv_inj; [lia|lia|exact K2]).
  rewrite E, Z.eqb_refl in NSK. cbn [andb] in NSK. apply Bool.negb_false_iff in NSK. apply Z.eqb_eq in NSK. lia.
Qed.

Lemma p9_rm_skip_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (mn : aptr),
  full_skip st g = true -> m_next mr = Some mn -> meta_slot st mn ->
  0 <= m_freed (get_meta_rec st mn) < 2^32 -> mem_inv segs m ->
  evt segs (fun ms' => exists (a1' a2' : word) m',
      ms' = MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st mn)) a1' a2' (wz (sxv (m_freed (get_meta_rec
        st mn)))) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0xf4)) fc None m' (seg_rom segs)
      /\ munch [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8)]%Z m m' /\ wmono segs m m' /\
        mem_inv segs m'
      /\ RMREP (set_active sc (Some mn) st) m')
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0xc8)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP K_actives
  K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_set_active st m g sc MR MSL SC FRR MW.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @K_actives; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @K_rmrep_set_active; @st; @m; @g; @sc; @MR; @MSL; @SC; @FRR; @MW]).
  intros until mn. intros FSK GN MSn FNR MI. unfold p9_rt1_regs.
  pose proof (munch_refl [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8)]%Z m) as MU. pose
    proof (wmono_refl segs m) as WM.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (K_rmeta_slot_bounds st m mn MR MSn) as (Npos & NC & NI & _ & _).
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & SCR & ML).
  pose proof (MallocKit_A3.mask_upto_range (m_last_idx mr) ltac:(lia)) as MUR.
  unfold full_skip in FSK. fold mr p9_f in FSK. apply andb_prop in FSK. destruct FSK as [FEQ FBNZ].
  apply Z.eqb_eq in FEQ. apply Bool.negb_true_iff in FBNZ. apply Z.eqb_neq in FBNZ.
  atop_facts.
  rmchunk MR MSL CH. fold mr G in CH. fold G in CH. fold p9_f in CH. rewrite GN in CH. cbn [oconc] in CH.
  pose proof (sxv_range p9_f) as RF. pose proof (sxv_range (mask_upto (m_last_idx mr))) as RM.
  apply (evtF_evt segs allF). step. rewrite sx32_wz_sxv by lia. step. step. rewrite ?(unsigned_lit (meta_word mr)) by
    lia. rewrite (meta_word_freeable mr MW). step.
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. lia. } clear K.
  step. rewrite ?(unsigned_lit (meta_word mr)) by lia.
  rewrite (F_malloc_free.sllw2_word (meta_word mr)) by lia. rewrite (meta_word_mod32 mr MW).
  step. rewrite addiw_m1_word. change (2 ^ (m_last_idx mr + 1) - 1) with (mask_upto (m_last_idx mr)).
  step. if_cases K2; zify_cond K2; rewrite ?wz_unsigned, ?unsigned_lit in K2 by lia. { exfalso. apply K2. rewrite FEQ. reflexivity. } clear K2.
  step. clear CH.
  pose proof (K_actives _ _ MR) as ACTS.
  pose proof (u64arr_store_ok segs _ _ (actives st) sc (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear ACTS.
  st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_active st mX sc (Some mn) MR SC) as MR2; idtac end.
  rraw_store_finish0 (s___malloc_context + 80 + 8 * sc) (le8 (pw st (Some mn))) MU WM SOK.
  assert (MSn2 : meta_slot (set_active sc (Some mn) st) mn) by (apply meta_slot_set_active; exact MSn).
  rmchunk MR2 MSn2 CH. rewrite rec_set_active, conc_set_active in CH.
  step. rewrite sx32_wz_sxv by lia.
  apply evtF_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact MR2].
Qed.
End M.

Section AVZ.
Variables (st : mstate) (m : mem) (g b : aptr) (gh : ghdr) (sc0 : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Let p9_f := m_freed mr.
Let ai := g_active_idx gh.
Let act := mask_upto ai.
Let mask := Z.land p9_f act.
Let st4 := upd_meta g (fun r => m_set_avail (Z.land p9_f act) (m_set_freed (Z.ldiff p9_f act) r)) st.
Let st5 := decay_bounces (m_sizeclass mr) st4.
Hypothesis MR : RMREP st m.
Hypothesis MSL : meta_slot st g.
Hypothesis AV0 : m_avail mr = 0.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hgh : (s_groups st) !! b = Some gh.
Hypothesis AI : 0 <= ai <= 31.
Hypothesis FR32 : 0 <= p9_f < 2^32.
Hypothesis MW : mw_ok mr.
Hypothesis MASK : mask <> 0.
Hypothesis BNC : forall i, 0 <= bounces st i < 256.
Hypothesis SC0 : 0 <= sc0 < 48.

Lemma p9_ravz_pre_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 gw : word) F fc,
  bv_unsigned gw = G -> mem_inv segs m ->
  evt segs (fun ms' =>
      ms' = MS (p9_rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x128)) fc None m (seg_rom segs))
    (MS (p9_rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x11c)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_top ZCA ZOK RMREP K_rmeta_slot_bounds K_rmrep_meta_chunk st m g sc0 MR MSL AV0.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_top; @ZCA; @ZOK; @RMREP; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @st; @m; @g; @sc0; @MR; @MSL; @AV0]).
  intros until fc. intros HG MI. unfold p9_rt1_regs.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  atop_facts.
  rmchunk MR MSL CH. fold mr in CH. rewrite AV0 in CH. fold G in CH. rewrite <- HG in CH.
  apply (evtF_evt segs allF). step. step. if_cases K0; zify_cond K0. 2:{ exfalso. apply K0. reflexivity. }
  apply evtF_done. reflexivity.
Qed.

Lemma p9_ravz_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 gw : word) F fc,
  bv_unsigned gw = G -> mem_inv segs m ->
  evt segs (fun ms' => exists (a2' a3' a4' a5' a6' a7' : word) m',
      ms' = MS (p9_rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw (wz (sxv mask)) a2' a3' a4' a5' a6' a7' s2 s3 s8 s9 s10 s11
        t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x1a0)) fc None m' (seg_rom segs)
      /\ munch [(G, G + 40); (s___malloc_context + 880, s___malloc_context + 912)]%Z m m' /\ wmono segs m m' /\ mem_inv
        segs m'
      /\ RMREP st5 m')
    (MS (p9_rt1_regs sc0 ra sp gp tp t0 t1 t2 s1 gw a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x128)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s___malloc_lock
  ZRG_s___malloc_context ZIMG ZORD RMREP K_bouncess K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame
  K_rmrep_group_read K_rmrep_bounces_read K_rmrep_set_bounce st m g b gh sc0 MR MSL AV0 Hmem Hgh AI FR32 MW MASK BNC
  SC0.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_g___stack_chk_guard; @ZRG_s___stack_chk_guard; @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD;
  @RMREP; @K_bouncess; @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rmrep_group_read;
  @K_rmrep_bounces_read; @K_rmrep_set_bounce; @st; @m; @g; @b; @gh; @sc0; @MR; @MSL; @AV0; @Hmem; @Hgh; @AI; @FR32; @MW;
  @MASK; @BNC; @SC0]).
  intros until fc. intros HG MI. unfold p9_rt1_regs.
  pose proof (munch_refl [(G, G + 40); (s___malloc_context + 880, s___malloc_context + 912)]%Z m) as MU. pose proof
    (wmono_refl segs m) as WM.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & G4 & G24). fold G in Gpos, GC, GI, G4, G24.
  pose proof (meta_word_range _ MW) as MWR.
  assert (AL4 : (bv_unsigned gw + 28) mod 4 = 0) by (rewrite HG; clear -G4; Z.div_mod_to_equations; lia).
  clear G4 G24.
  atop_facts.
  rmchunk MR MSL CH. fold mr in CH. rewrite AV0, Hmem in CH. cbn [oconc] in CH. fold G in CH. rewrite <- HG in CH. fold
    p9_f in CH.
  apply (evtF_evt segs allF). step.
  destruct (K_rmrep_group_read st _ b gh MR Hgh) as (_ & w8 & RD8 & L8). unfold wa in RD8.
  pose proof (bv_unsigned_in_range _ w8) as W8R. change (bv_modulus 8) with 256 in W8R.
  step.
  step. step.
  assert (W8M : bv_unsigned w8 mod 32 = ai).
  { unfold ai. rewrite <- L8. change 31 with (Z.ones 5). rewrite Z.land_ones by zg9. reflexivity. }
  rewrite (F_malloc_free.sllw2_word (bv_unsigned w8)) by lia. rewrite W8M.
  set (y := 2 ^ (ai + 1)).
  step. step. rewrite negw_word.
  pose proof (sxv_range p9_f) as RF. pose proof (sxv_range (- y)) as RY. pose proof (sxv_range (y - 1)) as RY1.
  step. rewrite sx32_wz_sxv by lia.
  step. rewrite ?(wz_unsigned (sxv _)) by (apply sxv_range). rewrite sxv_land.
  clear CH. rmeta_open G MUa WMa. rewrite <- HG in MUa.
  rmchunk MR MSL CH. fold mr in CH. rewrite AV0, Hmem in CH. cbn [oconc] in CH. fold G in CH. rewrite <- HG in CH. fold
    p9_f in CH.
  step. rewrite ?sx32_wz_sxv by lia.
  step. if_false.
  step.
  step. if_false.
  step. rewrite ?sextw_sxv, ?sextw_sxv', ?sextw_sxv0, ?sextw_sxv1. step. if_false.
  step. rewrite addiw_m1_word.
  step. rewrite ?(wz_unsigned (sxv _)) by (apply sxv_range). rewrite sxv_land.
  step.
  assert (AI31 : Z.land ai 31 = ai).
  { change 31 with (Z.ones 5). rewrite Z.land_ones by zg9. apply Z.mod_small. lia. }
  assert (ACT : act = y - 1) by (unfold act, mask_upto, y; reflexivity).
  assert (E1 : Z.land p9_f (- y) = Z.ldiff p9_f (y - 1)) by (unfold y; apply land_neg_pow2; lia).
  assert (Ypos : 0 < y) by (unfold y; apply Z.pow_pos_nonneg; zg9).
  pose proof (land_upper p9_f (y - 1) ltac:(lia) ltac:(lia)) as R1.
  pose proof (ldiff_le p9_f (y - 1) ltac:(lia) ltac:(lia)) as R2.
  pose proof (Z.ldiff_nonneg p9_f (y - 1)) as R3.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) => assert (MR4 : RMREP st4 mX) end.
  { rewrite HG in MUa, CH. unfold st4. rewrite upd_meta_put, ACT. eapply K_rmrep_put_meta_frame; [exact MR | exact MSL |
    exact MUa | exact WMa |].
    eapply rw_cells_congr; [ | | | exact CH]; [ | reflexivity | cbn; tauto].
    unfold meta_cells, pw. cbn [cells_bytes cbytes m_prev m_next m_mem m_avail m_freed m_set_avail m_set_freed oconc].
    rewrite meta_word_upd_af. fold mr p9_f. rewrite Hmem, E1. cbn [oconc]. rewrite !le4_sxv by lia. reflexivity. }
  clear MUa WMa.
  step. if_cases K1; zify_cond K1.
  2:{ exfalso. apply MASK. unfold mask. rewrite ACT. apply (proj1 (sxv_zero (Z.land p9_f (y - 1)) ltac:(lia))).
      rewrite ?wz_unsigned in K1 by (apply sxv_range). first [exact K1 | change 18446744073709551615 with (Z.ones 64) in
        K1; rewrite Z.land_ones in K1 by zg9; rewrite Z.mod_small in K1 by apply sxv_range; exact K1]. }
  clear K1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (HRW : ov_read_bytes segs mX (wa (bv_unsigned gw + 32)) 4 = Some (le4 (Z_to_bv 64 (meta_word mr))))
      by (destruct CH as [[_ B] _]; rewrite (bytes_at_ov_read segs mX (bv_unsigned gw) _ 32 4 B) by (cbn; zg9);
        reflexivity) end.
  step. step. step.
  rewrite p9_land_ones_bv, (p9_lw_slli52_srli58_sc mr MW).
  pose proof MW as (_ & _ & SCR & _). fold mr in SCR.
  set (sc := m_sizeclass mr) in *.
  step. step. step. if_cases K2; zify_cond K2; change 18446744073709551615 with (Z.ones 64) in K2; rewrite Z.land_ones
    in K2 by zg9.
  -
    assert (NR : (7 <=? sc) && (sc <? 39) = false).
    { destruct (Z.lt_ge_cases sc 7); [apply Bool.andb_false_intro1; apply Z.leb_gt; lia|].
      apply Bool.andb_false_intro2. apply Z.ltb_ge. rewrite Z.mod_small in K2 by lia. lia. }
    apply evtF_done. cbv beta. do 7 eexists. split; [rewrite <- ACT; reflexivity|].
    split; [rewrite ?HG in MU; exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold st5. rewrite decay_bounces_eq. fold sc. rewrite NR. cbn [andb]. exact MR4.
  -
    assert (SC7 : 7 <= sc) by (destruct (Z.le_gt_cases 7 sc); [assumption| exfalso; clear -K2 H SCR; Z.div_mod_to_equations; lia]).
    rewrite Z.mod_small in K2 by lia.
    assert (IR : (7 <=? sc) && (sc <? 39) = true) by (apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    step.
    pose proof (K_rmrep_bounces_read st4 _ (sc - 7) (wa (s___malloc_context + 880 + (sc - 7))) MR4 ltac:(lia) eq_refl)
      as RDB.
    change (bounces st4 (sc - 7)) with (bounces st (sc - 7)) in RDB.
    pose proof (BNC (sc - 7)) as BR.
    step. rewrite ?zxb_b8 by lia.
    step. if_cases K3; zify_cond K3; rewrite ?(wz_unsigned (bounces st (sc - 7))), ?unsigned_lit, ?b8_unsigned in K3 by
      lia.
    +
      apply evtF_done. cbv beta. do 7 eexists. split; [rewrite <- ACT; reflexivity|].
      split; [rewrite ?HG in MU; exact MU|]. split; [exact WM|]. split; [assumption|].
      unfold st5. rewrite decay_bounces_eq. fold sc. rewrite IR. change (bounces st4 (sc - 7)) with (bounces st (sc - 7)).
      replace (bounces st (sc - 7) =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [andb negb]. exact MR4.
    +
      step. rewrite ?(wz_unsigned (bounces st (sc - 7))) by lia.
      pose proof (K_bouncess _ _ MR4) as X5.
      pose proof (u8arr_store_ok segs _ _ _ (sc - 7) (Z_to_bv 64 (s___malloc_lock + (sc + -7) + 888)) X5
                    ltac:(rewrite bouncess_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear X5 RDB.
      st1.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
        pose proof (K_rmrep_set_bounce st4 mX (sc - 7) (bounces st (sc - 7) - 1) MR4 ltac:(lia)) as MR5; idtac end.
      rraw_store_finish0 (s___malloc_context + 880 + (sc - 7)) [b8 (bounces st (sc - 7) - 1)] MU WM SOK.
      apply evtF_done. cbv beta. do 7 eexists. split; [rewrite <- ACT; reflexivity|].
      split; [rewrite ?HG in MU; exact MU|].
      split; [exact WM|]. split; [assumption|].
      unfold st5. rewrite decay_bounces_eq. fold sc. rewrite IR. change (bounces st4 (sc - 7)) with (bounces st (sc - 7)).
      replace (bounces st (sc - 7) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb negb]. exact MR5.
Qed.
End AVZ.

Section SPANLOOP.
Variables (size : Z).
Hypothesis SZ : 16 <= size < 2^20.

Lemma p9_rspan_loop_walk : forall (F : nat) (c span : Z)
    (ra sp gp tp t1 t2 s0 s1 a0 a1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc m,
  0 <= c -> 0 <= span -> span + size * (Z.of_nat F + 2) < 2^31 -> c + 1 + Z.of_nat F < 2^31 ->
  span_exit F span size = true -> mem_inv segs m ->
  evt segs (fun ms' => exists (t0' t1' a6' : word),
      ms' = MS (mkR ra sp gp tp t0' t1' t2 s0 s1 a0 a1 a2 a3 (wz (span_loop F (c + 1) span size)) (wz size) a6' (Z_to_bv 64 4096) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x530)) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp (wz span) t1 t2 s0 s1 a0 a1 a2 a3 (wz c) (wz size) (wz (span + size - 1)) (Z_to_bv 64 4096) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 (za + 0x51c)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK size SZ.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @size; @SZ]).
  induction F as [|F IH]; intros until m; intros C0 S0 SB CB EX MI; [discriminate|].
  cbn [span_exit] in EX. cbn [span_loop].
  rewrite Nat2Z.inj_succ in SB, CB.
  pose proof (lxor_range31 span (span + size - 1) ltac:(lia) ltac:(lia)) as XR.
  apply (evtF_evt segs allF). step. rewrite ?wz_unsigned by lia.
  step. rewrite ?wz_unsigned by lia.
  replace (Z_to_bv 64 (bv_swrap 32 (span + size))) with (wz (span + size)) by (rewrite swrap_word, sxv_small by lia; reflexivity).
  step. rewrite ?wz_unsigned by lia.
  replace (Z_to_bv 64 (bv_swrap 32 (c + 1))) with (wz (c + 1)) by (rewrite swrap_word, sxv_small by lia; reflexivity).
  step. rewrite ?wz_unsigned by lia.
  replace (Z_to_bv 64 (bv_swrap 32 (span + size - 1 + size))) with (wz (span + size + size - 1)) by (rewrite swrap_word, sxv_small by lia; unfold wz; f_equal; lia).
  rewrite (Z.lxor_comm (span + size - 1) span).
  step. if_cases K.
  -
    assert (LT : Z.lxor span (span + size - 1) < 4096).
    { unfold bv_lts, wz in K. rewrite !signed_wz_small in K by zg9. apply Z.ltb_lt in K. exact K. }
    replace (Z.lxor span (span + size - 1) <? 4096) with true in EX |- * by (symmetry; apply Z.ltb_lt; exact LT).
    replace (c + 2) with (c + 1 + 1) by lia.
    apply evt_evtF_allF. eapply (IH (c + 1) (span + size)); try assumption; try lia.
  - assert (GE : ~ Z.lxor span (span + size - 1) < 4096).
    { intros LT. unfold bv_lts, wz in K. rewrite !signed_wz_small in K by zg9. apply Z.ltb_ge in K. lia. }
    replace (Z.lxor span (span + size - 1) <? 4096) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evtF_done. do 3 eexists. reflexivity.
Qed.
End SPANLOOP.

Section ACT.
Variables (st : mstate) (m : mem) (g b : aptr) (gh : ghdr) (sc mask : Z).
Let G := conc st g.
Let mr := get_meta_rec st g.
Let ai0 := g_active_idx gh.
Hypothesis MR : RMREP st m.
Hypothesis MSL : meta_slot st g.
Hypothesis SC : 0 <= sc < 48.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hgh : (s_groups st) !! b = Some gh.
Hypothesis AI0 : 0 <= ai0 <= 31.
Hypothesis MASKR : 0 <= mask < 2^32.

Local Ltac ract_prefix CH w8 :=
  rmchunk MR MSL CH; fold mr G in CH; fold G in CH; rewrite Hmem in CH; cbn [oconc] in CH;
  step;
  let RD8 := fresh "RD8" in let L8 := fresh "L8" in
  destruct (K_rmrep_group_read st _ b gh MR Hgh) as (_ & w8 & RD8 & L8); unfold wa in RD8;
  let W8R := fresh "W8R" in
  pose proof (bv_unsigned_in_range _ w8) as W8R; change (bv_modulus 8) with 256 in W8R;
  step;
  let W8M := fresh "W8M" in
  assert (W8M : bv_unsigned w8 mod 32 = ai0) by (unfold ai0; rewrite <- L8; change 31 with (Z.ones 5); rewrite
    Z.land_ones by zg9; reflexivity);
  step; rewrite (F_malloc_free.sllw2_word (bv_unsigned w8)) by lia; rewrite W8M;
  step; rewrite addiw_m1_word; change (2 ^ (ai0 + 1) - 1) with (mask_upto ai0);
  step; rewrite ?(wz_unsigned (sxv _)) by (apply sxv_range); rewrite sxv_land.

Lemma p9_ract_skip_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc,
  Z.land mask (mask_upto ai0) <> 0 -> mem_inv segs m ->
  evt segs (fun ms' => exists (a1' a2' a3' a4' : word),
      ms' = MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1' a2' a3' a4' a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4
        t5 t6)
              Fr (Z_to_bv 64 (za + 0x11c)) fc None m (seg_rom segs))
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 (wz (sxv mask)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9
      s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 (za + 0xf4)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_top ZCA ZOK RMREP K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_group_read K_rgroup_bounds st m g b gh sc
  mask MR MSL Hmem Hgh AI0 MASKR.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_top; @ZCA; @ZOK; @RMREP; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @K_rmrep_group_read; @K_rgroup_bounds; @st; @m; @g; @b; @gh; @sc; @mask; @MR; @MSL; @Hmem; @Hgh;
  @AI0; @MASKR]).
  intros until fc. intros NZ MI. unfold p9_rt1_regs.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (K_rgroup_bounds st m b gh MR Hgh) as (B0 & BC & BI & _).
  pose proof (sxv_range mask) as RM. pose proof (sxv_range (mask_upto ai0)) as RU.
  atop_facts.
  apply (evtF_evt segs allF). ract_prefix CH w8.
  pose proof (MallocKit_A3.mask_upto_range ai0 AI0) as MUR.
  pose proof (land_upper (mask_upto ai0) mask ltac:(lia) ltac:(lia)) as LR.
  step. if_cases K; zify_cond K.
  2:{ exfalso. apply NZ. rewrite Z.land_comm. apply (proj1 (sxv_zero (Z.land (mask_upto ai0) mask) ltac:(lia))).
      rewrite ?wz_unsigned in K by (apply sxv_range).
      first [exact K | change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by zg9; rewrite
        Z.mod_small in K by apply sxv_range; exact K]. }
  apply evtF_done. do 4 eexists. reflexivity.
Qed.

Lemma p9_ract_next_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc (mn : aptr),
  Z.land mask (mask_upto ai0) = 0 -> m_next mr = Some mn -> mn <> g -> meta_slot st mn -> mem_inv segs m ->
  evt segs (fun ms' => exists (a1' a2' a3' a4' : word) m',
      ms' = MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st mn)) a1' a2' a3' a4' a5 a6 a7 s2 s3 s8 s9
        s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x11c)) fc None m' (seg_rom segs)
      /\ munch [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8)]%Z m m' /\ wmono segs m m' /\
        mem_inv segs m'
      /\ RMREP (set_active sc (Some mn) st) m')
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 (wz (sxv mask)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9
      s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 (za + 0xf4)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP K_actives
  K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_set_active K_rconc_meta_inj K_rmrep_group_read K_rgroup_bounds st m g b
  gh sc mask MR MSL SC Hmem Hgh AI0.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @K_actives; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @K_rmrep_set_active; @K_rconc_meta_inj; @K_rmrep_group_read; @K_rgroup_bounds; @st; @m; @g; @b;
  @gh; @sc; @mask; @MR; @MSL; @SC; @Hmem; @Hgh; @AI0]).
  intros until mn. intros ZR GN NEn MSn MI. unfold p9_rt1_regs.
  pose proof (munch_refl [(s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8)]%Z m) as MU. pose
    proof (wmono_refl segs m) as WM.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (K_rmeta_slot_bounds st m mn MR MSn) as (Npos & NC & NI & _ & _).
  pose proof (K_rgroup_bounds st m b gh MR Hgh) as (B0 & BC & BI & _).
  assert (NEG : conc st mn <> G) by (intros E; apply NEn; eapply K_rconc_meta_inj; [exact MR| exact MSL| exact MSn|
    exact E]).
  pose proof (sxv_range mask) as RM. pose proof (sxv_range (mask_upto ai0)) as RU.
  atop_facts.
  apply (evtF_evt segs allF). ract_prefix CH w8.
  pose proof (MallocKit_A3.mask_upto_range ai0 AI0) as MUR.
  step. if_cases K; zify_cond K.
  { exfalso. apply K. rewrite (Z.land_comm (mask_upto ai0) mask), ZR. reflexivity. }
  clear K.
  rewrite GN in CH. cbn [oconc] in CH.
  step.
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. apply NEG. exact K. } clear K.
  clear CH.
  pose proof (K_actives _ _ MR) as ACTS.
  pose proof (u64arr_store_ok segs _ _ (actives st) sc (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) ACTS
                ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear ACTS.
  st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_active st mX sc (Some mn) MR SC) as MR2; idtac end.
  rraw_store_finish0 (s___malloc_context + 80 + 8 * sc) (le8 (pw st (Some mn))) MU WM SOK.
  step.
  apply evtF_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact MR2].
Qed.
Lemma p9_rspan_tail_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a3 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc (cnt2 wv : Z),
  1 <= cnt2 <= 32 -> 0 <= wv < 256 ->
  (forall o, 0 <= o < 9 -> exists h, cell_read (get_shadow st (fst b)) (snd b + o) = Unknown h) ->
  g_meta gh = Some g -> m_avail mr = 0 -> mem_inv segs m ->
  evt segs (fun ms' => exists (a1' a2' a4' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (Z_to_bv 64 G) a1' a2' a3 a4' a5 a6 a7 s2 s3 (Z_to_bv 64
        s___stack_chk_guard) (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc))
                   (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x128)) fc None m' (seg_rom segs)
      /\ munch [(conc st b, conc st b + 9)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ RMREP (set_group_active_idx b (cnt2 - 1) st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (Z_to_bv 64 G) (Z_to_bv 64 (conc st b)) (Z_to_bv 64 wv) a3 (Z_to_bv
      64 cnt2) a5 a6 a7 s2 s3 (Z_to_bv 64 s___stack_chk_guard) (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc))
             (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 (za + 0x540)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_top ZCA ZOK RMREP K_groups K_rmeta_slot_bounds K_rmrep_meta_chunk K_rgroup_bounds K_rmrep_set_group_ai st m
  g b gh sc MR MSL Hgh AI0.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_top; @ZCA; @ZOK; @RMREP; @K_groups; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @K_rgroup_bounds; @K_rmrep_set_group_ai; @st; @m; @g; @b; @gh; @sc; @MR; @MSL; @Hgh; @AI0]).
  intros until wv. intros C2R WVR UNK GM AV0 MI.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (K_rgroup_bounds st m b gh MR Hgh) as (B0 & BC & BI & _).
  destruct (K_groups st m MR b gh Hgh) as (w8o & RWB & Hw8o).
  atop_facts.
  pose proof (munch_refl [(conc st b, conc st b + 9)]%Z m) as MUb. pose proof (wmono_refl segs m) as WMb.
  apply (evtF_evt segs allF). step. step. rewrite ?(unsigned_lit (cnt2 + -1)) by lia. step. rewrite ?(unsigned_lit wv)
    by lia. step.
  pose proof (land_upper (cnt2 + -1) 31 ltac:(lia) ltac:(zg9)) as L2.
  pose proof (land_upper wv 224 ltac:(lia) ltac:(zg9)) as L1.
  rewrite ?(unsigned_lit (Z.land (cnt2 + -1) 31)), ?(unsigned_lit (Z.land wv 224)) by lia.
  set (nbv := Z.lor _ _).
  step. rewrite (le1_mod nbv). mem_after_store.
  pose proof (Z.lor_nonneg (Z.land (cnt2 + -1) 31) (Z.land wv 224)) as NBpos.
  pose proof (Z.mod_pos_bound nbv 256 ltac:(zg9)) as NBR.
  lazymatch goal with H : rw_cells segs ?mX (conc st b) _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : RMREP (set_group_active_idx b (cnt2 - 1) st) mX);
    [ eapply (K_rmrep_set_group_ai st m mX b g (g_active_idx gh) (cnt2 - 1) (b8 (nbv mod 256)) MR); [ | exact UNK |
      exact MUb | exact WMb | | ]
    | ] end.
  { rewrite Hgh. destruct gh as [gm gai]. cbn in GM |- *. subst gm. reflexivity. }
  { lazymatch goal with H : rw_cells segs _ (conc st b) _ |- _ => rewrite GM in H; exact H end. }
  { rewrite b8_unsigned by lia. subst nbv. replace (cnt2 - 1) with (cnt2 + -1) by lia. apply p9_ai_byte_land224; lia. }
  assert (EA2 : s_areas (set_group_active_idx b (cnt2 - 1) st) = s_areas st) by (unfold set_group_active_idx; destruct (get_group st b); reflexivity).
  assert (ER2 : s_regions (set_group_active_idx b (cnt2 - 1) st) = s_regions st) by (unfold set_group_active_idx; destruct (get_group st b); reflexivity).
  assert (EM2 : s_metas (set_group_active_idx b (cnt2 - 1) st) = s_metas st) by (unfold set_group_active_idx; destruct (get_group st b); reflexivity).
  assert (MS2 : meta_slot (set_group_active_idx b (cnt2 - 1) st) g) by (eapply meta_slot_same_areas; [exact EA2| exact MSL]).
  rmchunk MR2 MS2 CH.
  replace (get_meta_rec (set_group_active_idx b (cnt2 - 1) st) g) with mr in CH by (unfold mr, get_meta_rec; rewrite EM2; reflexivity).
  replace (conc (set_group_active_idx b (cnt2 - 1) st) g) with G in CH by (unfold G, conc, get_region; rewrite ER2; reflexivity).
  rewrite AV0 in CH.
  step. step. if_cases K2; zify_cond K2. { exfalso. apply K2. reflexivity. } step.
  apply evtF_done. do 4 eexists. split; [reflexivity|]. split; [exact MUb|]. split; [exact WMb|]. split; [assumption|
    exact MR2].
Qed.

Lemma p9_ract_span_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc,
  Z.land mask (mask_upto ai0) = 0 -> m_next mr = Some g -> mw_ok mr -> 1 <= m_sizeclass mr < 48 ->
  (forall o, 0 <= o < 9 -> exists h, cell_read (get_shadow st (fst b)) (snd b + o) = Unknown h) ->
  g_meta gh = Some g -> m_avail mr = 0 ->
  mem_inv segs m ->
  let sc' := m_sizeclass mr in
  let cnt := ai0 + 2 in
  let size := size_class sc' * UNIT in
  let span := UNIT + size * cnt in
  let cnt1 := span_loop 300 cnt span size in
  let cnt2 := if m_last_idx mr + 1 <? cnt1 then m_last_idx mr + 1 else cnt1 in
  evt segs (fun ms' => exists (t0' t1' a1' a2' a3' a4' a5' a6' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 (Z_to_bv 64 G) a1' a2' a3' a4' a5' a6' a7' s2 s3 (Z_to_bv
        64 s___stack_chk_guard) (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc))
                   (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x128)) fc None m' (seg_rom segs)
      /\ munch [(conc st b, conc st b + 9)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ RMREP (set_group_active_idx b (cnt2 - 1) st) m')
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 (Z_to_bv 64 G) a1 a2 (wz (sxv mask)) (Z_to_bv 64 2) a5 a6 a7 s2 s3 s8 s9
      s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 (za + 0xf4)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  img_lo img_top ZCA ZOK RMREP K_groups K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_group_read K_rgroup_bounds
  K_rmrep_set_group_ai K_rsize_classes_read st m g b gh sc mask MR MSL Hmem Hgh AI0.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @img_lo; @img_top; @ZCA; @ZOK; @RMREP; @K_groups; @K_rmeta_slot_bounds;
  @K_rmrep_meta_chunk; @K_rmrep_group_read; @K_rgroup_bounds; @K_rmrep_set_group_ai; @K_rsize_classes_read; @st; @m; @g;
  @b; @gh; @sc; @mask; @MR; @MSL; @Hmem; @Hgh; @AI0]).
  intros until fc. intros ZR GN MW SCR UNK GM AV0 MI sc' cnt size span cnt1 cnt2. unfold p9_rt1_regs.
  pose proof (K_rmeta_slot_bounds st m g MR MSL) as (Gpos & GC & GI & _ & _). fold G in Gpos, GC, GI.
  pose proof (K_rgroup_bounds st m b gh MR Hgh) as (B0 & BC & BI & _).
  pose proof (sxv_range mask) as RM. pose proof (sxv_range (mask_upto ai0)) as RU.
  pose proof (meta_word_range _ MW) as MWR. pose proof MW as (LI & FB & _ & ML).
  pose proof (size_class_range sc' ltac:(lia)) as SZR.
  atop_facts.
  apply (evtF_evt segs allF). ract_prefix CH w8.
  pose proof (MallocKit_A3.mask_upto_range ai0 AI0) as MUR.
  step. if_cases K; zify_cond K.
  { exfalso. apply K. rewrite (Z.land_comm (mask_upto ai0) mask), ZR. reflexivity. }
  clear K.
  rewrite GN, AV0 in CH. cbn [oconc] in CH. fold G in CH.
  step.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  step. rewrite L8. fold ai0. step. step. step. step.
  assert (W5R : 0 <= Z.shiftr (meta_word mr) 5 < 2^64).
  { rewrite Z.shiftr_div_pow2 by zg9. split; [apply Z.div_pos; zg9| apply Z.div_lt_upper_bound; zg9]. }
  step. rewrite ?(unsigned_lit (meta_word mr)) by lia. step. rewrite (meta_word_sc2 mr MW). fold sc'.
  step.
  lazymatch goal with HI : mem_inv segs ?mc |- _ =>
    pose proof (K_rsize_classes_read mc sc' HI ltac:(lia)) as SCRD; idtac end.
  step. rewrite zx16_wz by lia. clear SCRD.
  fold cnt.
  assert (SZB : 16 <= size <= 131136) by (unfold size, UNIT; lia).
  assert (CNB : 2 <= cnt <= 33) by (unfold cnt; lia).
  assert (PR : 0 <= cnt * size <= 33 * 131136) by (clear -SZB CNB; nia).
  assert (EX : span_exit 300 span size = true) by (unfold span, size, cnt, UNIT; apply span_exit_ok; lia).
  assert (SPB : span = cnt * size + 16) by (unfold span, UNIT; lia).
  assert (Esz : size = size_class sc' * 16) by reflexivity. assert (Ecnt : cnt = ai0 + 2) by reflexivity.
  pose proof (span_loop_bounds 300 cnt span size) as CB. fold cnt1 in CB. change (Z.of_nat 300) with 300 in CB.
  assert (Ec2 : cnt2 = (if m_last_idx mr + 1 <? cnt1 then m_last_idx mr + 1 else cnt1)) by reflexivity.
  assert (Ec1 : cnt1 = span_loop 300 cnt span size) by reflexivity.
  clearbody size cnt span cnt1 cnt2.
  step. step. rewrite ?(unsigned_lit ai0), Z.shiftl_mul_pow2 by zg9. step.
  step. rewrite ?(wz_unsigned (size_class sc')), Z.shiftl_mul_pow2 by zg9. change (2 ^ 4) with 16. rewrite <- Esz.
  step. rewrite ?(unsigned_lit (ai0 * 16 + 48)), ?(wz_unsigned (size_class sc')) by lia.
  replace ((ai0 * 16 + 48) * size_class sc') with (span + size - 16) by (rewrite SPB, Esz, Ecnt; lia).
  step. rewrite ?(unsigned_lit size), ?(unsigned_lit cnt) by lia. replace (size * cnt) with (cnt * size) by lia.
  step. rewrite ?(unsigned_lit (span + size - 16)) by lia. rewrite swrap_word, sxv_small by lia.
  replace (span + size - 16 + 15) with (span + size - 1) by lia.
  step. rewrite ?(unsigned_lit (cnt * size)) by lia. rewrite swrap_word, sxv_small by lia. rewrite <- SPB.
  step.
  eapply evtF_cut.
  { apply evt_evtF_allF. change (Z_to_bv 64 (ai0 + 1)) with (wz (ai0 + 1)). change (Z_to_bv 64 size) with (wz size).
    eapply (p9_rspan_loop_walk size ltac:(lia) 300 (ai0 + 1) span); try assumption; try (change (Z.of_nat 300) with 300;
      lia). }
  intros ms' (t0' & t1' & a6' & ->). replace (ai0 + 1 + 1) with cnt by lia. rewrite <- Ec1.
  step. rewrite ?(unsigned_lit (meta_word mr)) by lia. rewrite (meta_word_last_idx mr MW).
  step.
  step. if_cases K; zify_cond K; rewrite ?(wz_unsigned cnt1), ?unsigned_lit in K by lia.
  - replace (wz cnt1) with (Z_to_bv 64 cnt2) by (rewrite Ec2; destruct (Z.ltb_spec (m_last_idx mr + 1) cnt1); [lia| reflexivity]).
    assert (C2R : 1 <= cnt2 <= 32) by (rewrite Ec2; destruct (Z.ltb_spec (m_last_idx mr + 1) cnt1); lia). clear K.
    apply evt_evtF_allF. eapply evt_mono. { eapply (p9_rspan_tail_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr fc
      cnt2 (bv_unsigned w8)); [lia| lia| exact UNK| exact GM| exact AV0| assumption]. }
    cbv beta. intros ms2 (a1'' & a2'' & a4'' & m' & -> & MU & WM & MI' & MR'). do 10 eexists. split; [reflexivity|]. eauto.
  -
    step.
    replace (Z_to_bv 64 (m_last_idx mr + 1)) with (Z_to_bv 64 cnt2) by (rewrite Ec2; destruct (Z.ltb_spec (m_last_idx mr + 1) cnt1); [reflexivity| f_equal; lia]).
    assert (C2R : 1 <= cnt2 <= 32) by (rewrite Ec2; destruct (Z.ltb_spec (m_last_idx mr + 1) cnt1); lia). clear K.
    apply evt_evtF_allF. eapply evt_mono. { eapply (p9_rspan_tail_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr fc
      cnt2 (bv_unsigned w8)); [lia| lia| exact UNK| exact GM| exact AV0| assumption]. }
    cbv beta. intros ms2 (a1'' & a2'' & a4'' & m' & -> & MU & WM & MI' & MR'). do 10 eexists. split; [reflexivity|]. eauto.
Qed.
End ACT.

Section HALVE.
Variables (usage size : Z).
Hypothesis UR : 0 <= usage < 2^60.
Hypothesis SZ : 16 <= size < 2^18.

Definition p9_rcnt_regs (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
  :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 (wz usage) (wz 4096) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz size) s9 s10 s11 t3 t4 t5 t6.

Lemma p9_rhalve_big_walk : forall (F : nat) (cnt : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc m,
  0 <= cnt < 2 ^ Z.of_nat F -> cnt <= 32 -> mem_inv segs m ->
  evt segs (fun ms' => exists a2' a3',
      ms' = MS (p9_rcnt_regs ra sp gp tp t0 t1 t2 s0 s1 a2' a3' a4 a5 a6 a7 s2 (wz (halve_big F cnt size)) s4 s5 s6 s7
        s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x2a4)) fc None m (seg_rom segs))
    (MS (p9_rcnt_regs ra sp gp tp t0 t1 t2 s0 s1 (wz cnt) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 (za + 0x290)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK usage size SZ.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @usage; @size; @SZ]).
  induction F as [|F IH]; intros until m; intros CR C32 MI; unfold p9_rcnt_regs.
  - cbn [halve_big]. change (2 ^ Z.of_nat 0) with 1 in CR.
    apply (evtF_evt segs allF). step. step. rewrite ?(wz_unsigned cnt), ?(wz_unsigned size) by lia.
    replace (size * cnt) with 0 by lia.
    step. step. step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; cbn in K; lia|].
    apply evtF_done. do 2 eexists. replace cnt with 0 by lia. reflexivity.
  - cbn [halve_big]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in CR by lia.
    assert (PR : 0 <= size * cnt <= 2^18 * 32) by (clear - SZ CR C32; nia).
    apply (evtF_evt segs allF). step. step. rewrite ?(wz_unsigned cnt), ?(wz_unsigned size) by lia.
    step. rewrite ?(unsigned_lit (size * cnt)) by lia.
    step. rewrite ?(wz_unsigned cnt) by lia.
    step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    +
      rewrite Z.shiftr_div_pow2 in K by zg9.
      replace (65536 * UNIT <=? size * cnt) with true by (symmetry; apply Z.leb_le; unfold UNIT; Z.div_mod_to_equations; lia).
      rewrite (F_malloc_entry.srliw_small cnt 1) by zg9. change (Z_to_bv 64 (Z.shiftr cnt 1)) with (wz (Z.shiftr cnt
        1)).
      apply evt_evtF_allF.
      apply IH; [|rewrite Z.shiftr_div_pow2 by zg9; change (2^1) with 2; Z.div_mod_to_equations; lia| exact MI].
      rewrite Z.shiftr_div_pow2 by zg9. change (2^1) with 2. Z.div_mod_to_equations. lia.
    + rewrite Z.shiftr_div_pow2 in K by zg9.
      replace (65536 * UNIT <=? size * cnt) with false by (symmetry; apply Z.leb_gt; unfold UNIT; Z.div_mod_to_equations; lia).
      apply evtF_done. do 2 eexists. reflexivity.
Qed.
End HALVE.

Section HALVE2.
Variables (usage size : Z).
Hypothesis UR : 0 <= usage < 2^60.
Hypothesis SZ : 16 <= size < 2^18.

Lemma p9_rhalve_even_loop : forall (F : nat) (cnt : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc m,
  2 <= cnt < 2 ^ Z.of_nat F -> cnt <= 32 -> Z.even cnt = true -> mem_inv segs m ->
  evt segs (fun ms' => exists a3' a4',
      ms' = MS (p9_rcnt_regs usage size ra sp gp tp t0 t1 t2 s0 s1 (wz (halve_even F cnt usage)) a3' a4' a5 a6 a7 s2 s3
        s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x290)) fc None m (seg_rom segs))
    (MS (p9_rcnt_regs usage size ra sp gp tp t0 t1 t2 s0 s1 a2 (wz cnt) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4
      t5 t6)
        Fr (Z_to_bv 64 (za + 0x268)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK usage size UR.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @usage; @size; @UR]).
  induction F as [|F IH]; intros until m; intros CR C32 EV MI; unfold p9_rcnt_regs.
  - change (2 ^ Z.of_nat 0) with 1 in CR. exfalso. lia.
  - cbn [halve_even]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in CR by lia. rewrite EV. cbn [andb].
    assert (EVm : cnt mod 2 = 0) by (rewrite even_of_land1 in EV; apply Z.eqb_eq in EV; rewrite <- land1_mod2; exact EV).
    apply (evtF_evt segs allF).
    step. rewrite ?(wz_unsigned cnt), Z.shiftl_mul_pow2 by zg9. change (2 ^ 2) with 4. rewrite ?swrap32_small by lia.
    step. if_cases K; zify_cond K; rewrite ?wz_unsigned, ?unsigned_lit in K by lia.
    +
      replace (usage <? 4 * cnt) with false by (symmetry; apply Z.ltb_ge; lia).
      step. apply evtF_done. do 2 eexists. reflexivity.
    + replace (usage <? 4 * cnt) with true by (symmetry; apply Z.ltb_lt; lia).
      step. rewrite ?(wz_unsigned cnt) by lia. rewrite (F_malloc_entry.srliw_small cnt 1) by zg9.
      step. rewrite ?(wz_unsigned cnt) by lia. step.
      assert (HS : Z.shiftr cnt 1 = cnt / 2) by (rewrite Z.shiftr_div_pow2 by zg9; reflexivity).
      pose proof (land_upper cnt 2 ltac:(lia) ltac:(zg9)) as L2.
      step. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
      *
        assert (EV2 : Z.even (Z.shiftr cnt 1) = true) by (rewrite HS, p9_land2_half_parity by lia; apply Z.eqb_eq; exact
          K2).
        assert (C2 : 2 <= Z.shiftr cnt 1 <= 16).
        { rewrite HS in EV2 |- *. destruct (Z.eq_dec (cnt / 2) 1) as [E1|]; [rewrite E1 in EV2; discriminate| Z.div_mod_to_equations; lia]. }
        change (Z_to_bv 64 (Z.shiftr cnt 1)) with (wz (Z.shiftr cnt 1)).
        apply evt_evtF_allF.
        apply IH; [rewrite HS in C2 |- *; Z.div_mod_to_equations; lia| lia| exact EV2| exact MI].
      *
        step.
        assert (OD : Z.even (Z.shiftr cnt 1) = false) by (rewrite HS, p9_land2_half_parity by lia; apply Z.eqb_neq;
          exact K2).
        replace (halve_even F (Z.shiftr cnt 1) usage) with (Z.shiftr cnt 1) by (destruct F; cbn [halve_even]; rewrite ?OD; reflexivity).
        apply evtF_done. do 2 eexists. reflexivity.
Qed.

Lemma p9_rhalve_even_walk : forall (F : nat) (cnt : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc m,
  1 <= cnt < 2 ^ Z.of_nat F -> cnt <= 32 -> mem_inv segs m ->
  evt segs (fun ms' => exists a3' a4',
      ms' = MS (p9_rcnt_regs usage size ra sp gp tp t0 t1 t2 s0 s1 (wz (halve_even F cnt usage)) a3' a4' a5 a6 a7 s2 s3
        s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x290)) fc None m (seg_rom segs))
    (MS (p9_rcnt_regs usage size ra sp gp tp t0 t1 t2 s0 s1 a2 (wz cnt) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4
      t5 t6)
        Fr (Z_to_bv 64 (za + 0x260)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK usage size UR.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @usage; @size; @UR]).
  intros until m; intros CR C32 MI; unfold p9_rcnt_regs.
  apply (evtF_evt segs allF). step. rewrite ?(wz_unsigned cnt) by lia.
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by (pose proof (land_upper cnt 1 ltac:(lia) ltac:(lia)); lia).
  -
    assert (OD : Z.even cnt = false) by (rewrite even_of_land1; apply Z.eqb_neq; exact K).
    replace (halve_even F cnt usage) with cnt by (destruct F; cbn [halve_even]; rewrite ?OD; reflexivity).
    step. step. apply evtF_done. do 2 eexists. reflexivity.
  - assert (EV : Z.even cnt = true) by (rewrite even_of_land1; apply Z.eqb_eq; exact K).
    destruct (Z.eq_dec cnt 1) as [->|NE1]; [discriminate|].
    apply evt_evtF_allF.
    apply p9_rhalve_even_loop; [lia| lia| exact EV| exact MI].
Qed.
End HALVE2.
Section COUNT.
Variables (st : mstate) (m : mem) (sc : Z).
Hypothesis MR : RMREP st m.
Hypothesis SC : 0 <= sc < 48.
Hypothesis UR : 0 <= usage st sc < 2^60.
Let u := usage st sc.
Let size := size_class sc * UNIT.
Let cnt0 := if sc <? 9 then small_cnt_pick sc u else halve_big 8%nat (halve_even 8%nat (med_cnt (Z.land sc 3)) u) size.

Lemma p9_rcnt0_range : 0 <= cnt0 <= 32.
Proof using st sc SC.
  ltac2:(PinC.pin_clear [@st; @sc; @SC]).
  unfold cnt0. destruct (Z.ltb_spec sc 9).
  - unfold small_cnt_pick. pose proof (small_cnt_range sc). destruct (negb _); [|destruct (negb _)]; (split; [|]; [pose proof (H0 0)| ]); try lia;
      first [pose proof (H0 0 ltac:(lia) ltac:(zg9)); lia | pose proof (H0 1 ltac:(lia) ltac:(zg9)); lia | pose proof
        (H0 2 ltac:(lia) ltac:(zg9)); lia].
  - pose proof (ASlot_W11.land3_range sc). pose proof (med_cnt_range (Z.land sc 3) ltac:(lia)) as [MC _].
    pose proof (halve_even_range 8 (med_cnt (Z.land sc 3)) u ltac:(lia)).
    pose proof (halve_big_range 8 (halve_even 8 (med_cnt (Z.land sc 3)) u) size ltac:(lia)). lia.
Qed.

Lemma p9_rcount_walk :
  forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s10 s11 t3 t4 t5 t6 x1 gmw rqw : word) Fr fc,
  mem_inv segs m ->
  evt segs (fun ms' => exists a2' a3' a4',
      ms' = MS (p9_rcnt_regs u size x1 sp gp tp t0 t1 t2 (Z_to_bv 64 sc) gmw a2' a3' a4' a5 a6 a7 rqw (wz cnt0) (Z_to_bv
        64 s___stack_chk_guard) s5 (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc)) (Z_to_bv 64
        s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (za + 0x2a4)) fc None m (seg_rom segs))
    (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 sc) gmw a0 a1 a2 a3 a4 a5 a6 a7 rqw (Z_to_bv 64 (sc * 2)) (Z_to_bv 64
      s___stack_chk_guard) s5 (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc))
             (wz (size_class sc)) (Z_to_bv 64 s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
        Fr (Z_to_bv 64 (za + 0x204)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_rw img_top ZCA ZOK ZORD RMREP K_rmrep_usage_read K_pgsz K_rsmall_cnt_read K_rmed_cnt_read st m sc MR SC
  UR.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_rw; @img_top; @ZCA; @ZOK; @ZORD; @RMREP;
  @K_rmrep_usage_read; @K_pgsz; @K_rsmall_cnt_read; @K_rmed_cnt_read; @st; @m; @sc; @MR; @SC; @UR]).
  intros until fc. intros MI.
  pose proof (size_class_range sc SC) as SZR.
  pose proof (K_pgsz _ _ MR) as PGS. unfold wz in PGS.
  pose proof p9_rcnt0_range as C0R.
  unfold p9_rcnt_regs in *.
  pose proof (K_rmrep_usage_read st m sc (wa (s___malloc_context + 464 + 8 * sc)) MR SC eq_refl) as RDU. fold u in RDU.
  apply (evtF_evt segs allF). step. clear RDU.
  step. step. step. step. rewrite ?(wz_unsigned (size_class sc)), Z.shiftl_mul_pow2 by zg9. change (2 ^ 4) with 16.
  fold UNIT. change (size_class sc * 16) with size. change (Z_to_bv 64 size) with (wz size). change (Z_to_bv 64 4096) with (wz 4096). change (Z_to_bv 64 u) with (wz u).
  step. if_cases K; unfold bv_lts in K; rewrite !signed_wz_small in K by zg9.
  -
    apply Z.ltb_lt in K. unfold cnt0. replace (sc <? 9) with false by (symmetry; apply Z.ltb_ge; lia).
    pose proof (ASlot_W11.land3_range sc) as L3. pose proof (med_cnt_range (Z.land sc 3) ltac:(lia)) as [MCR _].
    step. rewrite ?(unsigned_lit sc) by lia. step. step. step.
    pose proof (K_rmed_cnt_read m (Z.land sc 3) MI ltac:(lia)) as RDM.
    step. clear RDM. rewrite ?zxb_b8, ?b8_unsigned by lia.
    eapply evtF_cut.
    { apply evt_evtF_allF.
      eapply (p9_rhalve_even_walk u size UR 8%nat (med_cnt (Z.land sc 3))); [change (2 ^ Z.of_nat 8) with 256; lia| lia|
        exact MI]. }
    cbv beta. intros ms' (a3' & a4' & ->). unfold p9_rcnt_regs.
    pose proof (halve_even_range 8 (med_cnt (Z.land sc 3)) u ltac:(lia)) as HER.
    apply evt_evtF_allF. eapply evt_mono.
    { eapply (p9_rhalve_big_walk u size ltac:(unfold size, UNIT; lia) 8%nat); [change (2 ^ Z.of_nat 8) with 256; lia|
      lia| exact MI]. }
    cbv beta. intros ms' (a2'' & a3'' & ->). unfold p9_rcnt_regs. do 3 eexists. reflexivity.
  -
    assert (SC9 : sc < 9) by (destruct (Z.lt_ge_cases 8 sc) as [H|H]; [exfalso; apply Bool.not_true_iff_false in K; apply K; apply Z.ltb_lt; exact H| lia]).
    unfold cnt0. replace (sc <? 9) with true by (symmetry; apply Z.ltb_lt; lia). unfold small_cnt_pick.
    pose proof (small_cnt_range sc 0 ltac:(lia) ltac:(zg9)) as R0. pose proof (small_cnt_range sc 1 ltac:(lia)
      ltac:(zg9)) as R1. pose proof (small_cnt_range sc 2 ltac:(lia) ltac:(zg9)) as R2.
    step. rewrite ?(unsigned_lit (sc * 2)), ?(unsigned_lit sc) by lia. step. step. step.
    pose proof (K_rsmall_cnt_read m sc 0 MI ltac:(lia) ltac:(zg9)) as RD0.
    replace (wa (s_small_cnt_tab + 3 * sc + 0)) with (Z_to_bv 64 (s_small_cnt_tab + (sc * 2 + sc))) in RD0 by (unfold
      wa; f_equal; lia).
    step. clear RD0. rewrite ?zxb_b8, ?b8_unsigned by lia.
    step. rewrite ?(wz_unsigned (small_cnt sc 0)), Z.shiftl_mul_pow2 by zg9. change (2 ^ 2) with 4.
    step. if_cases K0; zify_cond K0; rewrite ?wz_unsigned, ?unsigned_lit in K0 by lia.
    { replace (u <? 4 * small_cnt sc 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [negb]. apply evtF_done. do 3
      eexists. reflexivity. }
    replace (u <? 4 * small_cnt sc 0) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb].
    pose proof (K_rsmall_cnt_read m sc 1 MI ltac:(lia) ltac:(zg9)) as RD1.
    replace (wa (s_small_cnt_tab + 3 * sc + 1)) with (Z_to_bv 64 (s_small_cnt_tab + (sc * 2 + sc) + 1)) in RD1 by
      (unfold wa; f_equal; lia).
    step. clear RD1. rewrite ?zxb_b8, ?b8_unsigned by lia.
    step. rewrite ?(wz_unsigned (small_cnt sc 1)), Z.shiftl_mul_pow2 by zg9. change (2 ^ 2) with 4.
    step. if_cases K1; zify_cond K1; rewrite ?wz_unsigned, ?unsigned_lit in K1 by lia.
    { replace (u <? 4 * small_cnt sc 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [negb]. apply evtF_done. do 3
      eexists. reflexivity. }
    replace (u <? 4 * small_cnt sc 1) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb].
    pose proof (K_rsmall_cnt_read m sc 2 MI ltac:(lia) ltac:(zg9)) as RD2.
    replace (wa (s_small_cnt_tab + 3 * sc + 2)) with (Z_to_bv 64 (s_small_cnt_tab + (sc * 2 + sc) + 2)) in RD2 by
      (unfold wa; f_equal; lia).
    step. clear RD2. rewrite ?zxb_b8, ?b8_unsigned by lia. step.
    apply evtF_done. do 3 eexists. reflexivity.
Qed.
End COUNT.
Section CNT2.
Variables (u size cnt0 : Z).
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis C0 : 0 <= cnt0 <= 32.
Let cnt1 := if (cnt0 =? 1) && (size * cnt0 + UNIT <=? PGSZ / 2) then 2 else cnt0.
Let big := PGSZ / 2 <? size * cnt1 + UNIT.

Lemma p9_rcnt2_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) Fr fc m,
  mem_inv segs m ->
  evt segs (fun ms' =>
      ms' = MS (p9_rcnt_regs u size ra sp gp tp t0 t1 t2 s0 s1 (wz (size + 16)) (wz 2048) (wz (size * cnt1)) (wz (size *
        cnt1 + 16)) a6 a7 s2 (wz cnt1) s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6)
              Fr (Z_to_bv 64 (if big then (za + 0x2cc) else (za + 0x310))) fc None m (seg_rom segs))
    (MS (p9_rcnt_regs u size ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 (wz cnt0) s4 s5 s6 s7 s9 s10 s11 t3 t4 t5
      t6)
        Fr (Z_to_bv 64 (za + 0x2a4)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK u size cnt0 SZ C0.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @u; @size; @cnt0; @SZ; @C0]).
  intros until m. intros MI. unfold p9_rcnt_regs.
  assert (PR : 0 <= size * cnt0 <= 2^18 * 32) by (clear - SZ C0; nia).
  pose proof (cnt1_range size cnt0 C0) as C1R. fold cnt1 in C1R.
  assert (PR1 : 0 <= size * cnt1 <= 2^18 * 32) by (clear - SZ C1R; nia).
  apply (evtF_evt segs allF). step. rewrite ?(wz_unsigned size) by lia. step. step. rewrite ?(wz_unsigned 4096) by zg9.
  change (Z.shiftr 4096 1) with 2048.
  step. if_cases K; zify_cond K; rewrite ?wz_unsigned, ?unsigned_lit in K by lia.
  -
    assert (E1 : cnt1 = cnt0) by (unfold cnt1; replace (cnt0 =? 1) with false by (symmetry; apply Z.eqb_neq; exact K); reflexivity).
    step. rewrite ?(wz_unsigned size), ?(wz_unsigned cnt0) by lia. step. rewrite ?unsigned_lit by lia.
    step. if_cases K3; zify_cond K3; rewrite ?wz_unsigned, ?unsigned_lit in K3 by lia.
    + assert (EB : big = false) by (unfold big; rewrite E1; apply Z.ltb_ge; unfold UNIT, PGSZ; cbn; lia).
      rewrite EB, E1. apply evtF_done. reflexivity.
    + assert (EB : big = true) by (unfold big; rewrite E1; apply Z.ltb_lt; unfold UNIT, PGSZ; cbn; lia).
      rewrite EB, E1. apply evtF_done. reflexivity.
  -
    step. rewrite ?unsigned_lit by lia. step. step.
    assert (E1 : cnt1 = (if 2048 <? size + 16 then 1 else 2)).
    { unfold cnt1. rewrite K. cbn [Z.eqb]. unfold UNIT, PGSZ. change (4096 / 2) with 2048.
      destruct (Z.ltb_spec 2048 (size + 16)); [replace (size * 1 + 16 <=? 2048) with false by (symmetry; apply Z.leb_gt; lia)| replace (size * 1 + 16 <=? 2048) with true by (symmetry; apply Z.leb_le; lia)]; reflexivity. }
    assert (EV : Z_to_bv 64 (bv_swrap 32 (2 - Z.b2z (2048 <? size + 16))) = wz cnt1).
    { rewrite E1. destruct (Z.ltb_spec 2048 (size + 16)); reflexivity. }
    rewrite EV. clear EV.
    assert (C1R' : 1 <= cnt1 <= 2) by (rewrite E1; destruct (2048 <? size + 16); zg9).
    step. rewrite ?(wz_unsigned size), ?(wz_unsigned cnt1) by lia. step. rewrite ?unsigned_lit by lia.
    step. if_cases K3; zify_cond K3; rewrite ?wz_unsigned, ?unsigned_lit in K3 by lia.
    + assert (EB : big = false) by (unfold big; apply Z.ltb_ge; unfold UNIT, PGSZ; cbn; lia).
      rewrite EB. apply evtF_done. reflexivity.
    + assert (EB : big = true) by (unfold big; apply Z.ltb_lt; unfold UNIT, PGSZ; cbn; lia).
      rewrite EB. apply evtF_done. reflexivity.
Qed.
End CNT2.

Section AG1.
Variables (sc : Z).
Hypothesis SC : 0 <= sc < 48.

Lemma p9_rag_entry_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m,
  mem_inv segs m ->
  evt segs (fun ms' =>
      ms' = MS (p9_rt1_regs sc (Z_to_bv 64 (za + 0x1f8)) sp gp tp t0 t1 t2 s1 (Z_to_bv 64 (s___malloc_size_classes + sc
        * 2)) a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (sc * 2))
                   (wz (size_class sc)) (Z_to_bv 64 s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 s___malloc_alloc_meta) fc None m (seg_rom segs))
    (MS (p9_rt1_regs sc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x1e0)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context ZCA
  ZOK K_rsize_classes_read sc SC.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @ZCA; @ZOK; @K_rsize_classes_read; @sc; @SC]).
  intros until m. intros MI. unfold p9_rt1_regs in *. atop_facts.
  pose proof (size_class_range sc SC) as SZR.
  apply (evtF_evt segs allF). step. rewrite ?(unsigned_lit sc), ?Z.shiftl_mul_pow2 by zg9. change (2 ^ 1) with 2. step.
    step. step.
  pose proof (K_rsize_classes_read m sc MI SC) as SCRD.
  replace (s___malloc_size_classes + 2 * sc) with (s___malloc_size_classes + sc * 2) in SCRD by lia.
  step. rewrite zx16_wz by lia. clear SCRD.
  step. apply evtF_done. reflexivity.
Qed.
End AG1.

Lemma p9_rag_ret_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m (gm : Z),
  0 <= gm < 2^64 -> mem_inv segs m ->
  evt segs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 gm) (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (if gm =? 0 then (za + 0x860) else (za + 0x204))) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 gm) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x1f8)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK]).
  intros until gm. intros GR MI.
  apply (evtF_evt segs allF). step. step. step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - subst gm. cbn [Z.eqb]. apply evtF_done. reflexivity.
  - replace (gm =? 0) with false by (symmetry; apply Z.eqb_neq; exact K). apply evtF_done. reflexivity.
Qed.

Section STC.
Variables (szc cnt : Z).
Hypothesis SZC : 1 <= szc <= 8191.
Hypothesis CR : 1 <= cnt <= 32.
Hypothesis SMALL : szc * 16 * cnt + 16 <= 2048.
Let n' := szc * 16 * cnt + 12.
Let j := size_to_class n'.

Lemma p9_rstc_q_eq : j = stc_q (szc * cnt).
Proof using szc cnt SZC CR.
  ltac2:(PinC.pin_clear [@szc; @cnt; @SZC; @CR]).
  unfold j, n'. rewrite size_to_class_q by nia. f_equal. Z.div_mod_to_equations. nia.
Qed.


Lemma p9_rnest_call_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc m,
  mem_inv segs m ->
  evt segs (fun ms' => exists a2' a3' a4',
      ms' = MS (mkR (Z_to_bv 64 (za + 0x3e0)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 j) (wz n') a2' a3' a4' a5 a6 a7
        (Z_to_bv 64 j) s3 s4 s5 s6 s7 s8 (Z_to_bv 64 s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 za) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (wz (szc * 16 * cnt)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (Z_to_bv 64
      s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x310)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK rDB32 rdbi K_rDB32 K_rdebruijn_read
  K_rdbi_range K_rsize_classes_read rclz_v4 rclz_pow K_rclz_v4_eq K_rclz_pow_def K_rclz_pow_eq K_mul_srliw27 szc cnt SZC
  CR SMALL.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @rDB32; @rdbi; @K_rDB32; @K_rdebruijn_read; @K_rdbi_range; @K_rsize_classes_read; @rclz_v4; @rclz_pow;
  @K_rclz_v4_eq; @K_rclz_pow_def; @K_rclz_pow_eq; @K_mul_srliw27; @szc; @cnt; @SZC; @CR; @SMALL]).
  intros until m. intros MI. pose proof (proj1 (Z.eqb_eq _ _) K_rDB32) as EDB.
  assert (PR : 16 <= szc * 16 * cnt <= 2032) by nia.
  set (q := szc * cnt). assert (QR : 1 <= q <= 127) by (subst q; nia).
  pose proof p9_rstc_q_eq as STC. fold q in STC.
  assert (CALL : forall (a0' a2' a3' : word) (jv : Z), jv = j ->
    evt segs (fun ms' => exists a2'' a3'' a4'',
      ms' = MS (mkR (Z_to_bv 64 (za + 0x3e0)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 j) (wz n') a2'' a3'' a4'' a5 a6 a7
        (Z_to_bv 64 j) s3 s4 s5 s6 s7 s8 (Z_to_bv 64 s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 za) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' (wz n') a2' a3' (Z_to_bv 64 jv) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (Z_to_bv 64
      s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x3d4)) fc None m (seg_rom segs))).
  { intros a0' a2' a3' jv ->.
    pose proof (size_to_class_props n' ltac:(unfold n', MMAP_THRESHOLD; lia)) as (SCRj & _).
    apply (evtF_evt segs allF). step. rewrite ?Z.add_0_r, ?(SysStep.swrap32_small j) by lia. step. step.
    rewrite ?Z.add_0_r. apply evtF_done. do 3 eexists. reflexivity. }
  apply (evtF_evt segs allF).
  step. rewrite ?(wz_unsigned (szc * 16 * cnt)) by lia. fold n'. change (Z_to_bv 64 n') with (wz n').
  step. step. rewrite ?(wz_unsigned (szc * 16 * cnt)), Z.shiftr_div_pow2 by zg9. change (2 ^ 4) with 16.
  replace (szc * 16 * cnt / 16) with q by (subst q; Z.div_mod_to_equations; nia).
  step. if_cases K; zify_cond K; rewrite ?(wz_unsigned n'), ?unsigned_lit in K by (unfold n'; lia).
  -
    apply evt_evtF_allF. apply CALL. rewrite STC. unfold stc_q. replace (q <? 10) with true by (symmetry; apply
      Z.ltb_lt; unfold n' in K; Z.div_mod_to_equations; nia). reflexivity.
  -
    assert (Q10 : 10 <= q) by (unfold n' in K; nia).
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
    pose proof (size_to_class_props n' ltac:(unfold n', MMAP_THRESHOLD; lia)) as (SCRj & SFIT & LG).
    assert (K13 : 3 <= k <= 12).
    { unfold n' in LG. replace ((szc * 16 * cnt + 12 + 3) / 16) with q in LG by (subst q; Z.div_mod_to_equations; nia). subst k x. lia. }
    assert (P2 : 0 < 2 ^ k < 2 ^ 13) by (split; [apply Z.pow_pos_nonneg; zg9| apply Z.pow_lt_mono_r; zg9]).
    assert (EK : k = Z.log2 x) by reflexivity. clearbody k. clear PW RV4 EW4 RW4 R5 RW3 R4 RW2 R3 RV2 RV1 R1 R2. subst w4 w3 w2 v2 v1.
    assert (EX : x = q + 1) by reflexivity. clearbody x.
    step. step. step.
    step. rewrite ?(unsigned_lit (2 ^ k)) by lia. rewrite <- EDB.
    step.
    replace (bv_swrap 32 (Z.shiftr (bv_wrap 32 (2 ^ k * rDB32)) 27)) with (rdbi k)
      by (rewrite <- (K_mul_srliw27 k) by lia; rewrite (unsigned_lit (2 ^ k * rDB32)) by (rewrite EDB; lia);
        reflexivity).
    pose proof (K_rdbi_range k) as DR.
    step. rewrite ?(unsigned_lit (rdbi k)) by lia.
    pose proof (K_rdebruijn_read m k MI ltac:(lia)) as DBR.
    step. rewrite ?zxb_b8, ?b8_unsigned by lia. clear DBR.
    step. rewrite ?(wz_unsigned k), Z.shiftl_mul_pow2 by zg9. change (2 ^ 2) with 4.
    step.
    rewrite ?p9_land_ones_bv, ?b8_unsigned, ?(unsigned_lit (k * 4)), p9_lxor_4k_124 by lia.
    set (i := 4 * k - 4). assert (IR : 8 <= i <= 44) by lia.
    replace (124 - 4 * k) with (120 - i) by lia.
    assert (STQ : j = (let i1 := if size_class (i + 1) <? x then i + 2 else i in if size_class i1 <? x then i1 + 1 else i1)).
    { rewrite STC. unfold stc_q. replace (q <? 10) with false by (symmetry; apply Z.ltb_ge; lia). rewrite <- EX, <- EK. reflexivity. }
    assert (IEV : Z.even i = true) by (subst i; rewrite Z.even_sub, Z.even_mul; reflexivity).
    clearbody i. clear EK.
    pose proof (size_class_range (i + 1) ltac:(lia)) as SR1.
    step. step. rewrite ?(unsigned_lit (120 - i)) by lia. replace (121 + - (120 - i)) with (i + 1) by lia.
    step. rewrite ?(unsigned_lit (i + 1)), Z.shiftl_mul_pow2 by zg9. change (2 ^ 1) with 2.
    step. replace (s___malloc_size_classes + (i + 1) * 2) with (s___malloc_size_classes + 2 * (i + 1)) by lia.
    pose proof (K_rsize_classes_read m (i + 1) MI ltac:(lia)) as RS1.
    step. rewrite ?zx16_wz by lia. clear RS1.
    assert (J1 : forall (i1 c : Z),
      i1 = (if size_class (i + 1) <? x then i + 2 else i) -> c = i1 - i + 120 ->
      evt segs (fun ms' => exists a2'' a3'' a4'',
        ms' = MS (mkR (Z_to_bv 64 (za + 0x3e0)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 j) (wz n') a2'' a3'' a4'' a5 a6 a7
          (Z_to_bv 64 j) s3 s4 s5 s6 s7 s8 (Z_to_bv 64 s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 za) fc None m (seg_rom segs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (120 - i)) (wz n') (Z_to_bv 64 c) (Z_to_bv 64 d_456) (Z_to_bv 64
          q) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 (Z_to_bv 64 s___malloc_size_classes) s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x3b8)) fc None m (seg_rom segs))).
    { intros i1 c Hi1 Hc. apply (evtF_evt segs allF).
      assert (I1R : 8 <= i1 <= 46 /\ Z.even i1 = true).
      { subst i1. destruct (size_class (i + 1) <? x); (split; [lia|]); rewrite ?Z.even_add, ?IEV; reflexivity. }
      destruct I1R as [I1R I1E].
      pose proof (size_class_range i1 ltac:(lia)) as SR2.
      step. rewrite ?(unsigned_lit c), ?(unsigned_lit (120 - i)) by lia. replace (c + - (120 - i)) with i1 by lia.
      step. rewrite ?(unsigned_lit i1), Z.shiftl_mul_pow2 by zg9. change (2 ^ 1) with 2.
      step. replace (s___malloc_size_classes + i1 * 2) with (s___malloc_size_classes + 2 * i1) by lia.
      pose proof (K_rsize_classes_read m i1 MI ltac:(lia)) as RS2.
      step. rewrite ?zx16_wz by lia. clear RS2.
      step. rewrite ?v_sltu_b2z, ?(unsigned_lit q), ?(wz_unsigned (size_class i1)) by lia.
      step. step.
      destruct (Z.ltb_spec q (size_class i1)) as [LT|GE]; cbn [Z.b2z].
      * rewrite ?(unsigned_lit 1), ?(unsigned_lit i1) by lia. change (Z.lxor 1 1) with 0. rewrite ?(unsigned_lit 0),
        Z.lor_0_r by lia.
        apply evt_evtF_allF. apply CALL. rewrite STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
      * rewrite ?(unsigned_lit 0), ?(unsigned_lit i1) by lia. change (Z.lxor 0 1) with 1. rewrite ?(unsigned_lit 1),
        (p9_lor_even_1 i1 ltac:(lia) I1E) by lia.
        apply evt_evtF_allF. apply CALL. rewrite STQ. cbv zeta. rewrite <- Hi1.
        replace (size_class i1 <? x) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    step. if_cases K3; zify_cond K3; rewrite ?(unsigned_lit q), ?(wz_unsigned (size_class (i + 1))) in K3 by lia.
    +
      step. apply evt_evtF_allF. eapply J1; [reflexivity|]. replace (size_class (i + 1) <? x) with false by (symmetry;
        apply Z.ltb_ge; lia). lia.
    +
      step. step. apply evt_evtF_allF. eapply J1; [reflexivity|]. replace (size_class (i + 1) <? x) with true by
        (symmetry; apply Z.ltb_lt; lia). lia.
Qed.
End STC.
Lemma p9_rnest_ret_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m (idx : Z),
  -1 <= idx < 32 -> mem_inv segs m ->
  evt segs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (if idx =? -1 then (za + 0x458) else (za + 0x3e4))) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x3e0)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK]).
  intros until idx. intros IR MI.
  apply (evtF_evt segs allF). step. if_cases K; zify_cond K.
  - replace (idx =? -1) with true.
    2:{ symmetry. apply Z.eqb_eq. destruct (Z.eq_dec idx (-1)) as [E|NE]; [exact E|]. exfalso.
        change 18446744073709551615 with (Z.ones 64) in K. rewrite Z.land_ones, Z.mod_small in K by zg9. lia. }
    apply evtF_done. reflexivity.
  - replace (idx =? -1) with false.
    2:{ symmetry. apply Z.eqb_neq. intros ->. rewrite Z.land_m1_l in K. cbn in K. lia. }
    apply evtF_done. reflexivity.
Qed.

(* the return pc of a call inside alloc_slot is even and in range (from the code hypothesis) *)
Lemma p9_za_ret : forall k, 0 <= k < 2212 -> k mod 2 = 0 -> ret_pc (Z_to_bv 64 (za + k)) = Z_to_bv 64 (za + k).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA]).
  intros k K1 K2. pose proof ZCA as (A0 & A1 & A2 & _). unfold fill in A1. rewrite fill_from_length in A1.
  change (length (alloc_slot_items g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes
    s___malloc_alloc_meta d_520 s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local))
    with 553%nat in A1.
  apply ret_pc_even; [lia|]. rewrite Zplus_mod, A2, K2. reflexivity.
Qed.

Section ENF.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx j : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P := B + 16 + stride * idx.
Let N := UNIT * size_class j - Spec.Malloc.IB.
Hypothesis MR : RMREP st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis J : 0 <= j < 48.
Hypothesis HA : active st j = Some g.
Hypothesis MSL : meta_slot st g.
Hypothesis MW : mw_ok mr.
Hypothesis SCg : m_sizeclass mr = j.
Hypothesis STR : stride = UNIT * size_class j.
Hypothesis SO : slot_ok st g b r idx N.
Hypothesis TK : ticks_ok st.

Lemma p9_rnenf_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc,
  0 <= c_mmap_counter (ctx st) < 2^32 -> mem_inv segs m1 ->
  evt segs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) m',
      ms' = MS (mkR (Z_to_bv 64 (za + 0x410)) sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 P) a1' a2' a3' a4' a5' a6' a7'
                   (Z_to_bv 64 (s___malloc_size_classes + j * 2)) s3 s4 s5 (Z_to_bv 64 s___malloc_lock) s7 s8 (Z_to_bv
                     64 s___malloc_size_classes) s10 s11 t3' t4' t5' t6')
              F (Z_to_bv 64 (za + 0x410)) fc None m' (seg_rom segs)
      /\ munch [(P - 3, P)]%Z m1 m' /\ wmono segs m1 m' /\ mem_inv segs m'
      /\ RMREP (enf0_st st g b idx) m' /\ ticks_ok (enf0_st st g b idx))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 idx) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 j) s3 s4 s5 (Z_to_bv 64 s___malloc_lock) s7 s8 (Z_to_bv 64 s___malloc_size_classes) s10 s11 t3
               t4 t5 t6)
        F (Z_to_bv 64 (za + 0x3e4)) fc None m1 (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZORD RMREP RCTXHEAD K_ctxhead K_rctx_head_eq
  K_rmrep_active_read K_rmeta_chunk_facts K_rsize_classes_read ZB_enframe K_renframe_mrep K_rslot_facts st m1 o g b r
  idx j MR UA J HA MSL MW SCg STR SO TK.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq; @K_rmrep_active_read;
  @K_rmeta_chunk_facts; @K_rsize_classes_read; @ZB_enframe; @K_renframe_mrep; @K_rslot_facts; @st; @m1; @o; @g; @b; @r;
  @idx; @j; @MR; @UA; @J; @HA; @MSL; @MW; @SCg; @STR; @SO; @TK]).
  intros until fc. intros CTR MI.
  pose proof (enf_facts st g b r idx j SO) as (Hmem & Hr & Hk & B0 & B16 & IDX & LI32 & SPAN & S16 & SMOD & NOGRP & HDR0 & Q16).
  fold mr in Hmem, IDX, LI32, SPAN, S16, SMOD, NOGRP, HDR0, Q16. fold stride in SPAN, S16, SMOD, NOGRP, HDR0, Q16.
  pose proof (size_class_range j J) as SZR.
  assert (STN : stride = N + 4) by (rewrite STR; unfold N, UNIT, Spec.Malloc.IB; lia).
  assert (NR : 12 <= N < 2^18) by (unfold N, UNIT, Spec.Malloc.IB; lia).
  assert (SPAN1 : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact SPAN]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  destruct (K_rslot_facts st m1 o g b r idx MR UA Hr Hk B0 ltac:(lia) SPAN1 S16 B16 SMOD HDR0)
    as (x3 & x2 & x1 & WRs & Y & E3 & E2 & E1 & CB & R4 & PEND & RC & RI1).
  fold mr in WRs, Y, E3, E2, E1, PEND. fold stride in WRs, Y, E3, E2, E1, PEND. fold B in CB, Y, WRs, PEND. 
  pose proof (K_rmeta_chunk_facts st m1 g MR MSL) as (MM & G0 & GC & GI1 & GI2 & GDJ & GRG).
  atop_facts.
  set (G := conc st g) in *.
  pose proof (GDJ (fst b) r Hr Hk) as GR.
  change (get_meta_rec st g) with mr in MM. unfold meta_cells in MM. rewrite Hmem in MM.
  unfold pw at 3 in MM. cbn [oconc] in MM. unfold meta_word in MM. fold B in MM.
  pose proof (byte_range x3) as X3. pose proof (byte_range x2) as X2. pose proof (byte_range x1) as X1.
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN1.
  pose proof (bytes_at_read segs m1 _ _ 0 1 Y ltac:(zg9) ltac:(cbn; zg9)) as RD4. cbv [take drop Z.to_nat Pos.to_nat
    Pos.iter_op Nat.add] in RD4.
  pose proof (bytes_at_read segs m1 _ _ 1 1 Y ltac:(zg9) ltac:(cbn; zg9)) as RD3. cbv [take drop Z.to_nat Pos.to_nat
    Pos.iter_op Nat.add] in RD3.
  pose proof (bytes_at_read segs m1 _ _ 2 2 Y ltac:(zg9) ltac:(cbn; zg9)) as RD2. cbv [take drop Z.to_nat Pos.to_nat
    Pos.iter_op Nat.add] in RD2.
  rewrite Z.add_0_r in RD4.
  replace (B + 16 + stride * idx - 4 + 1) with (B + 16 + stride * idx - 3) in RD3 by lia.
  replace (B + 16 + stride * idx - 4 + 2) with (B + 16 + stride * idx - 2) in RD2 by lia.
  rewrite <- (le2_lohi (bv_unsigned x2) (bv_unsigned x1)) in RD2 by lia.
  pose proof MW as (LI0 & FB0 & SCR0 & ML0).
  pose proof (p9_ctxhead _ _ MR) as CH.
  atop_facts.
  apply (evtF_evt segs allF). step. step. rewrite ?(unsigned_lit j), ?Z.shiftl_mul_pow2 by zg9. change (2 ^ 3) with 8.
  step. rewrite ?(unsigned_lit j), ?Z.shiftl_mul_pow2 by zg9. change (2 ^ 1) with 2.
  step. step.
  pose proof (K_rsize_classes_read m1 j MI J) as SCRD.
  replace (s___malloc_size_classes + 2 * j) with (s___malloc_size_classes + j * 2) in SCRD by lia.
  step. rewrite zx16_wz by lia. clear SCRD.
  pose proof (K_rmrep_active_read st m1 j (wa (s___malloc_context + 80 + 8 * j)) MR J eq_refl) as RDA. rewrite HA in
    RDA. unfold pw in RDA. cbn [oconc] in RDA. unfold wz in RDA. fold G in RDA.
  replace (wa (s___malloc_context + 80 + 8 * j)) with (Z_to_bv 64 (s___malloc_lock + j * 8 + 88)) in RDA by (unfold wa;
    f_equal; lia).
  step. clear RDA.
  pose proof (rw_cells_read_at segs _ _ _ 12 _ 4 (wa (s___malloc_lock + 20)) CH eq_refl eq_refl
    ltac:(unfold wa; f_equal; lia)) as RDC.
  step. rewrite sx32_wz_sxv by lia. clear RDC.
  step. rewrite (wz_unsigned (size_class j)), Z.shiftl_mul_pow2 by zg9. change (2 ^ 4) with 16.
  step.
  step.
  apply evt_evtF_allF.
  eapply (ZB_enframe _ (Z_to_bv 64 (za + 0x410)) sp gp tp _ _ _ s0 s1 _ _ _ _ _ s3 s4 s5 _ s7 s8 _ s10 s11 _ _ _ _
            (Z_to_bv 64 G) _ (pw st (m_prev mr)) (pw st (m_next mr)) F fc m1 B stride N idx (c_mmap_counter (ctx st))
            (m_avail mr) (m_freed mr) (m_last_idx mr) (m_freeable mr) (m_sizeclass mr) (m_maplen mr) (bv_unsigned x3)
            (bv_unsigned x2 + 256 * bv_unsigned x1)).
  all: lazymatch goal with
       | |- rw_cells _ _ (bv_unsigned _) _ => rewrite (unsigned_lit G) by lia; exact MM
       | |- mem_inv _ _ => exact MI
       | |- wr_at _ _ _ _ => exact WRs
       | |- ov_read_bytes _ _ _ 2 = _ => exact RD2
       | |- ov_read_bytes _ _ _ _ = Some [b8 0] => exact RD4
       | |- ov_read_bytes _ _ _ _ = _ => exact RD3
       | |- bv_unsigned (Z_to_bv 64 _) = _ => rewrite unsigned_lit by lia; unfold N, UNIT, Spec.Malloc.IB; lia
       | |- _ => idtac end.
  all: try (assert_fails (idtac; lazymatch goal with |- forall _ : word, _ => idtac end);
            rewrite (unsigned_lit G) by lia).
  all: try (assert_fails (idtac; lazymatch goal with |- forall _ : Z, _ => idtac | |- forall _ : word, _ => idtac
            | |- _ = (if _ then _ else _) => idtac end); lia).
  1: subst stride; unfold get_stride, UNIT; reflexivity.
  1: intros off' O1 O2; pose proof (Q16 off' O1 O2); lia.
  1: exact (so_maplen _ _ _ _ _ _ SO).
  intros w0 w1 w2 y1 y2 y3 y4 y5 y6 y7 w3 w4 w5 w6 m' EM MI'.
  set (off0 := if bv_unsigned x3 =? 0 then Z.land (c_mmap_counter (ctx st)) 255 else Z.land (bv_unsigned x2 + 256 * bv_unsigned x1 + 1) 255) in EM |- *.
  assert (OFF0 : 0 <= off0 < 256).
  { subst off0. destruct (bv_unsigned x3 =? 0).
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by zg9. apply Z.mod_pos_bound.
      zg9.
    - split; [apply Z.land_nonneg; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by zg9. apply Z.mod_pos_bound.
      zg9. }
  replace ((stride - 4 - N) / 16) with 0 in EM |- * by (rewrite STN; replace (N + 4 - 4 - N) with 0 by lia; reflexivity).
  pose proof (fold_off_le_slack off0 0 OFF0 ltac:(zg9)) as OFF.
  replace (fold_off off0 0) with 0 in EM |- * by lia.
  rewrite Z.mul_0_r, Z.add_0_r in EM |- *.
  rewrite (p9_za_ret 0x410) by zg9.
  assert (S31n : stride - 4 - N < 2^31) by lia.
  assert (SPAN2 : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r)) by (rewrite Z.mul_add_distr_l, Z.mul_1_r; exact SPAN1).
  assert (T1 : 0 <= idx < 32) by lia. assert (T3 : 16 * 0 + N + 4 <= stride) by lia. assert (T0 : 0 <= 0) by zg9. assert
    (TN : 0 <= N) by lia.
  assert (T4 : (stride * idx + 16 * 0) / 16 < 65536) by (apply (Q16 0); zg9).
  destruct (K_renframe_mrep st m1 g b r idx N 0 MR TK Hmem Hr Hk B0 T1 SPAN2 S16 S31n NOGRP T0 TN T3 T4)
    as (MRr & TKr & CONCr & FSTr & SNDr). clear T1 T3 T0 TN T4.
  rewrite Z.mul_0_r, Z.add_0_r in MRr.
  change (conc st b) with B in MRr. change (get_stride (get_meta_rec st g)) with stride in MRr.
  fold P in MRr, EM. rewrite <- EM in MRr.
  destruct (enf0_st_eq st g b r idx j STR SO) as [E1st _]. fold N in E1st. rewrite E1st in MRr, TKr.
  assert (EM' : m' = write_to_mem (write_to_mem (write_to_mem m1 (wa (P - 3)) [b8 idx]) (wa (P - 2)) (le2 (wz ((P - B - 16) / 16)))) (wa (P - 3)) [b8 (Z.land idx 31 + Z.shiftl 0 5)]).
  { rewrite EM. unfold p9_renframe_tail_mem, p9_renframe_off_mem. cbn [Z.eqb].
    replace (P + stride - 4 - P - N) with 0 by lia. cbn [Z.eqb Z.leb]. reflexivity. }
  assert (MU : munch [(P - 3, P)]%Z m1 m').
  { rewrite EM'. apply munch_write; [| lia| cbn; lia| cbn; lia].
    apply munch_write; [| lia| cbn; lia| cbn; lia].
    apply munch_write; [apply munch_refl| lia| cbn; lia| cbn; lia]. }
  assert (WM : wmono segs m1 m').
  { rewrite EM'. apply wmono_write. apply wmono_write. apply wmono_write. apply wmono_refl. }
  do 14 eexists. exists m'.
  split; [unfold P, G; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact MRr| exact TKr].
Qed.

Lemma p9_renfD_walk :
  forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (mt : aptr) (cnt : Z) mC,
  meta_slot st mt -> mw_ok (get_meta_rec st mt) -> 1 <= cnt <= 32 ->
  RMREP (enf0_st st g b idx) mC -> ticks_ok (enf0_st st g b idx) -> mem_inv segs mC ->
  evt segs (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (conc st mt)) (Z_to_bv 64 P) (Z_to_bv 64 (cnt + 1)) (Z_to_bv 64 (P + 12)) a3 a4 a5 a6 a7
                   s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x438)) fc None m' (seg_rom segs)
      /\ munch [(conc st mt, conc st mt + 40); (P - 3, P - 2)]%Z mC m' /\ wmono segs mC m' /\ mem_inv segs m'
      /\ RMREP (wr8 (fst b, snd b + (16 + stride * idx) + -3) (Z.lor (Z.land idx 31) 192)
                 (put_meta mt (m_set_maplen 0 (get_meta_rec st mt)) (enf0_st st g b idx))) m'
      /\ ticks_ok (wr8 (fst b, snd b + (16 + stride * idx) + -3) (Z.lor (Z.land idx 31) 192)
                 (put_meta mt (m_set_maplen 0 (get_meta_rec st mt)) (enf0_st st g b idx))))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (conc st mt)) (Z_to_bv 64 P) a1 a2 a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x410)) fc None mC (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local img_lo img_rw img_top ZCA ZOK RMREP
  K_shadow_wr K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rmeta_chunk_facts K_rregion_facts
  K_rmrep_shadow_read K_rmrep_wr8 st m1 g b r idx j MR SO TK.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @img_lo; @img_rw; @img_top; @ZCA; @ZOK; @RMREP; @K_shadow_wr; @K_rmeta_slot_bounds; @K_rmrep_meta_chunk;
  @K_rmrep_put_meta_frame; @K_rmeta_chunk_facts; @K_rregion_facts; @K_rmrep_shadow_read; @K_rmrep_wr8; @st; @m1; @g; @b;
  @r; @idx; @j; @MR; @SO; @TK]).
  intros until mC. intros MST MWT CR MRC TKC MIC.
  pose proof (enf_facts st g b r idx j SO) as (Hmem & Hr & Hk & B0 & B16 & IDX & LI32 & SPAN & S16 & SMOD & NOGRP & HDR0 & Q16).
  fold mr in Hmem, IDX, LI32, SPAN, S16, SMOD, NOGRP, HDR0, Q16. fold stride in SPAN, S16, SMOD, NOGRP, HDR0, Q16.
  assert (SPAN1 : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact SPAN]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN1.
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  pose proof (K_rregion_facts st m1 (fst b) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). atop_facts.
  assert (CB : B = r_base r + snd b) by (unfold B; apply conc_region'; exact Hr).
  set (st0' := enf0_st st g b idx) in *.
  assert (MST0 : meta_slot st0' mt) by (eapply meta_slot_same_areas; [| exact MST]; reflexivity).
  pose proof (K_rmeta_slot_bounds st0' mC mt MRC MST0) as (Tpos & TC & TI & _ & _).
  change (conc st0' mt) with (conc st mt) in Tpos, TC, TI.
  pose proof (K_rmeta_chunk_facts st0' mC mt MRC MST0) as (_ & _ & _ & _ & _ & GDJ & _).
  assert (RG0 : s_regions st0' = s_regions st) by (unfold st0', enf0_st, wr16; rewrite !s_regions_wr8; reflexivity).
  assert (GR0 : s_groups st0' = s_groups st) by (unfold st0', enf0_st, wr16; rewrite !s_groups_wr8; reflexivity).
  rewrite RG0 in GDJ. pose proof (GDJ (fst b) r Hr Hk) as TDJ. change (conc st0' mt) with (conc st mt) in TDJ.
  pose proof (munch_refl [(conc st mt, conc st mt + 40); (P - 3, P - 2)]%Z mC) as MU. pose proof (wmono_refl segs mC) as
    WM.
  pose proof MWT as (LI0 & FB0 & SCR0 & ML0). pose proof (meta_word_range _ MWT) as MWR.
  atop_facts.
  rmchunk MRC MST0 CH. change (conc st0' mt) with (conc st mt) in CH. change (get_meta_rec st0' mt) with (get_meta_rec st mt) in CH.
  apply (evtF_evt segs allF).
  rmeta_open (conc st mt) MUt WMt.
  step.
  step. step. rewrite ?(unsigned_lit (meta_word (get_meta_rec st mt))) by lia.
  set (w := meta_word (get_meta_rec st mt)) in *.
  change 4095 with (Z.ones 12). rewrite Z.land_ones by zg9. change (2 ^ 12) with 4096.
  rewrite (meta_word_mod4096 st g b idx j _ MWT).
  step.
  lazymatch goal with H : rw_cells segs ?mX (conc st mt) _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR5 : RMREP (put_meta mt (m_set_maplen 0 (get_meta_rec st mt)) st0') mX);
    [ eapply K_rmrep_put_meta_frame; [exact MRC| exact MST0| exact MUt| exact WMt|];
      eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
      unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed m_set_maplen oconc]; reflexivity
    | clear MUt WMt H ] end.
  set (st5 := put_meta mt (m_set_maplen 0 (get_meta_rec st mt)) st0') in *.
  assert (TK5 : ticks_ok st5) by (exact (ticks_ok_upd_meta st0' mt (fun _ => m_set_maplen 0 (get_meta_rec st mt)) TKC)).
  pose proof (land31_range idx) as L31.
  assert (K3 : cell_read (get_shadow st5 (fst b)) (snd b + (16 + stride * idx) + -3) = Known (Z.land idx 31)).
  { change (get_shadow st5 (fst b)) with (get_shadow st0' (fst b)). unfold st0', enf0_st.
    rewrite (cell_read_wr8_same (wr8 _ _ (wr16 _ _ st)) (fst b, snd b + (16 + stride * idx) + -3) (Z.land idx 31 + Z.shiftl 0 5));
      [| apply ticks_ok_wr8, ticks_ok_wr16; exact TK | change (Z.shiftl 0 5) with 0; lia].
    change (Z.shiftl 0 5) with 0. rewrite Z.add_0_r. reflexivity. }
  destruct (K_rmrep_shadow_read st5 _ (fst b) r (snd b + (16 + stride * idx) + -3) (Z.land idx 31) MR5 Hr Hk ltac:(lia)
    K3) as [RDK _].
  replace (wa (r_base r + (snd b + (16 + stride * idx) + -3))) with (Z_to_bv 64 (P + -3)) in RDK
    by (unfold wa; f_equal; unfold P; lia).
  step.
  rewrite ?zxb_b8, ?b8_unsigned by lia. clear RDK. rewrite ?(unsigned_lit P) by (unfold P; lia).
  step. rewrite ?(unsigned_lit cnt), ?swrap32_small by lia.
  step.
  rewrite ?(wz_unsigned (Z.land idx 31)), ?(unsigned_lit (Z.land idx 31)) by lia. rewrite <- (Z.land_assoc idx 31 31).
    change (Z.land 31 31) with 31.
  step. rewrite ?(unsigned_lit (Z.land idx 31)) by lia.
  pose proof (K_shadow_wr _ _ (fst b) r MR5 Hr Hk) as WR5.
  pose proof (wr_at_store_ok segs _ _ _ (snd b + (16 + stride * idx) + -3) 1 WR5 ltac:(lia) ltac:(lia)) as SOK.
  replace (wa (r_base r + (snd b + (16 + stride * idx) + -3))) with (Z_to_bv 64 (P + -3)) in SOK
    by (unfold wa; f_equal; unfold P; lia).
  st1.
  assert (RG5 : s_regions st5 = s_regions st) by (unfold st5; exact RG0).
  assert (GR5 : s_groups st5 = s_groups st) by (unfold st5; exact GR0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_wr8 st5 mX (fst b, snd b + (16 + stride * idx) + -3) (Z.lor (Z.land idx 31) 192) r MR5 TK5) as
      MR6 end.
  cbn [fst snd] in MR6. rewrite RG5, GR5 in MR6.
  assert (LOR : 0 <= Z.lor (Z.land idx 31) 192 < 256) by (rewrite p9_lor_192 by lia; lia).
  specialize (MR6 Hr Hk ltac:(lia) ltac:(intros b' gh' Hb' Hf'; destruct (NOGRP b' gh' Hb' Hf'); lia) ltac:(lia)).
  replace (r_base r + (snd b + (16 + stride * idx) + -3)) with (P - 3) in MR6 by (unfold P; lia).
  rewrite <- (p9_lor_192 (Z.land idx 31)) by lia.
  rraw_store_finish0 (P - 3) [b8 (Z.lor (Z.land idx 31) 192)] MU WM SOK.
  step. rewrite ?(unsigned_lit P) by (unfold P; lia).
  apply evtF_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact MR6| apply ticks_ok_wr8; exact TK5].
Qed.
Lemma p9_rzero_loop_walk : forall k (i szc cnt : Z) stz mC0 mC
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  Z.of_nat k = cnt + 1 - i -> 0 <= i <= cnt -> 1 <= szc -> 0 <= cnt < 4096 -> 16 + 16 * szc * cnt <= stride ->
  s_regions stz = s_regions st -> s_groups stz = s_groups st ->
  RMREP stz mC -> ticks_ok stz -> mem_inv segs mC ->
  munch [(P + 12, P + 12 + 16 * szc * cnt + 1)]%Z mC0 mC -> wmono segs mC0 mC ->
  evt segs (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (cnt - 1)) (Z_to_bv 64 (cnt - 1)) a3 a4 a5 a6 a7
                   s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 (Z_to_bv 64 (16 * szc)) (Z_to_bv 64 cnt) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x708)) fc None m' (seg_rom segs)
      /\ munch [(P + 12, P + 12 + 16 * szc * cnt + 1)]%Z mC0 m' /\ wmono segs mC0 m' /\ mem_inv segs m'
      /\ RMREP (zero_hdrs (pp st g b idx) (16 * szc) i k stz) m' /\ ticks_ok (zero_hdrs (pp st g b idx) (16 * szc) i k
        stz)
      /\ s_regions (zero_hdrs (pp st g b idx) (16 * szc) i k stz) = s_regions st /\ s_groups (zero_hdrs (pp st g b idx) (16 * szc) i k stz) = s_groups st
      /\ (forall x, (forall j, i <= j <= cnt -> bv_unsigned x <> P + 12 + 16 * szc * j) -> m' x = mC x))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (cnt + 1 - i)) (Z_to_bv 64 (P + 12 + 16 * szc * i)) a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 cnt) s4 s5 s6 s7 (Z_to_bv 64 (16 * szc)) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x438)) fc None mC (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local img_lo img_rw img_top ZCA ZOK RMREP RWF K_wf
  K_shadow_wr K_rregion_facts K_rgroup_conc K_rmrep_wr8 st m1 g b r idx j MR SO.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @img_lo; @img_rw; @img_top; @ZCA; @ZOK; @RMREP; @RWF; @K_wf; @K_shadow_wr; @K_rregion_facts; @K_rgroup_conc;
  @K_rmrep_wr8; @st; @m1; @g; @b; @r; @idx; @j; @MR; @SO]).
  induction k as [|k IH]; intros until fc; intros HK HI SZC CNT FIT RGz GRz MRz TKz MIz MU WM.
  { exfalso. lia. }
  pose proof (enf_facts st g b r idx j SO) as (Hmem & Hr & Hk & B0 & B16 & IDX & LI32 & SPAN & S16 & SMOD & NOGRP & HDR0 & Q16).
  fold mr in Hmem, IDX, LI32, SPAN, S16, SMOD, NOGRP, HDR0, Q16. fold stride in SPAN, S16, SMOD, NOGRP, HDR0, Q16.
  assert (SPAN1 : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r)).
  { eapply Z.le_trans; [|exact SPAN]. apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite Z.mul_add_distr_l, Z.mul_1_r in SPAN1.
  assert (SK : 0 <= stride * idx) by (apply Z.mul_nonneg_nonneg; lia).
  assert (SZI : 0 <= 16 * szc * i <= 16 * szc * cnt) by (split; [apply Z.mul_nonneg_nonneg; lia| apply Z.mul_le_mono_nonneg_l; lia]).
  pose proof (K_rregion_facts st m1 (fst b) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). atop_facts.
  assert (CB : B = r_base r + snd b) by (unfold B; apply conc_region'; exact Hr).
  assert (Hr' : (s_regions stz) !! (fst b) = Some r) by (rewrite RGz; exact Hr).
  pose proof (K_shadow_wr _ _ (fst b) r MRz Hr' Hk) as WRz.
  pose proof (wr_at_store_ok segs _ _ _ (snd b + (16 + stride * idx) + (16 + i * (16 * szc) - 4)) 1 WRz ltac:(lia)
    ltac:(lia)) as SOK.
  replace (wa (r_base r + (snd b + (16 + stride * idx) + (16 + i * (16 * szc) - 4)))) with (Z_to_bv 64 (P + 12 + 16 * szc * i)) in SOK
    by (unfold wa; f_equal; unfold P; lia).
  apply (evtF_evt segs allF). st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_wr8 stz mX (aadd (pp st g b idx) (UNIT + i * (16 * szc) - 4)) 0 r MRz TKz) as MR2 end.
  unfold aadd, pp, UNIT in MR2. cbn [fst snd] in MR2. fold mr in MR2. fold stride in MR2. rewrite GRz in MR2.
  specialize (MR2 Hr' Hk ltac:(lia)).
  assert (NOG : forall b0 gh, (s_groups st) !! b0 = Some gh -> fst b0 = fst b ->
            ~ snd b0 <= snd b + (16 + stride * idx) + (16 + i * (16 * szc) - 4) < snd b0 + 9).
  { intros b0 gh Hb0 Hf0 CONTRA.
    destruct (K_rgroup_conc st b0 gh (K_wf _ _ MR) Hb0) as (r0 & _ & _ & _ & _ & _ & M16 & _ & _).
    destruct (NOGRP b0 gh Hb0 Hf0) as [LE|GE]; [lia|].
    assert (E0 : snd b0 = 16 * (snd b0 / 16)) by (pose proof (Z.div_mod (snd b0) 16 ltac:(zg9)); lia).
    assert (E1 : snd b = 16 * (snd b / 16)) by (pose proof (Z.div_mod (snd b) 16 ltac:(zg9)); lia).
    assert (E2 : stride = 16 * (stride / 16)) by (pose proof (Z.div_mod stride 16 ltac:(zg9)); lia).
    clear - E0 E1 E2 CONTRA. nia. }
  specialize (MR2 NOG ltac:(zg9)). clear NOG.
  replace (r_base r + (snd b + (16 + stride * idx) + (16 + i * (16 * szc) - 4))) with (P + 12 + 16 * szc * i) in MR2 by (unfold P; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa (P + 12 + 16 * szc * i)) [b8 0])
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa; f_equal; lia);
    assert (PW0 : forall u, 0 <= u < 2^64 -> u <> P + 12 + 16 * szc * i -> write_to_mem mX (wa (P + 12 + 16 * szc * i)) [b8 0] (wa u) = mX (wa u));
    [ intros u Hu Hux;
      rewrite write_to_mem_spec by (cbn; lia); rewrite wa_unsigned by lia; cbn [length]; replace (Z.of_nat 1) with 1 by reflexivity;
      destruct (Z.leb_spec0 (P + 12 + 16 * szc * i) u); destruct (Z.ltb_spec0 u (P + 12 + 16 * szc * i + 1)); cbn [andb]; try reflexivity;
      exfalso; lia
    | apply (munch_write _ _ mX (P + 12 + 16 * szc * i) [b8 0]) in MU; [| lia | cbn [length]; replace (Z.of_nat 1) with 1 by reflexivity; lia | cbn [length inside]; replace (Z.of_nat 1) with 1 by reflexivity; lia];
      apply (wmono_write segs _ mX (wa (P + 12 + 16 * szc * i)) [b8 0]) in WM;
      lazymatch goal with HI : mem_inv segs mX |- _ =>
        apply (mem_inv_store segs mX (wa (P + 12 + 16 * szc * i)) [b8 0]) in HI;
        [| first [ exact SOK | replace (wa (P + 12 + 16 * szc * i)) with a by (unfold wa; f_equal; lia); exact SOK ] ]
      end;
      clear SOK;
      let m' := fresh "m" in remember (write_to_mem mX (wa (P + 12 + 16 * szc * i)) [b8 0]) as m' eqn:Em'; clear Em' ]
  end.
  step. rewrite ?(unsigned_lit (cnt + 1 - i)) by lia.
  step. rewrite ?unsigned_lit by lia.
  step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    replace (cnt + 1 - i + -1) with (cnt + 1 - (i + 1)) by lia.
    replace (P + 12 + 16 * szc * i + 16 * szc) with (P + 12 + 16 * szc * (i + 1)) by lia.
    cbn [zero_hdrs]. unfold aadd, pp, UNIT. cbn [fst snd]. fold mr. fold stride.
    apply evt_evtF_allF. eapply evt_mono.
    { (eapply (IH (i + 1) szc cnt);
      [ lia | lia | exact SZC | exact CNT | exact FIT
      | rewrite s_regions_wr8; exact RGz
      | rewrite s_groups_wr8; exact GRz
      | exact MR2
      | apply ticks_ok_wr8; exact TKz
      | assumption | exact MU | exact WM ]). }
    cbv beta. intros ms' (m' & -> & X1 & X2 & X3 & X4 & X5 & X6 & X7 & PW).
    eexists. split; [reflexivity|]. split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|].
    split; [exact X6|]. split; [exact X7|].
    intros x Hx. rewrite (PW x) by (intros jj Hjj; apply Hx; lia).
    pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2^64) in XR.
    rewrite <- (Z_to_bv_bv_unsigned x). unfold wa in PW0. apply PW0; [lia|]. apply Hx. lia.
  -
    assert (Ei : i = cnt) by lia. destruct k; [| exfalso; lia].
    step. rewrite ?(unsigned_lit cnt) by lia. replace (cnt + -1) with (cnt - 1) by lia. step. step. step.
    apply evtF_done. eexists. split; [reflexivity|].
    cbn [zero_hdrs]. unfold aadd, pp, UNIT. cbn [fst snd]. fold mr. fold stride.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact MR2|]. split; [apply ticks_ok_wr8; exact TKz|].
    split; [rewrite s_regions_wr8; exact RGz|]. split; [rewrite s_groups_wr8; exact GRz|].
    intros x Hx. pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2^64) in XR.
    rewrite <- (Z_to_bv_bv_unsigned x). unfold wa in PW0. apply PW0; [lia|]. apply Hx. lia.
Qed.
End ENF.

Section TAIL.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr) (r : region).
Let G := conc stT mt.
Let P := conc stT p.
Let AV := mask_upto ai.
Let FR := mask_upto (cnt - 1) - mask_upto ai.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml < 2^52.
Hypothesis MST : meta_slot stT mt.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis Hr : (s_regions stT) !! (fst p) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis P0 : 0 <= snd p.
Hypothesis P16 : snd p mod 16 = 0.
Hypothesis PEND : snd p + 16 <= round_up_pg (r_len r).
Hypothesis GNONE : (s_groups stT) !! p = None.
Hypothesis NOGRP : forall b' gh, (s_groups stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <= snd b'.
Hypothesis OLD12 : forall o v t, snd p <= o < snd p + 12 ->
  (r_cells (get_shadow stT (fst p))) !! o = Some (v, t) -> (t < s_tick stT)%N.
Hypothesis UR : 0 <= usage stT sc < 2^60.
Hypothesis ACT : active stT sc = None.
Hypothesis TK : ticks_ok stT.

Definition p9_rtailW : list (Z * Z) :=
  [(s___malloc_context + 464 + 8 * sc, s___malloc_context + 464 + 8 * sc + 8); (G, G + 40); (P, P + 9);
    (s___malloc_context + 80 + 8 * sc, s___malloc_context + 80 + 8 * sc + 8)]%Z.

Lemma p9_rtail_walk :
  forall (ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s8 s10 s11 t3 t4 t5 t6 : word) F fc mC,
  RMREP stT mC -> mem_inv segs mC ->
  evt segs (fun ms' => exists (s0' a1' a2' a3' a4' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0' (Z_to_bv 64 G) (Z_to_bv 64 0) a1' a2' a3' a4' a5 a6 a7
                   s2 s3 s4 (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) s6 (Z_to_bv 64 (s___malloc_lock + 8 * sc))
                     s8 (Z_to_bv 64 cnt) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x860)) fc None m' (seg_rom segs)
      /\ munch p9_rtailW mC m' /\ wmono segs mC m' /\ mem_inv segs m'
      /\ RMREP (stFin stT sc cnt ai ml mt p) m' /\ ticks_ok (stFin stT sc cnt ai ml mt p))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G) (Z_to_bv 64 P) (Z_to_bv 64 (cnt - 1)) (Z_to_bv 64 ai) a3 a4 a5 a6 a7
             s2 s3 s4 (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) s6 (Z_to_bv 64 (s___malloc_lock + 8 * sc)) s8
               (Z_to_bv 64 cnt) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x708)) fc None mC (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RWF RREPFOOT
  K_actives K_usages K_wf K_wf_dj K_shadow_wr K_rrepfoot_eq K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_set_active
  K_rmrep_put_meta_frame K_rmeta_chunk_facts K_rregion_facts K_rmrep_hdr_havoc K_rmrep_usage_read K_rmrep_set_usage
  K_rwr_at_bytes_exist K_rmrep_transport_unowned K_rmrep_put_group_new K_rarea_conc K_rarea_lr_lo
  K_rregions_wf_restatics K_rgroup_conc stT sc cnt ai ml mt p r SC CNT AI ML MST REC Hr Hk P0 P16 PEND GNONE NOGRP OLD12
  ACT TK.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RWF; @RREPFOOT; @K_actives; @K_usages; @K_wf;
  @K_wf_dj; @K_shadow_wr; @K_rrepfoot_eq; @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_set_active;
  @K_rmrep_put_meta_frame; @K_rmeta_chunk_facts; @K_rregion_facts; @K_rmrep_hdr_havoc; @K_rmrep_usage_read;
  @K_rmrep_set_usage; @K_rwr_at_bytes_exist; @K_rmrep_transport_unowned; @K_rmrep_put_group_new; @K_rarea_conc;
  @K_rarea_lr_lo; @K_rregions_wf_restatics; @K_rgroup_conc; @stT; @sc; @cnt; @ai; @ml; @mt; @p; @r; @SC; @CNT; @AI; @ML;
  @MST; @REC; @Hr; @Hk; @P0; @P16; @PEND; @GNONE; @NOGRP; @OLD12; @ACT; @TK]).
  intros until mC. intros MR MI.
  pose proof (munch_refl p9_rtailW mC) as MU. pose proof (wmono_refl segs mC) as WM. unfold p9_rtailW in MU.
  pose proof (K_rmeta_slot_bounds stT mC mt MR MST) as (Gpos & GC & GI & G4 & _). fold G in Gpos, GC, GI, G4.
  pose proof (K_rregion_facts stT mC (fst p) r MR Hr) as (R4 & RAL & RC & RI1 & RI2). atop_facts.
  assert (CP : P = r_base r + snd p) by (unfold P; apply conc_region'; exact Hr).
  pose proof (AV_FR_range stT cnt ai mt p CNT AI P0) as (AVR & FRR & AV1R). fold AV in AVR, AV1R. fold AV FR in FRR.
  destruct (K_rmrep_hdr_havoc stT mC p MR TK) as [MRA TKA]. fold (stA stT p) in MRA, TKA.
  atop_facts.
  pose proof (K_rmrep_usage_read (stA stT p) mC sc (wa (s___malloc_context + 464 + 8 * sc)) MRA SC eq_refl) as RDU.
  change (usage (stA stT p) sc) with (usage stT sc) in RDU.
  replace (wa (s___malloc_context + 464 + 8 * sc)) with (Z_to_bv 64 (s___malloc_lock + 8 * sc + 472)) in RDU by (unfold
    wa; f_equal; lia).
  apply (evtF_evt segs allF). step. clear RDU.
  step. rewrite ?(wz_unsigned (usage stT sc)), ?(unsigned_lit cnt) by lia. step.
  pose proof (K_usages _ _ MRA) as USG.
  pose proof (u64arr_store_ok segs _ _ (usages (stA stT p)) sc (wa (s___malloc_context + 464 + 8 * sc)) USG
                ltac:(rewrite usages_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear USG.
  replace (wa (s___malloc_context + 464 + 8 * sc)) with (Z_to_bv 64 (s___malloc_lock + 8 * sc + 472)) in SOK by (unfold
    wa; f_equal; lia).
  st1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_usage (stA stT p) mX sc (usage stT sc + cnt) MRA SC) as MRB; idtac; fold (stB stT sc cnt p)
      in MRB end.
  rraw_store_finish0 (s___malloc_context + 464 + 8 * sc) (le8 (wz (usage stT sc + cnt))) MU WM SOK.
  assert (TKB : ticks_ok (stB stT sc cnt p)) by exact TKA.
  assert (MSTB : meta_slot (stB stT sc cnt p) mt) by (eapply meta_slot_same_areas; [| exact MST]; reflexivity).
  clear MRA TKA.
  step. rewrite ?(unsigned_lit ai) by lia. rewrite ASlot_W14.sllw2_word by lia.
  step.
  set (v3 := Z_to_bv 64 (bv_unsigned (wz (sxv (2 ^ (ai + 1)))) + -1)).
  rmchunk MRB MSTB CH. change (conc (stB stT sc cnt p) mt) with G in CH. change (get_meta_rec (stB stT sc cnt p) mt) with (get_meta_rec stT mt) in CH.
  rewrite REC in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc] in CH.
  replace (meta_word _) with (4096 * ml) in CH by (unfold meta_word; cbn; lia).
  rmeta_open G MUa WMa.
  step. step.
  assert (V3 : bv_unsigned v3 mod 2^32 = AV mod 2^32).
  { subst v3. rewrite p9_unsigned_mod32_pred_sxv. unfold AV, mask_upto. reflexivity. }
  rewrite (p9_sx32_congr v3 AV V3).
  step. rewrite ?(unsigned_lit (cnt - 1)) by lia. rewrite ASlot_W14.sllw2_word by lia. replace (cnt - 1 + 1) with cnt by lia.
  step. step.
  set (v4 := Z_to_bv 64 (bv_swrap 32 (2 ^ cnt) + Z.lxor (bv_unsigned (wz (sxv AV))) 18446744073709551615)).
  assert (V4 : bv_unsigned v4 mod 2^32 = FR mod 2^32).
  { subst v4. rewrite p9_unsigned_mod32_swrap_add_not. unfold FR, AV, mask_upto. replace (cnt - 1 + 1) with cnt by lia.
    reflexivity. }
  step. step.
  lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRC : RMREP (stC stT sc cnt ai ml mt p) mX);
    [ eapply K_rmrep_put_meta_frame; [exact MRB| exact MSTB| exact MUa| exact WMa|];
      eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
      unfold meta_cells, recA, pw; cbn [m_prev m_next m_mem m_avail m_freed oconc cells_bytes cbytes app];
      change (conc (stB stT sc cnt p) p) with P; unfold wz at 3 4;
      rewrite (le4_congr v3 (Z_to_bv 64 AV)) by (rewrite V3, unsigned_lit by lia; reflexivity);
      rewrite (le4_congr v4 (Z_to_bv 64 FR)) by (rewrite V4, unsigned_lit by lia; reflexivity);
      replace (meta_word _) with (4096 * ml) by (unfold meta_word; cbn; lia); reflexivity
    | clear MUa WMa; rename H into CH1 ] end.
  assert (TKC : ticks_ok (stC stT sc cnt ai ml mt p)) by (exact (ticks_ok_upd_meta (stB stT sc cnt p) mt (fun _ => recA cnt ai ml p) TKB)).
  assert (MSTC : meta_slot (stC stT sc cnt ai ml mt p) mt) by (eapply meta_slot_same_areas; [| exact MST]; reflexivity).
  clear MRB TKB MSTB.
  pose proof (K_rregions_wf_restatics (stC stT sc cnt ai ml mt p) stT eq_refl eq_refl eq_refl eq_refl (K_wf _ _ MRC)) as
    WFC. pose proof (K_wf_dj _ WFC) as DJ.
  pose proof (K_shadow_wr _ _ _ _ MRC Hr Hk) as WR.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    destruct (K_rwr_at_bytes_exist mX P 9 ltac:(eapply wr_at_sub; [exact WR| lia| lia]) ltac:(zg9) ltac:(lia)) as (hb &
      LHB & HB) end.
  destruct hb as [|y0 [|y1 [|y2 [|y3 [|y4 [|y5 [|y6 [|y7 [|y8 [|? ?]]]]]]]]]]; try (cbn in LHB; discriminate).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (HDR : rw_cells segs mX P [CB 8 [y0; y1; y2; y3; y4; y5; y6; y7]; C1 y8]);
    [ apply rw_cells_of_bytes; [cbn; repeat split; reflexivity| exact HB| cbn; eapply wr_at_sub; [exact WR| lia| lia]]
    | clear HB LHB ] end.
  pose proof (K_rmeta_chunk_facts (stC stT sc cnt ai ml mt p) _ mt MRC MSTC) as (_ & _ & _ & _ & _ & GRG & _).
  pose proof (GRG (fst p) r Hr Hk) as GX. change (conc (stC stT sc cnt ai ml mt p) mt) with G in GX. clear GRG.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (munch_refl [(P, P + 9)]%Z mX) as MUb; pose proof (wmono_refl segs mX) as WMb end.
  step.
  step.
  pose proof (byte_range y8) as Y8.
  step. unfold zxb.
  step. rewrite ?(unsigned_lit ai) by lia.
  replace (Z.land ai 31) with ai by (change 31 with (Z.ones 5); rewrite Z.land_ones, Z.mod_small by zg9; reflexivity).
  step. rewrite ?(unsigned_lit (cnt - 1)) by lia.
  replace (Z.land (cnt - 1) 31) with (cnt - 1) by (change 31 with (Z.ones 5); rewrite Z.land_ones, Z.mod_small by zg9;
    reflexivity).
  step. rewrite ?(unsigned_lit (bv_unsigned y8)) by lia.
  step.
  pose proof (land_upper (bv_unsigned y8) 224 ltac:(lia) ltac:(zg9)) as L8R.
  rewrite ?(unsigned_lit (Z.land (bv_unsigned y8) 224)), ?(unsigned_lit ai) by lia.
  rewrite (p9_land224_m32 (bv_unsigned y8)) by lia.
  pose proof (hdr_byte_facts (bv_unsigned y8) ai Y8 ltac:(lia)) as [W8R W8L].
  set (nbv := Z.lor (Z.land (bv_unsigned y8) 18446744073709551584) ai) in *.
  step. rewrite (le1_mod nbv). mem_after_store. rewrite (Z.mod_small nbv 256) in * by lia.
  lazymatch goal with H : rw_cells segs ?mX P _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    rename H into HDR2;
    assert (MRC2 : RMREP (stC stT sc cnt ai ml mt p) mX);
    [ eapply (K_rmrep_transport_unowned _ _ _ _ MRC MUb WMb)
    | assert (MRD : RMREP (stD stT sc cnt ai ml mt p) mX);
      [ eapply (K_rmrep_put_group_new (stC stT sc cnt ai ml mt p) mX p mt ai r (b8 nbv) MRC2 GNONE Hr Hk P0 PEND P16);
        [ change (conc (stC stT sc cnt ai ml mt p) p) with P; unfold pw, wz; cbn [oconc]; change (conc (stC stT sc cnt ai ml mt p) mt) with G; exact HDR2
        | rewrite b8_unsigned by lia; rewrite W8L; symmetry; change 31 with (Z.ones 5); rewrite Z.land_ones, Z.mod_small by lia; reflexivity ]
      | ] ] end.
  {
    intros lo' hi' a [E|[]] Ha. inversion E; subst lo' hi'. intros RF. rewrite K_rrepfoot_eq in RF.
    pose proof (lr_lo_group r Hk) as LRr. specialize (RI1 ltac:(lia)). specialize (RI2 ltac:(lia)).
    destruct RF as [X1|[X2|[X3|[X4|[(ak & ar & Hak & Rak)|[(b & gh & Hb & Rb)|[(q & rq & v & Hq & Kq & Rq & Cq)|[X5|X6]]]]]]]].
    - clear - P0 PEND RI2 CP Ha X1 ZORD; lia.
    - clear - P0 PEND RI2 CP Ha X2 ZORD; lia.
    - clear - P0 PEND RI2 CP Ha X3 ZORD; lia.
    - clear - P0 PEND RI2 CP Ha X4 ZORD; lia.
    - change (s_areas (stC stT sc cnt ai ml mt p)) with (s_areas stT) in Hak. change (conc (stC stT sc cnt ai ml mt p) ak) with (conc stT ak) in Rak.
      destruct (K_rarea_conc stT ak ar WFC Hak) as (rga & Hra & Ca & Sa0 & Sa1 & _ & NK & _).
      assert (NE : fst ak <> fst p) by (intros EQ; rewrite EQ, Hr in Hra; injection Hra as E'; apply NK; rewrite <- E'; exact Hk).
      pose proof (K_rarea_lr_lo stT ak ar rga WFC Hak Hra). destruct (DJ _ _ _ _ Hra Hr NE) as [D|D]; lia.
    - change (s_groups (stC stT sc cnt ai ml mt p)) with (s_groups stT) in Hb. change (conc (stC stT sc cnt ai ml mt p) b) with (conc stT b) in Rb.
      destruct (K_rgroup_conc stT b gh WFC Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _).
      destruct (N.eq_dec (fst b) (fst p)) as [EQ|NE].
      + rewrite EQ, Hr in Hrb. inversion Hrb; subst rb. destruct (NOGRP b gh Hb EQ); lia.
      + pose proof (lr_lo_group rb Kb). destruct (DJ _ _ _ _ Hrb Hr NE) as [D|D]; lia.
    - change (s_regions (stC stT sc cnt ai ml mt p)) with (s_regions stT) in Hq. change (get_shadow (stC stT sc cnt ai ml mt p) q) with (get_shadow (hdr_havoc p stT) q) in Cq.
      destruct (N.eq_dec q (fst p)) as [->|NE].
      + rewrite Hr in Hq. inversion Hq; subst rq.
        destruct (cell_read_hdr_havoc_old stT p (a - r_base r - snd p) P16 ltac:(lia)
                    ltac:(intros v' t' Hc; eapply (OLD12 (snd p + (a - r_base r - snd p))); [lia| exact Hc])) as [h Hh].
        replace (snd p + (a - r_base r - snd p)) with (a - r_base r) in Hh by lia. rewrite Hh in Cq. discriminate.
      + pose proof (lr_lo_group rq Kq). destruct (DJ _ _ _ _ Hq Hr NE) as [D|D]; lia.
    - clear - P0 PEND RI2 CP Ha X5 ZORD; lia.
    - clear - P0 PEND RI2 CP Ha X6 ZORD; lia. }
  clear MRC MRC2 MUb WMb HDR2.
  assert (TKD : ticks_ok (stD stT sc cnt ai ml mt p)) by exact TKC.
  assert (MSTD : meta_slot (stD stT sc cnt ai ml mt p) mt) by (eapply meta_slot_same_areas; [| exact MST]; reflexivity).
  clear TKC MSTC.
  pose proof (K_actives _ _ MRD) as ACTS. pose proof (actives_length (stD stT sc cnt ai ml mt p)) as LACT.
  rmchunk MRD MSTD CH.
  change (get_meta_rec (stD stT sc cnt ai ml mt p) mt) with (get_meta_rec (put_meta mt (recA cnt ai ml p) (stB stT sc cnt p)) mt) in CH. rewrite get_meta_rec_put_same in CH.
  unfold recA in CH. cbn [m_prev m_next m_mem m_avail m_freed] in CH. unfold pw in CH. cbn [oconc] in CH.
  change (conc (stD stT sc cnt ai ml mt p) mt) with G in CH. change (conc (stD stT sc cnt ai ml mt p) p) with P in CH. unfold wz in CH.
  set (W := meta_word _) in CH. assert (EW : W = 4096 * ml) by (subst W; unfold meta_word; cbn; lia). clearbody W.
  rmeta_open G MUc WMc. clear CH1.
  assert (SH58 : 0 <= Z.shiftl sc 58 < 2 ^ 64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  step. step. step. step. step. clear SH58.
  rewrite ?p9_land_ones_bv, Z.shiftl_mul_pow2, ?(unsigned_lit (sc * 2 ^ 58)), Z.shiftr_div_pow2 by lia.
  replace (sc * 2 ^ 58 / 2 ^ 52) with (sc * 2 ^ 6) by (change (2 ^ 58) with (2 ^ 6 * 2 ^ 52); rewrite Z.mul_assoc, Z.div_mul by lia; reflexivity).
  rewrite EW, land_pg_mask by lia.
  step. rewrite ?(unsigned_lit (sc * 2 ^ 6)), ?(unsigned_lit (cnt - 1)) by lia. rewrite (lor_shl_small sc 6 (cnt - 1)) by lia.
  step. rewrite ?(unsigned_lit (sc * 2 ^ 6 + (cnt - 1))), ?(unsigned_lit (4096 * ml)) by lia.
  replace (4096 * ml) with (ml * 2 ^ 12) by lia. rewrite (lor_small_shl ml 12 (sc * 2 ^ 6 + (cnt - 1))) by lia.
  step. rewrite ?unsigned_lit by lia.
  step. step. step. step.
  rewrite ?(unsigned_lit (mask_upto ai)) by lia.
  step. step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  step. step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  lazymatch goal with H : u64arr segs ?mX _ (actives (stD stT sc cnt ai ml mt p)) |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (u64arr_read segs mX (s___malloc_context + 80) (actives (stD stT sc cnt ai ml mt p)) sc (pw (stD stT sc
      cnt ai ml mt p) (active (stD stT sc cnt ai ml mt p) sc)) (wa (s___malloc_context + 80 + 8 * sc)) H
                  (actives_nth (stD stT sc cnt ai ml mt p) sc SC) ltac:(lia) eq_refl) as RDA end.
  change (active (stD stT sc cnt ai ml mt p) sc) with (active stT sc) in RDA. rewrite ACT in RDA. unfold pw in RDA. cbn [oconc] in RDA. unfold wz in RDA.
  replace (wa (s___malloc_context + 80 + 8 * sc)) with (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc + 0)) in RDA by
    (unfold wa; f_equal; lia).
  step. clear RDA.
  step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
  step. step. step.
  lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRE : RMREP (stE stT sc cnt ai ml mt p) mX);
    [ eapply K_rmrep_put_meta_frame; [exact MRD| exact MSTD| exact MUc| exact WMc|];
      eapply rw_cells_congr; [| | | exact H]
    | clear MUc WMc; rename H into CH3 ] end.
  { unfold meta_cells, recF, pw. cbn [m_prev m_next m_mem m_avail m_freed oconc cells_bytes cbytes].
    change (conc (stD stT sc cnt ai ml mt p) mt) with G. change (conc (stD stT sc cnt ai ml mt p) p) with P.
    unfold wz. rewrite !app_nil_r.
    rewrite (le4_congr (Z_to_bv 64 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 (mask_upto ai))) + -1)) (Z_to_bv 64 (AV - 1))).
    2:{ rewrite (unsigned_lit (mask_upto ai)), Z_to_bv_unsigned, (unsigned_lit (AV - 1)) by lia. unfold bv_wrap. change (bv_modulus 64) with (2^64).
        rewrite (mod_mod_pow2 _ 32 64) by lia. unfold bv_swrap, bv_wrap. change (bv_modulus 32) with (2^32). change (bv_half_modulus 32) with (2^31).
        fold AV. Z.div_mod_to_equations. lia. }
    do 6 f_equal. unfold meta_word. cbn [m_last_idx m_freeable m_sizeclass m_maplen]. f_equal. lia. }
  { reflexivity. }
  { cbn. ftauto. }
  assert (TKE : ticks_ok (stE stT sc cnt ai ml mt p)) by (exact (ticks_ok_upd_meta (stD stT sc cnt ai ml mt p) mt (fun _ => recF sc cnt ai ml mt p) TKD)).
  clear MRD TKD MSTD.
  clear CH3.
  lazymatch goal with H : u64arr segs ?mX _ (actives (stD stT sc cnt ai ml mt p)) |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (u64arr_store_ok segs _ _ (actives (stD stT sc cnt ai ml mt p)) sc (wa (s___malloc_context + 80 + 8 *
      sc)) H
                  ltac:(rewrite actives_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK; clear H end.
  replace (wa (s___malloc_context + 80 + 8 * sc)) with (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc + 0)) in SOK by
    (unfold wa; f_equal; lia).
  st1.
  replace (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc + 0)) with (Z_to_bv 64 (s___malloc_context + 80 + 8 * sc)) in
    SOK by (f_equal; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_active (stE stT sc cnt ai ml mt p) mX sc (Some mt) MRE SC) as MRF; idtac; fold (stFin stT sc
      cnt ai ml mt p) in MRF end.
  unfold pw in MRF. cbn [oconc] in MRF. change (conc (stE stT sc cnt ai ml mt p) mt) with G in MRF.
  rraw_store_finish0 (s___malloc_context + 80 + 8 * sc) (le8 (wz G)) MU WM SOK.
  step.
  apply evtF_done. do 6 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact MRF| exact TKE].
Qed.
End TAIL.

Section SEQ.
Variables (sc : Z).
Hypothesis SC : 0 <= sc < 48.

Definition p9_rseqW : list (Z * Z) := [(s___malloc_context + 848, s___malloc_context + 913)]%Z.

Lemma p9_rbounce_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m : mem),
  RMREP st m -> 0 <= c_seq (ctx st) < 256 -> (forall i, 0 <= bounces st i < 256) -> (forall i, 0 <= unmap_seq st i <
    256) ->
  mem_inv segs m ->
  evt segs (fun ms' => exists (t0' t1' a3' a5' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3' a4 a5' (wz (c_seq (ctx st))) a7' s2 s3 s4 s5
        (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x580)) fc None m' (seg_rom segs)
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch p9_rseqW m m' /\ wmono segs m m' /\ mem_inv segs m' /\ RMREP (account_bounce sc st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 s___malloc_lock) s7
      s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x2cc)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP K_bouncess
  K_rmrep_bounces_read K_rmrep_set_bounce K_unmap_seqs K_rmrep_seq_read sc SC.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @K_bouncess; @K_rmrep_bounces_read;
  @K_rmrep_set_bounce; @K_unmap_seqs; @K_rmrep_seq_read; @sc; @SC]).
  intros until m. intros MR SEQ BR USR MI.
  pose proof (munch_refl p9_rseqW m) as MU. pose proof (wmono_refl segs m) as WM. unfold p9_rseqW in MU.
  atop_facts.
  assert (EXIT : forall stX mX (t0v t1v a3v a5v a6v a7v : word),
    RMREP stX mX -> stX = account_bounce sc st -> mem_inv segs mX -> a3v = Z_to_bv 64 (Z.b2z (is_bouncing sc st)) ->
    munch [(s___malloc_context + 848, s___malloc_context + 913)]%Z m mX -> wmono segs m mX ->
    evt segs (fun ms' => exists (t0' t1' a3' a5' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3' a4 a5' (wz (c_seq (ctx st))) a7' s2 s3 s4 s5
        (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x580)) fc None m' (seg_rom segs)
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch [(s___malloc_context + 848, s___malloc_context + 913)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m' /\
        RMREP (account_bounce sc st) m')
    (MS (mkR ra sp gp tp t0v t1v t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3v a4 a5v a6v a7v s2 s3 s4 s5 (Z_to_bv 64
      s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x57c)) fc None mX (seg_rom segs))).
  { intros stX mX t0v t1v a3v a5v a6v a7v MRX EX MIX -> MUX WMX.
    pose proof (K_rmrep_seq_read stX mX (wa (s___malloc_context + 912)) MRX eq_refl) as RDS.
    replace (wa (s___malloc_context + 912)) with (Z_to_bv 64 (s___malloc_lock + 920)) in RDS by (unfold wa; f_equal;
      lia).
    assert (SQX : c_seq (ctx stX) = c_seq (ctx st)).
    { rewrite EX. unfold account_bounce. destruct (sc_in_seq_range sc); [|reflexivity].
      destruct (negb _ && _); [|reflexivity]. destruct (_ <? 100); reflexivity. }
    rewrite SQX in RDS.
    apply (evtF_evt segs allF). step. cbv beta; rewrite ?zxb_b8, ?b8_unsigned by lia. clear RDS.
    apply evtF_done. do 6 eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [exact MUX|]. split; [exact WMX|]. split; [exact MIX| rewrite <- EX; exact MRX]. }
  apply (evtF_evt segs allF). step. rewrite ?(unsigned_lit sc) by lia. step.
  step. if_cases K; unfold bv_ltu in K; fold_lit_ux_in K; rewrite <- p9_land_ones_bv in K; zify_bool K.
  {
    assert (HO : sc_in_seq_range sc = false).
    { unfold sc_in_seq_range. destruct (Z.lt_ge_cases sc 7) as [L7|G7].
      - replace (7 <=? sc) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
      - rewrite swrap32_small in K by lia. change 18446744073709551615 with (Z.ones 64) in K. rewrite Z.land_ones,
        Z.mod_small in K by zg9.
        replace (sc <? 39) with false by (symmetry; apply Z.ltb_ge; lia). apply Bool.andb_false_r. }
    step. step.
    apply evt_evtF_allF. eapply EXIT; [exact MR| | exact MI| | exact MU| exact WM].
    - unfold account_bounce. rewrite HO. reflexivity.
    - unfold is_bouncing. rewrite HO. reflexivity. }
  rewrite swrap32_small in K |- * by lia. change 18446744073709551615 with (Z.ones 64) in K. rewrite Z.land_ones in K by
    zg9.
  destruct (Z.lt_ge_cases sc 7) as [L7|G7].
  { exfalso. clear -K L7 SC. Z.div_mod_to_equations. lia. }
  rewrite Z.mod_small in K by lia.
  assert (IN : sc_in_seq_range sc = true) by (unfold sc_in_seq_range; rewrite (proj2 (Z.leb_le 7 sc)), (proj2 (Z.ltb_lt sc 39)) by lia; reflexivity).
  step. rewrite ?(unsigned_lit (sc + -7)) by lia.
  pose proof (K_rmrep_bounces_read st m (sc - 7) (wa (s___malloc_context + 880 + (sc - 7))) MR ltac:(lia) eq_refl) as
    RDB.
  replace (wa (s___malloc_context + 880 + (sc - 7))) with (Z_to_bv 64 (s___malloc_lock + (sc + -7) + 888)) in RDB by
    (unfold wa; f_equal; lia).
  pose proof (BR (sc - 7)) as BR7. pose proof (USR (sc - 7)) as USR7.
  step. cbv beta; rewrite ?zxb_b8, ?b8_unsigned by lia. clear RDB.
  pose proof (K_unmap_seqs _ _ MR) as US.
  pose proof (u8arr_read segs m _ (unmap_seqs st) (sc - 7) _ (Z_to_bv 64 (s___malloc_lock + (sc + -7) + 856)) US
    (unmap_seqs_nth st (sc - 7) ltac:(lia)) ltac:(lia)
                ltac:(unfold wa; f_equal; lia)) as RDU. clear US.
  step. cbv beta; rewrite ?zxb_b8, ?b8_unsigned by lia. clear RDU.
  step. step.
  set (nos := 100 <=? bounces st (sc - 7)).
  assert (NOSE : is_bouncing sc st = nos) by (unfold is_bouncing; rewrite IN; reflexivity).
  assert (A3 : Z_to_bv 64 (Z.lxor (Z.b2z (bounces st (sc - 7) <? 100)) 1) = Z_to_bv 64 (Z.b2z (is_bouncing sc st))).
  { rewrite NOSE. unfold nos.
    destruct (Z.ltb_spec (bounces st (sc - 7)) 100); destruct (Z.leb_spec 100 (bounces st (sc - 7))); try lia; reflexivity. }
  rewrite A3. clear A3.
  assert (AB : account_bounce sc st =
    (if negb (unmap_seq st (sc - 7) =? 0) && (c_seq (ctx st) - unmap_seq st (sc - 7) <? 10)
     then if bounces st (sc - 7) + 1 <? 100 then set_bounce (sc - 7) (bounces st (sc - 7) + 1) st else set_bounce (sc - 7) 150 st
     else st)) by (unfold account_bounce; rewrite IN; reflexivity).
  step. if_cases K1; zify_cond K1; rewrite ?(wz_unsigned (unmap_seq st (sc - 7))) in K1 by lia.
  { apply evt_evtF_allF. eapply EXIT; [exact MR| | exact MI| reflexivity| exact MU| exact WM]. rewrite AB, K1.
    reflexivity. }
  pose proof (K_rmrep_seq_read st m (wa (s___malloc_context + 912)) MR eq_refl) as RDS.
  replace (wa (s___malloc_context + 912)) with (Z_to_bv 64 (s___malloc_lock + 920)) in RDS by (unfold wa; f_equal; lia).
  step. cbv beta; rewrite ?zxb_b8, ?b8_unsigned by lia. clear RDS.
  step. rewrite ?(wz_unsigned (c_seq (ctx st))), ?(wz_unsigned (unmap_seq st (sc - 7))) by lia.
  step. step. if_cases K2; unfold bv_lts in K2; rewrite ?signed_lit_small in K2 by zg9.
  {
    apply Z.ltb_lt in K2.
    apply evtF_done. do 6 eexists. split; [reflexivity|]. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    rewrite AB. replace (c_seq (ctx st) - unmap_seq st (sc - 7) <? 10) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite Bool.andb_false_r. exact MR. }
  apply Z.ltb_ge in K2.
  assert (AB2 : account_bounce sc st =
    (if bounces st (sc - 7) + 1 <? 100 then set_bounce (sc - 7) (bounces st (sc - 7) + 1) st else set_bounce (sc - 7) 150 st)).
  { rewrite AB. replace (unmap_seq st (sc - 7) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (c_seq (ctx st) - unmap_seq st (sc - 7) <? 10) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  clear AB K1 K2.
  pose proof (K_bouncess _ _ MR) as BA.
  pose proof (u8arr_store_ok segs _ _ (bouncess st) (sc - 7) (Z_to_bv 64 (s___malloc_lock + (sc + -7) + 888)) BA
                ltac:(rewrite bouncess_length; lia) ltac:(unfold wa; f_equal; lia)) as SOK. clear BA.
  step. step. if_cases K3; zify_cond K3; rewrite ?(wz_unsigned (bounces st (sc - 7))), ?unsigned_lit in K3 by lia.
  -
    step. rewrite ?(wz_unsigned (bounces st (sc - 7))) by lia.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (K_rmrep_set_bounce st mX (sc - 7) (bounces st (sc - 7) + 1) MR ltac:(lia)) as MR2 end.
    rraw_store_finish0 (s___malloc_context + 880 + (sc - 7)) [b8 (bounces st (sc - 7) + 1)] MU WM SOK.
    apply evt_evtF_allF. eapply EXIT; [exact MR2| | assumption| reflexivity| exact MU| exact WM].
    rewrite AB2. replace (bounces st (sc - 7) + 1 <? 100) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  -
    step. step. st1.
    first [rewrite (le1_lit 150) by lia | change [Z_to_bv 8 150] with [b8 150]].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (K_rmrep_set_bounce st mX (sc - 7) 150 MR ltac:(lia)) as MR2 end.
    rraw_store_finish0 (s___malloc_context + 880 + (sc - 7)) [b8 150] MU WM SOK.
    apply evt_evtF_allF. eapply EXIT; [exact MR2| | assumption| reflexivity| exact MU| exact WM].
    rewrite AB2. replace (bounces st (sc - 7) + 1 <? 100) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
Lemma p9_rseq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m0 m : mem),
  RMREP st m -> 0 <= c_seq (ctx st) < 256 -> mem_inv segs m ->
  munch p9_rseqW m0 m -> wmono segs m0 m ->
  evt segs (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv
        64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x5ac)) fc None m' (seg_rom segs)
      /\ munch p9_rseqW m0 m' /\ wmono segs m0 m' /\ mem_inv segs m' /\ RMREP (step_seq st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 (wz (c_seq (ctx st))) a7 s2 s3 s4 s5 (Z_to_bv 64
      s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x580)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RCTXHEAD
  K_rctx_head_eq K_unmap_seqs K_ctxtail K_rmrep_set_seq K_rmrep_ctx_frameW sc.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RCTXHEAD; @K_rctx_head_eq; @K_unmap_seqs;
  @K_ctxtail; @K_rmrep_set_seq; @K_rmrep_ctx_frameW; @sc]).
  intros until m. intros MR SEQ MI MU WM. unfold p9_rseqW in *.
  set (q := c_seq (ctx st)) in *.
  pose proof (K_unmap_seqs _ _ MR) as US. pose proof (K_ctxtail _ _ MR) as C6.
  atop_facts. unfold ctx_tail_cells in C6.
  assert (TL : forall (mj : mem) (stj : mstate) (ns : Z),
    0 <= ns < 256 -> RMREP stj mj -> ctx_tail_cells stj = ctx_tail_cells st -> mem_inv segs mj ->
    munch [(s___malloc_context + 848, s___malloc_context + 913)]%Z m0 mj -> wmono segs m0 mj ->
    evt segs (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv
        64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x5ac)) fc None m' (seg_rom segs)
      /\ munch [(s___malloc_context + 848, s___malloc_context + 913)]%Z m0 m' /\ wmono segs m0 m' /\ mem_inv segs m' /\
        RMREP (upd_ctx (set_seq ns) stj) m')
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 255) (Z_to_bv 64 ns) a7 s2 s3 s4 s5
        (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 0x5a4)) fc None mj (seg_rom segs))).
  { intros mj stj ns NS MRj CTj MIj MUj WMj.
    pose proof (K_ctxtail _ _ MRj) as C6j. rewrite CTj in C6j. unfold ctx_tail_cells in C6j.
    pose proof (rw_cells_store_ok_at segs _ _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (s___malloc_lock + 920)) C6j
      eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK.
    clear C6j.
    apply (evtF_evt segs allF). step. st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (K_rmrep_set_seq stj mX ns MRj NS) as MR1 end.
    rraw_store_finish0 (s___malloc_context + 912) [b8 ns] MUj WMj SOK.
    apply evtF_done. do 2 eexists. split; [reflexivity|].
    split; [exact MUj|]. split; [exact WMj|]. split; [assumption| exact MR1]. }
  apply (evtF_evt segs allF). step. step. if_cases K2; zify_cond K2; rewrite ?(wz_unsigned q), ?unsigned_lit in K2 by
    lia.
  -
    step. rewrite ?(wz_unsigned q) by lia.
    apply evt_evtF_allF. eapply evt_mono; [eapply (TL m st (q + 1)); [lia| exact MR| reflexivity| exact MI| exact MU|
      exact WM]|].
    intros ms' PO. rewrite (step_seq_eq st). fold q. replace (q =? 255) with false by (symmetry; apply Z.eqb_neq; lia). exact PO.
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
    pose proof (K_ctxtail _ _ MR) as C6. unfold ctx_tail_cells in C6.
    lazymatch goal with MUc : munch _ m ?mX, WMc : wmono segs m ?mX |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRz : RMREP stz mX);
    [ eapply (p9_ctx_frameW st stz _ mX _ MR MUc WMc); try reflexivity;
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
    lazymatch goal with MUc : munch _ m0 ?mX, WMc : wmono segs m0 ?mX, MIc : mem_inv segs ?mX |- evtF _ _ _ (MS _ _ _ _
      _ ?mX _) =>
      apply evt_evtF_allF; eapply evt_mono; [eapply (TL mX stz 1); [zg9| exact MRz| reflexivity| exact MIc| exact MUc|
        exact WMc]|] end.
    intros ms' PO. rewrite (step_seq_eq st). fold q. rewrite K2. cbn [Z.eqb Pos.eqb]. exact PO.
Qed.
Lemma p9_rmm_seq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m : mem),
  RMREP st m -> 0 <= c_seq (ctx st) < 256 -> (forall i, 0 <= bounces st i < 256) -> (forall i, 0 <= unmap_seq st i <
    256) ->
  mem_inv segs m ->
  evt segs (fun ms' => exists (t0' t1' a3' a6' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3' a4 (Z_to_bv 64 31) a6' a7' s2 s3 s4 s5
        (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x5ac)) fc None m' (seg_rom segs)
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch p9_rseqW m m' /\ wmono segs m m' /\ mem_inv segs m' /\ RMREP (step_seq (account_bounce sc st)) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 s___malloc_lock) s7
      s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x2cc)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RCTXHEAD
  K_bouncess K_rctx_head_eq K_rmrep_bounces_read K_rmrep_set_bounce K_unmap_seqs K_ctxtail K_rmrep_seq_read
  K_rmrep_set_seq K_rmrep_ctx_frameW sc SC.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RCTXHEAD; @K_bouncess; @K_rctx_head_eq;
  @K_rmrep_bounces_read; @K_rmrep_set_bounce; @K_unmap_seqs; @K_ctxtail; @K_rmrep_seq_read; @K_rmrep_set_seq;
  @K_rmrep_ctx_frameW; @sc; @SC]).
  intros until m. intros MR SEQ BR USR MI.
  eapply evt_cut; [eapply p9_rbounce_walk; eassumption|].
  cbv beta. intros ms' (t0' & t1' & a3' & a5' & a7' & m' & -> & A3 & MU & WM & MI' & MR').
  assert (SEQ' : c_seq (ctx (account_bounce sc st)) = c_seq (ctx st)).
  { unfold account_bounce. destruct (sc_in_seq_range sc); [|reflexivity].
    destruct (negb _ && _); [|reflexivity]. destruct (_ <? 100); reflexivity. }
  rewrite <- SEQ'.
  eapply evt_mono; [eapply (p9_rseq_walk _ _ _ _ t0' t1'); [exact MR'| rewrite SEQ'; exact SEQ| exact MI'| exact MU|
    exact WM]|].
  cbv beta. intros ms'' (a6'' & m'' & -> & MU'' & WM'' & MI'' & MR'').
  do 6 eexists. split; [reflexivity|]. subst a3'.
  repeat (split; [first [reflexivity| assumption]|]). exact MR''.
Qed.
End SEQ.

Section MMC.
Variables (sc size req : Z) (nos : bool).
Hypothesis SC : 0 <= sc < 48.
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis RQ : 0 <= req < 2^32.

Definition p9_rmmc_post (ra sp gp tp t1 t2 s0 s1 s2 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc :
  bv 32) (m : mem)
    (res : Z * Z) : machine_state -> Prop :=
  fun ms' => exists (t0' a0' a1' a2' a3' a4' a5' a6' a7' : word),
    ms' = MS (mkR ra sp gp tp t0' t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 (wz (snd res)) s4 s5 s6 s7 s8 (wz (fst res)) s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 0x690)) fc None m (seg_rom segs).

Lemma p9_rj2c_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc m (c1 u1 : Z),
  1 <= c1 <= 32 -> 0 <= u1 < 2^61 ->
  evt segs (p9_rmmc_post ra sp gp tp t1 t2 (Z_to_bv 64 sc) s1 (Z_to_bv 64 req) s4 s5 s6 s7 (wz size) s10 s11 t3 t4 t5 t6
    F fc m
               (mm_final size req u1 c1 nos))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (wz u1) (wz 4096) (wz (size + 16)) (Z_to_bv 64 (Z.b2z nos)) a4 a5 a6 a7
             (Z_to_bv 64 req) s3 s4 s5 s6 s7 (wz size) (wz c1) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x634)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK sc size req nos SZ RQ.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @sc; @size; @req; @nos; @SZ; @RQ]).
  intros until u1. intros CR UR.
  assert (SCR : 16 <= size * c1 < 2^24) by (clear - SZ CR; nia).
  pose proof (zb_b2z_range nos) as NR.
  unfold p9_rmmc_post.
  apply (evtF_evt segs allF). step. rewrite ?(wz_unsigned size), ?(wz_unsigned c1) by lia.
  step. step. step. step. step. step.
  rewrite ?p9_land_ones_4095, ?land_4095_word. rewrite ?(unsigned_lit (size * c1)) by lia.
  replace (-16 + - (size * c1)) with (- (size * c1 + 16)) by lia.
  set (nd0 := round_up_pg (size * c1 + 16)).
  pose proof (round_up_pg_alt (size * c1 + 16)) as RU. pose proof (round_up_pg_range (size * c1 + 16) ltac:(lia)) as RUR.
  replace (size * c1 + Z.land (- (size * c1 + 16)) 4095 + 16) with nd0 by lia.
  fold nd0 in RUR.
  assert (EF : mm_final size req u1 c1 nos = (if negb nos && (c1 <=? 7) then mm_small size req u1 c1 nd0 else (c1, nd0))).
  { unfold mm_final, UNIT. reflexivity. }
  step. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
  {
    apply evtF_done. rewrite EF. replace nos with true by (destruct nos; cbn in KN; [reflexivity| lia]). cbn [negb andb
      fst snd].
    do 9 eexists. reflexivity. }
  replace nos with false in EF |- * by (destruct nos; cbn in KN; [lia| reflexivity]). cbn [negb andb] in EF.
  step. step. if_cases K7; zify_cond K7; rewrite ?(wz_unsigned c1), ?unsigned_lit in K7 by lia.
  {
    apply evtF_done. rewrite EF. replace (c1 <=? 7) with false by (symmetry; apply Z.leb_gt; lia). cbn [fst snd].
    do 9 eexists. reflexivity. }
  replace (c1 <=? 7) with true in EF by (symmetry; apply Z.leb_le; lia).
  step. step. step. step. step.
  rewrite ?(Z.land_comm 4095), ?p9_land_ones_4095, ?land_4095_word. rewrite ?(unsigned_lit req) by lia.
  replace (-20 + - req) with (- (req + 20)) by lia.
  set (rq' := round_up_pg (req + 20)).
  pose proof (round_up_pg_alt (req + 20)) as RU2. pose proof (round_up_pg_range (req + 20) ltac:(lia)) as RUR2.
  replace (req + Z.land (- (req + 20)) 4095 + 20) with rq' by lia. fold rq' in RUR2.
  assert (ES : mm_small size req u1 c1 nd0 = (if (rq' <? size + 16) || ((4 * PGSZ <=? rq') && (u1 <? 2 * c1)) then (1, rq') else (c1, nd0))).
  { unfold mm_small, Spec.Malloc.IB, UNIT. replace (req + 4 + 16) with (req + 20) by lia. reflexivity. }
  rewrite ES in EF. clear ES. unfold PGSZ in EF. 
  step. if_cases K1; zify_cond K1; rewrite ?(wz_unsigned (size + 16)), ?unsigned_lit in K1 by lia.
  -
    replace (rq' <? size + 16) with false in EF by (symmetry; apply Z.ltb_ge; lia). cbn [orb] in EF.
    step. rewrite (wz_unsigned 4096) by zg9. change (Z.shiftl 4096 2) with 16384.
    step. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    +
      apply evtF_done. rewrite EF. replace (4 * 4096 <=? rq') with false by (symmetry; apply Z.leb_gt; lia). cbn [andb
        fst snd].
      do 9 eexists. reflexivity.
    + replace (4 * 4096 <=? rq') with true in EF by (symmetry; apply Z.leb_le; lia). cbn [andb] in EF.
      step. rewrite (wz_unsigned c1), Z.shiftl_mul_pow2 by zg9. change (2 ^ 1) with 2. rewrite swrap32_small by lia.
      step. if_cases K3; zify_cond K3; rewrite ?(wz_unsigned u1), ?unsigned_lit in K3 by lia.
      *
        step. step. step.
        apply evtF_done. rewrite EF. replace (u1 <? 2 * c1) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
        do 9 eexists. reflexivity.
      * apply evtF_done. rewrite EF. replace (u1 <? 2 * c1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst
        snd].
        do 9 eexists. reflexivity.
  -
    replace (rq' <? size + 16) with true in EF by (symmetry; apply Z.ltb_lt; lia). cbn [orb] in EF.
    step. step. step.
    apply evtF_done. rewrite EF. cbn [fst snd]. do 9 eexists. reflexivity.
Qed.
Lemma p9_rred_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a5 a6 a7 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc m (cnt u1 : Z),
  1 <= cnt <= 32 -> 0 <= u1 < 2^61 ->
  evt segs (fun ms' => exists (a5' a6' a7' t0' s3' : word),
      ms' = MS (mkR ra sp gp tp t0' t1 t2 (Z_to_bv 64 sc) s1 (wz u1) (wz 4096) (wz (size + 16)) (Z_to_bv 64 (Z.b2z nos)) (wz (size * cnt)) a5' a6' a7'
                   (Z_to_bv 64 req) s3' s4 s5 s6 s7 (wz size) (wz (mm_cnt_red sc size cnt u1 nos)) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x634)) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (wz u1) (wz 4096) (wz (size + 16)) (Z_to_bv 64 (Z.b2z nos)) (wz (size * cnt)) a5 a6 a7
             (Z_to_bv 64 req) (wz cnt) s4 s5 s6 s7 (wz size) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x5c0)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK sc size req nos SC SZ.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK; @sc; @size; @req; @nos; @SC; @SZ]).
  intros until u1. intros CR UR.
  assert (SCR : 16 <= size * cnt < 2^24) by (clear - SZ CR; nia).
  pose proof (zb_b2z_range nos) as NR. pose proof (HeapAllocSlot_SlotW16.ASlot_W16.land3_range sc) as L3.
  assert (J28 : forall (a5' a6' a7' t0' s9' : word) (c : Z), c = mm_cnt_red sc size cnt u1 nos ->
    evt segs (fun ms' => exists (a5' a6' a7' t0' s3' : word),
      ms' = MS (mkR ra sp gp tp t0' t1 t2 (Z_to_bv 64 sc) s1 (wz u1) (wz 4096) (wz (size + 16)) (Z_to_bv 64 (Z.b2z nos)) (wz (size * cnt)) a5' a6' a7'
                   (Z_to_bv 64 req) s3' s4 s5 s6 s7 (wz size) (wz (mm_cnt_red sc size cnt u1 nos)) s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x634)) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0' t1 t2 (Z_to_bv 64 sc) s1 (wz u1) (wz 4096) (wz (size + 16)) (Z_to_bv 64 (Z.b2z nos)) (wz (size * cnt)) a5' a6' a7'
             (Z_to_bv 64 req) (wz c) s4 s5 s6 s7 (wz size) s9' s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x630)) fc None m (seg_rom segs))).
  { intros a5' a6' a7' t0' s9' c ->. apply (evtF_evt segs allF). step. apply evtF_done. do 5 eexists. reflexivity. }
  apply (evtF_evt segs allF).
  step. rewrite ?(wz_unsigned cnt), Z.shiftl_mul_pow2, ?swrap32_small by zg9. change (2 ^ 2) with 4.
  step. if_cases KU; zify_cond KU; rewrite ?(wz_unsigned u1), ?unsigned_lit in KU by lia.
  { apply evt_evtF_allF. eapply J28. unfold mm_cnt_red. replace (u1 <? 4 * cnt) with false by (symmetry; apply Z.ltb_ge;
    lia). reflexivity. }
  step. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
  { apply evt_evtF_allF. eapply J28. unfold mm_cnt_red. replace nos with true by (destruct nos; cbn in KN; [reflexivity|
    lia]).
    rewrite Bool.andb_false_r. reflexivity. }
  assert (EN : nos = false) by (destruct nos; cbn in KN; [lia| reflexivity]).
  assert (ER : mm_cnt_red sc size cnt u1 nos =
    (if (Z.land sc 3 =? 1) && (8 * PGSZ <? size * cnt) then 2
     else if (Z.land sc 3 =? 2) && (4 * PGSZ <? size * cnt) then 3
     else if (Z.land sc 3 =? 0) && (8 * PGSZ <? size * cnt) then 3
     else if (Z.land sc 3 =? 0) && (2 * PGSZ <? size * cnt) then 5
     else cnt)).
  { unfold mm_cnt_red. rewrite EN. replace (u1 <? 4 * cnt) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  unfold PGSZ in ER.
  step. rewrite ?(unsigned_lit sc) by lia. step. step. rewrite (wz_unsigned 4096) by zg9. change (Z.shiftl 4096 3) with
    32768.
  step. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
  -
    replace (Z.land sc 3 =? 1) with false in ER by (symmetry; apply Z.eqb_neq; lia). cbn [andb] in ER.
    step. step. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
    +
      replace (Z.land sc 3 =? 2) with false in ER by (symmetry; apply Z.eqb_neq; lia). cbn [andb] in ER.
      step. step. step.
      step. if_cases KC; zify_cond KC.
      *
        rewrite ?(wz_unsigned (size * cnt)) in KC by lia.
        destruct (Z.ltb_spec (Z.land sc 3) 1) as [A1|A1]; destruct (Z.ltb_spec 32768 (size * cnt)) as [LT|GE]; cbn [Z.b2z Z.land] in KC; try (exfalso; apply KC; reflexivity); [].
        assert (E0 : Z.land sc 3 = 0) by lia.
        step. step. if_cases KD; zify_cond KD; rewrite ?unsigned_lit in KD by lia; [exfalso; lia|].
        step. if_cases KE; zify_cond KE; rewrite ?(wz_unsigned (size * cnt)), ?unsigned_lit in KE by lia; [| exfalso; lia].
        apply evtF_done. rewrite ER, E0. cbn [Z.eqb andb]. replace (8 * 4096 <? size * cnt) with true by (symmetry;
          apply Z.ltb_lt; lia).
        do 5 eexists. reflexivity.
      *
        assert (NC : ~ (Z.land sc 3 = 0 /\ 32768 < size * cnt)).
        { intros [E0 LT]. rewrite ?(wz_unsigned (size * cnt)) in KC by lia.
          replace (Z.land sc 3 <? 1) with true in KC by (symmetry; apply Z.ltb_lt; lia).
          replace (32768 <? size * cnt) with true in KC by (symmetry; apply Z.ltb_lt; lia). change (Z.land (Z.b2z true) (Z.b2z true)) with 1 in KC. lia. }
        clear KC. step. step.
        step. if_cases KD; zify_cond KD; rewrite ?unsigned_lit in KD by lia.
        {
          apply evtF_done. rewrite ER. replace (Z.land sc 3 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn
            [andb].
          do 5 eexists. reflexivity. }
        rewrite KD in ER |- *. cbn [Z.eqb andb] in ER.
        replace (8 * 4096 <? size * cnt) with false in ER by (symmetry; apply Z.ltb_ge; lia).
        step. if_cases KE; zify_cond KE; rewrite ?(wz_unsigned (size * cnt)), ?unsigned_lit in KE by lia; [exfalso; lia|].
        step. rewrite (wz_unsigned 4096) by zg9. change (Z.shiftl 4096 1) with 8192.
        step. if_cases KQ; zify_cond KQ; rewrite ?(wz_unsigned (size * cnt)), ?unsigned_lit in KQ by lia.
        -- apply evt_evtF_allF. eapply J28. rewrite ER. replace (2 * 4096 <? size * cnt) with false by (symmetry; apply
          Z.ltb_ge; lia). reflexivity.
        -- step. apply evt_evtF_allF. eapply (J28 _ _ _ _ _ 5). rewrite ER. replace (2 * 4096 <? size * cnt) with true
          by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    +
      rewrite KB in ER |- *. cbn [Z.eqb andb] in ER.
      step. rewrite (wz_unsigned 4096) by zg9. change (Z.shiftl 4096 2) with 16384.
      step. if_cases KC; zify_cond KC; rewrite ?(wz_unsigned (size * cnt)), ?unsigned_lit in KC by lia.
      *
        replace (4 * 4096 <? size * cnt) with false in ER by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in ER.
        step. step. step.
        step. if_cases KG; zify_cond KG.
        { exfalso. apply KG. cbn. first [reflexivity | destruct (32768 <? _); reflexivity]. }
        clear KG. step. step. step. if_cases KD; zify_cond KD; rewrite ?unsigned_lit in KD by lia; [| exfalso; lia].
        apply evtF_done. rewrite ER. do 5 eexists. reflexivity.
      *
        step. step. apply evtF_done. rewrite ER. replace (4 * 4096 <? size * cnt) with true by (symmetry; apply
          Z.ltb_lt; lia).
        do 5 eexists. reflexivity.
  -
    rewrite KA in ER |- *. cbn [Z.eqb andb] in ER.
    step. if_cases KC; zify_cond KC; rewrite ?(wz_unsigned (size * cnt)), ?unsigned_lit in KC by lia.
    +
      replace (8 * 4096 <? size * cnt) with false in ER by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in ER.
      step. step. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; [| exfalso; lia].
      step. step. step.
      step. if_cases KG; zify_cond KG.
      { exfalso. apply KG. cbn. first [reflexivity | destruct (32768 <? _); reflexivity]. }
      clear KG. step. step. step. if_cases KD; zify_cond KD; rewrite ?unsigned_lit in KD by lia; [| exfalso; lia].
      apply evtF_done. rewrite ER. do 5 eexists. reflexivity.
    +
      step. step. apply evtF_done. rewrite ER. replace (8 * 4096 <? size * cnt) with true by (symmetry; apply Z.ltb_lt;
        lia).
      do 5 eexists. reflexivity.
Qed.
Lemma p9_rusage1_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) m (u0 : Z),
  RMREP st m -> 0 <= u0 < 2^60 -> (forall i, 0 <= usage st i < 2^60) ->
  evt segs (fun ms' => exists (a5' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (wz (mm_usage1 st sc u0)) a1 a2 a3 a4 a5' a6 a7 s2 s3 s4 s5
        s6 (Z_to_bv 64 (s___malloc_lock + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x5c0)) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (wz u0) a1 a2 a3 a4 (Z_to_bv 64 31) a6 a7 s2 s3 s4 s5 s6 (Z_to_bv
      64 (s___malloc_lock + 8 * sc)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x5ac)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_rw img_top ZCA ZOK ZORD RMREP K_rmrep_usage_read sc SC.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_rw; @img_top; @ZCA; @ZOK; @ZORD; @RMREP;
  @K_rmrep_usage_read; @sc; @SC]).
  intros until u0. intros MR UR USR. atop_facts.
  pose proof (land_upper sc 1 ltac:(lia) ltac:(zg9)) as L1R.
  apply (evtF_evt segs allF). step. if_cases K; unfold bv_lts in K; rewrite !signed_lit_small in K by zg9.
  { apply Z.ltb_lt in K. apply evtF_done. unfold mm_usage1. replace (sc <? 32) with false by (symmetry; apply Z.ltb_ge;
    lia). rewrite Bool.andb_false_r.
    eexists. reflexivity. }
  apply Z.ltb_ge in K.
  step. rewrite ?(unsigned_lit sc) by lia.
  step. if_cases KO; zify_cond KO; rewrite ?(unsigned_lit (Z.land sc 1)) in KO by lia.
  {
    assert (ODD : Z.even sc = false).
    { rewrite even_of_land1. apply Z.eqb_neq. exact KO. }
    apply evtF_done. unfold mm_usage1. rewrite ODD. cbn [andb]. eexists. reflexivity. }
  assert (EV : Z.even sc = true) by (rewrite even_of_land1; apply Z.eqb_eq; exact KO).
  pose proof (K_rmrep_usage_read st m (sc + 1) (wa (s___malloc_context + 464 + 8 * (sc + 1))) MR ltac:(lia) eq_refl) as
    RDU.
  replace (wa (s___malloc_context + 464 + 8 * (sc + 1))) with (Z_to_bv 64 (s___malloc_lock + 8 * sc + 480)) in RDU by
    (unfold wa; f_equal; lia).
  pose proof (USR (sc + 1)) as U1R.
  step. clear RDU. step. rewrite (wz_unsigned (usage st (sc + 1))), (wz_unsigned u0) by lia.
  apply evtF_done. unfold mm_usage1. rewrite EV. replace (sc <? 32) with true by (symmetry; apply Z.ltb_lt; lia). cbn
    [andb].
  eexists. unfold wz. rewrite (Z.add_comm (usage st (sc + 1)) u0). reflexivity.
Qed.

Lemma p9_rmmc_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a6 a7 s4 s5 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) m (cnt u0 : Z),
  RMREP st m -> 1 <= cnt <= 32 -> 0 <= u0 < 2^60 -> (forall i, 0 <= usage st i < 2^60) ->
  evt segs (p9_rmmc_post ra sp gp tp t1 t2 (Z_to_bv 64 sc) s1 (Z_to_bv 64 req) s4 s5 (Z_to_bv 64 s___malloc_lock)
    (Z_to_bv 64 (s___malloc_lock + 8 * sc)) (wz size) s10 s11 t3 t4 t5 t6 F fc m
               (mm_final size req (mm_usage1 st sc u0) (mm_cnt_red sc size cnt (mm_usage1 st sc u0) nos) nos))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 (wz u0) (wz 4096) (wz (size + 16)) (Z_to_bv 64 (Z.b2z nos)) (wz (size * cnt)) (Z_to_bv 64 31) a6 a7
             (Z_to_bv 64 req) (wz cnt) s4 s5 (Z_to_bv 64 s___malloc_lock) (Z_to_bv 64 (s___malloc_lock + 8 * sc)) (wz
               size) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x5ac)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_rw img_top ZCA ZOK ZORD RMREP K_rmrep_usage_read sc size req nos SC SZ RQ.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_rw; @img_top; @ZCA; @ZOK; @ZORD; @RMREP;
  @K_rmrep_usage_read; @sc; @size; @req; @nos; @SC; @SZ; @RQ]).
  intros until u0. intros MR CR UR USR.
  assert (U1R : 0 <= mm_usage1 st sc u0 < 2^61).
  { unfold mm_usage1. pose proof (USR (sc + 1)). destruct (Z.even sc && (sc <? 32)); lia. }
  eapply evt_cut. { eapply (p9_rusage1_walk _ _ _ _ t0 t1 t2 s1); [exact MR| exact UR| exact USR]. }
  cbv beta. intros ms' (a5' & ->).
  eapply evt_cut. { eapply (p9_rred_walk _ _ _ _ t0 t1 t2 s1); [exact CR| exact U1R]. }
  cbv beta. intros ms'' (a5'' & a6'' & a7'' & t0'' & s3'' & ->).
  assert (CRR : 1 <= mm_cnt_red sc size cnt (mm_usage1 st sc u0) nos <= 32).
  { unfold mm_cnt_red. repeat match goal with |- context [if ?b then _ else _] => destruct b end; zg9. }
  eapply evt_mono. { eapply p9_rj2c_walk; [exact CRR| exact U1R]. }
  cbv beta. unfold p9_rmmc_post. intros ms3 (t0x & a0' & a1' & a2' & a3' & a4' & a5x & a6x & a7x & ->).
  do 9 eexists. reflexivity.
Qed.
End MMC.

Lemma p9_rmm_call_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m,
  evt segs (fun ms' =>
      ms' = MS (mkR (Z_to_bv 64 (za + 0x6b0)) sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) s3 (Z_to_bv 64 3) (Z_to_bv 64 34)
        (Z_to_bv 64 (-1)) (Z_to_bv 64 0) a6 a7
                   (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 s___mmap) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x690)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK]).
  intros.
  apply (evtF_evt segs allF). step. step. step. step. step. step. step. step.
  apply evtF_done. reflexivity.
Qed.

Lemma p9_rmm_ret_fail_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc m,
  evt segs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x7d8)) fc None m (seg_rom segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x6b0)) fc None m (seg_rom segs)).
Proof using segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @ZCA; @ZOK]).
  intros. apply (evtF_evt segs allF). step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  apply evtF_done. reflexivity.
Qed.

Section MMOK.
Variables (st2 : mstate) (sc cnt size nd xa c : Z) (mt : aptr).
Let G := conc st2 mt.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis SZ : 16 <= size < 2^18.
Hypothesis ND : 16 <= nd < 2^40.
Hypothesis NDA : nd mod 4096 = 0.
Hypothesis XA : 0 < xa.
Hypothesis XA2 : xa + nd <= ATOP.
Hypothesis MST : meta_slot st2 mt.
Hypothesis REC : get_meta_rec st2 mt = meta0.
Hypothesis HC : c_mmap_counter (ctx st2) = c.
Hypothesis CR : 0 <= c < 2^32.

Lemma p9_rmm_ret_ok_walk :
  forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s7 s10 s11 t3 t4 t5 t6 : word) F fc m,
  RMREP st2 m -> mem_inv segs m ->
  evt segs (fun ms' => exists (a3' a4' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G)
                   (Z_to_bv 64 xa) (Z_to_bv 64 (cnt - 1)) (Z_to_bv 64 (mm_ai cnt size)) a3' a4' a5 a6 a7
                   (Z_to_bv 64 (-1)) (wz nd) s4 s5 (Z_to_bv 64 s___malloc_lock) s7 (wz size) (wz cnt) s10 s11 t3 t4 t5
                     t6)
              F (Z_to_bv 64 (za + 0x708)) fc None m' (seg_rom segs)
      /\ munch [(G, G + 40); (s___malloc_context + 12, s___malloc_context + 16)]%Z m m' /\ wmono segs m m' /\ mem_inv
        segs m'
      /\ RMREP (mm_st4 st2 nd mt) m' /\ c_mmap_counter (ctx (mm_st4 st2 nd mt)) = u32 (c + 1))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G) (Z_to_bv 64 xa) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (-1)) (wz nd) s4 s5 (Z_to_bv 64 s___malloc_lock) s7 (wz size) (wz cnt) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x6b0)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RCTXHEAD
  K_ctxhead K_rctx_head_eq K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame K_rmrep_set_mmap_counter st2 sc
  cnt size nd xa c mt CNT SZ ND NDA XA XA2 MST REC HC CR.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq;
  @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rmrep_set_mmap_counter; @st2; @sc; @cnt; @size;
  @nd; @xa; @c; @mt; @CNT; @SZ; @ND; @NDA; @XA; @XA2; @MST; @REC; @HC; @CR]).
  intros until m. intros MR MI.
  pose proof (munch_refl [(G, G + 40); (s___malloc_context + 12, s___malloc_context + 16)]%Z m) as MU. pose proof
    (wmono_refl segs m) as WM.
  pose proof (K_rmeta_slot_bounds st2 m mt MR MST) as (Gpos & GC & GI & G4 & _). fold G in Gpos, GC, GI, G4.
  atop_facts. pose proof p9_lock_ctx as LKC.
  apply (evtF_evt segs allF). step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. change
    (bv_unsigned (Z_to_bv 64 (-1))) with (2^64 - 1) in K. lia. }
  clear K.
  step.
  rmchunk MR MST CH. fold G in CH. rewrite REC in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc] in CH. rewrite meta_word_meta0 in CH.
  rmeta_open G MUa WMa.
  cbv beta iota delta [tset mkR].
  step.
  step. rewrite ?(wz_unsigned nd) by lia. rewrite p9_land_m4096 by lia. rewrite NDA, Z.sub_0_r.
  step. step. step. change (bv_swrap 32 (4096 + -16)) with 4080.
  rewrite (divu_word 4080 size) by zg9.
  pose proof (Z.div_pos 4080 size ltac:(zg9) ltac:(lia)) as D0. pose proof (Z.div_le_upper_bound 4080 size 255
    ltac:(lia) ltac:(lia)) as D1.
  set (d := 4080 / size) in *.
  pose proof (p9_ctxhead _ _ MR) as CX1. rewrite HC in CX1.
  pose proof (rw_cells_read_at segs _ _ _ 12 _ 4 (wa (s___malloc_lock + 20)) CX1 eq_refl eq_refl
                ltac:(unfold wa; f_equal; lia)) as RDC.
  step. rewrite ?(sx32_wz_sxv c) by lia.
  step. step. step. cbn [Z.shiftl Z.shiftr]. rewrite ?unsigned_lit by lia. rewrite ?Z.lor_0_l.
  step. rewrite ?(wz_unsigned (sxv c)) by (apply sxv_range).
  assert (ND12 : Z.shiftr nd 12 = nd / 4096) by (rewrite Z.shiftr_div_pow2 by zg9; reflexivity).
  assert (EWD : meta_word (m_set_maplen (Z.shiftr nd 12) meta0) = nd).
  { unfold meta_word, m_set_maplen, meta0. cbn [m_last_idx m_freeable m_sizeclass m_maplen]. rewrite ND12.
    change (2 ^ 52 - 1) with (Z.ones 52). rewrite Z.land_ones by zg9. rewrite Z.mod_small by (Z.div_mod_to_equations;
      lia).
    Z.div_mod_to_equations. lia. }
  step.
  lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR3 : RMREP (upd_meta mt (m_set_maplen (Z.shiftr nd 12)) st2) mX);
    [ unfold upd_meta; rewrite REC; eapply K_rmrep_put_meta_frame; [exact MR| exact MST| exact MUa| exact WMa|];
      eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
      unfold meta_cells; rewrite EWD; unfold pw; cbn [m_prev m_next m_mem m_avail m_freed oconc m_set_maplen meta0]; reflexivity
    | clear MUa WMa H ] end.
  set (st3 := upd_meta mt (m_set_maplen (Z.shiftr nd 12)) st2) in *.
  pose proof (rw_cells_store_ok_at segs _ _ _ 12 (C4 (wz c)) 4 (Z_to_bv 64 (s___malloc_lock + 20)) CX1 eq_refl eq_refl
    ltac:(unfold wa; f_equal; lia)) as SOK.
  clear CX1.
  st1.
  rewrite p9_le4_swrap_succ by lia.
  assert (VR : 0 <= u32 (c + 1) < 2^32) by (unfold u32; Z.div_mod_to_equations; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
    pose proof (K_rmrep_set_mmap_counter st3 mX (u32 (c + 1)) MR3 VR) as MR4 end.
  clear MR3.
  rraw_store_finish0 (s___malloc_context + 12) (le4 (wz (u32 (c + 1)))) MU WM SOK.
  assert (E4 : mm_st4 st2 nd mt = upd_ctx (set_mmap_counter (u32 (c + 1))) st3).
  { unfold mm_st4, st3, upd_ctx. change (ctx (upd_meta mt (m_set_maplen (Z.shiftr nd 12)) st2)) with (ctx st2). rewrite HC. reflexivity. }
  rewrite <- E4 in MR4.
  assert (C4' : c_mmap_counter (ctx (mm_st4 st2 nd mt)) = u32 (c + 1)) by (rewrite E4; reflexivity).
  step. step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
  assert (J : forall (a2v : word) (mn : Z), mn = (if cnt <? d then cnt else d) -> a2v = Z_to_bv 64 mn ->
    evt segs (fun ms' => exists (a3' a4' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G)
                   (Z_to_bv 64 xa) (Z_to_bv 64 (cnt - 1)) (Z_to_bv 64 (mm_ai cnt size)) a3' a4' a5 a6 a7
                   (Z_to_bv 64 (-1)) (wz nd) s4 s5 (Z_to_bv 64 s___malloc_lock) s7 (wz size) (wz cnt) s10 s11 t3 t4 t5
                     t6)
              F (Z_to_bv 64 (za + 0x708)) fc None m' (seg_rom segs)
      /\ munch [(G, G + 40); (s___malloc_context + 12, s___malloc_context + 16)]%Z m m' /\ wmono segs m m' /\ mem_inv
        segs m'
      /\ RMREP (mm_st4 st2 nd mt) m' /\ c_mmap_counter (ctx (mm_st4 st2 nd mt)) = u32 (c + 1))
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) (Z_to_bv 64 G) (Z_to_bv 64 xa) (Z_to_bv 64 d) a2v (Z_to_bv 64 nd) (Z_to_bv 64 (bv_swrap 32 c + 1)) a5 a6 a7
             (Z_to_bv 64 (-1)) (wz nd) s4 s5 (Z_to_bv 64 s___malloc_lock) s7 (wz size) (wz cnt) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x6f4)) fc None mX (seg_rom segs))) end.
  { intros a2v mn Hmn ->. apply (evtF_evt segs allF).
    assert (MNR : 0 <= mn <= cnt /\ mn <= d) by (rewrite Hmn; destruct (Z.ltb_spec cnt d); lia).
    step. rewrite ?(unsigned_lit mn) by lia. step. step. step. step.
    rewrite ?(wz_unsigned cnt) by lia. replace (cnt + -1) with (cnt - 1) by lia.
    assert (AI : mm_ai cnt size = (if mn =? 0 then 0 else mn - 1)).
    { unfold mm_ai. change (4096 - UNIT) with 4080. fold d. rewrite Hmn.
      destruct (Z.ltb_spec cnt d) as [LT|GE].
      - replace (cnt - 1 <? d - 1) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (cnt - 1 <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (cnt =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
      - replace (cnt - 1 <? d - 1) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct (Z.eqb_spec d 0) as [E0|NE0].
        + rewrite E0. reflexivity.
        + replace (d - 1 <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    assert (EA2 : Z_to_bv 64 (Z.land (Z.land (Z.b2z (mn <? Z.land (mn + -1) 18446744073709551615) + -1)
                    18446744073709551615) (Z.land (mn + -1) 18446744073709551615)) = Z_to_bv 64 (mm_ai cnt size)).
    { rewrite AI. destruct (Z.eqb_spec mn 0) as [E0|NE0].
      - rewrite E0. apply (f_equal (Z_to_bv 64)). apply Z.eqb_eq. reflexivity.
      - replace (Z.land (mn + -1) 18446744073709551615) with (mn - 1)
          by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones, Z.mod_small by zg9; lia).
        replace (mn <? mn - 1) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (mn =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        change (Z.land (Z.b2z false + -1) 18446744073709551615) with (Z.ones 64).
        rewrite Z.land_comm, Z.land_ones_low; [reflexivity| lia|].
        destruct (Z.eq_dec (mn - 1) 0) as [->|]; [cbn; zg9|]. apply Z.log2_lt_pow2; lia. }
    rewrite EA2.
    apply evtF_done. do 3 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact MR4| exact C4']. }
  if_cases K1; zify_cond K1; rewrite ?(wz_unsigned cnt), ?unsigned_lit in K1 by lia.
  -
    apply evt_evtF_allF. eapply J; [reflexivity|]. replace (cnt <? d) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
  -
    step. apply evt_evtF_allF. eapply J; [reflexivity|]. replace (cnt <? d) with false by (symmetry; apply Z.ltb_ge;
      lia). reflexivity.
Qed.
End MMOK.

Local Ltac rraw_store_finishF A bs' FR MU WM SOK :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX ?a ?bs) _) =>
    replace (write_to_mem mX a bs) with (write_to_mem mX (wa A) bs')
      by (f_equal; try reflexivity; try (rewrite le1_lit by lia; reflexivity); unfold wa; f_equal; lia);
    let L := fresh "LEN" in
    assert (L : Z.of_nat (length bs') = Z.of_nat (length bs')) by reflexivity;
    rewrite ?length_le8, ?length_le4, ?length_le2 in L at 1; cbn [length] in L;
    apply (rw_cells_frame segs mX _ _ A bs') in FR; [| idtac; lia | rewrite <- L; idtac; lia | rewrite <- L; idtac; cbn
      [cells_size csize Nat.add]; lia];
    apply (munch_write _ _ mX A bs') in MU; [| idtac; lia | rewrite <- L; idtac; lia | rewrite <- L; idtac; cbn
      [inside]; lia];
    apply (wmono_write segs _ mX (wa A) bs') in WM;
    lazymatch goal with HI : mem_inv segs mX |- _ =>
      apply (mem_inv_store segs mX (wa A) bs') in HI;
      [| first [ exact SOK | rewrite <- ?L; replace (wa A) with a by (unfold wa; f_equal; lia); exact SOK ] ]
    end;
    clear L SOK;
    let m' := fresh "m" in remember (write_to_mem mX (wa A) bs') as m' eqn:Em'; clear Em'
  end.

Section FAILM.
Variables (st : mstate) (mt : aptr).
Let G := conc st mt.
Hypothesis MST : meta_slot st mt.
Hypothesis FL : forall h, c_free_meta_head (ctx st) = Some h ->
  meta_slot st h /\ h <> mt /\ exists p, m_prev (get_meta_rec st h) = Some p /\ meta_slot st p /\ p <> mt.

Definition p9_rfailW (spv : Z) : list (Z * Z) :=
  (spv - 144, spv) :: (G, G + 40) :: (s___malloc_context + 16, s___malloc_context + 24)
  :: match c_free_meta_head (ctx st) with
     | Some h => (conc st h, conc st h + 40)
                 :: match m_prev (get_meta_rec st h) with Some p => [(conc st p, conc st p + 40)] | None => [] end
     | None => []
     end.

Lemma p9_rfailm1_walk :
  forall (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
         (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc m junk,
  RMREP st m -> mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp + -144) (p9_rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  ATOP <= bv_unsigned sp - 144 ->
  evt segs (fun ms' => exists (a1' s6' : word) m' junk',
      ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) (Z_to_bv 64 (-1)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x860)) fc None m' (seg_rom segs)
      /\ rw_cells segs m' (bv_unsigned sp + -144) (p9_rta_frame junk' s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav)
      /\ munch (p9_rfailW (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ RMREP (as_fm_st st mt) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x458)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RCTXHEAD
  K_ctxhead K_rctx_head_eq K_rmrep_transport_high K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame
  K_rmrep_set_free_head K_rmrep_extW st mt MST FL.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq;
  @K_rmrep_transport_high; @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rmrep_set_free_head;
  @K_rmrep_extW; @st; @mt; @MST; @FL]).
  intros until junk. intros MR MI FR SPC.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_rmeta_slot_bounds st m mt MR MST) as (Gpos & GC & GI & G4 & _). fold G in Gpos, GC, GI, G4.
  unfold p9_rfailW. unfold p9_rta_frame in *. atop_facts.
  assert (PRE : forall W, In (bv_unsigned sp - 144, bv_unsigned sp) W -> In (G, G + 40) W ->
    evt segs (fun ms' => exists m' junk',
      ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) (Z_to_bv 64 (-1)) (pw st
        (c_free_meta_head (ctx st))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4
        t5 t6)
              F (Z_to_bv 64 (za + 0x4b4)) fc None m' (seg_rom segs)
      /\ rw_cells segs m' (bv_unsigned sp + -144) ([CB 48 junk'; C8 CAN; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v;
        C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav])
      /\ munch W m m' /\ wmono segs m m' /\ mem_inv segs m' /\ RMREP (put_meta mt meta0 st) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x458)) fc None m (seg_rom segs))).
  { intros W HW1 HW2.
    rmchunk MR MST CH. fold G in CH.
    lazymatch type of CH with rw_cells segs m G [?c0; ?c1; ?c2; C4 ?av; C4 ?fr; ?c5] =>
      assert (CH' : rw_cells segs m G [c0; c1; c2; CB 8 (le4 av ++ le4 fr); c5]);
      [ eapply rw_cells_congr; [| | | exact CH]; [cbn [cells_bytes cbytes]; rewrite <- !app_assoc; reflexivity| reflexivity| cbn [cells_wf cell_wf]; rewrite length_app, !length_le4; ftauto]
      | clear CH ] end.
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40)]%Z m) as MUa.
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m) as MUs.
    apply (evtF_evt segs allF). st1. st1. st1. st1. st1.
    lazymatch goal with WMs : wmono segs m ?mX |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRs : RMREP st mX) by (eapply K_rmrep_transport_high; [exact MR | exact MUs | exact WMs | intros l h
        [E|[]]; inversion E; subst; atop_facts; lia]) end.
    clear MUs.
    rmeta_open G MUb WMb.
    step. st1. step. st1. step. st1. step. st1. step. st1.
    step. step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
    step. step. step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR0 : RMREP (put_meta mt meta0 st) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MRs| exact MST| exact MUb| exact WMb|];
        eapply rw_cells_congr; [| | | exact H]; [cbn [cells_bytes cbytes]; reflexivity| reflexivity| cbn; ftauto]
      | clear H MUb WMb ] end.
    pose proof (rw_cells_read_at segs _ _ _ 16 _ 8 (wa (s___malloc_lock + 24)) (p9_ctxhead _ _ MR0) eq_refl eq_refl
      ltac:(unfold wa; f_equal; lia)) as RDF.
    step.
    lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -144) (CB 8 ?j8 :: _) |- evtF _ _ _ (MS _ _ _ _ _ ?mX _)
      =>
      assert (FR' : rw_cells segs mX (bv_unsigned sp + -144)
        ([CB 48 (j8 ++ cells_bytes [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]); C8 CAN; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]));
      [ destruct H as [[WF BA] WR]; cbn [cells_wf cell_wf] in WF; destruct WF as [L8 WF'];
        split; [split; [cbn [cells_wf cell_wf]; rewrite length_app, L8; cbn; ftauto| cbn [cells_bytes cbytes] in BA |- *; rewrite <- !app_assoc; exact BA]
              | cbn [cells_size csize] in WR |- *; exact WR]
      | clear H ] end.
    apply evtF_done. do 2 eexists. split; [reflexivity|]. split; [exact FR'|].
    split. { eapply munch_weaken; [| exact MUa]. intros y Hy. cbn. split; [| split; [|exact I]]; eapply (outside_In _ y); eauto. }
    split; [assumption|]. split; [assumption| exact MR0]. }
  apply (evtF_evt segs allF). destruct (c_free_meta_head (ctx st)) as [h|] eqn:FH.
  -
    destruct (FL h eq_refl) as (MSh & NEh & p & HP & MSp & NEp). rewrite HP.
    pose proof (K_rmeta_slot_bounds st m h MR MSh) as (Hpos & HC' & HI & _ & _).
    pose proof (K_rmeta_slot_bounds st m p MR MSp) as (Ppos & PC & PI & _ & _).
    eapply evtF_cut; [apply evt_evtF_allF; apply (PRE [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40);
      (s___malloc_context + 16, s___malloc_context + 24); (conc st h, conc st h + 40); (conc st p, conc st p + 40)]%Z);
      cbn; ftauto|]. cbv beta.
    intros ms' (m1 & junk' & -> & FR1 & MU & WM1 & MI1 & MR0). clear PRE WM.
    set (st0 := put_meta mt meta0 st) in *.
    assert (MSm0 : meta_slot st0 mt) by (apply meta_slot_put_meta; exact MST).
    assert (MSh0 : meta_slot st0 h) by (apply meta_slot_put_meta; exact MSh).
    assert (MSp0 : meta_slot st0 p) by (apply meta_slot_put_meta; exact MSp).
    unfold pw. cbn [oconc]. unfold wz.
    step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. lia. } clear K.
    rmchunk MR0 MSm0 CH. rewrite meta_word_meta0 in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc meta0] in CH.
    change (conc st mt) with G in CH.
    rmeta_open G MUa WMa.
    st1.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR1 : RMREP (put_meta mt (mkMeta None (Some h) None 0 0 0 0 0 0) st0) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR0| exact MSm0| exact MUa| exact WMa|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed oconc]; change (conc st0 h) with (conc st h); reflexivity
      | clear MUa WMa H ] end.
    set (st1 := put_meta mt _ st0) in MR1.
    assert (MSm1 : meta_slot st1 mt) by (apply meta_slot_put_meta; exact MSm0).
    assert (MSh1 : meta_slot st1 h) by (apply meta_slot_put_meta; exact MSh0).
    assert (MSp1 : meta_slot st1 p) by (apply meta_slot_put_meta; exact MSp0).
    rmchunk MR1 MSh1 CH. unfold st1, st0 in CH. rewrite !get_meta_rec_put_other in CH by (congruence).
    rewrite HP in CH. cbn [oconc] in CH.
    step. clear CH.
    rmchunk MR1 MSm1 CH. cbn [m_prev m_next m_mem m_avail m_freed oconc] in CH. change (meta_word _) with 0 in CH.
    change (conc st0 mt) with G in CH. change (conc st mt) with G in CH.
    rmeta_open G MUb WMb.
    st1.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR2 : RMREP (put_meta mt (mkMeta (Some p) (Some h) None 0 0 0 0 0 0) st1) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR1| exact MSm1| exact MUb| exact WMb|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed oconc]; reflexivity
      | clear MUb WMb H ] end.
    set (st2 := put_meta mt _ st1) in MR2.
    assert (MSm2 : meta_slot st2 mt) by (apply meta_slot_put_meta; exact MSm1).
    assert (MSh2 : meta_slot st2 h) by (apply meta_slot_put_meta; exact MSh1).
    assert (MSp2 : meta_slot st2 p) by (apply meta_slot_put_meta; exact MSp1).
    rmchunk MR2 MSp2 CH. unfold st2, st1, st0 in CH. rewrite !get_meta_rec_put_other in CH by (congruence).
    rmeta_open (conc st p) MUc WMc.
    st1.
    lazymatch goal with H : rw_cells segs ?mX (conc st p) _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR3 : RMREP (put_meta p (m_set_next (Some mt) (get_meta_rec st p)) st2) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR2| exact MSp2| exact MUc| exact WMc|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed m_set_next oconc meta_word m_last_idx m_freeable m_sizeclass m_maplen];
        change (conc st2 mt) with G; reflexivity
      | clear MUc WMc H ] end.
    set (st3 := put_meta p _ st2) in MR3.
    assert (MSm3 : meta_slot st3 mt) by (apply meta_slot_put_meta; exact MSm2).
    assert (MSh3 : meta_slot st3 h) by (apply meta_slot_put_meta; exact MSh2).
    rmchunk MR3 MSm3 CH. unfold st3 in CH. rewrite get_meta_rec_put_other in CH by (intros E; exact (NEp (eq_sym E))).
    unfold st2 in CH. rewrite get_meta_rec_put_same in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc] in CH.
    change (conc st mt) with G in CH.
    step. clear CH.
    rmchunk MR3 MSh3 CH.
    rmeta_open (conc st h) MUd WMd.
    st1.
    lazymatch goal with H : rw_cells segs ?mX (conc st h) _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR4 : RMREP (put_meta h (m_set_prev (Some mt) (get_meta_rec st3 h)) st3) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR3| exact MSh3| exact MUd| exact WMd|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed m_set_prev oconc meta_word m_last_idx m_freeable m_sizeclass m_maplen];
        change (conc st3 mt) with G; reflexivity
      | clear MUd WMd H ] end.
    step.
    apply evtF_done. do 4 eexists. split; [reflexivity|]. split; [exact FR1|].
    split; [exact MU|]. split; [exact WM1|]. split; [assumption|].
    unfold as_fm_st, as_queue_st. cbn [get_head]. change (ctx (put_meta mt meta0 st)) with (ctx st). rewrite FH.
    unfold as_fm_link. rewrite get_meta_rec_put_other by congruence. rewrite HP. cbv zeta.
    eapply (K_rmrep_extW _ _ _ MR4); try reflexivity.
    intros q. unfold st3, st2, st1, st0, upd_meta.
    destruct (decide (q = h)) as [->|NQh].
    { rewrite !get_meta_rec_put_same. f_equal.
      destruct (decide (h = p)) as [<-|NHp].
      - rewrite !get_meta_rec_put_same. f_equal. rewrite !get_meta_rec_put_other by congruence. reflexivity.
      - rewrite !get_meta_rec_put_other by congruence. reflexivity. }
    rewrite !(get_meta_rec_put_other _ h _ q) by congruence.
    destruct (decide (q = p)) as [->|NQp].
    { rewrite !get_meta_rec_put_same. f_equal. rewrite !get_meta_rec_put_other by congruence. reflexivity. }
    rewrite !(get_meta_rec_put_other _ p _ q) by congruence.
    destruct (decide (q = mt)) as [->|NQm].
    { rewrite !get_meta_rec_put_same. reflexivity. }
    rewrite !(get_meta_rec_put_other _ mt _ q) by congruence. reflexivity.
  -
    eapply evtF_cut; [apply evt_evtF_allF; apply (PRE [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40);
      (s___malloc_context + 16, s___malloc_context + 24)]%Z); cbn; ftauto|]. cbv beta.
    intros ms' (m1 & junk' & -> & FR1 & MU & WM1 & MI1 & MR0). clear PRE WM.
    set (st0 := put_meta mt meta0 st) in *.
    assert (MSm0 : meta_slot st0 mt) by (apply meta_slot_put_meta; exact MST).
    unfold pw. cbn [oconc]. unfold wz.
    step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
    rmchunk MR0 MSm0 CH. rewrite meta_word_meta0 in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc meta0] in CH.
    change (conc st mt) with G in CH.
    rmeta_open G MUa WMa.
    st1. st1.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR1 : RMREP (put_meta mt (mkMeta (Some mt) (Some mt) None 0 0 0 0 0 0) st0) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR0| exact MSm0| exact MUa| exact WMa|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed oconc]; change (conc st0 mt) with G; reflexivity
      | clear MUa WMa H ] end.
    set (st1 := put_meta mt _ st0) in MR1.
    step.
    pose proof (p9_ctxhead _ _ MR1) as CX1.
    pose proof (rw_cells_store_ok_at segs _ _ _ 16 (C8 (pw st1 (c_free_meta_head (ctx st1)))) 8 (Z_to_bv 64
      (s___malloc_lock + 24)) CX1 eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK. clear CX1.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (K_rmrep_set_free_head st1 mX (Some mt) MR1) as MR2; idtac end.
    unfold pw in MR2. cbn [oconc] in MR2. change (conc st1 mt) with G in MR2.
    rraw_store_finishF (s___malloc_context + 16) (le8 (wz G)) FR1 MU WM1 SOK.
    step.
    apply evtF_done. do 4 eexists. split; [reflexivity|]. split; [exact FR1|].
    split; [exact MU|]. split; [exact WM1|]. split; [assumption|].
    unfold as_fm_st, as_queue_st. cbn [get_head]. change (ctx (put_meta mt meta0 st)) with (ctx st). rewrite FH.
    unfold as_fm_single. cbn [set_head].
    eapply (K_rmrep_extW _ _ _ MR2); try reflexivity.
    intros q. unfold st1, st0, upd_meta. rewrite !rec_upd_ctx.
    destruct (decide (q = mt)) as [->|NQm].
    { rewrite !get_meta_rec_put_same. reflexivity. }
    rewrite !(get_meta_rec_put_other _ mt _ q) by congruence. reflexivity.
Qed.
Lemma p9_rfailm2_walk :
  forall (sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
         (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc m junk,
  RMREP st m -> mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp + -144) (p9_rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  ATOP <= bv_unsigned sp - 144 ->
  evt segs (fun ms' => exists (s6' : word) m' junk',
      ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x860)) fc None m' (seg_rom segs)
      /\ rw_cells segs m' (bv_unsigned sp + -144) (p9_rta_frame junk' s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav)
      /\ munch (p9_rfailW (bv_unsigned sp)) m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ RMREP (as_fm_st st mt) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x7d8)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard s___malloc_context
  s___libc img_lo img_hi img_rw img_top ZCA ZOK ZRG_s___malloc_lock ZRG_s___malloc_context ZIMG ZORD RMREP RCTXHEAD
  K_ctxhead K_rctx_head_eq K_rmrep_transport_high K_rmeta_slot_bounds K_rmrep_meta_chunk K_rmrep_put_meta_frame
  K_rmrep_set_free_head K_rmrep_extW st mt MST FL.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @s___malloc_context; @s___libc; @img_lo; @img_hi; @img_rw; @img_top; @ZCA; @ZOK;
  @ZRG_s___malloc_lock; @ZRG_s___malloc_context; @ZIMG; @ZORD; @RMREP; @RCTXHEAD; @K_ctxhead; @K_rctx_head_eq;
  @K_rmrep_transport_high; @K_rmeta_slot_bounds; @K_rmrep_meta_chunk; @K_rmrep_put_meta_frame; @K_rmrep_set_free_head;
  @K_rmrep_extW; @st; @mt; @MST; @FL]).
  intros until junk. intros MR MI FR SPC.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_rmeta_slot_bounds st m mt MR MST) as (Gpos & GC & GI & G4 & _). fold G in Gpos, GC, GI, G4.
  unfold p9_rfailW. unfold p9_rta_frame in *. atop_facts.
  assert (PRE : forall W, In (bv_unsigned sp - 144, bv_unsigned sp) W -> In (G, G + 40) W ->
    evt segs (fun ms' => exists m' junk',
      ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) (pw st (c_free_meta_head
        (ctx st))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x830)) fc None m' (seg_rom segs)
      /\ rw_cells segs m' (bv_unsigned sp + -144) ([CB 48 junk'; C8 CAN; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v;
        C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav])
      /\ munch W m m' /\ wmono segs m m' /\ mem_inv segs m' /\ RMREP (put_meta mt meta0 st) m')
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 (Z_to_bv 64 G) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 (Z_to_bv 64 s___malloc_lock) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x7d8)) fc None m (seg_rom segs))).
  { intros W HW1 HW2.
    rmchunk MR MST CH. fold G in CH.
    lazymatch type of CH with rw_cells segs m G [?c0; ?c1; ?c2; C4 ?av; C4 ?fr; ?c5] =>
      assert (CH' : rw_cells segs m G [c0; c1; c2; CB 8 (le4 av ++ le4 fr); c5]);
      [ eapply rw_cells_congr; [| | | exact CH]; [cbn [cells_bytes cbytes]; rewrite <- !app_assoc; reflexivity| reflexivity| cbn [cells_wf cell_wf]; rewrite length_app, !length_le4; ftauto]
      | clear CH ] end.
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40)]%Z m) as MUa.
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)]%Z m) as MUs.
    apply (evtF_evt segs allF). st1. st1. st1. st1. st1.
    lazymatch goal with WMs : wmono segs m ?mX |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRs : RMREP st mX) by (eapply K_rmrep_transport_high; [exact MR | exact MUs | exact WMs | intros l h
        [E|[]]; inversion E; subst; atop_facts; lia]) end.
    clear MUs.
    rmeta_open G MUb WMb.
    step. st1. step. st1. step. st1. step. st1. step. st1.
    step. step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
    step. step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR0 : RMREP (put_meta mt meta0 st) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MRs| exact MST| exact MUb| exact WMb|];
        eapply rw_cells_congr; [| | | exact H]; [cbn [cells_bytes cbytes]; reflexivity| reflexivity| cbn; ftauto]
      | clear H MUb WMb ] end.
    pose proof (rw_cells_read_at segs _ _ _ 16 _ 8 (wa (s___malloc_lock + 24)) (p9_ctxhead _ _ MR0) eq_refl eq_refl
      ltac:(unfold wa; f_equal; lia)) as RDF.
    step.
    lazymatch goal with H : rw_cells segs ?mX (bv_unsigned sp + -144) (CB 8 ?j8 :: _) |- evtF _ _ _ (MS _ _ _ _ _ ?mX _)
      =>
      assert (FR' : rw_cells segs mX (bv_unsigned sp + -144)
        ([CB 48 (j8 ++ cells_bytes [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]); C8 CAN; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]));
      [ destruct H as [[WF BA] WR]; cbn [cells_wf cell_wf] in WF; destruct WF as [L8 WF'];
        split; [split; [cbn [cells_wf cell_wf]; rewrite length_app, L8; cbn; ftauto| cbn [cells_bytes cbytes] in BA |- *; rewrite <- !app_assoc; exact BA]
              | cbn [cells_size csize] in WR |- *; exact WR]
      | clear H ] end.
    apply evtF_done. do 2 eexists. split; [reflexivity|]. split; [exact FR'|].
    split. { eapply munch_weaken; [| exact MUa]. intros y Hy. cbn. split; [| split; [|exact I]]; eapply (outside_In _ y); eauto. }
    split; [assumption|]. split; [assumption| exact MR0]. }
  apply (evtF_evt segs allF). destruct (c_free_meta_head (ctx st)) as [h|] eqn:FH.
  -
    destruct (FL h eq_refl) as (MSh & NEh & p & HP & MSp & NEp). rewrite HP.
    pose proof (K_rmeta_slot_bounds st m h MR MSh) as (Hpos & HC' & HI & _ & _).
    pose proof (K_rmeta_slot_bounds st m p MR MSp) as (Ppos & PC & PI & _ & _).
    eapply evtF_cut; [apply evt_evtF_allF; apply (PRE [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40);
      (s___malloc_context + 16, s___malloc_context + 24); (conc st h, conc st h + 40); (conc st p, conc st p + 40)]%Z);
      cbn; ftauto|]. cbv beta.
    intros ms' (m1 & junk' & -> & FR1 & MU & WM1 & MI1 & MR0). clear PRE WM.
    set (st0 := put_meta mt meta0 st) in *.
    assert (MSm0 : meta_slot st0 mt) by (apply meta_slot_put_meta; exact MST).
    assert (MSh0 : meta_slot st0 h) by (apply meta_slot_put_meta; exact MSh).
    assert (MSp0 : meta_slot st0 p) by (apply meta_slot_put_meta; exact MSp).
    unfold pw. cbn [oconc]. unfold wz.
    step. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia. { exfalso. lia. } clear K.
    rmchunk MR0 MSm0 CH. rewrite meta_word_meta0 in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc meta0] in CH.
    change (conc st mt) with G in CH.
    rmeta_open G MUa WMa.
    st1.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR1 : RMREP (put_meta mt (mkMeta None (Some h) None 0 0 0 0 0 0) st0) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR0| exact MSm0| exact MUa| exact WMa|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed oconc]; change (conc st0 h) with (conc st h); reflexivity
      | clear MUa WMa H ] end.
    set (st1 := put_meta mt _ st0) in MR1.
    assert (MSm1 : meta_slot st1 mt) by (apply meta_slot_put_meta; exact MSm0).
    assert (MSh1 : meta_slot st1 h) by (apply meta_slot_put_meta; exact MSh0).
    assert (MSp1 : meta_slot st1 p) by (apply meta_slot_put_meta; exact MSp0).
    rmchunk MR1 MSh1 CH. unfold st1, st0 in CH. rewrite !get_meta_rec_put_other in CH by (congruence).
    rewrite HP in CH. cbn [oconc] in CH.
    step. clear CH.
    rmchunk MR1 MSm1 CH. cbn [m_prev m_next m_mem m_avail m_freed oconc] in CH. change (meta_word _) with 0 in CH.
    change (conc st0 mt) with G in CH. change (conc st mt) with G in CH.
    rmeta_open G MUb WMb.
    st1.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR2 : RMREP (put_meta mt (mkMeta (Some p) (Some h) None 0 0 0 0 0 0) st1) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR1| exact MSm1| exact MUb| exact WMb|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed oconc]; reflexivity
      | clear MUb WMb H ] end.
    set (st2 := put_meta mt _ st1) in MR2.
    assert (MSm2 : meta_slot st2 mt) by (apply meta_slot_put_meta; exact MSm1).
    assert (MSh2 : meta_slot st2 h) by (apply meta_slot_put_meta; exact MSh1).
    assert (MSp2 : meta_slot st2 p) by (apply meta_slot_put_meta; exact MSp1).
    rmchunk MR2 MSp2 CH. unfold st2, st1, st0 in CH. rewrite !get_meta_rec_put_other in CH by (congruence).
    rmeta_open (conc st p) MUc WMc.
    st1.
    lazymatch goal with H : rw_cells segs ?mX (conc st p) _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR3 : RMREP (put_meta p (m_set_next (Some mt) (get_meta_rec st p)) st2) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR2| exact MSp2| exact MUc| exact WMc|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed m_set_next oconc meta_word m_last_idx m_freeable m_sizeclass m_maplen];
        change (conc st2 mt) with G; reflexivity
      | clear MUc WMc H ] end.
    set (st3 := put_meta p _ st2) in MR3.
    assert (MSm3 : meta_slot st3 mt) by (apply meta_slot_put_meta; exact MSm2).
    assert (MSh3 : meta_slot st3 h) by (apply meta_slot_put_meta; exact MSh2).
    rmchunk MR3 MSm3 CH. unfold st3 in CH. rewrite get_meta_rec_put_other in CH by (intros E; exact (NEp (eq_sym E))).
    unfold st2 in CH. rewrite get_meta_rec_put_same in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc] in CH.
    change (conc st mt) with G in CH.
    step. clear CH.
    step.
    rmchunk MR3 MSh3 CH.
    rmeta_open (conc st h) MUd WMd.
    st1.
    lazymatch goal with H : rw_cells segs ?mX (conc st h) _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR4 : RMREP (put_meta h (m_set_prev (Some mt) (get_meta_rec st3 h)) st3) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR3| exact MSh3| exact MUd| exact WMd|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed m_set_prev oconc meta_word m_last_idx m_freeable m_sizeclass m_maplen];
        change (conc st3 mt) with G; reflexivity
      | clear MUd WMd H ] end.
    step.
    apply evtF_done. do 3 eexists. split; [reflexivity|]. split; [exact FR1|].
    split; [exact MU|]. split; [exact WM1|]. split; [assumption|].
    unfold as_fm_st, as_queue_st. cbn [get_head]. change (ctx (put_meta mt meta0 st)) with (ctx st). rewrite FH.
    unfold as_fm_link. rewrite get_meta_rec_put_other by congruence. rewrite HP. cbv zeta.
    eapply (K_rmrep_extW _ _ _ MR4); try reflexivity.
    intros q. unfold st3, st2, st1, st0, upd_meta.
    destruct (decide (q = h)) as [->|NQh].
    { rewrite !get_meta_rec_put_same. f_equal.
      destruct (decide (h = p)) as [<-|NHp].
      - rewrite !get_meta_rec_put_same. f_equal. rewrite !get_meta_rec_put_other by congruence. reflexivity.
      - rewrite !get_meta_rec_put_other by congruence. reflexivity. }
    rewrite !(get_meta_rec_put_other _ h _ q) by congruence.
    destruct (decide (q = p)) as [->|NQp].
    { rewrite !get_meta_rec_put_same. f_equal. rewrite !get_meta_rec_put_other by congruence. reflexivity. }
    rewrite !(get_meta_rec_put_other _ p _ q) by congruence.
    destruct (decide (q = mt)) as [->|NQm].
    { rewrite !get_meta_rec_put_same. reflexivity. }
    rewrite !(get_meta_rec_put_other _ mt _ q) by congruence. reflexivity.
  -
    eapply evtF_cut; [apply evt_evtF_allF; apply (PRE [(bv_unsigned sp - 144, bv_unsigned sp); (G, G + 40);
      (s___malloc_context + 16, s___malloc_context + 24)]%Z); cbn; ftauto|]. cbv beta.
    intros ms' (m1 & junk' & -> & FR1 & MU & WM1 & MI1 & MR0). clear PRE WM.
    set (st0 := put_meta mt meta0 st) in *.
    assert (MSm0 : meta_slot st0 mt) by (apply meta_slot_put_meta; exact MST).
    unfold pw. cbn [oconc]. unfold wz.
    step. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. } clear K.
    rmchunk MR0 MSm0 CH. rewrite meta_word_meta0 in CH. cbn [m_prev m_next m_mem m_avail m_freed oconc meta0] in CH.
    change (conc st mt) with G in CH.
    rmeta_open G MUa WMa.
    st1. st1.
    lazymatch goal with H : rw_cells segs ?mX G _ |- evtF _ _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MR1 : RMREP (put_meta mt (mkMeta (Some mt) (Some mt) None 0 0 0 0 0 0) st0) mX);
      [ eapply K_rmrep_put_meta_frame; [exact MR0| exact MSm0| exact MUa| exact WMa|];
        eapply rw_cells_congr; [| | | exact H]; [| reflexivity| cbn; ftauto];
        unfold meta_cells, pw; cbn [m_prev m_next m_mem m_avail m_freed oconc]; change (conc st0 mt) with G; reflexivity
      | clear MUa WMa H ] end.
    set (st1 := put_meta mt _ st0) in MR1.
    step.
    pose proof (p9_ctxhead _ _ MR1) as CX1.
    pose proof (rw_cells_store_ok_at segs _ _ _ 16 (C8 (pw st1 (c_free_meta_head (ctx st1)))) 8 (Z_to_bv 64
      (s___malloc_lock + 24)) CX1 eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK. clear CX1.
    st1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (K_rmrep_set_free_head st1 mX (Some mt) MR1) as MR2; idtac end.
    unfold pw in MR2. cbn [oconc] in MR2. change (conc st1 mt) with G in MR2.
    rraw_store_finishF (s___malloc_context + 16) (le8 (wz G)) FR1 MU WM1 SOK.
    step.
    apply evtF_done. do 3 eexists. split; [reflexivity|]. split; [exact FR1|].
    split; [exact MU|]. split; [exact WM1|]. split; [assumption|].
    unfold as_fm_st, as_queue_st. cbn [get_head]. change (ctx (put_meta mt meta0 st)) with (ctx st). rewrite FH.
    unfold as_fm_single. cbn [set_head].
    eapply (K_rmrep_extW _ _ _ MR2); try reflexivity.
    intros q. unfold st1, st0, upd_meta. rewrite !rec_upd_ctx.
    destruct (decide (q = mt)) as [->|NQm].
    { rewrite !get_meta_rec_put_same. reflexivity. }
    rewrite !(get_meta_rec_put_other _ mt _ q) by congruence. reflexivity.
Qed.
End FAILM.

Lemma p9_ras_ret0 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1
  : word)
    (s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav : word) F fc (m : word -> option byte) (junk : list byte) (st' : mstate) (lo : Z),
  RMREP st' m -> mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp + -144) (p9_rta_frame junk s9v s8v s7v s6v s5v s4v s3v s2v s1v s0v rav) ->
  stk segs m lo (bv_unsigned sp + -144) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  evt segs (fun ms' => exists (a1' a2' : word),
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v a0 a1' a2' a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10 s11 t3 t4 t5 t6)
              F (ret_pc rav) fc None m (seg_rom segs)
      /\ stk segs m lo (bv_unsigned sp))
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64
      s___stack_chk_guard) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x860)) fc None m (seg_rom segs)).
Proof using rc segs za g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta d_520
  s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local s___stack_chk_guard ZCA ZOK RMREP K_guard.
  ltac2:(PinC.pin_clear [@rc; @segs; @za; @g___stack_chk_guard; @s___malloc_lock; @d_456; @s___malloc_size_classes;
  @s___malloc_alloc_meta; @d_520; @s_small_cnt_tab; @s_med_cnt_tab; @s_enframe; @s___mmap; @s___stack_chk_fail_local;
  @s___stack_chk_guard; @ZCA; @ZOK; @RMREP; @K_guard]).
  intros until lo. intros MR' MI FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (K_guard st' m MR') as GUARD.
  unfold p9_rta_frame in *. atop_facts.
  apply (evtF_evt segs allF). step. step. step. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }
  step. step. step. step. step. step. step. step. step. step. step. step. step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. do 2 eexists. split; [reflexivity| exact ST].
Qed.

End P9AS.
End P9AS_RC.
