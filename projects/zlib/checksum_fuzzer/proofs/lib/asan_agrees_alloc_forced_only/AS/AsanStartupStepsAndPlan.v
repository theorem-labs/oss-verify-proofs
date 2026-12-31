(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); one copy each of XB0 and XE0 (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartup.v) moved here; the other copies
   are deleted; the Requires of AgentNodes and Gap04 removed, as other Requires of this file already load them (the
   Imports of AgentNodes and Gap04 kept). *)
(* Modified by Theorem Labs, 2026-12: its redefinition of zify_convert_to_euclidean_division_equations_flag made
   Local; 1 Local redefinition of a tactic from Stdlib's Zify, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: node_mmap2_sound finds the case of the protection and flags with the new local
   tactic flag_arm instead of tauto, and mmap_null_sound1 first rewrites the filter of mmap_null to its plain form
   (kn_grant_filterM_eq); 1 comment is new. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 5 section lemmas; one copy each of XN0 (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartup.v) and holes_only (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanBoot.v) moved here; the other copies
   are deleted. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of
   zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 5 comments are reworded in the modules
   AsanNodesMmA (4), AsanNodesMaxVA (1); a new comment says what the modules hold; the proofs are the sources' own; the
   sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesIface.v,
   sha256 ca2c8e30ed90026b1f3907811c6a0cbd44a521ccb87d9bb79441605d87adb2ab;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v,
   sha256 5ac1e822f9732f74fb6499a06414ec56ee0a98eb312f6eaedd2a58a622aef117;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v,
   sha256 e2dcf9c5c91ae1ea8e0132321bbc17980505571a324b00c554fda093eb95f06a;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanPlanSound2.v,
   sha256 e8d2076c520362496de267632ab457037d285169604f8a36b398cfee8299e3bf;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesMaxVA.v,
   sha256 818257e38738e65831fdae4c87aaa16835717c374862f8bc1a5344ae782b4e16. *)
(* 5 modules, each named after the file that it was; other files name them AsanStartupStepsAndPlan.<module>. What
   they hold:
   - that the start-up plan's steps for the mmap and mprotect calls are sound: AsanNodesMmA;
   - steps of the start-up plan that run no code and only change what its check knows: AsanNodesWJoin;
   - why the check of the start-up plan is enough, for single steps of the plan: AsanPlanSound2;
   - that the start-up plan's step for the code of AS/AsanMaxVA.v is sound: AsanNodesMaxVA;
   - about the steps of the start-up plan that are system calls: AsanNodesIface. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run LinuxProcessSem.Sys.Mm.Mmap
  LinuxProcessSem.Sys.Mm.Mprotect Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame AgentLib AsanAcct AsanSymbolicStepsAndStartupPlan AxSymExec3
  AxSymExec3Sound AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas AsanTraceLemmasAndSymbolicSteps_CatExec
  AsanTraceLemmas_Writes StoreOk AsanTraceLemmasAndStartupSteps AsanTraceLemmas_MmapAndAllocation BackingAlgebra
  AsanNodesLibE AsanNodesMmLib AsanCeil AsanPlanSoundSums AsanNodesAux AsanMaxVA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module AsanNodesIface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3
  AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section Iface.
Variable SEGS : list Segment.
Variable VSEGS : list Segment.   (* the run reads SEGS ++ VSEGS *)
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable SINV : env -> (word -> option byte) -> Prop.
Variable argH : env -> word -> bool.
Variable FS0 : Fs.Fs.

Definition OBL_mmap2 : Prop := mm2_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 (node_mmap2 A nx0 LIMIT).
Definition OBL_mmapin : Prop := forall hole : bool, mm3_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 (node_mmapin A LIMIT hole).
Definition OBL_mprotect2 : Prop := mm2_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 (node_mprotect2 A LIMIT).
Definition OBL_brk2 : Prop := brk2_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0.
Definition OBL_sys : Prop := forall y : snode, sys_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 y.
Definition OBL_exit : Prop := exit_stmt SEGS VSEGS A LIMIT SINV argH FS0.

Definition OBL_all : Prop := OBL_mmap2 /\ OBL_mmapin /\ OBL_mprotect2 /\ OBL_brk2 /\ OBL_sys /\ OBL_exit.

Lemma OBL_mmap2_unfold :
  OBL_mmap2 <->
  forall cs csa csb E R FULL model TB,
    cs_ok SEGS A LIMIT SINV argH FS0 E cs R FULL model ->
    is_ecall_at SEGS cs = true ->
    node_mmap2 A nx0 LIMIT cs = Some (csa, csb) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' ->
        cs_ok SEGS A LIMIT SINV argH FS0 E' csb R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes (SEGS ++ VSEGS) (cfg_of (SEGS ++ VSEGS) R' (pc csb) FULL' model') TB) ->
    srealizes (SEGS ++ VSEGS) (cfg_of (SEGS ++ VSEGS) R (pc cs) FULL model) TB.
Proof using SEGS VSEGS A nx0 LIMIT SINV argH FS0. ltac2:(PinC.pin_clear [@SEGS; @VSEGS; @A; @nx0; @LIMIT; @SINV; @argH;
  @FS0]). unfold OBL_mmap2, mm2_stmt. tauto. Qed.
End Iface.
End AsanNodesIface.

Module AsanNodesMmA.
(* AsanNodesMmA: this library's text, with the edits that linux-process-semantics made to theories/Common/AsanNodesMmA.v
   *)
(* Section Nodes has VSEGS and VSEGS_nx: srealizes, cfg and the mmap / mprotect nodes' configurations are over SEGS ++
   VSEGS; is_ecall_at_sound_r lifts the ecall fetch *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Logic.FunctionalExtensionality.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mprotect.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib
  AsanTraceLemmasAndStartupSteps.AgentNodes
  AsanTraceLemmasAndStartupSteps.Nodes
  AsanTraceLemmas_MmapAndAllocation.AllocSim
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape
  AsanSymbolicStepsAndStartupPlan.AsanPlacement
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.BackingAlgebra
  AsanTraceLemmas_MmapAndAllocation.MmapSim
  AsanTraceLemmasAndStartupSteps.RefNodes
  AsanTraceLemmasAndStartupSteps.Gap04.
Import AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanNodesIface.
Import AsanNodesLibE.
Import AsanNodesMmLib.
Import AsanCeil.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope Z_scope.

Import AX2. Import AX2S. Import AP. Import APS.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma some_inj12 : forall {T : Type} (a b : T), Some a = Some b -> a = b.
Proof. intros T a b H. injection H. auto. Qed.

(* a NULL hint never declines a placement (linux-process-semantics' place_declined_b), as place_declined_b_null in
   Lib/Nodes, with AgentLib.u64_lit for the literal *)
Lemma mma_declined_null : forall kb h nZ,
  place_declined_b kb h (Z_to_bv 64 0) nZ = false.
Proof.
  intros kb h nZ. unfold place_declined_b. cbv zeta.
  assert (G0 : hint_address (Z_to_bv 64 0) = 0%Z).
  { unfold hint_address, page_round_down_Z. rewrite u64_lit by lia. reflexivity. }
  rewrite G0. reflexivity.
Qed.

Section Nodes.
Variable SEGS : list Segment.
(* SEGS is the checker's list; the run reads SEGS ++ VSEGS *)
Variable VSEGS : list Segment.
Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
Variable A : atable.
Variable nx0 : nat.                      Variable LIMIT : Z.
Variable SINV : env -> (word -> option byte) -> Prop.
Variable argH : env -> word -> bool.     Variable FS0 : Fs.Fs.
Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.
Hypothesis RES_len : res_len_ok SEGS A.
Hypothesis RES_hull : Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A)
                             (segments_reserved SEGS).
Hypothesis HULL_ok : hull_ok A.                  Hypothesis SHADOW_ok : shadow_ok A.
Hypothesis HULL_cov : AsanNodesMmLib.hull_cov SEGS A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis argH_high2 : forall E M (a : word), SINV E M -> argH E a = true -> APS.uE E e_sp0 <= bv_unsigned a.
Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

#[local] Notation CSOK := (APS.cs_ok SEGS A LIMIT SINV argH FS0).
#[local] Notation HID := (APS.hid A argH).
#[local] Notation VIS := (APS.vis A).
#[local] Notation MR := (APS.Mr A argH).
#[local] Notation ALLOW := (APS.allowA A).
#[local] Notation cfg := (cfg_of (SEGS ++ VSEGS)).

Let HS : nat -> option acs := fun _ => None.
Let XN : nat -> list expr -> acs -> option acs := fun _ _ _ => None.
Let XE : nat -> list expr -> acs -> option (Z * list spiece * acs) := fun _ _ _ => None.
Let XB : nat -> list expr -> acs -> option (acs * acs) := fun _ _ _ => None.
Let RES_len' : length (segments_reserved SEGS) = n_res A := RES_len.
Let HULL_ok' : 0 <= img_lo A /\ img_lo A mod 4096 = 0 /\ img_hi A mod 4096 = 0 /\ img_hi A <= KHI := HULL_ok.
Let SHADOW_ok' : 0 <= shadow_off A <= 2 ^ 47 := SHADOW_ok.
Let RES_hullH : RES_hull_def SEGS A := RES_hull.

Let reg_sound' := APS.reg_sound SEGS A LIMIT SINV argH FS0.
Let reg_lit_sound' := APS.reg_lit_sound SEGS A LIMIT SINV argH FS0.
Let kentry_keep_sem' := APS.kentry_keep_sem SEGS.
Let kentry_apart_b_sem' := APS.kentry_apart_b_sem SEGS.
Let regs_ok_set_n' := APS.regs_ok_set_n.
Let in_ivs_map_den' := APS.in_ivs_map_den.
Let kimg_clip_in_hull' := APS.kimg_clip_in_hull A.
Let cs_ok_agree' := APS.cs_ok_agree SEGS A nx0 LIMIT SINV argH argH_agree SINV_agree FS0.
Let cs_ok_frame' := APS.cs_ok_frame SEGS A LIMIT SINV argH SINV_frame FS0.
Let hid_agree' := APS.hid_agree A nx0 argH argH_agree.
Let vis_add_sound' := APS.vis_add_sound SEGS A LIMIT HS XN XE XB SHADOW_ok SINV argH argH_high2 FS0 0%nat.
Let A_wf_allowA' := APS.A_wf_allowA A HS XN XE XB 0%nat.
Let know_ok_unhide' := APS.know_ok_unhide SEGS A.
Let hid_hull' := APS.hid_hull A HULL_ok argH argH_high.
Let H_off_segments_cs' := APS.H_off_segments_cs SEGS A SEGS_in_hull HULL_ok argH argH_high.
Let maps_match_exact' := APS.maps_match_exact nx0 HS XN XE XB.

Let budget_slack := AsanNodesMmLib.budget_slack SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let escale_4096_denot := AsanNodesMmLib.escale_4096_denot SEGS A RES_len HULL_ok.
Let find_containing_sound := AsanNodesMmLib.find_containing_sound SEGS A RES_len.
Let fixed_args_sound := AsanNodesMmLib.fixed_args_sound SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let fixed_cs1 := AsanNodesMmLib.fixed_cs1 A.
Let gap_ok_sound := AsanNodesMmLib.gap_ok_sound SEGS A LIMIT SINV argH FS0 RES_len HULL_ok SHADOW_ok.
Let gap_weight_eq := AsanNodesMmLib.gap_weight_eq SEGS A RES_len.
Let grant_cs1_ok := AsanNodesMmLib.grant_cs1_ok SEGS A LIMIT SINV argH FS0 RES_len HULL_ok argH_high2 SINV_frame.
Let grant_eager_le := AsanNodesMmLib.grant_eager_le SEGS A RES_len HULL_ok.
Let grant_keep_apart := AsanNodesMmLib.grant_keep_apart SEGS A RES_len HULL_ok.
Let grant_new_facts := AsanNodesMmLib.grant_new_facts SEGS A LIMIT SINV argH FS0 RES_len HULL_ok argH_high2.
Let grant_vis_add := AsanNodesMmLib.grant_vis_add SEGS A LIMIT SINV argH FS0 SEGS_in_hull RES_len HULL_ok SHADOW_ok argH_high argH_high2.
Let grant_wf := AsanNodesMmLib.grant_wf SEGS A RES_len.
Let in_allow_ext := AsanNodesMmLib.in_allow_ext A.
Let inside_maps_apart := AsanNodesMmLib.inside_maps_apart SEGS A RES_len HULL_ok.
Let kimg_in_hull_cons2 := AsanNodesMmLib.kimg_in_hull_cons2 A HULL_ok SHADOW_ok.
Let kimg_in_hull_pure := AsanNodesMmLib.kimg_in_hull_pure A.
Let kmem_ok := AsanNodesMmLib.kmem_ok SEGS A RES_len HULL_ok.
Let kn_grant_filter_ok := AsanNodesMmLib.kn_grant_filter_ok SEGS A RES_len HULL_ok.
Let kn_rezero_clip_ok := AsanNodesMmLib.kn_rezero_clip_ok SEGS A RES_len HULL_ok.
Let kn_rezero_hull_ok := AsanNodesMmLib.kn_rezero_hull_ok SEGS A RES_len HULL_ok.
Let kn_rezero_ok_gen := AsanNodesMmLib.kn_rezero_ok_gen SEGS A RES_len HULL_ok.
Let kn_unfill_clip_ok := AsanNodesMmLib.kn_unfill_clip_ok SEGS A RES_len HULL_ok.
Let maps_match_disjoint := AsanNodesMmLib.maps_match_disjoint SEGS A RES_len.
Let mmap_fixed_grant_cs1 := AsanNodesMmLib.mmap_fixed_grant_cs1 SEGS A LIMIT SINV argH FS0 RES_len HULL_ok SHADOW_ok argH_high2 SINV_frame.
Let mmap_fixed_old_facts := AsanNodesMmLib.mmap_fixed_old_facts SEGS A nx0 LIMIT SINV argH FS0 RES_len RES_hull HULL_ok.
Let mmap_fixed_hole_facts := AsanNodesMmLib.mmap_fixed_hole_facts SEGS A LIMIT SINV argH FS0 RES_len HULL_ok SHADOW_ok.
Let fixed_pre := AsanNodesMmLib.fixed_pre SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let mmap_len_sound := AsanNodesMmLib.mmap_len_sound SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let mmap_null_cs1 := AsanNodesMmLib.mmap_null_cs1 SEGS A nx0 LIMIT SINV argH FS0 RES_len HULL_ok HULL_cov argH_high2 argH_agree SINV_frame SINV_agree.
Let null_cs1 := AsanNodesMmLib.null_cs1 A.
Let overlap_sum_contained := AsanNodesMmLib.overlap_sum_contained SEGS A RES_len HULL_ok.
Let page_aligned_sound := AsanNodesMmLib.page_aligned_sound SEGS A RES_len.
Let refuse_cont := AsanNodesMmLib.refuse_cont SEGS VSEGS A nx0 LIMIT SINV argH FS0 RES_len SINV_frame.
Let refuse_ok := AsanNodesMmLib.refuse_ok SEGS A LIMIT SINV argH FS0 RES_len SINV_frame.
Let region_free_of_apart := AsanNodesMmLib.region_free_of_apart SEGS A nx0 LIMIT SINV argH FS0 RES_len RES_hull HULL_ok.
Let regs_ok_regupd_same := AsanNodesMmLib.regs_ok_regupd_same SEGS A RES_len.
Let reserved_free_above := AsanNodesMmLib.reserved_free_above SEGS A LIMIT SINV argH FS0 RES_len RES_hull.
Let safe_range_apart := AsanNodesMmLib.safe_range_apart SEGS A RES_len HULL_ok.
Let seps_map_disjoint := AsanNodesMmLib.seps_map_disjoint SEGS A RES_len.
Let shadow_facts_new_ok := AsanNodesMmLib.shadow_facts_new_ok SEGS A LIMIT SINV argH FS0 RES_len HULL_ok SHADOW_ok.
Let slice_args := AsanNodesMmLib.slice_args SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let slice_hyps := AsanNodesMmLib.slice_hyps SEGS A LIMIT SINV argH FS0.
Let split_flat_estart := AsanNodesMmLib.split_flat_estart SEGS A RES_len HULL_ok.
Let vis_add_inv := AsanNodesMmLib.vis_add_inv A LIMIT.
Let vis_add_slice_ok := AsanNodesMmLib.vis_add_slice_ok SEGS A LIMIT SINV argH FS0 SEGS_in_hull RES_len HULL_ok SHADOW_ok argH_high argH_high2.
Let vis_grant_out := AsanNodesMmLib.vis_grant_out SEGS A RES_len.
Let page_base_aligned := AsanNodesMmLib.page_base_aligned SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_MR_out := AsanNodesMmLib.sl_MR_out SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_bounds := AsanNodesMmLib.sl_bounds SEGS A LIMIT SINV argH FS0.
Let sl_eager := AsanNodesMmLib.sl_eager SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_in_maps := AsanNodesMmLib.sl_in_maps SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_lazy_in := AsanNodesMmLib.sl_lazy_in SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_lazy_out := AsanNodesMmLib.sl_lazy_out SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_lohi := AsanNodesMmLib.sl_lohi SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_noacc_in := AsanNodesMmLib.sl_noacc_in SEGS A LIMIT SINV argH FS0 RES_len.
Let sl_noacc_out := AsanNodesMmLib.sl_noacc_out SEGS A LIMIT SINV argH FS0 RES_len.
Let sl_vis_in_E := AsanNodesMmLib.sl_vis_in_E SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_vis_in_F := AsanNodesMmLib.sl_vis_in_F SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_vis_in_G := AsanNodesMmLib.sl_vis_in_G SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_vis_out := AsanNodesMmLib.sl_vis_out SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let sl_wf' := AsanNodesMmLib.sl_wf' SEGS A LIMIT SINV argH FS0 RES_len HULL_ok.
Let slice_cs1_ok := AsanNodesMmLib.slice_cs1_ok SEGS A LIMIT SINV argH FS0 RES_len HULL_ok SHADOW_ok argH_high2 SINV_frame.


Lemma mmap_null_sound1 : forall cs kd (eager visible : bool) cs' E R FULL model TB,
  CSOK E cs R FULL model -> is_ecall_at SEGS cs = true ->
  reg_lit cs 17 = Some 222 -> reg_lit cs 10 = Some 0 ->
  reg_lit cs 12 = Some (if kind_none kd then 0 else 3) ->
  reg_lit cs 13 = Some (if kind_lazy kd then 16418 else 34) ->
  reg_lit cs 14 = Some (two64 - 1) -> reg_lit cs 15 = Some 0 ->
  (kind_none kd || kind_lazy kd = negb eager)%bool -> is_tok_kind kd = false ->
  visible = negb (kind_none kd) ->
  mmap_null A nx0 LIMIT cs kd eager visible = Some cs' ->
  (forall E' R' FULL' model', env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc cs') FULL' model') TB) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) TB.
Proof.
  intros cs kd eager visible cs' E R FULL model TB HC Hec H17 H10 H12 H13 H14 H15 Hkind Hkfog Hvisible Hn HK.
  destruct (AsanNodesMmLib.is_ecall_at_sound_r SEGS VSEGS VSEGS_nx cs Hec) as (w & Hf & He & Hp0 & Hp4).
  pose proof Hn as Hn0.
  unfold mmap_null in Hn. rewrite kn_grant_filterM_eq in Hn.
  destruct (mmap_len cs) as [[[ne nlo] nhi]|] eqn:HML; [|discriminate].
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
  apply andb_prop in Hcond as [Hcond Hnoh].
  apply andb_prop in Hcond as [Hcond Hbud]. apply andb_prop in Hcond as [Hcond Hgap].
  apply andb_prop in Hcond as [Hfresh Hnev].
  destruct (reg_lit_sound' E cs R FULL model 17 222 HC ltac:(lia) H17) as [R17 _].
  destruct (reg_lit_sound' E cs R FULL model 10 0 HC ltac:(lia) H10) as [R10 _].
  destruct (reg_lit_sound' E cs R FULL model 12 _ HC ltac:(lia) H12) as [R12 _].
  destruct (reg_lit_sound' E cs R FULL model 13 _ HC ltac:(lia) H13) as [R13 _].
  destruct (reg_lit_sound' E cs R FULL model 14 _ HC ltac:(lia) H14) as [R14 _].
  destruct (reg_lit_sound' E cs R FULL model 15 0 HC ltac:(lia) H15) as [R15 _].
  rewrite <- bv5_17 in R17. rewrite <- bv5_10 in R10. rewrite <- bv5_12 in R12. rewrite <- bv5_13 in R13.
  rewrite <- bv5_14 in R14. rewrite <- bv5_15 in R15. rewrite (Z_to_bv64_m1 _ eq_refl) in R14.
  destruct (mmap_len_sound E cs R FULL model ne nlo nhi HC HML) as (R11 & Hlen & Hne & Hnlo & HnZ & HnZal & HneE).
  change (Z_to_bv 5 11) with (Z_to_bv 5 (Z.of_nat 11)) in R11. rewrite <- bv5_11 in R11.
  set (len := bv_unsigned (edenot E (reg cs 11))) in *. set (nZ := page_round_up_Z len) in *.
  set (n := Z_to_bv 64 nZ).
  destruct (gap_ok_sound E cs R FULL model nhi nZ HC Hgap ltac:(lia) ltac:(exact HnZal)) as (a0 & Ha0). rewrite <- R10 in Ha0.
  pose proof (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) as Hhalt.
  pose proof (proj2 (proj2 (proj2 (co_wf _ _ _ _ _ _ _ _ _ _ _ HC)))) as Hisp.
  assert (CONT : forall (a : word) model' FULL',
            grant_ok_na (getr R 10) model a nZ = true ->
            grant_post kd a n model model' -> grant_mem kd a n FULL FULL' -> m_fs model' = m_fs model ->
            srealizes (SEGS ++ VSEGS) (mkCfg (mkst (regupd R 10 a) (v_addi (Z_to_bv 64 (pc cs)) 4) FULL' (seg_rom (SEGS ++ VSEGS))) model') TB).
  { intros a model' FULL' Hg GPo GM Hfs. rewrite R10 in Hg.
    destruct (mmap_null_cs1 cs kd eager ne nlo nhi E R FULL model a model' FULL' HC HML Hfresh Hnev
                ltac:(intros ->; cbn in Hbud; unfold budget_ok in Hbud; apply Z.leb_le in Hbud; exact Hbud)
                Hkind Hkfog Hnoh Hg GPo GM) as (HC1 & Hbase & HneE' & Un & Hag0 & NEW).
    fold len nZ n in HC1, HneE', Un, NEW.
    rewrite (v_addi_pc (pc cs) Hp0 Hp4). rewrite bv5_10.
    set (E' := ext1 E (nxt cs) (Z_to_bv 64 (bv_unsigned a / 4096))) in *.
    assert (Hpc : pc cs' = pc cs + 4).
    { destruct visible; [|clear - Hn; apply some_inj12 in Hn; subst cs'; reflexivity].
      destruct (vis_add_inv _ _ _ _ _ Hn) as (nhi2 & _ & ->). reflexivity. }
    specialize (HK E' (regupd R (Z_to_bv 5 (Z.of_nat 10)) a) FULL' model' (conj Hag0 (ext1_agree'' E (nxt cs) (Z_to_bv 64 (bv_unsigned a / 4096))))).
    unfold cfg_of in HK. rewrite Hpc in HK. apply HK; [|exact Hfs].
    destruct visible.
    -
      assert (Hrw : kind_none kd = false) by (destruct kd; cbn in Hvisible |- *; congruence).
      pose proof (u64_range a) as Ra.
      destruct (grant_ok_na_unpack _ _ _ _ Hg) as (_ & _ & Hceil & _). pose proof (alloc_top_lt_2_64 (m_vmmaps model)) as ATL.
      eapply (grant_vis_add E' (null_cs1 cs kd eager ne nlo nhi) cs' _ ne _ FULL' model' a n nZ HC1 Hn).
      + unfold null_cs1, add_entry. cbn [kn a_ss mk_ss s_know]. apply kimg_in_hull_app; [|apply kimg_clip_in_hull'].
        apply kimg_in_hull_pure. apply (proj2 (Forall_app _ _ _)); split; [apply grant_facts_pure | apply kdisj_new_pure].
      + exact Hbase.
      + exact HneE'.
      + exact Un.
      + lia.
      + lia.
      + intros x Hx. destruct (NEW x Hx) as (N1 & N2 & N3 & _). rewrite (gp_noacc _ _ _ _ _ GPo), Hrw. auto.
      + intros x Hx. rewrite (proj2 GM x) by (rewrite Un; exact Hx). rewrite Hrw. reflexivity.
    - clear - Hn HC1. apply some_inj12 in Hn. subst cs'. exact HC1. }
  unfold cfg_of.
  destruct kd; cbn [kind_none kind_lazy negb orb] in *; [| | | | discriminate Hkfog | discriminate Hkfog].
  -
    destruct eager; [|discriminate].
    eapply (srz_mmap_rw1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w len (Z_to_bv 64 34) TB Hf He Hhalt Hisp R17 R11 Hlen R12 R13 mmap_flags_core_22 R14 R15
              ltac:(rewrite R10; apply mma_declined_null)).
    + exists a0. exact Ha0.
    + unfold mmap_noreserve_backed_ok. rewrite mmap_noreserve_b_22.
      apply Z.leb_le. cbn in Hbud. eapply Z.le_trans; [|eapply (budget_slack E cs R FULL model nhi HC Hbud)]. fold nZ. lia.
    + intros a Hg _. rewrite (with_mmap_backing_plain _ _ _ _ mmap_noreserve_b_22). apply (CONT a); [exact Hg | | | reflexivity].
      * constructor; reflexivity.
      * split; [intros x Hx; apply zfill_out; exact Hx | intros x Hx; apply zfill_in; exact Hx].
  -
    destruct eager; [discriminate|].
    eapply (srz_mmap_rw1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w len (Z_to_bv 64 16418) TB Hf He Hhalt Hisp R17 R11 Hlen R12 R13 mmap_flags_core_4022 R14 R15
              ltac:(rewrite R10; apply mma_declined_null)).
    + exists a0. exact Ha0.
    + unfold mmap_noreserve_backed_ok. rewrite mmap_noreserve_b_4022. reflexivity.
    + intros a Hg _. rewrite (with_mmap_backing_lazy _ _ _ _ mmap_noreserve_b_4022). apply (CONT a); [exact Hg | | | reflexivity].
      * destruct (grant_ok_na_unpack _ _ _ _ Hg) as (Hal & Hpos & Hceil & _). pose proof (alloc_top_lt_2_64 (m_vmmaps model)) as ATL.
        unfold page_size in Hal.
        constructor; try reflexivity.
        unfold vm_add_lazy. rewrite m_vm_lazy_with_vm_backing. rewrite lazy_interior_fresh; [reflexivity | exact Hal | | |]; subst n; rewrite u64_lit by lia; [exact HnZal | lia | lia].
      * split; [intros x Hx; apply zfill_out; exact Hx | intros x Hx; apply zfill_in; exact Hx].
  -
    destruct eager; [discriminate|].
    eapply (srz_mmap_none1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w len (Z_to_bv 64 34) TB Hf He Hhalt Hisp R17 R11 Hlen R12 R13 mmap_flags_core_22 R14 R15
              ltac:(rewrite R10; apply mma_declined_null)).
    + exists a0. exact Ha0.
    + intros a Hg. rewrite (with_mmap_backing_plain _ _ _ _ mmap_noreserve_b_22). apply (CONT a); [exact Hg | | | reflexivity].
      * constructor; reflexivity.
      * split; [intros x Hx; apply unfill_out; exact Hx | intros x Hx; apply unfill_in; exact Hx].
  -
    destruct eager; [discriminate|].
    eapply (srz_mmap_none1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w len (Z_to_bv 64 16418) TB Hf He Hhalt Hisp R17 R11 Hlen R12 R13 mmap_flags_core_4022 R14 R15
              ltac:(rewrite R10; apply mma_declined_null)).
    + exists a0. exact Ha0.
    + intros a Hg. rewrite (with_mmap_backing_lazy _ _ _ _ mmap_noreserve_b_4022). apply (CONT a); [exact Hg | | | reflexivity].
      * destruct (grant_ok_na_unpack _ _ _ _ Hg) as (Hal & Hpos & Hceil & _). pose proof (alloc_top_lt_2_64 (m_vmmaps model)) as ATL.
        unfold page_size in Hal.
        constructor; try reflexivity.
        unfold vm_add_lazy. rewrite m_vm_lazy_with_vm_backing. rewrite lazy_interior_fresh; [reflexivity | exact Hal | | |]; subst n; rewrite u64_lit by lia; [exact HnZal | lia | lia].
      * split; [intros x Hx; apply unfill_out; exact Hx | intros x Hx; apply unfill_in; exact Hx].
Qed.

Lemma mmap_fixed_grant_sound1 : forall cs ms0 top b off ne nlo nhi kd (fl : Z) (eager visible : bool) cs' E R FULL model TB,
  CSOK E cs R FULL model -> is_ecall_at SEGS cs = true ->
  reg_lit cs 17 = Some 222 ->
  reg_lit cs 12 = Some (if kind_none kd then 0 else 3) ->
  reg_lit cs 13 = Some fl ->
  (fl = (if kind_lazy kd then 16434 else 50) \/ (kind_lazy kd = true /\ fl = 0x104022)) ->
  reg_lit cs 14 = Some (two64 - 1) -> reg_lit cs 15 = Some 0 ->
  (kind_none kd || kind_lazy kd = negb eager)%bool -> is_tok_kind kd = false ->
  visible = eager ->
  fixed_args A cs top = Some (b, off, ne, nlo, nhi) -> top <= CEIL ->
  (negb eager || budget_ok LIMIT cs nhi)%bool = true ->
  CSOK E (with_maps0 cs ms0) R FULL model ->
  region_free (vm_reserved (m_vmmaps model) ++ vm_maps (m_vmmaps model)) (edenot E (reg cs 10))
              (Z_to_bv 64 (page_round_up_Z (bv_unsigned (edenot E (reg cs 11))))) = true ->
  (forall m, In m ms0 -> is_hole m = true ->
     bv_unsigned (edenot E (reg cs 10)) + page_round_up_Z (bv_unsigned (edenot E (reg cs 11))) <= uE E (am_base m)
     \/ uE E (am_base m) + uE E (am_len m) <= bv_unsigned (edenot E (reg cs 10))) ->
  mmap_fixed_grant A LIMIT cs ms0 b off ne nhi kd eager visible = Some cs' ->
  (forall E' R' FULL' model', env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc cs') FULL' model') TB) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) TB.
Proof.
  intros cs ms0 top b off ne nlo nhi kd fl eager visible cs' E R FULL model TB HC Hec H17 H12 H13 HFL H14 H15 Hkind Hkfog Hvisible HFA Htop Hbud HC0 Hrf Hholes Hn HK.
  destruct (AsanNodesMmLib.is_ecall_at_sound_r SEGS VSEGS VSEGS_nx cs Hec) as (w & Hf & He & Hp0 & Hp4).
  assert (Hbudget : eager = true -> a_eager cs + a_abytes cs + nhi <= LIMIT).
  { intros ->. cbn in Hbud. unfold budget_ok in Hbud. apply Z.leb_le in Hbud. exact Hbud. }
  unfold mmap_fixed_grant in Hn.
  destruct (reg_lit_sound' E cs R FULL model 17 222 HC ltac:(lia) H17) as [R17 _].
  destruct (reg_lit_sound' E cs R FULL model 12 _ HC ltac:(lia) H12) as [R12 _].
  destruct (reg_lit_sound' E cs R FULL model 13 _ HC ltac:(lia) H13) as [R13 _].
  destruct (reg_lit_sound' E cs R FULL model 14 _ HC ltac:(lia) H14) as [R14 _].
  destruct (reg_lit_sound' E cs R FULL model 15 0 HC ltac:(lia) H15) as [R15 _].
  rewrite <- bv5_17 in R17. rewrite <- bv5_12 in R12. rewrite <- bv5_13 in R13.
  rewrite <- bv5_14 in R14. rewrite <- bv5_15 in R15. rewrite (Z_to_bv64_m1 _ eq_refl) in R14.
  destruct (fixed_args_sound E cs R FULL model top b off ne nlo nhi HC HFA) as (Hsp & HML & _).
  destruct (mmap_len_sound E cs R FULL model ne nlo nhi HC HML) as (R11 & Hlen & _).
  change (Z_to_bv 5 11) with (Z_to_bv 5 (Z.of_nat 11)) in R11. rewrite <- bv5_11 in R11.
  set (len := bv_unsigned (edenot E (reg cs 11))) in *. set (nZ := page_round_up_Z len) in *.
  set (n := Z_to_bv 64 nZ) in *. set (addr := edenot E (reg cs 10)) in *.
  pose proof (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) as Hhalt.
  pose proof (proj2 (proj2 (proj2 (co_wf _ _ _ _ _ _ _ _ _ _ _ HC)))) as Hisp.
  destruct (fixed_pre cs top b off ne nlo nhi E R FULL model HC HFA Htop)
    as (HneE & Un & Hest & Hal & Hpos & Himg & HtopA & R10 & HnZal & HnZ).
  fold len nZ n addr in HneE, Un, Hest, Hal, Hpos, Himg, HtopA, R10, HnZal, HnZ.
  assert (HaK : bv_unsigned addr + nZ <= CEIL) by lia.
  rewrite <- bv5_10 in R10.
  assert (Hce : bv_unsigned addr + page_round_up_Z len <= alloc_ceiling) by (rewrite CEIL_eq; fold nZ; lia).
  assert (CONT : forall model' FULL',
            grant_post kd addr n model model' -> grant_mem kd addr n FULL FULL' -> m_fs model' = m_fs model ->
            srealizes (SEGS ++ VSEGS) (mkCfg (mkst (regupd R 10 addr) (v_addi (Z_to_bv 64 (pc cs)) 4) FULL' (seg_rom (SEGS ++ VSEGS))) model') TB).
  { intros model' FULL' GPo GM Hfs.
    destruct (mmap_fixed_grant_cs1 cs ms0 kd eager top b off ne nlo nhi E R FULL model model' FULL' HC HFA Htop HC0 Hrf Hholes Hbudget Hkind Hkfog GPo GM) as (HC1 & NEW).
    fold len nZ n addr in HC1, NEW.
    rewrite (v_addi_pc (pc cs) Hp0 Hp4). rewrite bv5_10.
    assert (Hpc : pc cs' = pc cs + 4).
    { destruct visible; [|clear - Hn; apply some_inj12 in Hn; subst cs'; reflexivity].
      destruct (vis_add_inv _ _ _ _ _ Hn) as (nhi2 & _ & ->). reflexivity. }
    specialize (HK E (regupd R (Z_to_bv 5 (Z.of_nat 10)) addr) FULL' model' (conj (env_agree_refl' _ _) (env_agree_refl' _ _))).
    unfold cfg_of in HK. rewrite Hpc in HK. apply HK; [|exact Hfs].
    destruct visible.
    -
      subst eager. assert (Hrw : kind_none kd = false) by (destruct kd; cbn in Hkind |- *; congruence).
      pose proof (u64_range addr) as Ra.
      eapply (vis_add_sound'); [exact Hn | exact HC1 |].
      destruct (vis_add_inv _ _ _ _ _ Hn) as (nhi2 & _ & Ecs2).
      apply Forall_app. split.
      +
        assert (Hfl : flat E (SA b off) (elenZ E ne)) by (unfold flat, elenZ; rewrite Hest, HneE, Un; unfold CEIL in HaK; lia).
        assert (BYTE : forall x : word, bv_unsigned addr <= bv_unsigned x < bv_unsigned addr + nZ ->
                  MR E cs' model' FULL' x = Some (Z_to_bv 8 0)).
        { intros x Hx. destruct (NEW x Hx) as (N1 & N2 & N3).
          unfold Mr, mrestrict, hid. rewrite N3. cbn [orb]. unfold vis. rewrite N1. rewrite (gp_noacc _ _ _ _ _ GPo), Hrw, N2. cbn [negb andb].
          assert (Hallow : in_allow A E cs' (bv_unsigned x) = true).
          { unfold in_allow, in_vis. rewrite Ecs2. cbn [a_vis existsb fst snd with_maps0]. unfold uE. fold addr. rewrite HneE, Un.
            rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
          rewrite Hallow, !orb_true_r. cbn [negb]. rewrite (proj2 GM x) by (rewrite Un; exact Hx). rewrite Hrw. reflexivity. }
        constructor; [|constructor; [|constructor]]; cbn [kentry_ok]; split; try exact Hfl; unfold elenZ; rewrite Hest, HneE, Un.
        * intros d w' Hd Hdw. destruct w' as [|w'']; [reflexivity|].
          apply store_ok_of_all; [rewrite u64_lit by (unfold CEIL in HaK; lia); unfold CEIL in HaK; lia|].
          intros x Hx. rewrite u64_lit in Hx by (unfold CEIL in HaK; lia). unfold wview. rewrite (BYTE x) by lia. discriminate.
        * intros i Hi. apply BYTE. rewrite u64_lit by (unfold CEIL in HaK; lia). lia.
      +
        pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC1) as HK1. unfold Mr in HK1 |- *.
        eapply know_ok_unhide'; [apply H_off_segments_cs' | | | | exact HK1].
        * unfold fixed_cs1, add_entry. cbn [kn a_ss mk_ss s_know with_maps0]. apply kimg_in_hull_app; [|apply kimg_clip_in_hull'].
          destruct kd; cbn [mkind_eqb]; try (apply kimg_in_hull_pure; apply Forall_nil).
          apply kimg_in_hull_pure. apply Forall_flat_map. apply Forall_forall. intros p _. unfold shadow_facts.
          destruct (shadow_of A (kn cs) (fst p) (snd p)) as [[sb sk] sn].
          match goal with |- Forall _ (if ?c then _ else _) => destruct c; [|apply Forall_nil] end.
          apply Forall_cons; [exact I|]. apply Forall_cons; [exact I|]. apply Forall_nil.
        * intros y Hy. rewrite Ecs2 in Hy. eapply hid_cons_sub. exact Hy.
        * intros y Hy. apply hid_hull'. exact Hy.
    - clear - Hn HC1. apply some_inj12 in Hn. subst cs'. exact HC1. }
  unfold cfg_of.
  destruct kd; cbn [kind_none kind_lazy negb orb] in *; [| | | | discriminate Hkfog | discriminate Hkfog].
  -
    destruct eager; [|discriminate]. destruct HFL as [-> | [X _]]; [|discriminate X].
    eapply (srz_mmap_fixed_rw_free1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w addr len (Z_to_bv 64 50) TB
              Hf He Hhalt R17 R10 Hal Hpos R11 ltac:(lia) Hce Hisp R12 R13 fixed_free_core_32 R14 R15 Hrf).
    + unfold mmap_noreserve_backed_ok. rewrite mmap_noreserve_b_32. apply Z.leb_le. cbn in Hbud.
      eapply Z.le_trans; [|eapply (budget_slack E cs R FULL model nhi HC Hbud)]. fold nZ. lia.
    + rewrite with_mmap_backing_plain by apply mmap_noreserve_b_32.
      apply CONT; [constructor; reflexivity | | reflexivity].
      split; [intros x Hx; apply zfill_out; exact Hx | intros x Hx; apply zfill_in; exact Hx].
  -
    destruct eager; [discriminate|].
    assert (LAZY : forall flw : word, getr R 13 = flw -> fixed_free_core flw -> mmap_noreserve_b flw = true ->
                     srealizes (SEGS ++ VSEGS) (mkCfg (mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS))) model) TB).
    { intros flw R13w Hcw Hnrw.
      eapply (srz_mmap_fixed_rw_free1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w addr len flw TB
                Hf He Hhalt R17 R10 Hal Hpos R11 ltac:(lia) Hce Hisp R12 R13w Hcw R14 R15 Hrf).
      + unfold mmap_noreserve_backed_ok. rewrite Hnrw. reflexivity.
      + rewrite with_mmap_backing_lazy by exact Hnrw.
        fold nZ. fold n. apply CONT; [| | reflexivity].
        * constructor; try reflexivity.
          unfold vm_add_lazy. rewrite m_vm_lazy_with_vm_backing.
          rewrite lazy_interior_fresh; [reflexivity | exact Hal | rewrite Un; exact HnZal | rewrite Un; lia | rewrite Un; unfold CEIL in HaK; lia].
        * split; [intros x Hx; apply zfill_out; exact Hx | intros x Hx; apply zfill_in; exact Hx]. }
    destruct HFL as [-> | [_ ->]].
    + exact (LAZY _ R13 fixed_free_core_4032 mmap_noreserve_b_4032).
    + exact (LAZY _ R13 fixed_free_core_104022 mmap_noreserve_b_104022).
  -
    destruct eager; [discriminate|]. destruct HFL as [-> | [X _]]; [|discriminate X].
    eapply (srz_mmap_fixed_none_free1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w addr len (Z_to_bv 64 50) TB
              Hf He Hhalt R17 R10 Hal Hpos R11 ltac:(lia) Hce Hisp R12 R13 fixed_free_core_32 R14 R15 Hrf).
    rewrite with_mmap_backing_plain by apply mmap_noreserve_b_32.
      apply CONT; [constructor; reflexivity | | reflexivity].
      split; [intros x Hx; apply unfill_out; exact Hx | intros x Hx; apply unfill_in; exact Hx].
  -
    destruct eager; [discriminate|].
    assert (LAZY : forall flw : word, getr R 13 = flw -> fixed_free_core flw -> mmap_noreserve_b flw = true ->
                     srealizes (SEGS ++ VSEGS) (mkCfg (mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS))) model) TB).
    { intros flw R13w Hcw Hnrw.
      eapply (srz_mmap_fixed_none_free1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w addr len flw TB
                Hf He Hhalt R17 R10 Hal Hpos R11 ltac:(lia) Hce Hisp R12 R13w Hcw R14 R15 Hrf).
      rewrite with_mmap_backing_lazy by exact Hnrw.
      fold nZ. fold n. apply CONT; [| | reflexivity].
      * constructor; try reflexivity.
        unfold vm_add_lazy. rewrite m_vm_lazy_with_vm_backing.
        rewrite lazy_interior_fresh; [reflexivity | exact Hal | rewrite Un; exact HnZal | rewrite Un; lia | rewrite Un; unfold CEIL in HaK; lia].
      * split; [intros x Hx; apply unfill_out; exact Hx | intros x Hx; apply unfill_in; exact Hx]. }
    destruct HFL as [-> | [_ ->]].
    + exact (LAZY _ R13 fixed_free_core_4032 mmap_noreserve_b_4032).
    + exact (LAZY _ R13 fixed_free_core_104022 mmap_noreserve_b_104022).
Qed.

Lemma mmap_fixed_free_sound1 : forall cs kd (fl : Z) (eager visible : bool) cs' E R FULL model TB,
  CSOK E cs R FULL model -> is_ecall_at SEGS cs = true ->
  reg_lit cs 17 = Some 222 ->
  reg_lit cs 12 = Some (if kind_none kd then 0 else 3) ->
  reg_lit cs 13 = Some fl ->
  (fl = (if kind_lazy kd then 16434 else 50) \/ (kind_lazy kd = true /\ fl = 0x104022)) ->
  reg_lit cs 14 = Some (two64 - 1) -> reg_lit cs 15 = Some 0 ->
  (kind_none kd || kind_lazy kd = negb eager)%bool -> is_tok_kind kd = false ->
  visible = eager ->
  mmap_fixed_free A LIMIT cs kd eager visible = Some cs' ->
  (forall E' R' FULL' model', env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc cs') FULL' model') TB) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) TB.
Proof.
  intros cs kd fl eager visible cs' E R FULL model TB HC Hec H17 H12 H13 Hfl H14 H15 Hkind Hkfog Hvisible Hn HK.
  unfold mmap_fixed_free in Hn.
  destruct (fixed_args A cs (Z.min CEIL (a_ylo cs))) as [[[[[b off] ne] nlo] nhi]|] eqn:HFA.
  -
    match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
    apply andb_prop in Hcond as [Hcond Hav]. apply andb_prop in Hcond as [Hcond Hnev].
    apply andb_prop in Hcond as [Hcond Hbud]. apply andb_prop in Hcond as [Hnf Hall].
    destruct (mmap_fixed_old_facts cs b off ne nlo nhi E R FULL model HC HFA Hnf Hall) as (HC0 & Hrf & Hholes).
    eapply (mmap_fixed_grant_sound1 cs (a_maps cs) (Z.min CEIL (a_ylo cs)) b off ne nlo nhi kd fl eager visible cs' E R FULL model TB
              HC Hec H17 H12 H13 Hfl H14 H15 Hkind Hkfog Hvisible HFA (Z.le_min_l _ _) Hbud
              HC0 Hrf Hholes Hn HK).
  - (* the hole branch: fixed_args has two tops, Z.min CEIL (a_ylo cs) above and CEIL here *)
    destruct (fixed_args A cs CEIL) as [[[[[b off] ne] nlo] nhi]|] eqn:HFA2; [|discriminate].
    destruct (find_hole (kn cs) (a_maps cs) (reg cs 10) ne) as [h|] eqn:Hfh; [|discriminate].
    match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
    apply andb_prop in Hcond as [Hcond Hav]. apply andb_prop in Hcond as [Hcond Hnev].
    apply andb_prop in Hcond as [Hap Hbud].
    destruct (mmap_fixed_hole_facts cs b off ne nlo nhi h E R FULL model HC HFA2 Hfh Hap) as (HC0 & Hrf & Hholes).
    eapply (mmap_fixed_grant_sound1 cs (unhole (a_maps cs) h) CEIL b off ne nlo nhi kd fl eager visible cs' E R FULL model TB
              HC Hec H17 H12 H13 Hfl H14 H15 Hkind Hkfog Hvisible HFA2 (Z.le_refl _) Hbud
              HC0 Hrf Hholes Hn HK).
Qed.



Lemma node_mprotect_sound1 : forall cs cs' E R FULL model TB,
  CSOK E cs R FULL model -> is_ecall_at SEGS cs = true ->
  node_mprotect A LIMIT cs = Some cs' ->
  (forall E' R' FULL' model', env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' cs' R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc cs') FULL' model') TB) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) TB.
Proof.
  intros cs cs' E R FULL model TB HC Hec Hn HK.
  destruct (AsanNodesMmLib.is_ecall_at_sound_r SEGS VSEGS VSEGS_nx cs Hec) as (w & Hf & He & Hp0 & Hp4).
  rewrite node_mprotect_eq in Hn. unfold node_mprotect_ref in Hn.
  destruct (reg_lit cs 17) as [z17|] eqn:H17; [|discriminate].
  destruct (reg_lit cs 12) as [z12|] eqn:H12.
  2: { repeat match type of Hn with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  destruct (fixed_args A cs TOPMAX) as [[[[[b off] ne] nlo] nhi]|] eqn:HFA.
  2: { repeat match type of Hn with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  assert (Hz : z17 = 226 /\ z12 = 3).
  { repeat match type of Hn with context [match ?x with _ => _ end] => destruct x; try discriminate end; auto. }
  destruct Hz as [-> ->].
  destruct (find_containing (kn cs) (a_maps cs) [KNONE; KNONELAZY] b off ne) as [m|] eqn:Hfind; [|discriminate].
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hcond; [|discriminate] end.
  apply andb_prop in Hcond as [Hcond _]. apply andb_prop in Hcond as [Hbud _].
  unfold budget_ok in Hbud. apply Z.leb_le in Hbud.
  destruct (reg_lit_sound' E cs R FULL model 17 226 HC ltac:(lia) H17) as [R17 _].
  destruct (reg_lit_sound' E cs R FULL model 12 3 HC ltac:(lia) H12) as [R12 _].
  rewrite <- bv5_17 in R17. rewrite <- bv5_12 in R12.
  destruct (slice_args E cs R FULL model b off ne nlo nhi _ m HC HFA Hfind)
    as (Hm & [Hkind Hnf] & R10 & R11 & Hlen & Hne & Un & HnZpos & HnZ & HnZal & Hal & Hpos & Himg & Hest & Hin1 & Hin2 & HmC & Hmc & Hrfres & Hov).
  rewrite <- bv5_10 in R10. rewrite <- bv5_11 in R11.
  set (len := bv_unsigned (edenot E (reg cs 11))) in *. set (nZ := page_round_up_Z len) in *.
  set (n := Z_to_bv 64 nZ) in *. set (addr := edenot E (reg cs 10)) in *.
  pose proof (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) as Hhalt. pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ HC) as Hwf.
  pose proof (proj2 (proj2 (proj2 Hwf))) as Hisp.
  pose proof (u64_range addr) as Ra.
  pose proof (co_sp0 _ _ _ _ _ _ _ _ _ _ _ HC) as SP0. unfold CEIL, TOPMAX in SP0.
  assert (Hkind' : am_kind m = KNONE \/ am_kind m = KNONELAZY) by (cbn in Hkind; destruct Hkind as [<-|[<-|[]]]; auto).
  assert (Hna : map_contains (vm_noaccess (m_vmmaps model)) addr n = true).
  { pose proof (proj1 (Forall_forall _ _) (co_none _ _ _ _ _ _ _ _ _ _ _ HC) m Hm Hkind') as X.
    eapply map_contains_intro; [exact X | exact Hin1 | rewrite Un; exact Hin2]. }
  unfold cfg_of.
  eapply (srz_mprotect1 (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w addr len TB Hf He Hhalt R17 R10 Hal R11 ltac:(lia)).
  - unfold two_pow_64. fold nZ. lia.
  - exact R12.
  - (* the vDSO gate, from co_vdso *)
    cbv zeta. apply AsanTraceLemmasAndStartupSteps.RefNodes.region_free_intro. intros a' sz Hin.
    exact (AsanTraceLemmasAndStartupSteps.RefNodes.region_free_In _ _ _ a' sz Hrfres (co_vdso _ _ _ _ _ _ _ _ _ _ _ HC
      (a', sz) Hin)).
  - exact Hna.
  - exact Hmc.
  - apply mprotect_budget_ok_intro_gen; [exact Hwf|]. pose proof (budget_slack E cs R FULL model nhi HC ltac:(unfold budget_ok; apply Z.leb_le; exact Hbud)). fold nZ n. lia.
  - fold nZ. fold n.
    set (model' := mprotect_model addr n model). set (FULL' := zfill addr n FULL).
    assert (SPo : slice_post SlM addr n model model') by (constructor; reflexivity).
    assert (SM : slice_mem SlM addr n FULL FULL').
    { split; [intros x Hx; apply zfill_out; exact Hx | intros x Hx; apply zfill_in; exact Hx]. }
    assert (SH : slice_hyps E cs R FULL model SlM m addr n nZ model' FULL').
    { constructor; try assumption; intros HH; [discriminate HH|]. intros Hk. rewrite Hk in Hkind'. destruct Hkind'; discriminate. }
    rewrite (v_addi_pc (pc cs) Hp0 Hp4).
    destruct (vis_add_inv _ _ _ _ _ Hn) as (nhi2 & _ & Ecs').
    assert (Hpc : pc cs' = pc cs + 4) by (rewrite Ecs'; reflexivity).
    specialize (HK E (regupd R (Z_to_bv 5 (Z.of_nat 10)) (Z_to_bv 64 0)) FULL' model' (conj (env_agree_refl' _ _) (env_agree_refl' _ _))).
    unfold cfg_of in HK. rewrite Hpc, <- bv5_10 in HK. apply HK; [|reflexivity]. clear HK.
    assert (Hregs' : regs_ok E (sr_upd (s_regs (a_ss cs)) 10 (ELit 0)) (regupd R (Z_to_bv 5 (Z.of_nat 10)) (Z_to_bv 64 0))).
    { apply regs_ok_set_n'; [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ HC) | lia | reflexivity]. }
    assert (MROUT := fun x => sl_MR_out E cs R FULL model SlM m addr n nZ model' FULL' SH cs x eq_refl).
    assert (MROUT' : forall x : word, bv_unsigned x < estart E (SA b off) \/ estart E (SA b off) + elenZ E ne <= bv_unsigned x ->
                      MR E cs model' FULL' x = MR E cs model FULL x).
    { intros x Hx. apply MROUT. rewrite Hest in Hx. unfold elenZ in Hx. rewrite Hne, Un in Hx. exact Hx. }
    assert (Hk' : know_ok SEGS E (MR E cs model' FULL') (kimg_clip A (kn_unfill (kn cs) b off ne))).
    { eapply kn_unfill_clip_ok; [exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | rewrite Hest; unfold elenZ; rewrite Hne, Un; exact Himg | exact MROUT']. }
    pose proof (slice_cs1_ok E cs R FULL model SlM m addr n nZ model' FULL' SH _ _ _ (pc cs + 4) (s_next (a_ss cs)) nhi Hregs' Hk' HnZ ltac:(intros _; exact Hbud)) as HC1.
    cbn [sl_charge] in HC1.
    eapply (vis_add_slice_ok E _ cs' (reg cs 10) b off ne _ FULL' model' (bv_unsigned addr) nZ HC1).
    + exact Hn.
    + cbn [kn a_ss s_know mk_ss]. apply kimg_clip_in_hull'.
    + reflexivity.
    + exact Hest.
    + unfold elenZ. rewrite Hne. exact Un.
    + lia.
    + lia.
    + unfold TOPMAX; lia.
    + intros x Hx. rewrite (sp_maps _ _ _ _ _ SPo).
      split; [exact (sl_in_maps E cs R FULL model SlM m addr n nZ model' FULL' SH x Hx) |].
      split; [exact (sl_noacc_in E cs R FULL model SlM m addr n nZ model' FULL' SH x Hx) |].
      split; [destruct (argH E x) eqn:Ea; [pose proof (argH_high2 _ _ _ (co_sinv _ _ _ _ _ _ _ _ _ _ _ HC) Ea); lia | reflexivity]|].
      rewrite (proj2 SM x) by (rewrite Un; exact Hx). reflexivity.
Qed.



Lemma mmap_gate_sound : forall cs prot flags isnull,
  mmap_gate cs = Some (prot, flags, isnull) ->
  reg_lit cs 17 = Some 222 /\ reg_lit cs 12 = Some prot /\ reg_lit cs 13 = Some flags
  /\ reg_lit cs 14 = Some (two64 - 1) /\ reg_lit cs 15 = Some 0
  /\ (isnull = true -> reg_lit cs 10 = Some 0).
Proof.
  intros cs prot flags isnull Hg. unfold mmap_gate in Hg.
  destruct (reg_lit cs 17) as [z17|] eqn:H17; [|discriminate].
  destruct (reg_lit cs 12) as [p|] eqn:H12.
  2: { repeat match type of Hg with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  destruct (reg_lit cs 13) as [f|] eqn:H13.
  2: { repeat match type of Hg with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  destruct (reg_lit cs 14) as [m1|] eqn:H14.
  2: { repeat match type of Hg with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  destruct (reg_lit cs 15) as [z15|] eqn:H15.
  2: { repeat match type of Hg with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  assert (Hz : z17 = 222 /\ z15 = 0).
  { repeat match type of Hg with context [match ?x with _ => _ end] => destruct x; try discriminate end; auto. }
  destruct Hz as [-> ->]. cbn iota in Hg.
  match type of Hg with (if negb ?c then None else _) = _ => destruct c eqn:Hm1; [|discriminate] end. cbn [negb] in Hg.
  apply Z.eqb_eq in Hm1. subst m1. injection Hg as <- <- <-.
  repeat split; try reflexivity.
  destruct (reg_lit cs 10) as [[|p10|p10]|]; intros H; try discriminate H. reflexivity.
Qed.

(* [H] is a chain of tests on the protection and the flags that ends in Some; the goal lists the pairs that pass, each
   with its own call.  Splits the tests in [H] and proves the listed case that is left. *)
Local Ltac flag_arm H :=
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end;
  repeat first
    [ solve [split; [reflexivity | split; [reflexivity | exact H]]]
    | left; solve [split; [reflexivity | split; [reflexivity | exact H]]]
    | right ].

Theorem node_mmap2_sound : mm2_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 (node_mmap2 A nx0 LIMIT).
Proof.
  intros cs csa csb E R FULL model TB HC Hec Hn HKB.
  unfold node_mmap2 in Hn.
  destruct (mmap_gate cs) as [[[prot flags] isnull]|] eqn:Hg; [|discriminate].
  destruct (mmap_gate_sound cs prot flags isnull Hg) as (H17 & H12 & H13 & H14 & H15 & H10).
  match type of Hn with (match ?g with Some csG => _ | None => None end) = _ => destruct g as [csG|] eqn:HG; [|discriminate] end.
  injection Hn as <- <-.
  destruct isnull.
  - specialize (H10 eq_refl).
    assert (ARMS : (prot = 3 /\ flags = 34 /\ mmap_null A nx0 LIMIT cs KRW true true = Some csG)
                   \/ (prot = 3 /\ flags = 16418 /\ mmap_null A nx0 LIMIT cs KRWLAZY false true = Some csG)
                   \/ (prot = 0 /\ flags = 34 /\ mmap_null A nx0 LIMIT cs KNONE false false = Some csG)
                   \/ (prot = 0 /\ flags = 16418 /\ mmap_null A nx0 LIMIT cs KNONELAZY false false = Some csG)).
    { flag_arm HG. }
    destruct ARMS as [(-> & -> & Hm)|[(-> & -> & Hm)|[(-> & -> & Hm)|(-> & -> & Hm)]]].
    + eapply (mmap_null_sound1 cs KRW true true); eauto; reflexivity.
    + eapply (mmap_null_sound1 cs KRWLAZY false true); eauto; reflexivity.
    + eapply (mmap_null_sound1 cs KNONE false false); eauto; reflexivity.
    + eapply (mmap_null_sound1 cs KNONELAZY false false); eauto; reflexivity.
  - assert (ARMS : (prot = 3 /\ flags = 16434 /\ mmap_fixed_free A LIMIT cs KRWLAZY false false = Some csG)
                   \/ (prot = 3 /\ flags = 50 /\ mmap_fixed_free A LIMIT cs KRW true true = Some csG)
                   \/ (prot = 0 /\ flags = 16434 /\ mmap_fixed_free A LIMIT cs KNONELAZY false false = Some csG)
                   \/ (prot = 0 /\ flags = 50 /\ mmap_fixed_free A LIMIT cs KNONE false false = Some csG)
                   \/ (prot = 3 /\ flags = 0x104022 /\ mmap_fixed_free A LIMIT cs KRWLAZY false false = Some csG)
                   \/ (prot = 0 /\ flags = 0x104022 /\ mmap_fixed_free A LIMIT cs KNONELAZY false false = Some csG)).
    { flag_arm HG. }
    destruct ARMS as [(-> & -> & Hm)|[(-> & -> & Hm)|[(-> & -> & Hm)|[(-> & -> & Hm)|[(-> & -> & Hm)|(-> & -> & Hm)]]]]].
    + eapply (mmap_fixed_free_sound1 cs KRWLAZY 16434 false false); eauto; first [reflexivity | left; reflexivity].
    + eapply (mmap_fixed_free_sound1 cs KRW 50 true true); eauto; first [reflexivity | left; reflexivity].
    + eapply (mmap_fixed_free_sound1 cs KNONELAZY 16434 false false); eauto; first [reflexivity | left; reflexivity].
    + eapply (mmap_fixed_free_sound1 cs KNONE 50 false false); eauto; first [reflexivity | left; reflexivity].
    + eapply (mmap_fixed_free_sound1 cs KRWLAZY 0x104022 false false); eauto; first [reflexivity | right; split; reflexivity].
    + eapply (mmap_fixed_free_sound1 cs KNONELAZY 0x104022 false false); eauto; first [reflexivity | right; split; reflexivity].
Qed.

Theorem node_mprotect2_sound : mm2_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 (node_mprotect2 A LIMIT).
Proof.
  intros cs csa csb E R FULL model TB HC Hec Hn HKB.
  unfold node_mprotect2 in Hn.
  destruct (node_mprotect A LIMIT cs) as [csG|] eqn:HG; [|discriminate]. injection Hn as <- <-.
  eapply node_mprotect_sound1; eauto.
Qed.



Definition slarm_of (arm : fixed_in_arm) : slarm := match arm with ArmE => SlE | ArmF => SlF | ArmG => SlG end.

Lemma eu_sub : forall E a b, bv_unsigned (edenot E b) <= bv_unsigned (edenot E a) ->
  bv_unsigned (edenot E (esub a b)) = bv_unsigned (edenot E a) - bv_unsigned (edenot E b).
Proof.
  intros E a b H. unfold esub. rewrite mkAlu_denot, u_sub64. pose proof (u64_range (edenot E a)). pose proof (u64_range (edenot E b)).
  apply Z.mod_small. lia.
Qed.

Lemma eu_add : forall E a b, bv_unsigned (edenot E a) + bv_unsigned (edenot E b) < 2 ^ 64 ->
  bv_unsigned (edenot E (eadd a b)) = bv_unsigned (edenot E a) + bv_unsigned (edenot E b).
Proof.
  intros E a b H. unfold eadd. rewrite mkAlu_denot, u_add64. pose proof (u64_range (edenot E a)). pose proof (u64_range (edenot E b)).
  apply Z.mod_small. lia.
Qed.

Lemma dest_cases_complete : forall E M cs ne m (lne rne : bool),
  know_ok SEGS E M (kn cs) ->
  bv_unsigned (edenot E (am_base m)) <= bv_unsigned (edenot E (reg cs 10)) ->
  bv_unsigned (edenot E (reg cs 10)) + bv_unsigned (edenot E ne) <= bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) ->
  lne = (bv_unsigned (edenot E (am_base m)) <? bv_unsigned (edenot E (reg cs 10))) ->
  rne = (bv_unsigned (edenot E (reg cs 10)) + bv_unsigned (edenot E ne) <? bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m))) ->
  In (lne, rne) (dest_cases cs ne m).
Proof.
  intros E M cs ne m lne rne HK Hin1 Hin2 Hl Hr. unfold dest_cases.
  set (a := reg cs 10) in *. set (mb := am_base m) in *. set (ml := am_len m) in *.
  apply in_flat_map. exists lne. split.
  - destruct (lin_ge0 (kn cs) [(a, -1)] [(mb, 0)]) eqn:H1.
    + pose proof (lin_ge0_sound SEGS E M (kn cs) _ _ HK H1) as X. cbn [xt_den] in X. left. rewrite Hl. symmetry. apply Z.ltb_lt. lia.
    + destruct (expr_eqb a mb || lin_ge0 (kn cs) [(mb, 0)] [(a, 0)])%bool eqn:H2.
      * left. rewrite Hl. symmetry. apply Z.ltb_ge. apply orb_prop in H2 as [H2|H2].
        -- apply expr_eqb_eq in H2. rewrite H2. lia.
        -- pose proof (lin_ge0_sound SEGS E M (kn cs) _ _ HK H2) as X. cbn [xt_den] in X. lia.
      * destruct lne; [left | right; left]; reflexivity.
  - apply in_map_iff. exists rne. split; [reflexivity|].
    destruct (lin_ge0 (kn cs) [(mb, -1); (ml, 0)] [(a, 0); (ne, 0)]) eqn:H1.
    + pose proof (lin_ge0_sound SEGS E M (kn cs) _ _ HK H1) as X. cbn [xt_den] in X. left. rewrite Hr. symmetry. apply Z.ltb_lt. lia.
    + destruct (lin_ge0 (kn cs) [(a, 0); (ne, 0)] [(mb, 0); (ml, 0)]) eqn:H2.
      * pose proof (lin_ge0_sound SEGS E M (kn cs) _ _ HK H2) as X. cbn [xt_den] in X. left. rewrite Hr. symmetry. apply Z.ltb_ge. lia.
      * destruct rne; [left | right; left]; reflexivity.
Qed.

Lemma mmap_fixed_in_sound1 : forall (hole : bool) cs arm b off ne nlo nhi m csO E R FULL model TB,
  CSOK E cs R FULL model -> is_ecall_at SEGS cs = true ->
  reg_lit cs 17 = Some 222 ->
  reg_lit cs 12 = Some (match arm with ArmG => 0 | _ => 3 end) ->
  reg_lit cs 13 = Some (match arm with ArmF => 16434 | _ => 50 end) ->
  reg_lit cs 14 = Some (two64 - 1) -> reg_lit cs 15 = Some 0 ->
  fixed_in_args A cs arm = Some (b, off, ne, nlo, nhi, m) ->
  mmap_fixed_in A LIMIT cs arm = Some csO ->
  (forall E' R' FULL' model', env_agree nx0 E E' /\ env_agree (nxt cs) E E' -> CSOK E' csO R' FULL' model' -> m_fs model' = m_fs model ->
      srealizes (SEGS ++ VSEGS) (cfg R' (pc csO) FULL' model') TB) ->
  srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) TB.
Proof.
  intros hole cs arm b off ne nlo nhi m csO E R FULL model TB HC Hec H17 H12 H13 H14 H15 HFI Hn HKB.
  destruct (AsanNodesMmLib.is_ecall_at_sound_r SEGS VSEGS VSEGS_nx cs Hec) as (w & Hf & He & Hp0 & Hp4).
  rewrite fixed_in_args_eq in HFI. unfold fixed_in_args_ref in HFI.
  destruct (fixed_args A cs TOPMAX) as [[[[[b0 off0] ne0] nlo0] nhi0]|] eqn:HFA; [|discriminate].
  destruct (find_containing (kn cs) (a_maps cs) _ b0 off0 ne0) as [m0|] eqn:Hfind; [|discriminate].
  match type of HFI with (if ?c then _ else _) = _ => destruct c eqn:Hvars; [|discriminate] end.
  injection HFI as -> -> -> -> -> ->.
  rewrite mmap_fixed_in_eq in Hn. unfold mmap_fixed_in_ref in Hn. rewrite fixed_in_args_eq in Hn. unfold fixed_in_args_ref in Hn. rewrite HFA, Hfind, Hvars in Hn.
  match type of Hn with (if ?c then _ else _) = _ => destruct c eqn:Hbud; [|discriminate] end.
  destruct (reg_lit_sound' E cs R FULL model 17 222 HC ltac:(lia) H17) as [R17 _].
  destruct (reg_lit_sound' E cs R FULL model 12 _ HC ltac:(lia) H12) as [R12 _].
  destruct (reg_lit_sound' E cs R FULL model 13 _ HC ltac:(lia) H13) as [R13 _].
  destruct (reg_lit_sound' E cs R FULL model 14 _ HC ltac:(lia) H14) as [R14 _].
  destruct (reg_lit_sound' E cs R FULL model 15 0 HC ltac:(lia) H15) as [R15 _].
  rewrite <- bv5_17 in R17. rewrite <- bv5_12 in R12. rewrite <- bv5_13 in R13.
  rewrite <- bv5_14 in R14. rewrite <- bv5_15 in R15. rewrite (Z_to_bv64_m1 _ eq_refl) in R14.
  destruct (slice_args E cs R FULL model b off ne nlo nhi _ m HC HFA Hfind)
    as (Hm & [Hkind Hnf] & R10 & R11 & Hlen & Hne & Un & HnZpos & HnZ & HnZal & Hal & Hpos & Himg & Hest & Hin1 & Hin2 & HmC & Hmc & Hrfres & Hov).
  rewrite <- bv5_10 in R10. rewrite <- bv5_11 in R11.
  set (len := bv_unsigned (edenot E (reg cs 11))) in *. set (nZ := page_round_up_Z len) in *.
  set (n := Z_to_bv 64 nZ) in *. set (addr := edenot E (reg cs 10)) in *.
  pose proof (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) as Hhalt. pose proof (co_wf _ _ _ _ _ _ _ _ _ _ _ HC) as Hwf.
  pose proof (proj2 (proj2 (proj2 Hwf))) as Hisp.
  pose proof (u64_range addr) as Ra.
  pose proof (co_sp0 _ _ _ _ _ _ _ _ _ _ _ HC) as SP0. unfold CEIL, TOPMAX in SP0.
  assert (Htop : bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps model)).
  { fold nZ. unfold alloc_top, stack_max_size. rewrite (co_top _ _ _ _ _ _ _ _ _ _ _ HC). lia. }
  assert (HF : slarm_of arm = SlF -> am_kind m = KRWLAZY).
  { intros Hs. destruct arm; try discriminate. cbn in Hkind. destruct Hkind as [<-|[]]. reflexivity. }
  assert (HnF : slarm_of arm <> SlF -> am_kind m <> KRWLAZY).
  { intros Hs Hk. destruct arm; [|exact (Hs eq_refl)|]; cbn in Hkind; rewrite Hk in Hkind; destruct Hkind as [|[|[|[]]]]; discriminate. }
  set (prot := match arm with ArmG => 0 | _ => 3 end) in *.
  set (flg := match arm with ArmF => 16434 | _ => 50 end) in *.
  assert (Hprot : prot = 0 \/ prot = 3) by (destruct arm; cbn; lia).
  assert (Hcore : mmap_flags_core (Z_to_bv 64 flg) = 50) by (destruct arm; [apply mmap_flags_core_32 | apply mmap_flags_core_4032 | apply mmap_flags_core_32]).
  assert (CONTB : forall model' FULL',
            slice_post (slarm_of arm) addr n model model' -> slice_mem (slarm_of arm) addr n FULL FULL' -> m_fs model' = m_fs model ->
            srealizes (SEGS ++ VSEGS) (mkCfg (mkst (regupd R 10 addr) (v_addi (Z_to_bv 64 (pc cs)) 4) FULL' (seg_rom (SEGS ++ VSEGS))) model') TB).
  { intros model' FULL' SPo SM Hfs.
    assert (SH : slice_hyps E cs R FULL model (slarm_of arm) m addr n nZ model' FULL') by (constructor; assumption).
    rewrite (v_addi_pc (pc cs) Hp0 Hp4). rewrite bv5_10.
    assert (Hpc : pc csO = pc cs + 4).
    { destruct arm; try (injection Hn as <-; reflexivity). destruct (vis_add_inv _ _ _ _ _ Hn) as (nhi2 & _ & ->). reflexivity. }
    specialize (HKB E (regupd R (Z_to_bv 5 (Z.of_nat 10)) addr) FULL' model' (conj (env_agree_refl' _ _) (env_agree_refl' _ _))).
    unfold cfg_of in HKB. rewrite Hpc in HKB. apply HKB; [|exact Hfs]. clear HKB.
    assert (Hregs' : regs_ok E (s_regs (a_ss cs)) (regupd R (Z_to_bv 5 (Z.of_nat 10)) addr)).
    { apply regs_ok_regupd_same; [exact (co_regs _ _ _ _ _ _ _ _ _ _ _ HC) | lia | rewrite <- bv5_10; exact R10]. }
    assert (MROUT := fun x => sl_MR_out E cs R FULL model (slarm_of arm) m addr n nZ model' FULL' SH cs x eq_refl).
    assert (MROUT' : forall x : word, bv_unsigned x < estart E (SA b off) \/ estart E (SA b off) + elenZ E ne <= bv_unsigned x ->
                      MR E cs model' FULL' x = MR E cs model FULL x).
    { intros x Hx. apply MROUT. rewrite Hest in Hx. unfold elenZ in Hx. rewrite Hne, Un in Hx. exact Hx. }
    pose proof (slice_cs1_ok E cs R FULL model (slarm_of arm) m addr n nZ model' FULL' SH (s_regs (a_ss cs)) (regupd R (Z_to_bv 5 (Z.of_nat 10)) addr)) as CS1.
    destruct arm; cbn [slarm_of sl_charge] in *.
    -
      assert (Hk' : know_ok SEGS E (MR E cs model' FULL') (kimg_clip A (kn_unfill (kn cs) b off ne))).
      { eapply kn_unfill_clip_ok; [exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | rewrite Hest; unfold elenZ; rewrite Hne, Un; exact Himg | exact MROUT']. }
      unfold budget_ok in Hbud. apply Z.leb_le in Hbud.
      pose proof (CS1 _ (pc cs + 4) (s_next (a_ss cs)) nhi Hregs' Hk' HnZ ltac:(intros _; exact Hbud)) as HC1.
      eapply (vis_add_slice_ok E _ csO (reg cs 10) b off ne _ FULL' model' (bv_unsigned addr) nZ HC1).
      + exact Hn.
      + cbn [kn a_ss s_know mk_ss]. apply kimg_clip_in_hull'.
      + reflexivity.
      + exact Hest.
      + unfold elenZ. rewrite Hne. exact Un.
      + lia.
      + lia.
      + unfold TOPMAX; lia.
      + intros x Hx. rewrite (sp_maps _ _ _ _ _ SPo).
        split; [exact (sl_in_maps E cs R FULL model SlE m addr n nZ model' FULL' SH x Hx) |].
        split; [exact (sl_noacc_in E cs R FULL model SlE m addr n nZ model' FULL' SH x Hx) |].
        split; [destruct (argH E x) eqn:Ea; [pose proof (argH_high2 _ _ _ (co_sinv _ _ _ _ _ _ _ _ _ _ _ HC) Ea); lia | reflexivity]|].
        rewrite (proj2 SM x) by (rewrite Un; exact Hx). reflexivity.
    -
      assert (Hk' : know_ok SEGS E (MR E cs model' FULL') (kimg_clip A (kn_rezero (kn cs) b off ne))).
      { eapply kn_rezero_clip_ok; [exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | rewrite Hest; unfold elenZ; rewrite Hne, Un; exact Himg | exact MROUT' |].
        intros x Hx Hdef. rewrite Hest in Hx. unfold elenZ in Hx. rewrite Hne, Un in Hx.
        unfold Mr, mrestrict, hid in Hdef |- *.
        rewrite (sl_vis_in_F E cs R FULL model SlF m addr n nZ model' FULL' SH eq_refl cs x eq_refl Hx).
        destruct (argH E x); [exfalso; apply Hdef; reflexivity|]. cbn [orb] in *.
        destruct (VIS E cs model x); [|exfalso; apply Hdef; reflexivity]. cbn [negb].
        rewrite (proj2 SM x) by (rewrite Un; exact Hx). reflexivity. }
      injection Hn as <-. exact (CS1 _ (pc cs + 4) (s_next (a_ss cs)) nhi Hregs' Hk' HnZ ltac:(intros HH; discriminate HH)).
    -
      assert (Hk' : know_ok SEGS E (MR E cs model' FULL') (kimg_clip A (kn_cutout (kn cs) b off ne))).
      { apply know_ok_filter. eapply (APS.know_ok_cutout SEGS); [exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | exact MROUT']. }
      injection Hn as <-. exact (CS1 _ (pc cs + 4) (s_next (a_ss cs)) nhi Hregs' Hk' HnZ ltac:(intros HH; discriminate HH)). }
  unfold cfg_of.
  assert (R12' : getr R 12 = Z_to_bv 64 prot) by (destruct arm; exact R12).
  assert (R13' : getr R 13 = Z_to_bv 64 flg) by (destruct arm; exact R13).
  eapply (srz_mmap_fixedin_lazy (SEGS ++ VSEGS) R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS)) model w prot (Z_to_bv 64 flg) addr len TB
            Hf He Hhalt R17 Hprot Hcore R10 Hal Hpos R11 ltac:(lia) Htop R12' R13' R14 R15 Hrfres Hmc).
  - intros Hp3. fold nZ n. destruct arm; cbn in Hp3; try discriminate Hp3; subst flg.
    + apply mmap_fixed_rw_budget_ok_commit_intro; [apply mmap_noreserve_b_32 | exact Hwf |].
      unfold budget_ok in Hbud. pose proof (budget_slack E cs R FULL model nhi HC Hbud). lia.
    + apply mmap_fixed_rw_budget_ok_recommit_intro; [apply mmap_noreserve_b_4032 | exact Hwf | exact Hal | unfold page_size; rewrite Un; exact HnZal | rewrite Un; lia | rewrite Un; unfold CEIL, TOPMAX in *; lia |].
      eapply vm_backing_used_limit; [exact (co_minv _ _ _ _ _ _ _ _ _ _ _ HC) | apply A_wf_allowA'].
  - fold nZ. fold n. destruct arm; subst prot flg; cbn [Z.eqb slarm_of] in CONTB |- *.
    + unfold fixedin_ok_model, with_mmap_replacement. rewrite with_mmap_backing_plain by apply mmap_noreserve_b_32.
      apply CONTB; [| | reflexivity].
      * constructor; reflexivity.
      * split; [intros x Hx; apply zfill_out; exact Hx | intros x Hx; apply zfill_in; exact Hx].
    + unfold fixedin_ok_model, with_mmap_replacement. rewrite with_mmap_backing_lazy by apply mmap_noreserve_b_4032.
      apply CONTB; [| | reflexivity].
      * constructor; try reflexivity.
        unfold vm_add_lazy. rewrite m_vm_lazy_with_vm_backing, m_vm_lazy_vm_forget_range.
        rewrite lazy_interior_fresh; [reflexivity | exact Hal | rewrite Un; exact HnZal | rewrite Un; lia | rewrite Un; unfold CEIL, TOPMAX in *; lia].
      * split; [intros x Hx; apply zfill_out; exact Hx | intros x Hx; apply zfill_in; exact Hx].
    + unfold fixedin_ok_model, with_mmap_replacement. rewrite with_mmap_backing_plain by apply mmap_noreserve_b_32.
      apply CONTB; [| | reflexivity].
      * constructor; reflexivity.
      * split; [intros x Hx; apply unfill_out; exact Hx | intros x Hx; apply unfill_in; exact Hx].
Qed.

Theorem node_mmapin_sound : forall hole : bool, mm3_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0 (node_mmapin A LIMIT hole).
Proof.
  intros hole cs csa csb cscs E R FULL model TB HC Hec Hn HKB.
  unfold node_mmapin in Hn.
  destruct (mmap_gate cs) as [[[prot flags] isnull]|] eqn:Hg; [|discriminate].
  destruct (mmap_gate_sound cs prot flags isnull Hg) as (H17 & H12 & H13 & H14 & H15 & _).
  destruct isnull; [discriminate|]. cbv zeta in Hn.
  assert (CASES : forall arm,
     reg_lit cs 12 = Some (match arm with ArmG => 0 | _ => 3 end) ->
     reg_lit cs 13 = Some (match arm with ArmF => 16434 | _ => 50 end) ->
     match fixed_in_args A cs arm, mmap_fixed_in A LIMIT cs arm with
     | Some (b, off, ne, nlo, nhi, m), Some csO => Some (refuse cs, csO, mmap_destroyed A hole cs b off ne m)
     | _, _ => None
     end = Some (csa, csb, cscs) ->
     srealizes (SEGS ++ VSEGS) (cfg R (pc cs) FULL model) TB).
  { intros arm H12' H13' Hn'.
    destruct (fixed_in_args A cs arm) as [[[[[[b off] ne] nlo] nhi] m]|] eqn:HFI; [|discriminate].
    destruct (mmap_fixed_in A LIMIT cs arm) as [csO|] eqn:HO; [|discriminate]. injection Hn' as <- <- <-.
    eapply (mmap_fixed_in_sound1 hole cs arm b off ne nlo nhi m csO); eauto. }
  destruct prot as [|p|p]; try discriminate Hn; try (repeat (destruct p as [p|p|]; try discriminate Hn));
  destruct flags as [|q|q]; try discriminate Hn; try (repeat (destruct q as [q|q|]; try discriminate Hn));
  refine (CASES _ _ _ Hn); first [exact H12 | exact H13].
Qed.

End Nodes.

Theorem node_mmap2_sound_OBL : forall SEGS VSEGS, Forall (fun s => seg_executable s = false) VSEGS -> forall A nx0 LIMIT SINV argH FS0,
  (forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None) ->
  res_len_ok SEGS A ->
  Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A) (segments_reserved SEGS) ->
  hull_ok A -> shadow_ok A -> AsanNodesMmLib.hull_cov SEGS A ->
  (forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a) ->
  (forall E M (a : word), SINV E M -> argH E a = true -> APS.uE E e_sp0 <= bv_unsigned a) ->
  (forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a) ->
  (forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M') ->
  (forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M) ->
  OBL_mmap2 SEGS VSEGS A nx0 LIMIT SINV argH FS0.
Proof. intros. unfold OBL_mmap2. eapply node_mmap2_sound; eauto. Qed.

Theorem node_mprotect2_sound_OBL : forall SEGS VSEGS, Forall (fun s => seg_executable s = false) VSEGS -> forall A nx0 LIMIT SINV argH FS0,
  (forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None) ->
  res_len_ok SEGS A ->
  Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A) (segments_reserved SEGS) ->
  hull_ok A -> shadow_ok A -> AsanNodesMmLib.hull_cov SEGS A ->
  (forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a) ->
  (forall E M (a : word), SINV E M -> argH E a = true -> APS.uE E e_sp0 <= bv_unsigned a) ->
  (forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a) ->
  (forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M') ->
  (forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M) ->
  OBL_mprotect2 SEGS VSEGS A nx0 LIMIT SINV argH FS0.
Proof. intros. unfold OBL_mprotect2. eapply node_mprotect2_sound; eauto. Qed.

Theorem node_mmapin_sound_OBL : forall SEGS VSEGS, Forall (fun s => seg_executable s = false) VSEGS -> forall A nx0 LIMIT SINV argH FS0,
  (forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None) ->
  res_len_ok SEGS A ->
  Forall (fun iv => img_lo A <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi A) (segments_reserved SEGS) ->
  hull_ok A -> shadow_ok A -> AsanNodesMmLib.hull_cov SEGS A ->
  (forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a) ->
  (forall E M (a : word), SINV E M -> argH E a = true -> APS.uE E e_sp0 <= bv_unsigned a) ->
  (forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a) ->
  (forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M') ->
  (forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M) ->
  OBL_mmapin SEGS VSEGS A nx0 LIMIT SINV argH FS0.
Proof. intros. unfold OBL_mmapin. eapply node_mmapin_sound; eauto. Qed.

Definition XB0 (id : nat) (args : list expr) (cs : acs) : option (acs * acs) := None.

Definition XE0 (id : nat) (args : list expr) (cs : acs) : option (Z * list spiece * acs) := None.
End AsanNodesMmA.

Module AsanNodesWJoin.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape.
Import AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanPlanSoundSums AsanNodesMmLib.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section NodesWJoin.
  Variable SEGS : list Segment.
  Variable VSEGS : list Segment.   (* the run reads SEGS ++ VSEGS *)
  Variable A : atable.
  Variable nx0 : nat.
  Variable LIMIT : Z.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Variable argH : env -> word -> bool.
  Variable FS0 : Fs.Fs.
  Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

  Definition node_wjoin (cs : acs) (b : expr) (n : Z) : option acs :=
    let '(bb, bo) := split_lit b in
    let k := kn cs in
    if (fresh_ok nx0 cs && expr_vars_lt (nxt cs) bb && Z.leb 1 n && Z.leb n 8
        && kn_readable SEGS k k bb bo (Z.to_nat n))%bool
    then Some (set_kn (bump cs 1) (KWord (SA bb bo) (Z.to_nat n) (EVar (nxt cs)) :: kn_cutout k bb bo (ELit n)))
    else None.

  Definition node_bandhi (cs : acs) (v : nat) : option acs :=
    let k := kn cs in
    let b := escale 4096 (EVar v) in
    match find_disj k b (ELit MID_LO) with
    | Some (c1, o1, n1, c2, o2, ELit L) =>
        match xlo k n1, xlo k (EVar v), xhi k (EVar v) with
        | Some nlo, Some lov, Some hiv =>
            if (expr_eqb c1 b && Z.eqb o1 0 && expr_eqb c2 (ELit MID_LO) && Z.eqb o2 0
                && Z.ltb 0 L && Z.ltb L two64 && Z.leb 1 nlo && Z.leb 0 lov && Z.leb hiv (2 ^ 52 - 1)
                && Z.ltb MID_LO (4096 * lov + nlo))%bool
            then Some (add_kn cs [KRange (EVar v) ((MID_LO + L + 4095) / 4096) hiv])
            else None
        | _, _, _ => None
        end
    | _ => None
    end.

  Definition node_vis (cs : acs) (b n : expr) : option acs := vis_add A LIMIT cs b n (kimg_clip A (kn cs)).

  Definition node_brkvar (cs : acs) : option acs :=
    let k := kn cs in let b := a_brk cs in
    match xlo k b, xhi k b with
    | Some lo, Some hi =>
        if (fresh_ok nx0 cs && page_aligned k b && Z.leb 0 lo && Z.ltb hi two64)%bool then
          let v := nxt cs in let nb := escale 4096 (EVar v) in
          let ss := a_ss cs in
          Some (ACS (mk_ss (s_pc ss) (s_regs ss) (KRange (EVar v) ((lo + 4095) / 4096) (hi / 4096) :: KRange (esub nb b) 0 0 :: s_know ss) (S v))
                    (a_maps cs) (a_totsz cs) (a_ylo cs) (a_eager cs) (a_vis cs) (a_ghost cs) (a_abytes cs) nb (a_fd cs) (a_tidset cs))
        else None
    | _, _ => None
    end.

  Definition XNS (id : nat) (args : list expr) (cs : acs) : option acs :=
    match id, args with
    | 1%nat, [b; ELit n] => node_wjoin cs b n
    | 2%nat, [EVar v] => node_bandhi cs v
    | 3%nat, [b; n] => node_vis cs b n
    | 4%nat, [] => node_brkvar cs
    | _, _ => None
    end.

  Lemma wjoin_sound : forall E cs R FULL model b n cs',
    cs_ok SEGS A LIMIT SINV argH FS0 E cs R FULL model -> node_wjoin cs b n = Some cs' ->
    exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E')
               /\ cs_ok SEGS A LIMIT SINV argH FS0 E' cs' R FULL model /\ pc cs' = pc cs.
  Proof using SEGS A nx0 LIMIT SINV argH FS0 argH_agree SINV_agree. ltac2:(PinC.pin_clear [@SEGS; @A; @nx0; @LIMIT;
    @SINV; @argH; @FS0; @argH_agree; @SINV_agree]).
    intros E cs R FULL model b n cs' HC H. unfold node_wjoin in H.
    destruct (split_lit b) as [bb bo]. cbv zeta in H.
    destruct (fresh_ok nx0 cs && expr_vars_lt (nxt cs) bb && Z.leb 1 n && Z.leb n 8
              && kn_readable SEGS (kn cs) (kn cs) bb bo (Z.to_nat n))%bool eqn:Hg; [|discriminate].
    injection H as <-.
    apply andb_prop in Hg as [Hg Hrd]. apply andb_prop in Hg as [Hg Hn8]. apply andb_prop in Hg as [Hg Hn1].
    apply andb_prop in Hg as [Hf Hvb].
    apply Z.leb_le in Hn1. apply Z.leb_le in Hn8.
    destruct (fresh_ok_parts nx0 cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
    set (M := Mr A argH E cs model FULL).
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK. fold M in HK.
    destruct (kn_readable_sound SEGS E M (kn cs) M (kn cs) bb bo (Z.to_nat n) HK HK ltac:(lia) ltac:(lia) Hrd)
      as [Hflat [bs [Hbs Hlen]]].
    set (V := Z_to_bv 64 (bytes_le_to_Z bs)).
    set (E' := upd E (nxt cs) V).
    assert (Hag : env_agree (nxt cs) E E') by (unfold E'; apply upd_agree).
    exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
    pose proof (cs_ok_agree SEGS A nx0 LIMIT SINV argH argH_agree SINV_agree FS0 E E' cs R FULL model Hag Hf HC) as HC2.
    change (set_kn (bump cs 1) (KWord (SA bb bo) (Z.to_nat n) (EVar (nxt cs)) :: kn_cutout (kn cs) bb bo (ELit n)))
      with (set_kn (bump cs 1) (KWord (SA bb bo) (Z.to_nat n) (EVar (nxt cs)) :: kn_cutout (kn cs) bb bo (ELit n))).
    apply cs_ok_set_kn.
    - destruct HC2; constructor; cbn [bump with_ss a_ss mk_ss s_regs s_log s_know kn a_maps a_totsz a_ylo a_eager a_vis a_abytes a_brk a_fd a_tidset];
        try assumption; reflexivity.
    - pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC2) as HK2.
      assert (EM : Mr A argH E' (bump cs 1) model FULL = M).
      { unfold M, Mr. change (hid A argH E' (bump cs 1) model) with (hid A argH E' cs model).
        rewrite (hid_agree A nx0 argH argH_agree (nxt cs) E E' cs model Hag Fle Fallow). reflexivity. }
      assert (EM2 : Mr A argH E' cs model FULL = M).
      { unfold M, Mr. rewrite (hid_agree A nx0 argH argH_agree (nxt cs) E E' cs model Hag Fle Fallow). reflexivity. }
      rewrite EM. rewrite EM2 in HK2.
      constructor.
      +
        cbn [kentry_ok]. split; [lia|].
        assert (Ea : adenot E' (SA bb bo) = adenot E (SA bb bo)).
        { symmetry. apply (adenot_agree (nxt cs)); [exact Hag | exact Hvb]. }
        split; [apply (flat_agree (nxt cs) E E' (SA bb bo) _ Hag Hvb); exact Hflat|].
        rewrite Ea, Hbs. cbn [edenot]. unfold E'. rewrite upd_at. unfold V.
        rewrite (APSX.word_to_le_bytes_of_bytes_n (Z.to_nat n) bs Hlen ltac:(lia)). reflexivity.
      +
        eapply know_ok_cutout; [exact HK2 | intros; reflexivity].
  Qed.

  Lemma bandhi_sound : forall E cs R FULL model v cs',
    cs_ok SEGS A LIMIT SINV argH FS0 E cs R FULL model -> node_bandhi cs v = Some cs' ->
    cs_ok SEGS A LIMIT SINV argH FS0 E cs' R FULL model /\ pc cs' = pc cs.
  Proof using SEGS A LIMIT SINV argH FS0. ltac2:(PinC.pin_clear [@SEGS; @A; @LIMIT; @SINV; @argH; @FS0]).
    intros E cs R FULL model v cs' HC H. unfold node_bandhi in H.
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
    destruct (find_disj (kn cs) (escale 4096 (EVar v)) (ELit MID_LO)) as [[[[[[c1 o1] n1] c2] o2] n2]|] eqn:Hf; [|discriminate].
    destruct n2 as [L| | | | | | |]; try discriminate.
    destruct (xlo (kn cs) n1) as [nlo|] eqn:Hn; [|discriminate].
    destruct (xlo (kn cs) (EVar v)) as [lov|] eqn:Hlv; [|discriminate].
    destruct (xhi (kn cs) (EVar v)) as [hiv|] eqn:Hhv; [|discriminate].
    destruct (expr_eqb c1 (escale 4096 (EVar v)) && Z.eqb o1 0 && expr_eqb c2 (ELit MID_LO) && Z.eqb o2 0
              && Z.ltb 0 L && Z.ltb L two64 && Z.leb 1 nlo && Z.leb 0 lov && Z.leb hiv (2 ^ 52 - 1)
              && Z.ltb MID_LO (4096 * lov + nlo))%bool eqn:Hg; [|discriminate].
    injection H as <-.
    repeat match type of Hg with (_ && _)%bool = true => apply andb_prop in Hg as [Hg ?X] end.
    apply expr_eqb_eq in Hg. apply Z.eqb_eq in X7. apply expr_eqb_eq in X6. apply Z.eqb_eq in X5.
    apply Z.ltb_lt in X4. apply Z.ltb_lt in X3. apply Z.leb_le in X2. apply Z.leb_le in X1. apply Z.leb_le in X0. apply Z.ltb_lt in X.
    subst c1 o1 c2 o2.
    pose proof (find_disj_sound SEGS E _ (kn cs) _ _ _ _ _ _ _ _ HK Hf) as Hd.
    pose proof (xlo_sound SEGS E _ (kn cs) n1 nlo HK Hn) as Ln.
    pose proof (xlo_sound SEGS E _ (kn cs) (EVar v) lov HK Hlv) as Lv.
    pose proof (xhi_sound SEGS E _ (kn cs) (EVar v) hiv HK Hhv) as Hv.
    cbn [edenot] in Lv, Hv.
    assert (Ub : bv_unsigned (edenot E (escale 4096 (EVar v))) = 4096 * bv_unsigned (ev E v)).
    { unfold escale. rewrite mkMd_denot, u_mul64. cbn [edenot]. rewrite u_lit64 by lia.
      apply Z.mod_small. pose proof (u64_range (ev E v)). lia. }
    unfold estart, elenZ in Hd. cbn [a_base a_off] in Hd. rewrite Ub in Hd. cbn [edenot] in Hd. rewrite !u_lit64 in Hd by (unfold MID_LO, two64 in *; lia).
    split; [|reflexivity].
    unfold add_kn. apply cs_ok_set_kn; [exact HC|]. cbn [app]. constructor; [|exact HK].
    cbn [kentry_ok edenot]. unfold two64 in *.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
    change (MID_LO mod 2 ^ 64) with MID_LO in Hd. unfold MID_LO in *.
    split; [|exact Hv]. destruct Hd as [Hd|Hd]; [exfalso; lia|].
    rewrite (Z.mod_small L) in Hd by lia.
    lia.
    Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
  Qed.

  Lemma brkvar_sound : forall E cs R FULL model cs',
    cs_ok SEGS A LIMIT SINV argH FS0 E cs R FULL model -> node_brkvar cs = Some cs' ->
    exists E', (env_agree nx0 E E' /\ env_agree (nxt cs) E E')
               /\ cs_ok SEGS A LIMIT SINV argH FS0 E' cs' R FULL model /\ pc cs' = pc cs.
  Proof using SEGS A nx0 LIMIT SINV argH FS0 argH_agree SINV_agree. ltac2:(PinC.pin_clear [@SEGS; @A; @nx0; @LIMIT;
    @SINV; @argH; @FS0; @argH_agree; @SINV_agree]).
    intros E cs R FULL model cs' HC H. unfold node_brkvar in H.
    destruct (xlo (kn cs) (a_brk cs)) as [l|] eqn:Hl; [|discriminate].
    destruct (xhi (kn cs) (a_brk cs)) as [h|] eqn:Hh; [|discriminate].
    match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
    injection H as <-.
    apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [Hc H2]. apply andb_prop in Hc as [Hf Hpa].
    apply Z.leb_le in H2. apply Z.ltb_lt in H3. unfold two64 in H3.
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
    pose proof (xlo_sound SEGS E _ (kn cs) (a_brk cs) l HK Hl) as L1.
    pose proof (xhi_sound SEGS E _ (kn cs) (a_brk cs) h HK Hh) as L2.
    assert (AL : bv_unsigned (edenot E (a_brk cs)) mod 4096 = 0).
    { assert (GEN : 12 <= ealign (kn cs) (a_brk cs) -> bv_unsigned (edenot E (a_brk cs)) mod 4096 = 0).
      { intros Hle. destruct (ealign_sound SEGS E _ (kn cs) (a_brk cs) HK) as [Hr [q Hq]]. rewrite Hq.
        replace (2 ^ ealign (kn cs) (a_brk cs)) with (2 ^ (ealign (kn cs) (a_brk cs) - 12) * 4096) by (rewrite <- (Z.pow_add_r 2 _ 12) by lia; f_equal; lia).
        rewrite Z.mul_assoc. apply Z.mod_mul. lia. }
      unfold page_aligned in Hpa. destruct (a_brk cs) as [z| | | | | | |]; try (apply GEN; apply Z.leb_le; exact Hpa).
      apply Z.eqb_eq in Hpa. cbn [edenot]. rewrite Z_to_bv_unsigned, bv_wrap64_mod.
      rewrite Z.mod_mod_divide; [exact Hpa | exists (2 ^ 52); reflexivity]. }
    destruct (fresh_ok_parts nx0 cs Hf) as (Fsr & Fkn & Fmaps & Fallow & Fbrk & Ffd & Fle).
    set (bz := bv_unsigned (edenot E (a_brk cs))) in *.
    set (v := nxt cs). set (E' := ext1 E v (Z_to_bv 64 (bz / 4096))).
    assert (Hag : env_agree v E E') by apply ext1_agree.
    pose proof (cs_ok_agree SEGS A nx0 LIMIT SINV argH argH_agree SINV_agree FS0 E E' cs R FULL model Hag Hf HC) as HC'.
    exists E'. split; [split; [eapply env_agree_le; [exact Hag | exact Fle] | exact Hag]|]. split; [|reflexivity].
    pose proof (u64_range (edenot E (a_brk cs))) as Rb. fold bz in Rb.
    assert (Hv : bv_unsigned (edenot E' (EVar v)) = bz / 4096).
    { cbn [edenot]. unfold E'. rewrite ext1_at. apply u_small.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
    assert (Hold : edenot E' (a_brk cs) = edenot E (a_brk cs)).
    { symmetry. apply (edenot_agree' (nxt cs)); [exact Hag | exact Fbrk]. }
    assert (Hnb : edenot E' (escale 4096 (EVar v)) = edenot E (a_brk cs)).
    { unfold escale. rewrite mkMd_denot. cbn [edenot]. cbn [edenot] in Hv. apply bv_eq. rewrite u_mul64, Hv, u_lit64.
      change (4096 mod two64) with 4096. fold bz.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
      rewrite Z.mod_small; lia.
      Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false). }
    pose proof (co_brk _ _ _ _ _ _ _ _ _ _ _ HC) as HB0.
    set (cs' := ACS _ _ _ _ _ _ _ _ _ _ _).
    assert (HMr : Mr A argH E' cs' model FULL = Mr A argH E' cs model FULL) by reflexivity.
    assert (HA : allowA A E' cs' = allowA A E' cs) by reflexivity.
    destruct HC'; constructor; unfold cs'; rewrite ?HMr, ?HA;
      cbn [a_ss a_maps a_totsz a_ylo a_eager a_vis a_ghost a_abytes a_brk a_fd a_tidset kn mk_ss s_regs s_log s_know s_pc s_next] in *;
      try assumption; try reflexivity.
    - constructor; [|constructor; [|exact co_know0]].
      + cbn [kentry_ok]. rewrite Hv.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
        Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
      + cbn [kentry_ok]. unfold esub. rewrite mkAlu_denot, u_sub64, Hnb, Hold. rewrite Z.sub_diag. rewrite Z.mod_0_l by lia. lia.
    - rewrite Hnb. exact HB0.
  Qed.

  Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.
  Hypothesis HULL_ok : hull_ok A.
  Hypothesis SHADOW_ok : shadow_ok A.
  Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
  Hypothesis argH_high2 : forall E M (a : word), SINV E M -> argH E a = true -> uE E e_sp0 <= bv_unsigned a.

  Lemma vis_sound : forall E cs R FULL model b n cs',
    cs_ok SEGS A LIMIT SINV argH FS0 E cs R FULL model -> node_vis cs b n = Some cs' ->
    cs_ok SEGS A LIMIT SINV argH FS0 E cs' R FULL model /\ pc cs' = pc cs.
  Proof using SEGS A LIMIT SINV argH FS0 SEGS_in_hull HULL_ok SHADOW_ok argH_high argH_high2. ltac2:(PinC.pin_clear
    [@SEGS; @A; @LIMIT; @SINV; @argH; @FS0; @SEGS_in_hull; @HULL_ok; @SHADOW_ok; @argH_high; @argH_high2]).
    intros E cs R FULL model b n cs' HC H. unfold node_vis in H.
    destruct (AsanNodesMmLib.vis_add_inv A LIMIT cs b n _ cs' H) as (nhi & Hnhi & Ecs2).
    split; [| rewrite Ecs2; reflexivity].
    eapply (vis_add_sound SEGS A LIMIT (fun _ => None) (fun _ _ _ => None) (fun _ _ _ => None) (fun _ _ _ => None) SHADOW_ok SINV argH argH_high2 FS0 0%nat);
      [exact H | exact HC |].
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK. unfold Mr in HK |- *.
    eapply (know_ok_unhide SEGS A); [apply (H_off_segments_cs SEGS A SEGS_in_hull HULL_ok argH argH_high) | apply kimg_clip_in_hull | | | ].
    - intros y Hy. rewrite Ecs2 in Hy. eapply hid_cons_sub. exact Hy.
    - intros y Hy. apply (hid_hull A HULL_ok argH argH_high). exact Hy.
    - unfold know_ok in *. apply Forall_forall. intros K HKin. apply kimg_clip_incl in HKin. exact (proj1 (Forall_forall _ _) HK K HKin).
  Qed.

  Theorem XNS_sound : ext_stmt SEGS VSEGS A nx0 LIMIT XNS SINV argH FS0.
  Proof using SEGS VSEGS A nx0 LIMIT SINV argH FS0 argH_agree SINV_agree SEGS_in_hull HULL_ok SHADOW_ok argH_high
    argH_high2. ltac2:(PinC.pin_clear [@SEGS; @VSEGS; @A; @nx0; @LIMIT; @SINV; @argH; @FS0; @argH_agree; @SINV_agree;
    @SEGS_in_hull; @HULL_ok; @SHADOW_ok; @argH_high; @argH_high2]).
    intros id args cs cs' E R FULL model T HC _ Hn Hk.
    destruct id as [|[|[|[|[|id]]]]]; [discriminate| | | | |discriminate]; cbn [XNS] in Hn.
    - destruct args as [|b [|[z| | | | | | |] [|]]]; try discriminate.
      destruct (wjoin_sound E cs R FULL model b z cs' HC Hn) as (E' & Hag & HC' & Hpc).
      rewrite <- Hpc. eapply Hk; [exact Hag | exact HC' | reflexivity].
    - destruct args as [|[|v| | | | | |] [|]]; try discriminate.
      destruct (bandhi_sound E cs R FULL model v cs' HC Hn) as [HC' Hpc].
      rewrite <- Hpc. eapply Hk; [split; apply env_agree_refl | exact HC' | reflexivity].
    - destruct args as [|b [|n [|]]]; try discriminate.
      destruct (vis_sound E cs R FULL model b n cs' HC Hn) as [HC' Hpc].
      rewrite <- Hpc. eapply Hk; [split; apply env_agree_refl | exact HC' | reflexivity].
    - destruct args as [|? ?]; try discriminate.
      destruct (brkvar_sound E cs R FULL model cs' HC Hn) as (E' & Hag & HC' & Hpc).
      rewrite <- Hpc. eapply Hk; [exact Hag | exact HC' | reflexivity].
  Qed.
End NodesWJoin.

Definition XN0 (id : nat) (args : list expr) (cs : acs) : option acs := None.

Fixpoint holes_only (s : shape) : bool :=
  match s with
  | SHole _ => true
  | SCase _ _ a b => holes_only a && holes_only b
  | SAlt2 a b => holes_only a && holes_only b
  | _ => false
  end.
End AsanNodesWJoin.

Module AsanPlanSound2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3
  AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound.
Unset Lia Cache.
Import ListNotations.
Open Scope Z_scope.
Import AX2. Import AX2S. Import AP. Import APS.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma bytes_le_to_Z_cons : forall (b : byte) bs,
  bytes_le_to_Z (b :: bs) = bv_unsigned b + bytes_le_to_Z bs * 256.
Proof.
  intros b bs. cbn [bytes_le_to_Z]. pose proof (u8_range b) as Hb. pose proof (bytes_le_to_Z_nonneg bs) as Hr.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite <- Z.lxor_lor.
  - rewrite Z.add_nocarry_lxor; [reflexivity|].
    apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + change 256 with (2 ^ 8). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
    + rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia. reflexivity.
  - apply Z.bits_inj'; intros i Hi; rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + change 256 with (2 ^ 8). rewrite Z.mul_pow2_bits_low by lia. apply andb_false_r.
    + rewrite (Z_testbit_high 8 (bv_unsigned b) i) by lia. reflexivity.
Qed.

Lemma Z_to_le_bytes_to_Z : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes]. rewrite bytes_le_to_Z_cons.
  pose proof (u8_range b) as Hb. pose proof (bytes_le_to_Z_nonneg bs) as Hr.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace ((bv_unsigned b + bytes_le_to_Z bs * 256) / 256) with (bytes_le_to_Z bs) by lia. exact IH.
Qed.

Section Sound2.
Variable SEGS : list Segment.
Variable VSEGS : list Segment.   (* the run reads SEGS ++ VSEGS *)
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable SINV : env -> (word -> option byte) -> Prop.
Variable argH : env -> word -> bool.
Variable FS0 : Fs.Fs.

#[local] Notation cs_ok := (APS.cs_ok SEGS A LIMIT SINV argH FS0).

Lemma kread_bytes_sound : forall E M k n b off zs,
  know_ok SEGS E M k ->
  kread_bytes SEGS n k b off = Some zs ->
  0 <= estart E (SA b off) -> estart E (SA b off) + Z.of_nat n <= 2 ^ 64 ->
  exists bs, length bs = n /\ map bv_unsigned bs = zs
             /\ forall j, (j < n)%nat -> rdn SEGS M (Z_to_bv 64 (estart E (SA b off) + Z.of_nat j)) 1 = Some [nth j bs (Z_to_bv 8 0)].
Proof using SEGS SINV argH. ltac2:(PinC.pin_clear [@SEGS; @SINV; @argH]).
  intros E M k n. induction n as [|n IH]; intros b off zs HK Hr Hlo Hhi.
  - cbn in Hr. injection Hr as <-. exists []. repeat split; try reflexivity. intros j Hj. lia.
  - cbn [kread_bytes] in Hr.
    destruct (kreadZ SEGS k b off 1) as [z|] eqn:Hz; [|discriminate].
    destruct (kread_bytes SEGS n k b (off + 1)) as [rest|] eqn:Hrest; [|discriminate]. injection Hr as <-.
    unfold kreadZ in Hz.
    pose proof (know_lookup_sound SEGS E M k b off 1 false [] [] HK ltac:(lia) ltac:(lia)) as KL.
    destruct (know_lookup SEGS k b off 1 false [] []) as [v scs nx| |]; try discriminate.
    destruct v as [zl| | | | | | |]; try discriminate. destruct scs; [|discriminate]. injection Hz as <-.
    assert (Hfl : flat E (SA b off) (Z.of_nat 1)) by (unfold flat; change (Z.of_nat 1) with 1; rewrite Nat2Z.inj_succ in Hhi; lia).
    destruct (KL ltac:(constructor) Hfl) as [bs1 (R1 & L1 & V1)].
    destruct bs1 as [|b0 [|? ?]]; try (cbn in L1; lia).
    destruct (IH b (off + 1) rest HK Hrest) as [bs (Lb & Mb & Rb)].
    { unfold estart in *; cbn [a_base a_off] in *. lia. }
    { unfold estart in *; cbn [a_base a_off] in *. rewrite Nat2Z.inj_succ in Hhi. lia. }
    exists (b0 :: bs). split; [cbn; lia|]. split.
    + cbn [map]. rewrite Mb. f_equal.
      cbn [edenot] in V1. apply (f_equal bv_unsigned) in V1. rewrite !u_lit64 in V1.
      unfold extz in V1. cbn [bytes_le_to_Z] in V1. rewrite Z.shiftl_0_l, Z.lor_0_r in V1.
      pose proof (u8_range b0). unfold two64 in *. rewrite Z.mod_small in V1 by lia. exact V1.
    + intros j Hj. destruct j as [|j].
      * cbn [nth]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. rewrite <- R1. reflexivity.
      * cbn [nth]. rewrite <- (Rb j) by lia. f_equal. f_equal. unfold estart; cbn [a_base a_off]. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma rdn_of_bytes1 : forall M n (a : word) bs,
  length bs = n -> bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall j, (j < n)%nat -> rdn SEGS M (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) 1 = Some [nth j bs (Z_to_bv 8 0)]) ->
  rdn SEGS M a n = Some bs.
Proof using SEGS SINV argH. ltac2:(PinC.pin_clear [@SEGS; @SINV; @argH]).
  intros M n. induction n as [|n IH]; intros a bs Hlen Hnw Hpt.
  - destruct bs; [reflexivity | cbn in Hlen; lia].
  - destruct bs as [|b bs']; [cbn in Hlen; lia|]. cbn in Hlen.
    pose proof (Hpt 0%nat ltac:(lia)) as H0. change (Z.of_nat 0) with 0 in H0. rewrite Z.add_0_r, Z_to_bv_bv_unsigned in H0. cbn [nth] in H0.
    destruct n as [|n'].
    + destruct bs'; [exact H0 | cbn in Hlen; lia].
    + apply rdn_cons1; [exact H0|].
      assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
      apply IH; [lia | rewrite Hu1; lia |].
      intros j Hj. rewrite Hu1. replace (bv_unsigned a + 1 + Z.of_nat j) with (bv_unsigned a + Z.of_nat (S j)) by lia.
      exact (Hpt (S j) ltac:(lia)).
Qed.

Theorem node_join_sound : join_stmt SEGS VSEGS A nx0 LIMIT SINV argH FS0.
Proof using SEGS VSEGS A nx0 LIMIT SINV argH FS0. ltac2:(PinC.pin_clear [@SEGS; @VSEGS; @A; @nx0; @LIMIT; @SINV; @argH;
  @FS0]).
  intros b off n cs cs' E R FULL model T HC _ Hn Hk. cbv beta in Hn. unfold node_join in Hn.
  destruct (Nat.leb 1 n && Nat.leb n 8 && flat_x (kn cs) b off (ELit (Z.of_nat n)))%bool eqn:Ht; [|discriminate].
  apply andb_prop in Ht as [Ht Hfx]. apply andb_prop in Ht as [H1 H8]. apply Nat.leb_le in H1. apply Nat.leb_le in H8.
  destruct (kread_bytes SEGS n (kn cs) b off) as [zs|] eqn:Hr; [|discriminate].
  apply (f_equal (fun o => match o with Some x => x | None => cs end)) in Hn. cbn in Hn. subst cs'.
  pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
  pose proof (flat_x_sound SEGS E _ (kn cs) b off (ELit (Z.of_nat n)) HK Hfx) as (F1 & F2 & F3).
  rewrite edenot_lit, u64_lit in F2, F3 by lia.
  destruct (kread_bytes_sound E _ (kn cs) n b off zs HK Hr F1 F2) as [bs (Lb & Mb & Rb)].
  apply (Hk E R FULL model (conj (env_agree_refl _ _) (env_agree_refl _ _))); [|reflexivity].
  unfold add_kn. apply (cs_ok_set_kn SEGS A LIMIT SINV argH FS0); [exact HC|]. constructor; [|exact HK].
  cbn [kentry_ok]. split; [exact H8|]. split; [unfold flat; lia|].
  rewrite (rdn_of_bytes1 _ n (adenot E (SA b off)) bs Lb).
  - f_equal. cbn [edenot]. unfold word_to_le_bytes. rewrite <- Mb, zbytes_map.
    pose proof (bytes_le_to_Z_bound bs) as Bb. rewrite Lb in Bb.
    assert (2 ^ (8 * Z.of_nat n) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    rewrite u64_lit by lia. rewrite <- Lb. symmetry. apply Z_to_le_bytes_to_Z.
  - rewrite (flat_u E _ (Z.of_nat n)); [lia | unfold flat; lia].
  - intros j Hj. rewrite (flat_u E _ (Z.of_nat n)) by (unfold flat; lia). exact (Rb j Hj).
Qed.
End Sound2.
End AsanPlanSound2.

Module AsanNodesMaxVA.
(* AsanNodesMaxVA: the start-up plan's node XMaxVA, the code of AS/AsanMaxVA.v, is sound ([x_sound_maxva]) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape.
Import AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound.
Import AsanNodesAux AsanMaxVA.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma set_reg_unfold12 : forall (cs : acs) n e,
  set_reg cs n e = with_ss cs (mk_ss (s_pc (a_ss cs)) (sr_upd (s_regs (a_ss cs)) n e) (s_know (a_ss cs)) (s_next (a_ss cs))).
Proof. reflexivity. Qed.
Lemma set_reg_with_ss12 : forall (cs : acs) s n e,
  set_reg (with_ss cs s) n e = with_ss cs (mk_ss (s_pc s) (sr_upd (s_regs s) n e) (s_know s) (s_next s)).
Proof. reflexivity. Qed.
Lemma set_pc_with_ss12 : forall (cs : acs) s p,
  set_pc (with_ss cs s) p = with_ss cs (mk_ss p (s_regs s) (s_know s) (s_next s)).
Proof. reflexivity. Qed.

Section NodesMaxVA.
  Variable SEGS : list Segment.
  (* SEGS is the checker's list; the run reads SEGS ++ VSEGS *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Variable A : atable.
  Variable nx0 : nat.
  Variable LIMIT : Z.
  Variable rz : Z.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Variable argH : env -> word -> bool.
  Variable FS0 : Fs.Fs.
  Hypothesis SEGS_wx : wx_segs_nowrap SEGS.
  Hypothesis SEGS_in_hull : forall a : word, in_hull A (bv_unsigned a) = false -> find_segment SEGS (bv_unsigned a) 1 = None.
  Hypothesis HULL_ok : hull_ok A.
  Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Hypothesis Xmv : 0 < x_maxva A /\ x_maxva A + 180 < 2 ^ 64.
  Hypothesis CODE : forall i, (i < 45)%nat ->
    fetch_word SEGS (Z_to_bv 64 (x_maxva A + 4 * Z.of_nat i)) = Some (nth i MAXVA_WORDS W0).

  #[local] Notation Hv := (AsanNodesAux.Hv A).
  #[local] Notation lazy_cover_vis := (AsanNodesAux.lazy_cover_vis SEGS A LIMIT SINV argH FS0 HULL_ok).
  #[local] Notation H_off_segments_vis := (AsanNodesAux.H_off_segments_vis SEGS A SEGS_in_hull).

  Theorem x_sound_maxva : x_stmt SEGS VSEGS A nx0 LIMIT rz SINV argH FS0 XMaxVA.
  Proof using SEGS VSEGS VSEGS_nx A nx0 LIMIT rz SINV argH FS0 SEGS_wx SEGS_in_hull HULL_ok SINV_frame Xmv CODE.
    ltac2:(PinC.pin_clear [@SEGS; @VSEGS; @VSEGS_nx; @A; @nx0; @LIMIT; @rz; @SINV; @argH; @FS0; @SEGS_wx; @SEGS_in_hull;
    @HULL_ok; @SINV_frame; @Xmv; @CODE]).
    intros args cs cs' E R FULL model T HC _ Hn Hk. cbn [node_x] in Hn. unfold summary_maxva in Hn.
    destruct (Z.eqb (x_maxva A) 0 || negb (Z.eqb (pc cs) (x_maxva A)))%bool eqn:Hg; [discriminate|].
    apply orb_false_iff in Hg as [_ Hpc]. apply negb_false_iff in Hpc. apply Z.eqb_eq in Hpc.
    destruct (xlo (kn cs) (reg cs 10)) as [lo|] eqn:Hlo; [|discriminate].
    destruct (xhi (kn cs) (reg cs 10)) as [hi|] eqn:Hhi; [|discriminate].
    destruct (Z.leb TWO46 lo && Z.ltb hi TWO47)%bool eqn:Hb; [|discriminate].
    apply andb_prop in Hb as [Hb1 Hb2]. apply Z.leb_le in Hb1. apply Z.ltb_lt in Hb2.
    injection Hn as <-.
    pose proof (co_know _ _ _ _ _ _ _ _ _ _ _ HC) as HK.
    pose proof (xlo_sound SEGS E _ (kn cs) (reg cs 10) lo HK Hlo) as Xlo.
    pose proof (xhi_sound SEGS E _ (kn cs) (reg cs 10) hi HK Hhi) as Xhi.
    pose proof (reg_sound SEGS A LIMIT SINV argH FS0 E cs R FULL model 10 HC ltac:(lia)) as H10.
    replace (Z_to_bv 5 (Z.of_nat 10)) with (10%bv : bv 5) in H10 by (apply bv_eq; reflexivity).
    assert (Hx10 : 2 ^ 46 <= bv_unsigned (getr R 10%bv) < 2 ^ 47) by (rewrite H10; unfold TWO46, TWO47 in *; lia).
    set (H2 := Hv E cs model).
    set (ms := mkst R (Z_to_bv 64 (pc cs)) FULL (seg_rom (SEGS ++ VSEGS))).
    destruct (maxva_block SEGS (x_maxva A) ltac:(lia) CODE R (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS)) Hx10) as [R' [Hms Hpost]].
    unfold cfg_of. fold ms.
    assert (Hms' : msteps SEGS (restrict H2 ms) (mkst R' (Z_to_bv 64 (x_maxva A + 180)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS)))).
    { unfold ms. rewrite restrict_mkst, Hpc. exact Hms. }
    apply (srz_msteps_restricted_T SEGS H2 (H_off_segments_vis E cs model) SEGS_wx VSEGS VSEGS_nx (allowA A E cs)
             ms _ model T (lazy_cover_vis E cs R FULL model HC) (A_wf_allowA' A E cs)
             (co_minv _ _ _ _ _ _ _ _ _ _ _ HC) (co_halt _ _ _ _ _ _ _ _ _ _ _ HC) Hms').
    intros model' Hinv' Hsame Hclean.
    change (unrestrict H2 (ms_mem ms) (mkst R' (Z_to_bv 64 (x_maxva A + 180)) (mrestrict H2 FULL) (seg_rom (SEGS ++ VSEGS))))
      with (mkst R' (Z_to_bv 64 (x_maxva A + 180)) (munrestrict H2 FULL (mrestrict H2 FULL)) (seg_rom (SEGS ++ VSEGS))).
    rewrite munrestrict_mrestrict.
    specialize (Hk E R' FULL model' (conj (env_agree_refl nx0 E) (env_agree_refl (nxt cs) E))).
    cbn [fold_left MAXVA_POST fst snd] in Hk. unfold MAXVA_LEN in Hk.
    set (cs' := set_pc _ _) in Hk.
    assert (Epc : pc cs' = x_maxva A + 180) by (rewrite <- Hpc; reflexivity).
    unfold cfg_of in Hk. rewrite Epc in Hk.
    apply Hk; [| apply (same_but_materialized_frame _ _ Hsame)].
    subst cs'. rewrite (set_reg_unfold12 cs).
    repeat (rewrite set_reg_with_ss12; cbn [s_pc s_regs s_know s_next mk_ss]).
    rewrite set_pc_with_ss12. cbn [s_pc s_regs s_know s_next mk_ss].
    eapply cs_ok_frame; [exact SINV_frame | exact HC | exact Hsame | exact Hinv' | | reflexivity | exact (co_know _ _ _ _ _ _ _ _ _ _ _ HC) | intros; reflexivity].
    cbn [s_regs mk_ss].
    destruct Hpost as (P10 & P11 & P12 & P13 & P14 & P15 & Pag).
    set (R6 := regupd (regupd (regupd (regupd (regupd (regupd R
                 (Z_to_bv 5 (Z.of_nat 10)) (Z_to_bv 64 0x7fffffffffff))
                 (Z_to_bv 5 (Z.of_nat 11)) (Z_to_bv 64 0xffffffffffffffff))
                 (Z_to_bv 5 (Z.of_nat 12)) (Z_to_bv 64 0x3333333333333333))
                 (Z_to_bv 5 (Z.of_nat 13)) (Z_to_bv 64 0x0f0f0f0f0f0f0f0f))
                 (Z_to_bv 5 (Z.of_nat 14)) (Z_to_bv 64 0x0101010101010101))
                 (Z_to_bv 5 (Z.of_nat 15)) (Z_to_bv 64 0x7fffc00000000000)).
    assert (HR6 : regs_ok E (sr_upd (sr_upd (sr_upd (sr_upd (sr_upd (sr_upd (s_regs (a_ss cs))
                    10 (ELit 0x7fffffffffff)) 11 (ELit 0xffffffffffffffff)) 12 (ELit 0x3333333333333333))
                    13 (ELit 0x0f0f0f0f0f0f0f0f)) 14 (ELit 0x0101010101010101)) 15 (ELit 0x7fffc00000000000)) R6).
    { unfold R6. do 6 (apply regs_ok_set_n; [|lia|rewrite edenot_lit; reflexivity]). exact (co_regs _ _ _ _ _ _ _ _ _ _ _ HC). }
    intros r. rewrite <- (HR6 r). unfold R6.
    replace (Z_to_bv 5 (Z.of_nat 10)) with (10%bv : bv 5) by (apply bv_eq; reflexivity).
    replace (Z_to_bv 5 (Z.of_nat 11)) with (11%bv : bv 5) by (apply bv_eq; reflexivity).
    replace (Z_to_bv 5 (Z.of_nat 12)) with (12%bv : bv 5) by (apply bv_eq; reflexivity).
    replace (Z_to_bv 5 (Z.of_nat 13)) with (13%bv : bv 5) by (apply bv_eq; reflexivity).
    replace (Z_to_bv 5 (Z.of_nat 14)) with (14%bv : bv 5) by (apply bv_eq; reflexivity).
    replace (Z_to_bv 5 (Z.of_nat 15)) with (15%bv : bv 5) by (apply bv_eq; reflexivity).
    Ltac onereg r n P :=
      destruct (bv_eqb r n) eqn:Q;
      [ unfold bv_eqb in Q; apply Z.eqb_eq in Q; apply bv_eq in Q; subst r; rewrite P;
        repeat first [rewrite getr_same by reg_neq_tac | rewrite getr_other by reg_neq_tac]; reflexivity
      | assert (r <> n) by (intros ->; rewrite bv_eqb_refl in Q; discriminate); clear Q ].
    onereg r (15%bv : bv 5) P15. onereg r (14%bv : bv 5) P14. onereg r (13%bv : bv 5) P13.
    onereg r (12%bv : bv 5) P12. onereg r (11%bv : bv 5) P11. onereg r (10%bv : bv 5) P10.
    rewrite !getr_other by assumption. apply Pag; assumption.
  Qed.
End NodesMaxVA.
End AsanNodesMaxVA.
