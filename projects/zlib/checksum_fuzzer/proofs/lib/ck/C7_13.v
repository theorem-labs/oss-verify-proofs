(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_amalloc_tailS.v (release lines
   19-27, 74-79, 83-101, 105-107, 109-111, 117-119, 121-139, 141-436; addresses written as Symbols names), AMallocS.v
   (release lines 23-25, 32-52, 54-69, 71-72, 83-468; addresses written as Symbols names), F_apoison_remap.v (release
   lines 19-33, 35-59), AInstanceM.v (release lines 22, 24-35, 38, 41-44, 46-53, 55-65, 67-70, 72-83, 85-86, 88-97,
   99-128, 130-138, 140-149, 151-161, 163-233, 235-249, 251-292, 294-306, 308-328, 330-425), AMalloc.v (release lines
   28-34), AInstanceF.v (release lines 24, 30-31, 33-34, 36-39, 53-66, 68-88, 90-112, 114-143, 145-151, 153-172,
   174-185, 187-209, 211-228, 230-255, 257-261, 263-270, 274-315, 317-358, 360-361, 363-503, 506-515, 517-521, 523-524,
   526-527, 529-547, 549-556; addresses written as Symbols names);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: CkAKit.v (its Ltac, Tactic Notation,
   Require, Import, Unset and Open Scope lines only), AdlA_comb.v (release lines 17-97), AdlA_zs.v (release lines 19-25,
   27-28, 47-49, 51-52, 54, 56-69, 71-74, 76-107, 109-136, 138-174), AdlA_zt.v (release lines 19-21, 23-29, 31-34,
   36-52, 71-73, 75, 77-80, 82-93, 95-117, 119-151, 161-235, 237-256, 258-262, 264-288), AdlA_zn.v (release lines 19-22,
   24-33, 35-38, 40-47, 49-52, 54-57, 76-78, 80, 82-86, 96-175, 177-226), AdlA_z.v (release lines 36-40, 42-102,
   105-112, 114-133; addresses written as Symbols names), AdlA_closed.v (release lines 8, 10-12), CrcA_zkit.v (release
   lines 21-23, 25-29, 31-41, 43-44, 46-54, 56-57, 78-82, 86-93, 95-102, 104-107, 127-131, 133-145, 147-157, 159-165,
   170-173, 176-178, 180-185, 187-197, 199-207, 209-216; addresses written as Symbols names), CrcA_zbraid.v (release
   lines 33-34, 54, 56-58, 60-65, 67-68, 101-133, 135-173, 175-207, 209-244, 246-278, 280-328; addresses written as
   Symbols names), CrcA_zbloop.v (release lines 33-34, 39, 41-43, 45-69, 71-76, 78-104; addresses written as Symbols
   names), CrcA_zkit2.v (release lines 18-32, 34-36, 52-53, 55-56, 58-59, 61-76, 78-86, 88-89, 91-92; addresses written
   as Symbols names), CrcA_zentry.v (release lines 35-38, 40-112, 114-170, 172-215; addresses written as Symbols names),
   CrcA_zlast.v (release lines 34-37, 119-122, 124-126, 128-130, 132-137, 139-140, 142-143, 158-183, 202-209, 211-218,
   220-227, 229-250, 252-267, 270-286; addresses written as Symbols names), CrcA_ztail.v (release lines 33-36, 38-51,
   53-66, 68-115, 117-135; addresses written as Symbols names); the Requires of APoisonR_iface, CkAShadow and CkATables
   removed, as other Requires of this file already load them (the Imports of APoisonR_iface, CkAShadow and CkATables
   kept); in the 20 modules made from release files, these sentences that the release texts do not have: 63 Local
   redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of ZArithSel
   (a Require of ZArithSel in 17 of the 20 modules); 100 Local redefinitions that set the tactic hooks addr_diff,
   transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C7_1.v; 51 other Local redefinitions, of transport_chunks,
   zify_convert_to_euclidean_division_equations_flag and zify_pre_extra, each with the body that a release file gives
   that tactic (19 of them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification in 14 modules; Proof using lines on 99 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which
   clears from the proof's context the section variables that its list does not name, but not one that the goal depends
   on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, a name written with a
   longer module path in front (ASec.granules_eq as C7_11.ASec.granules_eq); in those modules, besides the Requires of
   ZArithSel, 175 Require, Import and Export sentences that the release texts do not have (73 Import sentences of
   modules of the merged ck/ files (for example Import C7_1.ABase); 61 release sentences with some of their names only;
   3 Requires of lib/Symbols.v; 30 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABytes
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ADepot_iface
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ARep); 8 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ABytes ADepot_iface ARep)), in
   place of 31 of theirs; in the 20 modules made from release files, against the release texts, leaving out changes only
   of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Local Set
   and Unset Keyed Unification lines): 1 new or changed proof, in the module AdlA_comb; besides the cited lines, the
   modules with cited lines copy word for word these lines of the same release files (each release line counted once):
   145 lines of Require and Import sentences; 218 lines of Section, Variable, Variables, Hypothesis and End sentences; 2
   lines of Let definitions; 20 lines of Set and Unset sentences; 17 lines of Open Scope sentences; and 228 lines of
   Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 8 release lines
   whose only change is white space (line breaks or indentation), and 13 whose only change, apart from white space, is
   that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 38 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 17 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C7_12.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::= C7_3.AKit2.addr_diff_of_c7_3 E A.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module F_amalloc_tailS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells Exec MachineStepsAndNumberGoals Frame Arr Tac ITree Nodes Decode InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF StepF ExecF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ABytes AsanRuntimeState.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABytes
  AsanRuntimeState.ADepot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface
  AsanRuntimeState.ARep.
Import C7_1.ARep.
Import AsanRuntimeState.ARepKit AsanRuntimeState.ARepFrame.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts
  APrimFacts.
Import C7_5.ASecFacts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_apoison.
Import C7_1.F_apoison C7_12.F_rsrvshadow C7_12.F_alarge C7_4.F_aalloc C7_4.F_aalloc2g C7_1.F_aalloc_s C7_4.F_aalloc3g
  C7_3.F_amalloc_iseg C7_5.F_amalloc_icpt C7_10.F_aalloc2s C7_5.F_aalloc3s.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
Local Ltac transport_after_call segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
Section CANSEC1.
Context {rc : runConstT}.
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ 6254592 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof using . ltac2:(PinC.pin_clear []). intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1];
  lia. Qed.
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ 2148232704 <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Local Lemma premap_cells_frame_b : forall m m' W, premap_cells m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) W -> premap_cells m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' W (R1 & R2 & R3 & R4 & R5 & R6 & R7) MU WM HW. unfold AIMG_HI, AIMG_LO in HW.
  assert (D : forall A k, 0 <= k -> 0x10000 <= A -> A + k <= 0x5f7000 -> disjoint_from W A k).
  { clear -HW. intros A k Hk HA0 HA. induction W as [|[lo hi] W IH]; cbn; [exact I|]. inversion HW; subst. cbn in *. split; [lia| apply IH; assumption]. }
  unfold premap_cells. repeat lazymatch goal with |- _ /\ _ => split end;
    first [ apply premap_canary_any
          | (eapply rw_cells_transport; [eassumption | exact MU | exact WM | cbn; apply D; lia]) ].
Qed.
Lemma skipn_repeat {A} (x : A) : forall k n, skipn k (repeat x n) = repeat x (n - k).
Proof using . ltac2:(PinC.pin_clear []). induction k as [|k IH]; intros [|n]; cbn; try reflexivity. apply IH. Qed.
Lemma zeros16_hdr : forall m A, fill_at m A 16 0 ->
  rw_cells asegs m A [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Proof using . ltac2:(PinC.pin_clear []). intros m A H. eapply rw_cells_recast; [exact H | cbn; tauto | vm_compute;
  reflexivity | reflexivity]. Qed.
Lemma fill_cut : forall m A len k v, fill_at m A len v -> 0 <= k <= len ->
  fill_at m A k v /\ fill_at m (A + k) (len - k) v.
Proof using . ltac2:(PinC.pin_clear []). intros m A len k v H HK. replace len with (k + (len - k)) in H by lia. apply
  fill_split in H; [exact H| lia| lia]. Qed.
Section WithDepot.
Variable DI : ADepotIface.
Hypothesis PR : poison_remap_stmt.
Notation mallocS_W L sp t a ms :=
  ([(bv_unsigned sp - 4096, bv_unsigned sp); (t + 2800, t + 3168); (a + 4096, a + ms); (shad a + 512, shad a + ms / 8);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) (only parsing).
Definition malloc_postS (L : alayout) (RNG : footprint) (sp : word) (n t a ms nsec lo : Z) (m : amem)
    (RNG' : footprint) (m' : amem) (id : Z) (sj' : list word) : Prop :=
  let AB := a + 4096 in let UB := a + 6144 in
     fp_le RNG RNG'
  /\ munch (mallocS_W L sp t a ms) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
  /\ stk asegs m' lo (bv_unsigned sp)
  /\ 0 < id < 2^31
  /\ u64arr asegs m' (t + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells asegs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 nsec)]
  /\ junk_at m' (a + 32) (4096 - 32)
  /\ rw_cells asegs m' AB [C8 (Z_to_bv 64 0xCC6E96B9CC6E96B9); C8 (Z_to_bv 64 (UB + -16))]
  /\ junk_at m' (AB + 16) (2048 - 32)
  /\ rw_cells asegs m' (UB + -16) [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 17); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)]
  /\ rw_cells asegs m' UB [CB (Z.to_nat n) (repeat (Z_to_bv 8 0xbe) (Z.to_nat (Z.min n 4096)) ++ repeat (Z_to_bv 8 0) (Z.to_nat n - Z.to_nat (Z.min n 4096)))]
  /\ junk_at m' (UB + n) (ms - 6144 - n)
  /\ fill_at m' (shad a) 768 0xfa
  /\ rw_cells asegs m' (shad UB) [CB (Z.to_nat (granules n)) (block_shadow_bytes n)]
  /\ fill_at m' (shad UB + granules n) (ms / 8 - 768 - granules n) 0xfa
  /\ ADEPOT DI L m' /\ poison_cells m' /\ premap_cells m'.
Lemma malloc_tail_sec : forall (L : alayout) RNG (R : Type) (k : AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp spA : word) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s0A s1A s2A s3A s4A s5A s0i : word)
    (F : bvmap 5 word) fc (m : amem)
    (n t a ms nsec SB lo sz : Z) (fr0 junk2 : list byte) (tb : list word) (tr : list Z),
  let ctx := al_ctx L in let AB := a + 4096 in let UB := a + 6144 in let size := needed_size n in
  bv_unsigned spA = bv_unsigned sp - 2144 ->
  stk asegs m lo (bv_unsigned sp - 2272) -> ATOP <= lo -> lo <= bv_unsigned sp - 4096 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  1 <= n <= AREQMAX -> is_primary n = false -> ms = sec_map_size n ->
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= t \/ t + 4096 <= a) -> (a + ms <= ctx \/ ctx + 65536 <= a) ->
  (a + ms <= al_nodes L \/ al_nodes L + 1048576 <= a) -> (a + ms <= al_store L \/ al_store L + 8388608 <= a) ->
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec);
                      CB (Z.to_nat (4096 - 32)) (repeat (Z_to_bv 8 0) (Z.to_nat (4096 - 32)))] ->
  rw_cells asegs m AB [CB (Z.to_nat (ms - 4096)) (repeat (Z_to_bv 8 0) (Z.to_nat (ms - 4096)))] ->
  fill_at m (shad a) 512 0xfa -> fill_at m (shad a + 512) (size / 8) 0 -> fill_at m (shad a + 512 + size / 8) (ms / 8 - 512 - size / 8) 0xfa ->
  poison_cells m -> premap_cells m -> (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p55 [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL8instanceE_p20 [C8 (Z_to_bv 64 SB)] -> rw_cells asegs m
    Symbols.Asan.s__ZN6__asanL8instanceE_p40 [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64
    0); C4 (Z_to_bv 64 0xbe)] ->
  rw_cells asegs m 0x9a3e0 [C8 (Z_to_bv 64 0x10)] -> rw_cells asegs m 0x5d49a0 [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m Symbols.Asan.s__ZN11__sanitizerL7MFHooksE [C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells asegs m
    Symbols.Asan.s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  rw_cells asegs m (ctx + 8) [C4 (Z_to_bv 64 0)] -> rw_cells asegs m t [C8 (Z_to_bv 64 ctx)] ->
  (exists sj, u64arr asegs m (t + 2800) sj /\ length sj = 46%nat) ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> sclr ctx 65536 ->
  iclr t 4096 -> t + 4096 <= ATOP -> sclr t 4096 ->
  (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  (t + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= t) -> (t + 4096 <= al_store L \/ al_store L + 8388608 <= t) ->
  (ctx + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= ctx) -> (ctx + 4096 <= al_store L \/ al_store L + 8388608 <= ctx) ->
  sclr (al_nodes L) 1048576 -> al_nodes L + 1048576 <= ATOP -> sclr (al_store L) 8388608 -> al_store L + 8388608 <= ATOP ->
  rw_cells asegs m (bv_unsigned sp - 2272)
     [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5A;
      C8 s4A; C8 s3A; C8 s2A; C8 s1A; C8 s0A; C8 (Z_to_bv 64
        Symbols.Asan.s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c)] ->
  rw_cells asegs m (bv_unsigned sp + -2144) [C8 s0i; C8 (Z_to_bv 64 Symbols.Asan.s____interceptor_malloc_p134)] ->
  rw_cells asegs m (bv_unsigned sp + -2128) [C8 (Z_to_bv 64 (bv_unsigned sp + -2128 + 16)); C8 (Z_to_bv 64 sz)] ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr asegs m (bv_unsigned sp + -2128 + 16) tb -> length tb = 255%nat ->
  map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = AMALLOC_PC :: tr ->
  In (AMALLOC_PC :: tr) (al_U L) -> bv_unsigned sp < 2^47 ->
  rw_cells asegs m (bv_unsigned sp + -72) [C8 sp; CB 8 junk2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ADEPOT DI L m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 ->
  rng RNG a ms -> rng RNG (shad a) (ms / 8) ->
  AIMG_HI <= al_nodes L -> AIMG_HI <= al_store L ->
  (forall RNG' m' id sj' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
     malloc_postS L RNG sp n t a ms nsec lo m RNG' m' id sj' ->
     implS asegs RNG' (aembed ATOP k) (epostF Q)
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 UB) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (poison0 UB (Z.land n (Z.lnot 7)) k)) (epostF Q)
    (MS (mkR (Z_to_bv 64
      Symbols.Asan.s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0) (Z_to_bv
      64 (bv_unsigned spA + -128)) gp tp t0 t1 t2
             (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 AB) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 8) (Z_to_bv 64 size) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
             (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 t) (Z_to_bv 64 1)
             t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.Asan.s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0) fc
          None m (seg_rom asegs)).
Proof using rc DI PR. ltac2:(PinC.pin_clear [@rc; @DI; @PR]).
  intros until tr. cbv zeta.
  intros HspA ST CEIL LO MI TP N PRIM HMS AAL ALO AHI DJSB SB0 SBH DJT DJC DJN DJS
         HDRP ZB SHF1 SHZ SHF2 PC PMC RELRO PP I32 I64 FLG HK MCS CF34 TI TK T88 TSD CT CX8 TT0 [sj [STATS LSJ]]
         CX0 CX1 CXS T0 T1 TS CT2 DTN DTS DCN DCS N0 N1 R0 R1 FRa FR16 SS SZ SZB TB LTB TRF TRU S47 FRS DEP
         RIMG RSTK RCTX RT RNO RST RA RSA NI SI KONT. band_lin.
  pose proof (sec_facts n N PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB). rewrite <- HMS in MSE, MSR, MSM, MSB.
  unfold AIMG_HI, AINSTANCE, ATP88, ATSD, AMALLOC_PC in *.
  word_range sp SPR.
  assert (SG : shad (a + 4096) = shad a + 512 /\ shad (a + 6144) = shad a + 768
               /\ 0 <= shlen (n - n mod 8) <= granules n /\ granules n <= shlen (n - n mod 8) + 1
               /\ shlen (n - n mod 8) = (n - n mod 8) / 8 /\ granules n = (n + 7) / 8
               /\ needed_size n / 8 = 512 + granules n
               /\ granules n = shlen (n - n mod 8) + (if n mod 8 =? 0 then 0 else 1)
               /\ shlen n = shlen (n - n mod 8)).
  { unfold granules. rewrite !shad_div, !shlen_div. unfold ASHOFF. rewrite NSE, RSE.
    repeat split; try (clear -AAL N; Z.div_mod_to_equations; lia).
    all: destruct (Z.eqb_spec (n mod 8) 0) as [E8|E8]; clear -AAL N E8; Z.div_mod_to_equations; lia. }
  destruct SG as (SG1 & SG2 & SG5 & SG6 & SG8 & SG9 & SGN & SGG & SGS).
  pose proof (ablk_lin _ _ ALO) as (ALO1 & AZ0 & _ & _). unfold AIMG_HI in ALO1, NI, SI.
  destruct (ablk_int _ _ ALO) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd).
  destruct (ablk_shad_int _ _ ALO ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSB; lia)) as (kS & ASD & ASDa & ASDb & SHB1 & SHB2).
  destruct (sclr_int _ _ TS ltac:(clear -T0; lia) ltac:(clear -T1; lia)) as (kT & TBND & TBNDa & TBNDb). destruct (sclr_int _ _ CXS ltac:(clear -CX0; lia) ltac:(clear -CX1; lia)) as (kC & CBND & CBNDa & CBNDb).
  destruct (sclr_int _ _ N0 ltac:(clear -NI; lia) ltac:(clear -N1; lia)) as (kN & NBND & NBNDa & NBNDb). destruct (sclr_int _ _ R0 ltac:(clear -SI; lia) ltac:(clear -R1; lia)) as (kR & SBND & SBNDa & SBNDb).
  assert (MS8 : 9216 <= ms / 8 /\ 6144 + n <= ms) by (clear -MSB MSR NSE RSR; Z.div_mod_to_equations; lia). destruct MS8 as [MS8 MS6].
  box DJT. box DJC. box DJN. box DJS. box DTN. box DTS. box DCN. box DCS. box CT2. box DJSB.
  pose proof HDRP as HP0. rw_split HP0 4%nat HDR4 PGJ.
  replace (a + Z.of_nat (cells_size [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 nsec)])) with (a + 32) in PGJ by (cbn; lia).
  assert (ZBF : fill_at m (a + 4096) (ms - 4096) 0) by exact ZB. clear ZB.
  destruct (fill_cut m (a + 4096) (ms - 4096) 16 0 ZBF ltac:(clear -MSR NSE RSR N; lia)) as [ZAB Z1].
  destruct (fill_cut m (a + 4096 + 16) (ms - 4096 - 16) 2016 0 Z1 ltac:(clear -MSR NSE RSR N; lia)) as [ZJ1 Z2]. clear Z1.
  replace (a + 4096 + 16 + 2016) with (a + 6128) in Z2 by lia.
  destruct (fill_cut m (a + 6128) (ms - 4096 - 16 - 2016) 16 0 Z2 ltac:(clear -MSR NSE RSR N; lia)) as [ZH Z3]. clear Z2.
  replace (a + 6128 + 16) with (a + 6144) in Z3 by lia.
  destruct (fill_cut m (a + 6144) (ms - 4096 - 16 - 2016 - 16) n 0 Z3 ltac:(clear -MSR NSE RSR N; lia)) as [ZU ZT]. clear Z3.
  replace (ms - 4096 - 16 - 2016 - 16 - n) with (ms - 6144 - n) in ZT by lia.
  pose proof (zeros16_hdr m (a + 6128) ZH) as HDR. clear ZH.
  destruct (c8c8_of_junk m (a + 4096) (fill_is_junk _ _ _ _ ZAB)) as (j1 & j2 & LH).
  rewrite SGN in SHZ, SHF2.
  destruct (fill_cut m (shad a + 512) (512 + granules n) 256 0 SHZ ltac:(clear -SG5; lia)) as [SHL S1]. clear SHZ.
  replace (shad a + 512 + 256) with (shad (a + 6144)) in S1 by (rewrite SG2; lia).
  destruct (fill_cut m (shad (a + 6144)) (512 + granules n - 256) (shlen (n - n mod 8)) 0 S1 ltac:(clear -SG5 SG6; lia)) as [SHU S2]. clear S1.
  destruct (fill_cut m (shad (a + 6144) + shlen (n - n mod 8)) (512 + granules n - 256 - shlen (n - n mod 8)) (granules n - shlen (n - n mod 8)) 0 S2
              ltac:(clear -SG5 SG6; lia)) as [SHP S3]. clear S2.
  replace (shad (a + 6144) + shlen (n - n mod 8) + (granules n - shlen (n - n mod 8))) with (shad (a + 6144) + granules n) in S3 by lia.
  assert (SHT : junk_at m (shad (a + 6144) + granules n) (ms / 8 - 768 - granules n)).
  { replace (ms / 8 - 768 - granules n) with ((512 + granules n - 256 - shlen (n - n mod 8) - (granules n - shlen (n - n mod 8))) + (ms / 8 - 512 - (512 + granules n)))
      by (clear -SG5 SG6; lia).
    apply junk_merge; [apply (fill_is_junk _ _ _ 0); exact S3 | apply (fill_is_junk _ _ _ 0xfa) | clear -SG5 SG6; lia | clear -SG5 SG6 MSE MSM SGN NSE RSE N; Z.div_mod_to_equations; lia].
    replace (shad (a + 6144) + granules n + (512 + granules n - 256 - shlen (n - n mod 8) - (granules n - shlen (n - n mod 8))))
      with (shad a + 512 + (512 + granules n)) by (rewrite SG2; clear -SG5 SG6; lia). exact SHF2. }
  clear S3 SHF2.
  assert (SHP1 : n mod 8 <> 0 -> rw_cells asegs m (shad (a + 6144) + shlen (n - n mod 8)) [C1 (Z_to_bv 8 0)]).
  { intros NE. apply c1_of_fill; [lia|]. rewrite SGG in SHP. destruct (Z.eqb_spec (n mod 8) 0) as [E|_]; [exfalso; exact (NE E)|].
    replace (shlen (n - n mod 8) + 1 - shlen (n - n mod 8)) with 1 in SHP by lia. exact SHP. }
  clear SHP.
  rewrite <- SG1 in SHL.
  replace (bv_unsigned sp - 2272) with (bv_unsigned spA + -128) in ST, FRa by lia.
  eapply (allocBC_sec DI PR L RNG R k Q spA gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m n (bv_unsigned sp +
    -2128) t a ms nsec SB lo sz Symbols.Asan.s____interceptor_malloc_pc8 tb tr fr0
            (Z_to_bv 64 Symbols.Asan.s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c) s0A s1A s2A
              s3A s4A s5A s6 s7 s8 s9 s10 s11).
  all: try lazymatch goal with
       | |- forall _, _ => idtac
       | |- stk _ _ _ _ => exact ST
       | |- mem_inv _ _ => exact MI
       | |- poison_cells _ => exact PC
       | |- premap_cells _ => exact PMC
       | |- ADEPOT _ _ _ => exact DEP
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- u64arr _ _ _ _ => exact TB
       | |- _ \/ _ => first [unboxed DJSB | unboxed DJT | unboxed DJC | unboxed DJN | unboxed DJS | unboxed CT2]
       | |- exists junk, _ => exact SHT
       | |- ~ _ -> _ => exact SHP1
       | |- rw_cells _ _ (shad (_ + 4096)) _ => exact SHL
       | |- rw_cells _ _ (shad (_ + 6144)) _ => exact SHU
       | |- rw_cells _ _ (_ + 6128) _ => exact HDR
       | |- rw_cells _ _ _ [C8 _; C8 _; C8 _; C8 _] => exact HDR4
       | |- rng _ _ _ => solve_rng
       | |- is_primary _ = _ => exact PRIM
       | |- _ = sec_map_size _ => exact HMS
       end.
  all: try eassumption.
  all: try (rewrite ?HspA; unfold AIMG_HI; clear -HspA SPR CEIL LO N AAL ALO AHI SB0 SBH CX0 CX1 CXS T0 T1 TS N0 N1 R0 R1 SZB S47 MSB ALO1 NBND NBNDa NBNDb NI SBND SBNDa SBNDb SI TBND TBNDa TBNDb CBND CBNDa CBNDb; lia).
  all: match goal with |- forall _, _ => idtac | |- ?G => idtac "REMBC" G end.
  intros RNG' m2 id rax t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b s6b t3b t4b t5b t6b PB IDR.
  unfold allocBC_postS in PB.
  destruct PB as (id_ & raB & t0_ & t1_ & t2_ & a0_ & a1_ & a2_ & a3_ & a4_ & a5_ & a6_ & a7_ & s6_ & t3_ & t4_ & t5_ & t6_
                  & EMS & FPLE & MUb & WMb & MIb & STb & IDR_ & HDRb & SHFb & SHUb & SHPb & SHTb & DEPb & PCb & PMCb).
  clear EMS IDR id. rename id_ into id. rename IDR_ into IDR.
  rewrite ?HspA in MUb.
  replace (Z_to_bv 64 (a + 6128)) with (Z_to_bv 64 (a + 6144 + -16)) by (f_equal; lia).
  replace (a + 6128) with (a + 6144 + -16) in HDRb by lia.
  pose proof (hdr_b1_mid_range 0 ltac:(lia)) as B1M.
  assert (RSTK' : rng RNG' lo (bv_unsigned sp - lo)) by (eapply rng_fp_le; [exact FPLE| exact RSTK]).
  assert (RIMG' : rng_aimg RNG') by (eapply rng_fp_le; [exact FPLE| exact RIMG]).
  assert (RCTX' : rng RNG' (al_ctx L) 4096) by (eapply rng_fp_le; [exact FPLE| exact RCTX]).
  assert (RT' : rng RNG' t 4096) by (eapply rng_fp_le; [exact FPLE| exact RT]).
  assert (RA' : rng RNG' a ms) by (eapply rng_fp_le; [exact FPLE| exact RA]).
  xport FRa MUb WMb ltac:(lia).
  xport STATS MUb WMb ltac:(ub DJT; ub DTN; ub DTS; first [ clear -CEIL LO N LSJ T0 T1 RSE NSE MSE SHB1 SHB2 TBNDa TBNDb Y Y0 Y1; lia | lia_keep3 ]).
  xport TI MUb WMb ltac:(lia). xport TK MUb WMb ltac:(lia). xport T88 MUb WMb ltac:(lia). xport TSD MUb WMb ltac:(lia).
  xport CT MUb WMb ltac:(ub DJC; ub DCN; ub DCS; lia_keep3).
  xport FLG MUb WMb ltac:(lia). xport HK MUb WMb ltac:(lia). xport MCS MUb WMb ltac:(lia). xport CF34 MUb WMb ltac:(lia).
  pose proof PCb as PC'. destruct PC' as (GOT & GOT80 & REAL & PC4 & PC5 & PC6 & PC7).
  assert (ZU2 : fill_at m2 (a + 6144) n 0).
  { eapply fill_frame; [exact ZU | exact MUb | exact WMb |]. intros _. cbn [disjoint_from fst snd]. ub DJN; ub DJS.
    clear -HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Y Y0 SHB1 SHB2 MS8 MS6 ALO1 ASD ASDa ASDb SG1 SG2. dlia. }
  xport FR16 MUb WMb ltac:(lia). xport SS MUb WMb ltac:(lia). xport FRS MUb WMb ltac:(lia).
  xport TB MUb WMb ltac:(rewrite LTB; lia).
  assert (LH2 : 16 < rz_size n -> rw_cells asegs m2 (a + 4096) [C8 j1; C8 j2]).
  { intros _. xport LH MUb WMb ltac:(ub DJN; ub DJS; clear -HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Y Y0 SHB1 SHB2 MS8 MS6 ALO1 ASD ASDa ASDb SG1 SG2; dlia). exact LH. }
  clear LH.
  xport HDR4 MUb WMb ltac:(ub DJN; ub DJS; clear -HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Y Y0 SHB1 SHB2 MS8 MS6 ALO1 ASD ASDa ASDb SG1 SG2; dlia).
  xport PGJ MUb WMb ltac:(ub DJN; ub DJS; clear -HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Y Y0 SHB1 SHB2 MS8 MS6 ALO1 ASD ASDa ASDb SG1 SG2; dlia).
  assert (ZJ2 : fill_at m2 (a + 4096 + 16) 2016 0).
  { eapply fill_frame; [exact ZJ1 | exact MUb | exact WMb |]. intros _. cbn [disjoint_from fst snd]. ub DJN; ub DJS.
    clear -HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Y Y0 SHB1 SHB2 MS8 MS6 ALO1 ASD ASDa ASDb SG1 SG2. dlia. }
  assert (ZT2 : fill_at m2 (a + 6144 + n) (ms - 6144 - n) 0).
  { eapply fill_frame; [exact ZT | exact MUb | exact WMb |]. intros Hp. cbn [disjoint_from fst snd]. ub DJN; ub DJS.
    clear -HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Y Y0 Hp SHB1 SHB2 MS8 MS6 ALO1 ASD ASDa ASDb SG1 SG2. dlia. }
  assert (SHF12 : fill_at m2 (shad a) 512 0xfa).
  { eapply fill_frame; [exact SHF1 | exact MUb | exact WMb |]. intros _. cbn [disjoint_from fst snd]. ub DJN; ub DJS.
    clear -HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Y Y0 N0 R0 SHB1 SHB2 MS8 MS6 ALO1 ASD ASDa ASDb NBND NBNDa NBNDb NI SBND SBNDa SBNDb SI SG1 SG2. dlia. }
  clear ZU ZJ1 ZT SHF1 SHL SHU SHP1 SHT HDR HDRP.
  iprefix.
  eapply evtF_cut.
  { eapply (allocD_sec L RNG' spA gp tp F fc m2 n t (a + 4096) (a + 6144) lo 0 (hdr_b1_mid 0) id (bv_unsigned sp + -2128) sj
              (repeat (Z_to_bv 8 0) (Z.to_nat n)) j1 j2 fr0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact STb
         | |- mem_inv _ _ => exact MIb
         | |- @eq word _ _ => first [reflexivity | exact TP]
         | |- u64arr _ _ _ _ => exact STATS
         | |- _ \/ _ => ub DJT; clear -Y N MSR NSE RSR; lia
         | |- rng _ _ _ => solve_rng
         | |- _ -> rw_cells _ _ _ _ => exact LH2
         | |- rw_cells _ _ (_ + 152) _ => exact CT
         | |- rw_cells _ _ (_ + -16) _ => exact HDRb
         | |- rw_cells _ _ (_ + 6144) [CB _ _] => exact ZU2
         | |- is_primary _ = _ => exact PRIM
         | |- _ = _ + rz_size _ => rewrite RZ; lia
         | |- _ mod 16 = 0 => clear -AAL; Z.div_mod_to_equations; lia
         end.
    all: try eassumption.
    all: try (eapply ablk_sub; [exact ALO | clear; lia | clear -N MSR NSE RSR MSB; lia]).
    all: try (rewrite ?HspA; unfold AIMG_HI; clear -HspA SPR CEIL LO N AAL ALO AHI CX0 CX1 CXS T0 T1 TS N0 N1 R0 R1 S47 MSB MSR NSE RSR B1M IDR ALO1 NBND NBNDa NBNDb NI SBND SBNDa SBNDb SI TBND TBNDa TBNDb CBND CBNDa CBNDb; lia).
    all: match goal with |- ?G => idtac "REMD" G end. }
  cbv beta. intros ms3 PD. unfold allocD_postG in PD.
  destruct PD as (t0d & t1d & t2d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & m3 & sj3
                  & -> & MUd & WMd & MId & STd & STATSd & LSJd & UFd & HDRd & LHd).
  rewrite ?HspA in MUd.
  specialize (LHd ltac:(rewrite RZ; lia)).
  xport FR16 MUd WMd ltac:(lia). xport SS MUd WMd ltac:(lia). xport FRS MUd WMd ltac:(lia). xport TB MUd WMd ltac:(rewrite LTB; lia).
  xport HDR4 MUd WMd ltac:(ub DJT; clear -Y HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR RZ RSR NSE MSR ALO1; lia_keep1).
  xport PGJ MUd WMd ltac:(ub DJT; clear -Y HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR RZ RSR NSE MSR ALO1; lia_keep1).
  assert (ZJ3 : fill_at m3 (a + 4096 + 16) 2016 0).
  { eapply fill_frame; [exact ZJ2 | exact MUd | exact WMd |]. intros _. cbn [disjoint_from fst snd]. ub DJT.
    clear -Y HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR ALO1. dlia. }
  assert (ZT3 : fill_at m3 (a + 6144 + n) (ms - 6144 - n) 0).
  { eapply fill_frame; [exact ZT2 | exact MUd | exact WMd |]. intros Hp. cbn [disjoint_from fst snd]. ub DJT.
    clear -Y HspA SPR CEIL LO N AAL ALO AHI MSB MSR NSE RSR Hp ALO1. dlia. }
  assert (SHF13 : fill_at m3 (shad a) 512 0xfa).
  { eapply fill_frame; [exact SHF12 | exact MUd | exact WMd |]. intros _. cbn [disjoint_from fst snd].
    clear -HspA SPR CEIL LO N ALO TS SHB1 SHB2 MS8 ALO1 ASD ASDa ASDb TBND TBNDa TBNDb MS6 MSB SG1 SG2. dlia. }
  assert (SHFb3 : fill_at m3 (shad a + 512) 256 0xfa).
  { eapply fill_frame; [exact SHFb | exact MUd | exact WMd |]. intros _. cbn [disjoint_from fst snd].
    clear -HspA SPR CEIL LO N ALO TS SHB1 SHB2 MS8 ALO1 ASD ASDa ASDb TBND TBNDa TBNDb MS6 MSB SG1 SG2. dlia. }
  assert (SGX : shad (a + 6144) + granules n + (ms / 8 - 768 - granules n) <= 0x10007fff8000 /\ 0 <= ms / 8 - 768 - granules n)
    by (rewrite SG2; clear -SHB2 SG9 MSR NSE RSE N; Z.div_mod_to_equations; lia).
  destruct SGX as [SGX1 SGX2].
  xport SHUb MUd WMd ltac:(clear -HspA SPR CEIL LO N ALO TS SHB1 SGX1 SGX2 SG5 SG6 ALO1 ASD ASDa ASDb TBND TBNDa TBNDb MS6 MSB SG1 SG2; dlia).
  assert (SHPd : n mod 8 <> 0 -> rw_cells asegs m3 (shad (a + 6144) + shlen (n - n mod 8)) [C1 (Z_to_bv 8 (n mod 8))]).
  { intros NE. specialize (SHPb NE). xport SHPb MUd WMd ltac:(clear -HspA SPR CEIL LO N ALO TS SHB1 SGX1 SGX2 SG5 SG6 ALO1 ASD ASDa ASDb TBND TBNDa TBNDb MS6 MSB SG1 SG2; dlia). exact SHPb. }
  assert (SHTd : fill_at m3 (shad (a + 6144) + granules n) (ms / 8 - 768 - granules n) 0xfa).
  { eapply fill_frame; [exact SHTb | exact MUd | exact WMd |]. intros Hp. cbn [disjoint_from fst snd].
    clear -HspA SPR CEIL LO N ALO TS SHB1 SGX1 SGX2 SG5 SG6 Hp ALO1 ASD ASDa ASDb TBND TBNDa TBNDb MS6 MSB SG1 SG2. dlia. }
  assert (DEPd : ADEPOT DI L m3).
  { eapply (adi_frame DI); [exact DEPb | exact MUd | exact WMd |].
    repeat (apply Forall_cons; [cbn [fst snd]; intros x Hx; ub DTN; ub DTS; ub DJN; ub DJS; clear -Y Y0 Y1 Y2 Hx HspA SPR CEIL LO N AAL ALO AHI MSB MS6 T0 TS T1 N0 N1 R0 R1 ALO1 NBND NBNDa NBNDb NI SBND SBNDa SBNDb SI TBND TBNDa TBNDb; lia|]). apply Forall_nil. }
  assert (PCd : poison_cells m3).
  { eapply poison_cells_frame_b; [exact PCb | exact MUd | exact WMd |].
    repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI, AIMG_LO; clear -HspA SPR CEIL LO T0 ALO ALO1; lia|]). apply Forall_nil. }
  assert (PMCd : premap_cells m3).
  { eapply premap_cells_frame_b; [exact PMCb | exact MUd | exact WMd |].
    repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI, AIMG_LO; clear -HspA SPR CEIL LO T0 ALO ALO1; lia|]). apply Forall_nil. }
  clear SHF12 SHFb ZJ2 ZT2 ZU2 SHPb SHTb DEPb PCb PMCb.
  replace (ret_pc (Z_to_bv 64 Symbols.Asan.s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c)) with
    (Z_to_bv 64 Symbols.Asan.s__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE_p2c) by (symmetry; apply
    ret_pc_even; [lia|reflexivity]).
  assert (EspA : spA = Z_to_bv 64 (bv_unsigned sp + -2144)).
  { enough (E : Z_to_bv 64 (bv_unsigned spA) = Z_to_bv 64 (bv_unsigned sp + -2144)) by (rewrite Z_to_bv_bv_unsigned in E; exact E).
    apply Z_to_bv_eqm. rewrite HspA. zeq. }
  rewrite EspA. rewrite HspA in STd. replace (bv_unsigned sp - 2144) with (bv_unsigned sp + -2144) in STd by lia.
  apply rw_cells_of_u64arr in TB. rewrite LTB in TB.
  eapply evtF_mono.
  { eapply (icptC_spec RNG' sp gp tp); [exact STd | atop_facts; lia | lia | exact MId | atop_facts; lia | exact FR16
      | eexists; split; [exact SS | reflexivity]
      | eexists; split; [replace (bv_unsigned sp + -2112) with (bv_unsigned sp + -2128 + 16) by lia; exact TB | reflexivity]
      | exact FRS | exact RIMG' | solve_rng ]. }
  cbv beta. intros ms5 PCC. destruct PCC as (m5 & -> & MUc & WMc & MIc & STc).
  xport STATSd MUc WMc ltac:(exact I). xport HDRd MUc WMc ltac:(exact I). xport UFd MUc WMc ltac:(exact I). xport LHd MUc WMc ltac:(exact I).
  xport HDR4 MUc WMc ltac:(exact I). xport PGJ MUc WMc ltac:(exact I). xport SHUb MUc WMc ltac:(exact I).
  assert (SHP5 : n mod 8 <> 0 -> rw_cells asegs m5 (shad (a + 6144) + shlen (n - n mod 8)) [C1 (Z_to_bv 8 (n mod 8))]).
  { intros NE. specialize (SHPd NE). xport SHPd MUc WMc ltac:(exact I). exact SHPd. }
  assert (F5 : forall A l v, fill_at m3 A l v -> fill_at m5 A l v).
  { intros A l v H. eapply fill_frame; [exact H | exact MUc | exact WMc | intros _; exact I]. }
  assert (DEP5 : ADEPOT DI L m5). { eapply (adi_frame DI); [exact DEPd | exact MUc | exact WMc | apply Forall_nil]. }
  assert (PCX5 : poison_cells m5). { eapply poison_cells_frame; [exact PCd | exact MUc | exact WMc | apply Forall_nil]. }
  assert (PMC5 : premap_cells m5). { eapply premap_cells_frame; [exact PMCd | exact MUc | exact WMc | apply Forall_nil]. }
  assert (MU : munch (mallocS_W L sp t a ms) m m5).
  { eapply munch_trans; [| eapply munch_weaken; [| exact MUc]].
    eapply munch_trans; [| eapply munch_weaken; [| exact MUd]].
    eapply munch_weaken; [| exact MUb].
    all: unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq HspA MSR NSE RSR N SG9 SG5; lia. }
  assert (WM : wmono asegs m m5).
  { eapply wmono_trans; [exact WMb|]. eapply wmono_trans; [exact WMd| exact WMc]. }
  eapply KONT. unfold malloc_postS.
  split; [exact FPLE|]. split; [exact MU|]. split; [exact WM|]. split; [exact MIc|]. split; [exact STc|]. split; [exact IDR|].
  split; [exact STATSd|]. split; [exact LSJd|]. split; [exact HDR4|]. split; [eexists; exact PGJ|].
  split; [exact LHd|]. split; [apply (fill_is_junk _ _ _ 0); apply F5; exact ZJ3|].
  split. { change 17 with (Z.lor (Z.land (hdr_b1_mid 0) 243) 0). exact HDRd. }
  split. { rewrite skipn_repeat in UFd. exact UFd. }
  split; [apply (fill_is_junk _ _ _ 0); apply F5; exact ZT3|].
  split. { change 768 with (512 + 256). apply fill_merge; [apply F5; exact SHF13 | apply F5; exact SHFb3 | lia | lia]. }
  split.
  { unfold block_shadow_bytes. rewrite SGS, SGG.
    destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0].
    - rewrite app_nil_r, Z.add_0_r. exact SHUb.
    - lazymatch goal with |- rw_cells _ _ _ [CB _ (?l1 ++ ?l2)] =>
        replace (Z.to_nat (shlen (n - n mod 8) + 1)) with (Z.to_nat (shlen (n - n mod 8)) + 1)%nat by (clear -SG5; lia) end.
      apply cb_app2; [exact SHUb|]. rewrite Z2Nat.id by (clear -SG5; lia).
      eapply rw_cells_recast; [exact (SHP5 M0) | cbn; tauto | reflexivity | reflexivity]. }
  split; [apply F5; exact SHTd|].
  split; [exact DEP5| split; [exact PCX5| exact PMC5]].
  Unshelve. all: try exact STb; try exact ST.
Qed.
End WithDepot.
End CANSEC1.
End F_amalloc_tailS.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Module AMallocS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Exec Frame Arr Tac
  ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA StepF SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import C7_5.ASecFacts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AsanStatementsAndWalkKit.
Import AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.

Import AsanRuntimeState.ADepot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface
  AsanRuntimeState.ARep.
Import C7_1.ARep.
Import AsanRuntimeState.ALayout AsanRuntimeState.AHeapP.
Import C7_1.AHeapP.
Import AsanRuntimeState.ARepKit AsanRuntimeState.ARepFrame.
Import C7_5.ARepExt C7_5.ARepExt2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts
  APrimFacts.
Import C7_11.ASec C7_11.ASecFrame C7_5.ASecModel C7_11.ASecStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_apoison.
Import C7_1.F_apoison C7_10.F_ammap C7_1.F_aalloc1 C7_5.F_amalloc_icpt C7_6.F_amalloc_preS C7_12.F_alarge
  C7_12.F_acallocS C7_13.F_amalloc_tailS C7_5.F_amalloc_arep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section CANSEC1.
Context {rc : runConstT}.
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ 6254592 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ 2148232704 <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof.
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Local Lemma aobj_int : forall a n, aobj a n -> 0x10000 <= n ->
  6254592 <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= 65536 + j * 18446744073709551616 /\ 6254592 * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Lemma premap_of_rt' : forall L m, arep_rt L m -> arep_rt2 m -> arep_rt3 m -> premap_cells m.
Proof.
  intros L m RT RT2 RT3.
  destruct RT3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R11 & R12 & R13 & R14 & R15 & R16 & R17).
  destruct RT2 as (_ & Q2 & _).
  pose proof R11 as R11a. rw_split R11a 1%nat R11h R11t.
  unfold premap_cells. split; [exact R11h|]. split; [exact R13|]. split; [exact Q2|].
  split; [apply premap_word_212a00; exact R14|]. split; [apply premap_word_212a18; exact R15|]. split; [exact R16| exact R17].
Qed.
Lemma poison_cells_of_rt' : forall L m, arep_rt L m -> poison_cells m.
Proof.
  intros L m RT.
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                  & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28).
  unfold poison_cells. repeat lazymatch goal with |- _ /\ _ => split end; assumption.
Qed.
Lemma Z_to_bv8_bv_unsigned : forall (b : byte), Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.
Section S.
Variable DI : ADepotIface.
Variables (AQ : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC_of AFK).
Hypothesis PR : poison_remap_stmt.
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI.
Hypothesis CI_OK2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI.
Theorem amalloc_sec : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (tr : list Z) (RESV : list (Z * Z)),
  is_primary n = false ->
  AHEAP_P (AH DI AQ ASEC_of AFK) L RNG st LB m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
  aunw m L RNG lo AMALLOC_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  aresv_ok L RESV ->
  implS asegs RNG (aembed ATOP (amalloc ATOP RESV st n))
        (epostF (amalloc_post CI (AHEAP_P (AH DI AQ ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom asegs)).
Proof.
  intros until RESV. intros PRIM AHP MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK.
  assert (N : 1 <= n <= AREQMAX) by exact NR.
  assert (EXARM : exists trc,
      ((bv_unsigned sp + 16 < al_top L /\ uchain m (al_top L) AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0) 28%nat tr /\ (length tr <= 28)%nat /\ trc = bv_unsigned ra :: tr
        /\ rng RNG lo (al_top L - lo))
       \/ (al_top L <= bv_unsigned sp + 16 /\ bv_unsigned sp < 2^47 /\ trc = []))
      /\ In (AMALLOC_PC :: trc) (al_U L) /\ (length trc <= 29)%nat /\ bv_unsigned sp < 2^47).
  { pose proof (alayout_stack L (proj1 AHP)) as (K1 & K2 & K3).
    destruct AUNW as [(T1 & U1 & L1 & I1 & R1)|(T1 & T2 & I1)].
    - exists (bv_unsigned ra :: tr). split; [left; split; [exact T1|]; split; [exact U1|]; split; [exact L1|]; split; [reflexivity| exact R1]|].
      split; [exact I1|]. split; [cbn [length]; clear -L1; lia | clear -T1 K2; lia].
    - exists (@nil Z). split; [right; split; [exact T1|]; split; [exact T2| reflexivity]|]. split; [exact I1|]. split; [cbn [length]; clear; lia | exact T2]. }
  destruct EXARM as (trc & ARM & TRU & LTRC & SP47).
  destruct AHP as (ALO & ARNG & [X [AR BL]] & HFK).
  pose proof (sec_facts n N PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB).
  set (ms := sec_map_size n) in *.
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (ao_ptr L ALO) as OP. unfold aobj in OP. pose proof (ad_t_ptr L ALO) as D_t_p. pose proof (ad_ctx_ptr L ALO) as D_c_p. unfold adisj in D_t_p, D_c_p.
  pose proof (aobj4_int _ (ao_t L ALO)) as (_ & _ & (kT & TBND & TBNDa & TBNDb) & (jT & TIMG & TIMGa & TIMGb)).
  pose proof (aobj_int _ _ (ao_ctx L ALO) ltac:(clear; lia)) as (CTXi & _ & (kC & CBND & CBNDa & CBNDb)).
  pose proof (aobj_int _ _ (ao_nodes L ALO) ltac:(clear; lia)) as (NODi & _ & (kN & NBND & NBNDa & NBNDb)).
  pose proof (aobj_int _ _ (ao_store L ALO) ltac:(clear; lia)) as (STOi & _ & (kR & SBND & SBNDa & SBNDb)).
  pose proof (aobj_int _ _ (ao_ptr L ALO) ltac:(clear; lia)) as (OPi & _ & (kP & OPs & OPsa & OPsb)).
  pose proof (aobj_int _ _ (ao_fake L ALO) ltac:(clear; lia)) as (OFKi & _ & (kF & OFKs & OFKsa & OFKsb)).
  pose proof (ao_res_hi L ALO) as RHI.
  pose proof RT as RT0.
  destruct RT0 as (GPG & GOT & GOT80 & RIC & LS1 & REAL & IMAX4 & FLG5 & FLG & HPP & SHB & CANP & TI & TK & INI2 & LAY & MCS & OOM3
                    & PGC & HK2 & CF8 & CF34 & CSMT & T88 & TSD & LS2 & CT8 & CT).
  pose proof INI2 as INI. rw_split INI 1%nat INI1 INIx. clear INIx.
  pose proof OOM3 as OOM. rw_split OOM 2%nat OOMx RSS. clear OOMx.
  pose proof IMAX4 as IMAX. rw_split IMAX 3%nat IMAX3 IMAXx. clear IMAXx.
  pose proof T0 as TT0. rw_split TT0 1%nat TTctx TT.
  pose proof ARNG as ARNG0. destruct ARNG as (RIMG & RT4 & RCTX & RNO & RSTO & RRI & RFK & RSFK & RDTLS & RCLS & RPA & RSECS & RPSH).
  assert (RCTX4 : rng RNG (al_ctx L) 4096) by (eapply rng_sub'; [exact RCTX|]; clear; lia).
  word_range sp SPR.
  box CL5. box DL7. box DL8. box DL9. box DL10. box D_t_p. box D_c_p.
  rewrite (amalloc_sec_eq RESV st n N PRIM). fold ms.
  iprefix. eapply evtF_cut.
  { eapply (malloc_pre_spec_sec L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n (al_t L) lo (al_top L) (al_bot L) tr trc).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact ST
         | |- mem_inv _ _ => exact MI
         | |- allocA_cells _ _ _ => unfold allocA_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- (_ /\ _) \/ (_ /\ _) => exact ARM
         | |- _ \/ _ => unboxed CL5
         | |- @eq word _ _ => first [exact TP | exact Ha0]
         | |- is_primary _ = _ => exact PRIM
         end.
    all: try lazymatch goal with
         | |- rw_cells _ _ _ _ => assumption
         | |- rng _ _ _ => assumption
         end.
    all: try assumption.
    all: try (generalize N NR LO BOT SP47 STK1 STK2 STK3 SP1 SP2 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 LTRC RA4 SP16;
              clear; intros; unfold AIMG_HI, AMALLOC_STACK, AREQMAX, UDEPTH in *; lia).
    all: match goal with |- ?G => idtac "REMPRE" G end. }
  cbv beta. intros ms4 P4. unfold malloc_pre_postS in P4.
  destruct P4 as (spA & t0c & t1c & t2c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & s0A & s1A & s2A & s3A & s4A & s5A & s0i & fr0 & junk2 & tb & m4
                  & -> & HspA & MU4 & WM4 & MI4 & ST4 & FRa & FR16 & SS & TB & LTB & TRF & FRS & UW4).
  apply evtF_done.
  assert (AR4 : AREP (AH DI AQ ASEC_of AFK) L st X m4).
  { eapply (AREP_frame_pre _ HL L st X m m4); [exact ALO | exact AR | exact MU4 | exact WM4 | | exact UW4].
    apply Forall_cons; [unfold apre; cbn [fst snd]; intros _; left; unfold AMALLOC_STACK in *; clear -LO BOT STK3; lia|].
    apply Forall_cons; [unfold apre; cbn [fst snd]; intros _; right; split; reflexivity| apply Forall_nil]. }
  pose proof AR4 as AR0. destruct AR0 as (_ & RT' & INST' & THR' & _ & _ & HS' & HD' & HRO' & RT2' & _ & RT3').
  destruct THR' as (T0' & _ & _ & _ & [sj4 [STATS' LSJ']] & _).
  destruct INST' as (I32' & I48' & I64' & I72' & I112' & I680' & I984' & I40' & I56').
  pose proof HS' as HS0. unfold AH in HS0. cbn [ah_sec] in HS0. unfold ASEC_of in HS0.
  destruct HS0 as (WFS & ARR & INST2 & PZ & SHZ). pose proof WFS as (_ & WP & WR & WL & WB & WF1 & WD).
  destruct INST2 as (J80 & [srt J128] & J136 & J168 & J681 & J704).
  destruct ARR as (order & PO & U64 & JK & PER).
  pose proof RT' as RT0.
  destruct RT0 as (GPG' & GOT' & GOT80' & RIC' & LS1' & REAL' & IMAX4' & FLG5' & FLG' & HPP' & SHB' & CANP' & TI' & TK' & INI2' & LAY' & MCS' & OOM3'
                    & PGC' & HK2' & CF8' & CF34' & CSMT' & T88' & TSD' & LS2' & CT8' & CT').
  pose proof T0' as TT0'. rw_split TT0' 1%nat TTctx' TT'.
  destruct J136 as [jstats J136]. destruct J168 as [jbsl J168]. destruct J704 as [jglob J704].
  cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add Nat.mul] in J136, J168, J704.
  assert (MTX : rw_cells asegs m4 Symbols.Asan.s__ZN6__asanL8instanceE_p2a8 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1
    (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]).
  { apply (proj2 (rw_cells_app asegs m4 Symbols.Asan.s__ZN6__asanL8instanceE_p2a8 [C1 (Z_to_bv 8 0)] [C1 (Z_to_bv 8 0);
    C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)])). split; [exact I680'| exact J681]. }
  assert (JSL : exists jslot, a_nsec st < a_nres st -> rw_cells asegs m4 (al_ptr_array L + 8 * a_nsec st) [CB 8 jslot]).
  { destruct (Z_lt_le_dec (a_nsec st) (a_nres st)) as [LT|GE].
    - destruct (junk_split m4 (al_ptr_array L + 8 * a_nsec st) 8 (8 * (a_nres st - a_nsec st) - 8)
                 ltac:(replace (8 + (8 * (a_nres st - a_nsec st) - 8)) with (8 * (a_nres st - a_nsec st)) by (clear; lia); exact JK)
                 ltac:(clear; lia) ltac:(clear -LT; lia)) as [[js J8] _].
      exists js. intros _. exact J8.
    - exists (repeat (Z_to_bv 8 0) 8). intros LT. exfalso. clear -LT GE. lia. }
  destruct JSL as [jslot JSL].
  destruct RT2' as (Q1' & Q2' & Q3').
  pose proof RT3' as RT30. destruct RT30 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R11' & R12' & _).
  pose proof R11' as R11a. rw_split R11a 1%nat R11h NAMEP. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add] in NAMEP.
  assert (I64x : rw_cells asegs m4 Symbols.Asan.s__ZN6__asanL8instanceE_p40 [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64
    (al_ptr_array L)); C8 (Z_to_bv 64 (al_ptr_array L))]).
  { apply (proj2 (rw_cells_app asegs m4 Symbols.Asan.s__ZN6__asanL8instanceE_p40 [C8 (Z_to_bv 64 4096)] [C8 (Z_to_bv 64
    (al_ptr_array L)); C8 (Z_to_bv 64 (al_ptr_array L))])).
    split; [exact I64'|]. apply (proj2 (rw_cells_app asegs m4 _ [C8 (Z_to_bv 64 (al_ptr_array L))] [C8 (Z_to_bv 64 (al_ptr_array L))])).
    split; [exact I72'| exact J80]. }
  assert (LC4 : large_cells (al_ctx L) (al_t L) (al_ptr_array L) m4).
  { unfold large_cells. split; [unfold rmap_cells; split; [exact GPG'| split; [exact PGC'| split; [exact GOT'| split; [exact Q1'| exact Q2']]]]|].
    split; [eapply poison_cells_of_rt'; exact RT'|]. split; [exact NAMEP|]. split; [exact R12'|].
    split; [exact TI'|]. split; [exact TK'|]. split; [exact T88'|]. split; [exact TSD'|]. split; [exact CT'| exact I64x]. }
  assert (FROK : forall a, sfresh RESV st n a = true ->
        ablk a (a + ms) /\ a + ms <= ATOP
     /\ (a + ms <= al_t L \/ al_t L + 4096 <= a) /\ (a + ms <= al_ctx L \/ al_ctx L + 4096 <= a) /\ (a + ms <= al_ptr_array L \/ al_ptr_array L + 8388608 <= a)
     /\ fill_at m4 (shad a) (ms / 8) 0).
  { intros a HF.
    pose proof (valid_geo L RESV st n a N PRIM HF ROK) as (AAL & AHI0 & ACE & MSP & _). fold ms in ACE, MSP.
    destruct (ablk_int _ _ AHI0) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd). pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSBx). fold ms in MSBx.
    destruct (ablk_shad_int _ _ AHI0 ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSBx; lia)) as (kS & ASD & ASDa & ASDb & SA1 & SA3).
    pose proof (valid_clear L RESV st n a N PRIM HF ROK) as (C_t & C_c & C_r & C_p & _). fold ms in C_t, C_c, C_p.
    unfold K_HIGH_MEM in AHI0. split; [exact AHI0|]. split; [exact ACE|]. split; [exact C_t|]. split; [clear -C_c; lia|]. split; [exact C_p|].
    unfold fill_at. apply (azero_cb m4 (shad a) (ms / 8) (ms / 8)); [| clear -MSB; Z.div_mod_to_equations; lia].
    eapply (ashz_azero L _ m4 a ms SHZ); [clear -AAL; Z.div_mod_to_equations; lia| exact AHI0| exact ACE| clear -MSB; lia
      | exact (valid_hulls L RESV st n a N PRIM HF ROK)| exact (valid_chunks L RESV st n a N PRIM HF ROK)]. }
  assert (TS : forall (a nres' : Z) RNG' (m1 m' : amem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    sfresh RESV st n a = true ->
    munch [(bv_unsigned sp - 2320, bv_unsigned sp - 2272)]%Z m4 m1 -> wmono asegs m4 m1 ->
    large_post RNG (Z_to_bv 64 (bv_unsigned sp - 2320)) a n (al_ctx L) (al_t L) (al_ptr_array L) (a_nres st) (a_nsec st) nres' lo m1 RNG' m' ->
    stk asegs m' lo (bv_unsigned sp - 2272) ->
    implS asegs RNG' (aembed ATOP (poison0 (a + PG + rz_size n) (Z.land n (Z.lnot 7)) (aret (st_sec st nres' a ms n, Some (a_next st)))))
          (epostF (amalloc_post CI (AHEAP_P (AH DI AQ ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
          (MS (mkR (Z_to_bv 64
            Symbols.Asan.s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0)
            (Z_to_bv 64 (bv_unsigned spA + -128)) gp tp t0' t1' t2'
                   (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7'
                   (Z_to_bv 64 8) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
                   (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 (al_t L)) (Z_to_bv 64 1)
                   t3' t4' t5' t6')
              F (Z_to_bv 64
                Symbols.Asan.s__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb_p2a0)
                fc None m' (seg_rom asegs))).
  { intros a nres' RNG' m1 m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF MU1 WM1 LP STc.
    pose proof (valid_geo L RESV st n a N PRIM HF ROK) as (AAL & AHI0 & ACE & MSP & _). fold ms in ACE, MSP.
    destruct (ablk_int _ _ AHI0) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd). pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSBx). fold ms in MSBx.
    destruct (ablk_shad_int _ _ AHI0 ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSBx; lia)) as (kS & ASD & ASDa & ASDb & SA1 & SA3). unfold K_HIGH_MEM in AHI0.
    pose proof (valid_clear L RESV st n a N PRIM HF ROK) as VC. fold ms in VC. pose proof VC as (C_t & C_c & C_r & C_p & C_n & C_s & C_f & C_d).
    unfold large_post in LP. cbv zeta in LP. fold ms in LP.
    destruct LP as (FPLE & BW & _ & _ & _ & MUL & WML & MIL & STL & HDRP & ZB & SHF1 & SHZ0 & SHF2 & RCH & RSCH & INS & SRT & JST & JBS & MTX9 & JGL
                    & [sj9 [STATS9 LSJ9]] & PAS & DISJ & NRB' & LC').
    rewrite unsigned_lit in MUL, STL by (clear -SPR LO BOT STK3; unfold AMALLOC_STACK in *; lia).
    unfold AINSTANCE in MUL.
    assert (NR' : (a_nsec st <> a_nres st /\ nres' = a_nres st)
                  \/ (a_nsec st = a_nres st /\ nres' = a_nres st + 16384
                      /\ rw_cells asegs m' (al_ptr_array L + 8 * a_nres st + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))])).
    { destruct DISJ as [D|(D1 & D2 & D3 & _)]; [left; exact D| right; split; [exact D1| split; [exact D2| exact D3]]]. }
    assert (RPA' : rng RNG' (al_ptr_array L) (8 * nres')).
    { destruct DISJ as [[_ ->]|(D1 & -> & _ & RPC)]; [eapply rng_fp_le; [exact FPLE| exact RPA]|].
      replace (8 * (a_nres st + 16384)) with (8 * a_nres st + 131072) by (clear; lia).
      apply rng_merge; [exact BW| clear -WB; lia| clear; lia| eapply rng_fp_le; [exact FPLE| exact RPA]| exact RPC]. }
    clear DISJ.
    assert (WTF : wt_facts L (bv_unsigned sp) lo a ms (a_nsec st) (a_nres st) nres').
    { unfold wt_facts. assert (NSX : 0 <= a_nsec st /\ a_nsec st + 1 <= nres' /\ a_nres st <= nres') by (destruct NR' as [(A1 & A2)|(A1 & A2 & _)]; clear -A1 A2 WB; lia).
      repeat lazymatch goal with |- _ /\ _ => split end; try assumption; try (clear -NSX NRB' WB LO BOT STK3; unfold AMALLOC_STACK in *; lia). }
    set (WS := ((bv_unsigned sp - 2816, bv_unsigned sp - 2272) ::
                (a, a + ms) :: (shad a, shad a + ms / 8) :: (Symbols.Asan.s__ZN6__asanL8instanceE + 112,
                  Symbols.Asan.s__ZN6__asanL8instanceE + 720)
                :: (al_t L + 2800, al_t L + 3168) :: (al_ptr_array L + 8 * a_nsec st, al_ptr_array L + 8 * a_nsec st + 8)
                :: (al_ptr_array L + 8 * a_nres st, al_ptr_array L + 8 * nres') :: nil)%Z).
    assert (MUS : munch WS m4 m').
    { subst WS. eapply munch_trans; [eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MUL]]; unfold sub_fp; cbn [outside]; clear; intros q Hq; lia. }
    assert (WMS : wmono asegs m4 m') by (eapply wmono_trans; [exact WM1| exact WML]).
    assert (MUT : munch (List.filter nonempty (WT L (bv_unsigned sp) a ms (a_nsec st) (a_nres st) nres')) m4 m').
    { apply munch_filter_nonempty. eapply munch_weaken; [| exact MUS]. subst WS. unfold WT, sub_fp, AINSTANCE. cbn [outside]. clear. intros q Hq. lia. }
    pose proof (KT_rt L _ lo a ms _ _ _ WTF m4 m' MUT WMS RT') as RTL.
    pose proof (KT_rt2 L _ lo a ms _ _ _ WTF m4 m' MUT WMS (conj Q1' (conj Q2' Q3'))) as RT2L.
    pose proof (KT_rt3 L _ lo a ms _ _ _ WTF m4 m' MUT WMS RT3') as RT3L.
    pose proof (KT_relro L _ lo a ms _ _ _ WTF m4 m' MUT HRO') as HROL.
    pose proof (premap_of_rt' L m' RTL RT2L RT3L) as PMC.
    pose proof RTL as RT0.
    destruct RT0 as (_ & _ & _ & _ & LS1L & _ & _ & _ & FLGL & HPPL & _ & _ & _ & _ & _ & _ & _ & _ & _ & HK2L & _ & _ & _ & _ & _ & LS2L & CT8L & _).
    pose proof HK2L as HKL. rw_split HKL 1%nat HK1L HKx. clear HKx.
    destruct LC' as (_ & PCL & _ & _ & TIL & TKL & T88L & TSDL & CTL & I64L).
    pose proof I64L as I64h. rw_split I64h 1%nat I64a I64b. clear I64b.
    assert (I32L : rw_cells asegs m' Symbols.Asan.s__ZN6__asanL8instanceE_p20 [C8 (Z_to_bv 64 (al_space_beg L))]).
    { eapply cells_frame; [exact I32'| exact MUT| exact WMS|]. cbn. eapply KT_img; [exact WTF| | | | |]; clear; unfold AIMG_HI, AINSTANCE; lia. }
    assert (TTL : rw_cells asegs m' (al_t L) [C8 (Z_to_bv 64 (al_ctx L))]).
    { eapply cells_frame; [exact TTctx'| exact MUT| exact WMS|]. cbn. eapply KT_t; [exact WTF| | |]; clear; lia. }
    assert (DEPL : ADEPOT DI L m').
    { pose proof (hd_frame _ HL L m4 m' WS) as HDF. cbn [ah_depot AH] in HDF. apply HDF; [exact HD'| exact MUS| exact WMS|].
      subst WS. pose proof (ad_nodes_ptr L ALO) as D_n_p. pose proof (ad_store_ptr L ALO) as D_s_p. unfold adisj in D_n_p, D_s_p. ub DL7. ub DL8.
      repeat (apply Forall_cons; [cbn [fst snd]; intros x Hx;
        clear -Hx Y Y0 SPR LO BOT STK3 AHI0 ACE TL1 DL1 DL2 DL4 DL5 OP WB NRB' C_n C_s D_n_p D_s_p SA1 SA3 WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold wt_facts, AMALLOC_STACK in *; lia|]).
      apply Forall_nil. }
    subst WS.
    xport FRa MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport FR16 MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport SS MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport TB MUS WMS ltac:(rewrite LTB; clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport FRS MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport UW4 MUS WMS ltac:(ub D_t_p; clear -Y SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF C_t TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    pose proof (ao_res L ALO) as ORS. unfold aobj in ORS. pose proof (ao_space L ALO) as RSP.
    assert (DJSB : a + ms <= al_space_beg L \/ al_space_beg L + 137438953472 <= a) by (clear -C_r RSP; lia).
    apply (rng_fp_le _ _ _ _ FPLE) in RIMG. 
    assert (RSTK' : rng RNG' lo (bv_unsigned sp - lo)) by (eapply rng_fp_le; [exact FPLE| exact RSTK]).
    assert (RCTX' : rng RNG' (al_ctx L) 4096) by (eapply rng_fp_le; [exact FPLE| exact RCTX4]).
    assert (RT4' : rng RNG' (al_t L) 4096) by (eapply rng_fp_le; [exact FPLE| exact RT4]).
    assert (RNO' : rng RNG' (al_nodes L) 1048576) by (eapply rng_fp_le; [exact FPLE| exact RNO]).
    assert (RSTO' : rng RNG' (al_store L) 8388608) by (eapply rng_fp_le; [exact FPLE| exact RSTO]).
    replace (a + PG + rz_size n) with (a + 6144) by (unfold PG; rewrite RZ; clear; lia).
    eapply (malloc_tail_sec DI PR L RNG' _ _ _ ra sp gp tp spA t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
              s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s0A s1A s2A s3A s4A s5A s0i F fc m' n (al_t L) a ms (a_nsec st) (al_space_beg L) lo
              (1 + Z.of_nat (length trc)) fr0 junk2 tb trc).
    all: try lazymatch goal with
         | |- forall x, _ => first [exact HROL | idtac]
         | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
         | |- stk _ _ _ _ => exact STc
         | |- bv_unsigned _ = _ => exact HspA
         | |- mem_inv _ _ => exact MIL
         | |- poison_cells _ => exact PCL
         | |- premap_cells _ => exact PMC
         | |- ADEPOT _ _ _ => exact DEPL
         | |- @eq word _ _ => first [reflexivity | exact TP | exact HspA]
         | |- @eq bool _ _ => exact PRIM
         | |- @eq nat _ _ => first [exact LTB | exact LSJ9]
         | |- u64arr _ _ _ _ => exact TB
         | |- exists sjx, _ => exists sj9; split; [exact STATS9| exact LSJ9]
         | |- map _ _ = _ => exact TRF
         | |- In _ _ => exact TRU
         | |- fill_at _ (shad _) 512 _ => exact SHF1
         | |- fill_at _ (shad _ + 512) _ 0 => exact SHZ0
         | |- fill_at _ _ _ _ => exact SHF2
         | |- rw_cells _ _ (shad _) _ => idtac
         | |- rw_cells _ _ _ [C8 _; C8 _; C8 _; C8 _; CB _ _] => exact HDRP
         | |- rw_cells _ _ (_ + 4096) [CB _ _] => exact ZB
         | |- rw_cells _ _ _ [C8 (Z_to_bv 64 (al_space_beg _))] => exact I32L
         | |- rw_cells _ _ _ [C8 (Z_to_bv 64 4096)] => exact I64a
         | |- rw_cells _ _ (al_t _) _ => exact TTL
         | |- rw_cells _ _ _ _ => assumption
         | |- rng _ _ _ => first [assumption | exact RCH | exact RSCH]
         | |- _ \/ _ => first [exact DJSB | exact C_t | exact C_n | exact C_s | clear -C_c; lia | unboxed CL5 | unboxed DL7 | unboxed DL8 | unboxed DL9 | unboxed DL10]
         | |- _ = sec_map_size _ => reflexivity
         end.
    all: try lazymatch goal with
         | |- forall x, _ => idtac
         | |- _ => clear -SPR LO BOT STK3 SP47 AAL AHI0 ACE TL1 TL2 TL3 CL1 CL2 CL3 DL1 DL2 DL3 DL4 DL5 DL6 SP1 SP2 SP4 N LTRC TBND TBNDa TBNDb TIMG TIMGa TIMGb CBND CBNDa CBNDb CTXi NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd;
                unfold AIMG_HI, AMALLOC_STACK, K_SPACE_SIZE, K_SPACE_EXTRA in *; lia
         end.
    all: match goal with |- forall x, _ => idtac | |- ?G => idtac "REMTS" G end.
    intros RNG5 m5 id sj5 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d PM.
    unfold malloc_postS in PM. cbv zeta in PM.
    destruct PM as (FPLE5 & MU5 & WM5 & MI5 & ST5 & IDR & STATS5 & LSJ5 & HDR5 & PGJ5 & MAG5 & LCJ5 & AHD5 & USR5 & TLJ5 & SHF5 & SHU5 & SHT5 & DEP5 & PC5 & PMC5).
    apply implS_ret. apply evtF_done.
    pose proof (ad_nodes_ptr L ALO) as D_n_p. pose proof (ad_store_ptr L ALO) as D_s_p. unfold adisj in D_n_p, D_s_p.
    xport UW4 MU5 WM5 ltac:(ub DL7; ub DL8; clear -Y Y0 SPR LO BOT STK3 AHI0 ACE TL1 TL2 SA1 SA3 DL1 DL2 DL4 DL5 C_t TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport INS MU5 WM5 ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport SRT MU5 WM5 ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport MTX9 MU5 WM5 ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport PAS MU5 WM5 ltac:(ub D_t_p; clear -Y SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL2 DL4 DL5 OP WB C_p D_n_p D_s_p WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold wt_facts, AMALLOC_STACK in *; dlia).
    assert (JSTq : junk_at m5 Symbols.Asan.s__ZN6__asanL8instanceE_p88 32).
    { eapply junk_frame; [exact JST| exact MU5| exact WM5| intros _]. cbn [disjoint_from fst snd]. clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia. }
    assert (JBSq : junk_at m5 Symbols.Asan.s__ZN6__asanL8instanceE_pa8 512).
    { eapply junk_frame; [exact JBS| exact MU5| exact WM5| intros _]. cbn [disjoint_from fst snd]. clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia. }
    assert (JGLq : junk_at m5 Symbols.Asan.s__ZN6__asanL8instanceE_p2c0 16).
    { eapply junk_frame; [exact JGL| exact MU5| exact WM5| intros _]. cbn [disjoint_from fst snd]. clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia. }
    assert (NR5 : (a_nsec st <> a_nres st /\ nres' = a_nres st)
                  \/ (a_nsec st = a_nres st /\ nres' = a_nres st + 16384
                      /\ rw_cells asegs m5 (al_ptr_array L + 8 * a_nres st + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))])).
    { destruct NR' as [D|(D1 & D2 & ZC)]; [left; exact D| right]. split; [exact D1|]. split; [exact D2|].
      xport ZC MU5 WM5 ltac:(ub D_t_p; clear -Y SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL2 DL4 DL5 OP WB NRB' D2 C_p D_n_p D_s_p WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold wt_facts, AMALLOC_STACK in *; dlia). exact ZC. }
    assert (MUW : munch (WT L (bv_unsigned sp) a ms (a_nsec st) (a_nres st) nres') m m5).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU4]|].
      2: eapply munch_trans; [eapply munch_weaken; [| exact MUS]| eapply munch_weaken; [| exact MU5]].
      all: unfold WT, sub_fp, AINSTANCE; cbn [outside]; clear -MSB; intros q Hq; lia. }
    assert (WMW : wmono asegs m m5). { eapply wmono_trans; [exact WM4|]. eapply wmono_trans; [exact WMS| exact WM5]. }
    assert (USR : junk_at m5 (a + 6144) (ms - 6144)).
    { replace (ms - 6144) with (Z.of_nat (cells_size [CB (Z.to_nat n) (repeat (Z_to_bv 8 190) (Z.to_nat (Z.min n 4096)) ++ repeat (Z_to_bv 8 0) (Z.to_nat n - Z.to_nat (Z.min n 4096)))]) + (ms - 6144 - n))
        by (cbn [cells_size csize]; clear -N; lia).
      apply junk_merge; [eapply junk_of_cells; exact USR5| cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear -N; lia); exact TLJ5| clear; lia| clear -MSR NSE RSR N; lia]. }
    destruct (store_sec DI AQ AFK HL CI CI_OK CI_OK2 L RNG RNG5 (bv_unsigned sp) lo m m5 st X LB n a nres' id sj5 RESV
                ALO ARNG0 AR BL HFK N PRIM HF ROK) as [PRES AHP5].
    all: try lazymatch goal with
         | |- fp_le _ _ => eapply fp_le_trans; [exact FPLE| exact FPLE5]
         | |- munch _ _ _ => exact MUW
         | |- wmono _ _ _ => exact WMW
         | |- u64arr _ _ _ _ => exact STATS5
         | |- ADEPOT _ _ _ => exact DEP5
         | |- junk_at _ (_ + 6144) _ => exact USR
         | |- junk_at _ _ _ => assumption
         | |- fill_at _ _ _ _ => assumption
         | |- rng _ (shad _) _ => eapply rng_fp_le; [exact FPLE5| exact RSCH]
         | |- rng _ (al_ptr_array _) _ => eapply rng_fp_le; [exact FPLE5| exact RPA']
         | |- rng _ _ _ => eapply rng_fp_le; [exact FPLE5| exact RCH]
         | |- _ \/ _ => exact NR5
         | |- rw_cells _ _ _ _ => assumption
         | |- @eq nat _ _ => exact LSJ5
         | |- _ => clear -LO BOT STK3 SP47 IDR NRB'; unfold AMALLOC_STACK in *; lia
         end.
    all: match goal with |- amalloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac | |- ?G => idtac "REMST" G end.
    unfold amalloc_post. split; [eapply fp_le_trans; [exact FPLE| exact FPLE5]|].
    do 15 eexists. exists m5. split; [reflexivity|]. split; [exact MI5|]. split; [exact ST5|]. split; [exact PRES|].
    cbn [fst snd]. eexists (a + 6144), _. split; [reflexivity|].
    split. { unfold ablock_range. atop_facts. pose proof (sec_facts n N PRIM) as (_ & _ & _ & RSRx & _ & NSEx & MSEx & _). fold ms in MSEx. clear -AHI0 ACE AAL N MSR NSE RSR RSRx NSEx MSEx ABND ABNDa ABNDb ABNDc ABNDd.
             split; [eapply ablk_sub; [exact AHI0| lia| lia]|]. split; [lia|]. split; [lia|]. Z.div_mod_to_equations. lia. }
    split; [exact AHP5|]. split; [exact USR5|].
    split; [eapply rng_sub'; [eapply rng_fp_le; [exact FPLE5| exact RCH]|]; clear -N MSR NSE RSR; lia|].
    split. { eapply rng_sub'; [eapply rng_fp_le; [exact FPLE5| exact RSCH]|]. rewrite !shad_div, shlen_div. clear -N MSR NSE RSE RSR AAL MSM. Z.div_mod_to_equations. lia. }
    intros _. unfold aptr_addr. pose proof (st_sec_fields st nres' a ms n) as (_ & _ & _ & _ & _ & _ & E7 & _). rewrite E7, lookup_insert_eq.
    cbn [chunk_user_beg]. unfold PG. rewrite RZ. clear; lia. }
  eapply (calloc_sec_spec RNG (KS RESV st n) (KS2 st n) _ (sfresh RESV st n) _ _ gp tp t0c t1c t2c _ _ _ _ _ _ a4c a5c a6c a7c _ _ _ _ _ _ _ _ _ _ t3c t4c t5c t6c F fc m4 n
            (al_ctx L) (al_t L) (a_ptr_array st) (a_nres st) (a_nsec st) lo sj4 (bv_unsigned srt) jstats jbsl jglob jslot).
  all: rewrite ?PAE.
  all: try lazymatch goal with
       | |- forall x, _ => idtac
       | |- stk _ _ _ _ => rewrite unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
                           replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) by (clear -HspA; lia); exact ST4
       | |- mem_inv _ _ => exact MI4
       | |- large_cells _ _ _ _ => exact LC4
       | |- u64arr _ _ _ _ => exact STATS'
       | |- @eq word _ _ => first [exact TP | reflexivity]
       | |- @eq bool _ _ => exact PRIM
       | |- @eq nat _ _ => exact LSJ'
       | |- rw_cells _ _ _ [C1 (Z_to_bv 8 (bv_unsigned _))] => rewrite Z_to_bv8_bv_unsigned; exact J128
       | |- rw_cells _ _ _ [C1 _; C1 _; C1 _; C1 _] => exact MTX
       | |- rw_cells _ _ _ [C8 _; C8 _] => exact I112'
       | |- rw_cells _ _ _ [CB 32 _] => exact J136
       | |- rw_cells _ _ _ [CB 512 _] => exact J168
       | |- rw_cells _ _ _ [CB 16 _] => exact J704
       | |- _ mod 16384 = 0 => exact (proj1 WR)
       | |- iclr _ _ => exact TL4 | |- AIMG_HI <= al_ctx _ => exact CL3
       | |- sclr (al_ctx _) _ => exact CL1 | |- sclr (al_t _) _ => exact TL1
       | |- ablk (al_ptr_array _) _ => pose proof (ao_ptr L ALO) as OPx; unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in OPx; unfold ablk, KLS, AIMG_HI; clear -OPx; lia
       | |- ablk _ _ => assumption
       | |- _ \/ _ => first [ub D_t_p; clear -Y; lia | ub D_c_p; clear -Y; lia | unboxed CL5]
       | |- rng _ _ (bv_unsigned _ - _) => rewrite unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
                         eapply rng_sub'; [exact RSTK|]; clear -LO HspA SP47 BOT STK3; unfold AMALLOC_STACK in *; lia
       | |- rng _ _ _ => assumption
       end.
  all: try lazymatch goal with
       | |- forall x, _ => idtac
       | |- _ => rewrite ?unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
              unfold AIMG_HI, AREQMAX, AMALLOC_STACK in *; clear -N LO HspA BOT STK3 SPR TL1 TL2 TL4 CL1 CL2 CL3 OP WB WR TBND TBNDa TBNDb TIMG TIMGa TIMGb CBND CBNDa CBNDb CTXi OPs OPsa OPsb OPi; lia
       end.
  all: match goal with |- forall x, _ => idtac | |- ?G => idtac "REMCS" G end.
  - exact JSL.
  - exact FROK.
  -
    intros a RNG' ms' HF A0 AAL ACE LE.
    destruct (sfresh_false_cases RESV st n a HF) as [B|[E|(B1 & B2 & B3)]].
    + rewrite (KS_unr_bad RESV st n a B). apply implF_ret_unr.
    + exfalso. unfold is_err, TWO64 in E. apply Z.ltb_lt in E. atop_facts. clear -E ACE MSB. lia.
    + rewrite (KS_unr_phantom RESV st n a B1 B2 B3). apply implF_ret_unr.
  -
    intros a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF HNE (m1 & MU1 & WM1 & LP) STc.
    rewrite unsigned_lit in MU1, LP, STc by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia).
    replace (bv_unsigned spA + -128 - 48) with (bv_unsigned sp - 2320) in MU1, LP by (clear -HspA; lia).
    replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) in MU1, STc by (clear -HspA; lia).
    rewrite ?PAE in LP. rewrite ?PAE in HNE.
    rewrite (KS_fresh_nocommit RESV st n a HF HNE), fin_sec_nocommit. fold ms.
    eapply (TS a (a_nres st) RNG' m1 m'); [exact HF| exact MU1| exact WM1| exact LP| exact STc].
  -
    intros a HF HE NRB. rewrite <- ?PAE. apply (KS_fresh_commit RESV st n a HF HE NRB).
  -
    intros a RNG' ms' HF HE OV. rewrite (KS_fresh_overflow RESV st n a HF HE OV). apply implF_ret_unr.
  -
    intros a r RNG' ms' NE R0 RCE. rewrite <- ?PAE in NE. rewrite (KS2_other st n a r NE R0 ltac:(unfold alloc_ceiling; atop_facts; exact RCE)). apply implF_ret_unr.
  -
    intros a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF HE (m1 & MU1 & WM1 & LP) STc.
    rewrite unsigned_lit in MU1, LP, STc by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia).
    replace (bv_unsigned spA + -128 - 48) with (bv_unsigned sp - 2320) in MU1, LP by (clear -HspA; lia).
    replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) in MU1, STc by (clear -HspA; lia).
    rewrite ?PAE in LP. rewrite ?PAE in HE.
    pose proof LP as LP0. unfold large_post in LP0. cbv zeta in LP0.
    destruct LP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NRB' & _).
    rewrite <- ?PAE. rewrite (KS2_granted st n a) by (rewrite PAE; unfold alloc_ceiling; atop_facts; clear -OP WB NRB' OPs OPsa OPsb OPi; lia).
    rewrite fin_sec_commit. fold ms. unfold K_CHUNKS_BLOCK.
    eapply (TS a (a_nres st + 16384) RNG' m1 m'); [exact HF| exact MU1| exact WM1| exact LP| exact STc].
Qed.
End S.
End CANSEC1.
End AMallocS.
Module F_apoison_remap.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Frame Arr ITree
  Nodes Decode Tac InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AKit AsanRuntimeState.ARep.
Import C7_1.ARep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_apoison.
Import C7_1.F_apoison.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface.
Import C7_12.F_rsrvshadow C7_1.AFrameD.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Local Lemma highD : forall W, Forall (fun iv : Z * Z => AIMG_HI <= fst iv) W -> forall A n, A + n <= AIMG_HI -> disjoint_from W A n.
Proof using . ltac2:(PinC.pin_clear []). intros W HW A n HA. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact
  I|]. split; [lia| apply IH]. Qed.
Local Lemma poison_cells_high : forall W m m', poison_cells m -> munch W m m' -> Forall (fun iv : Z * Z => AIMG_HI <= fst iv) W -> poison_cells m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' (P1 & P2 & P3 & P4 & P5 & P6 & P7) MU HW. pose proof (highD W HW) as D. unfold AIMG_HI in D. unfold poison_cells.
  repeat lazymatch goal with |- _ /\ _ => split end;
    (eapply cells_frameD; [eassumption | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply D; lia]).
Qed.
Local Lemma premap_cells_high : forall W m m', premap_cells m -> munch W m m' -> Forall (fun iv : Z * Z => AIMG_HI <= fst iv) W -> premap_cells m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' (P1 & P2 & P3 & P4 & P5 & P6 & P7) MU HW. pose proof (highD W HW) as D. unfold AIMG_HI in D. unfold premap_cells.
  repeat lazymatch goal with |- _ /\ _ => split end;
    first [ apply premap_canary_any
          | (eapply cells_frameD; [eassumption | exact MU | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply D; lia]) ].
Qed.
Theorem poison_remap_proof : poison_remap_stmt.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  unfold poison_remap_stmt.
  intros R k Q RNG. intros until junk. intros ST CEIL LO MI PC PRC RR -> -> -> AL SL SZ HI HE BIG DST RIMG RSTK RSH KONT.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption). word_range sp SPR. unfold PZR_STACK in *.
  pose proof HI as HI'. unfold ablk, AIMG_HI, KLS in HI'. pose proof atop_range as ATR.
  assert (SHR : 0x800b6e00 <= shad addr /\ shad addr + shlen size <= 0x10007fff8000 /\ 0 < shlen size).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2^3) with 8. clear -AL SL SZ HI' HE ATR. Z.div_mod_to_equations. lia. }
  change (poison0 addr size k) with k.
  iprefix.
  eapply evtF_cut.
  { eapply (poison_shadow_spec RNG) with (addr := addr) (size := size) (v := 0) (lo := lo); try eassumption; try reflexivity.
    all: try (clear -CEIL LO LO0 SPR AL SL SZ HI HI' HE ATR; first [exact HI | lia]).
    intros _. unfold shlen. rewrite Z.shiftr_div_pow2 by (clear; lia). clear -SZ HE HI' ATR. Z.div_mod_to_equations. lia. }
  cbv beta. intros ms' PO. unfold poison_post in PO. destruct_exs PO. destruct PO as (-> & MUp & WMp & MIp & STp & SHZ).
  apply evtF_done. eapply KONT. unfold premap_post, PZR_STACK.
  split; [apply fp_le_refl|].
  split; [intros BW; exact BW|].
  split. { eapply munch_weaken; [| exact MUp]. intros xq Hq. cbn in Hq |- *. clear -Hq. lia. }
  split; [exact WMp|]. split; [exact MIp|]. split; [exact STp|].
  split. { unfold zeros. rewrite ?unsigned_lit in SHZ by (clear; lia). exact SHZ. }
  split; [exact RSH|].
  split; [eapply poison_cells_high; [exact PC | exact MUp |] | eapply premap_cells_high; [exact PRC | exact MUp |]];
    (repeat (apply Forall_cons; [cbn; unfold AIMG_HI; clear -CEIL LO SPR SHR; lia|]); apply Forall_nil).
Qed.
End CANSEC1.
End F_apoison_remap.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ACanary.
Module AInstanceM.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Frame Arr ITree
  Nodes Decode InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ABytes ACanary.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABytes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ACanary AsanRuntimeState.ARep.
Import C7_1.ARep.
Import AsanRuntimeState.ARepKit AsanRuntimeState.ARepFrame AsanRuntimeState.ALayout AsanRuntimeState.AHeapP.
Import C7_1.AHeapP C7_5.ARepExt.
Import AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
Import AsanRuntimeState.ADepot_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface.
Import C7_1.AQConst.
Import AsanRuntimeState.ARepQ.
Import C7_1.AQConst C7_1.ARepQ C7_1.ARepQP C7_11.ASec C7_5.ASecFacts C7_11.ASecFrame C7_11.ASecStore C7_1.F_adepot
  C7_11.AInstance C7_13.F_apoison_remap C7_5.F_amalloc_arep C7_13.AMallocS C7_2.AShadowChunks.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AsanOutputAndExit.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface C7_4.F_aalloc3g C7_1.AFreeGeo C7_4.AFreeRead.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Global Set Keyed Unification.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition aci_I : list (Z * Z) := drv_img_ranges.
Lemma aci_ok : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) aci_I.
Proof using . ltac2:(PinC.pin_clear []). unfold aci_I, drv_img_ranges, AIMG_HI. repeat (apply Forall_cons; [cbn; lia|]).
  apply Forall_nil. Qed.
Lemma aci_ok2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) aci_I.
Proof using . ltac2:(PinC.pin_clear []). unfold aci_I, drv_img_ranges, AINSTANCE. repeat (apply Forall_cons; [cbn;
  lia|]). apply Forall_nil. Qed.
Lemma aci_img : forall iv, In iv aci_I -> snd iv <= AIMG_HI.
Proof using . ltac2:(PinC.pin_clear []). intros iv Hin. pose proof (proj1 (Forall_forall _ _) aci_ok iv Hin) as (_ & _ &
  H). exact H. Qed.
Lemma aci_ok1 : forall iv, In iv aci_I -> 0 <= fst iv /\ snd iv <= AIMG_HI.
Proof using . ltac2:(PinC.pin_clear []). intros iv Hin. pose proof (proj1 (Forall_forall _ _) aci_ok iv Hin) as (H1 & _
  & H). split; [clear -H1; lia| exact H]. Qed.
Lemma aci_lo : forall iv, In iv aci_I -> 0 <= fst iv.
Proof using . ltac2:(PinC.pin_clear []). intros iv Hin. pose proof (proj1 (Forall_forall _ _) aci_ok iv Hin) as (H1 &
  _). lia. Qed.
Lemma drv_aci : forall iv, In iv drv_img_ranges -> In iv aci_I.
Proof using . ltac2:(PinC.pin_clear []). intros iv H. exact H. Qed.
End CANSEC1.
Notation AHEAP_I := (AHEAP_P AHI).
Section CANSEC2.
Context {rc : runConstT}.
Lemma AHI_rng_mono : forall L RNG RNG' st LB m, fp_le RNG RNG' -> AHEAP_I L RNG st LB m -> AHEAP_I L RNG' st LB m.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L RNG RNG' st LB m LE (ALO & ARNG & XB & HFK). split; [exact ALO|]. split; [eapply arng_mono; [exact LE| exact ARNG]|]. split; [exact XB| exact HFK].
Qed.
Lemma hb_ids_perm : forall LB LB', Permutation LB LB' -> Permutation (hb_ids LB) (hb_ids LB').
Proof using . ltac2:(PinC.pin_clear []).
  intros LB LB' P. unfold hb_ids. induction P; cbn.
  - constructor.
  - apply Permutation_app_head. exact IHP.
  - rewrite !app_assoc. apply Permutation_app_tail. destruct (ab_kind y), (ab_kind x); cbn; try apply Permutation_refl. apply perm_swap.
  - eapply Permutation_trans; eassumption.
Qed.
Lemma AHI_perm : forall L RNG st LB LB' m, Permutation LB LB' -> AHEAP_I L RNG st LB m -> AHEAP_I L RNG st LB' m.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L RNG st LB LB' m P (ALO & ARNG & [X [AR (B1 & B2 & B3 & B4)]] & HFK).
  split; [exact ALO|]. split; [exact ARNG|]. split.
  - exists X. split; [exact AR|]. split; [| split; [| split]].
    + intros p A n Hin. apply (B1 p A n). eapply Permutation_in; [apply Permutation_sym; exact P| exact Hin].
    + intros cls A n Hin. apply (B2 cls A n). eapply Permutation_in; [apply Permutation_sym; exact P| exact Hin].
    + eapply Permutation_NoDup; [apply hb_ids_perm; exact P| exact B3].
    + eapply Permutation_NoDup; [exact P| exact B4].
  - cbn [AHI ah_fake] in *. intros c F n Hin. apply (HFK c F n). eapply Permutation_in; [apply Permutation_sym; exact P| exact Hin].
Qed.
Lemma AHI_blocks_nodup : forall L RNG st LB m, AHEAP_I L RNG st LB m -> List.NoDup LB.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros L RNG st LB m (_ & _ & [X [_ (_ & _ & _ & B4)]] & _). exact B4.
  Qed.
Lemma AHI_hb_ids : forall L RNG st LB m, AHEAP_I L RNG st LB m -> List.NoDup (hb_ids LB).
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros L RNG st LB m (_ & _ & [X [_ (_ & _ & B3 & _)]] & _). exact B3.
  Qed.
Lemma AHI_layout : forall L RNG st LB m, AHEAP_I L RNG st LB m ->
  al_bot L + 0x800000 = al_top L /\ al_top L mod 4096 = 0 /\ al_top L <= 2^47 /\ (ATOP - 160 <= al_bot L <= ATOP + 3936)
  /\ a_space_beg st = al_space_beg L /\ (length (al_U L) <= Z.to_nat AUMAX)%nat
  /\ AIMG_HI <= al_fake L /\ al_fake L + 0xb09000 <= ATOP.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L RNG st LB m (ALO & _ & [X [AR _]] & _).
  pose proof (ao_stack L ALO) as (S1 & S2 & S3 & S4). pose proof (ao_U L ALO) as U. pose proof (ao_fake L ALO) as FK.
  pose proof (aobj_img _ _ FK ltac:(clear; lia)) as FKI.
  unfold aobj, AIMG_HI in *.
  destruct AR as ((SBE & _) & _).
  repeat lazymatch goal with |- _ /\ _ => split end; try assumption; lia.
Qed.
Lemma AHI_relro : forall L RNG st LB m, AHEAP_I L RNG st LB m -> forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros L RNG st LB m H. eapply AHEAP_P_relro. exact H. Qed.
Lemma AHI_rtcells : forall L RNG st LB m, AHEAP_I L RNG st LB m -> artcells m.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L RNG st LB m (_ & _ & [X [AR _]] & _).
  destruct AR as (_ & RT & _ & _ & _ & _ & _ & _ & _ & RT2 & _ & RT3).
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                  & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28).
  destruct RT2 as (Q1 & Q2 & Q3).
  destruct RT3 as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17).
  unfold artcells. repeat lazymatch goal with |- _ /\ _ => split end; assumption.
Qed.
Lemma hb_cases : forall L st X LB m p A n,
  alayout_ok L -> AREP AHI L st X m -> ablocks L st X LB -> In (HB p A n) LB ->
  (exists b, In b (x_busy X) /\ xb_st b = BLive p /\ xb_user L b = A /\ xb_n b = n
      /\ 1 <= xb_class b < K_NUM_CLASSES /\ 1 <= n <= AREQMAX /\ rounded_size n + rz_size n <= size_of_class (xb_class b)
      /\ (a_live st) !! p = Some (CPrim (xb_class b) n) /\ is_primary n = true
      /\ 0 <= xb_slot b < ndist st (xb_class b)
      /\ aregion L (xb_class b) <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <= aregion L (xb_class b) + c_allocated_user (get_cls st (xb_class b))
      /\ al_res L <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <= al_res L + 137439023104)
  \/ (exists mb ms, (a_live st) !! p = Some (CSec mb ms n) /\ A = mb + SEC_UOFF /\ sec_wf1 L (CSec mb ms n) /\ is_primary n = false
      /\ In (CSec mb ms n) (sec_chunks_of st)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L st X LB m p A n ALO AR BL Hin.
  pose proof AR as AR0. destruct AR0 as (WF & _). pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (proj1 BL p A n Hin) as [(b & Hb & Sb & Ub & Nb)|(mb & ms & Lp & EA & G)].
  - left. exists b. destruct (BUSY b Hb) as [CLB M]. rewrite Sb in M. destruct M as (N0 & FIT & _ & _ & _ & LV).
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split; [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    pose proof (ao_space L ALO) as RSP. subst n.
    repeat lazymatch goal with |- _ /\ _ => split end; try assumption; try reflexivity; try (clear -CLB N0 KB; lia).
    all: try (unfold is_primary, needed0, K_MAX_SIZE; apply Z.leb_le; clear -FIT QS; lia).
    all: unfold xb_alloc, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *; clear -P5 P4 Q1 Q2 CLB RSP; lia.
  - right. exists mb, ms. pose proof G as G0. cbn [sec_wf1] in G0. destruct G0 as (_ & _ & _ & _ & _ & G6 & _).
    repeat lazymatch goal with |- _ /\ _ => split end; try assumption.
    unfold sec_chunks_of, achunks. apply List.filter_In. split; [| reflexivity]. apply in_app_iff. left.
    apply in_map_iff. exists (p, CSec mb ms n). split; [reflexivity|]. apply list_elem_of_In. apply elem_of_map_to_list. exact Lp.
Qed.
Lemma AHI_block_bounds : forall L RNG st LB m b,
  AHEAP_I L RNG st LB m -> In b LB -> AIMG_HI <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L RNG st LB m b AH Hin. destruct b as [[p|cls] A n]; cbn [ab_addr ab_size].
  - pose proof (AHEAP_P_hb_range _ L RNG st LB m p A n AH Hin) as (R1 & R2 & R3 & R4). apply ablk_lin in R1. unfold AIMG_HI in *. clear -R1 R2 R3. lia.
  - destruct AH as (ALO & _ & [X [_ (_ & BF & _)]] & _). destruct (BF cls A n Hin) as (K1 & K2 & K3).
    pose proof (ao_fake L ALO) as FK. pose proof (aobj_img _ _ FK ltac:(clear; lia)) as FKI.
    unfold aobj, AIMG_HI in *. clear -K1 K2 K3 FK FKI. lia.
Qed.
Lemma nodup_map_inj : forall {A B} (f : A -> B) (l : list A) x y,
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof using . ltac2:(PinC.pin_clear []).
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|a' l' NI ND']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; [reflexivity| | |].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - apply IH; assumption.
Qed.
Lemma nodup_filter_map_inj : forall {A B} (g : B -> bool) (f : A -> B) (l : list A) x y,
  List.NoDup (List.filter g (map f l)) -> In x l -> In y l -> f x = f y -> g (f x) = true -> x = y.
Proof using . ltac2:(PinC.pin_clear []).
  intros A B g f l. induction l as [|a l IH]; intros x y ND Hx Hy E G; [destruct Hx|].
  cbn in ND.
  destruct Hx as [Hx|Hx], Hy as [Hy|Hy].
  - subst. reflexivity.
  - subst a. exfalso. rewrite G in ND. inversion ND as [|a' l' NI ND']; subst. apply NI. apply List.filter_In. split; [rewrite E; apply in_map; exact Hy| exact G].
  - subst a. exfalso. rewrite <- E, G in ND. inversion ND as [|a' l' NI ND']; subst. apply NI. apply List.filter_In. split; [apply in_map; exact Hx| exact G].
  - apply IH; try assumption. destruct (g (f a)); [inversion ND; assumption| exact ND].
Qed.
Lemma AHI_blocks_disjoint : forall L RNG st LB m b1 b2,
  AHEAP_I L RNG st LB m -> In b1 LB -> In b2 LB -> b1 <> b2 ->
  ab_addr b1 + ab_size b1 <= ab_addr b2 \/ ab_addr b2 + ab_size b2 <= ab_addr b1.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L RNG st LB m b1 b2 AH H1 H2 NE.
  pose proof AH as (ALO & _ & [X [AR BL]] & HFK). cbn [AHI ah_fake] in HFK.
  pose proof (ao_res L ALO) as ORS. pose proof (ao_fake L ALO) as OFK. pose proof (ad_fake_res L ALO) as D_f_res. unfold aobj, adisj in ORS, OFK, D_f_res.
  destruct b1 as [[p1|c1] A1 n1]; destruct b2 as [[p2|c2] A2 n2]; cbn [ab_addr ab_size].
  -
    assert (NEP : p1 <> p2).
    { intros <-. pose proof BL as (_ & _ & NDI & _).
      assert (E : HB p1 A1 n1 = HB p1 A2 n2).
      { apply (nodup_filter_map_inj (fun k => match k with ABHeap _ => true | _ => false end) ab_kind LB); try assumption; try reflexivity.
        unfold hb_ids in NDI. clear -NDI. induction LB as [|b LB IH]; cbn; [constructor|]. cbn in NDI.
        destruct b as [[q|c] B k]; cbn in NDI |- *; [| apply IH; exact NDI]. inversion NDI as [|q' l' NI ND']; subst. constructor; [| apply IH; exact ND'].
        intros Hin. apply NI. apply List.filter_In in Hin. destruct Hin as [Hin _]. apply in_map_iff in Hin. destruct Hin as (b' & Eb & Hb').
        apply in_flat_map. exists b'. split; [exact Hb'|]. destruct b' as [[q''|c''] B' k']; cbn in Eb |- *; [| discriminate]. injection Eb as ->. left; reflexivity. }
      exact (NE E). }
    destruct (hb_cases L st X LB m p1 A1 n1 ALO AR BL H1) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & _ & KB & P5 & P4 & R1 & R2)|(mb & ms & Lp & EA & G & _ & INC)];
    destruct (hb_cases L st X LB m p2 A2 n2 ALO AR BL H2) as [(b' & Hb' & Sb' & Ub' & Nb' & CLB' & NB' & FIT' & LV' & _ & KB' & P5' & P4' & R1' & R2')|(mb' & ms' & Lp' & EA' & G' & _ & INC')].
    +
      destruct AR as (WF & _). pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
      assert (NEB : b <> b') by (intros <-; apply NEP; rewrite Sb in Sb'; injection Sb' as E; exact E).
      pose proof (rounded_size_ge (xb_n b)) as RG. pose proof (rz_size_ge16 (xb_n b)) as RZ.
      pose proof (rounded_size_ge (xb_n b')) as RG'. pose proof (rz_size_ge16 (xb_n b')) as RZ'.
      pose proof (size_of_class_facts (xb_class b) CLB) as [QS _]. pose proof (size_of_class_facts (xb_class b') CLB') as [QS' _].
      assert (SL : xb_alloc L b + size_of_class (xb_class b) <= xb_alloc L b' \/ xb_alloc L b' + size_of_class (xb_class b') <= xb_alloc L b).
      { destruct (Z.eq_dec (xb_class b) (xb_class b')) as [EC|NC].
        -
          destruct (PERC (xb_class b) CLB) as (Q1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
          assert (NK : xb_slot b <> xb_slot b').
          { intros EK. apply NEB. apply (nodup_map_inj xb_slot (List.filter (fun x => xb_class x =? xb_class b) (x_busy X))).
            - apply List.NoDup_app_remove_l in ND. apply List.NoDup_app_remove_l in ND. exact ND.
            - apply List.filter_In. split; [exact Hb| apply Z.eqb_refl].
            - apply List.filter_In. split; [exact Hb'| rewrite EC; apply Z.eqb_refl].
            - exact EK. }
          unfold xb_alloc. rewrite <- EC. apply slots_disjoint; [clear -KB; lia| clear -KB'; lia| exact NK| clear -QS; lia].
        -
          destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _). destruct (PERC (xb_class b') CLB') as (Q1' & Q2' & _).
          unfold K_FREEARR_OFF in Q2, Q2'.
          destruct (Z.lt_ge_cases (xb_class b) (xb_class b')) as [LT|GE].
          + left. pose proof (regions_sep L (xb_class b) (xb_class b') LT) as RS. unfold K_REGION in RS. clear -RS P4 P5' Q1 Q2. lia.
          + right. pose proof (regions_sep L (xb_class b') (xb_class b) ltac:(clear -GE NC; lia)) as RS. unfold K_REGION in RS. clear -RS P4' P5 Q1' Q2'. lia. }
      subst A1 n1 A2 n2. unfold xb_user. clear -SL FIT FIT' RG RZ RG' RZ' NB NB'. lia.
    + cbn [sec_wf1] in G'. destruct G' as (G1 & G2 & G3 & G4 & G5 & G6 & (_ & _ & Cr & _)).
      pose proof (sec_facts n2 ltac:(clear -G5; lia) G6) as SF. subst A2. unfold SEC_UOFF, xb_user in *. subst A1 n1.
      pose proof (rounded_size_ge (xb_n b)) as RG. pose proof (rz_size_ge16 (xb_n b)) as RZ.
      clear -R1 R2 FIT RG RZ Cr G3 G4 G5 SF NB. lia.
    + cbn [sec_wf1] in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & (_ & _ & Cr & _)).
      pose proof (sec_facts n1 ltac:(clear -G5; lia) G6) as SF. subst A1. unfold SEC_UOFF, xb_user in *. subst A2 n2.
      pose proof (rounded_size_ge (xb_n b')) as RG. pose proof (rz_size_ge16 (xb_n b')) as RZ.
      clear -R1' R2' FIT' RG RZ Cr G3 G4 G5 SF NB'. lia.
    +
      destruct AR as (WF & _ & _ & _ & _ & _ & HS & _). cbn [AHI ah_sec] in HS. unfold ASEC_of in HS.
      destruct HS as ((_ & _ & _ & _ & _ & _ & [ND PW]) & _).
      cbn [sec_wf1] in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & _). cbn [sec_wf1] in G'. destruct G' as (G1' & G2' & G3' & G4' & G5' & G6' & _).
      pose proof (sec_facts n1 ltac:(clear -G5; lia) G6) as SF. pose proof (sec_facts n2 ltac:(clear -G5'; lia) G6') as SF'.
      assert (NEC : CSec mb ms n1 <> CSec mb' ms' n2).
      { intros EC. apply NEP.
        assert (E : (p1, CSec mb ms n1) = (p2, CSec mb' ms' n2)); [| injection E as E1 _ _ _; exact E1].
        apply (nodup_filter_map_inj is_sec snd (map_to_list (a_live st))).
        - unfold sec_chunks_of, achunks in ND. rewrite filter_is_sec_app in ND. apply List.NoDup_app_remove_r in ND. exact ND.
        - apply list_elem_of_In. apply elem_of_map_to_list. exact Lp.
        - apply list_elem_of_In. apply elem_of_map_to_list. exact Lp'.
        - cbn. exact EC.
        - reflexivity. }
      pose proof (PW _ _ INC INC' NEC) as D. cbn [sec_mb sec_ms] in D. subst A1 A2. unfold SEC_UOFF. clear -D G4 G4' G5 G5' SF SF'. lia.
  - exfalso; exact (HFK _ _ _ H2).
  - exfalso; exact (HFK _ _ _ H1).
  - exfalso; exact (HFK _ _ _ H1).
Qed.
Lemma wr_at_join : forall m A a b, wr_at asegs m A a -> wr_at asegs m (A + a) b -> 0 <= a -> 0 <= b -> wr_at asegs m A (a + b).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A a b (W0 & W1 & W) (V0 & V1 & V) Ha Hb. split; [exact W0|]. split; [lia|].
  intros i Hi. destruct (Z_lt_le_dec i a) as [L|G]; [apply W; lia|]. replace (A + i) with (A + a + (i - a)) by lia. apply V. lia.
Qed.
Lemma wr_at_nil : forall m A, 0 <= A <= 2^64 -> wr_at asegs m A 0.
Proof using . ltac2:(PinC.pin_clear []). intros m A H. split; [lia|]. split; [lia|]. intros i Hi. lia. Qed.
Lemma wr_of_cells : forall m A cs, rw_cells asegs m A cs -> wr_at asegs m A (Z.of_nat (cells_size cs)).
Proof using . ltac2:(PinC.pin_clear []). intros m A cs [_ W]. exact W. Qed.
Lemma wr_of_junk : forall m A n, 0 <= n -> junk_at m A n -> wr_at asegs m A n.
Proof using . ltac2:(PinC.pin_clear []). intros m A n Hn [bs H]. pose proof (wr_of_cells _ _ _ H) as W. cbn [cells_size
  csize] in W. rewrite Nat.add_0_r, Z2Nat.id in W by exact Hn. exact W. Qed.
Lemma wr_of_fill : forall m A n v, 0 <= n -> fill_at m A n v -> wr_at asegs m A n.
Proof using . ltac2:(PinC.pin_clear []). intros m A n v Hn H. apply (wr_of_junk m A n Hn). eapply fill_is_junk. exact H.
  Qed.
Lemma wr_of_azero : forall m A n, azero m A n -> wr_at asegs m A n.
Proof using . ltac2:(PinC.pin_clear []). intros m A n [_ W]. exact W. Qed.
Lemma region_shadow_wr : forall L st X m c,
  AREP AHI L st X m -> 1 <= c < K_NUM_CLASSES -> wr_at asegs m (shad (aregion L c)) (shlen K_REGION).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L st X m c AR Hc.
  pose proof AR as ((SBE & PAE & SAL & SLO & SHI & PERC & _) & _ & _ & _ & CLS & _ & _ & _ & _ & _ & AVL & _).
  destruct (CLS c Hc) as (_ & (_ & _ & FAS) & _ & [SSH SFILL]). destruct (AVL c Hc) as [AZ1 AZ2].
  destruct (PERC c Hc) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _).
  pose proof (size_of_class_facts c Hc) as [QS QS16].
  set (r := get_cls st c) in *. set (S := size_of_class c) in *.
  pose proof (aregion_mod L c SAL) as RM.
  assert (AL8 : c_allocated_user r mod 8 = 0) by (apply (mod16_of_class _ S); [exact A3| exact QS16| clear -QS; lia]).
  assert (SL : forall k : nat, Z.of_nat k <= ndist st c -> wr_at asegs m (shad (aregion L c)) (shlen (Z.of_nat k * S))).
  { induction k as [|k IH]; intros Hk.
    - cbn [Z.of_nat]. rewrite Z.mul_0_l. unfold shlen; cbn. apply wr_at_nil. rewrite shad_div. unfold ASHOFF. pose proof (alayout_space L) as _.
      unfold aregion, K_REGION. unfold K_NUM_CLASSES in Hc. clear -SLO SHI Hc. unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. Z.div_mod_to_equations. nia.
    - replace (shlen (Z.of_nat (Datatypes.S k) * S)) with (shlen (Z.of_nat k * S) + shlen S)
        by (rewrite !shlen_div; clear -QS16 QS; Z.div_mod_to_equations; nia).
      apply wr_at_join; [apply IH; lia| | rewrite shlen_div; clear -QS; Z.div_mod_to_equations; nia| rewrite shlen_div; clear -QS; Z.div_mod_to_equations; lia].
      pose proof (SSH (Z.of_nat k) ltac:(lia)) as CK. apply wr_of_cells in CK. cbn [cells_size csize] in CK. rewrite Nat.add_0_r, Z2Nat.id in CK by (rewrite shlen_div; clear -QS; Z.div_mod_to_equations; lia).
      replace (shad (aregion L c) + shlen (Z.of_nat k * S)) with (shad (aslot_addr L c (Z.of_nat k))); [exact CK|].
      unfold aslot_addr. fold S. rewrite shad_add_shlen; [reflexivity|]. clear -RM. Z.div_mod_to_equations. lia. }
  assert (ND : Z.of_nat (Z.to_nat (ndist st c)) = ndist st c /\ ndist st c * S = c_allocated_user r).
  { unfold ndist. fold r S. split; [| clear -A1 A3 QS; Z.div_mod_to_equations; nia]. apply Z2Nat.id. apply Z.div_pos; clear -A1 QS; lia. }
  destruct ND as [ND1 ND2].
  pose proof (SL (Z.to_nat (ndist st c)) ltac:(rewrite ND1; lia)) as W1. rewrite ND1, ND2 in W1. clear SL.
  pose proof SFILL as W2. apply wr_of_fill in W2; [| apply shlen_nonneg; clear -A1; lia].
  pose proof (wr_of_azero _ _ _ AZ1) as W3. pose proof FAS as W4. apply wr_of_junk in W4; [| apply shlen_nonneg; clear -A5 A6; lia]. pose proof (wr_of_azero _ _ _ AZ2) as W5.
  fold r in W2, W3, W4, W5.
  assert (E2 : shad (aregion L c + c_allocated_user r) = shad (aregion L c) + shlen (c_allocated_user r)) by (apply shad_add_shlen; clear -RM; Z.div_mod_to_equations; lia).
  assert (E3 : shad (aregion L c + c_mapped_user r) = shad (aregion L c) + (shlen (c_allocated_user r) + shlen (c_mapped_user r - c_allocated_user r))).
  { rewrite shad_add_shlen by (clear -RM; Z.div_mod_to_equations; lia). rewrite !shlen_div. clear -AL8 A4. unfold K_USER_MAP in A4. Z.div_mod_to_equations. lia. }
  assert (E4 : shad (afreearr L c) = shad (aregion L c) + (shlen (c_allocated_user r) + shlen (c_mapped_user r - c_allocated_user r) + shlen (K_FREEARR_OFF - c_mapped_user r))).
  { unfold afreearr. rewrite shad_add_shlen by (clear -RM; Z.div_mod_to_equations; lia). rewrite !shlen_div. unfold K_FREEARR_OFF, K_USER_MAP in *. clear -AL8 A4. Z.div_mod_to_equations. lia. }
  assert (E5 : shad (afreearr L c + c_mapped_free_array r) = shad (aregion L c) + (shlen (c_allocated_user r) + shlen (c_mapped_user r - c_allocated_user r) + shlen (K_FREEARR_OFF - c_mapped_user r) + shlen (c_mapped_free_array r))).
  { unfold afreearr. rewrite <- Z.add_assoc. rewrite shad_add_shlen by (clear -RM; Z.div_mod_to_equations; lia). rewrite !shlen_div. unfold K_FREEARR_OFF, K_USER_MAP, K_FREEARR_MAP in *. clear -AL8 A4 A7. Z.div_mod_to_equations. lia. }
  replace (shlen K_REGION) with (shlen (c_allocated_user r) + shlen (c_mapped_user r - c_allocated_user r) + shlen (K_FREEARR_OFF - c_mapped_user r) + shlen (c_mapped_free_array r) + shlen (K_FREEARR_MAX - c_mapped_free_array r))
    by (rewrite !shlen_div; unfold K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_USER_MAP, K_FREEARR_MAP in *; clear -AL8 A4 A7; Z.div_mod_to_equations; lia).
  apply wr_at_join; [| rewrite <- E5; exact W5| rewrite !shlen_div; unfold K_FREEARR_OFF in *; clear -A1 A2 A5 A6; Z.div_mod_to_equations; lia| apply shlen_nonneg; clear -A6; unfold K_FREEARR_MAX in *; lia].
  apply wr_at_join; [| rewrite <- E4; exact W4| rewrite !shlen_div; unfold K_FREEARR_OFF in *; clear -A1 A2; Z.div_mod_to_equations; lia| apply shlen_nonneg; clear -A5 A6; lia].
  apply wr_at_join; [| rewrite <- E3; exact W3| rewrite !shlen_div; clear -A1; Z.div_mod_to_equations; lia| apply shlen_nonneg; unfold K_FREEARR_OFF in *; clear -A2; lia].
  apply wr_at_join; [exact W1| rewrite <- E2; exact W2| apply shlen_nonneg; clear -A1; lia| apply shlen_nonneg; clear -A1; lia].
Qed.
Lemma busy_of_of_In : forall L st X b, awf L st X -> In b (x_busy X) -> busy_of X (xb_class b) (xb_slot b) = Some b.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L st X b WF Hb. pose proof WF as (_ & _ & _ & _ & _ & PERC & _ & BUSY & _).
  destruct (BUSY b Hb) as [CLB _]. destruct (PERC (xb_class b) CLB) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
  apply List.NoDup_app_remove_l in ND. apply List.NoDup_app_remove_l in ND. unfold busy_slots in ND.
  unfold busy_of. destruct (List.find (fun b0 => (xb_class b0 =? xb_class b) && (xb_slot b0 =? xb_slot b)) (x_busy X)) as [b'|] eqn:E.
  - apply find_some in E. destruct E as [HIn HP]. apply andb_true_iff in HP. destruct HP as [HP1 HP2]. apply Z.eqb_eq in HP1. apply Z.eqb_eq in HP2.
    f_equal. apply (nodup_map_inj xb_slot (List.filter (fun x => xb_class x =? xb_class b) (x_busy X)) b' b ND).
    + apply List.filter_In. split; [exact HIn| rewrite HP1; apply Z.eqb_refl].
    + apply List.filter_In. split; [exact Hb| apply Z.eqb_refl].
    + exact HP2.
  - exfalso. pose proof (find_none _ _ E b Hb) as F. cbn beta in F. rewrite !Z.eqb_refl in F. discriminate.
Qed.
Lemma block_shadow_of_cb : forall m A n,
  0 < n -> A mod 8 = 0 -> 0 <= A -> A + n <= 2^47 ->
  rw_cells asegs m (shad A) [CB (Z.to_nat (granules n)) (block_shadow_bytes n)] ->
  ablock_shadow m A n.
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n Hn AL A0 AH H.
  assert (LB : length (block_shadow_bytes n) = Z.to_nat (granules n)) by (apply length_block_shadow_bytes; lia).
  assert (GE : granules n = n / 8 + (if n mod 8 =? 0 then 0 else 1)).
  { rewrite (C7_11.ASec.granules_eq n) by lia. rewrite shlen_div. reflexivity. }
  unfold block_shadow_bytes in H. rewrite shlen_div in H.
  destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0].
  - rewrite app_nil_r in H. rewrite GE, Z.add_0_r in H. eapply chunks_ablock_shadow; [exact Hn| exact AL| exact A0| exact AH| exact H|].
    intros NE. exfalso. exact (NE M0).
  - rewrite GE in H. replace (Z.to_nat (n / 8 + 1)) with (Z.to_nat (n / 8) + 1)%nat in H by (Z.div_mod_to_equations; lia).
    destruct (cb_take m (shad A) (n / 8 + 1) (n / 8) _ ltac:(rewrite Z2Nat.inj_add by (Z.div_mod_to_equations; lia); cbn [Z.to_nat Pos.to_nat]; exact H) ltac:(Z.div_mod_to_equations; lia)) as [H1 H2].
    rewrite firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in H1 by (rewrite repeat_length; lia).
    rewrite skipn_app, repeat_length, Nat.sub_diag, skipn_O, skipn_all2 in H2 by (rewrite repeat_length; lia). cbn [app] in H2.
    replace (n / 8 + 1 - n / 8) with 1 in H2 by lia.
    eapply chunks_ablock_shadow; [exact Hn| exact AL| exact A0| exact AH| exact H1|].
    intros _. eapply rw_cells_recast; [exact H2| cbn; tauto| reflexivity| reflexivity].
Qed.
Theorem AHI_block : forall L RNG st LB m p A n,
  AHEAP_I L RNG st LB m -> In (HB p A n) LB ->
  1 <= n <= AREQMAX /\
  ablock_range A n /\ rng RNG A n /\ rng RNG (shad A) (shlen (n + 7)) /\ ablock_shadow m A n
  /\ wr_at asegs m A n
  /\ (exists ch, (a_live st) !! p = Some ch /\ chunk_size ch = n /\ (is_primary n = false -> A = chunk_user_beg ch))
  /\ exists RLO RHI, RLO mod 4096 = 0 /\ RHI mod 4096 = 0 /\ RLO + 64 <= A /\ A + n + 64 <= RHI
       /\ rng RNG (shad RLO) (shlen (RHI - RLO)) /\ wr_at asegs m (shad RLO) (shlen (RHI - RLO)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L RNG st LB m p A n AH Hin.
  pose proof (AHEAP_P_hb_range _ L RNG st LB m p A n AH Hin) as BR.
  pose proof AH as (ALO & ARNG & [X [AR BL]] & HFK).
  pose proof ARNG as (RIMG & RT4 & RCTX & RNO & RSTO & RRI & RFK & RSFK & RDTLS & RCLS & RPA & RSECS & RPSH).
  pose proof AR as (WF & _ & _ & _ & CLS & _ & HS & _). pose proof WF as (SBE & PAE & SAL & SLO & SHI & PERC & _).
  cbn [AHI ah_sec] in HS. unfold ASEC_of in HS. pose proof HS as ((_ & _ & _ & _ & _ & WF1 & _) & (order & PO & _ & _ & PER) & _ & PZ & _).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4). pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS.
  destruct (hb_cases L st X LB m p A n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & P5 & P4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  -
    set (c := xb_class b) in *. set (k := xb_slot b) in *. set (S := size_of_class c) in *.
    pose proof (size_of_class_facts c CLB) as [QS QS16].
    destruct (PERC c CLB) as (A1 & A2 & A3 & A4 & _). destruct (RCLS c CLB) as (RREG & RSREG & _). cbv zeta in RREG, RSREG.
    pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ16. pose proof (rz_size_facts n ltac:(clear -NB; lia)) as [_ RZM].
    pose proof (aregion_mod L c SAL) as RM. pose proof (slot_aligned L c k SAL ltac:(exact CLB)) as AL16.
    assert (EAB : xb_alloc L b = aslot_addr L c k) by reflexivity.
    subst A. unfold xb_user in *. rewrite EAB in *. rewrite Nb in *.
    assert (A8 : (aslot_addr L c k + rz_size n) mod 8 = 0) by (clear -AL16 RZM; Z.div_mod_to_equations; lia).
    unfold K_FREEARR_OFF, K_NUM_CLASSES in *.
    split; [exact NB|]. split; [exact BR|].
    split. { eapply rng_sub'; [exact RREG|]. clear -P5 P4 A1 FIT RG RZ16. lia. }
    split. { eapply rng_sub'; [exact RSREG|]. rewrite !shad_div, !shlen_div. unfold K_USER_MAP in A4. clear -P5 P4 A1 FIT RG RZ16 RM A4 A8. Z.div_mod_to_equations. lia. }
    destruct (CLS c CLB) as (_ & _ & [SL _] & [SSH _]).
    pose proof (SSH k KB) as SH. rewrite (busy_of_of_In L st X b WF Hb) in SH. cbn [slot_shadow_bytes] in SH. rewrite Sb, Nb in SH. fold S in SH.
    pose proof (chunk_shadow_geo L st X c k n ALO WF CLB KB ltac:(clear -NB; lia) FIT) as (SE & G2 & GEq & G0 & GF & _).
    pose proof (shlen_nonneg (rz_size n) ltac:(lia)) as SRZ. pose proof (shlen_nonneg (n + 7) ltac:(lia)) as SG7.
    assert (LBS : length (block_shadow_bytes n) = Z.to_nat (granules n)) by (apply length_block_shadow_bytes; lia).
    replace (Z.to_nat (shlen S)) with (Z.to_nat (shlen (rz_size n)) + Z.to_nat (granules n) + Z.to_nat (shlen S - shlen (rz_size n) - granules n))%nat in SH
      by (generalize SRZ SG7 GF; subst S; clear; unfold granules; intros; lia).
    destruct (cb_split3_gen m _ _ _ _ _ _ _ ltac:(apply repeat_length) LBS ltac:(apply repeat_length) SH) as (_ & SHU & _).
    rewrite Z2Nat.id in SHU by lia. rewrite <- SE in SHU.
    split. { eapply block_shadow_of_cb; [clear -NB; lia| exact A8| destruct BR as (B1 & _); apply ablk_lin in B1; clear -B1; lia| destruct BR as (_ & _ & B3 & _); clear -B3; lia| exact SHU]. }
    pose proof (SL k KB) as SLK. rewrite (busy_of_of_In L st X b WF Hb) in SLK. unfold aslot_busy in SLK. cbv zeta in SLK. rewrite Sb in SLK.
    destruct SLK as (_ & _ & UJ). rewrite EAB, Nb in UJ. fold S in UJ.
    split. { eapply wr_at_sub'; [apply (wr_of_junk m _ (S - rz_size n)); [clear -FIT RG NB; lia| exact UJ]| destruct BR as (B1 & _); apply ablk_lin in B1; clear -B1; lia| clear; lia| clear -FIT RG NB; lia]. }
    split. { exists (CPrim c n). split; [exact LV|]. split; [reflexivity|]. intros P. rewrite PRIM in P. discriminate. }
    exists (aregion L c - 32768), (aregion L c + UWIN).
    pose proof (proj2 A2) as MUW. pose proof (RPSH c CLB) as RWIN.
    assert (GEO : aregion L (c - 1) + K_REGION = aregion L c /\ aregion L 0 = al_space_beg L
                  /\ aregion L (c - 1) mod 4096 = 0 /\ 0 <= aregion L (c - 1) /\ aregion L c mod 65536 = 0).
    { unfold aregion, K_REGION. unfold K_ALIGN in SAL. clear -SAL SP1 CLB. repeat split; first [nia | Z.div_mod_to_equations; nia]. }
    destruct GEO as (GE1 & GE0 & GAL & GNN & GC16). unfold K_REGION in GE1. unfold UWIN in *.
    split; [clear -GC16; Z.div_mod_to_equations; lia|]. split; [clear -GC16; Z.div_mod_to_equations; lia|].
    split; [clear -P5 RZ16; lia|]. split; [clear -P4 A1 A2 FIT RG MUW; lia|].
    assert (ESH : shad (aregion L c - 32768) = shad (aregion L c) - 4096 /\ shlen (aregion L c + 1073741824 - (aregion L c - 32768)) = shlen 1073741824 + 4096).
    { rewrite !shad_div, !shlen_div. clear -GC16. Z.div_mod_to_equations. lia. }
    destruct ESH as [ESH1 ESH2]. rewrite ESH1, ESH2.
    split; [exact RWIN|].
    assert (W2 : wr_at asegs m (shad (aregion L (c - 1))) (shlen K_REGION + shlen K_REGION)).
    { apply wr_at_join; [| | apply shlen_nonneg; unfold K_REGION; clear; lia| apply shlen_nonneg; unfold K_REGION; clear; lia].
      * destruct (Z.eq_dec c 1) as [C1|C1].
        { rewrite C1. change (1 - 1) with 0. rewrite GE0. exact (wr_of_azero _ _ _ PZ). }
        eapply region_shadow_wr; [exact AR| unfold K_NUM_CLASSES; clear -CLB C1; lia].
      * rewrite <- shad_add_shlen by (rewrite <- GAL; clear -GAL; Z.div_mod_to_equations; lia). unfold K_REGION. rewrite GE1.
        eapply region_shadow_wr; [exact AR| unfold K_NUM_CLASSES; exact CLB]. }
    eapply wr_at_sub'; [exact W2| | |].
    + rewrite shad_div. unfold ASHOFF. clear -GNN GE1. Z.div_mod_to_equations. lia.
    + rewrite !shad_div. clear -GE1 GC16 GNN. Z.div_mod_to_equations. lia.
    + rewrite !shad_div, !shlen_div. unfold K_REGION. clear -GE1 GC16 GNN. Z.div_mod_to_equations. lia.
  -
    pose proof G as G0. cbn [sec_wf1] in G0. destruct G0 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
    apply ablk_lin in G2.
    pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (NBg & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB). rewrite <- G4 in MSE, MSR, MSM, MSB.
    pose proof (proj1 (Forall_forall _ _) RSECS _ INC) as [RC RSC]. cbn [sec_mb sec_ms] in RC, RSC.
    pose proof (Permutation_in _ (Permutation_sym PO) INC) as INO. apply In_nth_error in INO. destruct INO as [i Hi].
    destruct (PER i _ Hi) as (lv & LVE & CH).
    assert (LVT : lv = true) by (apply (proj2 LVE); exists p; exact Lp). subst lv.
    cbn [asec_chunk] in CH. destruct CH as (_ & _ & _ & _ & _ & UJ & SF1 & SU & SF2). unfold SEC_UOFF, K_HIGH_MEM in *. subst A.
    assert (SG : shad (mb + 6144) = shad mb + 768 /\ shad mb + ms / 8 = shad (mb + ms) /\ 768 + granules n <= ms / 8 /\ 0 <= granules n /\ shlen ms = ms / 8
                 /\ (mb + 6144) mod 8 = 0 /\ 0 <= shad mb).
    { unfold granules. rewrite !shad_div, !shlen_div. unfold ASHOFF. clear -G1 G2 NBg RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
    destruct SG as (SG1 & SG2 & SG3 & SG4 & SG5 & SG6 & SG7).
    split; [clear -G5; lia|]. split; [exact BR|].
    split; [eapply rng_sub'; [exact RC|]; clear -NSE RSR MSR NBg; lia|].
    split; [eapply rng_sub'; [exact RSC|]; rewrite !shad_div, !shlen_div; rewrite shad_div in SG2; unfold ASHOFF in *; clear -G1 NSE RSR MSR NBg; Z.div_mod_to_equations; lia|].
    split. { eapply block_shadow_of_cb; [clear -NBg; lia| exact SG6| clear -G2; lia| clear -G3 NSE RSR MSR NBg; lia| unfold sec_user_shadow in SU; exact SU]. }
    split. { eapply wr_at_sub'; [apply (wr_of_junk m _ (ms - 6144)); [clear -MSR NSE RSR NBg; lia| exact UJ]| clear -G2; lia| clear; lia| clear -MSR NSE RSR NBg; lia]. }
    split. { exists (CSec mb ms n). split; [exact Lp|]. split; [reflexivity|]. intros _. cbn [chunk_user_beg]. unfold PG. rewrite RZ. clear; lia. }
    exists mb, (mb + ms). split; [exact G1|]. split; [clear -G1 MSM; Z.div_mod_to_equations; lia|]. split; [clear; lia|]. split; [clear -MSR NSE RSR NBg; lia|].
    replace (mb + ms - mb) with ms by (clear; lia). rewrite SG5.
    split; [exact RSC|].
    pose proof SF1 as W1. apply wr_of_fill in W1; [| clear; lia].
    pose proof SF2 as W3. apply wr_of_fill in W3; [| clear -SG3 SG4; lia].
    pose proof (wr_of_cells _ _ _ SU) as W2. cbn [cells_size csize] in W2. rewrite Nat.add_0_r, Z2Nat.id in W2 by exact SG4.
    replace (ms / 8) with (768 + (granules n + (ms / 8 - 768 - granules n))) by (clear -SG3; lia).
    apply wr_at_join; [exact W1| | clear; lia| clear -SG3 SG4; lia].
    rewrite <- SG1. apply wr_at_join; [exact W2| exact W3| exact SG4| clear -SG3 SG4; lia].
Qed.
End CANSEC2.
End AInstanceM.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module AMalloc.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Frame Arr ITree
  Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto ABase.
Import C7_1.ABase.
Import AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.

Import AsanRuntimeState.ADepot_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface
  AsanRuntimeState.ARep.
Import C7_1.ARep.
Import AsanRuntimeState.AHeapP.
Import C7_1.AHeapP C7_11.ASec C7_5.F_amalloc_arep C7_11.AMallocPG C7_13.AMallocS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Section S.
Variable DI : ADepotIface.
Variables (AQ : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC_of AFK).
Hypothesis PR : poison_remap_stmt.
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI.
Hypothesis CI_OK2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI.
Theorem amalloc_all : amalloc_stmt CI (AHEAP_P (AH DI AQ ASEC_of AFK)).
Proof using rc DI AQ AFK HL PR CI CI_OK CI_OK2. ltac2:(PinC.pin_clear [@rc; @DI; @AQ; @AFK; @HL; @PR; @CI; @CI_OK;
  @CI_OK2]).
  unfold amalloc_stmt. intros.
  destruct (is_primary n) eqn:P.
  - eapply (amalloc_prim DI AQ ASEC_of AFK HL CI CI_OK CI_OK2); eassumption.
  - eapply (amalloc_sec DI AQ AFK HL PR CI CI_OK CI_OK2); eassumption.
Qed.
End S.
End CANSEC1.
End AMalloc.
Module AInstanceF.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Frame Arr ITree
  Nodes Decode InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ABytes ACanary.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABytes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ACanary AsanRuntimeState.ARep.
Import C7_1.ARep.
Import AsanRuntimeState.ARepKit AsanRuntimeState.ARepFrame AsanRuntimeState.ALayout AsanRuntimeState.AHeapP.
Import C7_1.AHeapP C7_5.ARepExt.
Import AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
Import AsanRuntimeState.ADepot_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface.
Import C7_1.AQConst.
Import AsanRuntimeState.ARepQ.
Import C7_1.AQConst C7_1.ARepQ C7_1.ARepQP C7_11.ASec C7_5.ASecFacts C7_11.ASecFrame C7_11.ASecStore C7_2.FsKit
  C7_1.F_adepot C7_11.AInstance C7_1.AFreeGeo C7_4.AFreeRead.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface C7_4.F_afree_arep C7_5.AFreeNull C7_13.F_apoison_remap C7_13.AMalloc
  C7_13.AInstanceM.
Import C7_12.AFreeAll.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Global Set Keyed Unification.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition aci_clear (A k : Z) : Prop := Forall (fun iv => A + k <= fst iv \/ snd iv <= A) aci_I.
End CANSEC1.
Ltac aci_clear_tac := unfold aci_clear, aci_I, drv_img_ranges, AINSTANCE, ATP88, ATSD, ARELRO_LO, ARELRO_HI, AIMG_HI;
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil.
Section CANSEC2.
Context {rc : runConstT}.
Lemma achunk_eq_dec' : forall c1 c2 : achunk, {c1 = c2} + {c1 <> c2}.
Proof using . ltac2:(PinC.pin_clear []). decide equality; apply Z.eq_dec. Defined.
Lemma junk_any : forall m m' A n, junk_at m A n -> wmono asegs m m' -> 0x5f7000 <= A -> junk_at m' A n.
Proof using . ltac2:(PinC.pin_clear [@m; @m'; @WM]). intros m m' A n H WM HA. exact (dc_at_any m m' A n H WM HA). Qed.
Lemma aobj_sub_sclr : forall a n A k, aobj a n -> a <= A -> A + k <= a + n -> sclr A k.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros a n A k (_ & _ & _ & HS & _) H1 H2. unfold sclr in *. lia. Qed.
Lemma aobj_sub_iclr : forall a n A k, aobj a n -> a <= A -> A + k <= a + n -> iclr A k.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros a n A k (_ & HG & _ & _ & HI) H1 H2. unfold iclr in *. lia. Qed.
Section ClientW.
Variables (L : alayout) (st : astate) (X : aconc) (LB : list ablock) (m m' : amem) (W : list (Z * Z)).
Hypothesis ALO : alayout_ok L.
Hypothesis AR : AREP AHI L st X m.
Hypothesis BL : ablocks L st X LB.
Hypothesis HFK : AFK0 L LB m.
Hypothesis MU0 : munch W m m'.
Hypothesis WM : wmono asegs m m'.
Hypothesis CW : Forall (fun iv => aclient_range aci_I LB (ATOP + 4096) (fst iv) (snd iv - fst iv)) W.
Let W' := List.filter nonempty W.
Let MU : munch W' m m' := munch_filter_nonempty W m m' MU0.
Lemma hb_where : forall p B n, In (HB p B n) LB ->
  (exists c, 1 <= c < K_NUM_CLASSES /\ aregion L c <= B /\ B + n <= aregion L c + c_allocated_user (get_cls st c)
             /\ c_allocated_user (get_cls st c) <= K_FREEARR_OFF /\ 1 <= n)
  \/ (exists mb ms, B = mb + 6144 /\ 1 <= n /\ n + 6144 <= ms /\ sec_wf1 L (CSec mb ms n)).
Proof using rc L st X LB m ALO AR BL. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @ALO; @AR; @BL]).
  intros p B n Hin.
  destruct (hb_cases L st X LB m p B n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & P5 & P4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  - left. exists (xb_class b). destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC _ CLB) as (A1 & A2 & _).
    pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user in *.
    split; [exact CLB|]. split; [clear -P5 RZ; lia|]. split; [clear -P4 FIT RG; lia|]. split; [unfold K_FREEARR_OFF in *; clear -A1 A2; lia| clear -NB; lia].
  - right. exists mb, ms. pose proof G as G0. cbn [sec_wf1] in G0. destruct G0 as (_ & _ & _ & G4 & G5 & G6 & _).
    pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    split; [exact EA|]. split; [clear -G5; lia|]. split; [clear -RSR NSE MSR; lia| exact G].
Qed.
Lemma P_img : forall A k, 0 <= k -> A + k <= 0x5f7000 -> aci_clear A k -> disjoint_from W' A k.
Proof using rc L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @W; @ALO; @AR; @BL;
  @HFK; @CW; @W']).
  intros A k Hk HA CLR. subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold AIMG_HI in OFKI.
  pose proof (ao_stack L ALO) as (_ & _ & _ & SB). unfold aobj in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 SB NEV HA. lia.
  - pose proof (proj1 (Forall_forall _ _) CLR iv Hiv) as D. cbn beta in D. clear -D I1 I2 NEV. lia.
  - exfalso; exact (HFK _ _ _ Hf).
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + destruct (hb_where q B n' Hb) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
      * pose proof (alayout_space L ALO) as (SP1 & _). unfold aregion, K_NUM_CLASSES, K_REGION in *. clear -Q1 B1 B2 NEV HA SP1 Hc. nia.
      * cbn [sec_wf1] in Q3. destruct Q3 as (_ & G2 & _). apply ablk_lin in G2. unfold AIMG_HI in G2. clear -G2 B1 B2 NEV HA. lia.
    + exfalso; exact (HFK _ _ _ Hb).
  - clear -K5 NEV HA. lia.
  - destruct (aci_ok1 iv Hiv) as [I0 _]. unfold ASHOFF in *. clear -I0 I1 I2 NEV HA. lia.
  - exfalso; exact (HFK _ _ _ Hf).
Qed.
Lemma P_obj : forall A k, sclr A k -> iclr A k -> 0 <= k -> A + k <= ATOP ->
  (A + k <= al_fake L \/ al_fake L + 11571200 <= A) ->
  (forall p B n, In (HB p B n) LB -> A + k <= B \/ B + n <= A) ->
  disjoint_from W' A k.
Proof using rc L LB m W ALO HFK CW. ltac2:(PinC.pin_clear [@rc; @L; @LB; @m; @W; @ALO; @HFK; @CW; @W']).
  intros A k HS HI Hk HC HF HB. unfold sclr, KLS in HS. unfold iclr, AIMG_LO, AIMG_HI in HI. destruct HI as [HA HI].
  subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold AIMG_HI in OFKI.
  pose proof (ao_stack L ALO) as (_ & _ & S47 & SB). unfold aobj in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 NEV HC. lia.
  - pose proof (proj1 (Forall_forall _ _) aci_ok iv Hiv) as (I0 & _ & I3). unfold AIMG_HI in I3. clear -I0 I1 I2 I3 NEV HI. lia.
  - exfalso; exact (HFK _ _ _ Hf).
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + pose proof (HB q B n' Hb) as D. clear -D B1 B2 NEV Hk. lia.
    + exfalso; exact (HFK _ _ _ Hb).
  - clear -K5 NEV HS Hk. lia.
  - pose proof (proj1 (Forall_forall _ _) aci_ok iv Hiv) as (I0 & _ & I3). unfold AIMG_HI, ASHOFF in *. clear -I0 I1 I2 I3 NEV HS Hk. lia.
  - exfalso; exact (HFK _ _ _ Hf).
Qed.
Lemma P_sh : forall A k, 2148232704 <= A -> 0 <= k -> A + k <= shad ATOP ->
  (A + k <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= A) ->
  disjoint_from W' A k.
Proof using rc L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @W; @ALO; @AR; @BL;
  @HFK; @CW; @W']).
  intros A k HA Hk HC HF.
  assert (HC2 : A + k <= 17594332446720 /\ 8 * (A + k) <= ATOP + 8 * ASHOFF).
  { rewrite shad_div in HC. pose proof ATOP_al16 as A16. unfold ASHOFF in *. clear -HC A16. Z.div_mod_to_equations. lia. }
  clear HC. subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold AIMG_HI in OFKI.
  pose proof OFK as (_ & _ & _ & OFKS & _). unfold sclr, KLS in OFKS.
  pose proof (ao_stack L ALO) as (_ & _ & S47 & SB). unfold aobj in *.
  assert (SF : shad (al_fake L) = al_fake L / 8 + ASHOFF /\ shad (al_fake L + 11571200) = al_fake L / 8 + 1446400 + ASHOFF).
  { rewrite !shad_div. clear -OFK. Z.div_mod_to_equations. lia. }
  destruct SF as [SF1 SF2]. unfold ASHOFF in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 NEV HC2. lia.
  - destruct (aci_ok1 iv Hiv) as [_ I3]. unfold AIMG_HI in I3. clear -I1 I2 I3 NEV HA. lia.
  - exfalso; exact (HFK _ _ _ Hf).
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + destruct (hb_where q B n' Hb) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
      * pose proof (alayout_space L ALO) as (SP1 & _). unfold aregion, K_NUM_CLASSES, K_REGION in *. clear -Q1 B1 B2 NEV HC2 SP1 Hc. nia.
      * cbn [sec_wf1] in Q3. destruct Q3 as (_ & G2 & _). unfold ablk, KLS, AIMG_HI in G2. clear -G2 Q2 B1 B2 NEV HC2 HA. lia.
    + exfalso; exact (HFK _ _ _ Hb).
  - clear -K5 NEV HC2. lia.
  - destruct (aci_ok1 iv Hiv) as [I0 I3]. unfold AIMG_HI in *. clear -I0 I1 I2 I3 NEV HA. lia.
  - exfalso; exact (HFK _ _ _ Hf).
Qed.
Lemma hb_prim_span : forall p B n c,
  In (HB p B n) LB -> 1 <= c < K_NUM_CLASSES -> aregion L c <= B -> B + n <= aregion L c + c_allocated_user (get_cls st c) ->
  al_space_beg L + K_REGION <= B /\ B + n <= al_space_beg L + K_SPACE_SIZE /\ B + n <= aregion L c + K_FREEARR_OFF.
Proof using rc L st X LB m AR. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @AR]).
  intros p B n c Hin Hc Q1 Q2. destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC c Hc) as (A1 & A2 & _).
  unfold aregion, K_NUM_CLASSES, K_REGION, K_SPACE_SIZE, K_FREEARR_OFF in *. change (2^37) with 137438953472. clear -Hc Q1 Q2 A1 A2. nia.
Qed.
Lemma hb_clear_obj : forall A k,
  (   (al_t L <= A /\ A + k <= al_t L + 4096) \/ (al_ctx L <= A /\ A + k <= al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (al_space_beg L + K_SPACE_SIZE <= A /\ A + k <= al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA)
   \/ (al_res L <= A /\ A + k <= al_space_beg L + K_REGION)) ->
  forall p B n, In (HB p B n) LB -> A + k <= B \/ B + n <= A.
Proof using rc L st X LB m ALO AR BL. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @ALO; @AR; @BL]).
  intros A k HR p B n Hin.
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_nodes_res L ALO) as D_n_res.
  pose proof (ad_store_res L ALO) as D_s_res. pose proof (ad_ptr_res L ALO) as D_p_res. pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
  unfold adisj, aobj in *.
  destruct (hb_where p B n Hin) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - pose proof (hb_prim_span p B n c Hin Hc Q1 Q2) as (S1 & S2 & S3).
    unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    clear -HR S1 S2 D_t_res D_c_res D_n_res D_s_res D_p_res RSP ORS. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (Ct & Cc & Cr & Cp & Cn & Cs & _)).
    unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    clear -HR Ct Cc Cr Cp Cn Cs RSP ORS Q2. lia.
Qed.
Lemma hb_clear_fake_obj : forall A k,
  (   (al_t L <= A /\ A + k <= al_t L + 4096) \/ (al_ctx L <= A /\ A + k <= al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (al_res L <= A /\ A + k <= al_res L + 137439023104)) ->
  A + k <= al_fake L \/ al_fake L + 11571200 <= A.
Proof using rc L ALO. ltac2:(PinC.pin_clear [@rc; @L; @ALO]).
  intros A k HR.
  pose proof (ad_t_fake L ALO) as D1. pose proof (ad_ctx_fake L ALO) as D2. pose proof (ad_nodes_fake L ALO) as D3.
  pose proof (ad_store_fake L ALO) as D4. pose proof (ad_fake_ptr L ALO) as D5. pose proof (ad_fake_res L ALO) as D6. unfold adisj in *.
  clear -HR D1 D2 D3 D4 D5 D6. lia.
Qed.
Lemma P_rt : forall A k, 0 <= k ->
  (   (al_t L <= A /\ A + k <= al_t L + 4096) \/ (al_ctx L <= A /\ A + k <= al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (al_space_beg L + K_SPACE_SIZE <= A /\ A + k <= al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA)
   \/ (al_res L <= A /\ A + k <= al_space_beg L + K_REGION)) ->
  disjoint_from W' A k.
Proof using rc L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @W; @ALO; @AR; @BL;
  @HFK; @CW]).
  intros A k Hk HR.
  pose proof (ao_space L ALO) as RSP.
  assert (SUB : exists a n, aobj a n /\ a <= A /\ A + k <= a + n).
  { unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_REGION in HR. change (2^37) with 137438953472 in HR.
    destruct HR as [H|[H|[H|[H|[H|[H|H]]]]]];
      [ exists (al_t L), 4096 | exists (al_ctx L), 65536 | exists (al_nodes L), 1048576 | exists (al_store L), 8388608
      | exists (al_ptr_array L), 8388608 | exists (al_res L), 137439023104 | exists (al_res L), 137439023104 ];
      (split; [first [exact (ao_t L ALO) | exact (ao_ctx L ALO) | exact (ao_nodes L ALO) | exact (ao_store L ALO) | exact (ao_ptr L ALO) | exact (ao_res L ALO)] |]);
      clear -H RSP; lia. }
  destruct SUB as (a & n & OA & S1 & S2).
  apply P_obj; [exact (aobj_sub_sclr a n A k OA S1 S2) | exact (aobj_sub_iclr a n A k OA S1 S2) | exact Hk | | |].
  - pose proof OA as (_ & _ & O3 & _). clear -O3 S2. lia.
  - apply hb_clear_fake_obj. unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_REGION in HR. change (2^37) with 137438953472 in HR. clear -HR RSP. lia.
  - exact (hb_clear_obj A k HR).
Qed.
Lemma P_reg_hi : forall c A k, 1 <= c < K_NUM_CLASSES -> 0 <= k ->
  aregion L c + c_allocated_user (get_cls st c) <= A -> A + k <= aregion L c + K_REGION -> disjoint_from W' A k.
Proof using rc L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @W; @ALO; @AR; @BL;
  @HFK; @CW]).
  intros c A k Hc Hk H1 H2.
  pose proof (ao_res L ALO) as ORS. pose proof (ao_space L ALO) as RSP. unfold aobj in *.
  destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC c Hc) as (A1 & A2 & _).
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104).
  { unfold aregion, K_NUM_CLASSES, K_REGION in *. clear -Hc RSP. nia. }
  destruct RI as [RI1 RI2]. unfold K_REGION in *. pose proof (ao_res_hi L ALO) as RHI.
  apply P_obj; [unfold sclr; right; clear -H1 RI1 RHI A1; lia| unfold iclr, AIMG_HI; split; [clear -H1 RI1 RHI A1; lia| right; clear -H1 RI1 RHI A1; lia]
               | exact Hk| atop_facts; clear -H2 RI2 ORS; lia| apply hb_clear_fake_obj; clear -H1 H2 RI1 RI2 A1; lia|].
  intros p B n Hin. destruct (hb_where p B n Hin) as [(c' & Hc' & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - destruct (Z.eq_dec c' c) as [->|NE]; [clear -Q2 H1; lia|].
    destruct (Z.lt_ge_cases c' c) as [LT|GE].
    + right. pose proof (regions_sep L c' c LT) as RS. unfold K_REGION, K_FREEARR_OFF in *. clear -RS Q2 Q3 H1 A1. lia.
    + left. pose proof (regions_sep L c c' ltac:(clear -GE NE; lia)) as RS. unfold K_REGION in *. clear -RS Q1 H2. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (_ & _ & Cr & _)). clear -Cr RI1 RI2 H1 H2 Q2 A1. lia.
Qed.
Lemma slot_vs_blocks : forall c k p B n, 1 <= c < K_NUM_CLASSES -> 0 <= k < ndist st c -> In (HB p B n) LB ->
  (exists b, busy_of X c k = Some b /\ xb_st b = BLive p /\ B = xb_user L b /\ n = xb_n b)
  \/ (B + n <= aslot_addr L c k \/ aslot_addr L c k + size_of_class c <= B).
Proof using rc L st X LB m ALO AR BL. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @ALO; @AR; @BL]).
  intros c k p B n Hc Hk Hin.
  pose proof AR as (WF & _). pose proof WF as (_ & _ & _ & _ & _ & PERC & _).
  pose proof (size_of_class_facts c Hc) as [QS _]. destruct (PERC c Hc) as (A1 & A2 & _).
  pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 A1) Hk) as (P5 & P4 & P0).
  destruct (hb_cases L st X LB m p B n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & Q5 & Q4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  - destruct (Z.eq_dec (xb_class b) c) as [EC|NC].
    + destruct (Z.eq_dec (xb_slot b) k) as [EK|NK].
      * left. exists b. rewrite <- EC, <- EK. split; [exact (busy_of_of_In L st X b WF Hb)|]. split; [exact Sb|]. split; [symmetry; exact Ub| symmetry; exact Nb].
      * right. pose proof (slots_disjoint L c (xb_slot b) k ltac:(clear -KB; lia) ltac:(clear -Hk; lia) NK ltac:(clear -QS; lia)) as SD.
        pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user, xb_alloc in *. rewrite EC in *.
        clear -SD FIT RG RZ. lia.
    + right. pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user, xb_alloc in *.
      destruct (PERC (xb_class b) CLB) as (B1' & B2' & _). unfold K_FREEARR_OFF in *.
      destruct (Z.lt_ge_cases (xb_class b) c) as [LT|GE].
      * left. pose proof (regions_sep L (xb_class b) c LT) as RS. unfold K_REGION in RS. clear -RS Q4 P5 FIT RG RZ B1' B2'. lia.
      * right. pose proof (regions_sep L c (xb_class b) ltac:(clear -GE NC; lia)) as RS. unfold K_REGION in RS. clear -RS Q5 P4 A1 A2 RZ. lia.
  - right. cbn [sec_wf1] in G. destruct G as (_ & _ & _ & G4 & G5 & G6 & (_ & _ & Cr & _)). subst B. unfold SEC_UOFF.
    pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104) by (unfold aregion, K_NUM_CLASSES, K_REGION in *; clear -Hc RSP; nia).
    unfold K_REGION, K_FREEARR_OFF in *. clear -Cr RI P5 P4 A1 A2 G5 RSR NSE MSR. lia.
Qed.
Lemma disjoint_from_In : forall (Wx : list (Z * Z)) A k iv, disjoint_from Wx A k -> In iv Wx -> A + k <= fst iv \/ snd iv <= A.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros Wx A k iv. induction Wx as [|[lo hi] Wx IH]; intros D Hin; [destruct Hin|].
  cbn in D. destruct D as [D1 D2]. destruct Hin as [<-|Hin]; [cbn; lia| apply IH; assumption].
Qed.
Lemma P_sh_res : forall A k, shad (al_res L) <= A -> 0 <= k -> A + k <= shad (al_res L + 137439023104) -> disjoint_from W' A k.
Proof using rc L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @W; @ALO; @AR; @BL;
  @HFK; @CW]).
  intros A k H1 Hk H2. pose proof (ao_res L ALO) as ORS. pose proof (ao_fake L ALO) as OFK. pose proof (ad_fake_res L ALO) as D. pose proof (ao_res_hi L ALO) as RHI. unfold aobj, adisj in *.
  assert (SR : 2148232704 <= shad (al_res L) /\ shad (al_res L + 137439023104) <= shad ATOP
               /\ (shad (al_res L + 137439023104) <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= shad (al_res L))).
  { rewrite !shad_div. unfold ASHOFF. clear -ORS OFK D RHI. Z.div_mod_to_equations. lia. }
  apply P_sh; clear -SR H1 Hk H2; lia.
Qed.
Lemma aslot_client : forall c k, 1 <= c < K_NUM_CLASSES -> 0 <= k < ndist st c ->
  match busy_of X c k with None => junk_at m (aslot_addr L c k) (size_of_class c) | Some b => aslot_busy L m b end ->
  match busy_of X c k with None => junk_at m' (aslot_addr L c k) (size_of_class c) | Some b => aslot_busy L m' b end.
Proof using rc L st X LB m m' W ALO AR BL HFK MU0 WM CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @m'; @W;
  @ALO; @AR; @BL; @HFK; @MU0; @WM; @CW; @W'; @MU]).
  intros c k Hc Hk SL.
  pose proof AR as (WF & _). pose proof (size_of_class_facts c Hc) as [QS _].
  pose proof WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC c Hc) as (A1 & A2 & _).
  pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 A1) Hk) as (P5 & P4 & P0).
  pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS.
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104) by (unfold aregion, K_NUM_CLASSES, K_REGION in *; clear -Hc RSP; nia).
  destruct RI as [RI1 RI2]. unfold K_REGION, K_FREEARR_OFF in *. pose proof (ao_res_hi L ALO) as RHI.
  assert (PSUB : forall A kk, aslot_addr L c k <= A -> 0 <= kk -> A + kk <= aslot_addr L c k + size_of_class c ->
      (forall b, busy_of X c k = Some b -> match xb_st b with BLive _ => A + kk <= xb_user L b \/ xb_user L b + xb_n b <= A | _ => True end) ->
      disjoint_from W' A kk).
  { intros A kk HA Hkk HB OWN.
    apply P_obj; [unfold sclr; right; clear -HA P5 RI1 RHI; lia| unfold iclr, AIMG_HI; split; [clear -HA P5 RI1 RHI; lia| right; clear -HA P5 RI1 RHI; lia]
                 | exact Hkk| atop_facts; clear -HB P4 A1 A2 RI2 ORS; lia
                 | apply hb_clear_fake_obj; clear -HA HB P5 P4 A1 A2 RI1 RI2; lia|].
    intros p B n Hin. destruct (slot_vs_blocks c k p B n Hc Hk Hin) as [(b & EB & Sb & -> & ->)|D]; [| clear -D HA HB; lia].
    specialize (OWN b EB). rewrite Sb in OWN. exact OWN. }
  destruct (busy_of X c k) as [b|] eqn:EB.
  - destruct (busy_of_Some_facts X c k b EB) as (Hb & Cb & Kb). pose proof (awf_fits L st X b WF Hb) as FIT.
    destruct (xb_st b) as [q| |] eqn:Sb.
    +
      unfold aslot_busy in SL |- *. cbv zeta in SL |- *. rewrite Sb in SL |- *. unfold xb_fits in FIT. rewrite Sb in FIT. destruct FIT as (N0 & RZ & FIT).
      unfold xb_user, xb_alloc in *. rewrite Cb, Kb in *. destruct SL as (LH & [stb [E HDR]] & UJ).
      assert (D : disjoint_from W' (aslot_addr L c k) (rz_size (xb_n b))).
      { apply PSUB; [clear; lia| clear -RZ; lia| clear -FIT RZ N0; pose proof (rounded_size_ge (xb_n b)); lia|].
        intros b' EB'. injection EB' as <-. rewrite Sb. unfold xb_user, xb_alloc. rewrite Cb, Kb. left. clear; lia. }
      split; [| split].
      * intros H16. destruct (LH H16) as [LC J]. split.
        -- eapply cells_frame; [exact LC | exact MU | exact WM |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | clear; lia | clear -H16; lia | clear; lia].
        -- eapply junk_frame; [exact J | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | clear; lia | clear -Hp; lia | clear -Hp; lia].
      * exists stb. split; [exact E|]. eapply cells_frame; [exact HDR | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
        eapply disjoint_from_sub; [exact D | clear -RZ; lia | clear; lia | clear; lia].
      * eapply junk_any; [exact UJ| exact WM| clear -P5 RI1 RHI RZ; lia].
    + eapply (aslot_busy_frame L W' m m' MU WM); [exact SL| exact FIT|]. unfold xb_alloc. rewrite Cb, Kb.
      apply PSUB; [clear; lia| clear -QS; lia| clear; lia|]. intros b' EB'. injection EB' as <-. rewrite Sb. exact I.
    + eapply (aslot_busy_frame L W' m m' MU WM); [exact SL| exact FIT|]. unfold xb_alloc. rewrite Cb, Kb.
      apply PSUB; [clear; lia| clear -QS; lia| clear; lia|]. intros b' EB'. injection EB' as <-. rewrite Sb. exact I.
  - eapply junk_frame; [exact SL | exact MU | exact WM |]. intros _. apply PSUB; [clear; lia| clear -QS; lia| clear; lia|]. intros b' EB'. discriminate EB'.
Qed.
Lemma asec_chunk_client : forall mb ms n idx lv,
  In (CSec mb ms n) (sec_chunks_of st) -> sec_wf1 L (CSec mb ms n) ->
  (lv = true <-> sec_live st (CSec mb ms n)) ->
  asec_chunk m (CSec mb ms n) idx lv -> asec_chunk m' (CSec mb ms n) idx lv.
Proof using rc L st X LB m m' W ALO AR BL HFK MU0 WM CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @m'; @W;
  @ALO; @AR; @BL; @HFK; @MU0; @WM; @CW; @W'; @MU]).
  intros mb ms n idx lv INC WF1 LVE CH.
  pose proof WF1 as WF0. cbn [sec_wf1] in WF0. destruct WF0 as (G1 & G2 & G3 & G4 & G5 & G6 & GC). pose proof GC as (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd).
  pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (NB & _ & RSE & RSR & _ & NSE & _ & MSR & MSM & MSB). rewrite <- G4 in MSR, MSM, MSB.
  pose proof AR as (WF & _ & _ & _ & _ & _ & HS & _). cbn [AHI ah_sec] in HS. unfold ASEC_of in HS. pose proof HS as ((_ & _ & _ & _ & _ & WFA & [ND PW]) & _).
  pose proof (ao_fake L ALO) as OFK. unfold aobj in OFK. unfold K_HIGH_MEM in *.
  pose proof (ablk_lin _ _ G2) as (G2a & G2b & _ & _).
  assert (GR : 0 <= granules n /\ shad (mb + SEC_UOFF) = shad mb + 768 /\ 768 + granules n <= ms / 8 /\ 2148232704 <= shad mb /\ shad mb + ms / 8 <= shad ATOP
               /\ (shad mb + ms / 8 <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= shad mb)).
  { unfold granules, SEC_UOFF. rewrite !shad_div, shlen_div. unfold ASHOFF, AIMG_HI in *. clear -G1 G2a G2b G3 G5 RSR NSE MSR MSM Cf OFK. Z.div_mod_to_equations. lia. }
  destruct GR as (GR1 & GR2 & GR3 & GR4 & GR5 & GR6).
  assert (DLO : forall A k, mb <= A -> 0 <= k -> A + k <= mb + 6144 -> disjoint_from W' A k).
  { intros A k H1 Hk H2.
    apply P_obj; [clear -H1 H2 G2 MSR NSE RSR G5; unfold ablk, sclr, KLS, AIMG_HI in *; lia| clear -H1 H2 G2 MSR NSE RSR G5; unfold ablk, iclr, AIMG_LO, AIMG_HI, KLS in *; lia
                 | exact Hk| atop_facts; clear -H2 G3 MSR NSE RSR G5; lia| clear -H1 H2 Cf MSR NSE RSR G5; lia|].
    intros p B n' Hin. destruct (hb_cases L st X LB m p B n' ALO AR BL Hin) as [(b & _ & _ & Ub & Nb & _ & NB' & FIT & _ & _ & _ & _ & _ & R1 & R2)|(mb' & ms' & Lp & -> & G' & _ & INC')].
    - pose proof (rz_size_ge16 (xb_n b)) as RZ. pose proof (rounded_size_ge n') as RG. unfold xb_user in *. subst B n'. clear -R1 R2 Cr H1 H2 MSR NSE RSR RZ G5 FIT RG NB'. lia.
    - unfold SEC_UOFF. destruct (achunk_eq_dec' (CSec mb' ms' n') (CSec mb ms n)) as [E|NE].
      + injection E as -> -> ->. left. clear -H2; lia.
      + pose proof (PW _ _ INC' INC NE) as D. cbn [sec_mb sec_ms] in D.
        cbn [sec_wf1] in G'. destruct G' as (_ & _ & _ & G4' & G5' & G6' & _). pose proof (sec_facts n' ltac:(clear -G5'; lia) G6') as (_ & _ & _ & RSR' & _ & NSE' & _ & MSR' & _). rewrite <- G4' in MSR'.
        clear -D H1 H2 MSR' NSE' RSR' G5' MSR NSE RSR G5. lia. }
  assert (DSH : forall A k, shad mb <= A -> 0 <= k -> A + k <= shad mb + ms / 8 -> disjoint_from W' A k).
  { intros A k H1 Hk H2. apply P_sh; clear -H1 Hk H2 GR4 GR5 GR6; lia. }
  cbn [asec_chunk] in CH |- *. destruct CH as (H1 & H2 & H3 & H4 & (b1 & ctx & H5 & B1 & B3 & CX) & H6 & S1 & S2 & S3).
  unfold SEC_UOFF in *.
  split; [eapply cells_frame; [exact H1| exact MU| exact WM| cbn; apply DLO; clear; lia]|].
  split; [eapply junk_frame; [exact H2| exact MU| exact WM| intros _; apply DLO; clear; lia]|].
  split; [eapply cells_frame; [exact H3| exact MU| exact WM| cbn; apply DLO; clear; lia]|].
  split; [eapply junk_frame; [exact H4| exact MU| exact WM| intros _; apply DLO; clear; lia]|].
  split. { exists b1, ctx. split; [| split; [exact B1| split; [exact B3| exact CX]]].
           eapply cells_frame; [exact H5| exact MU| exact WM| cbn; apply DLO; clear; lia]. }
  split; [eapply junk_any; [exact H6| exact WM| clear -G2a; unfold AIMG_HI in *; lia]|].
  split; [eapply fill_frame; [exact S1| exact MU| exact WM| intros _; apply DSH; clear -GR3 GR1; lia]|].
  assert (GRP : 0 < granules n) by (unfold granules; rewrite shlen_div; clear -G5; Z.div_mod_to_equations; lia).
  split; [eapply cells_frame; [exact S2| exact MU| exact WM| cbn; rewrite Nat.add_0_r, Z2Nat.id by exact GR1; rewrite GR2; apply DSH; clear -GR3 GR1 GRP; lia]|].
  eapply fill_frame; [exact S3| exact MU| exact WM| intros POS; rewrite GR2; apply DSH; clear -GR3 GR1 POS; lia].
Qed.
Lemma afake_client : AFK0 L LB m'.
Proof using L LB m m' HFK. ltac2:(PinC.pin_clear [@L; @LB; @m; @m'; @HFK]). exact HFK. Qed.
Theorem AREP_client : AREP AHI L st X m'.
Proof using rc L st X LB m m' W ALO AR BL HFK MU0 WM CW. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @LB; @m; @m'; @W;
  @ALO; @AR; @BL; @HFK; @MU0; @WM; @CW; @W'; @MU]).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4). pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
  pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS. pose proof (ao_ptr L ALO) as OP.
  pose proof (ao_res_hi L ALO) as RHI.
  unfold aobj in ORS, OT, OC, ON, OS, OP.
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  assert (Kt : forall A k, al_t L <= A -> 0 <= k -> A + k <= al_t L + 4096 -> disjoint_from W' A k) by (intros A k H1 Hk H2; apply P_rt; [exact Hk| clear -H1 H2; lia]).
  assert (Kctx : forall A k, al_ctx L <= A -> 0 <= k -> A + k <= al_ctx L + 65536 -> disjoint_from W' A k) by (intros A k H1 Hk H2; apply P_rt; [exact Hk| clear -H1 H2; lia]).
  Local Ltac kimg := apply P_img; [clear; unfold AIMG_HI, AINSTANCE, ATP88, ATSD, ARELRO_LO, ARELRO_HI; lia| clear; unfold AIMG_HI, AINSTANCE, ATP88, ATSD, ARELRO_LO, ARELRO_HI; lia| aci_clear_tac].
  split; [exact WF|].
  split. { eapply arep_rt_frame; [exact MU | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
           repeat (apply Forall_cons; [cbn [fst snd]; first [kimg | apply Kctx; clear; lia] |]). apply Forall_nil. }
  split. { eapply ainstance_frame; [exact MU | exact WM | exact INST | reflexivity | reflexivity | | |]; kimg. }
  split.
  { destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW). unfold athread.
    split; [eapply cells_frame; [exact T0 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split; [eapply cells_frame; [exact T40 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split. { intros c Hc. eapply acache_cells_frame; [exact MU | exact WM | exact (CACHES c Hc) | reflexivity | reflexivity | reflexivity |].
             unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply Kt; clear -Hc; lia. }
    split; [eapply junk_frame; [exact CSTATS | exact MU | exact WM | intros _; apply Kt; clear; lia]|].
    split; [exists sj; split; [eapply u64arr_frame; [exact STATS | exact MU | exact WM | replace (8 * Z.of_nat (length sj)) with 368 by (rewrite LSJ; reflexivity); apply Kt; clear; lia] | exact LSJ]|].
    eapply cells_frame; [exact UNW | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]. }
  split.
  { intros c Hc. destruct (CLS c Hc) as (REG & FARR & [SLOTS SUND] & SHADOW).
    destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. pose proof Hc as HcK. unfold K_NUM_CLASSES in Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MU | exact WM | exact REG | reflexivity | reflexivity | reflexivity | reflexivity |].
      apply P_rt; [clear; lia|]. do 5 right. left. unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE, K_SPACE_EXTRA; change (2^37) with 137438953472; clear -Hc; lia.
    - eapply afreearray_frame; [exact MU | exact WM | exact FARR | reflexivity | reflexivity | reflexivity | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + apply (P_reg_hi c); [exact HcK| clear -Q5 Q6; lia| unfold afreearr, K_FREEARR_OFF in *; clear -Q1 Q2; lia| unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *; clear -Q6; lia].
      + apply P_sh_res; [apply shad_mono; unfold afreearr, K_FREEARR_OFF; clear -RI1; lia | apply shlen_nonneg; clear -Q5 Q6; lia |].
        rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia). apply shad_mono.
        unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *. clear -RI2 RI3 Q6. lia.
    - split; [intros k Hk; apply (aslot_client c k HcK Hk); exact (SLOTS k Hk)|].
      eapply junk_frame; [exact SUND | exact MU | exact WM |]. intros POS. apply (P_reg_hi c); [exact HcK| clear -POS; lia| clear; lia| unfold K_FREEARR_OFF, K_REGION in *; clear -Q1 Q2; lia].
    - eapply (aslot_shadow_update L W' m m' MU WM st st X X c (-1)); [exact SHADOW | reflexivity | reflexivity | reflexivity | | | intros Hk; exfalso; clear -Hk; lia | apply shlen_nonneg; clear -QS; lia].
      + intros k Hk _. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        pose proof (slot_aligned L c k SAL HcK) as AL.
        split; [reflexivity|]. apply P_sh_res; [apply shad_mono; clear -P5 RI1; lia | apply shlen_nonneg; clear -QS; lia |].
        rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). apply shad_mono. clear -P4 Q1 Q2 RI2 RI3. unfold K_FREEARR_OFF in *. lia.
      + intros POS. apply P_sh_res; [apply shad_mono; clear -Q1 RI1; lia | clear -POS; lia |].
        rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM; Z.div_mod_to_equations; lia).
        apply shad_mono. clear -Q1 Q2 RI2 RI3. unfold K_FREEARR_OFF in *. lia. }
  split.
  {
    eapply (hq_frame _ AHI_laws L st st X X m m' W'); [exact HQ | exact MU | exact WM | |].
    - unfold quar_untouched. apply Forall_forall. intros iv Hin.
      assert (D1 : disjoint_from W' (al_t L + 80) 128) by (apply Kt; clear; lia).
      assert (D2 : disjoint_from W' (AINSTANCE + 728) 256) by kimg.
      assert (D3 : disjoint_from W' Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE 0x81030) by kimg.
      assert (D4 : disjoint_from W' Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE 4) by kimg.
      pose proof (disjoint_from_In _ _ _ _ D1 Hin) as E1. pose proof (disjoint_from_In _ _ _ _ D2 Hin) as E2.
      pose proof (disjoint_from_In _ _ _ _ D3 Hin) as E3. pose proof (disjoint_from_In _ _ _ _ D4 Hin) as E4.
      split; [clear -E1; lia|]. split; [clear -E2; lia|]. split; [clear -E3; lia|]. split; [clear -E4; lia|].
      intros b Hb. destruct (xb_st b) as [q| |] eqn:Sb; [exact I| |].
      all: destruct (BUSY b Hb) as [CLB _]; pose proof CLB as CLBK; unfold K_NUM_CLASSES in CLB;
           destruct (PERC (xb_class b) CLBK) as (B1' & B2' & _ & _ & _ & _ & _ & _ & _ & _ & _ & BR);
           pose proof (size_of_class_facts (xb_class b) CLBK) as [BS _];
           assert (KB : 0 <= xb_slot b < ndist st (xb_class b)) by
             (apply BR; apply in_app_iff; right; apply in_app_iff; right; unfold busy_slots; apply in_map_iff; exists b; split; [reflexivity|];
              apply filter_In; split; [exact Hb| apply Z.eqb_refl]);
           assert (D5 : disjoint_from W' (xb_alloc L b) (size_of_class (xb_class b)));
           [ pose proof (aslot_client) as _;
             pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -BS; lia) (proj1 B1') KB) as (P5 & P4 & P0);
             assert (RI : al_res L <= aregion L (xb_class b) /\ aregion L (xb_class b) + K_REGION <= al_res L + 137439023104) by (unfold aregion, K_REGION in *; clear -CLB RSP; nia);
             destruct RI as [RI1 RI2]; unfold K_REGION, K_FREEARR_OFF, xb_alloc in *;
             apply P_obj; [unfold sclr; right; clear -P5 RI1 RHI; lia| unfold iclr, AIMG_HI; split; [clear -P5 RI1 RHI; lia| right; clear -P5 RI1 RHI; lia]
                          | clear -BS; lia| atop_facts; clear -P4 B1' B2' RI2 ORS; lia| apply hb_clear_fake_obj; clear -P5 P4 B1' B2' RI1 RI2; lia|];
             intros p B n Hin'; destruct (slot_vs_blocks (xb_class b) (xb_slot b) p B n CLBK KB Hin') as [(b' & EB & Sb' & _)|D]; [| clear -D; lia];
             rewrite (busy_of_of_In L st X b WF Hb) in EB; injection EB as <-; rewrite Sb in Sb'; discriminate
           | pose proof (disjoint_from_In _ _ _ _ D5 Hin) as E5; clear -E5; lia ].
    - unfold quar_same. repeat (split; [reflexivity|]). split; intros b Hb; destruct (xb_st b); first [exact I | exact Hb]. }
  split.
  {
    cbn [AHI ah_sec] in HS |- *. unfold ASEC_of in *. pose proof HS as (WFS & ARR & INST2 & PZ & SHZ).
    pose proof WFS as (_ & WP & WR & WL & WB & WF1 & WD).
    split; [exact WFS|]. split; [| split; [| split]].
    - destruct ARR as (order & PO & U64 & JK & PER). exists order. split; [exact PO|].
      assert (LEN : Z.of_nat (length order) = a_nsec st) by (rewrite (Permutation_length PO); exact WL). destruct WR as [_ WRB].
      split; [| split].
      + destruct order as [|o0 order'].
        * destruct U64 as [[B0 [B1 _]] [V0 [V1 _]]]. split; [split; [exact B0| split; [exact B1| cbn; intros; lia]] | split; [exact V0| split; [exact V1| cbn; intros; lia]]].
        * eapply u64arr_frame; [exact U64| exact MU| exact WM|]. rewrite length_map. apply P_rt; [clear; cbn; lia|]. do 4 right. left. cbn [length] in LEN |- *. clear -LEN WB WRB; lia.
      + eapply junk_frame; [exact JK| exact MU| exact WM|]. intros POS. apply P_rt; [clear -POS; lia|]. do 4 right. left. clear -POS WB WRB; lia.
      + intros i ch Hi. destruct (PER i ch Hi) as (lv & LV2 & CH).
        assert (Hin : In ch (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact Hi]).
        destruct (asec_wf_all L st _ ch WFS Hin) as (mb & ms & n0 & -> & W1).
        exists lv. split; [exact LV2|]. eapply asec_chunk_client; [exact Hin| exact W1| exact LV2| exact CH].
    - destruct INST2 as (I1 & [srt I2] & I3 & I4 & I5 & I6). unfold asec_inst.
      split; [eapply cells_frame; [exact I1| exact MU| exact WM| cbn; kimg]|].
      split; [exists srt; eapply cells_frame; [exact I2| exact MU| exact WM| cbn; kimg]|].
      split; [eapply junk_frame; [exact I3| exact MU| exact WM| intros _; kimg]|].
      split; [eapply junk_frame; [exact I4| exact MU| exact WM| intros _; kimg]|].
      split; [eapply cells_frame; [exact I5| exact MU| exact WM| cbn; kimg]|].
      eapply junk_frame; [exact I6| exact MU| exact WM| intros _; kimg].
    - unfold aprim0 in *. eapply azero_frame; [exact PZ| exact MU| exact WM|]. intros POS.
      apply P_sh_res; [apply shad_mono; clear -RSP; lia| clear -POS; lia|].
      replace (shlen K_REGION) with 536870912 by reflexivity. rewrite !shad_div. clear -RSP. Z.div_mod_to_equations. lia.
    - intros x Hx HF HC. unfold K_HIGH_MEM in Hx.
      assert (SX : 0 <= shad x < 2^64 /\ 2148232704 <= shad x /\ shad x + 1 <= shad ATOP).
      { rewrite !shad_div. pose proof ATOP_al16 as A16. unfold ASHOFF, AIMG_HI, KLS in *. clear -Hx A16. Z.div_mod_to_equations. lia. }
      destruct SX as (SX & SX1 & SX2).
      assert (XF : x < al_fake L \/ al_fake L + 11571200 <= x).
      { unfold astartup_hulls in HF. repeat lazymatch type of HF with Forall _ (_ :: _) => apply Forall_cons_iff in HF; destruct HF as [? HF] | _ => idtac end.
        cbn [fst snd] in *. clear -H3. lia. }
      rewrite <- (SHZ x Hx HF HC). apply MU. rewrite wa_unsigned by exact SX.
      eapply (disjoint_outside W' (shad x) 1); [| clear; lia]. apply P_sh; [exact SX1| clear; lia| exact SX2|].
      pose proof (ao_fake L ALO) as OFK. unfold aobj in OFK. rewrite !shad_div. clear -XF OFK. Z.div_mod_to_equations. lia. }
  split.
  { cbn [AHI ah_depot]. eapply (adi_frame adepot_iface); [exact HD | exact MU | exact WM |].
    assert (DD : disjoint_from W' Symbols.Asan.s__ZN11__sanitizerL10stackStoreE (0x5c3910 -
      Symbols.Asan.s__ZN11__sanitizerL10stackStoreE)).
    { apply P_img; [clear; lia| clear; lia|]. unfold aci_clear. eapply Forall_impl; [| exact aci_ok]. cbv beta. intros iv (_ & X2 & _). clear -X2. lia. }
    assert (DN : disjoint_from W' (al_nodes L) 1048576) by (apply P_rt; [clear; lia| clear; lia]).
    assert (DS : disjoint_from W' (al_store L) 8388608) by (apply P_rt; [clear; lia| clear; lia]).
    apply Forall_forall. intros iv Hin a Ha.
    pose proof (disjoint_from_In _ _ _ _ DD Hin) as E1. pose proof (disjoint_from_In _ _ _ _ DN Hin) as E2. pose proof (disjoint_from_In _ _ _ _ DS Hin) as E3.
    clear -E1 E2 E3 Ha. lia. }
  split; [eapply arelro_frame; [exact MU | exact HRO | kimg]|].
  split; [eapply arep_rt2_frame; [exact MU | exact WM | exact RT2 | | |]; kimg|].
  split; [| eapply arep_rt3_frame; [exact MU | exact WM | exact RT3 |]; unfold rt3_hulls;
            repeat (apply Forall_cons; [cbn [fst snd]; kimg |]); apply Forall_nil].
  intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). pose proof Hc as HcK. unfold K_NUM_CLASSES in Hc.
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
               /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
  { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
  destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
  eapply (ashadow_avail_frame L W' m m' MU WM st); [exact (AVL c HcK) | reflexivity | reflexivity | |].
  - intros POS. apply P_sh_res; [apply shad_mono; unfold aregion in *; clear -Q1 RI1; lia | clear -POS; lia |].
    rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; clear -RM Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia).
    apply shad_mono. unfold K_FREEARR_OFF, K_REGION in *. clear -Q1 Q2 RI2 RI3. lia.
  - intros POS. apply P_sh_res; [apply shad_mono; unfold afreearr, K_FREEARR_OFF, aregion in *; clear -Q5 Q6 RI1; lia | clear -POS; lia |].
    rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; unfold afreearr, K_FREEARR_OFF; clear -RM Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia).
    apply shad_mono. unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6 RI2 RI3. lia.
Qed.
End ClientW.
Theorem AHI_frame : forall L RNG st LB m m' (W : list ivl),
  AHEAP_I L RNG st LB m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => aclient_range aci_I LB (ATOP + 4096) (fst iv) (snd iv - fst iv)) W ->
  AHEAP_I L RNG st LB m'.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @st; @LB; @m; @m'; @W; @ALO; @X; @AR; @BL; @HFK; @MU; @WM; @CW]).
  intros L RNG st LB m m' W (ALO & ARNG & [X [AR BL]] & HFK) MU WM CW. cbn [AHI ah_fake] in HFK.
  split; [exact ALO|]. split; [exact ARNG|]. split.
  - exists X. split; [eapply AREP_client; eauto| exact BL].
  - cbn [AHI ah_fake]. eapply afake_client; eauto.
Qed.
Lemma aci_okQ : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
                           /\ (snd iv <= Symbols.Asan.s__ZN6__asanL8instanceE_p2d8 \/
                             Symbols.Asan.s__ZN6__asanL8instanceE_p398 <= fst iv)
                           /\ (snd iv <= Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE \/ 0x123c30 <=
                             fst iv)
                           /\ (snd iv <= Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE \/
                             Symbols.Asan.Sec.s_bss_p9314c <= fst iv)) aci_I.
Proof using . ltac2:(PinC.pin_clear []). unfold aci_I, drv_img_ranges, AIMG_HI. repeat (apply Forall_cons; [cbn; lia|]).
  apply Forall_nil. Qed.
Theorem AHI_malloc : amalloc_stmt aci_I AHEAP_I.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). exact (amalloc_all adepot_iface AQUAR AFK0 AH_laws poison_remap_proof
  aci_I aci_ok aci_ok2). Qed.
Theorem AHI_free_null : afree_null_stmt aci_I AHEAP_I.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). exact (afree_nullP adepot_iface ASEC_of AFK0 AHQ_laws aci_I aci_okQ). Qed.
Definition AI_of (FREE : afree_stmt aci_I AHEAP_I) : AMallocIface :=
  {| aci := aci_I;
     AHEAP := AHEAP_I;
     AI_aci_img := aci_img;
     AI_aci_lo := aci_lo;
     AI_rng_mono := AHI_rng_mono;
     AI_perm := AHI_perm;
     AI_frame := AHI_frame;
     AI_block := AHI_block;
     AI_block_bounds := AHI_block_bounds;
     AI_blocks_disjoint := AHI_blocks_disjoint;
     AI_blocks_nodup := AHI_blocks_nodup;
     AI_hb_ids := AHI_hb_ids;
     AI_layout := AHI_layout;
     AI_relro := AHI_relro;
     AI_rtcells := AHI_rtcells;
     AI_malloc := AHI_malloc;
     AI_free := FREE;
     AI_free_null := AHI_free_null |}.
Lemma AI_of_E : forall FREE, AHEAP (AI_of FREE) = AHEAP_P AHI.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). reflexivity. Qed.
Lemma AI_of_CI_OK : forall FREE iv, In iv (aci (AI_of FREE)) -> 0 <= fst iv /\ snd iv <= AIMG_HI.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros FREE iv H. exact (aci_ok1 iv H). Qed.
Lemma AI_of_DRV_CI : forall FREE iv, In iv drv_img_ranges -> In iv (aci (AI_of FREE)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros FREE iv H. exact (drv_aci iv H). Qed.
Theorem AHI_free : afree_stmt aci_I AHEAP_I.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). exact (afree_total adepot_iface AFK0 AHQ_laws aci_I aci_okQ aci_ok2). Qed.
End CANSEC2.
End AInstanceF.
Module CkAKit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA Require
  AsanChecksumImageAndStatements.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Export C78.CrcATac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Ltac acc_hint_shrng :=
  lazymatch goal with
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr ?a 3 + 2147450880), 1%nat) =>
      match goal with H : shrng RNG ?lo ?hi |- _ => apply (shrng_acc RNG lo hi a H); lia end
  end.
Ltac pose_sp_range sp :=
  let R := fresh "RSP" in
  pose proof (bv_unsigned_in_range 64 sp) as R; unfold bv_modulus in R;
  change (2 ^ Z.of_N 64) with 18446744073709551616 in R.
Ltac ck_slow_steps :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zstep; ck_slow_steps
  | _ => idtac
  end.
Ltac ck_branch U JOIN CK :=
  ck_join U JOIN;
  [ let K := fresh "K" in let K2 := fresh "K2" in
    if_cases K; zify_cond K;
    [ ck_slow_steps; if_cases K2;
      [ ck_done U
      | exfalso; zify_lts K2; clear - CK K K2; Z.div_mod_to_equations; lia ]
    | ck_done U ]
  | ].
Tactic Notation "leafcall" uconstr(SPEC) :=
  eapply evtF_cut;
  [ eapply SPEC
  | let ms' := fresh "ms'" in let PO := fresh "POST" in
    intros ms' PO; hnf in PO; destruct_exs PO; subst ms';
    try (lazymatch goal with
    | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
    end) ].
End CkAKit.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Module AdlA_comb.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image Arr Bytes.
Import AsanChecksumImageAndStatements.CkAImg AsanChecksumImageAndStatements.CkAIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P7.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
(** From the walk of zshared/P7.v, with adler32_combine_'s code, its 8-byte constant and the image size in the ASan
    build checked by computation *)
Theorem adler32_combine_proofA : adler32_combine_stmtA.
Proof.
  assert (C : code_ok asegs Symbols.Asan.s_f_82764 (P7.adler32_combine__items (Symbols.Asan.Sec.s_rodata + 0x30)))
    by (apply code_okb_sound; vm_compute; reflexivity).
  assert (R : ro_bytes_b asegs (Symbols.Asan.Sec.s_rodata + 0x30) (cbytes (C8 (Z_to_bv 64 0xf00e10d2fc5cd%Z))) = true)
    by (vm_compute; reflexivity).
  assert (IMG : (AsanS.img_hi asegs - AsanS.img_lo asegs =? 0x5e7000)%Z = true) by (vm_compute; reflexivity).
  exact (P7.adler32_combine__w asegs Symbols.Asan.s_f_82764 _ C R eq_refl IMG).
Qed.
End AdlA_comb.
Module AdlA_zs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.AdlAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition adl_FRAMEC (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists junk,
  rw_cells asegs m1 (bv_unsigned sp + -160)
    [CB 56 junk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition adl_INVG (FRAME : amem -> Prop) (sp : word) (m : amem) (lo A : Z) (bs : list Z) (m1 : amem) : Prop :=
  FRAME m1 /\ stk asegs m1 lo (bv_unsigned sp + -160)
  /\ munch [(bv_unsigned sp - 160, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
  /\ bytes_at asegs m1 A (zb bs).
Lemma adl_W_above : forall sp : word, wabove [(bv_unsigned sp + -160, bv_unsigned sp)] (bv_unsigned sp - 160).
Proof. intros sp. cbn. split; [lia| exact I]. Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 160.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis AR : 0 <= adler < 2^64.
  Hypothesis A1R : 1 <= A.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis ALO : A + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m A (A + n).
  Hypothesis RB : rng RNG A n.
  Hypothesis RS : shrng RNG A (A + n).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 160, SP)].
  Notation POST res := (ck_postA 160 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMEC := (adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation INV := (adl_INVG FRAMEC sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Lemma adl_epi : forall res m1 (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 res) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x825d0) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros res m1 x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           ([junk FRM] & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    do 15 zstep.
    release_frame FRM ST (bv_unsigned sp).
    replace (SP + -160) with (SP - 160) in MU by lia.
    finish.
  Qed.
  Lemma bs_len1 : n = 1 -> bs = [bz bs 0].
  Proof using All.
    intros N1. destruct bs as [|x [|y l]]; cbn in NL; try lia. reflexivity.
  Qed.
  Lemma adl_len1 : forall m1 (x1 x5 x6 x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    n = 1 -> INV m1 ->
    evtF asegs RNG (POST (adler32_z_model adler bs))
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 A) x12 x13 x14
               (Z_to_bv 64 (hi16 adler)) (Z_to_bv 64 2147450880) (Z_to_bv 64 (lo16 adler)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x81de8) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros m1 x1 x5 x6 x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 N1 INV1.
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (lo16_range adler) as LR. pose proof (hi16_range adler) as HR.
    destruct (unpoisoned_check_mu W (SP - 160) m m1 A (A + n) A 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 12 0x81df8 CK.
    pose proof (ck_buf_read m1 A bs 0 _ BY ltac:(lia) eq_refl) as RDB. rewrite Z.add_0_r in RDB.
    pose proof (bz_range bs 0 BF) as BR.
    zstep. cbv beta. rewrite (bz_val bs 0 BF).
    do 10 zstep.
    setreg 10 (Z_to_bv 64 (csub (lo16 adler + bz bs 0))) ltac:(symmetry; apply csub_mach; lia).
    pose proof (csub_le (lo16 adler + bz bs 0) ltac:(lia)) as CL.
    do 7 zstep.
    setreg 11 (Z_to_bv 64 (csub (csub (lo16 adler + bz bs 0) + hi16 adler) * 2^16)) ltac:(symmetry; apply csub16_mach; lia).
    pose proof (csub_le (csub (lo16 adler + bz bs 0) + hi16 adler) ltac:(lia)) as CL2.
    zstep.
    setreg 10 (Z_to_bv 64 (adler32_z_model adler bs))
      ltac:(f_equal; rewrite (bs_len1 N1) at 1; rewrite <- (adler_len1_exit adler (bz bs 0) BR); reflexivity).
    zstep.
    apply adl_epi. exact INV1.
  Qed.
  Lemma adl_short_fin : forall sa sb res m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= sa < 2^40 -> 0 <= sb < 2^50 ->
    res = Z.lor ((sb mod BASE) * 65536) (csub sa) ->
    INV m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x82230) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           SA SB RES INV1. pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    pose_sp_range sp.
    do 10 zstep.
    setreg 11 (Z_to_bv 64 (csub sa)) ltac:(symmetry; apply csub_mach; lia).
    pose proof (csub_le sa ltac:(lia)) as CL.
    zstep.
    setreg 12 (Z_to_bv 64 (amag_t sb)) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    pose proof (amag_t_range sb ltac:(lia)) as TR. pose proof (amag_v_range sb ltac:(lia)) as VR.
    pose proof (amag_q_range sb ltac:(lia)) as QR. unfold amag_q in QR.
    do 7 zstep.
    setreg 15 (Z_to_bv 64 (sb mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sb) by lia; unfold amag_q; reflexivity).
    pose proof (mod_BASE_range sb) as MR. unfold BASE in MR.
    do 2 zstep.
    setreg 10 (Z_to_bv 64 res) ltac:(f_equal; rewrite RES; unfold BASE; rewrite Z.shiftl_mul_pow2 by lia;
                                     change (2 ^ 16) with 65536; rewrite (Z.mod_small (sb mod 65521 * 65536)) by lia; reflexivity).
    zstep.
    apply adl_epi. exact INV1.
  Qed.
  Lemma adl_short_loop : forall (k : nat) i sa sb res m1
      (x1 x5 x6 x7 x8 x9 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    Z.of_nat k = n - i -> 0 <= i -> 1 <= n - i -> n < 16 ->
    0 <= sa <= 65535 + 255 * i -> 0 <= sb <= 65535 + 70000 * i ->
    res = Z.lor ((snd (adler_fold (sa, sb) (skipn (Z.to_nat i) bs)) mod BASE) * 65536)
                (csub (fst (adler_fold (sa, sb) (skipn (Z.to_nat i) bs)))) ->
    INV m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 2147450880) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x81e5c) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i sa sb res m1 x1 x5 x6 x7 x8 x9 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                                   HK I0 IN N16 SA SB RES INV1; [lia|].
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 160) m m1 A (A + n) (A + i) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 14 0x81e6c CK.
    pose proof (ck_buf_read m1 A bs i _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs i BF) as BR.
    zstep. cbv beta. rewrite (bz_val bs i BF).
    do 6 zstep.
    rewrite (bz_skipn bs i ltac:(lia)) in RES. rewrite adler_fold_cons in RES.
    replace (sb + (sa + bz bs i)) with (sa + bz bs i + sb) in RES by lia.
    if_cases KB; zify_cond KB.
    -
      replace (A + i + 1) with (A + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
      eapply (IH (i + 1)); [lia|lia|lia|lia| | |exact RES|exact INV1]; lia.
    -
      zstep.
      replace (Z.to_nat (i + 1)) with (length bs) in RES by lia. rewrite skipn_all in RES. cbn [adler_fold fst snd] in RES.
      eapply adl_short_fin; [ | | exact RES | exact INV1]; lia.
  Qed.
End P.
End AdlA_zs.
Module AdlA_zt.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.AdlAGlue C7_13.AdlA_zs.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition adl_FRAMET (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j1 j2,
  rw_cells asegs m1 (bv_unsigned sp + -160)
    [CB 32 j1; C8 (Z_to_bv 64 0xfea0); CB 16 j2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMET_C : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1,
  adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 -> adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 (j1 & j2 & F).
  exists (cells_bytes [CB 32 j1; C8 (Z_to_bv 64 0xfea0); CB 16 j2]).
  exact (rw_cells_merge asegs m1 _ [] [CB 32 j1; C8 (Z_to_bv 64 0xfea0); CB 16 j2] _ F).
Qed.
Lemma adl_INVT_INV : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs m1,
  adl_INVG (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [apply adl_FRAMET_C; exact F| exact R]. Qed.
Lemma bz_skipn16 : forall bs i, 0 <= i -> i + 16 <= Z.of_nat (length bs) ->
  skipn (Z.to_nat i) bs =
  bz bs i :: bz bs (i+1) :: bz bs (i+2) :: bz bs (i+3) :: bz bs (i+4) :: bz bs (i+5) :: bz bs (i+6) :: bz bs (i+7)
  :: bz bs (i+8) :: bz bs (i+9) :: bz bs (i+10) :: bz bs (i+11) :: bz bs (i+12) :: bz bs (i+13) :: bz bs (i+14) :: bz bs (i+15)
  :: skipn (Z.to_nat (i + 16)) bs.
Proof.
  intros bs i I0 IL. unfold bz. rewrite (skipn16 bs (Z.to_nat i)) by lia.
  replace (Z.to_nat (i+1)) with (Z.to_nat i + 1)%nat by lia. replace (Z.to_nat (i+2)) with (Z.to_nat i + 2)%nat by lia.
  replace (Z.to_nat (i+3)) with (Z.to_nat i + 3)%nat by lia. replace (Z.to_nat (i+4)) with (Z.to_nat i + 4)%nat by lia.
  replace (Z.to_nat (i+5)) with (Z.to_nat i + 5)%nat by lia. replace (Z.to_nat (i+6)) with (Z.to_nat i + 6)%nat by lia.
  replace (Z.to_nat (i+7)) with (Z.to_nat i + 7)%nat by lia. replace (Z.to_nat (i+8)) with (Z.to_nat i + 8)%nat by lia.
  replace (Z.to_nat (i+9)) with (Z.to_nat i + 9)%nat by lia. replace (Z.to_nat (i+10)) with (Z.to_nat i + 10)%nat by lia.
  replace (Z.to_nat (i+11)) with (Z.to_nat i + 11)%nat by lia. replace (Z.to_nat (i+12)) with (Z.to_nat i + 12)%nat by lia.
  replace (Z.to_nat (i+13)) with (Z.to_nat i + 13)%nat by lia. replace (Z.to_nat (i+14)) with (Z.to_nat i + 14)%nat by lia.
  replace (Z.to_nat (i+15)) with (Z.to_nat i + 15)%nat by lia. replace (Z.to_nat (i+16)) with (Z.to_nat i + 16)%nat by lia.
  reflexivity.
Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 160.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis AR : 0 <= adler < 2^64.
  Hypothesis A1R : 1 <= A.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis ALO : A + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m A (A + n).
  Hypothesis RB : rng RNG A n.
  Hypothesis RS : shrng RNG A (A + n).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 160, SP)].
  Notation POST res := (ck_postA 160 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMET := (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation INVT := (adl_INVG FRAMET sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Notation adl_epi' := (adl_epi RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                                LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).
  Lemma adl_fin_comb : forall sa sb res m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= sa < 65536 -> 0 <= sb < 65536 -> res = adl_resc (sa, sb) -> INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x825c8) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 SA SB RES INV1.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    do 2 zstep.
    setreg 10 (Z_to_bv 64 res) ltac:(f_equal; rewrite RES; unfold adl_resc; cbn [fst snd]; rewrite shl16_small by lia; reflexivity).
    apply adl_epi'. apply adl_INVT_INV. exact INV1.
  Qed.
  Lemma adl_fin_mod : forall sa sb res m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= sa < 2^62 -> 0 <= sb < 2^62 -> res = adl_resm (sa, sb) -> INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x82580) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 SA SB RES INV1.
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    do 3 zstep.
    setreg 11 (Z_to_bv 64 (amag_t sa)) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    zstep.
    setreg 10 (Z_to_bv 64 (amag_t sb)) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    pose proof (amag_t_range sa ltac:(lia)) as TRa. pose proof (amag_v_range sa ltac:(lia)) as VRa.
    pose proof (amag_q_range sa ltac:(lia)) as QRa. unfold amag_q in QRa.
    pose proof (amag_t_range sb ltac:(lia)) as TRb. pose proof (amag_v_range sb ltac:(lia)) as VRb.
    pose proof (amag_q_range sb ltac:(lia)) as QRb. unfold amag_q in QRb.
    do 14 zstep.
    setreg 17 (Z_to_bv 64 (sa mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sa) by lia; unfold amag_q; reflexivity).
    setreg 15 (Z_to_bv 64 (sb mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sb) by lia; unfold amag_q; reflexivity).
    pose proof (mod_BASE_range sa) as MRa. pose proof (mod_BASE_range sb) as MRb. unfold BASE in MRa, MRb.
    eapply adl_fin_comb; [ | | | exact INV1]; [lia | lia | rewrite RES; apply adl_resm_resc].
  Qed.
  Lemma adl_tail_loop : forall (k : nat) i i0 sa sb res m1
      (x1 x5 x6 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    Z.of_nat k = n - i -> 0 <= i0 <= i -> 1 <= n - i -> n - i0 <= 5552 ->
    0 <= sa <= 65535 + 255 * (i - i0) -> 0 <= sb <= 65535 + 1481295 * (i - i0) ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat i) bs)) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (n - i)) x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 2147450880) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (Z_to_bv 64 (A + i)))
          FR (Z_to_bv 64 0x82618) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i i0 sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                                   HK I0 IN N0 SA SB RES INV1; [lia|].
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 160) m m1 A (A + n) (A + i) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 10 0x82628 CK.
    pose proof (ck_buf_read m1 A bs i _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs i BF) as BR.
    zstep. cbv beta. rewrite (bz_val bs i BF).
    do 6 zstep.
    rewrite (bz_skipn bs i ltac:(lia)) in RES. rewrite adler_fold_cons in RES.
    replace (sb + (sa + bz bs i)) with (sa + bz bs i + sb) in RES by lia.
    if_cases KB; zify_cond KB.
    - replace (A + i + 1) with (A + (i + 1)) by lia. replace (n - i + -1) with (n - (i + 1)) by lia.
      eapply (IH (i + 1) i0); [lia|lia|lia|lia| | |exact RES|exact INV1]; lia.
    - zstep.
      replace (Z.to_nat (i + 1)) with (length bs) in RES by lia. rewrite skipn_all in RES. cbn [adler_fold] in RES.
      eapply adl_fin_mod; [ | | exact RES | exact INV1]; lia.
  Qed.
  Local Ltac ckK m1 MU BY a ib U JOIN :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in let RDB := fresh "RDB" in
    destruct (unpoisoned_check_mu W (SP - 160) m m1 A (A + n) a 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
    pose proof (ck_buf_read m1 A bs ib _ BY ltac:(lia) eq_refl) as RDB;
    do 4 zstep; rewrite sxb_sval; zstep; cbv beta; rewrite (bz_val bs ib BF); zstep;
    ck_branch U JOIN CK; clear RD CK SR RDB.
  Lemma adl_do16_tail : forall (k : nat) i0 j sa sb res m1
      (x1 x5 x8 x9 x10 x11 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 : word),
    Z.of_nat k >= n - i0 - j -> 0 <= i0 -> 0 <= j -> 16 <= n - i0 - j -> n - i0 <= 5552 ->
    0 <= sa <= 65535 + 255 * j -> 0 <= sb <= 65535 + 1481295 * j ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat (i0 + j)) bs)) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 (Z_to_bv 64 (Z.shiftr (A + i0 + j) 3 + 2147450880)) (Z_to_bv 64 (n - i0 - j)) x8 x9 x10 x11 (Z_to_bv 64 (n - i0)) x13 (Z_to_bv 64 j)
               (Z_to_bv 64 sb) (Z_to_bv 64 2147450880) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Z_to_bv 64 15) x29 x30 (Z_to_bv 64 (A + i0)))
          FR (Z_to_bv 64 0x822ac) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i0 j sa sb res m1 x1 x5 x8 x9 x10 x11 x13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30
                                   HK I0 J0 L16 N0 SA SB RES INV1; [lia|].
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 160) m m1 A (A + n) (A + i0 + j) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    zstep. rewrite sxb_sval. do 2 zstep.
    ck_branch 10 0x822b8 CK. clear RD CK SR.
    ckK m1 MU BY (A + i0 + j + 1) (i0 + j) 29 0x822d0.
    pose proof (bz_range bs (i0 + j) BF) as BR0.
    ckK m1 MU BY (A + i0 + j + 2) (i0 + j + 1) 30 0x822e8.
    pose proof (bz_range bs (i0 + j + 1) BF) as BR1.
    ckK m1 MU BY (A + i0 + j + 3) (i0 + j + 2) 8 0x82300.
    pose proof (bz_range bs (i0 + j + 2) BF) as BR2.
    ckK m1 MU BY (A + i0 + j + 4) (i0 + j + 3) 9 0x82318.
    pose proof (bz_range bs (i0 + j + 3) BF) as BR3.
    ckK m1 MU BY (A + i0 + j + 5) (i0 + j + 4) 18 0x82330.
    pose proof (bz_range bs (i0 + j + 4) BF) as BR4.
    ckK m1 MU BY (A + i0 + j + 6) (i0 + j + 5) 19 0x82348.
    pose proof (bz_range bs (i0 + j + 5) BF) as BR5.
    ckK m1 MU BY (A + i0 + j + 7) (i0 + j + 6) 20 0x82360.
    pose proof (bz_range bs (i0 + j + 6) BF) as BR6.
    ckK m1 MU BY (A + i0 + j + 8) (i0 + j + 7) 21 0x82378.
    pose proof (bz_range bs (i0 + j + 7) BF) as BR7.
    ckK m1 MU BY (A + i0 + j + 9) (i0 + j + 8) 22 0x82390.
    pose proof (bz_range bs (i0 + j + 8) BF) as BR8.
    ckK m1 MU BY (A + i0 + j + 10) (i0 + j + 9) 23 0x823a8.
    pose proof (bz_range bs (i0 + j + 9) BF) as BR9.
    ckK m1 MU BY (A + i0 + j + 11) (i0 + j + 10) 24 0x823c0.
    pose proof (bz_range bs (i0 + j + 10) BF) as BR10.
    ckK m1 MU BY (A + i0 + j + 12) (i0 + j + 11) 25 0x823d8.
    pose proof (bz_range bs (i0 + j + 11) BF) as BR11.
    ckK m1 MU BY (A + i0 + j + 13) (i0 + j + 12) 26 0x823f0.
    pose proof (bz_range bs (i0 + j + 12) BF) as BR12.
    ckK m1 MU BY (A + i0 + j + 14) (i0 + j + 13) 27 0x82408.
    pose proof (bz_range bs (i0 + j + 13) BF) as BR13.
    ckK m1 MU BY (A + i0 + j + 15) (i0 + j + 14) 1 0x82420.
    pose proof (bz_range bs (i0 + j + 14) BF) as BR14.
    pose proof (ck_buf_read m1 A bs (i0 + j + 15) _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs (i0 + j + 15) BF) as BR15.
    do 2 zstep. zstep. cbv beta. rewrite (bz_val bs (i0 + j + 15) BF). clear RDB.
    do 34 zstep.
    rewrite (bz_skipn16 bs (i0 + j) ltac:(lia) ltac:(lia)) in RES. rewrite adler_fold_16 in RES.
    replace (i0 + j + 16) with (i0 + (j + 16)) in RES by lia.
    if_cases KB; zify_cond KB.
    -
      replace (n - i0 - j + -16) with (n - i0 - (j + 16)) by lia.
      replace (Z.shiftr (A + i0 + j) 3 + 2147450882) with (Z.shiftr (A + i0 + (j + 16)) 3 + 2147450880)
        by (replace (A + i0 + (j + 16)) with (A + i0 + j + 16) by lia; rewrite shiftr3_add16; lia).
      eapply (IH i0 (j + 16)); [lia|lia|lia|lia|lia| | | eapply adl_resm_eq; [ | | exact RES] |exact INV1]; lia.
    -
      zstep. zstep.
      if_cases KC; zify_cond KC.
      +
        do 3 zstep.
        replace (A + i0 + (j + 16)) with (A + (i0 + (j + 16))) by lia.
        replace (n - i0 - j + -16) with (n - (i0 + (j + 16))) by lia.
        eapply (adl_tail_loop (Z.to_nat (n - (i0 + (j + 16)))) (i0 + (j + 16)) i0);
          [lia|lia|lia|lia| | | eapply adl_resm_eq; [ | | exact RES] |exact INV1]; lia.
      +
        replace (Z.to_nat (i0 + (j + 16))) with (length bs) in RES by lia. rewrite skipn_all in RES. cbn [adler_fold] in RES.
        eapply adl_fin_mod; [ | | eapply adl_resm_eq0; [ | | exact RES] | exact INV1]; lia.
  Qed.
  Lemma adl_tail_setup : forall i0 sa sb res m1
      (x1 x5 x6 x7 x8 x9 x10 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    0 <= i0 -> 16 <= n - i0 -> n - i0 <= 5552 -> 0 <= sa <= 65535 -> 0 <= sb <= 65535 ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat i0) bs)) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 (n - i0)) x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 2147450880) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (Z_to_bv 64 (A + i0)))
          FR (Z_to_bv 64 0x82298) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros i0 sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 I0 L16 N0 SA SB RES INV1.
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 5 zstep.
    setreg 6 (Z_to_bv 64 (Z.shiftr (A + i0 + 0) 3 + 2147450880)) ltac:(f_equal; rewrite Z.add_0_r; lia).
    replace (n - i0) with (n - i0 - 0) at 1 by lia.
    replace (Z.to_nat i0) with (Z.to_nat (i0 + 0)) in RES by lia.
    eapply (adl_do16_tail (Z.to_nat (n - i0)) i0 0); [lia|lia|lia|lia|lia| | |exact RES|exact INV1]; lia.
  Qed.
  Lemma skipn_nonnil : forall i, 0 <= i < n -> skipn (Z.to_nat i) bs <> [].
  Proof using NL.
    intros i Hi E. assert (L : length (skipn (Z.to_nat i) bs) = 0%nat) by (rewrite E; reflexivity).
    rewrite length_skipn in L. lia.
  Qed.
  Lemma adl_after_blocks : forall i0 sa sb res m1
      (x1 x5 x6 x7 x8 x9 x10 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    0 <= i0 <= n -> n - i0 < 5552 -> 0 <= sa < 65521 -> 0 <= sb < 65521 ->
    res = adl_blocks_res 0 (sa, sb) (skipn (Z.to_nat i0) bs) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 (n - i0)) x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 2147450880) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (Z_to_bv 64 (A + i0)))
          FR (Z_to_bv 64 0x8228c) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros i0 sa sb res m1 x1 x5 x6 x7 x8 x9 x10 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 I0 N0 SA SB RES INV1.
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. if_cases K0; zify_cond K0.
    -
      replace (Z.to_nat i0) with (length bs) in RES by lia. rewrite skipn_all, adl_blocks_res_0_nil in RES.
      eapply adl_fin_comb; [ | |exact RES|exact INV1]; lia.
    - rewrite (adl_blocks_res_0_cons _ _ (skipn_nonnil i0 ltac:(lia))) in RES.
      do 2 zstep. if_cases K1; zify_cond K1.
      +
        zstep.
        eapply (adl_tail_loop (Z.to_nat (n - i0)) i0 i0); [lia|lia|lia|lia| | |exact RES|exact INV1]; lia.
      + eapply adl_tail_setup; [ | | | | |exact RES|exact INV1]; lia.
  Qed.
End P.
End AdlA_zt.
Module AdlA_zn.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.AdlAGlue C7_13.AdlA_zs C7_13.AdlA_zt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition adl_FRAMEN (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (v40 v48 : word) (m1 : amem) : Prop := exists j0,
  rw_cells asegs m1 (bv_unsigned sp + -160)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 0xfea0); C8 v40; C8 v48;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMEN_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m1 -> adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m1 (j0 & F).
  exists (cells_bytes [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 5552)]).
  exists (cells_bytes [C8 v40; C8 v48]).
  pose proof (rw_cells_merge asegs m1 _ [] [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 5552)] _ F) as F1.
  cbn [app] in F1.
  exact (rw_cells_merge asegs m1 _ [CB _ _; C8 (Z_to_bv 64 0xfea0)] [C8 v40; C8 v48] _ F1).
Qed.
Definition adl_FRAMEN0 (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j0 j40,
  rw_cells asegs m1 (bv_unsigned sp + -160)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 0xfea0); CB 16 j40;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMEN_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m1 -> adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m1 (j0 & F).
  exists j0, (cells_bytes [C8 v40; C8 v48]).
  exact (rw_cells_merge asegs m1 _ [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 0xfea0)]
                        [C8 v40; C8 v48] _ F).
Qed.
Lemma adl_INVN_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m lo A bs m1,
  adl_INVG (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMEN_T; exact F| exact R]. Qed.
Lemma adl_INVN_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 m lo A bs m1,
  adl_INVG (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMEN_0; exact F| exact R]. Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 160.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis AR : 0 <= adler < 2^64.
  Hypothesis A1R : 1 <= A.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis ALO : A + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m A (A + n).
  Hypothesis RB : rng RNG A n.
  Hypothesis RS : shrng RNG A (A + n).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 160, SP)].
  Notation POST res := (ck_postA 160 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMEN := (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation INVN v40 v48 := (adl_INVG (FRAMEN v40 v48) sp m lo A bs).
  Notation INVN0 := (adl_INVG (adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Notation CTX L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                       LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).
  Local Ltac ckK m1 MU BY a ib U JOIN :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in let RDB := fresh "RDB" in
    destruct (unpoisoned_check_mu W (SP - 160) m m1 A (A + n) a 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
    pose proof (ck_buf_read m1 A bs ib _ BY ltac:(lia) eq_refl) as RDB;
    do 4 zstep; rewrite sxb_sval; zstep; cbv beta; rewrite (bz_val bs ib BF); zstep;
    ck_branch U JOIN CK; clear RD CK SR RDB.
  Lemma adl_inner : forall (c k : nat) i0 q sa sb res m1
      (x1 x5 x6 x7 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    Z.of_nat c = 347 - q -> 0 <= q < 347 -> 0 <= i0 -> i0 + 5552 <= n ->
    0 <= sa <= 65535 + 255 * (16 * q) -> 0 <= sb <= 65535 + 1481295 * (16 * q) ->
    res = adl_inner_res k (5552 - 16 * q) (sa, sb) (skipn (Z.to_nat (i0 + 16 * q)) bs) ->
    INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) m1 ->
    (forall sa' sb' (y1 y5 y6 y7 y8 y10 y13 y14 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 : word),
        0 <= sa' <= 65535 + 255 * 5552 -> 0 <= sb' <= 65535 + 1481295 * 5552 ->
        res = adl_blocks_res k (adl_red (sa', sb')) (skipn (Z.to_nat (i0 + 5552)) bs) ->
        evtF asegs RNG (POST res)
          (MS (mkR y1 (Z_to_bv 64 (SP + -160)) gp tp y5 y6 y7 y8 (Z_to_bv 64 0) y10 (Z_to_bv 64 A) (Z_to_bv 64 (n - i0 - 5552)) y13 y14
                   (Z_to_bv 64 sb') (Z_to_bv 64 2147450880) (Z_to_bv 64 sa') y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 (Z_to_bv 64 (A + i0)))
              FR (Z_to_bv 64 0x81ee0) fc None m1 (seg_rom asegs))) ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 (Z_to_bv 64 (Z.shiftr (A + (i0 + 16 * q)) 3 + 2147450880)) (Z_to_bv 64 (q - 347)) x10
               (Z_to_bv 64 A) (Z_to_bv 64 (n - i0 - 5552)) x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 2147450880) (Z_to_bv 64 sa) (Z_to_bv 64 (i0 + 16 * q)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (Z_to_bv 64 (A + i0)))
          FR (Z_to_bv 64 0x81f64) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction c as [|c IH]; intros k i0 q sa sb res m1 x1 x5 x6 x7 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                                   HC Q0 I0 IN SA SB RES INV1 CONT; [lia|].
    pose proof INV1 as ((j0 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 160) m m1 A (A + n) (A + (i0 + 16 * q)) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    zstep. rewrite sxb_sval. do 2 zstep.
    ck_branch 5 0x81f70 CK. clear RD CK SR.
    ckK m1 MU BY (A + (i0 + 16 * q) + 1) (i0 + 16 * q) 6 0x81f88.
    pose proof (bz_range bs (i0 + 16 * q) BF) as BR0.
    ckK m1 MU BY (A + (i0 + 16 * q) + 2) (i0 + 16 * q + 1) 6 0x81fa0.
    pose proof (bz_range bs (i0 + 16 * q + 1) BF) as BR1.
    ckK m1 MU BY (A + (i0 + 16 * q) + 3) (i0 + 16 * q + 2) 6 0x81fb8.
    pose proof (bz_range bs (i0 + 16 * q + 2) BF) as BR2.
    ckK m1 MU BY (A + (i0 + 16 * q) + 4) (i0 + 16 * q + 3) 6 0x81fd0.
    pose proof (bz_range bs (i0 + 16 * q + 3) BF) as BR3.
    ckK m1 MU BY (A + (i0 + 16 * q) + 5) (i0 + 16 * q + 4) 6 0x81fe8.
    pose proof (bz_range bs (i0 + 16 * q + 4) BF) as BR4.
    ckK m1 MU BY (A + (i0 + 16 * q) + 6) (i0 + 16 * q + 5) 6 0x82000.
    pose proof (bz_range bs (i0 + 16 * q + 5) BF) as BR5.
    ckK m1 MU BY (A + (i0 + 16 * q) + 7) (i0 + 16 * q + 6) 6 0x82018.
    pose proof (bz_range bs (i0 + 16 * q + 6) BF) as BR6.
    ckK m1 MU BY (A + (i0 + 16 * q) + 8) (i0 + 16 * q + 7) 6 0x82030.
    pose proof (bz_range bs (i0 + 16 * q + 7) BF) as BR7.
    ckK m1 MU BY (A + (i0 + 16 * q) + 9) (i0 + 16 * q + 8) 6 0x82048.
    pose proof (bz_range bs (i0 + 16 * q + 8) BF) as BR8.
    ckK m1 MU BY (A + (i0 + 16 * q) + 10) (i0 + 16 * q + 9) 6 0x82060.
    pose proof (bz_range bs (i0 + 16 * q + 9) BF) as BR9.
    ckK m1 MU BY (A + (i0 + 16 * q) + 11) (i0 + 16 * q + 10) 6 0x82078.
    pose proof (bz_range bs (i0 + 16 * q + 10) BF) as BR10.
    ckK m1 MU BY (A + (i0 + 16 * q) + 12) (i0 + 16 * q + 11) 6 0x82090.
    pose proof (bz_range bs (i0 + 16 * q + 11) BF) as BR11.
    ckK m1 MU BY (A + (i0 + 16 * q) + 13) (i0 + 16 * q + 12) 6 0x820a8.
    pose proof (bz_range bs (i0 + 16 * q + 12) BF) as BR12.
    ckK m1 MU BY (A + (i0 + 16 * q) + 14) (i0 + 16 * q + 13) 6 0x820c0.
    pose proof (bz_range bs (i0 + 16 * q + 13) BF) as BR13.
    ckK m1 MU BY (A + (i0 + 16 * q) + 15) (i0 + 16 * q + 14) 14 0x820d8.
    pose proof (bz_range bs (i0 + 16 * q + 14) BF) as BR14.
    pose proof (ck_buf_read m1 A bs (i0 + 16 * q + 15) _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs (i0 + 16 * q + 15) BF) as BR15.
    zstep. zstep. cbv beta. rewrite (bz_val bs (i0 + 16 * q + 15) BF). clear RDB.
    do 35 zstep.
    setreg 9 (Z_to_bv 64 (q + 1 - 347)) ltac:(f_equal; symmetry; apply cnt347; lia).
    replace (5552 - 16 * q) with (5552 - 16 * (q + 1) + 16) in RES by lia.
    rewrite (bz_skipn16 bs (i0 + 16 * q) ltac:(lia) ltac:(lia)) in RES. rewrite adl_inner_res_16 in RES by lia.
    replace (i0 + 16 * q + 16) with (i0 + 16 * (q + 1)) in RES by lia.
    if_cases KB; zify_cond KB.
    -
      replace (i0 + 16 * q + 16) with (i0 + 16 * (q + 1)) by lia.
      replace (Z.shiftr (A + (i0 + 16 * q)) 3 + 2147450882) with (Z.shiftr (A + (i0 + 16 * (q + 1))) 3 + 2147450880)
        by (replace (A + (i0 + 16 * (q + 1))) with (A + (i0 + 16 * q) + 16) by lia; rewrite shiftr3_add16; lia).
      eapply (IH k i0 (q + 1)); [lia|lia|lia|lia| | | eapply adl_inner_res_eq; [ | | exact RES] |exact INV1|exact CONT]; lia.
    -
      zstep.
      assert (Q346 : q = 346) by lia. 
      replace (q + 1 - 347) with 0 by lia.
      replace (i0 + 16 * (q + 1)) with (i0 + 5552) in RES by lia.
      replace (5552 - 16 * (q + 1)) with 0 in RES by lia. rewrite adl_inner_res_0 in RES.
      eapply CONT; [ | | eapply adl_blocks_res_red_eq; [ | | exact RES]]; lia.
  Qed.
  Lemma adl_outer : forall (k : nat) i0 sa sb res m1
      (x1 x5 x6 x7 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    Z.of_nat k = (n - i0) / 5552 -> 0 <= i0 -> 5552 <= n - i0 -> 0 <= sa <= 65535 -> 0 <= sb <= 65535 ->
    res = adl_blocks_res k (sa, sb) (skipn (Z.to_nat i0) bs) ->
    INVN0 m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -160)) gp tp x5 x6 x7 (Z_to_bv 64 (A + i0)) x9 x10 (Z_to_bv 64 A) (Z_to_bv 64 (n - i0)) x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 2147450880) (Z_to_bv 64 sa) (Z_to_bv 64 i0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (Z_to_bv 64 (A + i0)))
          FR (Z_to_bv 64 0x81f48) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i0 sa sb res m1 x1 x5 x6 x7 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                                   HK I0 N0 SA SB RES INV1.
    { exfalso. Z.div_mod_to_equations. lia. }
    pose proof INV1 as ((j0 & j40 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    do 7 zstep.
    setreg 12 (Z_to_bv 64 (n - i0 - 5552)) ltac:(symmetry; apply sub5552_mach).
    setreg 8 (Z_to_bv 64 (Z.shiftr (A + (i0 + 16 * 0)) 3 + 2147450880)) ltac:(f_equal; replace (i0 + 16 * 0) with i0 by lia; lia).
    setreg 18 (Z_to_bv 64 (i0 + 16 * 0)) ltac:(f_equal; lia).
    rewrite adl_blocks_res_S in RES. change NMAX with (5552 - 16 * 0) in RES.
    replace (Z.to_nat i0) with (Z.to_nat (i0 + 16 * 0)) in RES by lia.
    assert (INV2 : INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) m2).
    { split; [eexists; exact FRM|]. repeat (split; [assumption|]). assumption. }
    eapply (adl_inner 347 k i0 0); [lia|lia|lia|lia|lia|lia|exact RES|exact INV2| ].
    intros sa' sb' y1 y5 y6 y7 y8 y10 y13 y14 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 SA' SB' RES'.
    do 7 zstep.
    setreg 13 (Z_to_bv 64 (amag_t sa')) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    zstep.
    setreg 10 (Z_to_bv 64 (amag_t sb')) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    pose proof (amag_t_range sa' ltac:(lia)) as TRa. pose proof (amag_v_range sa' ltac:(lia)) as VRa.
    pose proof (amag_q_range sa' ltac:(lia)) as QRa. unfold amag_q in QRa.
    pose proof (amag_t_range sb' ltac:(lia)) as TRb. pose proof (amag_v_range sb' ltac:(lia)) as VRb.
    pose proof (amag_q_range sb' ltac:(lia)) as QRb. unfold amag_q in QRb.
    do 14 zstep.
    setreg 17 (Z_to_bv 64 (sa' mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sa') by lia; unfold amag_q; reflexivity).
    setreg 15 (Z_to_bv 64 (sb' mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sb') by lia; unfold amag_q; reflexivity).
    pose proof (mod_BASE_range sa') as MRa. pose proof (mod_BASE_range sb') as MRb. unfold BASE in MRa, MRb.
    unfold adl_red in RES'. cbn [fst snd] in RES'.
    do 4 zstep.
    if_cases KE; zify_cond KE; rewrite Z.shiftr_div_pow2 in KE by lia; change (2 ^ 4) with 16 in KE.
    -
      assert (K0 : k = 0%nat) by (Z.div_mod_to_equations; lia). rewrite K0 in RES'.
      replace (A + i0 + 5552) with (A + (i0 + 5552)) by lia. replace (n - i0 - 5552) with (n - (i0 + 5552)) by lia.
      eapply (CTX adl_after_blocks); [ | | | |exact RES'| eapply adl_INVN_T; exact INV2]; first [lia | Z.div_mod_to_equations; lia].
    -
      replace (A + i0 + 5552) with (A + (i0 + 5552)) by lia. replace (n - i0 - 5552) with (n - (i0 + 5552)) by lia.
      eapply (IH (i0 + 5552)); [ | | | | |exact RES'| eapply adl_INVN_0; exact INV2]; first [lia | Z.div_mod_to_equations; lia].
  Qed.
End P.
End AdlA_zn.
Module AdlA_z.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.AdlAGlue C7_13.AdlA_zs C7_13.AdlA_zt C7_13.AdlA_zn.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 160.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis AR : 0 <= adler < 2^64.
  Hypothesis A1R : 1 <= A.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis ALO : A + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m A (A + n).
  Hypothesis RB : rng RNG A n.
  Hypothesis RS : shrng RNG A (A + n).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 160, SP)].
  Notation POST res := (ck_postA 160 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation CTX L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                       LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).
  Lemma adl_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    mem_inv asegs m -> stk asegs m lo SP -> rt_got m -> rt_shbase m -> bytes_at asegs m A (zb bs) ->
    evtF asegs RNG (POST (adler32_z_model adler bs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 adler) (Z_to_bv 64 A) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 Symbols.Asan.s_adler32_z) fc None m (seg_rom asegs)).
  Proof using All.
    intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MI ST GOT SHB BY.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    pose proof (lo16_range adler) as LR. pose proof (hi16_range adler) as HR.
    assert (N0 : 0 <= n) by lia.
    carve_frame 160%nat ST.
    do 14 zstep.
    do 7 zstep.
    rewrite lo16_mach, (hi16_mach adler ltac:(lia)).
    replace (SP + -160) with (SP - 160) in MU by lia.
    zstep.
    if_cases K1; zify_cond K1.
    2:{
        eapply (CTX adl_len1); [exact K1|].
        split; [eexists; exact FR0|]. repeat (split; [assumption|]). assumption. }
    do 1 zstep. if_cases KA; zify_cond KA. { exfalso. lia. }
    do 2 zstep. if_cases K16; zify_cond K16.
    -
      do 5 zstep.
      assert (MB : adler32_z_model adler bs = adl_blocks_res (Z.to_nat (n / 5552)) (lo16 adler, hi16 adler) (skipn (Z.to_nat 0) bs)).
      { change (skipn (Z.to_nat 0) bs) with bs. rewrite <- NL. apply adl_model_blocks. unfold Zlen. lia. }
      if_cases KN; zify_cond KN; rewrite Z.shiftr_div_pow2 in KN by lia; change (2 ^ 4) with 16 in KN.
      +
        do 2 zstep.
        replace (n / 5552) with 0 in MB by (Z.div_mod_to_equations; lia). change (Z.to_nat 0) with 0%nat in MB at 1.
        rewrite (adl_blocks_res_0_cons _ _ (skipn_nonnil n bs NL 0 ltac:(lia))) in MB.
        replace (Z_to_bv 64 A) with (Z_to_bv 64 (A + 0)) by (f_equal; lia).
        replace (Z_to_bv 64 n) with (Z_to_bv 64 (n - 0)) by (f_equal; lia).
        eapply (CTX adl_tail_setup); [ | | | | |exact MB| ]; try lia.
        split; [eexists; eexists; exact FR0|]. repeat (split; [assumption|]). assumption.
      +
        do 13 zstep.
        pose proof (CTX adl_outer (Z.to_nat (n / 5552)) 0) as HO. rewrite Z.add_0_r, Z.sub_0_r in HO.
        eapply HO; [ | | | | |exact MB| ]; try lia.
        split; [eexists; eexists; exact FR0|]. repeat (split; [assumption|]). assumption.
    -
      assert (SE : adler32_z_model adler bs =
                   Z.lor ((snd (adler_fold (lo16 adler, hi16 adler) (skipn (Z.to_nat 0) bs)) mod BASE) * 65536)
                         (csub (fst (adler_fold (lo16 adler, hi16 adler) (skipn (Z.to_nat 0) bs))))).
      { change (skipn (Z.to_nat 0) bs) with bs. rewrite <- (adler_short_exit adler bs); [reflexivity| unfold Zlen; lia | unfold Zlen; lia]. }
      zstep. if_cases KZ; zify_cond KZ.
      +
        assert (BN : bs = []) by (destruct bs; [reflexivity| cbn in NL; lia]).
        assert (SE0 : adler32_z_model adler bs = Z.lor (hi16 adler mod BASE * 65536) (csub (lo16 adler))).
        { rewrite SE. change (skipn (Z.to_nat 0) bs) with bs. rewrite BN. reflexivity. }
        eapply (CTX adl_short_fin); [ | |exact SE0| ]; try lia.
        split; [eexists; exact FR0|]. repeat (split; [assumption|]). assumption.
      + zstep.
        replace (Z_to_bv 64 A) with (Z_to_bv 64 (A + 0)) by (f_equal; lia).
        replace (Z_to_bv 64 n) with (Z_to_bv 64 (n - 0)) by (f_equal; lia).
        eapply (CTX adl_short_loop (Z.to_nat n) 0); [ | | | | | |exact SE| ]; try lia.
        split; [eexists; exact FR0|]. repeat (split; [assumption|]). assumption.
  Qed.
End P.
Theorem adler32_z_proofA : adler32_z_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo adler A bs MI ST LOS KLO GOT SHB A0 AR A1 A1R ALO A2 (BY & BF & UNP & RB & RS) RI RSTK.
  subst a0 a1 a2. unfold CK_ADLER32Z_STACK in *. unfold ACK_ADLER32Z.
  eapply (adl_entry RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A (Z.of_nat (length bs)) bs
                    LOS KLO AR A1R eq_refl ALO BF UNP RB RS RI RSTK); assumption.
Qed.
Theorem adler32_z_null_proofA : adler32_z_null_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo MI ST LOS KLO GOT SHB A1 A2 RI RSTK.
  subst a1 a2. unfold CK_ADLER32Z_STACK in *. unfold ACK_ADLER32Z.
  pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
  pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 160%nat ST.
  do 14 zstep. do 7 zstep.
  replace (bv_unsigned sp + -160) with (bv_unsigned sp - 160) in MU by lia.
  zstep. if_true. zstep. if_true.
  assert (UNP0 : unpoisoned m lo (lo + 0)) by (replace (lo + 0) with lo by lia; apply unpoisoned_nil; lia).
  assert (RB0 : rng RNG lo 0) by (eapply rng_sub'; [exact RSTK| lia]).
  assert (RS0 : shrng RNG lo (lo + 0)) by (intros H; lia).
  eapply (adl_epi RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo 0 lo 0 []
                  LOS KLO ltac:(lia) ltac:(lia) eq_refl ltac:(lia) (Forall_nil _) UNP0 RB0 RS0 RI RSTK 1).
  split; [eexists; exact FR0|]. repeat (split; [assumption|]).
  apply bytes_at_nil. lia.
Qed.
End AdlA_z.
Module AdlA_closed.
From Stdlib Require Import ZArith List.
Import AsanChecksumImageAndStatements.CkAIface.
Import C7_3.AdlA_wrap C7_13.AdlA_z C7_13.AdlA_comb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem adler32_z_A : adler32_z_stmtA. Proof. exact adler32_z_proofA. Qed.
Theorem adler32_A : adler32_stmtA. Proof. exact (adler32_proofA adler32_z_proofA). Qed.
Theorem adler32_null_A : adler32_null_stmtA. Proof. exact (adler32_null_proofA adler32_z_null_proofA). Qed.
Theorem adler32_combine_A : adler32_combine_stmtA. Proof. exact adler32_combine_proofA. Qed.
End AdlA_closed.
Module CrcA_zkit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkMathCrc.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C78.CrcAMirror C7_3.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition crcz_framec (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP : Z) (m1 : amem) : Prop :=
  exists junk40, rw_cells asegs m1 (SP + -144)
    [CB 40 junk40; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition crcz_inv (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP lo A : Z) (bs : list Z) (m m1 : amem) : Prop :=
  crcz_framec ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP m1
  /\ stk asegs m1 lo (SP + -144)
  /\ munch [(SP - 144, SP)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
  /\ bytes_at asegs m1 A (zb bs).
Definition crcz_tail_stmt (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z) : Prop :=
  forall (m1 : amem) (i c res : Z)
      (x1 x5 x6 x7 x8 x9 x10 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (bv_unsigned sp) lo A bs m m1 ->
    0 <= i <= Z.of_nat (length bs) -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat i) bs)) M32 ->
    evtF asegs RNG (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (Z.of_nat (length bs) - i)) x13 x14
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 x28 x29 x30 (Z_to_bv 64 c))
          F (Z_to_bv 64 0x8140c) fc None m1 (seg_rom asegs)).
Lemma zx32_lit : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. f_equal. apply Z.mod_small. lia. Qed.
Lemma shrng_acc_off : forall RNG lo hi a j,
  shrng RNG lo hi -> lo <= a -> a + 8 * j < hi -> 0 <= j -> 0 <= lo ->
  acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr a 3 + j), 1%nat).
Proof.
  intros RNG lo hi a j H Ha Hj J0 L0. specialize (H ltac:(lia)).
  apply (rng_acc_litZ RNG (shad lo) (shad (hi - 1) + 1 - shad lo) _ 1%nat 1 H eq_refl ltac:(lia)).
  rewrite !shad_div. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ASHOFF.
  Z.div_mod_to_equations. lia.
Qed.
Lemma shiftr3_off : forall a j, 0 <= a -> Z.shiftr (a + 8 * j) 3 = Z.shiftr a 3 + j.
Proof. intros a j Ha. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. Qed.
Ltac crcz_acc_hint :=
  lazymatch goal with
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr (Symbols.Asan.s_crc_table + ?x) 3 + 2147450880), 1%nat) =>
      lazymatch goal with H : shrng RNG Symbols.Asan.s_crc_table ?hi |- _ => apply (shrng_acc RNG
        Symbols.Asan.s_crc_table hi (Symbols.Asan.s_crc_table + x) H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr (Symbols.Asan.s_crc_braid_table + ?x) 3 + 2147450880), 1%nat) =>
      lazymatch goal with H : shrng RNG Symbols.Asan.s_crc_braid_table ?hi |- _ => apply (shrng_acc RNG
        Symbols.Asan.s_crc_braid_table hi (Symbols.Asan.s_crc_braid_table + x) H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr ?a 3 + 2147450880), 1%nat) =>
      lazymatch goal with H : shrng RNG ?lo (?lo + Z.of_nat (length ?l)) |- _ =>
        apply (shrng_acc RNG lo (lo + Z.of_nat (length l)) a H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (2147450880 + Z.shiftr ?a 3 + ?j), 1%nat) =>
      lazymatch goal with H : shrng RNG ?lo (?lo + Z.of_nat (length ?l)) |- _ =>
        apply (shrng_acc_off RNG lo (lo + Z.of_nat (length l)) a j H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (Symbols.Asan.s_crc_table + ?x), ?n) =>
      lazymatch goal with H : rng RNG 65536 ?len |- _ => solve_acc_with H end
  | |- acc_in ?RNG (Z_to_bv 64 (Symbols.Asan.s_crc_braid_table + ?x), ?n) =>
      lazymatch goal with H : rng RNG 65536 ?len |- _ => solve_acc_with H end
  end.
Lemma bnez_sval_true : forall b : byte,
  negb (bv_eqb (Z_to_bv 64 (sval b)) (Z_to_bv 64 0)) = true -> sval b <> 0.
Proof.
  intros b H E. rewrite E in H. cbn in H. discriminate.
Qed.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma ck_slow1 : forall a (b : byte),
  (sval b = 0 \/ (0 < sval b <= 7 /\ a mod 8 + 1 - 1 < sval b)) -> sval b <> 0 ->
  bv_lts (Z_to_bv 64 (Z.land a 7)) (Z_to_bv 64 (sval b)) = true.
Proof.
  intros a b CK NZ. unfold bv_lts. rewrite land7_mod.
  rewrite !signed_lit_small64 by (pose proof (sval_range b); Z.div_mod_to_equations; lia).
  apply Z.ltb_lt. destruct CK as [Z0|[_ C]]; [contradiction| lia].
Qed.
Lemma ck_slow4 : forall a (b : byte),
  (sval b = 0 \/ (0 < sval b <= 7 /\ a mod 8 + 3 < sval b)) -> sval b <> 0 ->
  bv_lts (Z_to_bv 64 (Z.land a 7 + 3)) (Z_to_bv 64 (sval b)) = true.
Proof.
  intros a b CK NZ. unfold bv_lts. rewrite land7_mod.
  rewrite !signed_lit_small64 by (pose proof (sval_range b); Z.div_mod_to_equations; lia).
  apply Z.ltb_lt. destruct CK as [Z0|[_ C]]; [contradiction| lia].
Qed.
Lemma ck_slow4' : forall a (b : byte),
  (sval b = 0 \/ (0 < sval b <= 7 /\ a mod 8 + 4 - 1 < sval b)) -> sval b <> 0 ->
  bv_lts (Z_to_bv 64 (Z.land a 7 + 3)) (Z_to_bv 64 (sval b)) = true.
Proof. intros a b CK NZ. apply ck_slow4; [|exact NZ]. destruct CK as [Z0|[C1 C2]]; [left; exact Z0| right; split; [exact C1| lia]]. Qed.
Ltac ck_fast U JOIN CK :=
  ck_join U JOIN;
  [ let K := fresh "K" in
    if_cases K;
    [ apply bnez_sval_true in K; ck_slow_steps;
      lazymatch goal with
      | |- evtF _ _ _ (MS _ _ (if bv_lts (Z_to_bv 64 (Z.land ?a 7 + 3)) (Z_to_bv 64 (sval ?b)) then _ else _) _ _ _ _) =>
          first [ rewrite (ck_slow4 a b CK K) | rewrite (ck_slow4' a b CK K) ]; ck_done U
      | |- evtF _ _ _ (MS _ _ (if bv_lts (Z_to_bv 64 (Z.land ?a 7)) (Z_to_bv 64 (sval ?b)) then _ else _) _ _ _ _) =>
          rewrite (ck_slow1 a b CK K); ck_done U
      end
    | ck_done U ]
  | ].
Lemma Z_to_bv8_eqmod : forall x y, x mod 256 = y mod 256 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof.
  intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 8) with 256. exact H.
Qed.
Lemma le4_wle : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  le4 (Z_to_bv 64 (wle b0 b1 b2 b3)) = [Z_to_bv 8 b0; Z_to_bv 8 b1; Z_to_bv 8 b2; Z_to_bv 8 b3].
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. unfold le4, wle. rewrite unsigned_lit by lia.
  cbn [Z_to_le_bytes]. rewrite !Z.shiftr_shiftr by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ (8 + 8 + 8)) with 16777216. change (2 ^ (8 + 8)) with 65536.
  change (2 ^ 8) with 256. change (2 ^ 16) with 65536. change (2 ^ 24) with 16777216.
  f_equal; [apply Z_to_bv8_eqmod; Z.div_mod_to_equations; lia|].
  f_equal; [apply Z_to_bv8_eqmod; Z.div_mod_to_equations; lia|].
  f_equal; [apply Z_to_bv8_eqmod; Z.div_mod_to_equations; lia|].
  f_equal. apply Z_to_bv8_eqmod; Z.div_mod_to_equations; lia.
Qed.
Lemma ck_buf_read4 : forall m A bs (i : Z) a,
  bytes_at asegs m A (zb bs) -> bytes bs -> 0 <= i -> i + 4 <= Z.of_nat (length bs) -> a = wa (A + i) ->
  ov_read_bytes asegs m a 4 = Some (le4 (Z_to_bv 64 (wdp bs i))).
Proof.
  intros m A bs i a HB BF Hi Hl ->.
  rewrite (bytes_at_read asegs m A (zb bs) i 4 HB Hi) by (rewrite zb_length; lia).
  f_equal. rewrite <- zb_skipn, <- zb_firstn.
  do 4 (rewrite firstn_S_skipn by lia). cbn [firstn]. unfold wdp.
  rewrite le4_wle by (apply bzp_range; exact BF).
  unfold zb. cbn [map]. repeat (f_equal; try lia).
Qed.
Lemma zr_lit_8 : 0 <= 8. Proof. lia. Qed.
Lemma zr_lit_24 : 0 <= 24. Proof. lia. Qed.
Lemma zr_lit_6 : 0 <= 6. Proof. lia. Qed.
Lemma zr_lit_14 : 0 <= 14. Proof. lia. Qed.
Lemma zr_lit_2p32 : 0 < 4294967296 <= 2 ^ 64. Proof. lia. Qed.
Lemma zr_lit_255 : 0 <= 255 < 2 ^ 64. Proof. lia. Qed.
Lemma zr_lit_1020 : 0 <= 1020 < 2 ^ 64. Proof. lia. Qed.
Ltac pose_zr_lits :=
  pose proof zr_lit_8 as ZL8; pose proof zr_lit_2p32 as ZL32; pose proof zr_lit_255 as ZL255;
  pose proof zr_lit_24 as ZL24; pose proof zr_lit_6 as ZL6; pose proof zr_lit_14 as ZL14; pose proof zr_lit_1020 as ZL1020.
Lemma ctab_addr_range : forall i, 0 <= i < 256 -> 0 <= Symbols.Asan.s_crc_table + 4 * i < 2 ^ 64.
Proof. intros i H. lia. Qed.
Lemma braid_addr_range : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> 0 <= Symbols.Asan.s_crc_braid_table + 4 * (256 * k +
  i) < 2 ^ 64.
Proof. intros k i Hk H. lia. Qed.
Definition crcz_frameb (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP : Z) (v8 v16 v24 v32 : word) (m1 : amem) : Prop :=
  exists junk8, rw_cells asegs m1 (SP + -144)
    [CB 8 junk8; C8 v8; C8 v16; C8 v24; C8 v32; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition crcz_invb (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP lo A : Z) (bs : list Z)
    (v8 v16 v24 v32 : word) (m m1 : amem) : Prop :=
  crcz_frameb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP v8 v16 v24 v32 m1
  /\ stk asegs m1 lo (SP + -144)
  /\ munch [(SP - 144, SP)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
  /\ bytes_at asegs m1 A (zb bs).
Lemma rw_cells_CB8_C8 : forall m A pre bs post,
  rw_cells asegs m A (pre ++ CB 8 bs :: post) -> rw_cells asegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre bs post [[Hwf Hb] Hw].
  assert (L : length bs = 8%nat).
  { apply cells_wf_app in Hwf. destruct Hwf as [_ [H _]]. exact H. }
  split; [split|].
  - apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]]. apply cells_wf_app. split; [exact H1|]. split; [exact I| exact H3].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. rewrite (le8_of_bytes bs L). exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.
Lemma crcz_invb_inv : forall ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v8 v16 v24 v32 m m1,
  crcz_invb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v8 v16 v24 v32 m m1 ->
  crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs m m1.
Proof.
  intros until m1. intros ([j8 FR] & REST). split; [|exact REST].
  pose proof (rw_cells_merge asegs m1 (SP + -144) [] [CB 8 j8; C8 v8; C8 v16; C8 v24; C8 v32]
                [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] FR) as M.
  cbn [app cells_size csize Nat.add] in M. eexists. exact M.
Qed.
Lemma braid_idx_range : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> 0 <= 256 * k + i < 1024.
Proof. intros. lia. Qed.
Lemma braid_wa : forall k i, Z_to_bv 64 (Symbols.Asan.s_crc_braid_table + 4 * (256 * k + i)) = wa (ABRAID + 1024 * k + 4
  * i).
Proof. intros. unfold wa, ABRAID. f_equal. lia. Qed.
Lemma k0_range : 0 <= 0 < 4. Proof. lia. Qed.
Lemma k1_range : 0 <= 1 < 4. Proof. lia. Qed.
Lemma k2_range : 0 <= 2 < 4. Proof. lia. Qed.
Lemma k3_range : 0 <= 3 < 4. Proof. lia. Qed.
End CrcA_zkit.
Module CrcA_zbraid.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C78.CrcAMirror C7_3.CrcAMirror C7_13.CrcA_zkit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= crcz_acc_hint.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 144.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis CKSH : ck_sh m.
  Hypothesis BUF : ck_buf RNG m A bs.
  Hypothesis A1 : 1 <= A.
  Hypothesis ALO : A + Z.of_nat (length bs) <= lo.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation LEN := (Z.of_nat (length bs)).
  Section B.
    Variables (v8 v16 v24 : word) (i0 ib cnt x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Z).
    Hypothesis Hib : 0 <= ib.
    Hypothesis Hl : ib + 20 <= LEN.
    Hypothesis Hal : (A + ib) mod 4 = 0.
    Hypothesis Hi0 : 0 <= i0 <= LEN.
    Hypothesis Rc : 1 <= cnt < 2^64.
    Hypothesis R0 : 0 <= x0 < 2^64.
    Hypothesis R1 : 0 <= x1 < 2^64.
    Hypothesis R2 : 0 <= x2 < 2^64.
    Hypothesis R3 : 0 <= x3 < 2^64.
    Hypothesis R4 : 0 <= x4 < 2^64.
    Hypothesis RY0 : 0 <= y0 < 2^64.
    Hypothesis RY1 : 0 <= y1 < 2^64.
    Hypothesis RY2 : 0 <= y2 < 2^64.
    Hypothesis RY3 : 0 <= y3 < 2^64.
    Hypothesis RY4 : 0 <= y4 < 2^64.
    Notation INVB mm v32 := (crcz_invb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v8 v16 v24 v32 m mm).
    Lemma b_wk : forall off, off = 0 \/ off = 4 \/ off = 8 \/ off = 12 \/ off = 16 ->
      A <= A + ib + off /\ A + ib + off + 4 <= A + LEN /\ 1 <= 4 /\ (A + ib + off) mod 8 + 4 <= 8.
    Proof using A bs A1 ib Hib Hl Hal. ltac2:(PinC.pin_clear [@A; @bs; @A1; @ib; @Hib; @Hl; @Hal; @lo; @m; @ALO; @KLO;
      @CKSH]). intros off H. repeat split; try lia; Z.div_mod_to_equations; lia. Qed.
    Lemma b_rw : forall mm v32 off, INVB mm v32 -> 0 <= off <= 16 ->
      ov_read_bytes asegs mm (Z_to_bv 64 (A + ib + off)) 4 = Some (le4 (Z_to_bv 64 (wdp bs (ib + off)))).
    Proof using RNG ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs BUF A1 v8 v16 v24 ib Hib Hl.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @lo; @A;
      @bs; @BUF; @A1; @v8; @v16; @v24; @ib; @Hib; @Hl; @ALO; @KLO; @CKSH]).
      intros mm v32 off HINV H. destruct HINV as (_ & _ & _ & _ & _ & BY). destruct BUF as (_ & BF & _).
      apply (ck_buf_read4 mm A bs (ib + off) _ BY BF); [lia | lia | unfold wa; f_equal; lia].
    Qed.
    Lemma b_ar : forall off, 0 <= off <= 20 -> 0 <= A + ib + off < 2 ^ 64.
    Proof using sp lo A bs LOS KLO A1 ALO ib Hib Hl. ltac2:(PinC.pin_clear [@sp; @lo; @A; @bs; @LOS; @KLO; @A1; @ALO;
      @ib; @Hib; @Hl; @m; @CKSH]). intros off H. pose proof KLO as K. unfold KHIGH in K. pose_sp_range sp. lia. Qed.
    Ltac bw_ck a WK UNP MU WA :=
      let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        destruct (unpoisoned_check_mu _ lo m mm A (A + LEN) a 4 UNP MU WA ALO KLO
                    (proj1 WK) (proj1 (proj2 WK)) (proj1 (proj2 (proj2 WK))) (proj2 (proj2 (proj2 WK)))) as (b & RD & CK & SR)
      end.
    Ltac z3 := zstep; zstep; zstep; rewrite sxb_sval.
    Ltac z4 := zstep; zstep; zstep; zstep; rewrite sxb_sval.
    Ltac b_join U OK :=
      zstep; lazymatch goal with CK : sval _ = 0 \/ _ |- _ => ck_fast U OK CK; clear CK end.
    Ltac b_word BF :=
      lazymatch goal with |- context [sx32 (Z_to_bv 64 (wdp bs ?j))] => rewrite (sx32_sxz (wdp bs j) (wdp_range64 bs j BF)) end.
    Ltac b_tabv :=
      lazymatch goal with |- context [sx32 (Z_to_bv 64 (btab ?k ?j))] => rewrite (sx32_sxz (btab k j) (btab_range64 k j)) end.
    Ltac btab_site r k idx ALEM KR IR MU WA MI TLB :=
      setreg r (Z_to_bv 64 (Symbols.Asan.s_crc_braid_table + 4 * (256 * k + idx))) ltac:(f_equal; symmetry; apply ALEM);
      let SX := fresh "SX" in let TR := fresh "TR" in let HI := fresh "HI" in
      pose proof (sxz_range (btab k idx)) as SX; pose proof (braid_addr_range k idx KR IR) as TR; pose proof IR as HI;
      let b2 := fresh "b" in let RD2 := fresh "RD" in let CK2 := fresh "CK" in let SR2 := fresh "SR" in let RDT := fresh "RDT" in
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        destruct (tab_check_mu _ lo m mm Symbols.Asan.s_crc_braid_table 1024 (256 * k + idx) (btab_unpoisoned m CKSH) MU
          WA TLB KLO eq_refl
                    (braid_idx_range k idx KR IR)) as (b2 & RD2 & CK2 & SR2);
        pose proof (btab_read mm k idx (Z_to_bv 64 (Symbols.Asan.s_crc_braid_table + 4 * (256 * k + idx))) MI KR IR
          (braid_wa k idx)) as RDT
      end.
    Ltac b_done := apply evtF_done; repeat eexists.
    Definition bseg1_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_a2 q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10 q_s11 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (wdp bs ib))) (Z_to_bv 64 (cnt)) (Z_to_bv 64
        (sxz (wdp bs (ib + 8)))) (Z_to_bv 64 (x2)) (Z_to_bv 64 (sxz (wdp bs (ib + 4)))) (Z_to_bv 64 (A + ib)) (Z_to_bv
        64 (A + i0)) q_a2 (Z_to_bv 64 (x1)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) (Z_to_bv 64
        Symbols.Asan.s_crc_table) (Z_to_bv 64 (sxz (wdp bs (ib + 12)))) q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10
        q_s11 (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (x3)) (Z_to_bv 64 (x0))) F
        (Z_to_bv 64 0x80b18) fc None mm (seg_rom asegs)).
    Lemma bseg1 : forall (mm : amem) (v32 : word) (p_ra p_t0 p_t2 p_s1 p_a2 p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 : word), INVB mm v32 ->
      evtF asegs RNG (bseg1_post mm)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 (Z_to_bv 64 (cnt)) p_t2 (Z_to_bv 64 (x2)) p_s1 (Z_to_bv 64 (A
          + ib)) (Z_to_bv 64 (A + i0)) p_a2 (Z_to_bv 64 (x1)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) (Z_to_bv 64
          Symbols.Asan.s_crc_table) p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 (Z_to_bv 64
          Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (x3)) (Z_to_bv 64 (x0))) F (Z_to_bv 64
          0x80aa8) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO BUF A1 ALO RISH v8 v16 v24
      i0 ib cnt x0 x1 x2 x3 x4 Hib Hl Hal. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4;
      @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @BUF; @A1; @ALO; @RISH; @v8; @v16;
      @v24; @i0; @ib; @cnt; @x0; @x1; @x2; @x3; @x4; @Hib; @Hl; @Hal; @CKSH]).
      intros mm v32 p_ra p_t0 p_t2 p_s1 p_a2 p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 HINV.
      pose proof HINV as ([junk8 FR] & ST & MU & WM & MI & BY).
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.Asan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (b_wk 0 ltac:(lia)) as WK0. rewrite !Z.add_0_r in WK0.
      pose proof (b_wk 4 ltac:(lia)) as WK1. pose proof (b_wk 8 ltac:(lia)) as WK2.
      pose proof (b_wk 12 ltac:(lia)) as WK3. pose proof (b_wk 16 ltac:(lia)) as WK4.
      pose proof (b_rw mm v32 0 HINV ltac:(lia)) as RW0. rewrite !Z.add_0_r in RW0.
      pose proof (b_rw mm v32 4 HINV ltac:(lia)) as RW1. pose proof (b_rw mm v32 8 HINV ltac:(lia)) as RW2.
      pose proof (b_rw mm v32 12 HINV ltac:(lia)) as RW3.
      pose proof (b_ar 0 ltac:(lia)) as AR0. rewrite Z.add_0_r in AR0.
      pose proof (b_ar 4 ltac:(lia)) as AR1. pose proof (b_ar 8 ltac:(lia)) as AR2.
      pose proof (b_ar 12 ltac:(lia)) as AR3. pose proof (b_ar 16 ltac:(lia)) as AR4.
      pose proof (sxz_range (wdp bs ib)) as SW0. pose proof (sxz_range (wdp bs (ib + 4))) as SW1.
      pose proof (sxz_range (wdp bs (ib + 8))) as SW2. pose proof (sxz_range (wdp bs (ib + 12))) as SW3.
      bw_ck (A + ib) WK0 UNP MU WA. z3. b_join 17 0x80ab8.
      bw_ck (A + ib + 4) WK1 UNP MU WA. z4. zstep. b_word BF. b_join 7 0x80ad0.
      bw_ck (A + ib + 8) WK2 UNP MU WA. z4. zstep. b_word BF. b_join 7 0x80ae8.
      bw_ck (A + ib + 12) WK3 UNP MU WA. z4. zstep. b_word BF. b_join 18 0x80b00.
      bw_ck (A + ib + 16) WK4 UNP MU WA. z4. zstep. b_word BF. b_join 19 0x80b18.
      b_done.
    Qed.
    Definition bseg2_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_t2 q_a3 q_a4 q_a7 q_s7 q_s8 q_s9 q_s10 q_s11 q_t5 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 0 (bI0 (dY0 (wdp bs (ib + 12)) x3)))))
        (Z_to_bv 64 (cnt)) q_t2 (Z_to_bv 64 (sxz (btab 0 (bI0 (dY0 (wdp bs (ib + 4)) x1))))) (Z_to_bv 64 (sxz (btab 0
        (bI0 (dY0 (wdp bs (ib + 8)) x2))))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A + i0)) (Z_to_bv 64
        (Symbols.Asan.s_crc_braid_table + 4 * (256 * 0 + bI0 (dY0 (wdp bs (ib + 16)) x4)))) q_a3 q_a4 (Z_to_bv 64
        2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) q_a7 (Z_to_bv 64 ((dY0 (wdp bs (ib + 16)) x4))) (Z_to_bv 64
        ((dY0 (wdp bs (ib + 12)) x3))) (Z_to_bv 64 ((dY0 (wdp bs (ib + 8)) x2))) (Z_to_bv 64 ((dY0 (wdp bs (ib + 4))
        x1))) (Z_to_bv 64 ((dY0 (wdp bs ib) x0))) q_s7 q_s8 q_s9 q_s10 q_s11 (Z_to_bv 64 Symbols.Asan.s_crc_braid_table)
        (Z_to_bv 64 (A + ib)) q_t5 (Z_to_bv 64 (sxz (btab 0 (bI0 (dY0 (wdp bs ib) x0)))))) F (Z_to_bv 64 0x80bcc) fc
        None mm (seg_rom asegs)).
    Lemma bseg2 : forall (mm : amem) (v32 : word) (p_ra p_a2 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 : word), INVB mm v32 ->
      evtF asegs RNG (bseg2_post mm)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (wdp bs ib))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz
          (wdp bs (ib + 8)))) (Z_to_bv 64 (x2)) (Z_to_bv 64 (sxz (wdp bs (ib + 4)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64
          (A + i0)) p_a2 (Z_to_bv 64 (x1)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) (Z_to_bv 64
          Symbols.Asan.s_crc_table) (Z_to_bv 64 (sxz (wdp bs (ib + 12)))) p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10
          p_s11 (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (x3)) (Z_to_bv 64 (x0))) F
          (Z_to_bv 64 0x80b18) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 RI RISH v8 v16
      v24 i0 ib cnt x0 x1 x2 x3 x4 Hib Hl R0 R1 R2 R3 R4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1;
      @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @RI;
      @RISH; @v8; @v16; @v24; @i0; @ib; @cnt; @x0; @x1; @x2; @x3; @x4; @Hib; @Hl; @R0; @R1; @R2; @R3; @R4; @ALO]).
      intros mm v32 p_ra p_a2 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 HINV.
      pose proof HINV as ([junk8 FR] & ST & MU & WM & MI & BY).
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.Asan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (b_rw mm v32 16 HINV ltac:(lia)) as RW4.
      pose proof (sxz_range (wdp bs (ib + 16))) as SW4.
      pose proof (sxz_range (wdp bs ib)) as SW0. pose proof (sxz_range (wdp bs (ib + 4))) as SW1.
      pose proof (sxz_range (wdp bs (ib + 8))) as SW2. pose proof (sxz_range (wdp bs (ib + 12))) as SW3.
      pose proof (dY0_range (wdp bs ib) x0 R0) as DY0. pose proof (dY0_range (wdp bs (ib + 4)) x1 R1) as DY1.
      pose proof (dY0_range (wdp bs (ib + 8)) x2 R2) as DY2. pose proof (dY0_range (wdp bs (ib + 12)) x3 R3) as DY3.
      pose proof (dY0_range (wdp bs (ib + 16)) x4 R4) as DY4.
      zstep. rewrite <- (dY0_unfold (wdp bs ib) x0). zstep. zstep. zstep.
      btab_site 12 0 (bI0 (dY0 (wdp bs ib) x0)) (braid_addr0 (dY0 (wdp bs ib) x0)) k0_range (bI0_range (dY0 (wdp bs ib) x0)) MU WA MI TLB.
      z3. zstep. b_word BF. b_join 18 0x80b3c.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 4)) x1). zstep. zstep. zstep.
      btab_site 13 0 (bI0 (dY0 (wdp bs (ib + 4)) x1)) (braid_addr0 (dY0 (wdp bs (ib + 4)) x1)) k0_range (bI0_range (dY0 (wdp bs (ib + 4)) x1)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80b60.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 8)) x2). zstep. zstep. zstep.
      btab_site 12 0 (bI0 (dY0 (wdp bs (ib + 8)) x2)) (braid_addr0 (dY0 (wdp bs (ib + 8)) x2)) k0_range (bI0_range (dY0 (wdp bs (ib + 8)) x2)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80b84.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 12)) x3). zstep. zstep. zstep.
      btab_site 13 0 (bI0 (dY0 (wdp bs (ib + 12)) x3)) (braid_addr0 (dY0 (wdp bs (ib + 12)) x3)) k0_range (bI0_range (dY0 (wdp bs (ib + 12)) x3)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80ba8.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 16)) x4). zstep. zstep. zstep.
      btab_site 12 0 (bI0 (dY0 (wdp bs (ib + 16)) x4)) (braid_addr0 (dY0 (wdp bs (ib + 16)) x4)) k0_range (bI0_range (dY0 (wdp bs (ib + 16)) x4)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80bcc.
      b_done.
    Qed.
    Definition bseg3_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_t2 q_a3 q_a4 q_a7 q_t5 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64 (cnt)) q_t2
        (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A +
        i0)) (Z_to_bv 64 (Symbols.Asan.s_crc_braid_table + 4 * (256 * 1 + bI1 y4))) q_a3 q_a4 (Z_to_bv 64 2147450880)
        (Z_to_bv 64 Symbols.Asan.s_crc_table) q_a7 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2)) (Z_to_bv 64
        (y1)) (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 1 (bI1 y2)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y4)))) (Z_to_bv 64
        (sxz (btab 1 (bI1 y0)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y3)))) (Z_to_bv 64
        Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) q_t5 (Z_to_bv 64 (sxz (btab 0 (bI0 y0))))) F (Z_to_bv 64
        0x80c80) fc None mm (seg_rom asegs)).
    Lemma bseg3 : forall (mm : amem) (v32 : word) (p_ra p_t2 p_a3 p_a4 p_a7 p_s7 p_s8 p_s9 p_s10 p_s11 p_t5 : word), INVB mm v32 ->
      evtF asegs RNG (bseg3_post mm)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64 (cnt)) p_t2
          (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A
          + i0)) (Z_to_bv 64 (Symbols.Asan.s_crc_braid_table + 4 * (256 * 0 + bI0 y4))) p_a3 p_a4 (Z_to_bv 64
          2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) p_a7 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2))
          (Z_to_bv 64 (y1)) (Z_to_bv 64 (y0)) p_s7 p_s8 p_s9 p_s10 p_s11 (Z_to_bv 64 Symbols.Asan.s_crc_braid_table)
          (Z_to_bv 64 (A + ib)) p_t5 (Z_to_bv 64 (sxz (btab 0 (bI0 y0))))) F (Z_to_bv 64 0x80bcc) fc None mm (seg_rom
          asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF RI RISH v8 v16 v24
      i0 ib cnt y0 y1 y2 y3 y4 RY0 RY1 RY2 RY3 RY4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3;
      @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @RI; @RISH; @v8;
      @v16; @v24; @i0; @ib; @cnt; @y0; @y1; @y2; @y3; @y4; @RY0; @RY1; @RY2; @RY3; @RY4; @ALO]).
      intros mm v32 p_ra p_t2 p_a3 p_a4 p_a7 p_s7 p_s8 p_s9 p_s10 p_s11 p_t5 HINV.
      pose proof HINV as ([junk8 FR] & ST & MU & WM & MI & BY).
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.Asan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (btab_read mm 0 (bI0 y4) _ MI k0_range (bI0_range y4) (braid_wa 0 (bI0 y4))) as RDP. pose proof (bI0_range y4) as HRDP.
      zstep. zstep. zstep. zstep.
      btab_site 13 1 (bI1 y0) (braid_addr1 y0) k1_range (bI1_range y0) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80bf0.
      zstep. zstep. zstep. zstep.
      btab_site 12 1 (bI1 y1) (braid_addr1 y1) k1_range (bI1_range y1) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80c14.
      zstep. zstep. zstep. zstep.
      btab_site 13 1 (bI1 y2) (braid_addr1 y2) k1_range (bI1_range y2) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80c38.
      zstep. zstep. zstep. zstep.
      btab_site 14 1 (bI1 y3) (braid_addr1 y3) k1_range (bI1_range y3) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80c5c.
      zstep. zstep. zstep. zstep.
      btab_site 12 1 (bI1 y4) (braid_addr1 y4) k1_range (bI1_range y4) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 17 0x80c80.
      b_done.
    Qed.
    Definition bseg4_post : machine_state -> Prop := fun ms' => exists (mm3 : amem) (q_a2 q_t6 : word),
      ms' = (MS (mkR (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 2 (bI2
        y2)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 2 (bI2 y1)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv 64
        (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A + i0)) q_a2 (Z_to_bv 64
        (Symbols.Asan.s_crc_braid_table + 4 * (256 * 2 + bI2 y4))) (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64
        2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) (Z_to_bv 64 (y4))
        (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2)) (Z_to_bv 64 (y1)) (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 1 (bI1 y2))))
        (Z_to_bv 64 (sxz (btab 0 (bI0 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y1))))
        (Z_to_bv 64 (sxz (btab 1 (bI1 y3)))) (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv
        64 (sxz (btab 0 (bI0 y1)))) q_t6) F (Z_to_bv 64 0x80d58) fc None mm3 (seg_rom asegs))
      /\ INVB mm3 (Z_to_bv 64 (sxz (btab 2 (bI2 y0)))).
    Lemma bseg4 : forall (mm : amem) (v32 : word) (p_ra p_t2 p_a3 p_a4 p_a7 p_t5 : word), INVB mm v32 ->
      evtF asegs RNG bseg4_post
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64 (cnt)) p_t2
          (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A
          + i0)) (Z_to_bv 64 (Symbols.Asan.s_crc_braid_table + 4 * (256 * 1 + bI1 y4))) p_a3 p_a4 (Z_to_bv 64
          2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) p_a7 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2))
          (Z_to_bv 64 (y1)) (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 1 (bI1 y2)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y4))))
          (Z_to_bv 64 (sxz (btab 1 (bI1 y0)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y3))))
          (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) p_t5 (Z_to_bv 64 (sxz (btab 0 (bI0 y0))))) F
          (Z_to_bv 64 0x80c80) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF ALO RI RISH RSTK
      v8 v16 v24 i0 ib cnt y0 y1 y2 y3 y4 RY0 RY1 RY2 RY3 RY4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0;
      @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @ALO;
      @RI; @RISH; @RSTK; @v8; @v16; @v24; @i0; @ib; @cnt; @y0; @y1; @y2; @y3; @y4; @RY0; @RY1; @RY2; @RY3; @RY4]).
      intros mm v32 p_ra p_t2 p_a3 p_a4 p_a7 p_t5 HINV.
      pose proof HINV as ([junk8 FR] & ST & MU & WM & MI & BY).
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.Asan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (btab_read mm 1 (bI1 y4) _ MI k1_range (bI1_range y4) (braid_wa 1 (bI1 y4))) as RDP. pose proof (bI1_range y4) as HRDP.
      zstep. zstep. zstep. zstep. zstep.
      btab_site 13 2 (bI2 y0) (braid_addr2 y0) k2_range (bI2_range y0) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80ca8.
      zstep. zstep. zstep. zstep. zstep.
      btab_site 12 2 (bI2 y1) (braid_addr2 y1) k2_range (bI2_range y1) MU WA MI TLB.
      z3. zstep. b_tabv. zstep. b_join 13 0x80cd4.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mn _) =>
        pose proof (btab_read mn 2 (bI2 y1) _ MI k2_range (bI2_range y1) (braid_wa 2 (bI2 y1))) as RDN end.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      btab_site 13 2 (bI2 y2) (braid_addr2 y2) k2_range (bI2_range y2) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80d04.
      zstep. zstep. zstep. zstep. zstep. zstep.
      btab_site 12 2 (bI2 y3) (braid_addr2 y3) k2_range (bI2_range y3) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80d30.
      zstep. zstep. zstep. zstep. zstep.
      btab_site 13 2 (bI2 y4) (braid_addr2 y4) k2_range (bI2_range y4) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80d58.
      apply evtF_done. unfold bseg4_post. eexists. do 2 eexists. split; [reflexivity|]. split; [eexists; exact FR|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact BY].
    Qed.
    Definition bseg5_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_a3 q_t6 : word),
      ms' = (MS (mkR (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 2 (bI2
        y2)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 2 (bI2 y1)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv 64
        (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A + i0)) (Z_to_bv 64 (Symbols.Asan.s_crc_braid_table
        + 4 * (256 * 3 + bI3 y4))) q_a3 (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64 2147450880) (Z_to_bv 64
        Symbols.Asan.s_crc_table) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y3)))) (Z_to_bv 64
        (sxz (btab 3 (bI3 y2)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y1)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y0)))) (Z_to_bv 64
        (sxz (btab 2 (bI2 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y2)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y4)))) (Z_to_bv 64
        (sxz (btab 1 (bI1 y0)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y3)))) (Z_to_bv 64
        Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) q_t6) F (Z_to_bv 64
        0x80e20) fc None mm (seg_rom asegs)).
    Lemma bseg5 : forall (mm : amem) (p_a2 p_t6 : word), INVB mm (Z_to_bv 64 (sxz (btab 2 (bI2 y0)))) ->
      evtF asegs RNG (bseg5_post mm)
        (MS (mkR (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 2 (bI2
          y2)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 2 (bI2 y1)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv
          64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A + i0)) p_a2 (Z_to_bv 64
          (Symbols.Asan.s_crc_braid_table + 4 * (256 * 2 + bI2 y4))) (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64
          2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) (Z_to_bv 64 (y4))
          (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2)) (Z_to_bv 64 (y1)) (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 1 (bI1 y2))))
          (Z_to_bv 64 (sxz (btab 0 (bI0 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y1))))
          (Z_to_bv 64 (sxz (btab 1 (bI1 y3)))) (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib))
          (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) p_t6) F (Z_to_bv 64 0x80d58) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 RI RISH v8 v16
      v24 i0 ib cnt y0 y1 y2 y3 y4 Hib RY0 RY1 RY2 RY3 RY4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1;
      @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @RI;
      @RISH; @v8; @v16; @v24; @i0; @ib; @cnt; @y0; @y1; @y2; @y3; @y4; @Hib; @RY0; @RY1; @RY2; @RY3; @RY4; @ALO]).
      intros mm p_a2 p_t6 HINV.
      pose proof HINV as ([junk8 FR] & ST & MU & WM & MI & BY).
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.Asan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (btab_read mm 2 (bI2 y4) _ MI k2_range (bI2_range y4) (braid_wa 2 (bI2 y4))) as RDP. pose proof (bI2_range y4) as HRDP.
      zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 12 3 (bI3 y0) (braid_addr3 y0) k3_range (bI3_range y0) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80d80.
      zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 13 3 (bI3 y1) (braid_addr3 y1) k3_range (bI3_range y1) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80da8.
      zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 12 3 (bI3 y2) (braid_addr3 y2) k3_range (bI3_range y2) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80dd0.
      zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 13 3 (bI3 y3) (braid_addr3 y3) k3_range (bI3_range y3) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 12 0x80df8.
      zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 12 3 (bI3 y4) (braid_addr3 y4) k3_range (bI3_range y4) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 13 0x80e20.
      b_done.
    Qed.
    Definition bseg6_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_t0 q_t2 q_s1 q_a2 q_a7 q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10 q_s11 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 (Z_to_bv 64 (cnt + -1)) q_t2 (Z_to_bv 64 (dLaneM y2)) q_s1
        (Z_to_bv 64 (A + ib + 20)) (Z_to_bv 64 (A + i0)) q_a2 (Z_to_bv 64 (dLaneM y1)) (Z_to_bv 64 (dLaneM y4)) (Z_to_bv
        64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) q_a7 q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10 q_s11
        (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib + 20)) (Z_to_bv 64 (dLaneM y3)) (Z_to_bv 64
        (dLaneM y0))) F (Z_to_bv 64 0x80e70) fc None mm (seg_rom asegs)).
    Lemma bseg6 : forall (mm : amem) (p_a3 p_t6 : word), INVB mm (Z_to_bv 64 (sxz (btab 2 (bI2 y0)))) ->
      evtF asegs RNG (bseg6_post mm)
        (MS (mkR (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 2 (bI2
          y2)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 2 (bI2 y1)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv
          64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (A + i0)) (Z_to_bv 64
          (Symbols.Asan.s_crc_braid_table + 4 * (256 * 3 + bI3 y4))) p_a3 (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv
          64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) (Z_to_bv 64 (sxz
          (btab 3 (bI3 y3)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y2)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y1)))) (Z_to_bv 64 (sxz
          (btab 3 (bI3 y0)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y2)))) (Z_to_bv 64 (sxz
          (btab 0 (bI0 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64 (sxz
          (btab 1 (bI1 y3)))) (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (sxz (btab 0
          (bI0 y1)))) p_t6) F (Z_to_bv 64 0x80e20) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO BUF RI RISH RSTK v8 v16 v24
      i0 ib cnt y0 y1 y2 y3 y4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7;
      @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @BUF; @RI; @RISH; @RSTK; @v8; @v16; @v24; @i0; @ib;
      @cnt; @y0; @y1; @y2; @y3; @y4; @ALO; @CKSH]).
      intros mm p_a3 p_t6 HINV.
      pose proof HINV as ([junk8 FR] & ST & MU & WM & MI & BY).
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.Asan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (btab_read mm 3 (bI3 y4) _ MI k3_range (bI3_range y4) (braid_wa 3 (bI3 y4))) as RDP. pose proof (bI3_range y4) as HRDP.
      pose proof (sxz_range (btab 0 (bI0 y0))) as SX00.
      pose proof (sxz_range (btab 0 (bI0 y1))) as SX01.
      pose proof (sxz_range (btab 0 (bI0 y2))) as SX02.
      pose proof (sxz_range (btab 0 (bI0 y3))) as SX03.
      pose proof (sxz_range (btab 0 (bI0 y4))) as SX04.
      pose proof (sxz_range (btab 1 (bI1 y0))) as SX10.
      pose proof (sxz_range (btab 1 (bI1 y1))) as SX11.
      pose proof (sxz_range (btab 1 (bI1 y2))) as SX12.
      pose proof (sxz_range (btab 1 (bI1 y3))) as SX13.
      pose proof (sxz_range (btab 1 (bI1 y4))) as SX14.
      pose proof (sxz_range (btab 2 (bI2 y0))) as SX20.
      pose proof (sxz_range (btab 2 (bI2 y1))) as SX21.
      pose proof (sxz_range (btab 2 (bI2 y2))) as SX22.
      pose proof (sxz_range (btab 2 (bI2 y3))) as SX23.
      pose proof (sxz_range (btab 2 (bI2 y4))) as SX24.
      pose proof (sxz_range (btab 3 (bI3 y0))) as SX30.
      pose proof (sxz_range (btab 3 (bI3 y1))) as SX31.
      pose proof (sxz_range (btab 3 (bI3 y2))) as SX32.
      pose proof (sxz_range (btab 3 (bI3 y3))) as SX33.
      pose proof (sxz_range (btab 3 (bI3 y4))) as SX34.
      zstep. zstep. zstep. zstep. zstep.
      zstep. b_tabv.
      zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep.
      zstep.
      rewrite <- (dLaneM_unfold y0).
      rewrite <- (dLaneM_unfold y1).
      rewrite <- (dLaneM_unfold y2).
      rewrite <- (dLaneM_unfold y3).
      rewrite <- (dLaneM_unfold y4).
      b_done.
    Qed.
  End B.
End P.
End CrcA_zbraid.
Module CrcA_zbloop.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C78.CrcAMirror C7_3.CrcAMirror C7_13.CrcA_zkit C7_13.CrcA_zbraid.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= crcz_acc_hint.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 144.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis CKSH : ck_sh m.
  Hypothesis BUF : ck_buf RNG m A bs.
  Hypothesis A1 : 1 <= A.
  Hypothesis ALO : A + Z.of_nat (length bs) <= lo.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation LEN := (Z.of_nat (length bs)).
  Section L.
    Variables (v8 v16 v24 : word) (i0 : Z).
    Hypothesis Hi0 : 0 <= i0 <= LEN.
    Notation INVB mm v32 := (crcz_invb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v8 v16 v24 v32 m mm).
    Definition biter_post (ib cnt x0 x1 x2 x3 x4 : Z) : machine_state -> Prop := fun ms' => exists (mm3 : amem) (w32 : word) (q_ra q_t0 q_t2 q_s1 q_a2 q_a7 q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10 q_s11 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 (Z_to_bv 64 (cnt + -1)) q_t2 (Z_to_bv 64 (dLaneM (dY0 (wdp
        bs (ib + 8)) x2))) q_s1 (Z_to_bv 64 (A + ib + 20)) (Z_to_bv 64 (A + i0)) q_a2 (Z_to_bv 64 (dLaneM (dY0 (wdp bs
        (ib + 4)) x1))) (Z_to_bv 64 (dLaneM (dY0 (wdp bs (ib + 16)) x4))) (Z_to_bv 64 2147450880) (Z_to_bv 64
        Symbols.Asan.s_crc_table) q_a7 q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10 q_s11 (Z_to_bv 64
        Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib + 20)) (Z_to_bv 64 (dLaneM (dY0 (wdp bs (ib + 12)) x3)))
        (Z_to_bv 64 (dLaneM (dY0 (wdp bs ib) x0)))) F (Z_to_bv 64 0x80e70) fc None mm3 (seg_rom asegs))
      /\ INVB mm3 w32.
    Lemma braid_iter : forall (mm : amem) (v32 : word) (ib cnt x0 x1 x2 x3 x4 : Z) (p_ra p_t0 p_t2 p_s1 p_a2 p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 : word),
      INVB mm v32 -> 0 <= ib -> ib + 20 <= LEN -> (A + ib) mod 4 = 0 -> 1 <= cnt < 2^64 ->
      0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
      evtF asegs RNG (biter_post ib cnt x0 x1 x2 x3 x4)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 (Z_to_bv 64 (cnt)) p_t2 (Z_to_bv 64 (x2)) p_s1 (Z_to_bv 64 (A
          + ib)) (Z_to_bv 64 (A + i0)) p_a2 (Z_to_bv 64 (x1)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) (Z_to_bv 64
          Symbols.Asan.s_crc_table) p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 (Z_to_bv 64
          Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (x3)) (Z_to_bv 64 (x0))) F (Z_to_bv 64
          0x80aa8) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH
      RSTK v8 v16 v24 i0. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
      @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @v8; @v16;
      @v24; @i0]).
      intros mm v32 ib cnt x0 x1 x2 x3 x4 p_ra p_t0 p_t2 p_s1 p_a2 p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 HINV Hib Hl Hal Rc R0 R1 R2 R3 R4.
      pose proof BUF as (_ & BF & _).
      pose proof (dY0_range (wdp bs ib) x0 R0) as DY0. pose proof (dY0_range (wdp bs (ib + 4)) x1 R1) as DY1.
      pose proof (dY0_range (wdp bs (ib + 8)) x2 R2) as DY2. pose proof (dY0_range (wdp bs (ib + 12)) x3 R3) as DY3.
      pose proof (dY0_range (wdp bs (ib + 16)) x4 R4) as DY4.
      eapply evtF_cut; [eapply (bseg1 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (i0 := i0); eassumption|].
      cbv beta. intros ms1 P1. unfold bseg1_post in P1. destruct_exs P1. subst ms1.
      eapply evtF_cut; [eapply (bseg2 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (i0 := i0); eassumption|].
      cbv beta. intros ms2 P2. unfold bseg2_post in P2. destruct_exs P2. subst ms2.
      eapply evtF_cut; [eapply (bseg3 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (i0 := i0); eassumption|].
      cbv beta. intros ms3 P3. unfold bseg3_post in P3. destruct_exs P3. subst ms3.
      eapply evtF_cut; [eapply (bseg4 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (i0 := i0); eassumption|].
      cbv beta. intros ms4 P4. unfold bseg4_post in P4. destruct_exs P4. destruct P4 as [-> HINV3].
      eapply evtF_cut; [eapply (bseg5 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (i0 := i0); eassumption|].
      cbv beta. intros ms5 P5. unfold bseg5_post in P5. destruct_exs P5. subst ms5.
      eapply evtF_cut; [eapply (bseg6 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (i0 := i0); eassumption|].
      cbv beta. intros ms6 P6. unfold bseg6_post in P6. destruct_exs P6. subst ms6.
      apply evtF_done. unfold biter_post. eexists. eexists. do 16 eexists. split; [reflexivity| exact HINV3].
    Qed.
    Definition bloop_post (c nb : Z) : machine_state -> Prop := fun ms' => exists (mm3 : amem) (w32 : word) (X0 X1 X2 X3 X4 : Z) (q_ra q_t0 q_t1 q_t2 q_s1 q_a0 q_a2 q_a7 q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10 q_s11 q_t4 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 q_t1 q_t2 (Z_to_bv 64 (X2)) q_s1 q_a0 (Z_to_bv 64 (A +
        i0)) q_a2 (Z_to_bv 64 (X1)) (Z_to_bv 64 (X4)) (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) q_a7
        q_s2 q_s3 q_s4 q_s5 q_s6 q_s7 q_s8 q_s9 q_s10 q_s11 (Z_to_bv 64 Symbols.Asan.s_crc_braid_table) q_t4 (Z_to_bv 64
        (X3)) (Z_to_bv 64 (X0))) F (Z_to_bv 64 0x8100c) fc None mm3 (seg_rom asegs))
      /\ INVB mm3 w32
      /\ (0 <= X0 < 2^64 /\ 0 <= X1 < 2^64 /\ 0 <= X2 < 2^64 /\ 0 <= X3 < 2^64 /\ 0 <= X4 < 2^64)
      /\ [X0 mod 2^32; X1 mod 2^32; X2 mod 2^32; X3 mod 2^32; X4 mod 2^32]
           = braid_state [c; 0; 0; 0; 0] (Z.to_nat nb) (skipn (Z.to_nat i0) bs).
    Lemma braid_loop : forall (k : nat) (c nb : Z) (mm : amem) (v32 : word) (t ib cnt x0 x1 x2 x3 x4 : Z) (p_ra p_t0 p_t2 p_s1 p_a2 p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 : word),
      INVB mm v32 -> ib = i0 + 20 * t -> cnt = nb - t -> Z.of_nat (S k) = nb - t -> 0 <= t -> i0 + 20 * nb + 20 <= LEN -> (A + i0) mod 4 = 0 ->
      0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
      [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
        = braid_state [c; 0; 0; 0; 0] (Z.to_nat t) (skipn (Z.to_nat i0) bs) ->
      evtF asegs RNG (bloop_post c nb)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 (Z_to_bv 64 (cnt)) p_t2 (Z_to_bv 64 (x2)) p_s1 (Z_to_bv 64 (A
          + ib)) (Z_to_bv 64 (A + i0)) p_a2 (Z_to_bv 64 (x1)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) (Z_to_bv 64
          Symbols.Asan.s_crc_table) p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 (Z_to_bv 64
          Symbols.Asan.s_crc_braid_table) (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (x3)) (Z_to_bv 64 (x0))) F (Z_to_bv 64
          0x80aa8) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH
      RSTK v8 v16 v24 i0 Hi0. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7;
      @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @v8; @v16;
      @v24; @i0; @Hi0]).
      induction k as [|k IH]; intros c nb mm v32 t ib cnt x0 x1 x2 x3 x4 p_ra p_t0 p_t2 p_s1 p_a2 p_a7 p_s2 p_s3 p_s4 p_s5 p_s6 p_s7 p_s8 p_s9 p_s10 p_s11 HINV Eib Ecnt Hk Ht Hl Hal R0 R1 R2 R3 R4 EL; subst ib cnt;
        pose proof BUF as (_ & BF & _); pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
        pose proof (braid_lanes_step c bs i0 t x0 x1 x2 x3 x4 BF ltac:(lia) Ht ltac:(lia) EL) as EL';
        (eapply evtF_cut; [eapply (braid_iter mm v32 (i0 + 20 * t) (nb - t) x0 x1 x2 x3 x4); first [eassumption | lia | (Z.div_mod_to_equations; lia)]|]);
        cbv beta; intros ms1 P1; unfold biter_post in P1; destruct_exs P1; destruct P1 as [-> HINV3];
        zstep; if_cases K; zify_cond K.
      - exfalso. lia.
      - zstep. apply evtF_done. unfold bloop_post. eexists. eexists.
        eexists (dLaneM (dY0 (wdp bs (i0 + 20 * t)) x0)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 4)) x1)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 8)) x2)),
                (dLaneM (dY0 (wdp bs (i0 + 20 * t + 12)) x3)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 16)) x4)).
        do 19 eexists. split; [reflexivity|]. split; [exact HINV3|].
        split; [repeat split; apply dLaneM_range|].
        replace nb with (t + 1) by lia. exact EL'.
      - setreg 10 (Z_to_bv 64 (A + (i0 + 20 * (t + 1)))) ltac:(f_equal; lia).
        setreg 29 (Z_to_bv 64 (A + (i0 + 20 * (t + 1)))) ltac:(f_equal; lia).
        setreg 6 (Z_to_bv 64 (nb - (t + 1))) ltac:(f_equal; lia).
        eapply (IH c nb _ _ (t + 1) (i0 + 20 * (t + 1)) (nb - (t + 1))); first [exact HINV3 | exact EL' | apply dLaneM_range | reflexivity | lia].
      - exfalso. lia.
    Qed.
  End L.
End P.
End CrcA_zbloop.
Module CrcA_zkit2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C78.CrcAMirror C7_3.CrcAMirror C7_13.CrcA_zkit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition crcz_last_stmt (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z) : Prop :=
  forall (m1 : amem) (iL x0 x1 x2 x3 x4 n1 blks res : Z)
      (x1r x5 x6 x9 x10 x12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 : word),
    crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (bv_unsigned sp) lo A bs m m1 ->
    0 <= iL -> iL + 20 <= Z.of_nat (length bs) -> (A + iL) mod 4 = 0 ->
    0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
    0 <= n1 < 2^64 -> 0 <= blks < 2^64 -> n1 - 20 * blks = Z.of_nat (length bs) - (iL + 20) ->
    res = Z.lxor (crc_bytes (braid_last [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
                                        (firstn 20 (skipn (Z.to_nat iL) bs)))
                            (skipn (Z.to_nat (iL + 20)) bs)) M32 ->
    evtF asegs RNG (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m)
      (MS (mkR x1r (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp x5 x6 (Z_to_bv 64 n1) (Z_to_bv 64 x2) x9 x10 (Z_to_bv 64 (A + iL)) x12 (Z_to_bv 64 x1) (Z_to_bv 64 x4)
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 (Z_to_bv 64 blks) x29 (Z_to_bv 64 x3) (Z_to_bv 64 x0))
          F (Z_to_bv 64 0x81054) fc None m1 (seg_rom asegs)).
Lemma beqz_sval_false : forall b : byte,
  bv_eqb (Z_to_bv 64 (sval b)) (Z_to_bv 64 0) = false -> sval b <> 0.
Proof. intros b H E. rewrite E in H. cbn in H. discriminate. Qed.
Ltac ck_fast_z U JOIN CK :=
  ck_join U JOIN;
  [ let K := fresh "K" in
    if_cases K;
    [ ck_done U
    | apply beqz_sval_false in K; ck_slow_steps;
      lazymatch goal with
      | |- evtF _ _ _ (MS _ _ (if bv_lts (Z_to_bv 64 (Z.land ?a 7 + 3)) (Z_to_bv 64 (sval ?b)) then _ else _) _ _ _ _) =>
          first [ rewrite (ck_slow4 a b CK K) | rewrite (ck_slow4' a b CK K) ]; ck_done U
      | |- evtF _ _ _ (MS _ _ (if bv_lts (Z_to_bv 64 (Z.land ?a 7)) (Z_to_bv 64 (sval ?b)) then _ else _) _ _ _ _) =>
          rewrite (ck_slow1 a b CK K); ck_done U
      end ]
  | ].
Lemma mulhu20_form : forall n, (n * 14757395258967641293) ≫ 64 = n * 14757395258967641293 / 18446744073709551616.
Proof. intros n. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma mulhu20_range : forall n, 0 <= n < 2^64 -> 0 <= n * 14757395258967641293 / 18446744073709551616 < 2 ^ 64.
Proof. intros n H. apply (div20_ranges n H). Qed.
Lemma div20_form : forall n, 0 <= n < 2^64 -> (n * 14757395258967641293 / 18446744073709551616) ≫ 4 = n / 20.
Proof. intros n H. apply (div20_magic n H). Qed.
Lemma braid_from_lanes : forall c bs i blks X0 X1 X2 X3 X4,
  0 <= i -> blks = (Z.of_nat (length bs) - i) / 20 -> 1 <= blks -> i + 20 * blks <= Z.of_nat (length bs) ->
  [X0 mod 2^32; X1 mod 2^32; X2 mod 2^32; X3 mod 2^32; X4 mod 2^32]
    = braid_state [c; 0; 0; 0; 0] (Z.to_nat (blks - 1)) (skipn (Z.to_nat i) bs) ->
  braid_from c (skipn (Z.to_nat i) bs)
  = (braid_last [X0 mod 2^32; X1 mod 2^32; X2 mod 2^32; X3 mod 2^32; X4 mod 2^32]
                (firstn 20 (skipn (Z.to_nat (i + 20 * (blks - 1))) bs)),
     skipn (Z.to_nat (i + 20 * (blks - 1) + 20)) bs).
Proof.
  intros c bs i blks X0 X1 X2 X3 X4 Hi Hb H1 Hl E. unfold braid_from.
  assert (ZL : Zlen (skipn (Z.to_nat i) bs) = Z.of_nat (length bs) - i) by (unfold Zlen; rewrite length_skipn; lia).
  rewrite ZL, <- Hb, <- E. unfold block. rewrite !skipn_skipn.
  replace (20 * Z.to_nat (blks - 1) + Z.to_nat i)%nat with (Z.to_nat (i + 20 * (blks - 1))) by lia.
  replace (Z.to_nat (20 * blks) + Z.to_nat i)%nat with (Z.to_nat (i + 20 * (blks - 1) + 20)) by lia.
  reflexivity.
Qed.
Lemma crc_pre_form : forall c, Z.lxor c 18446744073709551615 mod 4294967296 = crc_pre c.
Proof.
  intros c. unfold crc_pre, M32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  change 4294967296 with (2^32). apply Z.bits_inj'. intros n Hn.
  destruct (Z.ltb_spec n 32) as [L|L].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lxor_spec, Z.lnot_spec by lia.
    change 18446744073709551615 with (Z.ones 64). rewrite Z.ones_spec_low by lia. apply xorb_true_r.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma crc_pre_range32 : forall c, 0 <= crc_pre c < 2^32.
Proof. intros c. apply crc_pre_range. Qed.
Lemma land3_mod : forall x, Z.land x 3 = x mod 4.
Proof. intros x. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
End CrcA_zkit2.
Module CrcA_zentry.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C78.CrcAMirror C7_3.CrcAMirror C7_13.CrcA_zkit C7_13.CrcA_zkit2
  C7_13.CrcA_zbloop.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= crcz_acc_hint.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 144.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis CKSH : ck_sh m.
  Hypothesis BUF : ck_buf RNG m A bs.
  Hypothesis A1 : 1 <= A.
  Hypothesis ALO : A + Z.of_nat (length bs) <= lo.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis TAIL : crcz_tail_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs.
  Hypothesis LAST : crcz_last_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs.
  Notation SP := (bv_unsigned sp).
  Notation LEN := (Z.of_nat (length bs)).
  Notation INV m1 := (crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs m m1).
  Notation POST res := (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m).
  Lemma crcz_blk : forall (m1 : amem) (i c res : Z)
      (x1 x5 x6 x8 x9 x10 x12 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    INV m1 -> 0 <= i -> (A + i) mod 4 = 0 -> 20 <= LEN - i -> 0 <= c < 2^32 ->
    res = (let r := braid_from c (skipn (Z.to_nat i) bs) in Z.lxor (crc_bytes (fst r) (snd r)) M32) ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 (Z_to_bv 64 (LEN - i)) x8 x9 x10 (Z_to_bv 64 (A + i)) x12 x13 x14
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 x28 x29 x30 (Z_to_bv 64 c))
          F (Z_to_bv 64 0x80a54) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK
    LAST. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
    @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @LAST]).
    intros m1 i c res x1 x5 x6 x8 x9 x10 x12 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
           HINV Hi Hal Hn Hc HR.
    pose proof HINV as ([junk40 FR] & ST & MU & WM & MI & BY).
    pose proof BUF as (BY0 & BF & UNP & RB & RSH).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
    pose_zr_lits. pose proof (zb_length bs) as ZBL.
    remember (LEN - i) as n1 eqn:En.
    assert (Rn : 0 <= n1 < 2 ^ 64) by lia.
    pose proof (mulhu20_range n1 Rn) as RQ. pose proof (div20_form n1 Rn) as DQ.
    remember (n1 * 14757395258967641293 / 18446744073709551616) as Q eqn:EQ.
    remember (n1 / 20) as blks eqn:Eb.
    assert (RB20 : 0 <= blks < 2 ^ 64) by (rewrite Eb; Z.div_mod_to_equations; lia).
    assert (B1 : 1 <= blks) by (rewrite Eb; Z.div_mod_to_equations; lia).
    assert (BL : i + 20 * blks <= LEN) by (rewrite Eb; Z.div_mod_to_equations; lia).
    assert (Ebl : blks = (LEN - i) / 20) by (rewrite Eb, En; reflexivity).
    zstep. zstep. zstep. zstep.
    zstep. rewrite mulhu20_form, <- EQ.
    zstep. rewrite DQ.
    zstep. zstep. if_cases K; zify_cond K.
    -
      assert (BK : blks = 1) by (rewrite ?Z.mod_small in K by lia; lia).
      zstep. zstep. zstep. zstep.
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + i) 4 UNP MU WA ALO KLO
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
      assert (AR : 0 <= A + i < 2 ^ 64) by lia.
      zstep. zstep. zstep. rewrite sxb_sval. zstep. ck_fast 12 0x81054 CK.
      eapply (LAST m1 i c 0 0 0 0 n1 blks res); try eassumption; try lia.
      rewrite HR. cbv zeta.
      rewrite (braid_from_lanes c bs i blks c 0 0 0 0 Hi Ebl B1 BL).
      + cbn [fst snd]. rewrite BK. replace (i + 20 * (1 - 1)) with i by lia. reflexivity.
      + rewrite BK. cbn [Z.sub Z.to_nat Z.pos_sub Z.add Z.opp]. rewrite braid_state_0, (Z.mod_small c), !Z.mod_0_l by lia. reflexivity.
    -
      assert (BK : 2 <= blks) by (rewrite ?Z.mod_small in K by lia; lia).
      assert (RM : 0 <= blks * 20 < 2 ^ 64) by lia.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : rw_cells asegs mx (SP + -144) (CB 8 ?j :: C8 ?a :: C8 ?b :: C8 ?c0 :: CB 8 ?j2 :: ?rest) |- _ =>
          apply (rw_cells_CB8_C8 mx (SP + -144) [CB 8 j; C8 a; C8 b; C8 c0] j2 rest) in H; cbn [app] in H
        end end.
      setreg 6 (Z_to_bv 64 (blks - 1)) ltac:(f_equal; lia).
      eapply evtF_cut.
      { eapply (braid_loop RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK)
          with (i0 := i) (k := Z.to_nat (blks - 2)) (c := c) (nb := blks - 1) (t := 0) (ib := i) (cnt := blks - 1) (x0 := c) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0);
          try lia.
        - split; [eexists; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
        - cbn [Z.to_nat]. rewrite braid_state_0, (Z.mod_small c), !Z.mod_0_l by lia. reflexivity. }
      cbv beta. intros ms3 P3. unfold bloop_post in P3. destruct_exs P3.
      destruct P3 as (-> & HINV3 & (RX0 & RX1 & RX2 & RX3 & RX4) & EL).
      pose proof HINV3 as ([j8 FR3] & ST3 & MU3 & WM3 & MI3 & BY3).
      zstep. zstep. zstep.
      setreg 11 (Z_to_bv 64 (A + (i + 20 * (blks - 1)))) ltac:(f_equal; lia).
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        destruct (unpoisoned_check_mu _ lo m mx A (A + LEN) (A + (i + 20 * (blks - 1))) 4 UNP MU3 WA ALO KLO
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR) end.
      assert (AR : 0 <= A + (i + 20 * (blks - 1)) < 2 ^ 64) by lia.
      zstep. zstep. zstep. rewrite sxb_sval. zstep. ck_fast_z 12 0x81054 CK.
      eapply (LAST _ (i + 20 * (blks - 1)) _ _ _ _ _ n1 blks res); try eassumption; try lia.
      all: first [ (eapply crcz_invb_inv; exact HINV3)
                 | (rewrite HR; cbv zeta; rewrite (braid_from_lanes c bs i blks _ _ _ _ _ Hi Ebl B1 BL EL); reflexivity)
                 | (Z.div_mod_to_equations; lia) ].
  Qed.
  Lemma crcz_align : forall (k : nat) (m1 : amem) (i c res : Z)
      (x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    INV m1 -> 0 <= i -> Z.of_nat (S k) = 4 - (A + i) mod 4 -> (A + i) mod 4 <> 0 ->
    i + (4 - (A + i) mod 4) + 20 <= LEN -> 0 <= c < 2^32 ->
    res = crcz_from A c bs i ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (A + i)) (Z_to_bv 64 (LEN - i)) x13 (Z_to_bv 64 1)
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 x28 x29 x30 (Z_to_bv 64 c))
          F (Z_to_bv 64 0x809c8) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK
    LAST. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
    @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @LAST]).
    induction k as [|k IH];
      intros m1 i c res x1 x5 x6 x7 x8 x9 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 HINV Hi Hk Hna Hl Hc HR;
      pose proof HINV as (FRc & ST & MU & WM & MI & BY);
      pose proof BUF as (BY0 & BF & UNP & RB & RSH);
      pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia);
      pose proof (ctab_shrng RNG RISH) as RSHT; unfold ACRCTAB in RSHT;
      pose_zr_lits;
      pose proof (bz_range bs i BF) as BR;
      assert (TL : Symbols.Asan.s_crc_table + 4 * 256 <= lo) by lia;
      rewrite (crcz_from_step A c bs i ltac:(lia) ltac:(lia) Hna) in HR; change (bzp bs i) with (bz bs i) in HR;
      pose proof (crc_byte_range c (bz bs i) Hc) as CBR;
      assert (AR : 0 <= A + i < 2 ^ 64) by lia;
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + i) 1 UNP MU WA ALO KLO
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
      zstep; zstep; zstep; rewrite sxb_sval; zstep; ck_fast 17 0x809d8 CK;
      pose proof (ck_buf_read m1 A bs i _ BY ltac:(lia) eq_refl) as RDB;
      zstep; cbv beta; rewrite (bz_val bs i BF);
      zstep; zstep; zstep; zstep;
      set (idx := Z.land (Z.lxor (bz bs i) c) 255);
      pose proof (land255_range (Z.lxor (bz bs i) c)) as Hidx; fold idx in Hidx;
      pose proof (ctab_range idx) as CR; pose proof (ctab_addr_range idx Hidx) as TR;
      setreg 13 (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * idx))
        ltac:(f_equal; subst idx; rewrite <- crc_idx_form by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2^2) with 4; ring);
      destruct (tab_check_mu _ lo m m1 Symbols.Asan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA TL KLO eq_refl
        Hidx) as (b2 & RD2 & CK2 & SR2);
      pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT;
      zstep; zstep; zstep; rewrite sxb_sval; zstep; ck_fast 5 0x809fc CK2;
      zstep; rewrite (zx32_lit (ctab idx) CR);
      zstep; zstep; zstep;
      change (Z.lxor (c ≫ 8) (ctab idx)) with (crc_byte c (bz bs i));
      zstep; zstep; (if_cases KE; zify_cond KE; [exfalso; rewrite ?Z.mod_small in KE by lia; lia|]);
      zstep; zstep; zstep; zstep; rewrite land3_mod; if_cases KA; zify_cond KA;
      try (exfalso; clear - KA Hk; lia).
    -
      zstep.
      setreg 11 (Z_to_bv 64 (A + (i + 1))) ltac:(f_equal; lia).
      setreg 7 (Z_to_bv 64 (LEN - (i + 1))) ltac:(f_equal; lia).
      eapply (crcz_blk m1 (i + 1) (crc_byte c (bz bs i)) res); try eassumption; try lia.
      all: first [ (rewrite HR; apply crcz_from_aligned; replace (A + (i + 1)) with (A + i + 1) by lia; exact KA)
                 | (clear - KA Hk Hl Hna; lia) ].
    -
      setreg 10 (Z_to_bv 64 (A + (i + 1))) ltac:(f_equal; lia).
      setreg 12 (Z_to_bv 64 (LEN - (i + 1))) ltac:(f_equal; lia).
      eapply (IH m1 (i + 1) (crc_byte c (bz bs i)) res); try eassumption; try lia.
      all: clear - KA Hk Hl Hna; lia.
  Qed.
  Lemma crcz_main : forall (c : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    mem_inv asegs m -> stk asegs m lo SP -> rt_got m -> rt_shbase m -> 0 <= c < 2^64 ->
    evtF asegs RNG (POST (crc32_z_model A c bs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 A) (Z_to_bv 64 LEN) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Asan.s_crc32_z) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK
    TAIL LAST. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10;
    @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @TAIL; @LAST]).
    intros c t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MI ST GOT SHB Hc.
    pose proof BUF as (BY & BF & UNP & RB & RSH).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    pose proof (munch_refl [(SP - 144, SP)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (RL : 0 <= LEN < 2 ^ 64) by lia. assert (RA : 0 <= A < 2 ^ 64) by lia.
    carve_frame 144%nat ST.
    do 14 zstep.
    zstep. if_cases K0; zify_cond K0. { exfalso. rewrite ?Z.mod_small in K0 by lia. lia. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (HINV : INV mx) by (split; [eexists; eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; eassumption)
    end.
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite crc_pre_form.
    pose proof (crc_pre_range32 c) as CPR.
    zstep. zstep. zstep. zstep. if_cases K; zify_cond K.
    -
      setreg 11 (Z_to_bv 64 (A + 0)) ltac:(f_equal; lia).
      setreg 12 (Z_to_bv 64 (LEN - 0)) ltac:(f_equal; lia).
      eapply (TAIL _ 0 (crc_pre c)); [exact HINV | lia | exact CPR |].
      rewrite crc32_z_model_mid, crc_mid_short by (unfold Zlen; lia). reflexivity.
    - pose proof (crcz_from_0 A c bs ltac:(unfold Zlen; lia)) as E0.
      zstep. rewrite land3_mod. zstep. if_cases KA; zify_cond KA.
      +
        rewrite ?Z.mod_small in KA by lia.
        zstep.
        setreg 11 (Z_to_bv 64 (A + 0)) ltac:(f_equal; lia).
        setreg 7 (Z_to_bv 64 (LEN - 0)) ltac:(f_equal; lia).
        eapply (crcz_blk _ 0 (crc_pre c)); [exact HINV | lia | rewrite Z.add_0_r; exact KA | lia | exact CPR |].
        rewrite E0. apply crcz_from_aligned. rewrite Z.add_0_r. exact KA.
      + rewrite ?Z.mod_small in KA by lia.
        zstep. zstep.
        setreg 10 (Z_to_bv 64 (A + 0)) ltac:(f_equal; lia).
        setreg 12 (Z_to_bv 64 (LEN - 0)) ltac:(f_equal; lia).
        eapply (crcz_align (Z.to_nat (4 - A mod 4 - 1)) _ 0 (crc_pre c)); [exact HINV | lia | | | | exact CPR | exact E0];
          rewrite ?Z.add_0_r; clear - KA K; lia.
  Qed.
End P.
End CrcA_zentry.
Module CrcA_zlast.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C78.CrcAMirror C7_3.CrcAMirror C7_13.CrcA_zkit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= crcz_acc_hint.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 144.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis CKSH : ck_sh m.
  Hypothesis BUF : ck_buf RNG m A bs.
  Hypothesis A1 : 1 <= A.
  Hypothesis ALO : A + Z.of_nat (length bs) <= lo.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis TAIL : crcz_tail_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs.
  Notation SP := (bv_unsigned sp).
  Notation LEN := (Z.of_nat (length bs)).
  Notation INV m1 := (crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs m m1).
  Notation POST res := (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m).
  Ltac ctabY_site MU WA MI TL :=
    let w := getreg 10 in
    lazymatch w with
    | Z_to_bv 64 (Symbols.Asan.s_crc_table + Z.land ?y 255 ≪ 2) =>
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        setreg 10 (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * Z.land y 255)) ltac:(f_equal; apply ctab_addr_form);
        let idx := fresh "idx" in let Hidx := fresh "Hidx" in let SX := fresh "SX" in let CR := fresh "CR" in
        set (idx := Z.land y 255);
        pose proof (land255_range y) as Hidx; fold idx in Hidx;
        pose proof (sxz_range (ctab idx)) as SX; pose proof (ctab_range64 idx) as CR;
        let TR := fresh "TR" in pose proof (ctab_addr_range idx Hidx) as TR;
        let b2 := fresh "b" in let RD2 := fresh "RD" in let CK2 := fresh "CK" in let SR2 := fresh "SR" in let RDT := fresh "RDT" in
        destruct (tab_check_mu _ lo m m1 Symbols.Asan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA TL KLO eq_refl
          Hidx) as (b2 & RD2 & CK2 & SR2);
        pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT
      end
    | _ => fail "ctabY_site: a0 holds" w
    end.
  Ltac tabY_ck U OK :=
    zstep; zstep; zstep; rewrite sxb_sval; zstep;
    lazymatch goal with CK : sval _ = 0 \/ _ |- _ => ck_fast U OK CK; clear CK end.
  Ltac word_ck a U OK UNP MU WA WK :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) a 4 UNP MU WA ALO KLO
                  (proj1 WK) (proj1 (proj2 WK)) (proj1 (proj2 (proj2 WK))) (proj2 (proj2 (proj2 WK)))) as (b & RD & CK & SR)
    end;
    zstep; zstep; zstep; zstep; rewrite sxb_sval;
    zstep;
    lazymatch goal with |- context [sx32 (Z_to_bv 64 (ctab ?ix))] => rewrite (sx32_sxz (ctab ix) (ctab_range64 ix)) end;
    zstep; ck_fast U OK CK; clear RD CK SR.
  Ltac absorb1 Y' :=
    lazymatch goal with
    | |- context [Z.lxor ((?y mod 4294967296) ≫ 8) (sxz (ctab ?ix))] =>
        subst ix; rewrite <- (dY1_unfold y);
        let R := fresh "R" Y' in let M := fresh "M" Y' in
        pose proof (dY1_range y) as R; pose proof (dY1_mod32 y) as M;
        let E := fresh "E" in remember (dY1 y) as Y' eqn:E; clear E
    end.
  Ltac round1 U OK Y' MU WA MI TL :=
    zstep; zstep; zstep; ctabY_site MU WA MI TL; tabY_ck U OK;
    zstep;
    lazymatch goal with |- context [sx32 (Z_to_bv 64 (ctab ?ix))] => rewrite (sx32_sxz (ctab ix) (ctab_range64 ix)) end;
    zstep; rewrite srliw8_form;
    zstep; absorb1 Y'.
  Ltac absorbN Y' :=
    lazymatch goal with
    | |- context [Z.lxor (Z.lxor (sxz (ctab ?ix)) ?x) (Z.lxor (sxz ?w) ((?y mod 4294967296) ≫ 8))] =>
        subst ix; rewrite <- (dYn_unfold y x w);
        let R := fresh "R" Y' in let M := fresh "M" Y' in
        pose proof (dYn_range y x w ltac:(assumption)) as R; pose proof (dYn_mod32 y x w ltac:(assumption)) as M;
        let E := fresh "E" in remember (dYn y x w) as Y' eqn:E; clear E
    end.
  Ltac roundN U1 OK1 a w U2 OK2 Y' UNP MU WA MI TL WK RW :=
    zstep; zstep; zstep; ctabY_site MU WA MI TL; tabY_ck U1 OK1;
    word_ck a U2 OK2 UNP MU WA WK;
    zstep; rewrite (sx32_sxz w RW);
    zstep; rewrite srliw8_form;
    zstep; zstep; zstep; absorbN Y'.
  Section D.
    Variables (m1 : amem) (iL x0 x1 x2 x3 x4 n1 blks : Z)
              (x1r x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 : word).
    Hypothesis HINV : INV m1.
    Hypothesis Hi : 0 <= iL.
    Hypothesis Hl : iL + 20 <= LEN.
    Hypothesis Hal : (A + iL) mod 4 = 0.
    Hypothesis R0 : 0 <= x0 < 2^64.
    Hypothesis R1 : 0 <= x1 < 2^64.
    Hypothesis R2 : 0 <= x2 < 2^64.
    Hypothesis R3 : 0 <= x3 < 2^64.
    Hypothesis R4 : 0 <= x4 < 2^64.
    Hypothesis Rn : 0 <= n1 < 2^64.
    Hypothesis Rb : 0 <= blks < 2^64.
    Notation DST pc x5 x6 x10 x12 x13 x14 x17 :=
      (MS (mkR x1r (Z_to_bv 64 (SP + -144)) gp tp x5 x6 (Z_to_bv 64 n1) (Z_to_bv 64 x2) x9 x10 (Z_to_bv 64 (A + iL)) x12 x13 x14
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 (Z_to_bv 64 blks) x29 (Z_to_bv 64 x3) (Z_to_bv 64 x0))
          F (Z_to_bv 64 pc) fc None m1 (seg_rom asegs)).
    Definition dword_post (pc : Z) (x14 : word) (E : Z) : machine_state -> Prop :=
      fun ms' => exists (Y' : Z) (x5 x6 x10 x13 x17 : word),
        ms' = DST pc x5 x6 x10 (Z_to_bv 64 Y') x13 x14 x17 /\ 0 <= Y' < 2^64 /\ Y' mod 2^32 = E.
    Lemma d_wk : forall off, off = 4 \/ off = 8 \/ off = 12 \/ off = 16 ->
      A <= A + iL + off /\ A + iL + off + 4 <= A + LEN /\ 1 <= 4 /\ (A + iL + off) mod 8 + 4 <= 8.
    Proof using A bs A1 iL Hi Hl Hal. ltac2:(PinC.pin_clear [@A; @bs; @A1; @iL; @Hi; @Hl; @Hal; @m1; @lo; @m; @CKSH;
      @KLO; @ALO; @HINV; @BUF; @sp; @RNG; @RISH]). intros off H. repeat split; try lia; Z.div_mod_to_equations; lia.
      Qed.
    Lemma d_rw : forall off, 0 <= off <= 16 ->
      ov_read_bytes asegs m1 (Z_to_bv 64 (A + iL + off)) 4 = Some (le4 (Z_to_bv 64 (wdp bs (iL + off)))).
    Proof using RNG ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs BUF A1 m1 iL HINV Hi Hl. ltac2:(PinC.pin_clear
      [@RNG; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @lo; @A; @bs; @BUF; @A1; @m1;
      @iL; @HINV; @Hi; @Hl; @CKSH; @KLO; @ALO; @RISH]).
      intros off H. destruct HINV as (_ & _ & _ & _ & _ & BY). destruct BUF as (_ & BF & _).
      apply (ck_buf_read4 m1 A bs (iL + off) _ BY BF); [lia | lia | unfold wa; f_equal; lia].
    Qed.
    Lemma d_ar : forall off, 0 <= off <= 20 -> 0 <= A + iL + off < 2 ^ 64.
    Proof using ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs LOS KLO A1 ALO m1 iL HINV Hi Hl.
      ltac2:(PinC.pin_clear [@ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @lo; @A; @bs;
      @LOS; @KLO; @A1; @ALO; @m1; @iL; @HINV; @Hi; @Hl; @CKSH; @BUF; @RNG; @RISH]). intros off H. destruct HINV as (_ &
      ST & _). destruct ST as (L0 & _). pose proof KLO as K. unfold KHIGH in K. pose_sp_range sp. lia. Qed.
    Lemma d_tl : Symbols.Asan.s_crc_table + 4 * 256 <= lo.
    Proof using lo A bs KLO iL. ltac2:(PinC.pin_clear [@lo; @A; @bs; @KLO; @iL; @m1; @m; @CKSH; @ALO; @HINV; @BUF; @sp;
      @RNG; @RISH]). pose proof KLO as K. unfold KHIGH in K. lia. Qed.
    Ltac d_setup :=
      pose proof HINV as (FRc & ST & MU & WM & MI & BY);
      pose proof BUF as (BY0 & BF & UNP & RB & RSH);
      pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia);
      pose proof (ctab_shrng RNG RISH) as RSHT; unfold ACRCTAB in RSHT;
      pose proof d_tl as TL; pose_zr_lits.
    Ltac d_close Y' :=
      apply evtF_done; unfold dword_post; exists Y'; do 5 eexists;
      split; [reflexivity|]; split; [assumption|].
    Lemma dword0 : forall (x5 x6 x10 x12 x17 : word),
      evtF asegs RNG (dword_post 0x8111c (Z_to_bv 64 x4)
                        (Z.lxor (Z.lxor (x1 mod 2^32) (wdp bs (iL + 4))) (crc_word (Z.lxor (x0 mod 2^32) (wdp bs iL)))))
           (DST 0x81054 x5 x6 x10 x12 (Z_to_bv 64 x1) (Z_to_bv 64 x4) x17).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x0 x1 x2 x3 x4 n1 blks x1r x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 HINV Hi Hl Hal R0 R1.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
      @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x0; @x1; @x2; @x3; @x4; @n1;
      @blks; @x1r; @x9; @x18; @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x29; @HINV; @Hi; @Hl; @Hal; @R0;
      @R1]).
      intros x5 x6 x10 x12 x17. d_setup.
      set (w0 := wdp bs iL). set (w1 := wdp bs (iL + 4)).
      pose proof (wdp_range bs iL BF) as W0R. fold w0 in W0R. pose proof (sxz_range w0) as SW0.
      pose proof (wdp_range bs (iL + 4) BF) as W1R. fold w1 in W1R. pose proof (sxz_range w1) as SW1.
      pose proof (wdp_range64 bs iL BF) as W0R64. fold w0 in W0R64.
      pose proof (wdp_range64 bs (iL + 4) BF) as W1R64. fold w1 in W1R64.
      pose proof (d_rw 0 ltac:(lia)) as RW0. rewrite !Z.add_0_r in RW0. fold w0 in RW0.
      pose proof (d_rw 4 ltac:(lia)) as RW1. fold w1 in RW1.
      pose proof (d_wk 4 ltac:(lia)) as WK. pose proof (d_ar 4 ltac:(lia)) as AR.
      zstep. rewrite (sx32_sxz w0 W0R64).
      zstep.
      rewrite <- (dY0_unfold w0 x0).
      pose proof (dY0_range w0 x0 R0) as RY00. pose proof (dY0_mod32 w0 x0 W0R) as MY00.
      remember (dY0 w0 x0) as Y00 eqn:EY; clear EY.
      round1 5 0x81078 Y01 MU WA MI TL.
      round1 5 0x810a0 Y02 MU WA MI TL.
      round1 5 0x810c8 Y03 MU WA MI TL.
      roundN 5 0x810f0 (A + iL + 4) w1 6 0x81108 Y10 UNP MU WA MI TL WK W1R64.
      d_close Y10.
      rewrite MY10, MY03, MY02, MY01, MY00. reflexivity.
    Qed.
    Ltac dword_tac off OK1 OK2 OK3 OK4 OK5 BF UNP MU WA MI TL :=
      let w := fresh "w" in let WR := fresh "WR" in let SW := fresh "SW" in let WR64 := fresh "WR64" in
      let RW := fresh "RW" in let WK := fresh "WK" in
      let Ya := fresh "Ya" in let Yb := fresh "Yb" in let Yc := fresh "Yc" in let Yd := fresh "Yd" in
      set (w := wdp bs (iL + off));
      pose proof (wdp_range bs (iL + off) BF) as WR; fold w in WR; pose proof (sxz_range w) as SW;
      pose proof (wdp_range64 bs (iL + off) BF) as WR64; fold w in WR64;
      pose proof (d_rw off ltac:(lia)) as RW; fold w in RW;
      pose proof (d_wk off ltac:(lia)) as WK; let AR := fresh "AR" in pose proof (d_ar off ltac:(lia)) as AR;
      round1 17 OK1 Ya MU WA MI TL;
      round1 17 OK2 Yb MU WA MI TL;
      round1 17 OK3 Yc MU WA MI TL;
      roundN 17 OK4 (A + iL + off) w 5 OK5 Yd UNP MU WA MI TL WK WR64;
      d_close Yd;
      repeat match goal with M : ?y mod 2^32 = _ |- context [?y mod 2^32] => rewrite M end;
      reflexivity.
    Lemma dword1 : forall (Y : Z) (x5 x6 x10 x13 x17 : word), 0 <= Y < 2^64 ->
      evtF asegs RNG (dword_post 0x811dc (Z_to_bv 64 x4)
                        (Z.lxor (Z.lxor (x2 mod 2^32) (wdp bs (iL + 8))) (crc_word (Y mod 2^32))))
           (DST 0x8111c x5 x6 x10 (Z_to_bv 64 Y) x13 (Z_to_bv 64 x4) x17).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x0 x2 x3 x4 n1 blks x1r x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 HINV Hi Hl Hal R2. ltac2:(PinC.pin_clear
      [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A;
      @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x0; @x2; @x3; @x4; @n1; @blks; @x1r; @x9; @x18;
      @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x29; @HINV; @Hi; @Hl; @Hal; @R2]).
      intros Y x5 x6 x10 x13 x17 RY. d_setup.
      dword_tac 8 0x81138 0x81160 0x81188 0x811b0 0x811c8 BF UNP MU WA MI TL.
    Qed.
    Lemma dword2 : forall (Y : Z) (x5 x6 x10 x13 x17 : word), 0 <= Y < 2^64 ->
      evtF asegs RNG (dword_post 0x8129c (Z_to_bv 64 x4)
                        (Z.lxor (Z.lxor (x3 mod 2^32) (wdp bs (iL + 12))) (crc_word (Y mod 2^32))))
           (DST 0x811dc x5 x6 x10 (Z_to_bv 64 Y) x13 (Z_to_bv 64 x4) x17).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x0 x2 x3 x4 n1 blks x1r x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 HINV Hi Hl Hal R3. ltac2:(PinC.pin_clear
      [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A;
      @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x0; @x2; @x3; @x4; @n1; @blks; @x1r; @x9; @x18;
      @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x29; @HINV; @Hi; @Hl; @Hal; @R3]).
      intros Y x5 x6 x10 x13 x17 RY. d_setup.
      dword_tac 12 0x811f8 0x81220 0x81248 0x81270 0x81288 BF UNP MU WA MI TL.
    Qed.
    Lemma dword3 : forall (Y : Z) (x5 x6 x10 x13 x17 : word), 0 <= Y < 2^64 ->
      evtF asegs RNG (dword_post 0x8135c (Z_to_bv 64 x4)
                        (Z.lxor (Z.lxor (x4 mod 2^32) (wdp bs (iL + 16))) (crc_word (Y mod 2^32))))
           (DST 0x8129c x5 x6 x10 (Z_to_bv 64 Y) x13 (Z_to_bv 64 x4) x17).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x0 x2 x3 x4 n1 blks x1r x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 HINV Hi Hl Hal R4. ltac2:(PinC.pin_clear
      [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A;
      @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x0; @x2; @x3; @x4; @n1; @blks; @x1r; @x9; @x18;
      @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x29; @HINV; @Hi; @Hl; @Hal; @R4]).
      intros Y x5 x6 x10 x13 x17 RY. d_setup.
      dword_tac 16 0x812b8 0x812e0 0x81308 0x81330 0x81348 BF UNP MU WA MI TL.
    Qed.
    Lemma dword4 : forall (Y res : Z) (x5 x6 x10 x13 x14 x17 : word), 0 <= Y < 2^64 ->
      n1 - 20 * blks = LEN - (iL + 20) ->
      res = Z.lxor (crc_bytes (crc_word (Y mod 2^32)) (skipn (Z.to_nat (iL + 20)) bs)) M32 ->
      evtF asegs RNG (POST res) (DST 0x8135c x5 x6 x10 (Z_to_bv 64 Y) x13 x14 x17).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 RI RISH TAIL m1
      iL x0 x2 x3 n1 blks x1r x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 HINV Hi Hl Rb. ltac2:(PinC.pin_clear [@RNG;
      @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS;
      @KLO; @CKSH; @BUF; @A1; @RI; @RISH; @TAIL; @m1; @iL; @x0; @x2; @x3; @n1; @blks; @x1r; @x9; @x18; @x19; @x20; @x21;
      @x22; @x23; @x24; @x25; @x26; @x27; @x29; @HINV; @Hi; @Hl; @Rb; @ALO]).
      intros Y res x5 x6 x10 x13 x14 x17 RY Hn HR. d_setup.
      round1 14 0x81378 Y1 MU WA MI TL.
      round1 14 0x813a0 Y2 MU WA MI TL.
      round1 14 0x813c8 Y3 MU WA MI TL.
      zstep; zstep; zstep. ctabY_site MU WA MI TL. tabY_ck 14 0x813f0.
      zstep. zstep.
      lazymatch goal with |- context [zx32 (Z_to_bv 64 (ctab ?ix))] => rewrite (zx32_lit (ctab ix) (ctab_range ix)) end.
      zstep. rewrite srliw8_form.
      zstep. zstep. zstep. zstep.
      setreg 12 (Z_to_bv 64 (LEN - (iL + 20))) ltac:(apply (d_len n1 blks _ Hn)).
      setreg 11 (Z_to_bv 64 (A + (iL + 20))) ltac:(f_equal; apply Z.add_assoc).
      lazymatch goal with |- context [Z.lxor ((?y mod 4294967296) ≫ 8) (ctab ?ix)] =>
        subst ix; rewrite <- (dYf_unfold y) end.
      eapply (TAIL m1 (iL + 20) (dYf Y3) res); [exact HINV| lia | | ].
      - rewrite dYf_eq. apply crc_word1_range32. apply Z.mod_pos_bound. lia.
      - rewrite HR, dYf_eq. unfold crc_word. rewrite MY3, MY2, MY1. reflexivity.
    Qed.
    Lemma crcz_last_body : forall (res : Z) (x5 x6 x10 x12 x17 : word),
      n1 - 20 * blks = LEN - (iL + 20) ->
      res = Z.lxor (crc_bytes (braid_last [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
                                          (firstn 20 (skipn (Z.to_nat iL) bs)))
                              (skipn (Z.to_nat (iL + 20)) bs)) M32 ->
      evtF asegs RNG (POST res) (DST 0x81054 x5 x6 x10 x12 (Z_to_bv 64 x1) (Z_to_bv 64 x4) x17).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH
      TAIL m1 iL x0 x1 x2 x3 x4 n1 blks x1r x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 HINV Hi Hl Hal R0 R1 R2 R3 R4
      Rb. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
      @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @TAIL; @m1; @iL; @x0; @x1; @x2; @x3;
      @x4; @n1; @blks; @x1r; @x9; @x18; @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x29; @HINV; @Hi; @Hl;
      @Hal; @R0; @R1; @R2; @R3; @R4; @Rb]).
      intros res x5 x6 x10 x12 x17 Hn HR.
      rewrite (braid_last_5 _ _ _ _ _ _ _ _ _ _ _ (block20_words bs iL Hi Hl)) in HR.
      eapply evtF_cut; [apply dword0|]. cbv beta. intros ms' (Y1 & y5 & y6 & y10 & y13 & y17 & -> & RY1 & MY1).
      eapply evtF_cut; [apply (dword1 Y1); exact RY1|]. cbv beta. intros ms' (Y2 & z5 & z6 & z10 & z13 & z17 & -> & RY2 & MY2).
      eapply evtF_cut; [apply (dword2 Y2); exact RY2|]. cbv beta. intros ms' (Y3 & u5 & u6 & u10 & u13 & u17 & -> & RY3 & MY3).
      eapply evtF_cut; [apply (dword3 Y3); exact RY3|]. cbv beta. intros ms' (Y4 & v5 & v6 & v10 & v13 & v17 & -> & RY4 & MY4).
      apply (dword4 Y4 res); [exact RY4| exact Hn|].
      rewrite HR, MY4, MY3, MY2, MY1. reflexivity.
    Qed.
  End D.
  Lemma crcz_last : forall (m1 : amem) (iL x0 x1 x2 x3 x4 n1 blks res : Z)
      (x1r x5 x6 x9 x10 x12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 : word),
    INV m1 -> 0 <= iL -> iL + 20 <= LEN -> (A + iL) mod 4 = 0 ->
    0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
    0 <= n1 < 2^64 -> 0 <= blks < 2^64 -> n1 - 20 * blks = LEN - (iL + 20) ->
    res = Z.lxor (crc_bytes (braid_last [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
                                        (firstn 20 (skipn (Z.to_nat iL) bs)))
                            (skipn (Z.to_nat (iL + 20)) bs)) M32 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1r (Z_to_bv 64 (SP + -144)) gp tp x5 x6 (Z_to_bv 64 n1) (Z_to_bv 64 x2) x9 x10 (Z_to_bv 64 (A + iL)) x12 (Z_to_bv 64 x1) (Z_to_bv 64 x4)
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 (Z_to_bv 64 blks) x29 (Z_to_bv 64 x3) (Z_to_bv 64 x0))
          F (Z_to_bv 64 0x81054) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH TAIL.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @TAIL; @m1; @iL; @x0; @x1; @x2; @x3; @x4;
    @n1; @blks; @x1r; @x9; @x18; @x19; @x20; @x21; @x22; @x23; @x24; @x25; @x26; @x27; @x29; @HINV; @Hi; @Hl; @Hal; @R0;
    @R1; @R2; @R3; @R4; @Rn; @Rb]).
    intros m1 iL x0 x1 x2 x3 x4 n1 blks res x1r x5 x6 x9 x10 x12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29
           HINV Hi Hl Hal R0 R1 R2 R3 R4 Rn Rb Hn HR.
    apply crcz_last_body; assumption.
  Qed.
End P.
End CrcA_zlast.
Module CrcA_ztail.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel.
Import AsanChecksumImageAndStatements.CkAImg.
Import AsanChecksumImageAndStatements.CkATables.
Import C7_3.CkATables.
Import AsanChecksumImageAndStatements.CkAShadow.
Import C7_3.CkAShadow.
Import AsanChecksumImageAndStatements.CkAIface.
Import C78.CrcATac C7_13.CkAKit C78.CrcAGlue C7_13.CrcA_zkit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= crcz_acc_hint.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C7_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 144.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis CKSH : ck_sh m.
  Hypothesis BUF : ck_buf RNG m A bs.
  Hypothesis A1 : 1 <= A.
  Hypothesis ALO : A + Z.of_nat (length bs) <= lo.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation LEN := (Z.of_nat (length bs)).
  Notation INV m1 := (crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs m m1).
  Notation POST res := (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m).
  Lemma crcz_ret : forall (m1 : amem) (res : Z)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 res) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 0x817bc) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS RSTK. ltac2:(PinC.pin_clear
    [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs;
    @LOS; @RSTK]).
    intros m1 res x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           ([junk40 FR] & ST & MU & WM & MI & BY).
    pose_sp_range sp.
    do 15 zstep.
    release_frame FR ST (bv_unsigned sp). finish.
  Qed.
  Lemma crcz_epi : forall (m1 : amem) (c res : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    INV m1 -> 0 <= c < 2^32 -> res = Z.lxor c M32 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 (Z_to_bv 64 c))
          F (Z_to_bv 64 0x817b0) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS RSTK. ltac2:(PinC.pin_clear
    [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs;
    @LOS; @RSTK]).
    intros m1 c res x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
           HINV Hc HR.
    zstep. zstep. zstep.
    setreg 10 (Z_to_bv 64 res) ltac:(rewrite HR; reflexivity).
    apply crcz_ret. exact HINV.
  Qed.
  Lemma crcz_bytes_loop : forall (k : nat) (m1 : amem) (i c res : Z)
      (x1 x5 x6 x7 x8 x9 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    INV m1 -> Z.of_nat (S k) = LEN - i -> 0 <= i -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat i) bs)) M32 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (A + i)) (Z_to_bv 64 (LEN - i)) x13 x14
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 x28 x29 x30 (Z_to_bv 64 c))
          F (Z_to_bv 64 0x8173c) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    induction k as [|k IH];
      intros m1 i c res x1 x5 x6 x7 x8 x9 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 HINV Hk Hi Hc HR;
      pose proof HINV as (FRc & ST & MU & WM & MI & BY);
      pose proof BUF as (BY0 & BF & UNP & RB & RSH);
      pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia);
      pose proof (bz_range bs i BF) as BR;
      set (idx := Z.land (Z.lxor (bz bs i) c) 255);
      pose proof (land255_range (Z.lxor (bz bs i) c)) as Hidx; fold idx in Hidx;
      pose proof (ctab_range idx) as CR;
      pose proof (ctab_shrng RNG RISH) as RSHT; unfold ACRCTAB in RSHT;
      rewrite (bz_skipn bs i) in HR by lia; rewrite crc_bytes_cons in HR;
      pose proof (crc_byte_range c (bz bs i) Hc) as CBR;
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + i) 1 UNP MU WA
                  ltac:(lia) KLO ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
      zstep; zstep; zstep; rewrite sxb_sval; zstep;
      ck_branch 14 0x8174c CK;
      pose proof (ck_buf_read m1 A bs i _ BY ltac:(lia) eq_refl) as RDB;
      zstep; cbv beta; rewrite (bz_val bs i BF);
      zstep; zstep; zstep; zstep;
      setreg 13 (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * idx))
        ltac:(f_equal; subst idx; rewrite <- crc_idx_form by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2^2) with 4; lia);
      destruct (tab_check_mu _ lo m m1 Symbols.Asan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA
                  ltac:(lia) KLO ltac:(reflexivity) Hidx) as (b2 & RD2 & CK2 & SR2);
      pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.Asan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT;
      zstep; zstep; zstep; rewrite sxb_sval; zstep;
      ck_branch 17 0x81770 CK2;
      zstep; rewrite (zx32_lit (ctab idx)) by lia;
      zstep; zstep; zstep; zstep; zstep; zstep;
      change (Z.lxor (c ≫ 8) (ctab idx)) with (crc_byte c (bz bs i));
      if_cases KE; zify_cond KE.
    - exfalso. rewrite ?Z.mod_small in KE by lia. lia.
    - zstep. eapply crcz_epi; [exact HINV| exact CBR|].
      rewrite HR. replace (skipn (Z.to_nat (i + 1)) bs) with (@nil Z) by (symmetry; apply skipn_all2; lia). reflexivity.
    - replace (LEN - i + -1) with (LEN - (i + 1)) by lia. replace (A + i + 1) with (A + (i + 1)) by lia.
      eapply IH; [exact HINV| lia | lia | exact CBR | exact HR].
    - exfalso. rewrite ?Z.mod_small in KE by lia. lia.
  Qed.
  Lemma crcz_bytes : forall (m1 : amem) (i c res : Z)
      (x1 x5 x6 x7 x8 x9 x10 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : word),
    INV m1 -> 0 <= i <= LEN -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat i) bs)) M32 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (LEN - i)) x13 x14
               (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.Asan.s_crc_table) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 x28 x29 x30 (Z_to_bv 64 c))
          F (Z_to_bv 64 0x81734) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    intros m1 i c res x1 x5 x6 x7 x8 x9 x10 x13 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 HINV Hi Hc HR.
    pose proof HINV as (FRc & ST & MU & WM & MI & BY). pose proof BUF as (BY0 & BF & UNP & RB & RSH).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    zstep. if_cases K; zify_cond K.
    - rewrite ?Z.mod_small in K by lia.
      eapply crcz_epi; [exact HINV| exact Hc|].
      rewrite HR. replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; lia). reflexivity.
    - rewrite ?Z.mod_small in K by lia. zstep.
      eapply (crcz_bytes_loop (Z.to_nat (LEN - i - 1))); [exact HINV| lia | lia | exact Hc | exact HR].
  Qed.
End P.
End CrcA_ztail.
