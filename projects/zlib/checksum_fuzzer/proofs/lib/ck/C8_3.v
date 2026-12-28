(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_printf_core_common.v (release
   lines 73-98, 100-101, 105-127, 129-161, 164-165, 167-173, 175-193, 195-239, 241-252, 254-283, 285-286, 288-297,
   301-334, 337-346, 348-349, 351-365, 375-427, 429-449, 451-456, 458-466, 468-479, 540-542, 544, 546, 548-568, 570-574,
   576-586, 588-589, 591-594, 596-602, 632-635, 648-659, 661-681, 683-712, 714-721, 723-747, 749-756, 758-765, 771-772,
   780-797, 814-833, 835-860, 923-964, 966-1003, 1005-1011, 1013-1050, 1052-1085, 1087-1093, 1131-1144, 1146-1164,
   1166-1183, 1185-1202, 1204-1221, 1223-1240, 1242-1261, 1263-1277, 1279-1298, 1301-1314, 1316-1333, 1335-1361,
   1363-1366, 1368-1392, 1394-1396, 1398-1411, 1439-1449, 1451-1461, 1463-1473, 1475-1485, 1487-1497, 1499-1510,
   1512-1538, 1540-1565, 1567-1587, 1589-1614, 1616-1640, 1642-1670, 1672-1694, 1696-1715, 1717-1742, 1744-1777,
   1779-1805, 1807-1813, 1815-1827, 1829-1841, 1843-1860), F_stdio_exit.v (release lines 24-25, 54-171), F_module_dtor.v
   (release lines 22), ADriver_iface.v (release lines 120-135, 138-150, 152-164), AD_kit.v (release lines 24-25, 27-33,
   35-49, 57-64, 67-71, 73-78, 80-88, 90-94, 96-104, 107-108, 114-124, 126-135, 149-153, 164-168, 170-173, 180-199,
   202-204, 206-214, 216-221; addresses written as Symbols names), AD_ctx.v (release lines 27-29, 33, 40, 42-43, 45-80,
   82-89, 91-97, 99-111, 113-119, 121-128, 130-141, 153-159, 161-162, 164-165, 175-195, 197-245, 247-252, 255-261,
   263-277, 279-284, 286-314, 316-326, 328-341, 344-364, 366-371, 373-396, 398-415, 417-431; addresses written as
   Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/: CkBTables.v
   (release lines 19-21, 23-27, 32-44, 46-52, 56-60, 62-81, 83-87, 96-101, 103-117, 119-124, 134-141, 143-144, 146-147),
   CkBShadow.v (release lines 20-23, 25, 31-36, 41-45, 47-49, 51-59, 62-63, 65-69, 76-77, 79-87, 89-101, 109-111,
   115-122, 124-135, 137-140, 144-154, 158-159, 162-165, 174-177, 179-189, 191-204, 206, 208-215, 217-223, 225-229,
   236-240, 249-254; addresses written as Symbols names);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AHarness_closed.v (release lines
   22-23, 25-73); projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/: AdlB_wrap.v
   (release lines 20-28, 30-37), CrcBGlue.v (release lines 12-19, 21-24), CrcBMirror.v (release lines 12-15, 17-21,
   23-28, 30-40), CrcB_comb.v (release lines 19-45, 47-61, 79-80, 82-83, 93-97, 100-103, 106-377; addresses written as
   Symbols names), CrcB_cop.v (release lines 152-162, with a new proof at 153-162: exact of the walk in zshared/P7.v),
   CrcB_gen.v (release lines 20-47, 49-50, 78-82, 85-86, 88-269; addresses written as Symbols names);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AKit2.v (release lines 17-21),
   F_adrain.v (release lines 25-37, 39-113; 1 name not in the release), F_aenqueue.v (release lines 24-25, 28-44,
   46-161, 163-174, 176-224; 1 name not in the release), F_aenqueueR.v (release lines 24-25, 28-39, 41-91, 93-109,
   111-221; 1 name not in the release; addresses written as Symbols names), F_afree_s.v (release lines 19-46; addresses
   written as Symbols names); in the 20 modules made from release files, these sentences that the release texts do not
   have: 64 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis
   selection of ZArithSel (a Require of ZArithSel in 18 of the 20 modules); 6 Local redefinitions that set lia,
   zify_internal_to_euclidean_division_equations and zify_pre_hook to bodies that the standard library gives them; 63
   Local redefinitions that set the tactic hooks is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store,
   mem_after_store_opt, step_core, transport_after_call, transport_chunks, zs_idioms, zs_idioms_in, zs_wrap and
   zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 23
   other Local redefinitions, of acc_facts, solve_load, transport_chunks, zify_pre_extra and zstep, each with the body
   that a release file gives that tactic (19 of them with names in the body written with a longer module path in front,
   for example BND_ok as C8_2.I_fwrite.BND_ok); Proof using lines on 175 lemmas, 170 of them followed by
   ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section variables that its list does not
   name, but not one that the goal depends on, nor a section Let whose hypotheses all stay; in 1 sentence besides the
   Local redefinitions, names written with a longer module path in front (F_pop_arg.pop_arg_lo as
   C8_2.F_pop_arg.pop_arg_lo and F_pop_arg.pop_arg_hi as C8_2.F_pop_arg.pop_arg_hi); in those modules, besides the
   Requires of ZArithSel, 242 Require, Import and Export sentences that the release texts do not have (69 Import
   sentences of modules of the merged ck/ files (for example Import C8_2.Stdio_kit C8_2.Stdio_kitI); 76 release
   sentences with some of their names only; 77 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 1 release sentence (whole, or with only
   some of its names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW;
   4 Requires of lib/Symbols.v; 15 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_module_dtor)),
   in place of 122 of theirs; in the 20 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Section
   CANSEC, Context and End CANSEC lines): 16 new or changed proofs, in the modules AD_ctx, AdlB_wrap, CrcB_cop,
   F_adrain, F_aenqueue, F_aenqueueR and F_afree_s; 6 new or changed lemma statements, in the modules F_adrain,
   F_aenqueue, F_aenqueueR and F_afree_s; 6 other new or changed sentences, in the modules F_adrain, F_aenqueue and
   F_aenqueueR; besides the cited lines, the modules with cited lines copy word for word these lines of the same release
   files (each release line counted once): 85 lines of Require and Import sentences; 126 lines of Section, Variable,
   Variables, Hypothesis, Context and End sentences; 1 line of Let definitions; 18 lines of Unset sentences; 22 lines of
   Open Scope sentences; 345 lines of Ltac definitions, Ltac redefinitions and Tactic Notations; and 5 lines of
   Notations; outside the cited lines, the modules with cited lines hold 14 release lines whose only change is white
   space (line breaks or indentation), 2 whose only change, apart from white space, is that numbers are written as
   Symbols names, and 76 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (76 lines of Require
   sentences). *)
(* Modified by Theorem Labs, 2026-12: its redefinitions of C8_3.F_module_dtor.hstep (in the module
   F_module_dtor) and addr_diff (in the module AKit2) made Local; names for the bodies it gives them; 37 Local
   redefinitions of tactics from Stdlib's Zify, PreOmega and Lia and from asan_agrees_alloc_forced_only's
   Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v and from asan_ubsan_agrees_alloc_forced_only's
   BothW/F_module_dtor.v and from this file, so its proofs run the same tactic bodies as before; 15 of them
   are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   4 comments are reworded. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C8_2.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Strnlen_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Printf_zfacts.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module F_printf_core_common.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes
  MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF C8_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndOutput.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Printf_zfacts.
Import BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Ltac dlia := first [lia | match goal with |- ?g => idtac "LIA FAILED:"; idtac g; fail 1 end].
Ltac zl := unfold zlength in *; cbn [length] in *; lia.
Ltac hyp_cells :=
  lazymatch goal with |- rw_cells _ ?m ?A ?cs =>
    match goal with H : rw_cells _ m A ?cs' |- _ =>
      replace cs with cs' by (repeat (reflexivity || lazymatch goal with |- @eq Z _ _ => fail | _ => f_equal end); lia); exact H end
  end.
Tactic Notation "callw" tactic3(tac) :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) => eapply evtF_cut; [ tac | post_call segs m ]
  end.
Ltac fix_stk := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
  match goal with H : stk _ m _ _ |- _ => let n := fresh "ST" in rename H into n end end.
Tactic Notation "callx" tactic3(tac) := callw tac; try fix_stk.
Ltac fixK K := try (rewrite ?swrap32_small in K by lia); try (rewrite ?signed_of_Z in K by lia); try (rewrite ?Z.add_0_r in K).
Ltac brf K := if_cases K; zify_cond K; fixK K.
Ltac br K := brf K; try (exfalso; lia).
Ltac fixr := try (rewrite !swrap32_small by lia); try (rewrite !Z.add_0_r).
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Ltac ienter := ienterF.
Ltac ileave := ileaveF.
Section CANSEC2.
Context {rc : runConstT}.
Lemma zb_length : forall l, length (zb l) = length l.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. apply length_map. Qed.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. apply map_app. Qed.
Lemma nth_error_zb : forall l i c, nth_error l i = Some c -> nth_error (zb l) i = Some (Z_to_bv 8 c).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros l i c
  H. unfold zb. rewrite nth_error_map, H. reflexivity. Qed.
Lemma znth_nth_error : forall l i, (0 <= i < zlength l)%Z -> nth_error l (Z.to_nat i) = Some (znth l i).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l i Hi. unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  destruct (nth_error l (Z.to_nat i)) as [c|] eqn:E.
  - rewrite (nth_error_nth _ _ _ E). reflexivity.
  - apply nth_error_None in E. unfold zlength in Hi. lia.
Qed.
Lemma zbytes_read : forall m A l i a,
  bytes_at bsegs m A (zb l) -> (0 <= i < zlength l)%Z -> a = wa (A + i) ->
  ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 (znth l i)].
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros m A l i a HB Hi ->.
  eapply (u8ro_read bsegs m A (zb l) i); [exact HB | | lia | reflexivity].
  apply nth_error_zb. apply znth_nth_error. exact Hi.
Qed.
Lemma Forall_znth : forall (P : Z -> Prop) l i, Forall P l -> (0 <= i < zlength l)%Z -> P (znth l i).
Proof using . ltac2:(PinC.pin_clear [@HF; @ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros P l i HF Hi. apply (proj1 (Forall_forall P l) HF). unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  apply nth_In. unfold zlength in Hi. lia.
Qed.
Lemma land_lxor_distr : forall a b m, Z.land (Z.lxor a b) m = Z.lxor (Z.land a m) (Z.land b m).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. apply
  Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.lxor_spec, !Z.land_spec. destruct (Z.testbit a n), (Z.testbit b n),
  (Z.testbit m n); reflexivity. Qed.
Section Sfx.
  Variable fmt : list Z.
  Definition sfx (k : Z) : list Z := skipn (Z.to_nat k) fmt.
  Lemma sfx_cons : forall k, (0 <= k < zlength fmt)%Z -> sfx k = znth fmt k :: sfx (k + 1).
  Proof using fmt. ltac2:(PinC.pin_clear [@fmt; @ra; @A; @LO; @GLO; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    intros k Hk. unfold sfx. rewrite Z2Nat.inj_add, Nat.add_1_r by lia.
    pose proof (znth_nth_error fmt k Hk) as E.
    destruct (nth_error_split fmt (Z.to_nat k) _ E) as (pre & post & Efmt & Hlen).
    rewrite Efmt at 1 2. rewrite skipn_app, skipn_all2, Hlen, Nat.sub_diag by lia. cbn [skipn app].
    rewrite <- Efmt. f_equal. rewrite Efmt at 1. change (pre ++ znth fmt k :: post) with (pre ++ ([znth fmt k] ++ post)).
    rewrite app_assoc, skipn_app, skipn_all2 by (rewrite length_app; cbn; lia). rewrite length_app. cbn [length].
    replace (S (Z.to_nat k) - (length pre + 1))%nat with 0%nat by lia. reflexivity.
  Qed.
  Lemma sfx_nil : forall k, (zlength fmt <= k)%Z -> sfx k = [].
  Proof using fmt. ltac2:(PinC.pin_clear [@fmt; @ra; @A; @LO; @GLO; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros k
    Hk. unfold sfx. apply skipn_all2. unfold zlength in Hk. lia. Qed.
  Lemma sfx_skipn : forall n k, (0 <= k)%Z -> skipn n (sfx k) = sfx (k + Z.of_nat n).
  Proof using fmt. ltac2:(PinC.pin_clear [@fmt; @ra; @A; @LO; @GLO; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros n
    k Hk. unfold sfx. rewrite skipn_skipn. f_equal. lia. Qed.
  Lemma sfx_length : forall k, (0 <= k <= zlength fmt)%Z -> zlength (sfx k) = (zlength fmt - k)%Z.
  Proof using fmt. ltac2:(PinC.pin_clear [@fmt; @ra; @A; @LO; @GLO; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros k
    Hk. unfold sfx, zlength in *. rewrite length_skipn. lia. Qed.
  Lemma sfx_cons_inv : forall k c s, (0 <= k)%Z -> sfx k = c :: s -> (k < zlength fmt)%Z /\ c = znth fmt k /\ s = sfx (k + 1).
  Proof using fmt. ltac2:(PinC.pin_clear [@fmt; @ra; @A; @LO; @GLO; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    intros k c s Hk E. destruct (Z.lt_ge_cases k (zlength fmt)) as [Hlt|Hge].
    - rewrite sfx_cons in E by lia. injection E as <- <-. split; [exact Hlt| split; reflexivity].
    - rewrite sfx_nil in E by lia. discriminate.
  Qed.
  Lemma lit_run_firstn : forall s, lit_run s = firstn (length (lit_run s)) s.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). induction s
    as [|c s IH]; cbn; [reflexivity|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; [reflexivity|]. f_equal. exact IH. Qed.
  Lemma lit_run_length : forall s, (length (lit_run s) <= length s)%nat.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). induction s
    as [|c s IH]; cbn; [lia|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; lia. Qed.
  Lemma lit_run_in : forall s j c, nth_error (lit_run s) j = Some c -> c <> 0%Z /\ c <> 37%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    induction s as [|c s IH]; intros j c' H; cbn in H. { destruct j; discriminate. }
    destruct (Z.eqb_spec c 0); [destruct j; discriminate|]. destruct (Z.eqb_spec c 37); [destruct j; discriminate|]. cbn in H.
    destruct j as [|j]; cbn in H. { injection H as <-. lia. } eapply IH. exact H.
  Qed.
  Lemma lit_run_stop : forall s c s', skipn (length (lit_run s)) s = c :: s' -> c = 0%Z \/ c = 37%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    induction s as [|c s IH]; intros c' s' H; cbn in H; [discriminate|].
    destruct (Z.eqb_spec c 0); [cbn in H; injection H as <- _; lia|]. destruct (Z.eqb_spec c 37); [cbn in H; injection H as <- _; lia|].
    cbn in H. eapply IH. exact H.
  Qed.
  Lemma lit_run_sfx : forall i, (0 <= i)%Z -> let n := zlength (lit_run (sfx i)) in
    (i + n <= Z.max i (zlength fmt))%Z /\ skipn (length (lit_run (sfx i))) (sfx i) = sfx (i + n)
    /\ (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z
    /\ lit_run (sfx i) = firstn (Z.to_nat n) (sfx i).
  Proof using fmt. ltac2:(PinC.pin_clear [@fmt; @ra; @A; @LO; @GLO; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    intros i Hi. cbv zeta. pose proof (lit_run_length (sfx i)) as L. unfold zlength.
    split. { unfold sfx in L |- *. rewrite length_skipn in L. lia. }
    split. { rewrite sfx_skipn by lia. reflexivity. }
    split.
    - intros j Hj.
      assert (E : nth_error (lit_run (sfx i)) (Z.to_nat j) = Some (znth fmt (i + j))).
      { rewrite lit_run_firstn. rewrite nth_error_firstn. destruct (Nat.ltb_spec0 (Z.to_nat j) (length (lit_run (sfx i)))); [|lia].
        unfold sfx. rewrite nth_error_skipn. replace (Z.to_nat i + Z.to_nat j)%nat with (Z.to_nat (i + j)) by lia.
        apply znth_nth_error. unfold sfx in *. rewrite length_skipn in L. unfold zlength. lia. }
      exact (lit_run_in _ _ _ E).
    - rewrite Nat2Z.id. apply lit_run_firstn.
  Qed.
End Sfx.
Lemma land_M64_id : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709551615 = x.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros x Hx.
  change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma landM64_zero : forall p, (-2^63 <= p < 2^63)%Z -> (Z.land p 18446744073709551615 = 0 <-> p = 0)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros p Hp. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
  split; intros H; [|subst p; reflexivity]. Z.div_mod_to_equations. nia.
Qed.
Lemma if_false_Z : forall a b : Z, (if false then a else b) = b. Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO;
  @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma if_true_Z : forall a b : Z, (if true then a else b) = a. Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO;
  @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma div10_magic : forall x, (0 <= x < 2^64)%Z ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64) 3 = (x / 10)%Z.
Proof using . ltac2:(PinC.pin_clear [@q; @ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @AP]).
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. change (2^64 * 2^3)%Z with (2^67)%Z.
  pose proof (Z.div_mod x 10 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 10 ltac:(lia)) as R.
  pose proof (Z.div_pos x 10 ltac:(lia) ltac:(lia)) as Q0. pose proof (Z.div_lt_upper_bound x 10 (2^64) ltac:(lia) ltac:(lia)) as Q1.
  set (q := (x / 10)%Z) in *. set (s := (x mod 10)%Z) in *. clearbody q s. subst x.
  symmetry. apply (Z.div_unique_pos _ _ _ (2 * q + s * 14757395258967641293)%Z).
  - change (2^67)%Z with 147573952589676412928%Z. change (2^64)%Z with 18446744073709551616%Z in Q1. lia.
  - change (2^67)%Z with 147573952589676412928%Z. lia.
Qed.
Lemma lor48_digit : forall d, (0 <= d < 10)%Z -> Z.lor d 48 = (48 + d)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros d Hd.
  assert (H : (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%Z) by lia.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; reflexivity.
Qed.
Lemma le1_small : forall v, (0 <= v < 256)%Z -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros v Hv.
  unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity. Qed.
Lemma digits_aux_S : forall f b d y acc,
  digits_aux (S f) b d y acc = if y =? 0 then acc else digits_aux f b d (y / b) (d (y mod b) :: acc).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma digits_aux_acc : forall f b d y acc, digits_aux f b d y acc = digits_aux f b d y [] ++ acc.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  induction f as [|f IH]; intros b d y acc; [reflexivity|]. rewrite !digits_aux_S.
  destruct (y =? 0)%Z; [reflexivity|]. rewrite (IH _ _ _ (d (y mod b)%Z :: acc)), (IH _ _ _ [d (y mod b)%Z]). rewrite <- app_assoc. reflexivity.
Qed.
Lemma digits_aux_fuel : forall b f d y acc, (1 < b)%Z -> (0 <= y < b ^ Z.of_nat f)%Z ->
  digits_aux f b d y acc = digits_aux (S f) b d y acc.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros b. induction f as [|f IH]; intros d y acc Hb Hy.
  - rewrite digits_aux_S. rewrite Z.pow_0_r in Hy. replace y with 0%Z by lia. reflexivity.
  - rewrite !digits_aux_S. destruct (Z.eqb_spec y 0); [reflexivity|].
    apply IH; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm. lia.
Qed.
Lemma dec_digits_0 : dec_digits 0 = [].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma dec_digits_small : forall x, (1 <= x <= 9)%Z -> dec_digits x = [48 + x]%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros x Hx. unfold dec_digits. change 20%nat with (S (S 18)). rewrite !digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite Z.div_small by lia. cbn [Z.eqb]. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma dec_digits_step : forall x, (10 <= x < 2^64)%Z -> dec_digits x = dec_digits (x / 10) ++ [48 + x mod 10]%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros x Hx. unfold dec_digits at 1. change 20%nat with (S 19). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold dec_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  apply Z.lt_trans with (2^64)%Z; [lia|]. vm_compute. reflexivity.
Qed.
Lemma digits_aux_length : forall f b d y acc, (length (digits_aux f b d y acc) <= f + length acc)%nat.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  induction f as [|f IH]; intros b d y acc; [cbn; lia|]. rewrite digits_aux_S.
  destruct (y =? 0)%Z; [cbn; lia|]. specialize (IH b d (y / b)%Z (d (y mod b)%Z :: acc)). cbn [length] in IH. lia.
Qed.
Lemma dec_digits_length : forall x, (length (dec_digits x) <= 20)%nat.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros x.
  unfold dec_digits. pose proof (digits_aux_length 20 10 (fun v => 48 + v)%Z x []) as L. cbn [length Nat.add] in L.
  exact L. Qed.
Lemma dec_digits_range : forall x, Forall (fun c => 48 <= c < 58)%Z (dec_digits x).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros x. unfold dec_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 58)%Z acc -> Forall (fun c => 48 <= c < 58)%Z (digits_aux f 10 (fun v => 48 + v)%Z y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. pose proof (Z.mod_pos_bound y 10 ltac:(lia)). lia. }
  apply G. constructor.
Qed.
Lemma rw_CB_length : forall m A n (bs : list byte), rw_cells bsegs m A [CB n bs] -> length bs = n.
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros m A n
  bs [[[H _] _] _]. exact H. Qed.
Lemma upd_firstn_part : forall {X} (l : list X) i x n, (n <= i < length l)%nat -> firstn n (upd l i x) = firstn n l.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros X l i x n H. rewrite upd_firstn_skipn by lia. rewrite firstn_app, firstn_firstn, length_firstn.
  replace (Nat.min n i) with n by lia. replace (n - Nat.min i (length l))%nat with 0%nat by lia. cbn. apply app_nil_r.
Qed.
Lemma upd_skipn_at : forall {X} (l : list X) i x, (i < length l)%nat -> skipn i (upd l i x) = x :: skipn (S i) l.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros X l i x H. rewrite upd_firstn_skipn by lia. rewrite skipn_app, length_firstn.
  replace (Nat.min i (length l)) with i by lia. rewrite Nat.sub_diag, skipn_all2 by (rewrite length_firstn; lia). reflexivity.
Qed.
Lemma hex_digits_0 : forall l, hex_digits l 0 = [].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma hex_digits_step : forall l x, (0 < x < 2^64)%Z ->
  hex_digits l x = hex_digits l (x / 16) ++ [Z.lor (znth XDIGITS (x mod 16)) l].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l x Hx. unfold hex_digits at 1. change 16%nat with (S 15). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold hex_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  change (16 * 16 ^ Z.of_nat 15)%Z with (2^64)%Z. lia.
Qed.
Lemma hex_digits_length : forall l x, (length (hex_digits l x) <= 16)%nat.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros l x.
  unfold hex_digits. pose proof (digits_aux_length 16 16 (fun v => Z.lor (znth XDIGITS v) l) x []) as L. cbn [length
  Nat.add] in L. exact L. Qed.
Lemma hexchar_ok0 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 0) && (Z.lor (znth XDIGITS n) 0 <? 103))%Z = true.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). apply
  Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_ok32 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 32) && (Z.lor (znth XDIGITS n) 32 <? 103))%Z = true.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). apply
  Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_range : forall l v, (l = 0 \/ l = 32)%Z -> (0 <= v < 16)%Z -> (48 <= Z.lor (znth XDIGITS v) l < 103)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l v [-> | ->] Hv.
  - pose proof (hexchar_ok0 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
  - pose proof (hexchar_ok32 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.
Lemma hex_digits_range : forall l x, (l = 0 \/ l = 32)%Z -> Forall (fun c => 48 <= c < 103)%Z (hex_digits l x).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l x Hl. unfold hex_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 103)%Z acc -> Forall (fun c => 48 <= c < 103)%Z (digits_aux f 16 (fun v => Z.lor (znth XDIGITS v) l) y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. apply hexchar_range; [exact Hl|]. pose proof (Z.mod_pos_bound y 16 ltac:(lia)). lia. }
  apply G. constructor.
Qed.
Lemma ift : forall (X : Type) (a b : X), (if true then a else b) = a. Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO;
  @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma iff : forall (X : Type) (a b : X), (if false then a else b) = b. Proof using . ltac2:(PinC.pin_clear [@ra; @A;
  @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma lo64_range : forall y, (0 <= lo64 y < 2^64)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros y.
  unfold lo64. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma hi64_range : forall y, (0 <= hi64 y < 2^64)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros y.
  unfold hi64. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma lo64_hi64 : forall y, (0 <= y < 2^128)%Z -> (lo64 y + 2^64 * hi64 y)%Z = y.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros y Hy. unfold lo64, hi64. rewrite !wrap64_mod. rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small (y / 2^64)) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [lia|]; change (2^64 * 2^64)%Z with (2^128)%Z; lia]).
  pose proof (Z.div_mod y (2^64) ltac:(lia)). lia.
Qed.
Section Ranges128.
  Local Open Scope Z_scope.
  Lemma mk128_range : forall hi lo, 0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= mk128 hi lo < 2^128.
  Proof using . ltac2:(PinC.pin_clear [@lo; @ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @m0; @rfmt; @q; @AP]).
    intros hi lo Hh Hl. unfold mk128. apply Bytes.lor_lt_pow2; [|lia].
    rewrite Z.shiftl_mul_pow2 by lia. change (2^128) with (2^64 * 2^64). nia.
  Qed.
  Lemma shr64_range64 : forall a k, 0 <= a < 2^64 -> 0 <= k -> 0 <= Z.shiftr a k < 2^64.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros.
    apply PropExec.Z_shiftr_range; lia. Qed.
  Lemma sra63_range : forall x, 0 <= sra63 x < 2^64.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros x.
    unfold sra63, ONES64. destruct (is_neg64 x); cbn; lia. Qed.
  Lemma f128_of_d_range : forall d, 0 <= f128_of_d d < 2^128.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    intros d. unfold f128_of_d.
    set (aRep := lo64 d). set (aExp := Z.shiftr (shl64 aRep 1) 53). set (aSig := Z.shiftr (shl64 aRep 12) 12).
    set (signHi := shl64 (Z.shiftr aRep 63) 63).
    assert (RaRep : 0 <= aRep < 2^64) by (subst aRep; unfold lo64; apply SoftFloat.wrap64_range).
    assert (RaSig : 0 <= aSig < 2^64) by (subst aSig; apply shr64_range64; [apply SoftFloat.wrap64_range | lia]).
    assert (RsignHi : 0 <= signHi < 2^64) by (subst signHi; apply SoftFloat.wrap64_range).
    assert (RINF : 0 <= INF_HI < 2^64) by (unfold INF_HI; lia).
    assert (RIMP : 0 <= IMPLICIT_HI < 2^64) by (unfold IMPLICIT_HI; lia).
    assert (G : forall e s, 0 <= e < 2^64 -> 0 <= s < 2^64 -> 0 <= Z.lor (Z.lor e s) signHi < 2^64).
    { intros e s He Hs. apply PropExec.Z_lor_range; [apply PropExec.Z_lor_range|]; lia. }
    cbv zeta.
    destruct (negb (aExp =? 0)).
    - destruct (negb (aExp =? 2047)); apply mk128_range; try apply SoftFloat.wrap64_range;
        apply G; try apply SoftFloat.wrap64_range; try (apply shr64_range64; lia). exact RINF.
    - destruct (aSig =? 0).
      + apply mk128_range; [|lia]. apply G; [apply SoftFloat.wrap64_range | lia].
      + apply mk128_range.
        * apply G; [apply SoftFloat.wrap64_range|]. apply PropExec.Z_lxor_range; [|exact RIMP].
          destruct (negb (is_neg64 _)); [apply SoftFloat.wrap64_range|]. apply shr64_range64; [|apply Z.land_nonneg; lia].
          apply shr64_range64; lia.
        * apply Bytes.land_lt_pow2; [apply sra63_range|].
          pose proof (SoftFloat.wrap64_range (Z.shiftl aSig (Z.land (add64 (clz64_mirror aSig) 49) 63))). unfold shl64. lia.
  Qed.
End Ranges128.
Lemma sx32_int : forall (slot : word) i, (-2^31 <= i < 2^31)%Z -> (bv_unsigned slot mod 2^32 = i mod 2^32)%Z ->
  sx32 slot = Z_to_bv 64 (i mod 2^64).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros slot i Hi E. unfold sx32. rewrite Z_to_bv_mod64. apply Z_to_bv_eqm. f_equal.
  change (2^32)%Z with 4294967296%Z in E.
  rewrite swrap32_eq. rewrite <- Zplus_mod_idemp_l, E, Zplus_mod_idemp_l.
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma zx32_uint : forall (slot : word) u, (bv_unsigned slot mod 2^32 = u)%Z -> zx32 slot = Z_to_bv 64 u.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros slot u
  E. unfold zx32. rewrite E. reflexivity. Qed.
Lemma land_land_same : forall a m, Z.land (Z.land a m) m = Z.land a m.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros.
  rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.
Lemma le8_of_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.
Lemma cb8_c8_in : forall m A pre post bs, rw_cells bsegs m A (pre ++ CB 8 bs :: post) -> rw_cells bsegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite le8_of_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
End CANSEC2.
Ltac c8ify H := lazymatch type of H with rw_cells _ ?m ?A ?cs =>
  let rec go pre l := lazymatch l with
     | CB 8 ?b :: ?post => apply (cb8_c8_in m A pre post b) in H; cbn [app] in H
     | ?c :: ?l' => go constr:(pre ++ [c]) l'
     | [] => idtac end in
  go constr:(@nil cell) cs end.
Section CANSEC3.
Context {rc : runConstT}.
Lemma printf_loop_S : forall {St : Type} (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z) fuel s args cnt,
  printf_loop OUT OUTFP (S fuel) s args cnt =
      match s with
      | [] => munr
      | c :: _ =>
        if (c =? 0)%Z then mret cnt else
        let lit := lit_run s in
        let l := zlength lit in
        let s1 := skipn (Datatypes.length lit) s in
        match s1 with
        | [] => munr
        | c1 :: s2 =>
          if ((c1 =? 37) && match s2 with [] => true | c2 :: _ => (c2 =? 37) end)%Z
          then munr
          else if (0 <? l)%Z then
            (if (INT_MAX - cnt <? l)%Z then munr
             else OUT lit ;;; printf_loop OUT OUTFP fuel s1 args (cnt + l))
          else
            match parse_dir s2, args with
            | Some (d, s3), a :: args' =>
                OUT [] ;;;
                cnt' <- conv OUT OUTFP cnt d a ;;
                printf_loop OUT OUTFP fuel s3 args' cnt'
            | _, _ => munr
            end
        end
      end.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma fp_calls_S : forall fuel s args,
  fp_calls (S fuel) s args =
    match s with
    | [] => []
    | c :: _ =>
      if (c =? 0)%Z then [] else
      let lit := lit_run s in
      let s1 := skipn (Datatypes.length lit) s in
      if (0 <? zlength lit)%Z then fp_calls fuel s1 args
      else match s1 with
           | _ :: s2 =>
             match parse_dir s2, args with
             | Some (d, s3), a :: args' =>
                 match a with
                 | PA_g dd =>
                     let fl := (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z in
                     (f128_of_d dd, d_w d, d_p d, fl, d_t d) :: fp_calls fuel s3 args'
                 | _ => fp_calls fuel s3 args'
                 end
             | _, _ => []
             end
           | _ => []
           end
    end.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma In_firstn_w : forall {A} (x : A) n l, In x (firstn n l) -> In x l.
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros A x n
  l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction. destruct H as [->|H]; [left;
  reflexivity | right; eapply IH; exact H]. Qed.
Lemma In_skipn_w : forall {A} (x : A) n l, In x (skipn n l) -> In x l.
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros A x n
  l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction; [exact H|]. right. eapply IH. exact
  H. Qed.
Lemma Forall_sub : forall {A} (P : A -> Prop) (l : list A) n k, Forall P l -> Forall P (firstn n (skipn k l)).
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros A P l n k H. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall P l) H).
  eapply In_skipn_w. eapply In_firstn_w. exact Hx.
Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. rewrite skipn_map. reflexivity. Qed.
Lemma bytes_at_sub : forall m A (l : list byte) k n,
  bytes_at bsegs m A l -> (k <= length l)%nat ->
  bytes_at bsegs m (A + Z.of_nat k) (firstn n (skipn k l)).
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros m A l k n H Hk.
  rewrite <- (firstn_skipn k l) in H. apply bytes_at_app in H. destruct H as [_ H]. rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn n (skipn k l)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.
Lemma parse_dir_conv_type : forall s d rest, parse_dir s = Some (d, rest) -> conv_type (d_t d) = Some (d_ty d).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & PX).
  destruct PX as [(_ & _ & _ & Ht & _ & CT) | (_ & _ & c3 & s3b & _ & _ & s3 & _ & _ & CT)]; [rewrite Ht|]; exact CT.
Qed.
Lemma parse_dir_xp : forall s d rest, parse_dir s = Some (d, rest) ->
  ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & PX).
  destruct PX as [(_ & Hp & Hx & _) | (_ & Hx & c3 & s3b & _ & _ & s3 & G & _)].
  - left. split; [exact Hx | exact Hp].
  - right. split; [exact Hx|]. eapply getint_some_range; [|exact G]. unfold INT_MAX. lia.
Qed.
Lemma c8_read4 : forall m A pre (w : word) post a,
  rw_cells bsegs m A (pre ++ C8 w :: post) -> a = wa (A + Z.of_nat (cells_size pre)) ->
  ov_read_bytes bsegs m a 4 = Some (le4 w).
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros m A pre w post a H ->.
  apply (proj1 (rw_cells_app bsegs m A pre (C8 w :: post))) in H. destruct H as [_ H].
  pose proof (rw_cells_bytes_at' _ _ _ _ H) as Hb. cbn [cells_bytes cbytes] in Hb.
  pose proof (bytes_at_ov_read bsegs m _ _ 0 4 Hb) as R. rewrite Z.add_0_r in R.
  rewrite R. 2:{ cbn [skipn]. rewrite length_app, length_le8. lia. }
  change (skipn 0 (le8 w ++ cells_bytes post)) with (le8 w ++ cells_bytes post).
  rewrite firstn_app, length_le8. change (4 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r, firstn4_le8. reflexivity.
Qed.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::=
    repeat match goal with
    | H : nth_error ?l ?k = Some ?x |- _ =>
        lazymatch goal with _ : (k < length l)%nat |- _ => fail | _ => pose proof (nth_error_some_bound l k x H) end
    end;
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?zb_length in *; cbn [length] in *; unfold zlength in *.
  Context {St : Type}.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS RB SINK TOPOK OUT.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (RNG : footprint) (rstk rfmt : region).
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  Hypothesis HA : (A + zlength fmt <= 626688)%Z.
  Hypothesis SEP_F : ((636736 <= Fp /\ Fp + 232 <= 662264) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6245080 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt 68436 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_B : rclean m0 RB.
  Notation sfx := (sfx fmt).
  Definition ctx_all : unit :=
    let _ := (RB, RNG, rstk, rfmt, ra, q, gp, tp, s0e, s1e, s2e, s3e, s4e, s5e, s6e, s7e, s8e, s9e, s10e, s11e, F, fc0, m0,
              lo, canary, A, fmt, AP, VA, slots, nla, nlt) in tt.
  Definition W : list (Z * Z) := [(lo, q); (AP, AP + 8); (Fp, Fp + 232); (B, B + BS)]%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Lemma appB : (B + BS <= KLOW \/ KHIGH <= B)%Z.
  Proof using B BS RB m0 RBI RC_B. ltac2:(PinC.pin_clear [@B; @BS; @RB; @m0; @RBI; @RC_B; @ra; @A; @LO; @GLO; @fmt;
    @slots; @SINK; @lo; @rfmt; @q; @AP]).
    clear - RC_B RBI. destruct RC_B as [SH LT]. pose proof (shclean_app_blk _ _ _ _ _ SH) as [_ AB].
    unfold inreg in RBI. unfold KLOW, KHIGH, KEND in *. lia.
  Qed.
  Lemma appW_W : appW W.
  Proof using Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B. clear SFR SFL TOK HOUT HSTRN HF GLO QHI TQ FRM0 HA SEP_B HVA A0 VAHI BS0 RSK RFM RPF RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt.
    pose proof appB as APPB.
    clear - LO SEP_F HAP KH APPB. unfold W, PC_DEPTH, GLOBALS_TOP in *. unfold appW.
    repeat (apply Forall_cons; [cbn [fst snd]; unfold KLOW, KHIGH in *; lia|]). apply Forall_nil.
  Qed.
  Lemma ashsafe_W : ashsafe W.
  Proof using Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP KH. clear SFR SFL TOK HOUT HSTRN HF QHI TQ FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    clear - LO GLO SEP_F SEP_B HAP KH. unfold W, PC_DEPTH, GLOBALS_TOP in *.
    unfold ashsafe; cbn [disjoint_from]; unfold KHIGH in *. repeat split; lia.
  Qed.
  Lemma env_now : forall m, munch W m0 m -> wmono bsegs m0 m -> ashenv m.
  Proof using Fp B BS q m0 lo AP VA LO GLO SEP_F SEP_B HAP KH ENV0. clear SFR SFL TOK HOUT HSTRN HF QHI TQ FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B RC_stk RC_fmt RC_B. intros m MU WM. exact (ashenv_transport _ _ _ ENV0 MU WM ashsafe_W). Qed.
  Lemma rc_now : forall r m, rclean m0 r -> munch W m0 m -> wmono bsegs m0 m -> rclean m r.
  Proof using Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B. clear SFR SFL TOK HOUT HSTRN HF GLO QHI TQ FRM0 HA SEP_B HVA A0 VAHI BS0 RSK RFM RPF RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt. intros r m RC MU WM. exact (rclean_transport _ _ _ _ RC MU WM appW_W). Qed.
  Notation FPv := (Z_to_bv 64 Fp).
  Definition Fokd (F1 F2 : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get F2 k = reg_get F1 k.
  Definition Fok (Ft : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k.
  Lemma Fok_refl : Fok F. Proof using F. intros k _. reflexivity. Qed.
  Lemma Fok_trans : forall F1 F2, Fok F1 -> (forall k : reg, bv_unsigned k <> 10%Z -> reg_get F2 k = reg_get F1 k) -> Fok F2.
  Proof using F. clear SFR SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. intros F1 F2 H1 H2 k Hk. rewrite (H2 k Hk). apply H1. exact Hk. Qed.
  Definition POST : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (apv : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ munch W m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
      /\ frm0 fc' /\ Fok Ft
      /\ stk bsegs m' lo q
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells bsegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX)%Z.
  Definition hi_cells : list cell :=
    [C8 canary; C8 s11e; C8 s10e; C8 s9e; C8 s8e; C8 s7e; C8 s6e; C8 s5e; C8 s4e; C8 s3e; C8 s2e; C8 s1e; C8 s0e; C8 ra].
  Definition lo_cells (pfx s2s za pl plp l10n alo ahi : word) (j128 : list byte) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364);
     C8 alo; C8 ahi; CB 24 j128].
  Definition finv (m : word -> option byte) : Prop :=
    mem_inv bsegs m /\ munch W m0 m /\ wmono bsegs m0 m
    /\ rw_cells bsegs m (q + -112) hi_cells
    /\ stk bsegs m lo (q + -544)
    /\ bytes_at bsegs m A (zb fmt)
    /\ va_area m VA slots
    /\ rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells bsegs m ssp_guard [C8 canary].
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
  Ltac zst := hush; seps; zstep; try (fix_litstore; mem_after_store_opt); hush.
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Ltac mk_finv := unfold finv, W, hi_cells, got_ssp, ssp_guard, va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Lemma u8_lit : forall c, (0 <= c < 256)%Z -> bv_unsigned (Z_to_bv 8 c) = c.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros c Hc.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia. Qed.
  Lemma fmt_rng : forall i, (0 <= i < zlength fmt)%Z -> (0 <= znth fmt i < 256)%Z.
  Proof using fmt HF. clear SFR SFL TOK HOUT HSTRN LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. intros i Hi. exact (Forall_znth _ fmt i HF Hi). Qed.
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).
  Ltac rd_fmt idx :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Lemma states0_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 0x23c90 (zb STATES0).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma states0_read : forall m t ty, mem_inv bsegs m -> conv_type t = Some ty ->
    ov_read_bytes bsegs m (wa (t + 146576 + -65)) 1 = Some [Z_to_bv 8 ty].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m t ty MI CT. pose proof (conv_type_range t ty CT) as R.
    rewrite <- (states0_conv t ty CT).
    eapply (zbytes_read m 0x23c90 STATES0 (t - 65)); [apply states0_bytes; exact MI | change (zlength STATES0) with 58%Z; lia | f_equal; lia].
  Qed.
  Definition PFXSTR : list Z := [45; 43; 32; 32; 32; 48; 88; 48; 120]%Z.
  Lemma pfx_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 68436 (zb PFXSTR).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma pfx_sub : forall m k n, mem_inv bsegs m -> (k + n <= 9)%nat ->
    bytes_at bsegs m (68436 + Z.of_nat k) (zb (firstn n (skipn k PFXSTR))).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m k n MI Hk. rewrite zb_firstn, zb_skipn. apply bytes_at_sub; [apply pfx_bytes; exact MI|]. cbn. lia.
  Qed.
  Lemma xdigits_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 147040 (zb XDIGITS).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma xdigits_read : forall m v, mem_inv bsegs m -> (0 <= v < 16)%Z ->
    ov_read_bytes bsegs m (wa (147040 + v)) 1 = Some [Z_to_bv 8 (znth XDIGITS v)].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m v MI Hv. eapply (zbytes_read m 147040 XDIGITS v); [apply xdigits_bytes; exact MI | change (zlength XDIGITS) with 16%Z; lia | reflexivity].
  Qed.
  Definition JT1 : list Z := [248; 191; 6; 0; 120; 192; 6; 0; 152; 193; 6; 0; 120; 192; 6; 0; 248; 191; 6; 0; 248; 191; 6; 0; 248; 191; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 92; 194; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 248; 193; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 248; 191; 6; 0; 120; 192; 6; 0; 184; 193; 6; 0; 72; 192; 6; 0; 248; 191; 6; 0; 248; 191; 6; 0; 248; 191; 6; 0; 120; 192; 6; 0; 72; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 164; 192; 6; 0; 68; 193; 6; 0; 240; 192; 6; 0; 228; 193; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 144; 192; 6; 0; 120; 192; 6; 0; 128; 193; 6; 0; 120; 192; 6; 0; 120; 192; 6; 0; 248; 193; 6; 0]%Z.
  Lemma jt1_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 146248 (zb JT1).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma jt1_read_lit : forall m (t : Z) bs, mem_inv bsegs m -> (65 <= t <= 120)%Z ->
    firstn 4 (skipn (Z.to_nat (4 * (t - 65))) (zb JT1)) = bs ->
    ov_read_bytes bsegs m (wa (146248 + 4 * (t - 65))) 4 = Some bs.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m t bs MI Ht <-.
    pose proof (bytes_at_ov_read bsegs m 146248 (zb JT1) (Z.to_nat (4 * (t - 65))) 4 (jt1_bytes m MI)) as R.
    rewrite Z2Nat.id in R by lia. apply R.
    rewrite zb_length. cbn [length JT1]. lia.
  Qed.
  Lemma jt1_read_s : forall m t, mem_inv bsegs m -> t = 115%Z -> ov_read_bytes bsegs m (wa (146248 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 144; Z_to_bv 8 192; Z_to_bv 8 6; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_d : forall m t, mem_inv bsegs m -> (t = 100 \/ t = 105)%Z -> ov_read_bytes bsegs m (wa (146248 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 72; Z_to_bv 8 192; Z_to_bv 8 6; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma jt1_read_u : forall m t, mem_inv bsegs m -> t = 117%Z -> ov_read_bytes bsegs m (wa (146248 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 128; Z_to_bv 8 193; Z_to_bv 8 6; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_x : forall m t, mem_inv bsegs m -> (t = 120 \/ t = 88)%Z -> ov_read_bytes bsegs m (wa (146248 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 248; Z_to_bv 8 193; Z_to_bv 8 6; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma jt1_read_fp : forall m t, mem_inv bsegs m -> conv_type t = Some T_DBL -> ov_read_bytes bsegs m (wa (146248 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 248; Z_to_bv 8 191; Z_to_bv 8 6; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m t MI CT. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [try discriminate CT|] end; try discriminate CT.
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      subst; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]).
  Qed.
  Lemma conv_type_cases : forall t ty, conv_type t = Some ty ->
    (ty = T_PTR /\ t = 115%Z) \/ (ty = T_INT /\ (t = 100 \/ t = 105)%Z) \/ (ty = T_UINT /\ (t = 117 \/ t = 120 \/ t = 88)%Z) \/ (ty = T_DBL).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros t ty CT. unfold conv_type in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [injection CT as <-|] end; try discriminate CT;
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      subst; auto 10.
  Qed.
  Lemma fl_shl50 : forall fl, (0 <= fl < 131072)%Z ->
    (Z.land (Z.shiftl fl 50) 18446744073709551615 < 9223372036854775808 <-> Z.land fl 8192 = 0)%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros fl Hfl. rewrite Z.shiftl_mul_pow2 by lia.
    change 8192%Z with (2^13)%Z. rewrite zb_land_pow2 by lia.
    change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
    split; intros H; Z.div_mod_to_equations; nia.
  Qed.
  Lemma nzmask_bits' : forall n, (0 <= n < 0 + Z.of_nat 64)%Z -> Bool.eqb (Z.testbit 18446744073709486079 n) (negb (Z.testbit 65536 n)) = true.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear. apply
    Zrange_forallb. vm_compute. reflexivity. Qed.
  Lemma nzmask_eq : forall fl, (0 <= fl < 131072)%Z -> Z.land fl 18446744073709486079 = Z.land fl (Z.lnot 65536).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros fl Hfl. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases n 64).
    - pose proof (nzmask_bits' n ltac:(cbn; lia)) as E. destruct (Z.testbit 18446744073709486079 n), (Z.testbit 65536 n); cbn in E; try discriminate; reflexivity.
    - replace (Z.testbit fl n) with false; [reflexivity|]. symmetry.
      destruct (Z.eq_dec fl 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
      apply Z.lt_le_trans with 17%Z; [apply Z.log2_lt_pow2; cbn in *; lia|lia].
  Qed.
  Lemma land_bound' : forall a m, (0 <= a)%Z -> (0 <= m)%Z -> (0 <= Z.land a m <= a)%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros a m Ha Hm. split; [apply Z.land_nonneg; left; exact Ha|].
    pose proof (Z.sub_land_same_l a m) as E.
    assert (0 <= Z.land a (Z.lnot m))%Z by (apply Z.land_nonneg; left; exact Ha). lia.
  Qed.
  Lemma sextw_small : forall p, (-2147483648 <= p < 2147483648)%Z -> bv_swrap 32 (Z.land p 18446744073709551615 + 0) = p.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros p Hp. rewrite Z.add_0_r. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
    rewrite swrap32_eq.
    replace (p mod 2 ^ 64)%Z with (p + 2^64 * (- (p / 2^64)))%Z by (Z.div_mod_to_equations; lia).
    change (2^64)%Z with (4294967296 * 4294967296)%Z.
    set (kq := (- (p / (4294967296 * 4294967296)))%Z). clearbody kq. Z.div_mod_to_equations. nia.
  Qed.
  Lemma pad_test_xor : forall fl b, Z.land b 73728 = b ->
    (Z.land (Z.lxor fl b) 73728 =? 0)%Z = (Z.land fl 73728 =? b)%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros fl b Hb. rewrite land_lxor_distr, Hb.
    destruct (Z.eqb_spec (Z.lxor (Z.land fl 73728) b) 0) as [E|E]; destruct (Z.eqb_spec (Z.land fl 73728) b) as [E2|E2]; try reflexivity; exfalso.
    - apply E2. apply Z.lxor_eq. exact E.
    - apply E. rewrite E2. apply Z.lxor_nilpotent.
  Qed.
  Ltac the_mi k := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Lemma implAM_eq_ms : forall {X} (c : M St X) s Q ms ms', ms = ms' -> implAM RNG c s Q ms' -> implAM RNG c s Q ms.
  Proof using St RNG. ltac2:(PinC.pin_clear [@St; @RNG; @ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q;
    @AP]). intros X c s Q ms ms' -> H. exact H. Qed.
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Lemma sink_store : forall m st a (bs : list byte),
    SINK m st -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
    (a + Z.of_nat (length bs) <= Fp \/ Fp + 232 <= a)%Z -> (a + Z.of_nat (length bs) <= B \/ B + BS <= a)%Z ->
    SINK (write_to_mem m (wa a) bs) st.
  Proof using Fp B BS SINK SFR. clear SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    intros m st a bs HS Ha Hb D1 D2.
    apply (SFR [(a, a + Z.of_nat (length bs))]%Z m _ st HS).
    - apply munch_write; [apply munch_refl | lia | lia | cbn; lia].
    - apply wmono_write. apply wmono_refl.
    - constructor; [cbn; lia | constructor].
    - constructor; [cbn; lia | constructor].
  Qed.
  Lemma sink_call : forall Wc m m' st,
    SINK m st -> munch Wc m m' -> wmono bsegs m m' ->
    Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv)%Z Wc ->
    Forall (fun iv => snd iv <= B \/ B + BS <= fst iv)%Z Wc ->
    SINK m' st.
  Proof using Fp B BS SINK SFR. clear SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. intros Wc m m' st HS MU WM D1 D2. exact (SFR Wc m m' st HS MU WM D1 D2). Qed.
  Lemma arg_ok_s_W : forall m m' w s, arg_ok Fp B BS RNG m lo q AP w (PA_s s) -> munch W m m' ->
    exists slack : list byte,
        bytes_at bsegs m' (bv_unsigned w) (zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256)%Z s
        /\ ((- (bv_unsigned w + zlength s + 1)) mod 8 <= zlength slack)%Z
        /\ (0 < bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= lo \/ q <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= B \/ B + BS <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= AP \/ AP + 8 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 <= 2^47)%Z
        /\ rng RNG (bv_unsigned w) (zlength s + 1 + zlength slack)
        /\ exists r : region, rclean m r /\ inreg r (bv_unsigned w) (zlength s + 1 + zlength slack) /\ rrng RNG r.
  Proof using Fp B BS RNG q lo fmt AP slots. clear SFR SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    intros m m' w s H MU. cbn in H.
    destruct H as (slack & BYs & Hs & PAD & NZ & D1 & D2 & D3 & D4 & D5 & RGs & RR). exists slack.
    split; [|repeat (split; [assumption|]); exact RR].
    eapply bytes_at_transport; [exact BYs | exact MU |].
    unfold W. cbn [disjoint_from]. rewrite length_app, zb_length. cbn [length]. unfold zlength in *. lia.
  Qed.
  Definition lo_cells14 (pfx s2s za pl plp l10n : word) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364)].
  Lemma lo_split : forall m pfx s2s za pl plp l10n alo ahi j128,
    rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
    rw_cells bsegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) /\
    rw_cells bsegs m (q + -544 + 112) [C8 alo; C8 ahi] /\ rw_cells bsegs m (q + -544 + 128) [CB 24 j128].
  Proof using q AP nla nlt. clear SFR SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    clear. intros. unfold lo_cells in H.
    apply (proj1 (rw_cells_app bsegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in H. destruct H as [H1 H2]. cbn [cells_size csize Nat.add app] in H2.
    change (Z.of_nat 112) with 112%Z in H2.
    apply (proj1 (rw_cells_app bsegs m _ [_;_] _)) in H2. destruct H2 as [H2 H3]. cbn [cells_size csize Nat.add app] in H3.
    change (Z.of_nat 16) with 16%Z in H3.
    split; [exact H1|]. split; [exact H2|]. replace (q + -544 + 128)%Z with (q + -544 + 112 + 16)%Z by lia. exact H3.
  Qed.
  Lemma lo_join : forall m pfx s2s za pl plp l10n alo ahi j128,
    rw_cells bsegs m (q + -544) (lo_cells14 pfx s2s za pl plp l10n) ->
    rw_cells bsegs m (q + -544 + 112) [C8 alo; C8 ahi] -> rw_cells bsegs m (q + -544 + 128) [CB 24 j128] ->
    rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128).
  Proof using q AP nla nlt. clear SFR SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    clear. intros. unfold lo_cells.
    apply (proj2 (rw_cells_app bsegs m _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)). split; [exact H|]. cbn [cells_size csize Nat.add app].
    change (Z.of_nat 112) with 112%Z.
    apply (proj2 (rw_cells_app bsegs m _ [_;_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 16) with 16%Z. split; [exact H0|].
    replace (q + -544 + 112 + 16)%Z with (q + -544 + 128)%Z by lia. exact H1.
  Qed.
  Ltac transport_chunks segs m a bs ::=
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | lia | simpl_sizes; slia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Ltac transport_after_call segs m m' MU WM ::=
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
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ unfold sub_fp; cbn [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.
  Lemma pop_arg_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (a0v k ty : Z) (slot x y : word),
    a0v = (q + -544 + 112)%Z ->
    rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells bsegs m (q + -544 + 112) [C8 x; C8 y] ->
    stk bsegs m lo (q + -544) ->
    mem_inv bsegs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL)%Z ->
    evtF bsegs RNG (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom bsegs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ stk bsegs m' lo (q + -544)
                 /\ rw_cells bsegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells bsegs m' (q + -544 + 112) [C8 (C8_2.F_pop_arg.pop_arg_lo ty slot); C8
                   (C8_2.F_pop_arg.pop_arg_hi ty slot y)]
                 /\ Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x90428) fc None m (seg_rom bsegs)).
  Proof using RNG q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA RG_stk RG_img RG_ap RG_va.
    clear SFR SFL TOK HOUT HSTRN HF TQ FRM0 HA SEP_F SEP_B A0 VAHI BS0 KH RSK RFM RPF RBI RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    intros until y. intros -> APC VAA NTH Hk ARGC ST MI TY. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (va_area_bound _ _ _ VAA) as VB. unfold zlength in *.
    destruct (stk_split _ _ _ (q + -544 - 16) _ ST ltac:(lia)) as [ST1 ST2].
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Ea : bv_unsigned (Z_to_bv 64 (q + -544 + 112)) = (q + -544 + 112)%Z) by (apply unsigned_lit; lia).
    assert (Ep : bv_unsigned (Z_to_bv 64 AP) = AP) by (apply unsigned_lit; lia).
    assert (IL : (Z.to_nat k < length slots)%nat) by (apply nth_error_Some; rewrite NTH; discriminate).
    eapply evtF_mono.
    { eapply (pop_arg_spec RNG ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (q + -544 + 112)) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m VA slots k ty slot x y);
        rewrite ?Eq, ?Ea, ?Ep.
      all: first [exact ST2 | exact APC | exact VAA | exact NTH | exact ARGC | exact MI | exact TY | reflexivity | exact RG_img | exact RG_ap | exact RG_va | lia
                 | eapply rng_sub'; [exact RG_stk | lia] ]. }
    cbv beta. intros ms' P. unfold pop_arg_post in P. rewrite !Eq, !Ea, !Ep in P.
    destruct P as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft' & m' & -> & MU & WM & MI' & ST' & APC' & ARGC' & VAA' & HF).
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
    split.
    { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split; [exact APC'|]. split; [exact ARGC'|]. exact HF.
  Qed.
  Lemma strnlen_callq : forall ra' t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (P n : Z) (buf : list byte) (r : region),
    stk bsegs m lo (q + -544) ->
    bytes_at bsegs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv bsegs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^64)%Z ->
    munch W m0 m -> wmono bsegs m0 m ->
    rclean m0 r -> inreg r P (strnlen_rl n buf) -> (strnlen_rl n buf <= 2^40)%Z ->
    rng RNG P (Z.of_nat (length buf)) -> rrng RNG r ->
    evtF bsegs RNG (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom bsegs)
                 /\ munch [(lo, q + -544)]%Z m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ stk bsegs m' lo (q + -544)
                 /\ bytes_at bsegs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x426bc) fc None m (seg_rom bsegs)).
  Proof using Fp B BS RB HSTRN RNG q gp tp m0 lo AP VA LO GLO QHI SEP_F SEP_B HAP KH RBI RG_stk RG_img ENV0 RC_B.
    clear SFR SFL TOK HOUT HF TQ FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B RC_stk RC_fmt.
    intros until r. intros ST BUF OK MI SEP P0 Hn MU0 WM0 RC IR R40 RP RR. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (bytes_at_bound _ _ _ _ BUF) as BB.
    pose proof (env_now _ MU0 WM0) as ENV. pose proof (rc_now _ _ RC MU0 WM0) as RCm.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, q + -544)]%Z m) as MU. pose proof (wmono_refl bsegs m) as WM.
    step.
    eapply evtF_mono.
    { eapply (HSTRN RNG r ra' SPv gp tp _ _ _ s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) _ _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ Ft fc m P n buf lo);
        rewrite ?Eq; unfold STRNLEN_I_DEPTH.
      all: first [reflexivity | exact BUF | exact OK | exact MI | exact ST | exact KH | exact ENV | exact RCm | exact IR | exact R40
                 | exact RG_img | exact RP | exact RR | lia | eapply rng_sub'; [exact RG_stk | lia] ]. }
    cbv beta. intros ms' PS. unfold strnlen_a_post in PS. rewrite !Eq in PS. unfold STRNLEN_I_DEPTH in PS.
    destruct PS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU' & WM' & MI' & ST' & BUF').
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [| split; [exact WM'| split; [exact MI'| split; [exact ST'| exact BUF']]]].
    eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
  Lemma zb_nonul : forall s, Forall (fun c => 0 < c < 256)%Z s -> ~ In (Z_to_bv 8 0) (zb s).
  Proof using . ltac2:(PinC.pin_clear [@HF; @ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros s HF IN. unfold zb in IN. apply in_map_iff in IN. destruct IN as (c & E & Hc).
    apply (proj1 (Forall_forall _ s) HF) in Hc.
    assert (E' : bv_unsigned (Z_to_bv 8 c) = bv_unsigned (Z_to_bv 8 0)) by (rewrite E; reflexivity).
    rewrite u8_lit in E' by lia. change (bv_unsigned (Z_to_bv 8 0)) with 0%Z in E'. lia.
  Qed.
  Definition out_postq (ra' : word) (Ft : bvmap 5 word) (fc : bv 32) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (S : Z) (bs : list Z) (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra') fc None m' (seg_rom bsegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at bsegs m' S (zb bs).
  Lemma out_callq : forall (rs : region) ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (S L : Z) (bs : list Z),
    SINK m st -> bytes_at bsegs m S (zb bs) -> Forall (fun c => 0 <= c < 256)%Z bs -> L = zlength bs ->
    stk bsegs m lo (q + -544) -> ssp_cells m canary -> mem_inv bsegs m ->
    (0 <= S)%Z -> (S < 2^64)%Z ->
    (S + zlength bs <= lo \/ q + -544 <= S)%Z -> (S + zlength bs <= Fp \/ Fp + 232 <= S)%Z -> (S + zlength bs <= B \/ B + BS <= S)%Z ->
    (zlength bs < 2^31)%Z ->
    (S + zlength bs <= 2^47)%Z ->
    munch W m0 m -> wmono bsegs m0 m -> rclean m0 rs -> inreg rs S (zlength bs) -> rng RNG S (zlength bs) -> rrng RNG rs ->
    implAM RNG (OUT bs) st (out_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 S bs m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x8f088) fc None m (seg_rom bsegs)).
  Proof using Fp B BS RB SINK TOPOK OUT TOK HOUT RNG q gp tp m0 lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B.
    clear SFR SFL HSTRN HF FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RG_ap RG_va RG_fmt RR_stk RR_fmt RC_stk RC_fmt.
    intros until bs. intros HS SRC RNGb -> ST SSP MI HS0 HS1 D1 D2 D3 LB S47 MU0 WM0 RCS IRS RS RRS. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite zb_length in SB. unfold zlength in *.
    pose proof (env_now _ MU0 WM0) as ENV. pose proof (rc_now _ _ RCS MU0 WM0) as RCSm. pose proof (rc_now _ _ RC_B MU0 WM0) as RCBm.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Es : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
    pose proof HOUT as HO. unfold out_stmt in HO.
    specialize (HO RNG rs ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 (Z.of_nat (length bs))) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st bs lo canary).
    rewrite !Eq, !Es in HO.
    eapply implAM_mono.
    { apply HO; try assumption; try reflexivity; unfold OUT_DEPTH, zlength; try lia.
      - eapply TOK; [|exact TQ]. lia.
      - eapply rng_sub'; [exact RG_stk | lia]. }
    cbv beta. intros [] st' ms' P. unfold out_post, SR in P. rewrite !Eq in P. exact P.
  Qed.
  Definition fp_postq (ra' : word) (Ft : bvmap 5 word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (m : word -> option byte) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft' (ret_pc ra') fc' None m' (seg_rom bsegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ frm0 fc' /\ Fokd Ft Ft'
      /\ stk bsegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary.
  Lemma fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS RB SINK TOPOK OUTFP (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk bsegs m lo (q + -544) -> ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
    munch W m0 m -> wmono bsegs m0 m ->
    implAM RNG (OUTFP y w p fl t) st (fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x90630) fc None m (seg_rom bsegs)).
  Proof using Fp B BS RB SINK TOPOK OUTFP TOK RNG q gp tp m0 lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B.
    clear SFR SFL HOUT HSTRN HF FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RG_ap RG_va RG_fmt RR_stk RR_fmt RC_stk RC_fmt.
    intros until t. intros FPC HS Hy H7 Hw Hp Hfl Ht Hta ST SSP MI FRM MU0 WM0. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (env_now _ MU0 WM0) as ENV. pose proof (rc_now _ _ RC_B MU0 WM0) as RCBm.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    cbn [fpcall_stmt] in FPC.
    specialize (FPC RNG ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st lo canary).
    rewrite !Eq in FPC.
    eapply implAM_mono.
    { apply FPC; try assumption; try reflexivity; unfold FMT_FP_DEPTH; try lia.
      - eapply TOK; [|exact TQ]. lia.
      - eapply rng_sub'; [exact RG_stk | lia]. }
    cbv beta. intros r st' ms' P. unfold fpcall_post, SR in P. rewrite !Eq in P. exact P.
  Qed.
  Lemma conv_type_dbl : forall t, conv_type t = Some T_DBL -> (69 <= t <= 103)%Z /\ Z.lor t 32 <> 97%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros t CT. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [try discriminate CT|] end; try discriminate CT.
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      subst; (split; [lia | discriminate]).
  Qed.
  Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?zb_length, ?length_map, ?length_firstn, ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
  Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
  Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
  Ltac out_call_with r :=
    ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 632160 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6245072 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Tactic Notation "out_call" constr(r) := out_call_with r.
  Tactic Notation "out_call" := out_call_with rfmt.
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call bsegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [bsegs bsegs] in *; fold bsegs in *.
  Definition S_EXIT : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evtF bsegs RNG (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x903d4) fc None m (seg_rom bsegs)).
  Definition S_SCAN : Prop :=
    forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (i n cnt' : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      finv m ->
      (0 <= i)%Z -> (0 <= n)%Z -> (i + n < zlength fmt)%Z ->
      (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z ->
      (znth fmt (i + n) = 0 \/ (znth fmt (i + n) = 37 /\ i + n + 1 < zlength fmt /\ znth fmt (i + n + 1) <> 37))%Z ->
      (0 < n \/ znth fmt i = 37)%Z ->
      (0 <= cnt' <= INT_MAX)%Z -> (n <= INT_MAX - cnt')%Z ->
      (forall a1 a2 : word,
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (A + i + n)) a1 a2 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (2147483647 - cnt')) (Z_to_bv 64 cnt') x20 (Z_to_bv 64 (A + i + n)) (Z_to_bv 64 n) (Z_to_bv 64 (A + i)) x24 x25 (Z_to_bv 64 n) x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8f720) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (znth fmt i)) x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt') x20 x21 x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f6c4) fc None m (seg_rom bsegs)).
  Definition S_FLAGS : Prop :=
    forall (x1 x6 x7 x10 x11 x12 x15 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (p k fl b : Z) (w3 : word) (FL : Z) (s1 : list Z),
      let _ := ctx_all in
      finv m -> (0 <= p)%Z -> (1 <= k)%Z -> (p + k <= zlength fmt)%Z ->
      bv_unsigned w3 = b -> (0 <= fl < 131072)%Z -> (0 <= b < 131072)%Z ->
      parse_flags (sfx (p + k)) (Z.lor fl b) = (FL, s1) -> s1 <> [] ->
      (forall (k' c' : Z) (a3 a4 a5 : word),
         (p + k <= k' < zlength fmt)%Z -> s1 = sfx k' -> c' = znth fmt k' -> flag_bit c' = None -> (0 <= FL < 131072)%Z ->
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 c') (Z_to_bv 64 (A + k')) a3 a4 a5 (Z_to_bv 64 1) (Z_to_bv 64 32)
                    x18 x19 x20 x21 x22 x23 (Z_to_bv 64 FL) x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8f7d8) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 w3 (Z_to_bv 64 (A + p + k)) x15 (Z_to_bv 64 1) (Z_to_bv 64 32)
                 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 fl) x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f7b4) fc None m (seg_rom bsegs)).
  Definition S_WLOOP : Prop :=
    forall (x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (pos < k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8f908) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) x12 (Z_to_bv 64 (A + pos)) x14 x15 x16 x17
                 x18 x19 x20 x21 (Z_to_bv 64 acc) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f86c) fc None m (seg_rom bsegs)).
  Definition S_WIDTH : Prop :=
    forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k1 w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k1 < zlength fmt)%Z ->
      getint (sfx k1) 0 = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (k1 <= k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8f908) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt k1)) (Z_to_bv 64 (A + k1)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f820) fc None m (seg_rom bsegs)).
  Definition S_PLOOP : Prop :=
    forall (x1 x6 x7 x10 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc p : Z) (s3 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (p, s3) -> s3 <> [] ->
      (forall (k3 : Z) (a1 a3 a4 : word),
         (pos < k3 < zlength fmt)%Z -> s3 = sfx k3 -> is_digit (znth fmt k3) = false -> (0 <= p <= INT_MAX)%Z ->
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8fa40) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) (Z_to_bv 64 (A + pos)) x13 x14 x15 (Z_to_bv 64 10) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 acc) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f9cc) fc None m (seg_rom bsegs)).
  Definition S_PREC : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k2 k3 p : Z) (xp : bool) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k2 < zlength fmt)%Z ->
      ( (znth fmt k2 <> 46 /\ p = -1 /\ xp = false /\ k3 = k2)
        \/ (znth fmt k2 = 46 /\ xp = true /\ k2 + 1 < zlength fmt /\ znth fmt (k2 + 1) <> 42
            /\ getint (sfx (k2 + 1)) 0 = Some (p, sfx k3) /\ k2 + 1 <= k3 < zlength fmt) )%Z ->
      (forall (a1 a3 a4 : word),
         (-1 <= p <= INT_MAX)%Z ->
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8fa40) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 (Z_to_bv 64 (A + k2)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f908) fc None m (seg_rom bsegs)).
  Definition S_STATE : Prop :=
    forall (x1 x5 x6 x7 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k3 ty : Z),
      let _ := ctx_all in
      finv m -> (0 <= k3 < zlength fmt)%Z -> conv_type (znth fmt k3) = Some ty ->
      (forall (a2 a3 : word),
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 ty) a2 a3 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k3 + 1)) x22 x23 x24 x25 x26 (Z_to_bv 64 0) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8fac0) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) x11 (Z_to_bv 64 (A + k3)) x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fa40) fc None m (seg_rom bsegs)).
  Definition S_DIR : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (i : Z) (d : dir) (rest : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir (sfx (i + 1)) = Some (d, rest) ->
      (forall (k4 : Z) (a2 a3 a4 t1 : word),
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
         evtF bsegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8fac0) fc None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f744) fc None m (seg_rom bsegs)).
  Definition S_END : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evtF bsegs RNG (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) FPv x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x9027c) fc None m (seg_rom bsegs)).
  Definition S_HEAD (fuel : nat) : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i cnt l k : Z) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i)%Z -> (0 <= cnt)%Z -> (0 <= l)%Z -> (cnt + l <= INT_MAX)%Z ->
      implAM RNG (printf_loop OUT OUTFP fuel (sfx i) args (cnt + l)) st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt) FPv (Z_to_bv 64 (A + i)) x22 x23 x24 x25 (Z_to_bv 64 l) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8f6a8) fc None m (seg_rom bsegs)).
  Definition S_CONV : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (d : dir) (a : parg) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) (a :: args) ->
      match a with PA_g dd =>
        fpcall_stmt Fp B BS RB SINK TOPOK OUTFP
          (f128_of_d dd, d_w d, d_p d, (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z, d_t d)
      | _ => True end ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (1 <= i4 <= zlength fmt)%Z -> znth fmt (i4 - 1) = d_t d -> conv_type (d_t d) = Some (d_ty d) ->
      (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
      ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z ->
      (0 <= c <= INT_MAX)%Z ->
      implAM RNG (cnt' <- conv OUT OUTFP c d a ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) x12 x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fac0) fc None m (seg_rom bsegs)).
  Definition body_loc (BA n : Z) : Prop :=
    ((q + -392 <= BA /\ BA + n <= q + -368)
     \/ ((BA + n <= lo \/ q <= BA) /\ (BA + n <= Fp \/ Fp + 232 <= BA) /\ (BA + n <= B \/ B + BS <= BA)
         /\ BA + n <= 2^47))%Z.
  Definition S_TAIL : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at bsegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> body_loc BA (zlength body) -> (BA + zlength body < 2^64)%Z -> (zlength body <= INT_MAX)%Z ->
      (exists rb, rclean m0 rb /\ inreg rb BA (zlength body) /\ rrng RNG rb) -> rng RNG BA (zlength body) ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 626688)%Z -> (zlength prefix <= 2)%Z -> (68436 <= PFXA)%Z -> (PFXA + zlength prefix <= 68445)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      implAM RNG (cnt' <- conv_tail OUT c fl w p prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 (Z_to_bv 64 (BA + zlength body)) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8ff44) fc None m (seg_rom bsegs)).
  Definition tregs (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 t3 t4 t5 t6 : word) (i4 c w BA wq pq : Z) : bvmap 5 word :=
    mkR xra SPv gp tp t0 t1 t2 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 a4 a5 a6 a7
        s2 (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) s8 s9 (Z_to_bv 64 wq) (Z_to_bv 64 pq) t3 t4 t5 t6.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Definition tinv (m : word -> option byte) (st : St) (k i4 : Z) (args : list parg) (fuel : nat)
      (PFXA fl n pl pq BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte) : Prop :=
    finv m
    /\ rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) (Z_to_bv 64 (Z.land fl 73728)) (Z_to_bv 64 n) (Z_to_bv 64 pl) (Z_to_bv 64 (pl + pq)) (Z_to_bv 64 0) alo ahi j128)
    /\ rw_cells bsegs m (q + -392) [CB 24 digs]
    /\ rw_cells bsegs m (q + -368) [CB 256 pad]
    /\ SINK m st /\ rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] /\ (0 <= k)%Z
    /\ args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args
    /\ Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args)
    /\ bytes_at bsegs m BA (zb body) /\ Forall (fun c => 0 <= c < 256)%Z body /\ body_loc BA n /\ (BA + n < 2^64)%Z /\ n = zlength body
    /\ (exists rb, rclean m0 rb /\ inreg rb BA n /\ rrng RNG rb) /\ rng RNG BA n
    /\ (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) /\ Forall (fun c => 0 <= c < 256)%Z prefix
    /\ (0 <= PFXA)%Z /\ (PFXA + pl <= 626688)%Z /\ pl = zlength prefix /\ (pl <= 2)%Z /\ (68436 <= PFXA)%Z /\ (PFXA + pl <= 68445)%Z
    /\ (0 <= i4 <= zlength fmt)%Z /\ (0 <= fl < 131072)%Z /\ (0 <= n <= INT_MAX)%Z /\ (n <= pq)%Z /\ (pl + pq <= INT_MAX)%Z.
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    let rb := fresh "rb" in let RCb := fresh "RCb" in let IRb := fresh "IRb" in let RRb := fresh "RRb" in let RGb := fresh "RGb" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & (rb & RCb & IRb & RRb) & RGb & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & PFlo & PFhi & Hi4 & Hfl & HnI & Hnp & Hplp);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Ltac mk_tinv :=
    lazymatch goal with |- tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinv, body_loc;
      split; [mk_finv|];
      split; [unfold lo_cells, ssp_guard; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [first [assumption | reflexivity | lia | zl] |];
      split; [match goal with H : rclean m0 ?r, H2 : inreg ?r _ _, H3 : rrng _ ?r |- _ => exists r; split; [exact H| split; [exact H2| exact H3]] end |];
      split; [assumption|];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.
  Definition S_T6 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x90160) fc None m (seg_rom bsegs)).
  Definition S_T5 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x90144) fc None m (seg_rom bsegs)).
  Definition S_T4 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x900c0) fc None m (seg_rom bsegs)).
  Definition S_T3 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x90038) fc None m (seg_rom bsegs)).
  Definition S_T2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x9001c) fc None m (seg_rom bsegs)).
  Definition S_T1 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      Z.land fl 73728 = 0%Z ->
      implAM RNG (mpad OUT 32 wq (pl + pq) fl ;;; OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0x8ff9c) fc None m (seg_rom bsegs)).
  Definition S_INTC2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at bsegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 626688)%Z -> (zlength prefix <= 2)%Z -> (68436 <= PFXA)%Z -> (PFXA + zlength prefix <= 68445)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      (0 <= argi < 2^64)%Z ->
      implAM RNG (cnt' <- (if ((argi =? 0) && (p =? 0))%Z then conv_tail OUT c fl w p prefix []
                            else conv_tail OUT c fl w (Z.max p (zlength body + (if (argi =? 0)%Z then 1 else 0))) prefix body) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8ff0c) fc None m (seg_rom bsegs)).
  Definition S_INTC : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at bsegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 626688)%Z -> (zlength prefix <= 2)%Z -> (68436 <= PFXA)%Z -> (PFXA + zlength prefix <= 68445)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= argi < 2^64)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp argi prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fef4) fc None m (seg_rom bsegs)).
  Definition dloop_post (x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : bv 32) (x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (xq : Z) (W : list Z) (m' : word -> option byte),
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 xq) (Z_to_bv 64 (q + -392 + (j - zlength W))) a2 a3
                    (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength W))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8fedc) fc None m' (seg_rom bsegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength W)) ds ++ zb W ++ skipn (Z.to_nat j) ds)]
      /\ (1 <= xq <= 9)%Z /\ dec_digits x = (48 + xq)%Z :: W /\ (zlength W + 1 <= j)%Z.
  Definition S_DLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv bsegs m -> rw_cells bsegs m (q + -392) [CB 24 ds] ->
      (10 <= x < 2^64)%Z -> (zlength (dec_digits x) <= j <= 24)%Z -> x11 = Z_to_bv 64 (q + -392 + j) ->
      evtF bsegs RNG (dloop_post x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) x11 x12 x13
                 (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fea4) fc None m (seg_rom bsegs)).
  Definition S_FMTU2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x14 x15 x16 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x d jj : Z) (W prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 pre pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 (pre ++ zb W)] -> zlength pre = jj -> (1 <= jj)%Z ->
      ((d = 0 /\ W = [] /\ dec_digits x = []) \/ (1 <= d <= 9 /\ dec_digits x = (48 + d) :: W))%Z ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 626688)%Z -> (zlength prefix <= 2)%Z -> (68436 <= PFXA)%Z -> (PFXA + zlength prefix <= 68445)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 d) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 (q + -392 + jj)) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fedc) fc None m (seg_rom bsegs)).
  Definition S_FMTU : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x15 x16 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x : Z) (prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv bsegs m' -> bytes_at bsegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 626688)%Z -> (zlength prefix <= 2)%Z -> (68436 <= PFXA)%Z -> (PFXA + zlength prefix <= 68445)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 x) x11 x12 x13 (Z_to_bv 64 10) x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fe94) fc None m (seg_rom bsegs)).
  Definition S_CV_D : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (-2^31 <= i < 2^31)%Z ->
      implAM RNG (cnt' <- (let '(argi, prefix) :=
                               (if INTMAX_MAX <? i mod 2^64 then ((- (i mod 2^64)) mod 2^64, [45])
                                else if negb (Z.land fl MARK_POS =? 0) then (i mod 2^64, [43])
                                else if negb (Z.land fl PAD_POS =? 0) then (i mod 2^64, [32])
                                else (i mod 2^64, []))%Z in
                            conv_int OUT c fl w p xp argi prefix (dec_digits argi)) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fb90) fc None m (seg_rom bsegs)).
  Definition S_CV_U : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^32)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp u [] (dec_digits u) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fcc8) fc None m (seg_rom bsegs)).
  Definition xloop_post (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : bv 32) (l x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (m' : word -> option byte),
      let H := hex_digits l x in
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 l) a2 a3 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength H))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0x8fd80) fc None m' (seg_rom bsegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength H)) ds ++ zb H ++ skipn (Z.to_nat j) ds)]
      /\ (zlength H <= j)%Z.
  Definition S_XLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (l x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv bsegs m -> rw_cells bsegs m (q + -392) [CB 24 ds] ->
      (0 < x < 2^64)%Z -> (l = 0 \/ l = 32)%Z -> (zlength (hex_digits l x) <= j <= 24)%Z -> x23 = Z_to_bv 64 (q + -392 + j) ->
      evtF bsegs RNG (xloop_post x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc l x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) (Z_to_bv 64 l) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fd58) fc None m (seg_rom bsegs)).
  Definition S_CV_X : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u t : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^32)%Z -> (t = 120 \/ t = 88)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp u
                              (if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0) then (if t =? 120 then [48; 120] else [48; 88]) else [])%Z
                              (hex_digits (Z.land t 32) u) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fd40) fc None m (seg_rom bsegs)).
  Definition S_CV_S : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 P) ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at bsegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> (0 < P)%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (P + zlength s + 1 <= 2^47)%Z ->
      rng RNG P (zlength s + 1 + zlength slack) ->
      (exists r, rclean m0 r /\ inreg r P (zlength s + 1 + zlength slack) /\ rrng RNG r) ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      implAM RNG (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fbd8) fc None m (seg_rom bsegs)).
  Definition S_CV_FP : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (y t : Z)
           (pfx s2s za pl plp : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (lo64 y)) (Z_to_bv 64 (hi64 y)) j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells bsegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      fpcall_stmt Fp B BS RB SINK TOPOK OUTFP (y, w, p, fl, t) ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= y < 2^128)%Z -> conv_type t = Some T_DBL ->
      implAM RNG (cnt' <- (if xp && (p <? 0) then munr
                            else if (1 <? w) || (2^20 <=? p) then munr
                            else r <- OUTFP y w p fl t ;; if (r <? 0) || (INT_MAX - c <? r) then munr else mret (c + r))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0x8fb40) fc None m (seg_rom bsegs)).
  Definition POST1 : Z -> machine_state -> Prop :=
    fun r ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               F (ret_pc ra) fc0 None m' (seg_rom bsegs)
      /\ munch [(lo, q)] m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo q
      /\ ssp_cells m' canary.
  Definition S_EXIT1 : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      (0 <= r < 2^64)%Z ->
      evtF bsegs RNG (POST1 r)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0x903d4) fc0 None m (seg_rom bsegs)).
  Definition S_P1 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells bsegs m (q + -392) [CB 24 digs] ->
      rw_cells bsegs m (q + -368) [CB 256 pad] ->
      pass1_ok fmt = true ->
      evtF bsegs RNG (POST1 0)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 A) x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0x8f6a8) fc0 None m (seg_rom bsegs)).
  Definition S_PRO : Prop :=
    forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (f : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      stk bsegs m0 lo q -> mem_inv bsegs m0 -> bytes_at bsegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      (0 <= f < 2^64)%Z ->
      (forall (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte) (a0 a1 a2 a3 : word),
         finv m -> munch [(q + -544, q)]%Z m0 m ->
         rw_cells bsegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells bsegs m (q + -392) [CB 24 digs] ->
         rw_cells bsegs m (q + -368) [CB 256 pad] ->
         evtF bsegs RNG Q
           (MS (mkR ra SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 nlt x15 x16 x17
                    s2e (Z_to_bv 64 0) (Z_to_bv 64 f) (Z_to_bv 64 A) s6e s7e s8e s9e (Z_to_bv 64 0) s11e x28 x29 x30 x31)
               F (Z_to_bv 64 0x8f6a8) fc0 None m (seg_rom bsegs))) ->
      evtF bsegs RNG Q
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 f) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 0x8f5f8) fc0 None m0 (seg_rom bsegs)).
End PrintfCore.
End CANSEC3.
End F_printf_core_common.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog.
Module F_stdio_exit.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
Import C8_2.F_stdio_write C8_2.F_stdout_write C8_2.F_fwritex_stdout.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BothExit.
Import BothExit.AExit.
Import C8_2.AExit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ITreeA StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma bv_eqb_refl : forall {n} (x : bv n), bv_eqb x x = true.
Proof using . ltac2:(PinC.pin_clear []). intros n x. unfold bv_eqb. apply Z.eqb_refl. Qed.
End CANSEC1.
Ltac if_refl :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if bv_eqb ?x ?x then _ else _) _ _ _ _) => rewrite (bv_eqb_refl x); cbv iota
  end.
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.
Ltac raise_high :=
  repeat match goal with H : rw_cells bsegs _ ?A _ |- _ =>
    lazymatch A with Zpos _ => idtac | _ => fail end;
    lazymatch eval vm_compute in (0x5e7000 <=? A)%Z with true => idtac | false => fail end;
    move H at bottom;
    lazymatch type of H with ?T => change T with (sf_hide T) in H end
  end; sf_unhide.
Ltac hstep := raise_high; step.
Section CANSEC2.
Context {rc : runConstT}.
Section StdioExit.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis set_get : forall s, set_so (get_so s) s = s.
  Theorem stdio_exit_proof : stdio_exit_spec_stmt2 get_so set_so.
  Proof using St get_so set_so get_set set_set set_get. ltac2:(PinC.pin_clear [@St; @get_so; @set_so; @get_set;
    @set_set; @set_get]).
    unfold stdio_exit_spec_stmt2. intros until tm1. intros ST LIBC OFL SIN SINF SOUT SERR SOF SEF GOT GUARD MI -> LO GLO RSTK RIMG RG0 SP47.
    unfold GLOBALS_TOP, got_ssp, ssp_guard, RSTDIN, stdin_cells in *.
    destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
    destruct SEF as (eflags & emode & ee & ewend & etail & EFC).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    remember (get_so s) as so eqn:ESO.
    pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, 0x9e060); (RSTDOUT_BUF, 0x5f55a0)]%Z m) as MU.
    pose proof (wmono_refl bsegs m) as WM.
    assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
    { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
      destruct (Z.eq_dec i 6) as [->|NE].
      - pose proof (f_equal (fun z => Z.testbit z 6) FL72) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
        change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 72 6) with true in T. exact T.
      - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
        destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    assert (LTB : length (to_bytes (so_buf so)) = length (so_buf so)) by (unfold to_bytes; apply length_map).
    unfold file_cells in FC, EFC.
    unfold stdout_exit_flush. apply (implAM_rdso get_so). rewrite <- ESO.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    carve_frame 16%nat ST.
    do 4 hstep.
    carve_frame 16%nat ST.
    hstep. hstep. fix_lit_store. do 5 hstep.
    do 3 hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true.
    hstep.
    do 5 hstep.
    release_frame FR0 ST (bv_unsigned sp + -16).
    hstep. hstep. if_false.
    hstep. hstep. hstep. if_false.
    hstep. hstep. if_lit.
    hstep. hstep. hstep. if_lit.
    hstep. hstep. hstep. if_lit.
    hstep. hstep. hstep. if_false.
    hstep. hstep. if_lit.
    hstep. hstep.
    destruct (0 <? zlength (so_buf so)) eqn:CF.
    -
      pose proof (proj1 (Z.ltb_lt _ _) CF) as CF'.
      assert (ACT : so_active so = true).
      { destruct (so_active so) eqn:E; [reflexivity|]. exfalso. rewrite (INACT eq_refl) in CF'. unfold zlength in CF'. cbn in CF'. clear - CF'. lia. }
      rewrite ACT in FC |- *.
      hstep. if_cases Hq; zify_cond Hq. 1:{ exfalso. unfold zlength in *. clear - Hq CF'. lia. }
      do 4 hstep. hstep.
      rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
      replace (Z_to_bv 64 (if so_first so then 586504 else 583940) : word) with (Z_to_bv 64 (wfn_of (get_so s)) : word)
        by (rewrite <- ESO; reflexivity).
      apply evtF_done.
      eapply implAM_post_evt'.
      { eapply (stdout_writefn_spec get_so set_so get_set set_set) with (lo := lo) (S := 0) (s := []) (flags := flags) (mode := mode) (tail := tail) (canary := guard);
          [ rewrite <- ESO; exact ACT
          | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite <- ESO; exact FC
          | exact FL64
          | rewrite <- ESO; eapply CB_prefix_bytes_at; [exact BUF| rewrite LTB; exact BUFP]
          | rewrite <- ESO; exact BUFL
          | apply bytes_at_nil; clear; lia
          | reflexivity | reflexivity | reflexivity
          | rewrite ESP; exact ST | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | exact GLO
          | split; [exact GOT | exact GUARD] | exact MI
          | clear; lia | unfold zlength; cbn; clear; lia
          | left; reflexivity
          | rewrite ESP; eapply rng_sub'; [exact RSTK | clear - LO RSP; lia] | apply (rng0_use _ _ RG0); clear; lia | exact RIMG
          | rewrite ESP; clear - SP47; lia | unfold zlength; cbn; clear; lia ]. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      rewrite ESP in MU2, ST2. unfold STDOUT_WRITE_DEPTH in MU2. rewrite <- ESO in FC2 |- *.
      rewrite (ret_pc_even 585620) by (cbn; lia).
      transport_after_call bsegs m1 m2 MU2 WM2.
      unfold stdout_cells, file_cells in FC2.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. if_lit.
      hstep. hstep. hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. hstep.
      release_frame FR ST2 (bv_unsigned sp).
      apply evtF_done. unfold stdio_exit_post.
      do 15 eexists. exists (so_after so). eexists.
      split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI2|]. split; [exact ST2|].
      split; [reflexivity|].
      split.
      { unfold stdout_file. exists flags, mode, tail, bufbytes.
        unfold stdout_cells, wfn_of, lbf_of in FC2 |- *. cbn [so_active so_buf so_first so_lbf_nl so_after] in FC2 |- *.
        split; [exact FC2|]. split; [exact FL72|]. split; [exact BUF|]. split; [reflexivity|].
        split; [unfold zlength; cbn; clear; lia|]. intros X; discriminate X. }
      split; [reflexivity|].
      split; [exists eflags, emode, ee, ewend, etail; exact EFC|].
      destruct SSP2 as [GOT2 GUARD2]. split; [exact GOT2 | exact GUARD2].
    -
      pose proof (proj1 (Z.ltb_ge _ _) CF) as CF'.
      assert (E0 : so_buf so = []).
      { destruct (so_buf so); [reflexivity|]. exfalso. unfold zlength in CF'. cbn [length] in CF'. clear - CF'. lia. }
      rewrite E0 in *. unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r.
      unfold zlength in FC. cbn [length Z.of_nat] in FC. rewrite Z.add_0_r in FC.
      hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. if_lit.
      hstep. hstep. hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. hstep.
      release_frame FR ST (bv_unsigned sp).
      apply evtF_done. apply implAM_ret. apply evtF_done. unfold stdio_exit_post.
      do 15 eexists. exists so. eexists.
      split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
      split; [rewrite ESO, set_get; reflexivity|].
      split.
      { unfold stdout_file. exists flags, mode, tail, bufbytes. rewrite E0. unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r.
        split; [exact FC|]. split; [exact FL72|]. split; [exact BUF|]. split; [reflexivity|].
        split; [clear; lia|]. intros _; reflexivity. }
      split; [exact E0|].
      split; [exists eflags, emode, ee, ewend, etail; exact EFC|].
      split; [exact GOT | exact GUARD].
  Qed.
End StdioExit.
End CANSEC2.
End F_stdio_exit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BothOutputAndExit.
Local Ltac BothOutputAndExit.F_module_dtor.hstep ::= BothOutputAndExit.F_module_dtor.hstep_of_f_module_dtor_2.
Module F_module_dtor.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF C8_1.F_memset.
Import BothExit.AExit.
Import C8_2.AExit C8_3.F_stdio_exit.
Import BothExit.AF_atexit.
Import C8_2.AF_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StrwF SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import BothOutputAndExit.F_module_dtor.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation mem := (word -> option byte).
Ltac sort_lits :=
  repeat (match goal with H : rw_cells bsegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells bsegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Ltac hstep := sort_lits; zstep; fix_lit_store.
Ltac astep := hstep; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := repeat (tryif at_pc p then fail else astep).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Ltac hstep_of_c8_3 := zstep; fix_lit_store.
Local Ltac hstep ::= hstep_of_c8_3.
End F_module_dtor.
Local Ltac C8_3.F_module_dtor.hstep ::= F_module_dtor.hstep_of_c8_3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ProgramModel ProgA
  AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
Module ADriver_iface.
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image
  MachineStepsAndNumberGoals SysStep ITree Nodes Decode Arr FP.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad STree Stdio
  Driver AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio Driver
  ProgramModel.Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
Import BothExit.AExit.
Import C8_2.AExit.
Import BothOutputAndExit.F_module_dtor.
Import C8_3.F_module_dtor.
Export BothExit.AF_atexit.
Export C8_2.AF_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma aexit_from_aat_exit : forall (FOE : funcs_on_exit_specA_stmt) code (s : APS) RNG ms (Q : Empty_set -> APS -> footprint -> machine_state -> Prop),
  aat_exit code s RNG ms -> implMA RNG (exit_model (ioA AAllocAsan) code) s Q ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros FOE code s RNG ms Q H.
  destruct H as (ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
                 s2 & s3 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & t &
                 cdt & thr & sec & tm1 & dso & guard & -> & H).
  destruct H as (PRE & ST & TID & EXL & LIBC & ATX & COV & GF & FA & FINZ & GCX & DSO
                 & OFL & SIN & SINF & SOU & SEU & SOF & SEF & GG & GU & MI & Htp & Ha0 & Ht & LO & KH & RSTK & RIMG & RW & RG0 & SP47).
  unfold implMA. change (ioA AAllocAsan) with (io_S (St := APS) aps_so aset_so).
  eapply implF_epost_mono.
  - eapply (aexit_spec_closed aps_so aset_so aps_get_set' aps_set_set' aps_set_get' FOE RNG s (fun (e : Empty_set) _ _ => match e with end));
      first [exact PRE | exact ST | exact MI | exact Htp | exact Ha0 | exact Ht | exact LO | exact KH | exact RSTK | exact RW | exact RG0 | exact SP47
            | eassumption ].
  - intros [e ?] RNG' ms'. destruct e.
Qed.
Lemma atarget_alloc_init_spec : forall RNG (bitmap : Z) (s : APS)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  implMA RNG (alloc_initA AAllocAsan bitmap) s
        (fun _ s' RNG' ms' => RNG' = RNG /\ s' = s /\
           ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom bsegs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ATARGET_ALLOC_INIT) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold alloc_initA, ProgramModel.Adapter.target_alloc_init, ATARGET_ALLOC_INIT. apply implMA_ret.
  step. apply evtF_done. repeat split; reflexivity.
Qed.
Lemma atarget_alloc_count_spec : forall RNG (s : APS)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  implMA RNG (alloc_countA AAllocAsan) s
        (fun r s' RNG' ms' => RNG' = RNG /\ s' = s /\ r = 0 /\
           ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom bsegs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ATARGET_ALLOC_COUNT) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold alloc_countA, ProgramModel.Adapter.target_alloc_count, ATARGET_ALLOC_COUNT. apply implMA_ret.
  step. step. apply evtF_done. repeat split; reflexivity.
Qed.
End CANSEC1.
End ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Keeps.
Module AD_kit.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image SysStep ITree Nodes
  Decode Arr FP Bytes InitMem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP Bytes InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree Stdio Driver AsanCtrl AsanEmbed AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition dcli (CI : list (Z * Z)) (LB : list ablock) (SP : Z) (a : Z) : Prop :=
  aclient_addr CI LB SP a \/ (shad ATOP <= a < shad SP).
Lemma magree_of_dpost : forall CI LB SP m m',
  aheap_pres CI LB SP m m' -> astk_shadow_pres SP m m' -> magree bsegs (dcli CI LB SP) m m'.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @m; @m']).
  intros CI LB SP m m' HP HS a Ha [Hc | Hs].
  - apply HP; assumption.
  - pose proof (HS a Hs) as E. split; [exact E|]. unfold wview, mrd. rewrite E. auto.
Qed.
Lemma dcli_weaken : forall CI LB LB' SP SP' a,
  dcli CI LB' SP' a -> SP <= SP' -> SP' <= 2^47 -> SP mod 8 = 0 -> (forall b, In b LB' -> In b LB) -> dcli CI LB SP a.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros CI LB LB' SP SP' a H HS HS' H8 HL. destruct H as [H | H].
  - left. revert H. unfold aclient_addr, in_block, in_fake. intros [X|[X|[(b & Hb & R)|(a' & X & E)]]].
    + left; lia. + right; left; exact X.
    + right; right; left. exists b. split; [apply HL; exact Hb| exact R].
    + right; right; right. exists a'. split; [| exact E].
      destruct X as [X|[X|(c & A & n & Hin & R)]]; [left; lia| right; left; exact X| right; right].
      exists c, A, n. split; [apply HL; exact Hin| exact R].
  -
    left. right; right; right. exists (8 * (a - ASHOFF)). split.
    + left. rewrite !shad_div in *. unfold ASHOFF in *. atop_facts. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
    + rewrite shad_div. unfold ASHOFF. rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.
Section Transport.
  Variable P : Z -> Prop.
  Variables (m m' : amem).
  Hypothesis AG : magree bsegs P m m'.
  Lemma stdout_file_magree : forall so, (forall a, (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024) -> P a) ->
    stdout_file m so -> stdout_file m' so.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros so HP (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| split; [exact F4| split; [exact F5| exact F6]]]]].
    - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. apply HP. left. cbn in Ha. lia.
    - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. apply HP. right. cbn in Ha. lia.
  Qed.
  Lemma shadow_bytes_magree : forall s1 s2 f, (forall a, s1 <= a < s2 -> P a) -> shadow_bytes m s1 s2 f -> shadow_bytes m' s1 s2 f.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG; @f; @B]).
    intros s1 s2 f HP SB. pose proof SB as (A & B & _). eapply shadow_bytes_agree; [exact SB|].
    intros s Hs. destruct (AG s ltac:(lia) ltac:(apply HP; lia)) as [E _]. exact E.
  Qed.
  Lemma unpoisoned_magree : forall lo hi, (forall a, shad lo <= a <= shad (hi - 1) -> P a) -> 0 <= lo -> hi <= KEND ->
    unpoisoned m lo hi -> unpoisoned m' lo hi.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros lo hi HP H0 H1 U. eapply unpoisoned_agree; [exact U|].
    intros s Hs. destruct (AG s ltac:(rewrite !shad_div in Hs; unfold ASHOFF, KEND in *; Z.div_mod_to_equations; lia) ltac:(apply HP; lia)) as [E _]. exact E.
  Qed.
  Lemma rclean_magree : forall r, (forall a, shad (r_rlo r) <= a < shad (r_rhi r) -> P a) -> rclean m r -> rclean m' r.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros r HP [(U & HL & W & AB) LT]. pose proof HL as (H1 & H2 & H3 & H4 & H5 & H6). split; [| exact LT].
    split; [| split; [exact HL| split; [| exact AB]]].
    - eapply unpoisoned_magree; [| lia | unfold KEND in *; lia | exact U].
      intros a Ha. apply HP. pose proof (shad_mono (r_rlo r) (r_lo r) H1). pose proof (shad_mono (r_hi r - 1) (r_rhi r - 1) ltac:(lia)).
      assert (shad (r_rhi r - 1) < shad (r_rhi r)) by (rewrite !shad_div; Z.div_mod_to_equations; lia). lia.
    - eapply wr_at_magree; [exact AG| exact W|]. intros a Ha. apply HP. lia.
  Qed.
  Lemma rodata_sh0_magree : (forall a, shad 0x10000 <= a < shad Symbols.AsanUbsan.s__ZN6__lsanL16kStdSuppressionsE_pd ->
    P a) -> rodata_sh0 m -> rodata_sh0 m'.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros HP [SB W]. split; [eapply shadow_bytes_magree; [exact HP| exact SB]|].
    eapply wr_at_magree; [exact AG| exact W|]. intros a Ha. apply HP. lia.
  Qed.
  Lemma harness_invA_magree :
    (forall a, (0x7fffc1fc <= a < 0x7fffc27c \/ 0x7fffc29c <= a < 0x7fffc49c \/ 0x7fffc51c <= a < 0x7fffc52c) -> P a) ->
    harness_invA m -> harness_invA m'.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros HP (S1 & S2 & S3). split; [| split].
    - eapply shadow_bytes_magree; [| exact S1]. intros a Ha. apply HP. rewrite !shad_div in Ha. unfold ASHOFF in Ha. lia.
    - eapply shadow_bytes_magree; [| exact S2]. intros a Ha. apply HP. rewrite !shad_div in Ha. unfold ASHOFF in Ha. lia.
    - eapply shadow_bytes_magree; [| exact S3]. intros a Ha. apply HP. rewrite !shad_div in Ha. unfold ASHOFF in Ha. lia.
  Qed.
End Transport.
Lemma RSTDOUT_eq : RSTDOUT = Symbols.AsanUbsan.s___stdout_FILE. Proof using . ltac2:(PinC.pin_clear []). reflexivity.
  Qed.
Lemma RSTDOUT_BUF_eq : RSTDOUT_BUF = 0x5f51a0. Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Section Relro.
  Variable AI : AMallocIface.
  Lemma relro_C8 : forall L RNG st LB m A v,
    AHEAP AI L RNG st LB m -> ARELRO_LO <= A -> A + 8 <= ARELRO_HI ->
    rw_bytes_b bsegs A (le8 (Z_to_bv 64 v)) = true ->
    rw_cells bsegs m A [C8 (Z_to_bv 64 v)].
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI; @m]).
    intros L RNG st LB m A v AH HLO HHI HB. pose proof (AI_relro AI L RNG st LB m AH) as R.
    eapply rw_cells_recast; [apply (rw_cells_image0 bsegs m A (le8 (Z_to_bv 64 v)));
      [ intros a Ha; rewrite <- (Z_to_bv_bv_unsigned a); apply R; rewrite length_le8 in Ha; lia
      | exact HB | unfold ARELRO_LO in *; lia | rewrite length_le8; unfold ARELRO_HI in *; lia ]
      | cbn; split; exact I | reflexivity | reflexivity].
  Qed.
  Lemma drv_got_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m ->
    rw_cells bsegs m AGOT_STDERRP [C8 (Z_to_bv 64 ASTDERRP)]
    /\ rw_cells bsegs m ASTDERRP [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells bsegs m AGOT_FUZZ_INIT [C8 (Z_to_bv 64 AFUZZ_INIT)]
    /\ rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)].
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI; @m]).
    intros L RNG st LB m AH. unfold AGOT_STDERRP, ASTDERRP, AGOT_FUZZ_INIT, AFUZZ_INIT, got_ssp, ssp_guard.
    repeat match goal with |- _ /\ _ => split end;
      (eapply relro_C8; [exact AH | unfold ARELRO_LO; lia | unfold ARELRO_HI; lia | vm_compute; reflexivity]).
  Qed.
End Relro.
End CANSEC1.
Ltac sort_lits :=
  repeat (match goal with H : rw_cells bsegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells bsegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Section CANSEC2.
Context {rc : runConstT}.
Lemma land3_range : forall c, 0 <= c -> 0 <= Z.land c 3 <= 3.
Proof using . ltac2:(PinC.pin_clear []).
  intros c Hc. split; [apply Z.land_nonneg; lia|].
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (Z.ones 2) with 3. pose proof (Z.mod_pos_bound c 4 ltac:(lia)). change (2^2) with 4. lia.
Qed.
Lemma Forall_skipn' : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof using . ltac2:(PinC.pin_clear [@P]).
  intros A P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; cbn; [constructor|].
  inversion H; subst. apply IH. assumption.
Qed.
Lemma unsigned_wz_mod32 : forall r, bv_unsigned (Z_to_bv 64 r) mod 2^32 = r mod 2^32.
Proof using . ltac2:(PinC.pin_clear []).
  intros r. rewrite unsigned_lit_wrap. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.
Section ApsKeeps.
  Context {B : Type} (f : APS -> B).
  Hypothesis FSO : forall v s, f (aset_so v s) = f s.
  Lemma a_upd_so_k : forall g, keeps f (upd_so aps_so aset_so g).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros g. unfold upd_so. apply keeps_upd. intros s. apply
    FSO. Qed.
  Lemma a_rd_so_k : keeps f (rd_so (St:=APS) aps_so).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). unfold rd_so. keeps_tac. Qed.
  Lemma a_stdio_write_loop_k : forall fuel fd iov, keeps f (stdio_write_loop (St:=APS) fuel fd iov).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). induction fuel as [|fuel IH]; intros fd iov; cbn; keeps_tac. Qed.
  Lemma a_stdio_write_k : forall fd buf s, keeps f (stdio_write (St:=APS) fd buf s).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). intros fd buf s. unfold stdio_write. pose proof
    a_stdio_write_loop_k. keeps_tac. Qed.
  Lemma a_stdout_stdio_write_k : forall s, keeps f (stdout_stdio_write aps_so aset_so s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_stdio_write. pose proof a_rd_so_k.
    pose proof a_upd_so_k. pose proof a_stdio_write_k. keeps_tac. Qed.
  Lemma a_stdout_writefn_k : forall s, keeps f (stdout_writefn aps_so aset_so s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_writefn. pose proof a_rd_so_k.
    pose proof a_upd_so_k. pose proof a_stdout_stdio_write_k. keeps_tac. Qed.
  Lemma a_stdout_towrite_k : keeps f (stdout_towrite aps_so aset_so).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). unfold stdout_towrite. apply a_upd_so_k. Qed.
  Lemma a_stdout_fwritex_k : forall s, keeps f (stdout_fwritex aps_so aset_so s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_fwritex. pose proof a_rd_so_k.
    pose proof a_upd_so_k. pose proof a_stdout_writefn_k. pose proof a_stdout_towrite_k. keeps_tac. Qed.
  Lemma a_out_pieces_k : forall ps, keeps f (out_pieces aps_so aset_so ps).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). induction ps as [|p ps IH]; cbn; [apply keeps_ret|]. pose
    proof a_stdout_fwritex_k. keeps_tac. Qed.
  Lemma a_s_emit_k : forall v, keeps f (s_emit aps_so aset_so v).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros v. unfold s_emit, stdout_vprintf. pose proof
    a_stdout_towrite_k. pose proof a_out_pieces_k. keeps_tac. Qed.
End ApsKeeps.
Definition aps_mra (s : APS) : astate * list (Z * Z) * Z := (aps_m s, aps_resv s, aps_atop s).
Lemma s_emit_aps_mra : forall v, keeps aps_mra (s_emit aps_so aset_so v).
Proof using . ltac2:(PinC.pin_clear []). intros v. apply a_s_emit_k. intros; reflexivity. Qed.
Lemma implF_etall : forall {R} RNG (t : itree node (exc R)) (P : R -> Prop) (Q : R -> footprint -> machine_state -> Prop) ms,
  implS bsegs RNG t (epostF Q) ms -> tall P t ->
  implS bsegs RNG t (epostF (fun r RNG' ms' => Q r RNG' ms' /\ P r)) ms.
Proof using . ltac2:(PinC.pin_clear [@P]).
  intros R RNG t. revert RNG. induction t as [[|r]|n k IH]; cbn; intros RNG P Q ms H HP.
  - exact H.
  - eapply evtF_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp RNG' HF. apply IH; [apply Hk; exact HF| apply HP].
Qed.
Lemma implMA_keeps : forall {B A} (f : APS -> B) RNG (c : @Monad.M APS A) s Q ms,
  implMA RNG c s Q ms -> keeps f c -> implMA RNG c s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ f s' = f s) ms.
Proof using . ltac2:(PinC.pin_clear [@B; @f]).
  intros B A f RNG c s Q ms H K. unfold implMA in *.
  eapply implF_epost_mono; [eapply implF_etall; [exact H| apply K]|]. cbn. intros [a s'] RNG' ms' [HQ E]. split; [exact HQ| exact E].
Qed.
End CANSEC2.
End AD_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MonadX.
Module AD_ctx.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image SysStep ITree Nodes
  Decode Arr FP MonadX Bytes InitMem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
Import BothExit.AExit.
Import C8_2.AExit.
Import BothOutputAndExit.F_module_dtor.
Import C8_3.F_module_dtor.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma implMA_of_implAM : forall {A} RNG (c : @Monad.M APS A) (s : APS) (Q : A -> APS -> machine_state -> Prop) ms,
  implAM RNG c s Q ms -> implMA RNG c s (fun a s' RNG' ms' => RNG' = RNG /\ Q a s' ms') ms.
Proof using . ltac2:(PinC.pin_clear [@AG; @HP; @DRV_CI; @AI]). intros A RNG c s Q ms H. exact H. Qed.
Section CTX.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variables (usp : Z) (TID : Z).
  Variables (S0 S1 S2 S3 S4 S5 S6 S7 : word) (J8 : list byte).
  Definition ALO : Z := usp - 6144512.
  Definition AMFRAME (mm : amem) : Prop :=
    rw_cells bsegs mm (usp + -128) [CB 8 J8; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 (Z_to_bv 64 ASTAGE2_RET)].
  Definition ASTAT (mm : amem) : Prop :=
       rw_cells bsegs mm 0x5d49e8 [C4 (Z_to_bv 64 TID)]
    /\ rw_cells bsegs mm Symbols.AsanUbsan.s_exit_exit_lock [C4 (Z_to_bv 64 0)]
    /\ (exists cdt thr sec tm1, rw_cells bsegs mm Symbols.AsanUbsan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0);
      C4 tm1])
    /\ rw_cells bsegs mm Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs mm Symbols.AsanUbsan.s___do_fini___finalized [C1 (Z_to_bv 8 0)]
    /\ (exists dso, rw_cells bsegs mm Symbols.AsanUbsan.s___dso_handle [C8 dso])
    /\ rw_cells bsegs mm 0x5f5188 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs mm Symbols.AsanUbsan.s___stdin_used [C8 (Z_to_bv
      64 RSTDIN)]
    /\ rw_cells bsegs mm RSTDIN stdin_cells
    /\ rw_cells bsegs mm Symbols.AsanUbsan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells bsegs mm
      Symbols.AsanUbsan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells bsegs mm Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 [C4 (Z_to_bv 64 1)]
    /\ rw_cells bsegs mm Symbols.AsanUbsan.s____asan_globals_registered [C8 (Z_to_bv 64 1)]
    /\ rw_cells bsegs mm Symbols.AsanUbsan.Sec.s_bss_pf70 [C8 (Z_to_bv 64 0)]
    /\ gdesc mm Symbols.AsanUbsan.Sec.s_asan_globals Symbols.AsanUbsan.Sec.s_rodata_p10a40 0xd 0x20
      Symbols.AsanUbsan.Sec.s_rodata_pbccf Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc mm 0x9e1c0 Symbols.AsanUbsan.Sec.s_rodata_p10a60 0x17 0x40 0x1f793 Symbols.AsanUbsan.Sec.s_rodata_p109fb
      (2^64 - 1)
    /\ gdesc mm 0x9e200 Symbols.AsanUbsan.Sec.s_rodata_p10aa0 0xd 0x20 Symbols.AsanUbsan.Sec.s_rodata_pe41a
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc mm 0x9e240 Symbols.AsanUbsan.Sec.s_rodata_p10ac0 0x49 0x80 Symbols.AsanUbsan.Sec.s_rodata_p1018f
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc mm 0x9e280 Symbols.AsanUbsan.Sec.s_rodata_p10b40 0x45 0x80 Symbols.AsanUbsan.Sec.s_rodata_p448e
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc mm 0x9e2c0 Symbols.AsanUbsan.Sec.s_rodata_p10bc0 0x47 0x80 0x136f4 Symbols.AsanUbsan.Sec.s_rodata_p109fb
      (2^64 - 1)
    /\ gdesc mm 0x9e300 Symbols.AsanUbsan.Sec.s_rodata_p10c40 0x11 0x40 Symbols.AsanUbsan.Sec.s_rodata_pcc73
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc mm Symbols.AsanUbsan.Sec.s_asan_globals_p1c0 Symbols.AsanUbsan.Sec.s_rodata_p10c80 0x55 0x80
      Symbols.AsanUbsan.Sec.s_rodata_p844c Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc mm Symbols.AsanUbsan.Sec.s_asan_globals_p200 Symbols.AsanUbsan.s_crc_table 0x400 0x500
      Symbols.AsanUbsan.Sec.s_rodata_p552c Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
    /\ gdesc mm Symbols.AsanUbsan.Sec.s_asan_globals_p240 Symbols.AsanUbsan.s_crc_braid_table 0x1000 0x1400
      Symbols.AsanUbsan.Sec.s_rodata_p8453 Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
    /\ gdesc mm Symbols.AsanUbsan.Sec.s_asan_globals_p280 Symbols.AsanUbsan.Sec.s_rodata_p12600 0x80 0xa0
      Symbols.AsanUbsan.Sec.s_rodata_p5bd3 Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
    /\ (exists j, rw_cells bsegs mm 0x7fffc1a4 [CB 4 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1a8 [CB 8 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1b0 [CB 4 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1b4 [CB 16 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1c4 [CB 16 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1d4 [CB 16 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1e4 [CB 8 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1ec [CB 16 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc1fc [CB 160 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc29c [CB 640 j])
    /\ (exists j, rw_cells bsegs mm 0x7fffc51c [CB 20 j])
    /\ (exists j, rw_cells bsegs mm 0x8000bc30 [CB 88 j]).
  Definition astat_app (a : Z) : Prop :=
       (0x5d49e8 <= a < 0x5d49ec) \/ (Symbols.AsanUbsan.s_exit_exit_lock <= a < 0x5f4d08) \/ (Symbols.AsanUbsan.s___libc
         <= a < 0x5f4d30)
    \/ (Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE <= a < 0x1339a1) \/
      (Symbols.AsanUbsan.s___do_fini___finalized <= a < 0x9e491) \/ (Symbols.AsanUbsan.s___dso_handle <= a < 0x9b5d8)
    \/ (Symbols.AsanUbsan.s_ofl_lock <= a < 0x5f51a0) \/ (Symbols.AsanUbsan.s___stdin_used <= a < 0x9e158) \/ (0x9e068
      <= a < 0x9e0f8) \/ (Symbols.AsanUbsan.s___stdout_used <= a < 0x9e068) \/ (Symbols.AsanUbsan.s___stderr_used <= a <
      0x9df78)
    \/ (Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 <= a < 0x9f314) \/
      (Symbols.AsanUbsan.Sec.s_asan_globals <= a < 0x9e448) \/ (Symbols.AsanUbsan.Sec.s_bss_pf70 <= a < 0x9f3b8).
  Definition astat_sh (a : Z) : Prop :=
       (0x7fffc1a4 <= a < 0x7fffc1fc) \/ (0x7fffc1fc <= a < 0x7fffc51c) \/ (0x7fffc51c <= a < 0x7fffc530) \/ (0x8000bc30 <= a < 0x8000bc88).
  Definition astat_addr (a : Z) : Prop := astat_app a \/ astat_sh a.
  Lemma gdesc_magree : forall (P : Z -> Prop) m m' d b sz szr nm mn odr,
    magree bsegs P m m' -> (forall a, d <= a < d + 64 -> P a) -> gdesc m d b sz szr nm mn odr -> gdesc m' d b sz szr nm mn odr.
  Proof using . ltac2:(PinC.pin_clear [@m; @m'; @AG; @HP; @DRV_CI; @AI]).
    intros P m m' d b sz szr nm mn odr AG HP [G1 G2]. split.
    - eapply rw_cells_magree; [exact AG | exact G1 | intros a Ha; apply HP; cbn in Ha; lia].
    - eapply rw_cells_magree; [exact AG | exact G2 | intros a Ha; apply HP; cbn in Ha; lia].
  Qed.
  Lemma ASTAT_agree : forall (P : Z -> Prop) m m', magree bsegs P m m' -> (forall a, astat_addr a -> P a) -> ASTAT m -> ASTAT m'.
  Proof using TID. ltac2:(PinC.pin_clear [@TID; @m; @m'; @AG; @HP; @DRV_CI; @AI]).
    intros P m m' AG HP ST. unfold ASTAT in *.
    Ltac tr1 AG HP := eapply rw_cells_magree; [exact AG | eassumption | intros a Ha; apply HP; unfold astat_addr, astat_app, astat_sh; cbn in Ha; unfold RSTDIN in Ha; lia].
    Ltac tr_lock AG HP H :=
      lazymatch type of H with
      | _ /\ _ => let HcL := fresh "HcL" in let HcR := fresh "HcR" in destruct H as [HcL HcR]; split; [clear HcR; tr_lock AG HP HcL | clear HcL; tr_lock AG HP HcR]
      | exists _, _ => let j := fresh "j" in let HcE := fresh "HcE" in destruct H as [j HcE]; exists j; tr_lock AG HP HcE
      | gdesc _ _ _ _ _ _ _ _ => eapply gdesc_magree; [exact AG | intros a Ha; apply HP; unfold astat_addr, astat_app; lia | exact H]
      | _ => eapply rw_cells_magree; [exact AG | exact H | intros a Ha; apply HP; unfold astat_addr, astat_app, astat_sh; cbn in Ha; unfold RSTDIN in Ha; lia]
      end.
    tr_lock AG HP ST.
  Qed.
  Definition astring (mm : amem) (P : Z) (s : list Z) (slack : list byte) (r : region) : Prop :=
    bytes_at bsegs mm P (zb s ++ Z_to_bv 8 0 :: slack)
    /\ Forall (fun c => 0 < c < 256) s
    /\ ((- (P + zlength s + 1)) mod 8 <= zlength slack)
    /\ (zlength s <= 131071)
    /\ usp + 24 <= P
    /\ rclean mm r /\ inreg r P (zlength s + 1 + zlength slack) /\ usp + -128 <= r_rlo r.
  Lemma astring_facts : forall m P s slack r, astring m P s slack r ->
    usp + 24 <= P /\ P + zlength s + 1 + zlength slack <= r_hi r /\ r_lo r <= P /\ usp + -128 <= r_rlo r /\ r_rlo r <= r_lo r
    /\ r_hi r <= r_rhi r /\ r_rhi r <= 2^47 /\ 0 <= zlength slack /\ 0 <= zlength s <= 131071.
  Proof using usp. ltac2:(PinC.pin_clear [@usp; @m; @AG; @HP; @DRV_CI; @AI]).
    intros m P s slack r (BY & HF & SL & LEN & LO & RC & IR & RLO).
    pose proof (rclean_shclean _ _ RC) as (_ & HUL & _ & _). unfold hull64, KEND in HUL. unfold inreg in IR.
    unfold zlength in *. repeat split; lia.
  Qed.
  Lemma astring_magree : forall (P0 : Z -> Prop) m m' P s slack r,
    magree bsegs P0 m m' ->
    (forall a, usp + -128 <= a < 2^47 -> P0 a) -> (forall a, shad (usp + -128) <= a < shad (2^47) -> P0 a) ->
    astring m P s slack r -> astring m' P s slack r.
  Proof using usp. ltac2:(PinC.pin_clear [@usp; @m; @m'; @AG; @HP; @DRV_CI; @AI]).
    intros P0 m m' P s slack r AG H1 H2 AS. pose proof (astring_facts _ _ _ _ _ AS) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    destruct AS as (BY & HF & SL & LEN & LO & RC & IR & RLO).
    unfold astring. repeat match goal with |- _ /\ _ => split end; try assumption.
    - eapply bytes_at_magree; [exact AG | exact BY |]. intros a Ha. rewrite length_app, zb_length in Ha. cbn [length] in Ha. apply H1. unfold zlength in *. lia.
    - eapply rclean_magree; [exact AG | | exact RC]. intros a Ha. apply H2.
      pose proof (shad_mono (usp + -128) (r_rlo r) ltac:(lia)). pose proof (shad_mono (r_rhi r) (2^47) ltac:(lia)). lia.
  Qed.
  Variable RSTK : region.
  Hypothesis RSTK_lo : r_lo RSTK <= ALO.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Variable canary : word.
  Definition ABASE (so : stdout_st) (mm : amem) : Prop :=
    stk bsegs mm ALO (usp + -128) /\ mem_inv bsegs mm /\ AMFRAME mm /\ ASTAT mm
    /\ stderr_wfile0 mm /\ rw_cells bsegs mm ssp_guard [C8 canary]
    /\ atrun_cells0 mm /\ harness_invA mm /\ rodata_sh0 mm /\ rclean mm RSTK /\ rclean mm RBstdout
    /\ rclean mm RSTG
    /\ (exists errv, rw_cells bsegs mm (errno_addr (Z_to_bv 64 ATP)) [C4 errv])
    /\ stdout_file mm so.
  Lemma geo : ATOP <= ALO /\ ALO + 6144512 = usp /\ KHIGH <= ALO /\ usp + 24 <= 2^47 /\ usp mod 16 = 0.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]). unfold ALO, KHIGH in *. repeat split; lia. Qed.
  Lemma errno_addr_ATP : errno_addr (Z_to_bv 64 ATP) = 0x5d49ec.
  Proof using . ltac2:(PinC.pin_clear [@AG; @HP; @DRV_CI; @AI]). reflexivity. Qed.
  Section AfterCallee.
    Variables (LB : list ablock) (m m' : amem).
    Hypothesis HP : aheap_pres CI LB (usp + -128) m m'.
    Hypothesis HS : astk_shadow_pres (usp + -128) m m'.
    Hypothesis HLB : forall b, In b LB -> 0x5f7000 <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP.
    Let AG : magree bsegs (dcli CI LB (usp + -128)) m m' := magree_of_dpost _ _ _ _ _ HP HS.
    Lemma ci_drv : forall lo' hi' a, In (lo', hi') drv_img_ranges -> lo' <= a < hi' -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp DRV_CI LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @DRV_CI; @LB; @AG; @HP]). intros lo' hi' a
      Hin Ha. left. right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin| cbn; lia]. Qed.
    Lemma ci_drv_sh : forall lo' hi' a, In (lo', hi') drv_img_ranges -> shad lo' <= a < shad hi' -> lo' mod 8 = 0 -> hi' mod 8 = 0 -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp DRV_CI LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @DRV_CI; @LB; @AG; @HP]).
      intros lo' hi' a Hin Ha M1 M2. left. right; right; right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad].
      right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin|]. cbn. rewrite !shad_div in Ha. unfold ASHOFF in *. Z.div_mod_to_equations. lia.
    Qed.
    Lemma ci_drv_sh' : forall lo' hi' a, In (lo', hi') drv_img_ranges -> shad lo' <= a <= shad (hi' - 1) -> lo' mod 8 = 0 -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp DRV_CI LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @DRV_CI; @LB; @AG; @HP]).
      intros lo' hi' a Hin Ha M1. left. right; right; right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad].
      right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin|]. cbn. rewrite !shad_div in Ha. unfold ASHOFF in *. Z.div_mod_to_equations. lia.
    Qed.
    Lemma stack_dcli : forall a, usp + -128 <= a < 2^47 -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @LB; @AG; @HP; @DRV_CI]). intros a Ha. left. left.
      lia. Qed.
    Lemma stack_sh_dcli : forall RLO RHI a, ATOP <= RLO -> RHI <= KEND -> shad RLO <= a < shad RHI -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp USP16 USPLO LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @USP16; @USPLO; @LB; @AG; @HP;
      @DRV_CI]).
      intros RLO RHI a H1 H2 Ha. destruct (Z.lt_ge_cases a (shad (usp + -128))) as [LT|GE].
      - right. pose proof (shad_mono ATOP RLO H1). lia.
      - left. right; right; right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad]. left.
        rewrite !shad_div in *. unfold ASHOFF, KEND in *. Z.div_mod_to_equations. lia.
    Qed.
    Lemma ABASE_after_dpost : forall L RNG st LB' so, AHEAP AI L RNG st LB' m' -> mem_inv bsegs m' -> stk bsegs m' ALO (usp + -128) ->
      ABASE so m -> ABASE so m'.
    Proof using rc AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK RSTK_rlo USP16 USPLO USPHI DRV_CI canary LB m m' HP HS.
      ltac2:(PinC.pin_clear [@rc; @AI; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @RSTK; @RSTK_rlo;
      @USP16; @USPLO; @USPHI; @DRV_CI; @canary; @LB; @m; @m'; @HP; @HS; @AG]).
      intros L RNG st LB' so AH' MI' ST' (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] &
        SOF).
      pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof RSTK_rlo as RSC. atop_facts. unfold KHIGH in G3.
      split; [exact ST'|]. split; [exact MI'|].
      split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply stack_dcli; cbn in
        Ha; lia]. }
      split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a [Ha|Ha].
               - unfold astat_app in Ha. left. right; left.
                 Ltac tryr lo hi := lazymatch goal with Hx : (lo <= _ < _) |- _ => idtac end;
                   exists (lo, hi); split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear; tauto | cbn; lia].
                 repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end;
                   first [ tryr 0x5d49e8 0x5d49f0 | tryr Symbols.AsanUbsan.s_exit_exit_lock%Z 0x5f4d08 | tryr
                     Symbols.AsanUbsan.s___libc%Z 0x5f4d30 
                         | tryr Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE%Z 0x1339a1 | tryr
                           Symbols.AsanUbsan.s___do_fini___finalized%Z 0x9e491 | tryr Symbols.AsanUbsan.s___dso_handle%Z
                           0x9b5d8
                         | tryr Symbols.AsanUbsan.s_ofl_lock%Z 0x5f55d0 | tryr Symbols.AsanUbsan.s___stdin_used%Z
                           0x9e158 | tryr 0x9e068 0x9e0f8 | tryr Symbols.AsanUbsan.s___stdout_used%Z 0x9e068 |
                           tryr Symbols.AsanUbsan.s___stderr_used%Z 0x9df78
                         | tryr Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18%Z 0x9f314 | tryr
                           Symbols.AsanUbsan.Sec.s_asan_globals%Z 0x9e448 | tryr Symbols.AsanUbsan.Sec.s_bss_pf70%Z
                           0x9f3b8 ].
               - unfold astat_sh in Ha. destruct Ha as [Ha|[Ha|[Ha|Ha]]].
                 + apply (ci_drv_sh' Symbols.AsanUbsan.Sec.s_rodata_p10a40 0x20fe0); [unfold drv_img_ranges; cbn; clear;
                   tauto | rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity].
                 + apply (ci_drv_sh' Symbols.AsanUbsan.s_crc_table 0x228e0); [unfold drv_img_ranges; cbn; clear; tauto |
                   rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity].
                 + apply (ci_drv_sh' Symbols.AsanUbsan.Sec.s_rodata_p12600 0x22980); [unfold drv_img_ranges; cbn; clear;
                   tauto | rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity].
                 + apply (ci_drv_sh' Symbols.AsanUbsan.Sec.s_asan_globals 0x9e448); [unfold drv_img_ranges; cbn; clear;
                   tauto | rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity]. }
      split. { destruct SE as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [|
        exact HR].
               eapply rw_cells_magree; [exact AG| exact Hc|]. intros a Ha. apply (ci_drv RSTDERR (RSTDERR + 232));
                 [unfold drv_img_ranges; cbn; clear; tauto| cbn in Ha; lia]. }
      split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply (ci_drv
        Symbols.AsanUbsan.s___stack_chk_guard 0x5f4ad8); [unfold
        drv_img_ranges; cbn; clear; tauto| unfold ssp_guard in Ha; cbn in Ha; lia]. }
      split. { unfold atrun_cells0 in *. destruct TR as (TR & TI & TX & (cdt & thr & sec & tm1 & TL)). split.
                 - eapply rw_cells_magree; [exact AG| exact TR| intros a Ha; apply (ci_drv
                   Symbols.AsanUbsan.s_target_run_initialized 0x5d4170); [unfold
                   drv_img_ranges; cbn; clear; tauto| unfold AINIT_FLAG in Ha; cbn in Ha; lia]].
                 - split. { eapply rw_cells_magree; [exact AG| exact TI| intros a Ha; apply (ci_drv
                   Symbols.AsanUbsan.s_target_run_initialized 0x5d4170);
                   [unfold drv_img_ranges; cbn; clear; tauto| unfold AAEF_INCB in Ha; cbn in Ha; lia]]. }
                   split. { eapply atx_cells1w_agree; [exact AG| | exact TX]. intros a Ha. apply (ci_drv
                     Symbols.AsanUbsan.s_finished_atexit
                     0x5f4d00); [unfold drv_img_ranges; cbn; clear; tauto| unfold atx_addrA, AATX, AATX_N in Ha; lia]. }
                   exists cdt, thr, sec, tm1. eapply rw_cells_magree; [exact AG| exact TL| intros a Ha; apply (ci_drv
                     Symbols.AsanUbsan.s___libc 0x5f4d30); [unfold drv_img_ranges; cbn; clear; tauto| unfold ALIBC in
                       Ha; cbn in Ha;
                     lia]]. }
      split.
      { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha.
        destruct (Z.lt_ge_cases a 0x7fffc51c);
          [ apply (ci_drv_sh Symbols.AsanUbsan.s_crc_table 0x228e0); [unfold drv_img_ranges; cbn; clear; tauto| rewrite
            !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity]
          | apply (ci_drv_sh Symbols.AsanUbsan.Sec.s_rodata_p12600 0x22980); [unfold drv_img_ranges; cbn; clear; tauto|
            rewrite !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity] ]. }
      split. { eapply rodata_sh0_magree; [exact AG| | exact ROD]. intros a Ha. apply (ci_drv_sh 0x10000 0x20cc0); [left;
        reflexivity| exact Ha| reflexivity| reflexivity]. }
      split. { eapply rclean_magree; [exact AG| | exact RCS]. intros a Ha. destruct RCS as [(_ & HL64 & _) _]. unfold
        hull64 in HL64.
               apply (stack_sh_dcli (r_rlo RSTK) (r_rhi RSTK)); [atop_facts; lia| lia| exact Ha]. }
      split. { eapply rclean_magree; [exact AG| | exact RCB]. intros a Ha. unfold RBstdout in Ha. cbn [r_rlo r_rhi] in
        Ha.
               apply (ci_drv_sh Symbols.AsanUbsan.s_ofl_lock 0x5f55d0); [unfold drv_img_ranges; cbn; clear; tauto| |
                 reflexivity
                 | reflexivity].
               rewrite !shad_div in *. unfold ASHOFF in *. lia. }
      split. { eapply rclean_magree; [exact AG| | exact RSG]. intros a Ha. unfold RSTG in Ha. cbn [r_rlo r_rhi] in Ha.
               apply (ci_drv_sh 0x5c4140 0x5d4180); [unfold drv_img_ranges; cbn; clear; tauto| | reflexivity
                 | reflexivity].
               rewrite !shad_div in *. unfold ASHOFF in *. lia. }
      split. { exists errv. eapply rw_cells_magree; [exact AG| exact ERR|]. intros a' Ha'. rewrite errno_addr_ATP in
        Ha'. cbn in Ha'.
               apply (ci_drv 0x5d49e8 0x5d49f0); [unfold drv_img_ranges; cbn; clear; tauto| lia]. }
      eapply stdout_file_magree; [exact AG| | exact SOF]. intros a [Ha|Ha].
      - apply (ci_drv RSTDOUT (RSTDOUT + 232)); [unfold drv_img_ranges; cbn; clear; tauto| exact Ha].
      - apply (ci_drv Symbols.AsanUbsan.s_ofl_lock 0x5f55d0); [unfold drv_img_ranges; cbn; clear; tauto| cbn in Ha |- *;
        lia].
    Qed.
    Lemma astring_after_dpost : forall P str slack r, astring m P str slack r -> astring m' P str slack r.
    Proof using rc AI usp USP16 USPLO USPHI LB m m' HP HS. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @USP16; @USPLO;
      @USPHI; @LB; @m; @m'; @HP; @HS; @AG; @DRV_CI]).
      intros P str slack r AS. eapply astring_magree; [exact AG| | | exact AS].
      - intros a Ha. apply stack_dcli. lia.
      - intros a Ha. pose proof geo as (G1 & _). apply (stack_sh_dcli (usp + -128) (2^47)); [atop_facts; lia| unfold KEND; lia| exact Ha].
    Qed.
  End AfterCallee.
  Definition WOKb (hi : Z) (iv : Z * Z) : Prop :=
    (ALO <= fst iv /\ snd iv <= hi)
    \/ (fst iv = 0x5d49ec /\ snd iv = 0x5d49f0)
    \/ (fst iv = RSTDERR /\ snd iv = RSTDERR + 232)
    \/ ablk (fst iv) (snd iv)
    \/ (ASTAGE <= fst iv /\ snd iv <= ASTAGE + 65536).
  Definition WOK : Z * Z -> Prop := WOKb (usp + -128).
  Lemma WOKb_outside : forall hi W a, ALO <= hi -> Forall (WOKb hi) W ->
    (hi <= a
     \/ (a < 0x5f7000 /\ ~ (0x5d49ec <= a < 0x5d49f0) /\ ~ (RSTDERR <= a < RSTDERR + 232) /\ ~
       (Symbols.AsanUbsan.s_read_stage <= a < 0x5d4150))
     \/ (0x7fff7000 <= a < 0x10007fff8000)) -> outside W a.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]).
    pose proof geo as (G1 & G2 & G3 & _). unfold KHIGH in *. atop_facts.
    intros hi. induction W as [|[lo1 hi1] W IH]; intros a Hhi HW Ha; cbn; [exact I|].
    inversion HW as [|x l H1 H2]; subst. split; [| apply IH; assumption].
    unfold WOKb, ablk, ASTAGE, AIMG_HI, KLS in H1. cbn [fst snd] in H1. lia.
  Qed.
  Lemma WOK_outside : forall W a, Forall WOK W ->
    (usp + -128 <= a
     \/ (a < 0x5f7000 /\ ~ (0x5d49ec <= a < 0x5d49f0) /\ ~ (RSTDERR <= a < RSTDERR + 232) /\ ~
       (Symbols.AsanUbsan.s_read_stage <= a < 0x5d4150))
     \/ (0x7fff7000 <= a < 0x10007fff8000)) -> outside W a.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]). intros W a HW Ha. pose proof geo as (_ & G2 & _). eapply WOKb_outside; [| exact HW| exact Ha]. lia. Qed.
  Lemma WOKb_appW : forall hi W, hi <= usp + 24 -> Forall (WOKb hi) W -> appW W.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]).
    pose proof geo as (G1 & G2 & G3 & _). unfold KHIGH in G3. atop_facts. intros hi W Hhi.
    induction W as [|[lo1 hi1] W IH]; intros HW; [apply Forall_nil|]. inversion HW as [|x l H1 H2]; subst.
    constructor; [| apply IH; exact H2]. unfold WOKb, ablk, ASTAGE, AIMG_HI, KLS, KHIGH in H1. cbn [fst snd] in H1 |- *. unfold KLOW, KHIGH. lia.
  Qed.
  Lemma ABASE_of_parts : forall hi W m m' so, ALO <= hi <= usp + 24 -> Forall (WOKb hi) W -> munch W m m' -> wmono bsegs m m' ->
    ASTAT m -> rw_cells bsegs m ssp_guard [C8 canary] -> atrun_cells0 m -> harness_invA m -> rodata_sh0 m ->
    rclean m RSTK -> rclean m RBstdout -> rclean m RSTG -> stdout_file m so ->
    stk bsegs m' ALO (usp + -128) -> mem_inv bsegs m' -> AMFRAME m' -> stderr_wfile0 m' ->
    (exists errv, rw_cells bsegs m' (errno_addr (Z_to_bv 64 ATP)) [C4 errv]) ->
    ABASE so m'.
  Proof using rc usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @RSTK; @USP16; @USPLO; @USPHI; @canary; @m; @m'; @AG; @HP;
    @DRV_CI; @AI]).
    intros hi W m m' so Hhi HW MU WM AS GU TR HI ROD RCS RCB RSG SOF ST' MI' FR' SE' ERR'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG. pose proof (WOKb_appW hi W ltac:(lia) HW) as AW.
    assert (OUT : forall a, (hi <= a \/ (a < 0x5f7000 /\ ~ (0x5d49ec <= a < 0x5d49f0) /\ ~ (RSTDERR <= a < RSTDERR +
      232) /\ ~ (Symbols.AsanUbsan.s_read_stage <= a < 0x5d4150))
                             \/ (0x7fff7000 <= a < 0x10007fff8000)) ->
                            (fun x => outside W x) a) by (intros a Ha; eapply WOKb_outside; [| eassumption| exact Ha]; lia).
    split; [exact ST'|]. split; [exact MI'|]. split; [exact FR'|].
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a Ha. apply OUT. right.
             unfold astat_addr, astat_app, astat_sh in Ha. rewrite ?shad_div in Ha. unfold ASHOFF in Ha. lia. }
    split; [exact SE'|].
    split. { eapply rw_cells_magree; [exact AG| exact GU| intros a Ha; apply OUT; unfold ssp_guard in Ha; cbn in Ha; lia]. }
    split. { unfold atrun_cells0 in *. destruct TR as (TR & TI & TX & (cdt & thr & sec & tm1 & TL)). split; [eapply rw_cells_magree; [exact AG| exact TR| intros a Ha; apply OUT; unfold AINIT_FLAG in Ha; cbn in Ha; lia]|].
             split; [eapply rw_cells_magree; [exact AG| exact TI| intros a Ha; apply OUT; unfold AAEF_INCB in Ha; cbn in Ha; lia]|].
             split; [eapply atx_cells1w_agree; [exact AG| | exact TX]; intros a Ha; apply OUT; unfold atx_addrA, AATX, AATX_N in Ha; lia|].
             exists cdt, thr, sec, tm1. eapply rw_cells_magree; [exact AG| exact TL| intros a Ha; apply OUT; unfold ALIBC in Ha; cbn in Ha; lia]. }
    split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply OUT. lia. }
    split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RSG| exact MU| exact WM| exact AW]|]. split; [exact ERR'|].
    eapply stdout_file_magree; [exact AG| | exact SOF]. intros a Ha. apply OUT. cbn in Ha. lia.
  Qed.
  Lemma ABASE_munch : forall W m m' so, ABASE so m -> Forall WOK W -> munch W m m' -> wmono bsegs m m' ->
    mem_inv bsegs m' -> stk bsegs m' ALO (usp + -128) -> stderr_wfile0 m' ->
    (exists errv, rw_cells bsegs m' (errno_addr (Z_to_bv 64 ATP)) [C4 errv]) ->
    ABASE so m'.
  Proof using rc usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @RSTK; @USP16; @USPLO; @USPHI; @canary; @m; @m'; @AG; @HP;
    @DRV_CI; @AI]).
    intros W m m' so (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF) HW MU WM MI' ST' SE' ERR'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    eapply (ABASE_of_parts (usp + -128)); try eassumption; [lia|].
    unfold AMFRAME in *. eapply rw_cells_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact FR|].
    intros a Ha. apply WOK_outside; [exact HW|]. cbn in Ha. lia.
  Qed.
  Lemma astring_munch : forall hi W m m' P str slack r, ALO <= hi <= usp + 24 -> Forall (WOKb hi) W -> munch W m m' -> wmono bsegs m m' ->
    astring m P str slack r -> astring m' P str slack r.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @m; @m'; @AG; @HP;
    @DRV_CI; @AI]).
    intros hi W m m' P str slack r Hhi HW MU WM AS. pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (astring_facts _ _ _ _ _ AS) as (F1 & _).
    destruct AS as (BY & HF & SL & LEN & LO & RC & IR & RLO). pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
    pose proof (bytes_at_bound _ _ _ _ BY) as B. rewrite length_app, zb_length in B. cbn [length] in B.
    pose proof (rclean_shclean _ _ RC) as (_ & HUL & _). unfold hull64, KEND in HUL. unfold inreg in IR.
    unfold astring. repeat match goal with |- _ /\ _ => split end; try assumption.
    - eapply bytes_at_magree; [exact AG | exact BY |]. intros a Ha. rewrite length_app, zb_length in Ha. cbn [length] in Ha.
      eapply WOKb_outside; [| exact HW|]; unfold zlength, KHIGH in *; lia.
    - eapply rclean_magree; [exact AG | | exact RC]. intros a Ha. eapply WOKb_outside; [| exact HW|]; [lia|]. right; right.
      rewrite !shad_div in Ha. unfold ASHOFF in Ha. unfold KHIGH, KEND in *. atop_facts. Z.div_mod_to_equations. lia.
  Qed.
  Lemma exit_relro_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m ->
       rw_cells bsegs m 0x9a590 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZL7preinit); C8 (Z_to_bv 64
         Symbols.AsanUbsan.Sec.s_fini_array)]
    /\ rw_cells bsegs m Symbols.AsanUbsan.Sec.s_fini_array [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_asan_module_dtor); C8
      (Z_to_bv 64 Symbols.AsanUbsan.s___do_fini)]
    /\ rw_cells bsegs m 0x998a8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s___cxa_finalize); C8 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m 0x9a550 [C8 (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_asan_globals); C8 (Z_to_bv 64
      Symbols.AsanUbsan.s____asan_globals_registered)]
    /\ rw_cells bsegs m 0x998f8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE)]
    /\ rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)].
  Proof using rc AI usp. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @LB; @m; @AG; @HP; @DRV_CI]).
    intros L RNG st LB m AH. unfold got_ssp, ssp_guard.
    Ltac relro_tac AH bs :=
      eapply rw_cells_recast;
      [ apply (rw_cells_image0 bsegs _ _ bs);
        [ intros a Ha; rewrite <- (Z_to_bv_bv_unsigned a); apply (AI_relro AI _ _ _ _ _ AH); rewrite ?length_app, ?length_le8 in Ha; unfold ARELRO_LO, ARELRO_HI; lia
        | vm_compute; reflexivity | lia | rewrite ?length_app, ?length_le8; lia ]
      | cbn; repeat split; exact I | reflexivity | reflexivity ].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZL7preinit) ++ le8 (Z_to_bv 64
      Symbols.AsanUbsan.Sec.s_fini_array))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.AsanUbsan.s_asan_module_dtor) ++ le8 (Z_to_bv 64
      Symbols.AsanUbsan.s___do_fini))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.AsanUbsan.s___cxa_finalize) ++ le8 (Z_to_bv 64 0))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_asan_globals) ++ le8 (Z_to_bv 64
      Symbols.AsanUbsan.s____asan_globals_registered))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE))| relro_tac AH (le8
      (Z_to_bv 64 Symbols.AsanUbsan.s___stack_chk_guard))].
  Qed.
  Lemma mdtor_rt_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m -> rw_cells bsegs m
    Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 [C4 (Z_to_bv 64 1)] -> mdtor_rt m.
  Proof using rc AI usp. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @LB; @m; @AG; @HP; @DRV_CI]).
    intros L RNG st LB m AH RG. pose proof (AI_rtcells AI _ _ _ _ _ AH) as RT. unfold artcells in RT. decompose [and] RT.
    destruct (exit_relro_of_aheap _ _ _ _ _ AH) as (_ & _ & _ & _ & X5 & _).
    unfold mdtor_rt. repeat match goal with |- _ /\ _ => split end; try assumption.
  Qed.
  Lemma aat_exit_intro : forall (code : Z) (s : APS) L (LB : list ablock) (SP : Z) RNG
      (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk bsegs m ALO SP -> ALO <= SP - 48 - MDTOR_DEPTH -> usp + -128 <= SP <= usp ->
    ASTAT m -> atx_exit m -> AHEAP AI L RNG (aps_m s) LB m -> stdout_file m (aps_so s) -> stderr_file m -> rw_cells bsegs m ssp_guard [C8 canary] ->
    mem_inv bsegs m -> 0 < TID < 4194304 ->
    rng RNG ALO (usp - ALO) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng0 RNG ->
    aat_exit code s RNG (MS (mkR ra (Z_to_bv 64 SP) (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520) (Z_to_bv 64 ATP) t0
      t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 AEXIT_PC) fc None m (seg_rom bsegs)).
  Proof using rc AI usp TID USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @TID; @USP16; @USPLO;
    @USPHI; @canary; @m; @AG; @HP; @DRV_CI]).
    intros until m. intros ST LOS SPR AS ATX AH SOF SEF GU MI HT RSTK' RIMG RIMSH RG0.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof AS as (A1 & A2 & (cdt & thr & sec & tm1 & A3) & A11 & A12 & [dso A13] & A14 & A15 & A15' & A16 & A17
                      & D1 & D2 & D3 & GD0 & GD1 & GD2 & GD3 & GD4 & GD5 & GD6 & GD7 & GD8 & GD9 & GD10 & SH0 & SH1 & SH2 & SH3 & SH4 & SH5 & SH6 & SH7 & SH8 & SH9 & SH10 & SH11).
    destruct (exit_relro_of_aheap _ _ _ _ _ AH) as (X1 & X2 & X3 & X4 & X5 & X6).
    pose proof (mdtor_rt_of_aheap _ _ _ _ _ AH D1) as RT.
    unfold aat_exit. do 33 eexists. exists m, ALO, TID, cdt, thr, sec, tm1, dso, canary.
    split; [reflexivity|]. rewrite !unsigned_lit by lia.
    split. { unfold mdtor_pre. repeat match goal with |- _ /\ _ => split end; try assumption; eexists; eassumption. }
    repeat match goal with |- _ /\ _ => split end; try assumption; try reflexivity; try lia.
    - eapply rng_sub'; [exact RSTK'| lia].
    - unfold MDTOR_W. repeat (apply Forall_cons; [cbn [fst snd]|]); [..| apply Forall_nil].
      all: first [ eapply rng_sub'; [exact RIMG| lia] | eapply rng_sub'; [exact RIMSH| lia] ].
  Qed.
  Lemma amain_return : forall (code : Z) (s : APS) L (LB : list ablock) RNG
      (x1 t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : amem),
    AMFRAME m -> stk bsegs m ALO (usp + -128) -> ASTAT m -> atx_exit m -> AHEAP AI L RNG (aps_m s) LB m ->
    stdout_file m (aps_so s) -> stderr_file m -> rw_cells bsegs m ssp_guard [C8 canary] -> mem_inv bsegs m -> 0 < TID < 4194304 ->
    rng RNG ALO (usp - ALO) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng0 RNG ->
    evtF bsegs RNG (aat_exit code s RNG)
      (MS (mkR x1 (Z_to_bv 64 (usp + -128)) (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520) (Z_to_bv 64 ATP) t0 t1 t2
        (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.AsanUbsan.s_main_p1fc) fc None m (seg_rom bsegs)).
  Proof using rc AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @AI; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @USP16; @USPLO; @USPHI; @canary; @m; @AG; @HP; @DRV_CI]).
    intros until m. intros FR ST AS ATX AH SOF SEF GU MI HT RSTK' RIMG RIMSH RG0.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    unfold AMFRAME, ASTAGE2_RET in FR.
    do 11 zstep. release_frame FR ST (usp + -48). zstep.
    replace (ret_pc (Z_to_bv 64 Symbols.AsanUbsan.s_libc_start_main_stage2_p44)) with (Z_to_bv 64
      Symbols.AsanUbsan.s_libc_start_main_stage2_p44) by (symmetry; rpc).
    zstep.
    apply evtF_done. unfold AEXIT_PC.
    eapply aat_exit_intro; first [eassumption | lia | unfold MDTOR_DEPTH; lia].
  Qed.
  Lemma aexit2_tail : forall (s : APS) L (LB : list ablock) RNG
      (x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk bsegs m ALO (usp + -128) -> ASTAT m -> atx_exit m -> AHEAP AI L RNG (aps_m s) LB m ->
    stdout_file m (aps_so s) -> stderr_file m -> rw_cells bsegs m ssp_guard [C8 canary] -> mem_inv bsegs m -> 0 < TID < 4194304 ->
    rng RNG ALO (usp - ALO) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng0 RNG ->
    evtF bsegs RNG (aat_exit 2 s RNG)
      (MS (mkR x1 (Z_to_bv 64 (usp + -128)) (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520) (Z_to_bv 64 ATP) t0 t1 t2
        s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x80284) fc None m (seg_rom bsegs)).
  Proof using rc AI usp TID USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @TID; @USP16; @USPLO;
    @USPHI; @canary; @m; @AG; @HP; @DRV_CI]).
    intros until m. intros ST AS ATX AH SOF SEF GU MI HT RSTK' RIMG RIMSH RG0.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    zstep. zstep.
    apply evtF_done. unfold AEXIT_PC.
    eapply aat_exit_intro; first [eassumption | lia | unfold MDTOR_DEPTH; lia].
  Qed.
End CTX.
End CANSEC1.
End AD_ctx.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg
  BothChecksumStatementsAndImage.
Module CkBTables.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Arr Image.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step Arr Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import BothChecksumStatementsAndImage.CkBTables.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C8_1.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C8_1.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C8_1.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C8_1.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C8_1.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C8_1.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_1.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition zw (l : list Z) : list word := map (Z_to_bv 64) l.
Lemma zw_length : forall l, length (zw l) = length l.
Proof. intros. unfold zw. apply length_map. Qed.
Lemma zw_nth : forall l i, (i < length l)%nat -> nth_error (zw l) i = Some (Z_to_bv 64 (nth i l 0)).
Proof.
  intros l i Hi. unfold zw. rewrite nth_error_map.
  rewrite (nth_error_nth' l 0 Hi). reflexivity.
Qed.
Section WithSegs.
Variable segs : list Segment.
Lemma u32ro_read : forall m A ws (i : Z) w a,
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> (0 <= i)%Z -> a = wa (A + 4 * i) ->
  ov_read_bytes segs m a 4 = Some (le4 w).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (4 * i)%Z with (Z.of_nat (4 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read segs m A (u32s ws) (4 * Z.to_nat i) 4 Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia).
  rewrite length_le4, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.
Lemma zw_read : forall m A l (i : Z) a,
  bytes_at segs m A (u32s (zw l)) -> 0 <= i < Z.of_nat (length l) -> a = wa (A + 4 * i) ->
  ov_read_bytes segs m a 4 = Some (le4 (Z_to_bv 64 (nth (Z.to_nat i) l 0))).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m A l i a Hb Hi Ha.
  apply (u32ro_read m A (zw l) i (Z_to_bv 64 (nth (Z.to_nat i) l 0)) a Hb); [apply zw_nth; lia | lia | exact Ha].
Qed.
End WithSegs.
Lemma crc_table_bytesA : forall m, mem_inv asegs m -> bytes_at asegs m ACRCTAB (u32s (zw crc_table)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold ACRCTAB; lia | rewrite u32s_length, zw_length; unfold ACRCTAB; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma braid_table_bytesA_0 : forall m, mem_inv asegs m -> bytes_at asegs m ABRAID (u32s (zw crc_braid_table_0)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold ABRAID; lia | rewrite u32s_length, zw_length; unfold ABRAID; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma braid_table_bytesA_1 : forall m, mem_inv asegs m -> bytes_at asegs m (ABRAID + 1024) (u32s (zw crc_braid_table_1)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold ABRAID; lia | rewrite u32s_length, zw_length; unfold ABRAID; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma braid_table_bytesA_2 : forall m, mem_inv asegs m -> bytes_at asegs m (ABRAID + 2048) (u32s (zw crc_braid_table_2)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold ABRAID; lia | rewrite u32s_length, zw_length; unfold ABRAID; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma braid_table_bytesA_3 : forall m, mem_inv asegs m -> bytes_at asegs m (ABRAID + 3072) (u32s (zw crc_braid_table_3)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold ABRAID; lia | rewrite u32s_length, zw_length; unfold ABRAID; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma x2n_table_bytesA : forall m, mem_inv asegs m -> bytes_at asegs m AX2N (u32s (zw x2n_table)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold AX2N; lia | rewrite u32s_length, zw_length; unfold AX2N; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma ctab_read : forall m i a, mem_inv asegs m -> 0 <= i < 256 -> a = wa (ACRCTAB + 4 * i) ->
  ov_read_bytes asegs m a 4 = Some (le4 (Z_to_bv 64 (ctab i))).
Proof.
  intros m i a MI Hi Ha. unfold ctab.
  apply (zw_read asegs m ACRCTAB crc_table i a (crc_table_bytesA m MI)); [rewrite crc_table_length; lia | exact Ha].
Qed.
Lemma btab_read : forall m k i a, mem_inv asegs m -> 0 <= k < 4 -> 0 <= i < 256 -> a = wa (ABRAID + 1024 * k + 4 * i) ->
  ov_read_bytes asegs m a 4 = Some (le4 (Z_to_bv 64 (btab k i))).
Proof.
  intros m k i a MI Hk Hi Ha. unfold btab.
  assert (K : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  destruct K as [-> | [-> | [-> | ->]]]; cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add nth crc_braid_table].
  - apply (zw_read asegs m ABRAID crc_braid_table_0 i a (braid_table_bytesA_0 m MI)); [change (length crc_braid_table_0) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
  - apply (zw_read asegs m (ABRAID + 1024) crc_braid_table_1 i a (braid_table_bytesA_1 m MI)); [change (length crc_braid_table_1) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
  - apply (zw_read asegs m (ABRAID + 2048) crc_braid_table_2 i a (braid_table_bytesA_2 m MI)); [change (length crc_braid_table_2) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
  - apply (zw_read asegs m (ABRAID + 3072) crc_braid_table_3 i a (braid_table_bytesA_3 m MI)); [change (length crc_braid_table_3) with 256%nat; lia|].
    rewrite Ha. apply f_equal. lia.
Qed.
Lemma x2n_read : forall m i a, mem_inv asegs m -> 0 <= i < 32 -> a = wa (AX2N + 4 * i) ->
  ov_read_bytes asegs m a 4 = Some (le4 (Z_to_bv 64 (x2n i))).
Proof.
  intros m i a MI Hi Ha. unfold x2n.
  apply (zw_read asegs m AX2N x2n_table i a (x2n_table_bytesA m MI)); [rewrite x2n_table_length; lia | exact Ha].
Qed.
Lemma forallb_u32_nth : forall (l : list Z) i,
  forallb (fun z => (0 <=? z) && (z <? 2^32)) l = true -> 0 <= nth i l 0 < 2^32.
Proof.
  intros l i C. destruct (Nat.lt_ge_cases i (length l)) as [L|L].
  - rewrite forallb_forall in C. specialize (C _ (nth_In l 0 L)).
    apply andb_prop in C as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
  - rewrite nth_overflow by exact L. lia.
Qed.
Lemma ctab_range : forall i, 0 <= ctab i < 2^32.
Proof. intros i. unfold ctab. apply forallb_u32_nth. vm_compute. reflexivity. Qed.
Lemma x2n_range : forall i, 0 <= x2n i < 2^32.
Proof. intros i. unfold x2n. apply forallb_u32_nth. vm_compute. reflexivity. Qed.
End CkBTables.

Module CkBShadow.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Frame Arr Bytes.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.
Import CkBImg BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import BothChecksumStatementsAndImage.CkBShadow.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C8_1.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C8_1.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C8_1.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C8_1.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C8_1.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C8_1.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_1.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Notation rt_got m :=
  (rw_cells asegs m 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
    64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                             C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                               Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                               Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_shbase m := (rw_cells asegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).
Notation rng_aimg_sh RNG := (rng RNG 0x7fffa000 0xbce00).
Lemma shrng_sub : forall RNG lo hi lo' hi',
  shrng RNG lo hi -> lo <= lo' -> hi' <= hi -> shrng RNG lo' hi'.
Proof.
  intros RNG lo hi lo' hi' H H1 H2 Hlt. eapply rng_sub'; [apply H; lia|].
  rewrite !shad_div. Z.div_mod_to_equations. lia.
Qed.
Lemma shrng_of_block : forall RNG A n, rng RNG (shad A) (nshad n) -> A mod 8 = 0 -> 0 <= A -> shrng RNG A (A + n).
Proof.
  intros RNG A n R HA A0 Hlt. eapply rng_sub'; [exact R|].
  rewrite !shad_div, nshad_div. Z.div_mod_to_equations. lia.
Qed.
Lemma shrng_of_region : forall RNG SLO SLEN lo hi,
  rng RNG SLO SLEN -> SLO <= shad lo -> shad (hi - 1) + 1 <= SLO + SLEN -> shrng RNG lo hi.
Proof. intros RNG SLO SLEN lo hi R H1 H2 Hlt. eapply rng_sub'; [exact R|]. lia. Qed.
Lemma shrng_acc : forall RNG lo hi a,
  shrng RNG lo hi -> lo <= a < hi -> 0 <= lo ->
  acc_in RNG (Z_to_bv 64 (Z.shiftr a 3 + 2147450880), 1%nat).
Proof.
  intros RNG lo hi a H Ha L0. specialize (H ltac:(lia)).
  apply (rng_acc_litZ RNG (shad lo) (shad (hi - 1) + 1 - shad lo) _ 1%nat 1 H eq_refl ltac:(lia)).
  rewrite !shad_div. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ASHOFF.
  Z.div_mod_to_equations. lia.
Qed.
Fixpoint wabove (W : list ivl) (L : Z) : Prop :=
  match W with [] => True | (lo, _) :: W' => L <= lo /\ wabove W' L end.
Lemma wabove_disjoint : forall W L a n, wabove W L -> a + n <= L -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros L a n HW Ha; cbn in *; [exact I|].
  destruct HW as [H1 H2]. split; [lia| eapply IH; eauto].
Qed.
Lemma shad_lt_floor : forall a L, a < L -> KHIGH <= L -> shad a + 1 <= L.
Proof. intros a L Ha HL. rewrite shad_div. unfold ASHOFF, KHIGH in *. Z.div_mod_to_equations. lia. Qed.
Lemma unpoisoned_mu : forall W L m m1 lo hi,
  unpoisoned m lo hi -> munch W m m1 -> wabove W L -> hi <= L -> KHIGH <= L -> unpoisoned m1 lo hi.
Proof.
  intros W L m m1 lo hi U MU HW Hhi HL.
  destruct (Z.lt_ge_cases lo hi) as [Hlt|Hge].
  - eapply unpoisoned_munch; [exact U| exact MU|]. eapply wabove_disjoint; [exact HW|].
    pose proof (shad_lt_floor (hi - 1) L ltac:(lia) HL). lia.
  - destruct U as (A & B & _). split; [lia|]. split; [lia|]. intros G H0; lia.
Qed.
Lemma unpoisoned_check_mu : forall W L m m1 lo hi a N,
  unpoisoned m lo hi -> munch W m m1 -> wabove W L -> hi <= L -> KHIGH <= L ->
  lo <= a -> a + N <= hi -> 1 <= N -> a mod 8 + N <= 8 ->
  exists b, ov_read_bytes asegs m1 (Z_to_bv 64 (Z.shiftr a 3 + 2147450880)) 1 = Some [b]
            /\ (sval b = 0 \/ (0 < sval b <= 7 /\ a mod 8 + N - 1 < sval b)) /\ -128 <= sval b <= 127.
Proof.
  intros W L m m1 lo hi a N U MU HW Hhi HL H1 H2 H3 H4.
  pose proof (unpoisoned_mu W L m m1 lo hi U MU HW Hhi HL) as U1.
  destruct (unpoisoned_check_rd asegs m1 lo hi a N U1 H1 H2 H3 H4) as (b & RD & CK).
  exists b. split; [|split; [exact CK| apply sval_range]].
  unfold shad, ASHOFF in RD. unfold wa in RD.
  replace (Z.shiftr a 3 + 2147450880) with (2147450880 + Z.shiftr a 3) by lia. exact RD.
Qed.
Lemma shad_ACRCTAB : shad ACRCTAB = 0x7fffc1fc. Proof. vm_compute. reflexivity. Qed.
Lemma shad_ABRAID : shad ABRAID = 0x7fffc29c. Proof. vm_compute. reflexivity. Qed.
Lemma shad_AX2N : shad AX2N = 0x7fffc51c. Proof. vm_compute. reflexivity. Qed.
Local Ltac lit_le := apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity.
Lemma ck_sh_mu : forall W L m m1, ck_sh m -> munch W m m1 -> wabove W L -> KHIGH <= L -> ck_sh m1.
Proof.
  intros W L m m1 (A & B & C) MU HW HL. unfold KHIGH in HL.
  split; [|split].
  - apply (shadow_bytes_munch W m m1 _ _ _ A MU). apply (wabove_disjoint W L _ _ HW). rewrite shad_ACRCTAB. lia.
  - apply (shadow_bytes_munch W m m1 _ _ _ B MU). apply (wabove_disjoint W L _ _ HW). rewrite shad_ABRAID. lia.
  - apply (shadow_bytes_munch W m m1 _ _ _ C MU). apply (wabove_disjoint W L _ _ HW). rewrite shad_AX2N. lia.
Qed.
Lemma ctab_unpoisoned : forall m, ck_sh m -> unpoisoned m ACRCTAB (ACRCTAB + 1024).
Proof.
  intros m (A & _ & _). apply (unpoisoned_of_zero m _ _ _ ACRCTAB (ACRCTAB + 1024) A); try (intros; reflexivity); lit_le.
Qed.
Lemma btab_unpoisoned : forall m, ck_sh m -> unpoisoned m ABRAID (ABRAID + 4096).
Proof.
  intros m (_ & B & _). apply (unpoisoned_of_zero m _ _ _ ABRAID (ABRAID + 4096) B); try (intros; reflexivity); lit_le.
Qed.
Lemma x2n_unpoisoned : forall m, ck_sh m -> unpoisoned m AX2N (AX2N + 128).
Proof.
  intros m (_ & _ & C). apply (unpoisoned_of_zero m _ _ _ AX2N (AX2N + 128) C); try (intros; reflexivity); lit_le.
Qed.
Lemma ctab_shrng : forall RNG, rng_aimg_sh RNG -> shrng RNG ACRCTAB (ACRCTAB + 1024).
Proof. intros RNG R. eapply shrng_of_region; [exact R| |]; lit_le. Qed.
Lemma btab_shrng : forall RNG, rng_aimg_sh RNG -> shrng RNG ABRAID (ABRAID + 4096).
Proof. intros RNG R. eapply shrng_of_region; [exact R| |]; lit_le. Qed.
Lemma tab_check_mu : forall W L m m1 T n i,
  unpoisoned m T (T + 4 * n) -> munch W m m1 -> wabove W L -> T + 4 * n <= L -> KHIGH <= L ->
  T mod 8 = 0 -> 0 <= i < n ->
  exists b, ov_read_bytes asegs m1 (Z_to_bv 64 (Z.shiftr (T + 4 * i) 3 + 2147450880)) 1 = Some [b]
            /\ (sval b = 0 \/ (0 < sval b <= 7 /\ (T + 4 * i) mod 8 + 3 < sval b)) /\ -128 <= sval b <= 127.
Proof.
  intros W L m m1 T n i U MU HW HT HL T8 Hi.
  destruct (unpoisoned_check_mu W L m m1 T (T + 4 * n) (T + 4 * i) 4 U MU HW HT HL
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
  exists b. split; [exact RD|]. split; [|exact SR]. destruct CK as [Z0|CK]; [left; exact Z0| right; lia].
Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_firstn : forall k l, zb (firstn k l) = firstn k (zb l).
Proof. intros. unfold zb. symmetry. apply firstn_map. Qed.
Lemma zb_skipn : forall k l, zb (skipn k l) = skipn k (zb l).
Proof. intros. unfold zb. symmetry. apply skipn_map. Qed.
Lemma Forall_firstn_ : forall {X} (P : X -> Prop) k l, Forall P l -> Forall P (firstn k l).
Proof. intros X P k. induction k as [|k IH]; intros [|x l] H; cbn; try constructor; inversion H; subst; auto. Qed.
Lemma Forall_skipn_ : forall {X} (P : X -> Prop) k l, Forall P l -> Forall P (skipn k l).
Proof. intros X P k. induction k as [|k IH]; intros [|x l] H; cbn; try assumption; inversion H; subst; auto. Qed.
Lemma bytes_at_sub : forall m A (bs : list byte) (off k : nat),
  bytes_at asegs m A bs -> (off + k <= length bs)%nat ->
  bytes_at asegs m (A + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m A bs off k (H0 & H1 & H) Hk.
  assert (L : length (firstn k (skipn off bs)) = k) by (rewrite firstn_length_le; [reflexivity| rewrite length_skipn; lia]).
  split; [lia|]. split; [rewrite L; lia|]. intros i Hi. rewrite L in Hi.
  replace (A + Z.of_nat off + Z.of_nat i) with (A + Z.of_nat (off + i)) by lia.
  rewrite H by lia. rewrite nth_error_firstn.
  destruct (Nat.ltb_spec i k) as [_|C]; [|lia]. rewrite nth_error_skipn. reflexivity.
Qed.
Lemma ck_buf_sub : forall RNG m A bs (off k : nat),
  ck_buf RNG m A bs -> (off + k <= length bs)%nat ->
  ck_buf RNG m (A + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros RNG m A bs off k (B & F & U & R & S) Hk.
  assert (L : length (firstn k (skipn off bs)) = k) by (rewrite firstn_length_le; [reflexivity| rewrite length_skipn; lia]).
  pose proof B as (B0 & B1 & _). rewrite zb_length in B1.
  unfold ck_buf. rewrite L. split; [|split; [|split; [|split]]].
  - rewrite zb_firstn, zb_skipn. apply bytes_at_sub; [exact B| rewrite zb_length; exact Hk].
  - apply Forall_firstn_, Forall_skipn_. exact F.
  - eapply unpoisoned_sub; [exact U| lia | lia].
  - eapply rng_sub'; [exact R| lia].
  - eapply shrng_sub; [exact S| lia | lia].
Qed.
Definition bz (bs : list Z) (i : Z) : Z := nth (Z.to_nat i) bs 0.
Lemma ck_buf_read : forall m A bs (i : Z) a,
  bytes_at asegs m A (zb bs) -> 0 <= i < Z.of_nat (length bs) -> a = wa (A + i) ->
  ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (bz bs i)].
Proof.
  intros m A bs i a HB Hi ->. unfold bz.
  apply (u8ro_read asegs m A (zb bs) i); [exact HB| | lia | reflexivity].
  unfold zb. rewrite nth_error_map. rewrite (nth_error_nth' bs 0) by lia. reflexivity.
Qed.
Lemma bz_range : forall bs i, Forall (fun b => 0 <= b < 256) bs -> 0 <= bz bs i < 256.
Proof.
  intros bs i F. unfold bz.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length bs)) as [L|L].
  - apply (proj1 (Forall_forall _ _) F). apply nth_In. exact L.
  - rewrite nth_overflow by exact L. lia.
Qed.
Lemma bz_val : forall bs i, Forall (fun b => 0 <= b < 256) bs -> bv_unsigned (Z_to_bv 8 (bz bs i)) = bz bs i.
Proof.
  intros bs i F. pose proof (bz_range bs i F) as R.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia.
Qed.
Lemma skipn_nth_S : forall (l : list Z) k, (k < length l)%nat -> skipn k l = nth k l 0 :: skipn (S k) l.
Proof.
  induction l as [|x l IH]; intros k Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.
Lemma bz_skipn : forall bs i, 0 <= i < Z.of_nat (length bs) ->
  skipn (Z.to_nat i) bs = bz bs i :: skipn (Z.to_nat (i + 1)) bs.
Proof.
  intros bs i Hi. unfold bz. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  apply skipn_nth_S. lia.
Qed.
End CkBShadow.

Module AHarness_closed.
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image SysStep ITree Nodes
  Decode Arr FP.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma page_round_up_ge : forall z, z <= page_round_up_Z z.
Proof using . ltac2:(PinC.pin_clear []). intros z. unfold page_round_up_Z, page_size. Z.div_mod_to_equations. lia. Qed.
Theorem fuzz_oneA_of_ck : BothChecksumStatementsAndImage.CkBIface.ck_fuzz_stmtA -> forall (AI : AMallocIface) (rng_fs :
  alayout -> footprint -> Prop), fuzz_oneA_stmt AI rng_fs.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros CK AI rng_fs. unfold fuzz_oneA_stmt. intros until rstk.
  intros AH HLB PAY BY FA D16 SZB HI ST BOT LOS SPG SP16 RC RLO RHI RRLO S0 MI FRM TP A0 A1 RA HU RSTK RI RISH RFS RR ROK.
  pose proof atop_range as ATR. unfold AHARNESS_STACK in LOS.
  destruct (AI_layout AI L RNG (aps_m s) LB m AH) as (LT1 & LT2 & LT3 & LT4 & _).
  assert (SPT : bv_unsigned sp + 32 <= al_top L) by (unfold al_top; pose proof (page_round_up_ge (al_sp0 L - 0xa0)); lia).
  destruct (AI_rtcells AI L RNG (aps_m s) LB m AH) as (_ & GOT & _ & _ & SHB & _).
  change (fuzz_oneA AAllocAsan payload) with (mret (St:=APS) 0). apply implMA_ret.
  assert (LEN0 : 0 <= zlength payload) by (unfold zlength; lia).
  eapply evtF_mono.
  - eapply (CK RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo D (zlength payload));
      try eassumption.
    + unfold BothChecksumStatementsAndImage.CkBIface.CK_FUZZ_STACK. lia.
    + unfold KHIGH. lia.
    + lia.
    + destruct PAY as [(p & HIN & _)|[_ ->]];
        [ destruct (AI_block_bounds AI L RNG (aps_m s) LB m _ AH HIN) as (B1 & _ & B3); cbn [ab_addr ab_size] in B1, B3; unfold AIMG_HI in B1; lia
        | unfold AEMPTY; lia ].
    + intros NR. destruct PAY as [(p & HIN & _)|[-> _]]; [|unfold zlength in NR; cbn in NR; lia].
      destruct (AI_block AI L RNG (aps_m s) LB m p D (zlength payload) AH HIN) as (_ & _ & RB & RSB & SHD & _).
      destruct (AI_block_bounds AI L RNG (aps_m s) LB m _ AH HIN) as (B1 & _ & B3). cbn [ab_addr ab_size] in B1, B3. unfold AIMG_HI in B1.
      exists payload. split; [reflexivity|]. split; [|lia].
      split; [exact BY|]. split; [exact FA|]. fold (zlength payload).
      split. { apply ablock_unpoisoned; [exact SHD| Z.div_mod_to_equations; lia| lia | lia | lia]. }
      split. { exact RB. }
      apply CkBShadow.shrng_of_block.
      { exact RSB. }
      { Z.div_mod_to_equations; lia. }
      { lia. }
    + eapply rng_sub'; [exact RSTK| lia].
  - cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & ST').
    unfold BothChecksumStatementsAndImage.CkBIface.CK_FUZZ_STACK in MU.
    split; [apply fp_le_refl|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m'.
    split; [reflexivity|]. split; [lia|]. split; [exact MI'|]. split; [exact FRM|]. split; [exact ST'|].
    split.
    { eapply (aheap_pres_stack_writes AI (aci AI) L RNG (aps_m s) LB m [(bv_unsigned sp - 288, bv_unsigned sp)] m m' (bv_unsigned sp) lo AH);
        [ intros b Hb; exact (AI_block_bounds AI L RNG (aps_m s) LB m b AH Hb) | apply (AI_aci_img AI) | exact MU | exact WM | | lia ].
      constructor; [cbn [fst snd]; lia | constructor]. }
    split.
    { intros a Ha. apply MU. cbn [outside]. split; [|exact I]. rewrite !shad_div in Ha. unfold ASHOFF in Ha.
      rewrite wa_unsigned by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    split.
    { eapply (AI_frame AI L RNG (aps_m s) LB m m' [(bv_unsigned sp - 288, bv_unsigned sp)] AH MU WM).
      constructor; [|constructor]. cbn [fst snd]. left. left. lia. }
    split; [|reflexivity].
    eapply (CkBShadow.ck_sh_mu [(bv_unsigned sp - 288, bv_unsigned sp)] (bv_unsigned sp - 288) m m' HI MU); [cbn; split; [lia| exact I]| unfold KHIGH; lia].
Qed.
End CANSEC1.
End AHarness_closed.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkModel.
Module AdlB_wrap.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image Arr Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.
Import CkBImg BothChecksumStatementsAndImage.CkBIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P7.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_AsanUbsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
(** From the walk of zshared/P7.v, with adler32's code in the ASan+UBSan build (a jump to adler32_z) checked by
    computation *)
Section Wrap.
Hypothesis ADLZ : adler32_z_stmtA.
Hypothesis ADLZ0 : adler32_z_null_stmtA.
Lemma adler32_proofA : adler32_stmtA.
Proof using ADLZ.
  assert (C : code_ok asegs Symbols.AsanUbsan.s_adler32 (P7.zext_jump_items Symbols.AsanUbsan.s_adler32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (P7.adler32_w asegs Rec_AsanUbsan.rec CK_ADLER32Z_STACK C ADLZ).
Qed.
Lemma adler32_null_proofA : adler32_null_stmtA.
Proof using ADLZ0.
  assert (C : code_ok asegs Symbols.AsanUbsan.s_adler32 (P7.zext_jump_items Symbols.AsanUbsan.s_adler32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (P7.adler32_null_w asegs Rec_AsanUbsan.rec CK_ADLER32Z_STACK C ADLZ0).
Qed.
End Wrap.
End AdlB_wrap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C78.
Module CrcBGlue.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel.
Import C78.CrcAGlue.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= Zify.zify; xlia Stdlib.micromega.Lia.zchecker.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations.
Local Ltac Zify.zify_pre_hook ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma land31_shl2_range : forall k, 0 <= Z.land k 31 ≪ 2 <= 124.
Proof.
  intros k. rewrite Z.shiftl_mul_pow2 by lia. change (2^2) with 4.
  assert (0 <= Z.land k 31 <= 31).
  { replace (Z.land k 31) with (k mod 32) by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound k 32 ltac:(lia)). lia. }
  lia.
Qed.
Lemma x2n_guard_dead : forall k lim, 124 < lim -> ~ (lim < Z.land k 31 ≪ 2 mod 18446744073709551616).
Proof.
  intros k lim H C. pose proof (land31_shl2_range k) as R. rewrite Z.mod_small in C by lia. lia.
Qed.
End CrcBGlue.
Module CrcBMirror.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel
  ChecksumModel CkMathCrc CkWalk.
Import CkTables CkModel ChecksumModel.CkXt ChecksumModel.CkMultmodp CkMathCrc CkWalk.
Import C78.CrcAGlue C78.CrcAMirror.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= Zify.zify; xlia Stdlib.micromega.Lia.zchecker.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= Z.to_euclidean_division_equations.
Local Ltac Zify.zify_pre_hook ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition dY1B (y : Z) : Z := Z.lxor (sxz (ctab (Z.land y 255))) ((y mod 4294967296) ≫ 8).
Definition dYnB (y x w : Z) : Z :=
  Z.lxor (Z.lxor (Z.lxor ((y mod 4294967296) ≫ 8) x) (sxz w)) (sxz (ctab (Z.land y 255))).
Definition dYfB (y : Z) : Z := Z.lxor (ctab (Z.land y 255)) ((y mod 4294967296) ≫ 8).
Lemma dY1B_unfold : forall y, dY1B y = Z.lxor (sxz (ctab (Z.land y 255))) ((y mod 4294967296) ≫ 8). Proof. reflexivity. Qed.
Lemma dYnB_unfold : forall y x w, dYnB y x w =
  Z.lxor (Z.lxor (Z.lxor ((y mod 4294967296) ≫ 8) x) (sxz w)) (sxz (ctab (Z.land y 255))).
Proof. reflexivity. Qed.
Lemma dYfB_unfold : forall y, dYfB y = Z.lxor (ctab (Z.land y 255)) ((y mod 4294967296) ≫ 8). Proof. reflexivity. Qed.
Lemma dY1B_eq : forall y, dY1B y = dY1 y.
Proof. intros y. unfold dY1B, dY1. apply Z.lxor_comm. Qed.
Lemma dYnB_eq : forall y x w, dYnB y x w = dYn y x w.
Proof. intros y x w. unfold dYnB, dYn. lxor_ac. Qed.
Lemma dYfB_eq : forall y, dYfB y = dYf y.
Proof. intros y. unfold dYfB, dYf. apply Z.lxor_comm. Qed.
Lemma dY1B_range : forall y, 0 <= dY1B y < 2^64.
Proof. intros y. rewrite dY1B_eq. apply dY1_range. Qed.
Lemma dY1B_mod32 : forall y, dY1B y mod 2^32 = crc_word1 (y mod 2^32).
Proof. intros y. rewrite dY1B_eq. apply dY1_mod32. Qed.
Lemma dYnB_range : forall y x w, 0 <= x < 2^64 -> 0 <= dYnB y x w < 2^64.
Proof. intros y x w H. rewrite dYnB_eq. apply dYn_range. exact H. Qed.
Lemma dYnB_mod32 : forall y x w, 0 <= w < 2^32 ->
  dYnB y x w mod 2^32 = Z.lxor (Z.lxor (x mod 2^32) w) (crc_word1 (y mod 2^32)).
Proof. intros y x w H. rewrite dYnB_eq. apply dYn_mod32. exact H. Qed.
Lemma dYfB_eq1 : forall y, dYfB y = crc_word1 (y mod 2^32).
Proof. intros y. rewrite dYfB_eq. apply dYf_eq. Qed.
End CrcBMirror.
Module CrcB_comb.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel.
Import CkTables CkModel ChecksumModel.CkXt ChecksumModel.CkMultmodp.
Import C78.CrcAGlue C78.CrcATac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.
Import CkBImg BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C8_3.CrcBGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_enrich ::= rewrite ?shad_div in *; unfold ASHOFF, KLOW, KHIGH, KEND in *; rewrite ?Z.shiftr_div_pow2 in * by lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma bstepAC14 : forall b,
  Z.lxor (b ≫ 1) (Z.land (bv_signed (Z_to_bv 64 (b ≪ 63)) ≫ 63 mod 18446744073709551616) 3988292384) = bstep b.
Proof.
  intros b. change 18446744073709551616 with (2^64). rewrite sra63_odd. unfold bstep, POLY.
  destruct (Z.odd b); [reflexivity | rewrite Z.land_0_l, Z.lxor_0_r; reflexivity].
Qed.
Lemma bstepAC14_range : forall b, 0 <= b < 2^32 -> 0 <= bstep b < 2^32.
Proof.
  intros b Hb. unfold bstep.
  assert (Hs : 0 <= b ≫ 1 < 2^32).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|].
    apply (Z.le_lt_trans _ b); [apply Z.div_le_upper_bound; lia| lia]. }
  destruct (Z.odd b); [| exact Hs].
  apply lxor_range32; [exact Hs | unfold POLY; lia].
Qed.
Lemma mm_loopAC14_range : forall i a b p, 0 <= b < 2^32 -> 0 <= p < 2^32 -> 0 <= mm_loop i a b p < 2^32.
Proof.
  induction i as [|i IH]; intros a b p Hb Hp; rewrite mm_loop_unfold; cbv zeta.
  - destruct (Z.testbit a (Z.of_nat 0)); cbn [andb]; [destruct (_ =? 0)|]; try apply lxor_range32; lia.
  - pose proof (lxor_range32 p b Hp Hb). pose proof (bstepAC14_range b Hb).
    destruct (Z.testbit a (Z.of_nat (S i))); cbn [andb]; [destruct (_ =? 0)|]; try lia; apply IH; lia.
Qed.
Lemma landM32AC14 : forall c, Z.land c 4294967295 = c mod 2^32.
Proof. intros c. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma land_mM32AC14 : forall mreg j x, 0 <= j <= 31 -> mreg = 2 ^ j -> 0 <= x < 2^32 ->
  Z.land (mreg + 4294967295) x = x mod 2 ^ j.
Proof.
  intros mreg j x Hj -> Hx. pose proof (pow2_le_31 j Hj) as P.
  assert (Ex : x = Z.land x (Z.ones 32)) by (rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  rewrite Ex at 1. rewrite (Z.land_comm x (Z.ones 32)), Z.land_assoc, (Z.land_ones (2 ^ j + 4294967295) 32) by lia.
  replace ((2 ^ j + 4294967295) mod 2 ^ 32) with (2 ^ j - 1).
  - apply land_ones_l. lia.
  - replace (2 ^ j + 4294967295) with ((2 ^ j - 1) + 1 * 2^32) by (change (2^32) with 4294967296; lia).
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.
Ltac ck_join2 n1 n2 okpc :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F _ ?fc ?rv ?m ?ro) =>
      let p1 := eval vm_compute in (bv_key (Z_to_bv 5 n1)) in
      let p2 := eval vm_compute in (bv_key (Z_to_bv 5 n2)) in
      let H := fresh "CONT" in
      enough (H : forall y1 y2 : word, evtF segs RNG Q (MS (tset p2 y2 (tset p1 y1 R)) F (Z_to_bv 64 okpc) fc rv m ro));
      [ | let y1 := fresh "y" in let y2 := fresh "y" in intros y1 y2;
          let g := lazymatch goal with |- ?g => g end in
          let g' := eval cbv beta iota delta [tset mkR] in g in change g' ]
  end.
Ltac ck_done2 n1 n2 :=
  lazymatch goal with
  | CONT : forall y1 y2 : word, evtF _ _ _ _ |- _ =>
      let v1 := reg_val n1 in let v2 := reg_val n2 in exact (CONT v1 v2)
  end.
Lemma zx32_litAC14 : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. f_equal. apply Z.mod_small. lia. Qed.
Section BODY.
  Variables (RNG : footprint)
            (ra spw gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (F : bvmap 5 word) (fc : bv 32) (m0 : amem).
  Hypothesis MI0 : mem_inv asegs m0.
  Hypothesis UX0 : unpoisoned m0 AX2N (AX2N + 128).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Notation ST pc x5 x10 x11 x12 x13 x17 x30 x31 x8 :=
    (MS (mkR ra spw gp tp x5 (Z_to_bv 64 2147450880) (Z_to_bv 64 2147483648) x8 s1 x10 x11 x12 x13
             (Z_to_bv 64 4294967295) (Z_to_bv 64 2147483648) (Z_to_bv 64 3988292384) x17
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p12600) (Z_to_bv 64
               18446744073709410079) x30 x31)
        F (Z_to_bv 64 pc) fc None m0 (seg_rom asegs)).
  Notation STF pc x5 x6 x7 x10 x11 x12 x13 x15 x17 x28 x29 x30 x31 x8 :=
    (MS (mkR ra spw gp tp x5 x6 x7 x8 s1 x10 x11 x12 x13 (Z_to_bv 64 4294967295) x15 (Z_to_bv 64 3988292384) x17
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
        F (Z_to_bv 64 pc) fc None m0 (seg_rom asegs)).
  Definition cmm_post (x6 x10 x11 x12 x13 : word) (res : Z) : machine_state -> Prop :=
    fun ms' => exists (P : Z) (x29 x30 x31 : word),
      ms' = ST 0x81ca4 x6 x10 x11 x12 x13 (Z_to_bv 64 P) x29 x30 x31 /\ P = res.
  Lemma comb_mm : forall (i : nat) (a b p mreg res : Z) (x6 x10 x11 x12 x31 : word),
    (i <= 31)%nat -> 0 <= a < 2^32 -> a mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < 2^32 -> 0 <= p < 2^32 -> mreg = 2 ^ Z.of_nat i -> res = mm_loop i a b p ->
    evtF asegs RNG (cmm_post x6 x10 x11 x12 (Z_to_bv 64 a) res)
         (ST 0x81d04 x6 x10 x11 x12 (Z_to_bv 64 a) (Z_to_bv 64 p) (Z_to_bv 64 mreg) (Z_to_bv 64 b) x31).
  Proof using RNG ra spw gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0. ltac2:(PinC.pin_clear [@RNG; @ra; @spw; @gp;
    @tp; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m0]).
    induction i as [|i IH]; intros a b p mreg res x6 x10 x11 x12 x31 Hi Ha Hanz Hb Hp Hmi HR.
    - change (Z.of_nat 0 + 1) with 1 in Hanz. change (2 ^ 1) with 2 in Hanz. change (Z.of_nat 0) with 0 in Hmi.
      assert (Ht : Z.testbit a 0 = true).
      { rewrite Z.bit0_odd. rewrite Zmod_odd in Hanz. destruct (Z.odd a); [reflexivity | exfalso; apply Hanz; reflexivity]. }
      assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
      assert (E2 : Z.land (mreg + 4294967295) a = 0)
        by (rewrite (land_mM32AC14 mreg 0 a ltac:(lia) Hmi Ha); apply Z.mod_1_r).
      assert (Hmr : 0 <= mreg < 2^64) by (rewrite Hmi; cbn; lia).
      assert (Hmr2 : 0 <= mreg + 4294967295 < 2^64) by (rewrite Hmi; cbn; lia).
      zstep. zstep. if_cases K; zify_cond K.
      { exfalso. rewrite E1, Hmi in K. cbn in K. lia. }
      zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
      { exfalso. rewrite E2 in K2. lia. }
      zstep.
      apply evtF_done. unfold cmm_post. eexists (Z.lxor p b), _, _, _. split; [reflexivity|].
      rewrite HR, (mm_loop_exit 0 a) by (first [exact Ht | apply Z.mod_1_r]). reflexivity.
    - set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (pow2_le_31 (Z.of_nat j) ltac:(lia)) as Pj.
      pose proof (pow2_le_31 (Z.of_nat i) ltac:(lia)) as Pi.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by lia; lia).
      pose proof (mod_pow2_succ a (Z.of_nat j) ltac:(lia)) as Hsplit.
      pose proof (Z.mod_pos_bound a (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      assert (Hm' : mreg ≫ 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (E2 : Z.land (mreg + 4294967295) a = a mod 2 ^ Z.of_nat j) by (apply land_mM32AC14; lia).
      pose proof (bstepAC14_range b Hb) as Hb'.
      assert (Hmr : 0 <= mreg < 2^64) by lia. assert (Hmr2 : 0 <= mreg + 4294967295 < 2^64) by lia.
      assert (NEXT : forall p' (x31' : word), 0 <= p' < 2^32 -> a mod 2 ^ Z.of_nat j <> 0 ->
                res = mm_loop i a (bstep b) p' ->
                evtF asegs RNG (cmm_post x6 x10 x11 x12 (Z_to_bv 64 a) res)
                     (ST 0x81cec x6 x10 x11 x12 (Z_to_bv 64 a) (Z_to_bv 64 p') (Z_to_bv 64 mreg) (Z_to_bv 64 b) x31')).
      { intros p' x31' Hp' Hnz HR'.
        zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite Hm', bstepAC14.
        apply IH; try lia; try (rewrite <- Hj; exact Hnz); try exact HR'. }
      zstep. zstep. if_cases K; zify_cond K.
      + assert (Ht : Z.testbit a (Z.of_nat j) = false).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [|reflexivity]. exfalso.
          assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        rewrite Ht in Hsplit.
        apply NEXT; [lia| lia|].
        rewrite HR, (mm_loop_skip i a) by exact Ht. reflexivity.
      + assert (Ht : Z.testbit a (Z.of_nat j) = true).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [reflexivity|]. exfalso.
          assert (E1 : Z.land mreg a = 0) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
        * assert (Hnz : a mod 2 ^ Z.of_nat j <> 0) by (rewrite E2 in K2; exact K2).
          apply NEXT; [apply lxor_range32; lia| exact Hnz|].
          rewrite HR, (mm_loop_go i a) by assumption. reflexivity.
        * assert (Hz : a mod 2 ^ Z.of_nat j = 0) by (rewrite E2 in K2; exact K2).
          zstep.
          apply evtF_done. unfold cmm_post. eexists (Z.lxor p b), _, _, _. split; [reflexivity|].
          rewrite HR, (mm_loop_exit j a) by assumption. reflexivity.
  Qed.
  Definition cloop_post (x10 x11 : word) (res : Z) : machine_state -> Prop :=
    fun ms' => exists (P : Z) (x6 x12 x13 x29 x30 x31 : word),
      ms' = ST 0x81d34 x6 x10 x11 x12 x13 (Z_to_bv 64 P) x29 x30 x31 /\ P = res.
  Lemma comb_loop : forall (fuel : nat) (n k p res : Z) (x10 x11 x13 x29 x30 x31 : word),
    0 < n < 2 ^ Z.of_nat fuel -> n < 2^63 -> 0 <= k -> k + Z.of_nat fuel < 2^32 -> 0 <= p < 2^32 ->
    res = x2n_loop fuel n k p ->
    evtF asegs RNG (cloop_post x10 x11 res)
         (ST 0x81cb0 (Z_to_bv 64 k) x10 x11 (Z_to_bv 64 n) x13 (Z_to_bv 64 p) x29 x30 x31).
  Proof using RNG ra spw gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0 MI0 UX0 RI RISH. ltac2:(PinC.pin_clear [@RNG;
    @ra; @spw; @gp; @tp; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m0; @MI0; @UX0; @RI;
    @RISH]).
    induction fuel as [|f IH]; intros n k p res x10 x11 x13 x29 x30 x31 Hn Hf Hk Hkf Hp HR.
    { exfalso. change (2 ^ Z.of_nat 0) with 1 in Hn. lia. }
    assert (SH : 0 <= n ≫ 1 < 2 ^ Z.of_nat f).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
      replace (Z.of_nat (S f)) with (Z.of_nat f + 1) in Hn by lia. rewrite Z.pow_add_r in Hn by lia. change (2^1) with 2 in Hn.
      Z.div_mod_to_equations. lia. }
    assert (SH63 : n ≫ 1 < 2^63) by (rewrite Z.shiftr_div_pow2 by lia; change (2^1) with 2; Z.div_mod_to_equations; lia).
    (* the latch (0x81ca4): n >>= 1; k++; leave on n = 0 *)
    assert (LATCH : forall (P : Z) (x13' x29' x30' x31' : word), 0 <= P < 2^32 ->
              res = x2n_loop f (n ≫ 1) (k + 1) P ->
              evtF asegs RNG (cloop_post x10 x11 res)
                   (ST 0x81ca4 (Z_to_bv 64 k) x10 x11 (Z_to_bv 64 n) x13' (Z_to_bv 64 P) x29' x30' x31')).
    { intros P x13' x29' x30' x31' HP HR'.
      zstep. zstep. zstep. if_cases K2; zify_cond K2.
      - apply evtF_done. unfold cloop_post. eexists P, _, _, _, _, _, _. split; [reflexivity|].
        rewrite HR', K2, x2n_loop_done. reflexivity.
      - apply IH; first [lia | exact HR']. }
    rewrite (x2n_loop_step f n k) in HR by lia.
    zstep. zstep. if_cases K1; zify_cond K1.
    - assert (OD : Z.odd n = false).
      { rewrite <- Z.bit0_odd. apply Z.bits_inj_iff in K1. specialize (K1 0). rewrite Z.land_spec, Z.bits_0 in K1.
        change (Z.testbit 1 0) with true in K1. rewrite andb_true_r in K1. exact K1. }
      rewrite OD in HR. apply LATCH; [exact Hp| exact HR].
    - assert (OD : Z.odd n = true).
      { destruct (Z.odd n) eqn:E; [reflexivity|]. exfalso. apply K1.
        apply Z.bits_inj'. intros b Hb. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.eq_dec b 0) as [->|NZ]; [rewrite Z.bit0_odd, E; reflexivity|].
        replace (Z.testbit 1 b) with false; [apply andb_false_r|]. symmetry. apply (testbit_high 1 1 b); lia. }
      rewrite OD in HR.
      set (idx := k mod 32) in *. assert (Hidx : 0 <= idx < 32) by (subst idx; apply Z.mod_pos_bound; lia).
      set (a := x2n idx) in *. pose proof (x2n_range idx) as Ha. fold a in Ha.
      assert (Hanz : a mod 2 ^ (Z.of_nat 31 + 1) <> 0) by (subst a; apply x2n_nz_mod; exact Hidx).
      zstep. zstep. zstep. if_cases KU; zify_cond KU.
      { exfalso. exact (x2n_guard_dead k 18446744073709410079 ltac:(lia) KU). }   (* the UBSan table-bound check *)
      zstep.
      setreg 13 (Z_to_bv 64 (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx))
        ltac:(f_equal; subst idx; rewrite Z.shiftl_mul_pow2 by lia; change 31 with (Z.ones 5); rewrite Z.land_ones by lia; change (2^5) with 32; change (2^2) with 4; lia).
      destruct (unpoisoned_check_rd asegs m0 AX2N (AX2N + 128) (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx) 4 UX0
                  ltac:(unfold AX2N; lia) ltac:(unfold AX2N; lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK).
      unfold shad, ASHOFF in RD. replace (2147450880 + Z.shiftr (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx) 3)
        with (Z.shiftr (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx) 3 + 2147450880) in RD by lia.
      pose proof (sval_range b) as SR.
      pose proof (x2n_read m0 idx (Z_to_bv 64 (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx)) MI0 Hidx eq_refl) as
        RDT. fold a in RDT.
      zstep. zstep. zstep. rewrite sxb_sval.
      ck_join2 30 31 0x81cd8.
      { zstep. if_cases KS; zify_cond KS; [| ck_done2 30 31].
        zstep. zstep. zstep. if_cases KB; zify_lts KB; [ck_done2 30 31|].
        exfalso. Z.div_mod_to_equations. lia. }
      zstep. rewrite (zx32_litAC14 a Ha). zstep. zstep. zstep. zstep.
      eapply evtF_cut.
      { eapply (comb_mm 31%nat a p 0 2147483648); try lia; try reflexivity. }
      cbv beta. intros ms' (P & x29' & x30' & x31' & -> & HP).
      apply LATCH; [rewrite HP; apply mm_loopAC14_range; lia|].
      rewrite HR, HP. unfold multmodp. reflexivity.
  Qed.
  Definition cfin_post (x5 x6 x7 x11 x17 x28 x29 x30 x31 x8 : word) (res : Z) : machine_state -> Prop :=
    fun ms' => exists (P : Z) (x10 x13 x15 : word),
      ms' = STF 0x81d74 x5 x6 x7 x10 x11 (Z_to_bv 64 P) x13 x15 x17 x28 x29 x30 x31 x8 /\ P = res.
  Lemma comb_fin : forall (i : nat) (a b p mreg res : Z) (x5 x6 x7 x11 x13 x28 x29 x30 x31 x8 : word),
    (i <= 31)%nat -> 0 <= a < 2^64 -> a mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < 2^32 -> 0 <= p < 2^32 -> mreg = 2 ^ Z.of_nat i -> res = mm_loop i a b p ->
    evtF asegs RNG (cfin_post x5 x6 x7 x11 (Z_to_bv 64 a) x28 x29 x30 x31 x8 res)
         (STF 0x81d5c x5 x6 x7 (Z_to_bv 64 b) x11 (Z_to_bv 64 p) x13 (Z_to_bv 64 mreg) (Z_to_bv 64 a) x28 x29 x30 x31 x8).
  Proof using RNG ra spw gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m0. ltac2:(PinC.pin_clear [@RNG; @ra; @spw; @gp;
    @tp; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m0]).
    induction i as [|i IH]; intros a b p mreg res x5 x6 x7 x11 x13 x28 x29 x30 x31 x8 Hi Ha Hanz Hb Hp Hmi HR.
    - change (Z.of_nat 0 + 1) with 1 in Hanz. change (2 ^ 1) with 2 in Hanz. change (Z.of_nat 0) with 0 in Hmi.
      assert (Ht : Z.testbit a 0 = true).
      { rewrite Z.bit0_odd. rewrite Zmod_odd in Hanz. destruct (Z.odd a); [reflexivity | exfalso; apply Hanz; reflexivity]. }
      assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
      assert (E2 : Z.land (mreg + -1) a = 0) by (rewrite Hmi; reflexivity).
      assert (Hmr : 0 <= mreg < 2^64) by (rewrite Hmi; cbn; lia). assert (Hmr1 : 0 <= mreg + -1 < 2^64) by (rewrite Hmi; cbn; lia).
      zstep. zstep. if_cases K; zify_cond K.
      { exfalso. rewrite E1, Hmi in K. cbn in K. lia. }
      zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
      { exfalso. rewrite E2 in K2. lia. }
      apply evtF_done. unfold cfin_post. eexists (Z.lxor p b), _, _, _. split; [reflexivity|].
      rewrite HR, (mm_loop_exit 0 a) by (first [exact Ht | apply Z.mod_1_r]). reflexivity.
    - set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (pow2_le_31 (Z.of_nat j) ltac:(lia)) as Pj.
      pose proof (pow2_le_31 (Z.of_nat i) ltac:(lia)) as Pi.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by lia; lia).
      pose proof (mod_pow2_succ a (Z.of_nat j) ltac:(lia)) as Hsplit.
      pose proof (Z.mod_pos_bound a (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      assert (Hm' : mreg ≫ 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (E2 : Z.land (mreg + -1) a = a mod 2 ^ Z.of_nat j).
      { replace (mreg + -1) with (2 ^ Z.of_nat j - 1) by lia. apply land_ones_l. lia. }
      pose proof (bstepAC14_range b Hb) as Hb'.
      assert (Hmr : 0 <= mreg < 2^64) by lia. assert (Hmr1 : 0 <= mreg + -1 < 2^64) by lia.
      assert (NEXT : forall p' (x13' : word), 0 <= p' < 2^32 -> a mod 2 ^ Z.of_nat j <> 0 ->
                res = mm_loop i a (bstep b) p' ->
                evtF asegs RNG (cfin_post x5 x6 x7 x11 (Z_to_bv 64 a) x28 x29 x30 x31 x8 res)
                     (STF 0x81d44 x5 x6 x7 (Z_to_bv 64 b) x11 (Z_to_bv 64 p') x13' (Z_to_bv 64 mreg) (Z_to_bv 64 a) x28 x29 x30 x31 x8)).
      { intros p' x13' Hp' Hnz HR'.
        zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite Hm', bstepAC14.
        apply IH; try lia; try (rewrite <- Hj; exact Hnz); try exact HR'. }
      zstep. zstep. if_cases K; zify_cond K.
      + assert (Ht : Z.testbit a (Z.of_nat j) = false).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [|reflexivity]. exfalso.
          assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        rewrite Ht in Hsplit.
        apply NEXT; [lia| lia|].
        rewrite HR, (mm_loop_skip i a) by exact Ht. reflexivity.
      + assert (Ht : Z.testbit a (Z.of_nat j) = true).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [reflexivity|]. exfalso.
          assert (E1 : Z.land mreg a = 0) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
        * assert (Hnz : a mod 2 ^ Z.of_nat j <> 0) by (rewrite E2 in K2; exact K2).
          apply NEXT; [apply lxor_range32; lia| exact Hnz|].
          rewrite HR, (mm_loop_go i a) by assumption. reflexivity.
        * assert (Hz : a mod 2 ^ Z.of_nat j = 0) by (rewrite E2 in K2; exact K2).
          apply evtF_done. unfold cfin_post. eexists (Z.lxor p b), _, _, _. split; [reflexivity|].
          rewrite HR, (mm_loop_exit j a) by assumption. reflexivity.
  Qed.
End BODY.
Theorem crc32_combine_proofA : crc32_combine_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         Fr fc m lo crc1 crc2 len2 MI ST LOS KLO GOT SHB CKSH E0 E1 E2 Hc1 Hc2 Hlen RI RISH RSTK.
  subst a0 a1 a2. unfold ACK_COMBINE. unfold CK_COMBINE_STACK in *.

  pose proof (x2nmodp_range_any len2 3) as Hxr.
  assert (Hxnz : x2nmodp len2 3 mod 2 ^ 32 <> 0).
  { pose proof (x2nmodp_nz_any len2 3 ltac:(lia)) as H. exact H. }
  assert (Hx0 : x2nmodp len2 3 <> 0) by (intro E; apply Hxnz; rewrite E; reflexivity).
  assert (COMB : crc32_combine crc1 crc2 len2 = Z.lxor (mm_loop 31 (x2nmodp len2 3) crc1 0) (crc2 mod 2^32)).
  { unfold crc32_combine, crc32_combine64, crc32_combine_op, crc32_combine_gen64.
    rewrite (proj2 (Z.ltb_ge len2 0)) by lia. rewrite (proj2 (Z.eqb_neq _ 0) Hx0).
    unfold multmodp, M32. rewrite !landM32AC14, (Z.mod_small crc1) by lia. reflexivity. }
  rewrite COMB. clear COMB.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (x2n_unpoisoned m CKSH) as UX.
  pose proof KLO as KLO'. unfold KHIGH in KLO'.
  carve_frame 16%nat ST.
  zstep. zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
    lazymatch goal with MU1 : munch _ m m1 |- _ =>
      pose proof (unpoisoned_mu _ lo m m1 AX2N (AX2N + 128) UX MU1
                    ltac:(cbn; lia) ltac:(unfold AX2N, KHIGH in *; lia) KLO) as UX1
    end end.
  zstep. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?unsigned_lit in K0 by lia. lia. }
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* from 0x81d38: p := 0; b := crc1 & 0xffffffff; the combine_op loop; the exit *)
  assert (TAIL : forall (P : Z) (x5 x6 x7 x8 x12 x13 x28 x29 x30 x31 : word), P = x2nmodp len2 3 ->
            evtF asegs RNG (ck_postA 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Fr fc
                              (Z.lxor (mm_loop 31 (x2nmodp len2 3) crc1 0) (crc2 mod 2^32)) lo m)
                 (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp x5 x6 x7 x8 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) x12 x13
                          (Z_to_bv 64 4294967295) (Z_to_bv 64 2147483648) (Z_to_bv 64 3988292384) (Z_to_bv 64 P)
                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                     Fr (Z_to_bv 64 0x81d38) fc None m1 (seg_rom asegs))).
  { intros P x5 x6 x7 x8 x12 x13 x28 x29 x30 x31 HP.
    pose proof Hxr as HPr. rewrite <- HP in HPr.
    zstep. zstep. rewrite landM32AC14, (Z.mod_small crc1) by lia. zstep.
    eapply evtF_cut.
    { eapply (comb_fin RNG) with (i := 31%nat) (a := P) (b := crc1) (p := 0) (mreg := 2147483648)
        (res := mm_loop 31 P crc1 0); try eassumption; try lia; try reflexivity.
      all: (change (2 ^ (Z.of_nat 31 + 1)) with (2^32); rewrite HP; exact Hxnz). }
    cbv beta. intros ms' (P2 & x10' & x13' & x15' & -> & HP2).
    assert (HP2r : 0 <= P2 < 2^64) by (rewrite HP2; pose proof (mm_loopAC14_range 31 P crc1 0 ltac:(lia) ltac:(lia)); lia).
    zstep. zstep. zstep. zstep. zstep. zstep.
    setreg 10 (Z_to_bv 64 (Z.lxor (mm_loop 31 (x2nmodp len2 3) crc1 0) (crc2 mod 2^32)))
      ltac:(f_equal; rewrite landM32AC14, HP2, HP; reflexivity).
    release_frame FR ST (bv_unsigned sp). finish. }
  zstep. if_cases K; zify_cond K.
  - (* len2 = 0: the op is x^0 *)
    rewrite ?unsigned_lit in K by lia. subst len2.
    apply TAIL. reflexivity.
  - rewrite ?unsigned_lit in K by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply evtF_cut.
    { eapply (comb_loop RNG) with (fuel := 64%nat) (n := len2) (k := 3) (p := 2147483648) (res := x2nmodp len2 3);
        try eassumption; try lia.
      unfold x2nmodp, X0. reflexivity. }
    cbv beta. intros ms' (P & x6 & x12 & x13 & x29 & x30 & x31 & -> & HP).
    zstep. if_cases KZ; zify_cond KZ.
    { exfalso. apply Hx0. rewrite <- HP. pose proof Hxr. rewrite <- HP in *. lia. }
    apply TAIL. exact HP.
Qed.
End CrcB_comb.
Module CrcB_cop.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image Arr Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.
Import CkBImg BothChecksumStatementsAndImage.CkBIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P7.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
(** From the walk of zshared/P7.v, with crc32_combine_op's code in the ASan+UBSan build checked by computation *)
Theorem crc32_combine_op_proofA : crc32_combine_op_stmtA.
Proof.
  assert (C : code_ok asegs Symbols.AsanUbsan.s_f_81bd4 P7.crc32_combine_op_items)
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (P7.crc32_combine_op_w asegs Symbols.AsanUbsan.s_f_81bd4 C).
Qed.
End CrcB_cop.
Module CrcB_gen.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkTables CkModel.
Import CkTables CkModel ChecksumModel.CkMultmodp.
Import C78.CrcAGlue C78.CrcATac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.
Import CkBImg BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C8_3.CrcBGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_enrich ::= rewrite ?shad_div in *; unfold ASHOFF, KLOW, KHIGH, KEND in *; rewrite ?Z.shiftr_div_pow2 in * by lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma bstepAG14 : forall b,
  Z.lxor (b ≫ 1) (Z.land (bv_signed (Z_to_bv 64 (b ≪ 63)) ≫ 63 mod 18446744073709551616) 3988292384) = bstep b.
Proof.
  intros b. change 18446744073709551616 with (2^64). rewrite sra63_odd. unfold bstep, POLY.
  destruct (Z.odd b); [reflexivity | rewrite Z.land_0_l, Z.lxor_0_r; reflexivity].
Qed.
Lemma bstepAG14_range : forall b, 0 <= b < 2^32 -> 0 <= bstep b < 2^32.
Proof.
  intros b Hb. unfold bstep.
  assert (Hs : 0 <= b ≫ 1 < 2^32).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia|].
    apply (Z.le_lt_trans _ b); [apply Z.div_le_upper_bound; lia| lia]. }
  destruct (Z.odd b); [| exact Hs].
  apply lxor_range32; [exact Hs | unfold POLY; lia].
Qed.
Lemma mm_loopAG14_range : forall i a b p, 0 <= b < 2^32 -> 0 <= p < 2^32 -> 0 <= mm_loop i a b p < 2^32.
Proof.
  induction i as [|i IH]; intros a b p Hb Hp; rewrite mm_loop_unfold; cbv zeta.
  - destruct (Z.testbit a (Z.of_nat 0)); cbn [andb]; [destruct (_ =? 0)|]; try apply lxor_range32; lia.
  - pose proof (lxor_range32 p b Hp Hb). pose proof (bstepAG14_range b Hb).
    destruct (Z.testbit a (Z.of_nat (S i))); cbn [andb]; [destruct (_ =? 0)|]; try lia; apply IH; lia.
Qed.
Lemma zx32_litAG14 : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. f_equal. apply Z.mod_small. lia. Qed.
Ltac ck_join2 n1 n2 okpc :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F _ ?fc ?rv ?m ?ro) =>
      let p1 := eval vm_compute in (bv_key (Z_to_bv 5 n1)) in
      let p2 := eval vm_compute in (bv_key (Z_to_bv 5 n2)) in
      let H := fresh "CONT" in
      enough (H : forall y1 y2 : word, evtF segs RNG Q (MS (tset p2 y2 (tset p1 y1 R)) F (Z_to_bv 64 okpc) fc rv m ro));
      [ | let y1 := fresh "y" in let y2 := fresh "y" in intros y1 y2;
          let g := lazymatch goal with |- ?g => g end in
          let g' := eval cbv beta iota delta [tset mkR] in g in change g' ]
  end.
Ltac ck_done2 n1 n2 :=
  lazymatch goal with
  | CONT : forall y1 y2 : word, evtF _ _ _ _ |- _ =>
      let v1 := reg_val n1 in let v2 := reg_val n2 in exact (CONT v1 v2)
  end.
Section BODY.
  Variables (RNG : footprint)
            (ra spw gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m0 : amem).
  Hypothesis MI0 : mem_inv asegs m0.
  Hypothesis UX0 : unpoisoned m0 AX2N (AX2N + 128).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Notation ST pc x6 x7 x28 x10 x11 x12 x13 :=
    (MS (mkR ra spw gp tp (Z_to_bv 64 3988292384) x6 x7 s0 s1 x10 x11 x12 x13 (Z_to_bv 64 2147483648)
             (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p12600) (Z_to_bv 64 2147450880) (Z_to_bv 64
               18446744073709410079)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m0 (seg_rom asegs)).
  Definition gmm_post (x10 x13 : word) (res : Z) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x12 : word), ms' = ST 0x81b1c x5 x6 x7 x10 (Z_to_bv 64 res) x12 x13.
  Lemma gen_mm : forall (i : nat) (a b p mreg res : Z) (x7 x10 x13 : word),
    (i <= 31)%nat -> 0 <= a < 2^32 -> a mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < 2^32 -> 0 <= p < 2^32 -> mreg = 2 ^ Z.of_nat i ->
    res = mm_loop i a b p ->
    evtF asegs RNG (gmm_post x10 x13 res)
         (ST 0x81b7c (Z_to_bv 64 b) (Z_to_bv 64 mreg) x7 x10 (Z_to_bv 64 p) (Z_to_bv 64 a) x13).
  Proof using RNG ra spw gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 F fc m0. ltac2:(PinC.pin_clear [@RNG; @ra;
    @spw; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t4; @t5; @t6; @F; @fc; @m0]).
    induction i as [|i IH]; intros a b p mreg res x7 x10 x13 Hi Ha Hanz Hb Hp Hmi HR.
    - (* bit 0: the last one *)
      change (Z.of_nat 0 + 1) with 1 in Hanz. change (2 ^ 1) with 2 in Hanz. change (Z.of_nat 0) with 0 in Hmi.
      assert (Ht : Z.testbit a 0 = true).
      { rewrite Z.bit0_odd. rewrite Zmod_odd in Hanz. destruct (Z.odd a); [reflexivity | exfalso; apply Hanz; reflexivity]. }
      assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, Ht by lia; reflexivity).
      assert (E2 : Z.land (mreg + -1) a = 0) by (rewrite Hmi; reflexivity).
      assert (Hmr : 0 <= mreg < 2^64) by (rewrite Hmi; cbn; lia). assert (Hmr1 : 0 <= mreg + -1 < 2^64) by (rewrite Hmi; cbn; lia).
      zstep. zstep. if_cases K; zify_cond K.
      { exfalso. rewrite E1, Hmi in K. cbn in K. lia. }
      zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
      { exfalso. rewrite E2 in K2. lia. }
      zstep.
      apply evtF_done. unfold gmm_post. subst res. rewrite (mm_loop_exit 0 a) by (first [exact Ht | apply Z.mod_1_r]).
      eexists _, _, _, _. reflexivity.
    - (* bit j = i + 1 *)
      set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (pow2_le_31 (Z.of_nat j) ltac:(lia)) as Pj.
      pose proof (pow2_le_31 (Z.of_nat i) ltac:(lia)) as Pi.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by lia; lia).
      pose proof (mod_pow2_succ a (Z.of_nat j) ltac:(lia)) as Hsplit.
      pose proof (Z.mod_pos_bound a (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      assert (Hm' : mreg ≫ 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (E2 : Z.land (mreg + -1) a = a mod 2 ^ Z.of_nat j).
      { replace (mreg + -1) with (2 ^ Z.of_nat j - 1) by lia. apply land_ones_l. lia. }
      pose proof (bstepAG14_range b Hb) as Hb'.
      assert (Hmr : 0 <= mreg < 2^64) by lia. assert (Hmr1 : 0 <= mreg + -1 < 2^64) by lia.
      (* the shift block (0x81b64), then the loop at bit i *)
      assert (NEXT : forall p' (x7' : word), 0 <= p' < 2^32 -> a mod 2 ^ Z.of_nat j <> 0 ->
                res = mm_loop i a (bstep b) p' ->
                evtF asegs RNG (gmm_post x10 x13 res)
                     (ST 0x81b64 (Z_to_bv 64 b) (Z_to_bv 64 mreg) x7' x10 (Z_to_bv 64 p') (Z_to_bv 64 a) x13)).
      { intros p' x7' Hp' Hnz HR'.
        zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite Hm', bstepAG14.
        apply IH; try lia; try (rewrite <- Hj; exact Hnz); try exact HR'. }
      zstep. zstep. if_cases K; zify_cond K.
      + (* bit j clear *)
        assert (Ht : Z.testbit a (Z.of_nat j) = false).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [|reflexivity]. exfalso.
          assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        rewrite Ht in Hsplit.
        apply NEXT; [lia| lia|].
        rewrite HR, (mm_loop_skip i a) by exact Ht. reflexivity.
      + assert (Ht : Z.testbit a (Z.of_nat j) = true).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [reflexivity|]. exfalso.
          assert (E1 : Z.land mreg a = 0) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
        * (* a lower bit left: shift, go on *)
          assert (Hnz : a mod 2 ^ Z.of_nat j <> 0) by (rewrite E2 in K2; exact K2).
          apply NEXT; [apply lxor_range32; lia| exact Hnz|].
          rewrite HR, (mm_loop_go i a) by assumption. reflexivity.
        * (* no lower bit left: exit *)
          assert (Hz : a mod 2 ^ Z.of_nat j = 0) by (rewrite E2 in K2; exact K2).
          zstep.
          apply evtF_done. unfold gmm_post. subst res. rewrite (mm_loop_exit j a) by assumption.
          eexists _, _, _, _. reflexivity.
  Qed.
  Definition gloop_post (res : Z) : machine_state -> Prop :=
    fun ms' => exists (P : Z) (x5 x6 x7 x10 x12 x13 : word),
      ms' = ST 0x81bb0 x5 x6 x7 x10 (Z_to_bv 64 P) x12 x13 /\ P = res.
  Lemma gen_loop : forall (fuel : nat) (n k p res : Z) (x6 x7 x11 x12 : word),
    0 < n < 2 ^ Z.of_nat fuel -> n < 2^63 -> 0 <= k -> k + Z.of_nat fuel < 2^32 -> 0 <= p < 2^32 ->
    res = x2n_loop fuel n k p ->
    evtF asegs RNG (gloop_post res)
         (ST 0x81b2c (Z_to_bv 64 p) x6 x7 (Z_to_bv 64 n) x11 x12 (Z_to_bv 64 k)).
  Proof using RNG ra spw gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 F fc m0 MI0 UX0 RI RISH.
    ltac2:(PinC.pin_clear [@RNG; @ra; @spw; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t4;
    @t5; @t6; @F; @fc; @m0; @MI0; @UX0; @RI; @RISH]).
    induction fuel as [|f IH]; intros n k p res x6 x7 x11 x12 Hn Hf Hk Hkf Hp HR.
    { exfalso. change (2 ^ Z.of_nat 0) with 1 in Hn. lia. }
    assert (SH : 0 <= n ≫ 1 < 2 ^ Z.of_nat f).
    { rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
      replace (Z.of_nat (S f)) with (Z.of_nat f + 1) in Hn by lia. rewrite Z.pow_add_r in Hn by lia. change (2^1) with 2 in Hn.
      Z.div_mod_to_equations. lia. }
    assert (SH63 : n ≫ 1 < 2^63) by (rewrite Z.shiftr_div_pow2 by lia; change (2^1) with 2; Z.div_mod_to_equations; lia).
    (* the latch (0x81b1c): n >>= 1; k++; t0 := a1; leave on n = 0 *)
    assert (LATCH : forall (P : Z) (x5' x6' x7' x12' : word), 0 <= P < 2^32 ->
              res = x2n_loop f (n ≫ 1) (k + 1) P ->
              evtF asegs RNG (gloop_post res)
                   (ST 0x81b1c x5' x6' x7' (Z_to_bv 64 n) (Z_to_bv 64 P) x12' (Z_to_bv 64 k))).
    { intros P x5' x6' x7' x12' HP HR'.
      zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
      - (* n >> 1 = 0: leave *)
        apply evtF_done. unfold gloop_post. eexists P, _, _, _, _, _, _. split; [reflexivity|].
        rewrite HR', K2, x2n_loop_done. reflexivity.
      - apply IH; first [lia | exact HR']. }
    rewrite (x2n_loop_step f n k) in HR by lia.
    zstep. zstep. if_cases K1; zify_cond K1.
    - (* even: a1 := t0, to the latch *)
      assert (OD : Z.odd n = false).
      { rewrite <- Z.bit0_odd. apply Z.bits_inj_iff in K1. specialize (K1 0). rewrite Z.land_spec, Z.bits_0 in K1.
        change (Z.testbit 1 0) with true in K1. rewrite andb_true_r in K1. exact K1. }
      rewrite OD in HR. zstep. apply LATCH; [exact Hp| exact HR].
    - (* odd: p := multmodp (x2n_table[k & 31], p), behind the ASan check of the load *)
      assert (OD : Z.odd n = true).
      { destruct (Z.odd n) eqn:E; [reflexivity|]. exfalso. apply K1.
        apply Z.bits_inj'. intros b Hb. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.eq_dec b 0) as [->|NZ]; [rewrite Z.bit0_odd, E; reflexivity|].
        replace (Z.testbit 1 b) with false; [apply andb_false_r|]. symmetry. apply (testbit_high 1 1 b); lia. }
      rewrite OD in HR.
      set (idx := k mod 32) in *. assert (Hidx : 0 <= idx < 32) by (subst idx; apply Z.mod_pos_bound; lia).
      set (a := x2n idx) in *. pose proof (x2n_range idx) as Ha. fold a in Ha.
      assert (Hanz : a mod 2 ^ (Z.of_nat 31 + 1) <> 0) by (subst a; apply x2n_nz_mod; exact Hidx).
      zstep. zstep. zstep. if_cases KU; zify_cond KU.
      { exfalso. exact (x2n_guard_dead k 18446744073709410079 ltac:(lia) KU). }   (* the UBSan table-bound check *)
      zstep.
      setreg 12 (Z_to_bv 64 (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx))
        ltac:(f_equal; subst idx; rewrite Z.shiftl_mul_pow2 by lia; change 31 with (Z.ones 5); rewrite Z.land_ones by lia; change (2^5) with 32; change (2^2) with 4; lia).
      destruct (unpoisoned_check_rd asegs m0 AX2N (AX2N + 128) (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx) 4 UX0
                  ltac:(unfold AX2N; lia) ltac:(unfold AX2N; lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK).
      unfold shad, ASHOFF in RD. replace (2147450880 + Z.shiftr (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx) 3)
        with (Z.shiftr (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx) 3 + 2147450880) in RD by lia.
      pose proof (sval_range b) as SR.
      pose proof (x2n_read m0 idx (Z_to_bv 64 (Symbols.AsanUbsan.Sec.s_rodata_p12600 + 4 * idx)) MI0 Hidx eq_refl) as
        RDT. fold a in RDT.
      zstep. zstep. zstep. rewrite sxb_sval.
      ck_join2 11 7 0x81b54.
      { zstep. if_cases KS; zify_cond KS; [| ck_done2 11 7].
        zstep. zstep. zstep. if_cases KB; zify_lts KB; [ck_done2 11 7|].
        exfalso. Z.div_mod_to_equations. lia. }
      zstep. zstep. rewrite (zx32_litAG14 a Ha). zstep. zstep.
      eapply evtF_cut.
      { eapply (gen_mm 31%nat a p 0 2147483648); try lia; try reflexivity. }
      cbv beta. intros ms' (x5' & x6' & x7' & x12' & ->).
      apply LATCH; [apply mm_loopAG14_range; lia|].
      rewrite HR. unfold multmodp. reflexivity.
  Qed.
End BODY.
Theorem crc32_combine_gen_proofA : crc32_combine_gen_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         Fr fc m lo len2 MI ST LOS KLO GOT SHB CKSH E0 Hlen RI RISH RSTK.
  subst a0. unfold ACK_GEN. unfold CK_GEN_STACK in *.
  assert (GEN : crc32_combine_gen len2 = x2nmodp len2 3)
    by (unfold crc32_combine_gen, crc32_combine_gen64; rewrite (proj2 (Z.ltb_ge len2 0)) by lia; reflexivity).
  rewrite GEN. clear GEN.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (x2n_unpoisoned m CKSH) as UX.
  pose proof KLO as KLO'. unfold KHIGH in KLO'.
  carve_frame 16%nat ST.
  zstep. zstep.
  zstep. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?unsigned_lit in K0 by lia. lia. }
  zstep. zstep. if_cases K; zify_cond K.
  - (* len2 = 0: x^0 *)
    rewrite ?unsigned_lit in K by lia. subst len2.
    zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp). finish.
  - rewrite ?unsigned_lit in K by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      lazymatch goal with MU1 : munch _ m m1 |- _ =>
        pose proof (unpoisoned_mu _ lo m m1 AX2N (AX2N + 128) UX MU1
                      ltac:(cbn; lia) ltac:(unfold AX2N, KHIGH in *; lia) KLO) as UX1
      end end.
    eapply evtF_cut.
    { eapply (gen_loop RNG) with (fuel := 64%nat) (n := len2) (k := 3) (p := 2147483648) (res := x2nmodp len2 3);
        try eassumption; try lia.
      unfold x2nmodp, X0. reflexivity. }
    cbv beta. intros ms' (P & x5 & x6 & x7 & x10 & x12 & x13 & -> & HP).
    zstep. zstep. zstep. zstep.
    setreg 10 (Z_to_bv 64 (x2nmodp len2 3)) ltac:(f_equal; symmetry; exact HP).
    release_frame FR ST (bv_unsigned sp). finish.
Qed.
End CrcB_gen.
Module AKit2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AKit.
Import C8_1.AKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma le1_sym : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof using . ltac2:(PinC.pin_clear []).
  intros z. unfold le1. rewrite unsigned_lit_wrap. cbn. f_equal. apply Z_to_bv8_mod.
  apply Z.mod_mod_divide. exists (2^56). reflexivity.
Qed.
End CANSEC1.
Ltac sym_store_bytes :=
  try (lazymatch goal with
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_sym z)
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) => change (Z_to_le_bytes 1 z) with (le1 (Z_to_bv 64 z)); rewrite (le1_sym z)
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => change (Z_to_le_bytes 2 z) with (le2 (Z_to_bv 64 z))
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z))
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z))
       end).
Ltac sstep := step; sym_store_bytes; mem_after_store_opt.
Ltac snapshot W MUx WMx :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MUx; pose proof (wmono_refl bsegs m) as WMx end.
Ltac xport H MUx WMx tac :=
  lazymatch type of MUx with munch ?W ?m0 ?m =>
  lazymatch type of H with
  | rw_cells _ m0 ?A ?cs =>
    apply (rw_cells_transport bsegs W m0 m A cs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ fst snd length]; tac ]
  | u64arr _ m0 ?A ?xs =>
    apply (u64arr_transport bsegs W m0 m A xs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; rewrite ?upd_length; tac ]
  | u32arr _ m0 ?A ?xs =>
    apply (u32arr_transport bsegs W m0 m A xs) in H;
    [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; rewrite ?upd_length; tac ]
  | stk _ m0 ?lo ?hi =>
    apply (stk_transport_disjoint bsegs W m0 m lo hi) in H; [ | exact MUx | exact WMx | cbn [disjoint_from fst snd]; tac ]
  end end.
Ltac carry H MUx WMx tac := unbox H; xport H MUx WMx tac.
Ltac with_box D tac := let D' := fresh "DX" in pose proof D as D'; unbox D'; tac.
Ltac unboxed D := let D' := fresh "DX" in pose proof D as D'; unbox D'; exact D'.
Ltac addr_diff_guard k :=
  lazymatch eval vm_compute in ((0 <=? k) && (k <=? 4096))%Z with true => k end.
Ltac addr_diff_of_c8_3 E A :=
  lazymatch E with
  | Z.add ?X ?c1 =>
      lazymatch A with
      | Z.add X ?c2 => let c1 := zlit c1 in let c2 := zlit c2 in let k := eval vm_compute in (c1 - c2)%Z in addr_diff_guard k
      | X => let k := zlit c1 in addr_diff_guard k
      | _ => let e := zlit E in let a := zlit A in let k := eval vm_compute in (e - a)%Z in addr_diff_guard k
      end
  | _ =>
      lazymatch A with
      | Z.add E ?c2 => let c2 := zlit c2 in let k := eval vm_compute in (- c2)%Z in addr_diff_guard k
      | E => constr:(0%Z)
      | _ => let e := zlit E in let a := zlit A in let k := eval vm_compute in (e - a)%Z in addr_diff_guard k
      end
  end.
Local Ltac addr_diff E A ::= addr_diff_of_c8_3 E A.
End AKit2.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::= AKit2.addr_diff_of_c8_3 E A.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SharedRuntimeWalks.
Module F_adrain.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase C8_1.AQConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AKit.
Import C8_1.AKit C8_3.AKit2 C8_1.AKitQ.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__code_AU
  : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs 0x34440
  (SharedRuntimeWalks.DrainPShared._ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__items
  0x345e4 0x656f0 0x1243e 0x17e96 0x6b67c).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition drain_post (gfull : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb gnb gfst glst gqb lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); (0x9e808, 0x9e808 + 4); (0x9e810, 0x9e810 + 32); (glst, glst + 8)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' (t + 80) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m' 0x9e808 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m' 0x9e810 [C8 (Z_to_bv 64 (gnb + nb)); C8 (Z_to_bv 64 (if gfull then gfst else fst)); C8 (Z_to_bv 64 lst);
                                   C8 (Z_to_bv 64 (gqb + qb))]
    /\ (if gfull then rw_cells bsegs m' glst [C8 (Z_to_bv 64 fst)] else True).
Lemma drain_norecycle_spec : forall (gfull : bool) (t glst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst lst qb gnb gfst gqb gnx lo : Z),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv bsegs m ->
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 (t + 80) ->
  rw_cells bsegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  rw_cells bsegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m AQ_GCACHE [C8 (Z_to_bv 64 gnb); C8 (Z_to_bv 64 gfst); C8 (Z_to_bv 64 glst); C8 (Z_to_bv 64 gqb)] ->
  0 <= gnb < 2^62 -> 0 <= gqb -> gqb + qb <= Q_MAX -> 0 <= gfst < 2^64 -> 0 <= glst < 2^64 ->
  rw_cells bsegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX)] ->
  (if gfull then 0 < gnb /\ rw_cells bsegs m glst [C8 (Z_to_bv 64 gnx)] /\ AIMG_HI <= glst /\ glst + Q_BATCH_BYTES <= ATOP
                 /\ (t + 4096 <= glst \/ glst + Q_BATCH_BYTES <= t)
   else gnb = 0) ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> (if gfull then rng RNG glst Q_BATCH_BYTES else True) ->
  evtF bsegs RNG (drain_post gfull ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb gnb gfst glst gqb lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x34440) fc None m (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.DrainPShared.drain_norecycle_spec bsegs 0x34440 0x345e4 0x656f0 0x1243e 0x17e96
    0x6b67c 0x9e770 (proj1
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__code_AU)
    (proj2
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__code_AU))
    as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_adrain.

Module F_aenqueue.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase C8_1.AQConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AKit.
Import C8_1.AKit C8_3.AKit2 C8_1.AKitQ.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation acache24 t := (t + 2128) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs 0x36ce8
  (SharedRuntimeWalks.EnqPShared._ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items
  0x9e4b8 0x9e498 0x3761c 0x99918 0x99920 0x1970a 0x1f8ee 0x6b67c 0x56c2c 0x12e80 0x6d6d8).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition enq_new_post (full : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb hm n nx bsz cnt24 b lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (t + 80, t + 112); (acache24 t, acache24 t + 4); (acache_stats t, acache_stats t + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64 b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells bsegs m' (acache24 t) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells bsegs m' (acache_stats t) [C8 stj'])
    /\ rw_cells bsegs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr bsegs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells bsegs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells bsegs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True).
Lemma enqueue_new_spec : forall (full : bool) (t lst b : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt24 spacebeg lo : Z) (maxc csz stj idxw : word) (chunks : list word),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv bsegs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells bsegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells bsegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells bsegs m 0x9e4b8 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells bsegs m (acache24 t) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] ->
  u32arr bsegs m (acache24 t + 16) chunks -> length chunks = 16%nat ->
  0 < cnt24 <= 16 -> nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells bsegs m (acache_stats t) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells bsegs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b + Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF bsegs RNG (enq_new_post full ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb hm n nx bsz cnt24 b lo maxc csz m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x36ce8) fc None m (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_new_spec bsegs 0x36ce8 0x9e4b8 0x3761c 0x99918 0x99920 0x1970a
    0x1f8ee 0x6b67c 0x56c2c 0x12e80 0x6d6d8 (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU)) as LT.
  link_fill LT.
Qed.
Definition enq_append_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (C nb fst lst qb hm n nx bsz cnt lo : Z) (hs : list word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (C + 24, C + 32); (lst + 8, lst + 24); (lst + 24 + 8 * cnt, lst + 24 + 8 * cnt + 8)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 (qb + n))]
    /\ rw_cells bsegs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
    /\ u64arr bsegs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
    /\ (exists bs, rw_cells bsegs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs]).
Lemma enqueue_append_spec : forall (C lst cnt : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (hs : list word),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv bsegs m ->
  a0 = Z_to_bv 64 C -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells bsegs m C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> qb + n < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 ->
  rw_cells bsegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)] ->
  0 <= cnt < Q_BATCH -> 0 <= bsz -> bsz + n < 2^63 -> 0 <= nx < 2^64 ->
  u64arr bsegs m (lst + 24) hs -> length hs = Z.to_nat cnt ->
  (exists bs, rw_cells bsegs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (Q_BATCH_BYTES - 24 - 8 * cnt)) bs]) ->
  iclr C 32 -> C + 32 <= ATOP -> AIMG_HI <= lst -> lst + Q_BATCH_BYTES <= ATOP ->
  (C + 32 <= lst \/ lst + Q_BATCH_BYTES <= C) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG C 32 -> rng RNG lst Q_BATCH_BYTES ->
  evtF bsegs RNG (enq_append_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc C nb fst lst qb hm n nx bsz cnt lo hs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x36ce8) fc None m (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_append_spec bsegs 0x36ce8 0x9e4b8 0x3761c 0x99918 0x99920 0x1970a
    0x1f8ee 0x6b67c 0x56c2c 0x12e80 0x6d6d8 (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_aenqueue.
Module F_aenqueueR.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase C8_1.AQConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AKit.
Import C8_1.AKit C8_3.AKit2 C8_1.AKitQ.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation acache24 t := (t + 2128) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
    Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
  (SharedRuntimeWalks.EnqPShared._ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items
  Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20 Symbols.AsanUbsan.s__ZN6__asanL8instanceE
    Symbols.AsanUbsan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    0x99918 0x99920 Symbols.AsanUbsan.Sec.s_rodata_p942a Symbols.AsanUbsan.Sec.s_rodata_pf60e
    Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.AsanUbsan.s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE 0x12e80
    Symbols.AsanUbsan.s__ZN11__sanitizer5AbortEv).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition enq_to_refill_post (ra sp gp tp s0 s1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t hm n lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m' (j0 : list byte),
    ms' = MS (mkR (Z_to_bv 64
      Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154) (Z_to_bv
      64 (bv_unsigned sp + -64)) gp tp t0 t1 t2
                  (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 (t + 208))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (acache24 t)) (Z_to_bv 64
                    Symbols.AsanUbsan.s__ZN6__asanL8instanceE) (Z_to_bv 64 K_BATCH_CLASS) a4 a5 a6 a7
                  (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a2 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               Symbols.AsanUbsan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
               fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp + -64)
    /\ rw_cells bsegs m' (bv_unsigned sp + -64) [CB 8 j0; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma enqueue_to_refill_spec : forall (full : bool) (t lst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (maxc csz : word),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv bsegs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells bsegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells bsegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP /\ rng RNG lst Q_BATCH_BYTES
   else nb = 0) ->
  rw_cells bsegs m (acache24 t) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 ->
  (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF bsegs RNG (enq_to_refill_post ra sp gp tp s0 s1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc None m
          (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_to_refill_spec bsegs
    Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
    Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20
    Symbols.AsanUbsan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
      0x99918 0x99920 Symbols.AsanUbsan.Sec.s_rodata_p942a Symbols.AsanUbsan.Sec.s_rodata_pf60e
      Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
      Symbols.AsanUbsan.s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE 0x12e80
      Symbols.AsanUbsan.s__ZN11__sanitizer5AbortEv (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU)) as LT.
  link_fill LT.
Qed.
Definition enq_from_refill_post (full : bool) (vra sp gp tp v0 v1 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb hm n nx bsz cnt b lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR vra (Z_to_bv 64 (bv_unsigned sp + 64)) gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc vra) fc None m' (seg_rom bsegs)
    /\ munch [(t + 80, t + 112); (acache24 t, acache24 t + 4); (acache_stats t, acache_stats t + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp + 64)
    /\ rw_cells bsegs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64 b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells bsegs m' (acache24 t) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells bsegs m' (acache_stats t) [C8 stj'])
    /\ rw_cells bsegs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr bsegs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells bsegs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells bsegs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True).
Lemma enqueue_from_refill_spec : forall (full : bool) (t lst b : Z) RNG
    (ra0 sp gp tp t0 t1 t2 vra v0 v1 v2 v3 v4 v5 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt spacebeg lo : Z) (maxc csz stj idxw : word) (chunks : list word) (j0 : list byte),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp + 64 < 2^64 ->
  mem_inv bsegs m ->
  rw_cells bsegs m (bv_unsigned sp) [CB 8 j0; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells bsegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells bsegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells bsegs m (acache24 t) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr bsegs m (acache24 t + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells bsegs m (acache_stats t) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells bsegs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b + Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng_aimg RNG -> rng RNG (bv_unsigned sp) 64 -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF bsegs RNG (enq_from_refill_post full vra sp gp tp v0 v1 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb hm n nx bsz cnt b lo maxc csz m)
    (MS (mkR ra0 sp gp tp t0 t1 t2 (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 (t + 208))
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154) fc
          None m (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_from_refill_spec bsegs
    Symbols.AsanUbsan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
    Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20
      Symbols.AsanUbsan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
      0x99918 0x99920 Symbols.AsanUbsan.Sec.s_rodata_p942a Symbols.AsanUbsan.Sec.s_rodata_pf60e
      Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
      Symbols.AsanUbsan.s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE 0x12e80
      Symbols.AsanUbsan.s__ZN11__sanitizer5AbortEv (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_aenqueueR.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P3.
Module F_afree_s.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABase.
Import C8_1.ABase C8_1.AQConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AKit.
Import C8_1.AKit C8_3.AKit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* The code of RunFreeHooks and of the two hook stubs that it calls in this build, checked by computation. *)
Local Lemma rfh_code : CodeAt.code_ok bsegs Symbols.AsanUbsan.s__ZN11__sanitizer12RunFreeHooksEPv
  (P3._ZN11__sanitizer12RunFreeHooksEPv_items Symbols.AsanUbsan.s___sanitizer_ignore_free_hook
  Symbols.AsanUbsan.s___sanitizer_free_hook Symbols.AsanUbsan.s__ZN11__sanitizerL7MFHooksE).
Proof using . apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Local Lemma ign_code : CodeAt.code_ok bsegs Symbols.AsanUbsan.s___sanitizer_ignore_free_hook
  P3.__sanitizer_ignore_free_hook_items.
Proof using . apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Local Lemma fh_code : CodeAt.code_ok bsegs Symbols.AsanUbsan.s___sanitizer_free_hook [CodeAt.IW 0x00008067].
Proof using . apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Section CANSEC1.
Context {rc : runConstT}.
Lemma run_free_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv bsegs m ->
  rw_cells bsegs m AFHOOK [C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF bsegs RNG (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer12RunFreeHooksEPv) fc None m (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  exact (@P3.run_free_hooks_w bsegs 0x10000 0x5f7000 Symbols.AsanUbsan.s__ZN11__sanitizer12RunFreeHooksEPv
    Symbols.AsanUbsan.s___sanitizer_ignore_free_hook Symbols.AsanUbsan.s___sanitizer_free_hook
    Symbols.AsanUbsan.s__ZN11__sanitizerL7MFHooksE (proj1 rfh_code) (proj2 rfh_code) (proj1 ign_code) (proj2 ign_code)
    (proj1 fh_code) (proj2 fh_code) ltac:(apply P3.zrg_leb; reflexivity) P3.box_img rc).
Qed.
End CANSEC1.
End F_afree_s.
