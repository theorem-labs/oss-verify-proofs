(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/: AdlB_zs.v (release lines 20-26,
   28-29, 48-50, 52-53, 55, 57-70, 72-75, 77-109, 111-138, 140-177), AdlB_zt.v (release lines 20-25, 27-33, 35-41,
   43-46, 48-51, 53-69, 88-90, 92, 94-98, 100-111, 113-135, 137-170, 182-261, 263-284, 286-290, 292-316), AdlB_zn.v
   (release lines 20-23, 25-34, 36-39, 41-48, 50-53, 55-58, 77-79, 81, 83-87, 100-183, 185-234), AdlB_z.v (release lines
   37-41, 43-103, 106-113, 115-134; addresses written as Symbols names), AdlB_closed.v (release lines 8, 10-12),
   CrcB_zkit.v (release lines 21-23, 25-29, 31-41, 43-44, 46-54, 56-57, 78-82, 86-93, 95-102, 104-107, 127-131, 133-145,
   147-157, 159-165, 170-173, 176-178, 180-185, 187-189, 191-196, 198-208, 210-218, 220-228, 230-237, 239-254, 274-275,
   277-278, 280-281, 283-298, 300-308, 310-311, 313-314, 317-318, 320-327, 333-337, 339-343, 345-354, 356-358, 360-362;
   addresses written as Symbols names), CrcB_zbraid.v (release lines 34-35, 54, 56-58, 60-65, 67-68, 70-74, 109-110,
   112-151, 153-191, 193-225, 227-263, 265-297, 299-348; addresses written as Symbols names), CrcB_zbloop.v (release
   lines 34-35, 40, 42-44, 46-70, 72-77, 79-105; addresses written as Symbols names), CrcB_zentry.v (release lines
   21-31, 49-52, 54-126, 128-188, 190-235; addresses written as Symbols names), CrcB_zlast.v (release lines 35-38,
   120-124, 126-128, 130-132, 134-139, 141-142, 144-145, 147-151, 166-204, 223-230, 232-239, 241-248, 250-271, 273-288,
   291-297; addresses written as Symbols names), CrcB_ztail.v (release lines 34-37, 39-52, 54-67, 69-117, 119-137;
   addresses written as Symbols names), CrcB_zloop8.v (release lines 20-21, 37-40, 42-44, 46-59, 117-122, 124-128,
   130-193, 195-222, 224-239; addresses written as Symbols names), CrcB_z.v (release lines 18-28, 30-44, 46-55, 57-64),
   FuzzB_a.v (release lines 20-35, 37-41, 43-44, 46-61, 81-84, 86-89, 91-98, 100-105, 107-112, 114-127), FuzzB_b.v
   (release lines 39, 41, 43-46, 52-94, 96-137), FuzzB_c.v (release lines 20-29, 56, 58, 60-65, 71-152), FuzzB_d.v
   (release lines 45-47, 49-54, 60-126, 128-178, 181-212, 214-229; addresses written as Symbols names), CkB_closed.v
   (release lines 8-11); projects/zlib/checksum_fuzzer/proofs/lib/ck/: PTBsafeMain.v, sha256
   285c66e1a32d29a43fb9ea81a4b4992b0094ae486bb021e936ffc536871981fd (not in the release; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ATsafeMain.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module has, more than PTBsafeMain.v, 6 Local redefinitions that set
   the tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification (1 line); this module has 4 Require or Import sentences in place of 2 of PTBsafeMain.v's),
   AsanUbsanModelOK.v, sha256 68a77a9297ee77f4accc2d28ab8c09804da2df3ce50c3072149093255889b9cb (not in the release; that
   file was made from projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/:
   AMain_closed.v (lines 66-72) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module has, more than
   AsanUbsanModelOK.v, 2 Local redefinitions that set the tactic hooks addr_diff and transport_after_call back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification (1 line); this module has 2 Require or Import sentences in place of 1 of AsanUbsanModelOK.v's); the
   Requires of CkBShadow, CkBTables, PTCostItems, PTsafeAlloc, PTsafeOps and PTsafeProg removed, as other Requires of
   this file already load them (the Imports of CkBShadow, CkBTables, PTCostItems, PTsafeAlloc, PTsafeOps and PTsafeProg
   kept); in the 18 modules made from release files, these sentences that the release texts do not have: 54 Local
   redefinitions of lia, lia3 and tlia that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in
   all 18 modules); 108 Local redefinitions that set the tactic hooks addr_diff, transport_after_call, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C8_1.v; 54 other Local redefinitions, of transport_chunks,
   zify_convert_to_euclidean_division_equations_flag and zify_pre_extra, each with the body that a release file gives
   that tactic (18 of them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification in 18 modules; Proof using lines on 36 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which
   clears from the proof's context the section variables that its list does not name, but not one that the goal depends
   on, nor a section Let whose hypotheses all stay; in those modules, besides the Requires of ZArithSel, 199 Require,
   Import and Export sentences that the release texts do not have (65 Import sentences of modules of the merged ck/
   files (for example Import C78.AdlAGlue); 34 release sentences with some of their names only; 64 release sentences
   (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only is written
   asan_agrees_alloc_forced_only; 1 Require of lib/Symbols.v; 31 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB.CkBTables); 4 others (for example
   From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image)), in
   place of 98 of theirs; in the 18 modules made from release files, against the release texts, leaving out changes only
   of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof using
   lines; pin_clear steps; Local redefinitions of tactics; and Local Set and Unset Keyed Unification lines): 2 new or
   changed proofs, in the module CrcB_z; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 69 lines of Require and Import sentences; 279 lines
   of Section, Variables, Hypothesis and End sentences; 19 lines of Unset sentences; 17 lines of Open Scope sentences;
   and 233 lines of Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold
   1 release line whose only change is white space (line breaks or indentation), 17 whose only change, apart from white
   space, is that numbers are written as Symbols names, and 65 whose only change, apart from white space, is that module
   paths of asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (65 lines of
   Require sentences). *)
(* Modified by Theorem Labs, 2026-12: 37 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run
   the same tactic bodies as before; 2 of them are in the module PTBsafeMain and 2 in the module AsanUbsanModelOK;
   16 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is removed. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C8_13.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module AdlB_zs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes
  MachineStepsAndNumberGoals.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78.AdlAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require
  BothChecksumStatementsAndImage.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Definition adl_FRAMEC (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists junk,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 72 junk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition adl_INVG (FRAME : amem -> Prop) (sp : word) (m : amem) (lo A : Z) (bs : list Z) (m1 : amem) : Prop :=
  FRAME m1 /\ stk asegs m1 lo (bv_unsigned sp + -176)
  /\ munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
  /\ bytes_at asegs m1 A (zb bs).
Lemma adl_W_above : forall sp : word, wabove [(bv_unsigned sp + -176, bv_unsigned sp)] (bv_unsigned sp - 176).
Proof. intros sp. cbn. split; [lia| exact I]. Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 176.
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
  Notation W := [(SP - 176, SP)].
  Notation POST res := (ck_postA 176 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMEC := (adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation INV := (adl_INVG FRAMEC sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Lemma adl_epi : forall res m1 (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 res) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x82714) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros res m1 x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           ([junk FRM] & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    do 15 zstep.
    release_frame FRM ST (bv_unsigned sp).
    replace (SP + -176) with (SP - 176) in MU by lia.
    finish.
  Qed.
  Lemma bs_len1 : n = 1 -> bs = [bz bs 0].
  Proof using All.
    intros N1. destruct bs as [|x [|y l]]; cbn in NL; try lia. reflexivity.
  Qed.
  Lemma adl_len1 : forall m1 (x1 x6 x7 x8 x9 x10 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    n = 1 -> INV m1 ->
    evtF asegs RNG (POST (adler32_z_model adler bs))
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) x6 x7 x8 x9 x10 (Z_to_bv 64 A) x12 x13 x14
               (Z_to_bv 64 (hi16 adler)) x16 (Z_to_bv 64 (lo16 adler)) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x81e00) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros m1 x1 x6 x7 x8 x9 x10 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 N1 INV1.
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (lo16_range adler) as LR. pose proof (hi16_range adler) as HR.
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) A 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|].
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 12 0x81e14 CK.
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
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x822e8) fc None m1 (seg_rom asegs)).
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
      (x1 x7 x8 x9 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    Z.of_nat k = n - i -> 0 <= i -> 1 <= n - i -> n < 16 ->
    0 <= sa <= 65535 + 255 * i -> 0 <= sb <= 65535 + 70000 * i ->
    res = Z.lor ((snd (adler_fold (sa, sb) (skipn (Z.to_nat i) bs)) mod BASE) * 65536)
                (csub (fst (adler_fold (sa, sb) (skipn (Z.to_nat i) bs)))) ->
    INV m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i)) x7 x8 x9 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (A + i)) (Z_to_bv 64 (-1)) x13 x14
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x81e7c) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i sa sb res m1 x1 x7 x8 x9 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                                   HK I0 IN N16 SA SB RES INV1; [lia|].
    pose proof INV1 as ([junk FRM] & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) (A + i) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|].
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 14 0x81e90 CK.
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
End AdlB_zs.
Module AdlB_zt.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78.AdlAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_zs.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Definition adl_FRAMET64 (v : word) (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j1 j2,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 32 j1; C8 (Z_to_bv 64 0xfec4); CB 24 j2; C8 v; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition adl_FRAMET (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j1 j2,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 32 j1; C8 (Z_to_bv 64 0xfec4); CB 32 j2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMET64_T : forall v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1,
  adl_FRAMET64 v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 -> adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 (j1 & j2 & F).
  exists j1, (cells_bytes [CB 24 j2; C8 v]).
  exact (rw_cells_merge asegs m1 _ [CB 32 j1; C8 (Z_to_bv 64 0xfec4)] [CB 24 j2; C8 v] _ F).
Qed.
Lemma adl_FRAMET_C : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1,
  adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 -> adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 (j1 & j2 & F).
  exists (cells_bytes [CB 32 j1; C8 (Z_to_bv 64 0xfec4); CB 32 j2]).
  exact (rw_cells_merge asegs m1 _ [] [CB 32 j1; C8 (Z_to_bv 64 0xfec4); CB 32 j2] _ F).
Qed.
Lemma adl_INVT64_INVT : forall v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs m1,
  adl_INVG (adl_FRAMET64 v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMET64_T; exact F| exact R]. Qed.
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
  Hypothesis LOS : lo <= bv_unsigned sp - 176.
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
  Notation W := [(SP - 176, SP)].
  Notation POST res := (ck_postA 176 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMET := (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation INVT := (adl_INVG FRAMET sp m lo A bs).
  Notation INVT64 v := (adl_INVG (adl_FRAMET64 v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Notation adl_epi' := (adl_epi RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                                LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).
  Lemma adl_fin_comb : forall sa sb res m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= sa < 65536 -> 0 <= sb < 65536 -> res = adl_resc (sa, sb) -> INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x8270c) fc None m1 (seg_rom asegs)).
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
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x826c4) fc None m1 (seg_rom asegs)).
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
      (x1 x8 x9 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    Z.of_nat k = n - i -> 0 <= i0 <= i -> 1 <= n - i -> n - i0 <= 5552 ->
    0 <= sa <= 65535 + 255 * (i - i0) -> 0 <= sb <= 65535 + 1481295 * (i - i0) ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat i) bs)) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i)) (Z_to_bv 64 (A + i)) x8 x9 (Z_to_bv 64 (-1)) (Z_to_bv 64 (A + i)) x12 x13 x14
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x82760) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i i0 sa sb res m1 x1 x8 x9 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                                   HK I0 IN N0 SA SB RES INV1; [lia|].
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) (A + i) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|].
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 13 0x82774 CK.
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
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) a 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
    pose proof (ck_buf_read m1 A bs ib _ BY ltac:(lia) eq_refl) as RDB;
    do 4 zstep; rewrite sxb_sval; zstep; cbv beta; rewrite (bz_val bs ib BF); zstep;
    ck_branch U JOIN CK; clear RD CK SR RDB.
  Local Ltac ubg := zstep; zstep; let KT := fresh "KT" in if_cases KT; zify_cond KT; [exfalso; lia|]; clear KT.
  Lemma adl_do16_tail : forall (k : nat) i0 j sa sb res m1
      (x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31 : word),
    Z.of_nat k >= n - i0 - j -> 0 <= i0 -> 0 <= j -> 16 <= n - i0 - j -> n - i0 <= 5552 ->
    0 <= sa <= 65535 + 255 * j -> 0 <= sb <= 65535 + 1481295 * j ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat (i0 + j)) bs)) ->
    INVT64 (Z_to_bv 64 (n - i0)) m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) x6 (Z_to_bv 64 (A + i0)) x8 x9 x10 x11 x12 x13 (Z_to_bv 64 j)
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 (Z_to_bv 64 (-17))
               (Z_to_bv 64 (Z.shiftr (A + i0 + j) 3 + 2147450880)) (Z_to_bv 64 (n - i0 - j)) (Z_to_bv 64 15) x28 x29 x30 x31)
          FR (Z_to_bv 64 0x8236c) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i0 j sa sb res m1 x1 x6 x8 x9 x10 x11 x12 x13 x16 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31
                                   HK I0 J0 L16 N0 SA SB RES INV1; [lia|].
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) (A + i0 + j) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    zstep.
    ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg.
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
    zstep.
    zstep. rewrite sxb_sval. zstep.
    ck_branch 12 0x823f8 CK. clear RD CK SR.
    ckK m1 MU BY (A + i0 + j + 1) (i0 + j) 16 0x82410.
    pose proof (bz_range bs (i0 + j) BF) as BR0.
    ckK m1 MU BY (A + i0 + j + 2) (i0 + j + 1) 6 0x82428.
    pose proof (bz_range bs (i0 + j + 1) BF) as BR1.
    ckK m1 MU BY (A + i0 + j + 3) (i0 + j + 2) 6 0x82440.
    pose proof (bz_range bs (i0 + j + 2) BF) as BR2.
    ckK m1 MU BY (A + i0 + j + 4) (i0 + j + 3) 7 0x82458.
    pose proof (bz_range bs (i0 + j + 3) BF) as BR3.
    ckK m1 MU BY (A + i0 + j + 5) (i0 + j + 4) 28 0x82470.
    pose proof (bz_range bs (i0 + j + 4) BF) as BR4.
    ckK m1 MU BY (A + i0 + j + 6) (i0 + j + 5) 29 0x82488.
    pose proof (bz_range bs (i0 + j + 5) BF) as BR5.
    ckK m1 MU BY (A + i0 + j + 7) (i0 + j + 6) 30 0x824a0.
    pose proof (bz_range bs (i0 + j + 6) BF) as BR6.
    ckK m1 MU BY (A + i0 + j + 8) (i0 + j + 7) 31 0x824b8.
    pose proof (bz_range bs (i0 + j + 7) BF) as BR7.
    ckK m1 MU BY (A + i0 + j + 9) (i0 + j + 8) 8 0x824d0.
    pose proof (bz_range bs (i0 + j + 8) BF) as BR8.
    ckK m1 MU BY (A + i0 + j + 10) (i0 + j + 9) 9 0x824e8.
    pose proof (bz_range bs (i0 + j + 9) BF) as BR9.
    ckK m1 MU BY (A + i0 + j + 11) (i0 + j + 10) 18 0x82500.
    pose proof (bz_range bs (i0 + j + 10) BF) as BR10.
    ckK m1 MU BY (A + i0 + j + 12) (i0 + j + 11) 19 0x82518.
    pose proof (bz_range bs (i0 + j + 11) BF) as BR11.
    ckK m1 MU BY (A + i0 + j + 13) (i0 + j + 12) 20 0x82530.
    pose proof (bz_range bs (i0 + j + 12) BF) as BR12.
    ckK m1 MU BY (A + i0 + j + 14) (i0 + j + 13) 21 0x82548.
    pose proof (bz_range bs (i0 + j + 13) BF) as BR13.
    ckK m1 MU BY (A + i0 + j + 15) (i0 + j + 14) 13 0x82560.
    pose proof (bz_range bs (i0 + j + 14) BF) as BR14.
    pose proof (ck_buf_read m1 A bs (i0 + j + 15) _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs (i0 + j + 15) BF) as BR15.
    do 2 zstep. zstep. cbv beta. rewrite (bz_val bs (i0 + j + 15) BF). clear RDB.
    do 35 zstep.
    rewrite (bz_skipn16 bs (i0 + j) ltac:(lia) ltac:(lia)) in RES. rewrite adler_fold_16 in RES.
    replace (i0 + j + 16) with (i0 + (j + 16)) in RES by lia.
    if_cases KB; zify_cond KB.
    -
      replace (n - i0 - j + -16) with (n - i0 - (j + 16)) by lia.
      replace (Z.shiftr (A + i0 + j) 3 + 2147450882) with (Z.shiftr (A + i0 + (j + 16)) 3 + 2147450880)
        by (replace (A + i0 + (j + 16)) with (A + i0 + j + 16) by lia; rewrite shiftr3_add16; lia).
      eapply (IH i0 (j + 16)); [lia|lia|lia|lia|lia| | | eapply adl_resm_eq; [ | | exact RES] |exact INV1]; lia.
    -
      zstep. zstep. zstep.
      if_cases KC; zify_cond KC.
      +
        do 4 zstep.
        replace (A + i0 + (j + 16)) with (A + (i0 + (j + 16))) by lia.
        replace (n - i0 - j + -16) with (n - (i0 + (j + 16))) by lia.
        eapply (adl_tail_loop (Z.to_nat (n - (i0 + (j + 16)))) (i0 + (j + 16)) i0);
          [lia|lia|lia|lia| | | eapply adl_resm_eq; [ | | exact RES] |exact (adl_INVT64_INVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1)]; lia.
      +
        replace (Z.to_nat (i0 + (j + 16))) with (length bs) in RES by lia. rewrite skipn_all in RES. cbn [adler_fold] in RES.
        eapply adl_fin_mod; [ | | eapply adl_resm_eq0; [ | | exact RES] | exact (adl_INVT64_INVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1)]; lia.
  Qed.
  Lemma adl_tail_setup : forall i0 sa sb res m1
      (x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= i0 -> 16 <= n - i0 -> n - i0 <= 5552 -> 0 <= sa <= 65535 -> 0 <= sb <= 65535 ->
    res = adl_resm (adler_fold (sa, sb) (skipn (Z.to_nat i0) bs)) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i0)) (Z_to_bv 64 (A + i0)) x8 x9 x10 x11 x12 x13 x14
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x82350) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros i0 sa sb res m1 x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 I0 L16 N0 SA SB RES INV1.
    pose proof INV1 as ((j1 & j2 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    do 7 zstep.
    setreg 25 (Z_to_bv 64 (Z.shiftr (A + i0 + 0) 3 + 2147450880)) ltac:(f_equal; rewrite Z.add_0_r; lia).
    setreg 26 (Z_to_bv 64 (n - i0 - 0)) ltac:(f_equal; lia).
    replace (Z.to_nat i0) with (Z.to_nat (i0 + 0)) in RES by lia.
    eapply (adl_do16_tail (Z.to_nat (n - i0)) i0 0); [lia|lia|lia|lia|lia| | |exact RES| ]; try lia.
    split; [eexists; eexists; exact FRM|]. repeat (split; [assumption|]). assumption.
  Qed.
  Lemma skipn_nonnil : forall i, 0 <= i < n -> skipn (Z.to_nat i) bs <> [].
  Proof using NL.
    intros i Hi E. assert (L : length (skipn (Z.to_nat i) bs) = 0%nat) by (rewrite E; reflexivity).
    rewrite length_skipn in L. lia.
  Qed.
  Lemma adl_after_blocks : forall i0 sa sb res m1
      (x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= i0 <= n -> n - i0 < 5552 -> 0 <= sa < 65521 -> 0 <= sb < 65521 ->
    res = adl_blocks_res 0 (sa, sb) (skipn (Z.to_nat i0) bs) ->
    INVT m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i0)) (Z_to_bv 64 (A + i0)) x8 x9 x10 x11 x12 x13 x14
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x82344) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros i0 sa sb res m1 x1 x8 x9 x10 x11 x12 x13 x14 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 I0 N0 SA SB RES INV1.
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
        do 2 zstep.
        eapply (adl_tail_loop (Z.to_nat (n - i0)) i0 i0); [lia|lia|lia|lia| | |exact RES|exact INV1]; lia.
      + eapply adl_tail_setup; [ | | | | |exact RES|exact INV1]; lia.
  Qed.
End P.
End AdlB_zt.
Module AdlB_zn.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78.AdlAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_zs C8.AdlB_zt.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Definition adl_FRAMEN (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (v40 v48 v56 v64 : word) (m1 : amem) : Prop := exists j0,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 0xfec4); C8 v40; C8 v48; C8 v56; C8 v64;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMEN_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 -> adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 (j0 & F).
  exists (cells_bytes [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064)]).
  exists (cells_bytes [C8 v40; C8 v48; C8 v56; C8 v64]).
  pose proof (rw_cells_merge asegs m1 _ [] [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064)] _ F) as F1.
  cbn [app] in F1.
  exact (rw_cells_merge asegs m1 _ [CB _ _; C8 (Z_to_bv 64 0xfec4)] [C8 v40; C8 v48; C8 v56; C8 v64] _ F1).
Qed.
Definition adl_FRAMEN0 (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j0 j40,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 0xfec4); CB 32 j40;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMEN_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 -> adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 (j0 & F).
  exists j0, (cells_bytes [C8 v40; C8 v48; C8 v56; C8 v64]).
  exact (rw_cells_merge asegs m1 _ [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 0xfec4)]
                        [C8 v40; C8 v48; C8 v56; C8 v64] _ F).
Qed.
Lemma adl_INVN_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m lo A bs m1,
  adl_INVG (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMEN_T; exact F| exact R]. Qed.
Lemma adl_INVN_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m lo A bs m1,
  adl_INVG (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64) sp m lo A bs m1 ->
  adl_INVG (adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs m1.
Proof. intros until m1. intros (F & R). split; [eapply adl_FRAMEN_0; exact F| exact R]. Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 176.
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
  Notation W := [(SP - 176, SP)].
  Notation POST res := (ck_postA 176 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation FRAMEN := (adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  Notation INVN v40 v48 v56 v64 := (adl_INVG (FRAMEN v40 v48 v56 v64) sp m lo A bs).
  Notation INVN0 := (adl_INVG (adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp m lo A bs).
  Notation W_above := (adl_W_above sp).
  Notation CTX L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                       LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).
  Local Ltac ckK m1 MU BY a ib U JOIN :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in let RDB := fresh "RDB" in
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) a 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
    pose proof (ck_buf_read m1 A bs ib _ BY ltac:(lia) eq_refl) as RDB;
    do 4 zstep; rewrite sxb_sval; zstep; cbv beta; rewrite (bz_val bs ib BF); zstep;
    ck_branch U JOIN CK; clear RD CK SR RDB.
  Local Ltac ubg := zstep; zstep; let KT := fresh "KT" in if_cases KT; zify_cond KT; [exfalso; lia|]; clear KT.
  Local Ltac ubg1 := zstep; let KT := fresh "KT" in if_cases KT; zify_cond KT; [exfalso; lia|]; clear KT.
  Lemma adl_inner : forall (c k : nat) i0 q sa sb res m1
      (x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    Z.of_nat c = 347 - q -> 0 <= q < 347 -> 0 <= i0 -> i0 + 5552 <= n ->
    0 <= sa <= 65535 + 255 * (16 * q) -> 0 <= sb <= 65535 + 1481295 * (16 * q) ->
    res = adl_inner_res k (5552 - 16 * q) (sa, sb) (skipn (Z.to_nat (i0 + 16 * q)) bs) ->
    INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) (Z_to_bv 64 (A + i0 + 5552)) (Z_to_bv 64 (n - i0 - 5552)) m1 ->
    (forall sa' sb' (y6 y7 y8 y9 y10 y12 y13 y14 y16 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 : word),
        0 <= sa' <= 65535 + 255 * 5552 -> 0 <= sb' <= 65535 + 1481295 * 5552 ->
        res = adl_blocks_res k (adl_red (sa', sb')) (skipn (Z.to_nat (i0 + 5552)) bs) ->
        evtF asegs RNG (POST res)
          (MS (mkR (Z_to_bv 64 0) (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) y6 y7 y8 y9 y10 (Z_to_bv 64 A) y12 y13 y14
                   (Z_to_bv 64 sb') y16 (Z_to_bv 64 sa') y18 y19 y20 y21 y22 y23 y24 (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) y27 y28 y29 y30 y31)
              FR (Z_to_bv 64 0x81f0c) fc None m1 (seg_rom asegs))) ->
    evtF asegs RNG (POST res)
      (MS (mkR (Z_to_bv 64 (q - 347)) (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (i0 + 16 * q)) x7 x8 x9 x10
               (Z_to_bv 64 A) x12 x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 (Z.shiftr (A + (i0 + 16 * q)) 3 + 2147450880)) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24
               (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x81fa4) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction c as [|c IH]; intros k i0 q sa sb res m1 x7 x8 x9 x10 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x27 x28 x29 x30 x31
                                   HC Q0 I0 IN SA SB RES INV1 CONT; [lia|].
    pose proof INV1 as ((j0 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep.
    ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg. ubg.
    ubg1. ubg1.
    destruct (unpoisoned_check_mu W (SP - 176) m m1 A (A + n) (A + (i0 + 16 * q)) 1 UNP MU W_above
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR).
    zstep. rewrite sxb_sval. zstep.
    ck_branch 12 0x82028 CK. clear RD CK SR.
    ckK m1 MU BY (A + (i0 + 16 * q) + 1) (i0 + 16 * q) 7 0x82040.
    pose proof (bz_range bs (i0 + 16 * q) BF) as BR0.
    ckK m1 MU BY (A + (i0 + 16 * q) + 2) (i0 + 16 * q + 1) 28 0x82058.
    pose proof (bz_range bs (i0 + 16 * q + 1) BF) as BR1.
    ckK m1 MU BY (A + (i0 + 16 * q) + 3) (i0 + 16 * q + 2) 28 0x82070.
    pose proof (bz_range bs (i0 + 16 * q + 2) BF) as BR2.
    ckK m1 MU BY (A + (i0 + 16 * q) + 4) (i0 + 16 * q + 3) 29 0x82088.
    pose proof (bz_range bs (i0 + 16 * q + 3) BF) as BR3.
    ckK m1 MU BY (A + (i0 + 16 * q) + 5) (i0 + 16 * q + 4) 30 0x820a0.
    pose proof (bz_range bs (i0 + 16 * q + 4) BF) as BR4.
    ckK m1 MU BY (A + (i0 + 16 * q) + 6) (i0 + 16 * q + 5) 31 0x820b8.
    pose proof (bz_range bs (i0 + 16 * q + 5) BF) as BR5.
    ckK m1 MU BY (A + (i0 + 16 * q) + 7) (i0 + 16 * q + 6) 8 0x820d0.
    pose proof (bz_range bs (i0 + 16 * q + 6) BF) as BR6.
    ckK m1 MU BY (A + (i0 + 16 * q) + 8) (i0 + 16 * q + 7) 9 0x820e8.
    pose proof (bz_range bs (i0 + 16 * q + 7) BF) as BR7.
    ckK m1 MU BY (A + (i0 + 16 * q) + 9) (i0 + 16 * q + 8) 18 0x82100.
    pose proof (bz_range bs (i0 + 16 * q + 8) BF) as BR8.
    ckK m1 MU BY (A + (i0 + 16 * q) + 10) (i0 + 16 * q + 9) 19 0x82118.
    pose proof (bz_range bs (i0 + 16 * q + 9) BF) as BR9.
    ckK m1 MU BY (A + (i0 + 16 * q) + 11) (i0 + 16 * q + 10) 20 0x82130.
    pose proof (bz_range bs (i0 + 16 * q + 10) BF) as BR10.
    ckK m1 MU BY (A + (i0 + 16 * q) + 12) (i0 + 16 * q + 11) 21 0x82148.
    pose proof (bz_range bs (i0 + 16 * q + 11) BF) as BR11.
    ckK m1 MU BY (A + (i0 + 16 * q) + 13) (i0 + 16 * q + 12) 22 0x82160.
    pose proof (bz_range bs (i0 + 16 * q + 12) BF) as BR12.
    ckK m1 MU BY (A + (i0 + 16 * q) + 14) (i0 + 16 * q + 13) 23 0x82178.
    pose proof (bz_range bs (i0 + 16 * q + 13) BF) as BR13.
    ckK m1 MU BY (A + (i0 + 16 * q) + 15) (i0 + 16 * q + 14) 14 0x82190.
    pose proof (bz_range bs (i0 + 16 * q + 14) BF) as BR14.
    pose proof (ck_buf_read m1 A bs (i0 + 16 * q + 15) _ BY ltac:(lia) eq_refl) as RDB.
    pose proof (bz_range bs (i0 + 16 * q + 15) BF) as BR15.
    zstep. zstep. cbv beta. rewrite (bz_val bs (i0 + 16 * q + 15) BF). clear RDB.
    do 35 zstep.
    setreg 1 (Z_to_bv 64 (q + 1 - 347)) ltac:(f_equal; symmetry; apply cnt347; lia).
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
      (x1 x8 x9 x10 x13 x16 x18 x19 x20 x21 x22 x23 x24 x27 x29 x30 x31 : word),
    Z.of_nat k = (n - i0) / 5552 -> 0 <= i0 -> 5552 <= n - i0 -> 0 <= sa <= 65535 -> 0 <= sb <= 65535 ->
    res = adl_blocks_res k (sa, sb) (skipn (Z.to_nat i0) bs) ->
    INVN0 m1 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (n - i0)) (Z_to_bv 64 (A + i0)) x8 x9 x10 (Z_to_bv 64 A) (Z_to_bv 64 (A + i0)) x13 (Z_to_bv 64 i0)
               (Z_to_bv 64 sb) x16 (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) x27 (Z_to_bv 64 5552) x29 x30 x31)
          FR (Z_to_bv 64 0x81f78) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros i0 sa sb res m1 x1 x8 x9 x10 x13 x16 x18 x19 x20 x21 x22 x23 x24 x27 x29 x30 x31
                                   HK I0 N0 SA SB RES INV1.
    { exfalso. Z.div_mod_to_equations. lia. }
    pose proof INV1 as ((j0 & j40 & FRM) & ST & MU & WM & MI & BY).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    do 11 zstep.
    setreg 16 (Z_to_bv 64 (Z.shiftr (A + (i0 + 16 * 0)) 3 + 2147450880)) ltac:(f_equal; replace (i0 + 16 * 0) with i0 by lia; lia).
    setreg 6 (Z_to_bv 64 (i0 + 16 * 0)) ltac:(f_equal; lia).
    rewrite (sub5552_mach (n - i0)) in FRM.
    rewrite adl_blocks_res_S in RES. change NMAX with (5552 - 16 * 0) in RES.
    replace (Z.to_nat i0) with (Z.to_nat (i0 + 16 * 0)) in RES by lia.
    assert (INV2 : INVN (Z_to_bv 64 (A + i0)) (Z_to_bv 64 i0) (Z_to_bv 64 (A + i0 + 5552)) (Z_to_bv 64 (n - i0 - 5552)) m2).
    { split; [eexists; exact FRM|]. repeat (split; [assumption|]). assumption. }
    eapply (adl_inner 347 k i0 0); [lia|lia|lia|lia|lia|lia|exact RES|exact INV2| ].
    intros sa' sb' y6 y7 y8 y9 y10 y12 y13 y14 y16 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 SA' SB' RES'.
    do 6 zstep.
    setreg 12 (Z_to_bv 64 (amag_t sa')) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    zstep.
    setreg 10 (Z_to_bv 64 (amag_t sb')) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
    pose proof (amag_t_range sa' ltac:(lia)) as TRa. pose proof (amag_v_range sa' ltac:(lia)) as VRa.
    pose proof (amag_q_range sa' ltac:(lia)) as QRa. unfold amag_q in QRa.
    pose proof (amag_t_range sb' ltac:(lia)) as TRb. pose proof (amag_v_range sb' ltac:(lia)) as VRb.
    pose proof (amag_q_range sb' ltac:(lia)) as QRb. unfold amag_q in QRb.
    do 15 zstep.
    setreg 17 (Z_to_bv 64 (sa' mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sa') by lia; unfold amag_q; reflexivity).
    setreg 15 (Z_to_bv 64 (sb' mod 65521)) ltac:(f_equal; change 65521 with BASE at 1; rewrite <- (amag_mod sb') by lia; unfold amag_q; reflexivity).
    pose proof (mod_BASE_range sa') as MRa. pose proof (mod_BASE_range sb') as MRb. unfold BASE in MRa, MRb.
    unfold adl_red in RES'. cbn [fst snd] in RES'.
    do 5 zstep.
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
End AdlB_zn.
Module AdlB_z.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78.AdlAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_zs C8.AdlB_zt C8.AdlB_zn.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (adler A n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 176.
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
  Notation W := [(SP - 176, SP)].
  Notation POST res := (ck_postA 176 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation CTX L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo adler A n bs
                       LOS KLO AR A1R NL ALO BF UNP RB RS RI RSTK).
  Lemma adl_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    mem_inv asegs m -> stk asegs m lo SP -> rt_got m -> rt_shbase m -> bytes_at asegs m A (zb bs) ->
    evtF asegs RNG (POST (adler32_z_model adler bs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 adler) (Z_to_bv 64 A) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 Symbols.AsanUbsan.s_adler32_z) fc None m (seg_rom asegs)).
  Proof using All.
    intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MI ST GOT SHB BY.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    pose proof (lo16_range adler) as LR. pose proof (hi16_range adler) as HR.
    assert (N0 : 0 <= n) by lia.
    carve_frame 176%nat ST.
    do 14 zstep.
    do 8 zstep.
    rewrite lo16_mach, (hi16_mach adler ltac:(lia)).
    replace (SP + -176) with (SP - 176) in MU by lia.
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
        do 15 zstep.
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
      + do 2 zstep.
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
  pose proof (munch_refl [(bv_unsigned sp - 176, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 176%nat ST.
  do 14 zstep. do 8 zstep.
  replace (bv_unsigned sp + -176) with (bv_unsigned sp - 176) in MU by lia.
  zstep. if_true. zstep. if_true.
  assert (UNP0 : unpoisoned m lo (lo + 0)) by (replace (lo + 0) with lo by lia; apply unpoisoned_nil; lia).
  assert (RB0 : rng RNG lo 0) by (eapply rng_sub'; [exact RSTK| lia]).
  assert (RS0 : shrng RNG lo (lo + 0)) by (intros H; lia).
  eapply (adl_epi RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo 0 lo 0 []
                  LOS KLO ltac:(lia) ltac:(lia) eq_refl ltac:(lia) (Forall_nil _) UNP0 RB0 RS0 RI RSTK 1).
  split; [eexists; exact FR0|]. repeat (split; [assumption|]).
  apply bytes_at_nil. lia.
Qed.
End AdlB_z.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module AdlB_closed.
From Stdlib Require Import ZArith List.
Import BothChecksumStatementsAndImage.CkBIface.
Import C8_3.AdlB_wrap C8.AdlB_z C8_13.AdlB_comb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem adler32_z_A : adler32_z_stmtA. Proof. exact adler32_z_proofA. Qed.
Theorem adler32_A : adler32_stmtA. Proof. exact (adler32_proofA adler32_z_proofA). Qed.
Theorem adler32_null_A : adler32_null_stmtA. Proof. exact (adler32_null_proofA adler32_z_null_proofA). Qed.
Theorem adler32_combine_A : adler32_combine_stmtA. Proof. exact adler32_combine_proofA. Qed.
End AdlB_closed.
Module CrcB_zkit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
      (x1 x5 x6 x7 x8 x9 x10 x13 x14 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (bv_unsigned sp) lo A bs m m1 ->
    0 <= i <= Z.of_nat (length bs) -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat i) bs)) M32 ->
    evtF asegs RNG (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (Z.of_nat (length bs) - i)) x13 x14
               (Z_to_bv 64 c) x16 (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table) x19 x20 x21 x22 x23
                 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 0x813b4) fc None m1 (seg_rom asegs)).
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
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr (Symbols.AsanUbsan.s_crc_table + ?x) 3 + 2147450880), 1%nat) =>
      lazymatch goal with H : shrng RNG Symbols.AsanUbsan.s_crc_table ?hi |- _ => apply (shrng_acc RNG
        Symbols.AsanUbsan.s_crc_table hi (Symbols.AsanUbsan.s_crc_table + x) H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr (Symbols.AsanUbsan.s_crc_braid_table + ?x) 3 + 2147450880), 1%nat) =>
      lazymatch goal with H : shrng RNG Symbols.AsanUbsan.s_crc_braid_table ?hi |- _ => apply (shrng_acc RNG
        Symbols.AsanUbsan.s_crc_braid_table hi (Symbols.AsanUbsan.s_crc_braid_table + x) H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr ?a 3 + 2147450880), 1%nat) =>
      lazymatch goal with H : shrng RNG ?lo (?lo + Z.of_nat (length ?l)) |- _ =>
        apply (shrng_acc RNG lo (lo + Z.of_nat (length l)) a H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (2147450880 + Z.shiftr ?a 3 + ?j), 1%nat) =>
      lazymatch goal with H : shrng RNG ?lo (?lo + Z.of_nat (length ?l)) |- _ =>
        apply (shrng_acc_off RNG lo (lo + Z.of_nat (length l)) a j H); lia end
  | |- acc_in ?RNG (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + ?x), ?n) =>
      lazymatch goal with H : rng RNG 65536 ?len |- _ => solve_acc_with H end
  | |- acc_in ?RNG (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_braid_table + ?x), ?n) =>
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
Lemma ctab_addr_range : forall i, 0 <= i < 256 -> 0 <= Symbols.AsanUbsan.s_crc_table + 4 * i < 2 ^ 64.
Proof. intros i H. lia. Qed.
Lemma braid_addr_range : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> 0 <= Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 *
  k + i) < 2 ^ 64.
Proof. intros k i Hk H. lia. Qed.
Definition crcz_framel (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP : Z) (v0 : word) (m1 : amem) : Prop :=
  exists junk32, rw_cells asegs m1 (SP + -144)
    [C8 v0; CB 32 junk32; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition crcz_invl (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP lo A : Z) (bs : list Z)
    (v0 : word) (m m1 : amem) : Prop :=
  crcz_framel ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP v0 m1
  /\ stk asegs m1 lo (SP + -144)
  /\ munch [(SP - 144, SP)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
  /\ bytes_at asegs m1 A (zb bs).
Definition crcz_frameb (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP : Z) (v0 v8 v16 v24 v32 : word) (m1 : amem) : Prop :=
  rw_cells asegs m1 (SP + -144)
    [C8 v0; C8 v8; C8 v16; C8 v24; C8 v32; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition crcz_invb (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (SP lo A : Z) (bs : list Z)
    (v0 v8 v16 v24 v32 : word) (m m1 : amem) : Prop :=
  crcz_frameb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP v0 v8 v16 v24 v32 m1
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
Lemma crcz_invb_invl : forall ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 v8 v16 v24 v32 m m1,
  crcz_invb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 v8 v16 v24 v32 m m1 ->
  crcz_invl ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 m m1.
Proof.
  intros until m1. intros (FR & REST). split; [|exact REST].
  pose proof (rw_cells_merge asegs m1 (SP + -144) [C8 v0] [C8 v8; C8 v16; C8 v24; C8 v32]
                [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] FR) as M.
  cbn [app cells_size csize Nat.add] in M. eexists. exact M.
Qed.
Lemma crcz_invl_inv : forall ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 m m1,
  crcz_invl ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 m m1 ->
  crcz_inv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs m m1.
Proof.
  intros until m1. intros ([j32 FR] & REST). split; [|exact REST].
  pose proof (rw_cells_merge asegs m1 (SP + -144) [] [C8 v0; CB 32 j32]
                [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] FR) as M.
  cbn [app cells_size csize Nat.add] in M. eexists. exact M.
Qed.
Lemma braid_idx_range : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> 0 <= 256 * k + i < 1024.
Proof. intros. lia. Qed.
Lemma braid_wa : forall k i, Z_to_bv 64 (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * k + i)) = wa (ABRAID + 1024 *
  k + 4 * i).
Proof. intros. unfold wa, ABRAID. f_equal. lia. Qed.
Lemma k0_range : 0 <= 0 < 4. Proof. lia. Qed.
Lemma k1_range : 0 <= 1 < 4. Proof. lia. Qed.
Lemma k2_range : 0 <= 2 < 4. Proof. lia. Qed.
Lemma k3_range : 0 <= 3 < 4. Proof. lia. Qed.
Definition crcz_last_stmt (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo A : Z) (bs : list Z) : Prop :=
  forall (m1 : amem) (iL x0 x1 x2 x3 x4 n1 blks res : Z)
      (x1r x5 x6 x7 x8 x9 x10 x13 x14 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 : word),
    crcz_invl ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (bv_unsigned sp) lo A bs (Z_to_bv 64 blks) m m1 ->
    0 <= iL -> iL + 20 <= Z.of_nat (length bs) -> (A + iL) mod 4 = 0 ->
    0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
    0 <= n1 < 2^64 -> 0 <= blks < 2^64 -> n1 - 20 * blks = Z.of_nat (length bs) - (iL + 20) ->
    res = Z.lxor (crc_bytes (braid_last [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
                                        (firstn 20 (skipn (Z.to_nat iL) bs)))
                            (skipn (Z.to_nat (iL + 20)) bs)) M32 ->
    evtF asegs RNG (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m)
      (MS (mkR x1r (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + iL)) (Z_to_bv 64 n1) x13 x14
               (Z_to_bv 64 x0) (Z_to_bv 64 x4) (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table) x19
                 (Z_to_bv 64 x2) (Z_to_bv 64 x1)
               x22 x23 x24 x25 x26 x27 x28 (Z_to_bv 64 x3) x30 x31)
          F (Z_to_bv 64 0x80fc0) fc None m1 (seg_rom asegs)).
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
Lemma ctab_addr_formB : forall y, Symbols.AsanUbsan.s_crc_table + 4 * Z.land y 255 = Symbols.AsanUbsan.s_crc_table +
  Z.land y 255 ≪ 2.
Proof. intros y. rewrite Z.shiftl_mul_pow2 by lia. change (2^2) with 4. ring. Qed.
Lemma braid_addrB0 : forall y, Symbols.AsanUbsan.s_crc_braid_table + Z.land y 255 ≪ 2 =
  Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 0 + bI0 y).
Proof. intros y. unfold bI0. rewrite Z.shiftl_mul_pow2 by lia. change (2^2) with 4. lia. Qed.
Lemma braid_addrB1 : forall y, Symbols.AsanUbsan.s_crc_braid_table + Z.land (y ≫ 6) 1020 + 1024 =
  Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 1 + bI1 y).
Proof. intros y. unfold bI1. change 6 with (8 - 2). rewrite (land_1020_shiftr y 8) by lia. lia. Qed.
Lemma braid_addrB2 : forall y, Symbols.AsanUbsan.s_crc_braid_table + Z.land (y ≫ 14) 1020 + 2048 =
  Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 2 + bI2 y).
Proof. intros y. unfold bI2. change 14 with (16 - 2). rewrite (land_1020_shiftr y 16) by lia. lia. Qed.
Lemma braid_addrB3 : forall y, Symbols.AsanUbsan.s_crc_braid_table + ((y mod 4294967296) ≫ 24) ≪ 2 + 3072 =
  Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 3 + bI3 y).
Proof. intros y. unfold bI3. rewrite Z.shiftl_mul_pow2 by lia. change (2^2) with 4. lia. Qed.
Lemma guard_beq_m1 : forall p, 0 <= p < 18446744073709551615 -> bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 (-1)) = false.
Proof.
  intros p H. unfold bv_eqb. rewrite unsigned_lit by lia.
  change (bv_unsigned (Z_to_bv 64 (-1))) with 18446744073709551615. apply Z.eqb_neq. lia.
Qed.
Lemma guard_beq_m2 : forall p, 0 <= p < 18446744073709551614 -> bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 (-2)) = false.
Proof.
  intros p H. unfold bv_eqb. rewrite unsigned_lit by lia.
  change (bv_unsigned (Z_to_bv 64 (-2))) with 18446744073709551614. apply Z.eqb_neq. lia.
Qed.
Lemma guard_bltu_neg : forall k p, 0 < k <= 4096 -> 0 <= p -> p + k < 18446744073709551616 ->
  bv_ltu (Z_to_bv 64 (- k)) (Z_to_bv 64 p) = false.
Proof.
  intros k p Hk Hp H. unfold bv_ltu. rewrite (unsigned_lit p) by lia.
  replace (bv_unsigned (Z_to_bv 64 (- k))) with (18446744073709551616 - k).
  - apply Z.ltb_ge. lia.
  - rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
    replace (- k) with (18446744073709551616 - k + (-1) * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
Qed.
Lemma evtF_if_false : forall RNG Q R F (c : bool) a b fc rv m ro,
  c = false -> evtF asegs RNG Q (MS R F b fc rv m ro) -> evtF asegs RNG Q (MS R F (if c then a else b) fc rv m ro).
Proof. intros. subst c. assumption. Qed.
Lemma evtF_if_true : forall RNG Q R F (c : bool) a b fc rv m ro,
  c = true -> evtF asegs RNG Q (MS R F a fc rv m ro) -> evtF asegs RNG Q (MS R F (if c then a else b) fc rv m ro).
Proof. intros. subst c. assumption. Qed.
End CrcB_zkit.
Module CrcB_zbraid.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue C8_3.CrcBMirror C8.CrcB_zkit.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
    Variables (v0 wa2 ws6 : word) (ib cnt x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Z).
    Hypothesis Hib : 0 <= ib.
    Hypothesis Hl : ib + 20 <= LEN.
    Hypothesis Hal : (A + ib) mod 4 = 0.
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
    Notation INVB mm v24 v32 := (crcz_invb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 (Z_to_bv 64
      Symbols.AsanUbsan.s_crc_table) (Z_to_bv 64 0) v24 v32 m mm).
    Lemma b_wk : forall off, off = 0 \/ off = 4 \/ off = 8 \/ off = 12 \/ off = 16 ->
      A <= A + ib + off /\ A + ib + off + 4 <= A + LEN /\ 1 <= 4 /\ (A + ib + off) mod 8 + 4 <= 8.
    Proof using A bs A1 ib Hib Hl Hal. ltac2:(PinC.pin_clear [@A; @bs; @A1; @ib; @Hib; @Hl; @Hal; @lo; @m; @ALO; @KLO;
      @CKSH]). intros off H. repeat split; try lia; Z.div_mod_to_equations; lia. Qed.
    Lemma b_rw : forall mm v24 v32 off, INVB mm v24 v32 -> 0 <= off <= 16 ->
      ov_read_bytes asegs mm (Z_to_bv 64 (A + ib + off)) 4 = Some (le4 (Z_to_bv 64 (wdp bs (ib + off)))).
    Proof using RNG ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs BUF A1 v0 ib Hib Hl. ltac2:(PinC.pin_clear
      [@RNG; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @lo; @A; @bs; @BUF; @A1; @v0;
      @ib; @Hib; @Hl; @ALO; @KLO; @CKSH]).
      intros mm v24 v32 off HINV H. destruct HINV as (_ & _ & _ & _ & _ & BY). destruct BUF as (_ & BF & _).
      apply (ck_buf_read4 mm A bs (ib + off) _ BY BF); [lia | lia | unfold wa; f_equal; lia].
    Qed.
    Lemma b_ar : forall off, 0 <= off <= 20 -> 0 <= A + ib + off < 2 ^ 64.
    Proof using sp lo A bs LOS KLO A1 ALO ib Hib Hl. ltac2:(PinC.pin_clear [@sp; @lo; @A; @bs; @LOS; @KLO; @A1; @ALO;
      @ib; @Hib; @Hl; @m; @CKSH]). intros off H. pose proof KLO as K. unfold KHIGH in K. pose_sp_range sp. lia. Qed.
    Lemma b_guard : forall k, 0 < k <= 64 -> bv_ltu (Z_to_bv 64 (- k)) (Z_to_bv 64 (A + ib)) = false.
    Proof using sp lo A bs LOS KLO A1 ALO ib Hib Hl. ltac2:(PinC.pin_clear [@sp; @lo; @A; @bs; @LOS; @KLO; @A1; @ALO;
      @ib; @Hib; @Hl; @m; @CKSH]).
      intros k Hk. apply guard_bltu_neg; [lia| lia|].
      pose proof KLO as K. unfold KHIGH in K. pose_sp_range sp. lia.
    Qed.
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
    Ltac b_dead G := zstep; zstep; apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G).
    Ltac b_word BF :=
      lazymatch goal with |- context [sx32 (Z_to_bv 64 (wdp bs ?j))] => rewrite (sx32_sxz (wdp bs j) (wdp_range64 bs j BF)) end.
    Ltac b_tabv :=
      lazymatch goal with |- context [sx32 (Z_to_bv 64 (btab ?k ?j))] => rewrite (sx32_sxz (btab k j) (btab_range64 k j)) end.
    Ltac btab_site r k idx ALEM KR IR MU WA MI TLB :=
      setreg r (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * k + idx))) ltac:(f_equal; symmetry; apply
        ALEM);
      let SX := fresh "SX" in let TR := fresh "TR" in let HI := fresh "HI" in
      pose proof (sxz_range (btab k idx)) as SX; pose proof (braid_addr_range k idx KR IR) as TR; pose proof IR as HI;
      let b2 := fresh "b" in let RD2 := fresh "RD" in let CK2 := fresh "CK" in let SR2 := fresh "SR" in let RDT := fresh "RDT" in
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        destruct (tab_check_mu _ lo m mm Symbols.AsanUbsan.s_crc_braid_table 1024 (256 * k + idx) (btab_unpoisoned m
          CKSH) MU WA TLB KLO eq_refl
                    (braid_idx_range k idx KR IR)) as (b2 & RD2 & CK2 & SR2);
        pose proof (btab_read mm k idx (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * k + idx))) MI KR IR
          (braid_wa k idx)) as RDT
      end.
    Ltac b_done := apply evtF_done; repeat eexists.
    Lemma braid_addrB3' : forall y, 139488 + ((y mod 4294967296) ≫ 24) ≪ 2 = Symbols.AsanUbsan.s_crc_braid_table + 4 *
      (256 * 3 + bI3 y).
    Proof using A bs ib. ltac2:(PinC.pin_clear [@A; @bs; @ib; @lo; @m; @ALO; @KLO; @CKSH]). intros y. unfold bI3.
      rewrite Z.shiftl_mul_pow2 by lia. change (2^2) with 4. lia. Qed.
    Definition bseg1_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_t0 q_s0 q_s1 q_a0 q_a4 q_s2 q_s7 q_s8 q_s9 q_s10 q_s11 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 (Z_to_bv 64 (sxz (wdp bs ib))) (Z_to_bv 64 (cnt)) q_s0
        q_s1 q_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) q_a4 (Z_to_bv 64 (x0)) (Z_to_bv 64 (x4)) (Z_to_bv 64
        2147450880) q_s2 (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (x2)) (Z_to_bv 64 (x1)) ws6 q_s7
        q_s8 q_s9 q_s10 q_s11 (Z_to_bv 64 (sxz (wdp bs (ib + 4)))) (Z_to_bv 64 (x3)) (Z_to_bv 64 (sxz (wdp bs (ib +
        8)))) (Z_to_bv 64 (sxz (wdp bs (ib + 12))))) F (Z_to_bv 64 0x80a98) fc None mm (seg_rom asegs)).
    Lemma bseg1 : forall (mm : amem) (v24 v32 : word) (p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 : word), INVB mm v24 v32 ->
      evtF asegs RNG (bseg1_post mm)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 p_t1 (Z_to_bv 64 (cnt)) p_s0 p_s1 p_a0 (Z_to_bv 64 (A + ib))
          wa2 (Z_to_bv 64 (A + ib)) p_a4 (Z_to_bv 64 (x0)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) p_s2 (Z_to_bv 64
          Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (x2)) (Z_to_bv 64 (x1)) ws6 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3
          (Z_to_bv 64 (x3)) p_t5 p_t6) F (Z_to_bv 64 0x809f8) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO BUF A1 ALO RISH RSTK v0 wa2
      ws6 ib cnt x0 x1 x2 x3 x4 Hib Hl Hal. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4;
      @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @BUF; @A1; @ALO; @RISH; @RSTK; @v0;
      @wa2; @ws6; @ib; @cnt; @x0; @x1; @x2; @x3; @x4; @Hib; @Hl; @Hal; @CKSH]).
      intros mm v24 v32 p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 HINV.
      pose proof HINV as (FR & ST & MU & WM & MI & BY). unfold crcz_frameb in FR.
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.AsanUbsan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (b_wk 0 ltac:(lia)) as WK0. rewrite !Z.add_0_r in WK0.
      pose proof (b_wk 4 ltac:(lia)) as WK1. pose proof (b_wk 8 ltac:(lia)) as WK2.
      pose proof (b_wk 12 ltac:(lia)) as WK3. pose proof (b_wk 16 ltac:(lia)) as WK4.
      pose proof (b_rw mm v24 v32 0 HINV ltac:(lia)) as RW0. rewrite !Z.add_0_r in RW0.
      pose proof (b_rw mm v24 v32 4 HINV ltac:(lia)) as RW1. pose proof (b_rw mm v24 v32 8 HINV ltac:(lia)) as RW2.
      pose proof (b_rw mm v24 v32 12 HINV ltac:(lia)) as RW3.
      pose proof (b_ar 0 ltac:(lia)) as AR0. rewrite Z.add_0_r in AR0.
      pose proof (b_ar 4 ltac:(lia)) as AR1. pose proof (b_ar 8 ltac:(lia)) as AR2.
      pose proof (b_ar 12 ltac:(lia)) as AR3. pose proof (b_ar 16 ltac:(lia)) as AR4.
      pose proof (sxz_range (wdp bs ib)) as SW0. pose proof (sxz_range (wdp bs (ib + 4))) as SW1.
      pose proof (sxz_range (wdp bs (ib + 8))) as SW2. pose proof (sxz_range (wdp bs (ib + 12))) as SW3.
      pose proof (b_guard 5 ltac:(lia)) as G5. pose proof (b_guard 9 ltac:(lia)) as G9. pose proof (b_guard 13 ltac:(lia)) as G13.
      pose proof (b_guard 17 ltac:(lia)) as G17. pose proof (b_guard 21 ltac:(lia)) as G21.
      zstep. zstep. apply evtF_if_false; [reflexivity|].
      bw_ck (A + ib) WK0 UNP MU WA. z3. b_join 14 0x80a10.
      b_dead G5.
      bw_ck (A + ib + 4) WK1 UNP MU WA. z4. zstep. b_word BF. b_join 28 0x80a30.
      b_dead G9.
      bw_ck (A + ib + 8) WK2 UNP MU WA. z4. zstep. b_word BF. b_join 30 0x80a50.
      b_dead G13.
      bw_ck (A + ib + 12) WK3 UNP MU WA. z4. zstep. b_word BF. b_join 31 0x80a70.
      b_dead G17. b_dead G21.
      bw_ck (A + ib + 16) WK4 UNP MU WA. z4. zstep. b_word BF. b_join 8 0x80a98.
      b_done.
    Qed.
    Definition bseg2_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_t0 q_s0 q_s1 q_a0 q_a5 q_a6 q_s2 q_s5 q_t5 q_t6 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 (Z_to_bv 64 (sxz (btab 0 (bI0 (dY0 (wdp bs (ib + 12))
        x3))))) (Z_to_bv 64 (cnt)) q_s0 q_s1 q_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) (Z_to_bv 64
        (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 0 + bI0 (dY0 (wdp bs (ib + 16)) x4)))) q_a5 q_a6 (Z_to_bv 64
        2147450880) q_s2 (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (sxz (btab 0 (bI0 (dY0 (wdp bs (ib
        + 4)) x1))))) q_s5 ws6 (Z_to_bv 64 ((dY0 (wdp bs (ib + 16)) x4))) (Z_to_bv 64 ((dY0 (wdp bs (ib + 12)) x3)))
        (Z_to_bv 64 ((dY0 (wdp bs (ib + 8)) x2))) (Z_to_bv 64 ((dY0 (wdp bs (ib + 4)) x1))) (Z_to_bv 64 ((dY0 (wdp bs
        ib) x0))) (Z_to_bv 64 (sxz (btab 0 (bI0 (dY0 (wdp bs ib) x0))))) (Z_to_bv 64 (sxz (btab 0 (bI0 (dY0 (wdp bs (ib
        + 8)) x2))))) q_t5 q_t6) F (Z_to_bv 64 0x80b4c) fc None mm (seg_rom asegs)).
    Lemma bseg2 : forall (mm : amem) (v24 v32 : word) (p_ra p_t0 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 : word), INVB mm v24 v32 ->
      evtF asegs RNG (bseg2_post mm)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 (Z_to_bv 64 (sxz (wdp bs ib))) (Z_to_bv 64 (cnt)) p_s0 p_s1
          p_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) p_a4 (Z_to_bv 64 (x0)) (Z_to_bv 64 (x4)) (Z_to_bv 64
          2147450880) p_s2 (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (x2)) (Z_to_bv 64 (x1)) ws6 p_s7
          p_s8 p_s9 p_s10 p_s11 (Z_to_bv 64 (sxz (wdp bs (ib + 4)))) (Z_to_bv 64 (x3)) (Z_to_bv 64 (sxz (wdp bs (ib +
          8)))) (Z_to_bv 64 (sxz (wdp bs (ib + 12))))) F (Z_to_bv 64 0x80a98) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 RI RISH v0 wa2
      ws6 ib cnt x0 x1 x2 x3 x4 Hib Hl R0 R1 R2 R3 R4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2;
      @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @RI;
      @RISH; @v0; @wa2; @ws6; @ib; @cnt; @x0; @x1; @x2; @x3; @x4; @Hib; @Hl; @R0; @R1; @R2; @R3; @R4; @ALO]).
      intros mm v24 v32 p_ra p_t0 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 HINV.
      pose proof HINV as (FR & ST & MU & WM & MI & BY). unfold crcz_frameb in FR.
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.AsanUbsan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (b_rw mm v24 v32 16 HINV ltac:(lia)) as RW4.
      pose proof (sxz_range (wdp bs (ib + 16))) as SW4.
      pose proof (sxz_range (wdp bs ib)) as SW0. pose proof (sxz_range (wdp bs (ib + 4))) as SW1.
      pose proof (sxz_range (wdp bs (ib + 8))) as SW2. pose proof (sxz_range (wdp bs (ib + 12))) as SW3.
      pose proof (dY0_range (wdp bs ib) x0 R0) as DY0. pose proof (dY0_range (wdp bs (ib + 4)) x1 R1) as DY1.
      pose proof (dY0_range (wdp bs (ib + 8)) x2 R2) as DY2. pose proof (dY0_range (wdp bs (ib + 12)) x3 R3) as DY3.
      pose proof (dY0_range (wdp bs (ib + 16)) x4 R4) as DY4.
      zstep. rewrite <- (dY0_unfold (wdp bs ib) x0). zstep. zstep. zstep.
      btab_site 14 0 (bI0 (dY0 (wdp bs ib) x0)) (braid_addrB0 (dY0 (wdp bs ib) x0)) k0_range (bI0_range (dY0 (wdp bs ib) x0)) MU WA MI TLB.
      z3. zstep. b_word BF. b_join 15 0x80abc.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 4)) x1). zstep. zstep. zstep.
      btab_site 15 0 (bI0 (dY0 (wdp bs (ib + 4)) x1)) (braid_addrB0 (dY0 (wdp bs (ib + 4)) x1)) k0_range (bI0_range (dY0 (wdp bs (ib + 4)) x1)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80ae0.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 8)) x2). zstep. zstep. zstep.
      btab_site 14 0 (bI0 (dY0 (wdp bs (ib + 8)) x2)) (braid_addrB0 (dY0 (wdp bs (ib + 8)) x2)) k0_range (bI0_range (dY0 (wdp bs (ib + 8)) x2)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80b04.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 12)) x3). zstep. zstep. zstep.
      btab_site 15 0 (bI0 (dY0 (wdp bs (ib + 12)) x3)) (braid_addrB0 (dY0 (wdp bs (ib + 12)) x3)) k0_range (bI0_range (dY0 (wdp bs (ib + 12)) x3)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80b28.
      zstep. rewrite <- (dY0_unfold (wdp bs (ib + 16)) x4). zstep. zstep. zstep.
      btab_site 14 0 (bI0 (dY0 (wdp bs (ib + 16)) x4)) (braid_addrB0 (dY0 (wdp bs (ib + 16)) x4)) k0_range (bI0_range (dY0 (wdp bs (ib + 16)) x4)) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80b4c.
      b_done.
    Qed.
    Definition bseg3_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_a0 q_a5 q_a6 q_s2 q_s5 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 1 (bI1 y3)))) (Z_to_bv 64 (sxz (btab 0
        (bI0 y3)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y2)))) q_a0
        (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 1
        + bI1 y4))) q_a5 q_a6 (Z_to_bv 64 2147450880) q_s2 (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64
        (sxz (btab 0 (bI0 y1)))) q_s5 ws6 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2)) (Z_to_bv 64 (y1))
        (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (sxz
        (btab 0 (bI0 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0))))) F (Z_to_bv 64 0x80c00) fc None mm (seg_rom asegs)).
    Lemma bseg3 : forall (mm : amem) (v24 v32 : word) (p_ra p_t0 p_s0 p_s1 p_a0 p_a5 p_a6 p_s2 p_s5 p_t5 p_t6 : word), INVB mm v24 v32 ->
      evtF asegs RNG (bseg3_post mm)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64 (cnt)) p_s0
          p_s1 p_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_braid_table + 4
          * (256 * 0 + bI0 y4))) p_a5 p_a6 (Z_to_bv 64 2147450880) p_s2 (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table)
          (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) p_s5 ws6 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2)) (Z_to_bv
          64 (y1)) (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) p_t5
          p_t6) F (Z_to_bv 64 0x80b4c) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF RI RISH v0 wa2 ws6
      ib cnt y0 y1 y2 y3 y4 RY0 RY1 RY2 RY3 RY4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3;
      @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @RI; @RISH; @v0;
      @wa2; @ws6; @ib; @cnt; @y0; @y1; @y2; @y3; @y4; @RY0; @RY1; @RY2; @RY3; @RY4; @ALO]).
      intros mm v24 v32 p_ra p_t0 p_s0 p_s1 p_a0 p_a5 p_a6 p_s2 p_s5 p_t5 p_t6 HINV.
      pose proof HINV as (FR & ST & MU & WM & MI & BY). unfold crcz_frameb in FR.
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.AsanUbsan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (btab_read mm 0 (bI0 y4) _ MI k0_range (bI0_range y4) (braid_wa 0 (bI0 y4))) as RDP. pose proof (bI0_range y4) as HRDP.
      zstep. zstep. zstep. zstep.
      btab_site 15 1 (bI1 y0) (braid_addrB1 y0) k1_range (bI1_range y0) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80b70.
      zstep. zstep. zstep. zstep.
      btab_site 14 1 (bI1 y1) (braid_addrB1 y1) k1_range (bI1_range y1) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80b94.
      zstep. zstep. zstep. zstep.
      btab_site 15 1 (bI1 y2) (braid_addrB1 y2) k1_range (bI1_range y2) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80bb8.
      zstep. zstep. zstep. zstep.
      btab_site 16 1 (bI1 y3) (braid_addrB1 y3) k1_range (bI1_range y3) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80bdc.
      zstep. zstep. zstep. zstep.
      btab_site 14 1 (bI1 y4) (braid_addrB1 y4) k1_range (bI1_range y4) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80c00.
      b_done.
    Qed.
    Definition bseg4_post : machine_state -> Prop := fun ms' => exists (mm3 : amem) (q_a0 q_a4 : word),
      ms' = (MS (mkR (Z_to_bv 64 (sxz (btab 2 (bI2 y2)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 1 (bI1
        y3)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64
        (sxz (btab 1 (bI1 y2)))) q_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) q_a4 (Z_to_bv 64
        (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 2 + bI2 y4))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0)))) (Z_to_bv 64
        2147450880) (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64
        (sxz (btab 0 (bI0 y1)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) ws6 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3)) (Z_to_bv
        64 (y2)) (Z_to_bv 64 (y1)) (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv 64 (sxz (btab 0 (bI0
        y2)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0))))) F (Z_to_bv 64 0x80cd8) fc None
        mm3 (seg_rom asegs))
      /\ INVB mm3 (Z_to_bv 64 (sxz (btab 2 (bI2 y1)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y0)))).
    Lemma bseg4 : forall (mm : amem) (v24 v32 : word) (p_ra p_a0 p_a5 p_a6 p_s2 p_s5 : word), INVB mm v24 v32 ->
      evtF asegs RNG bseg4_post
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 1 (bI1 y3)))) (Z_to_bv 64 (sxz (btab 0 (bI0
          y3)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y2)))) p_a0
          (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 *
          1 + bI1 y4))) p_a5 p_a6 (Z_to_bv 64 2147450880) p_s2 (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv
          64 (sxz (btab 0 (bI0 y1)))) p_s5 ws6 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3)) (Z_to_bv 64 (y2)) (Z_to_bv 64 (y1))
          (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (sxz
          (btab 0 (bI0 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0))))) F (Z_to_bv 64 0x80c00) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF ALO RI RISH RSTK
      v0 wa2 ws6 ib cnt y0 y1 y2 y3 y4 RY0 RY1 RY2 RY3 RY4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1;
      @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @ALO; @RI;
      @RISH; @RSTK; @v0; @wa2; @ws6; @ib; @cnt; @y0; @y1; @y2; @y3; @y4; @RY0; @RY1; @RY2; @RY3; @RY4]).
      intros mm v24 v32 p_ra p_a0 p_a5 p_a6 p_s2 p_s5 HINV.
      pose proof HINV as (FR & ST & MU & WM & MI & BY). unfold crcz_frameb in FR.
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.AsanUbsan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (btab_read mm 1 (bI1 y4) _ MI k1_range (bI1_range y4) (braid_wa 1 (bI1 y4))) as RDP. pose proof (bI1_range y4) as HRDP.
      zstep. zstep. zstep. zstep. zstep.
      btab_site 15 2 (bI2 y0) (braid_addrB2 y0) k2_range (bI2_range y0) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80c28.
      zstep. zstep. zstep. zstep. zstep.
      btab_site 14 2 (bI2 y1) (braid_addrB2 y1) k2_range (bI2_range y1) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80c50.
      zstep. zstep. zstep. zstep. zstep.
      btab_site 15 2 (bI2 y2) (braid_addrB2 y2) k2_range (bI2_range y2) MU WA MI TLB.
      z3. zstep. b_tabv. zstep. b_join 14 0x80c7c.
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mn _) =>
        pose proof (btab_read mn 2 (bI2 y2) _ MI k2_range (bI2_range y2) (braid_wa 2 (bI2 y2))) as RDN end.
      zstep. zstep. zstep. zstep. zstep.
      btab_site 14 2 (bI2 y3) (braid_addrB2 y3) k2_range (bI2_range y3) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80cac.
      zstep. zstep. zstep. zstep. zstep. zstep.
      btab_site 15 2 (bI2 y4) (braid_addrB2 y4) k2_range (bI2_range y4) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80cd8.
      apply evtF_done. unfold bseg4_post. eexists. do 2 eexists. split; [reflexivity|]. split; [exact FR|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact BY].
    Qed.
    Definition bseg5_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_a0 q_a5 q_t4 : word),
      ms' = (MS (mkR (Z_to_bv 64 (sxz (btab 2 (bI2 y2)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 1 (bI1
        y3)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv 64
        (sxz (btab 1 (bI1 y2)))) q_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) (Z_to_bv 64
        (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 3 + bI3 y4))) q_a5 (Z_to_bv 64 (sxz (btab 1 (bI1 y0))))
        (Z_to_bv 64 2147450880) (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table)
        (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) ws6 (Z_to_bv 64 (sxz (btab 3 (bI3
        y3)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y2)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y1)))) (Z_to_bv 64 (sxz (btab 3 (bI3
        y0)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y4)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) q_t4 (Z_to_bv 64 (sxz (btab 0
        (bI0 y3)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y4))))) F (Z_to_bv 64 0x80da4) fc None mm (seg_rom asegs)).
    Lemma bseg5 : forall (mm : amem) (p_a0 p_a4 : word), INVB mm (Z_to_bv 64 (sxz (btab 2 (bI2 y1)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y0)))) ->
      evtF asegs RNG (bseg5_post mm)
        (MS (mkR (Z_to_bv 64 (sxz (btab 2 (bI2 y2)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 1 (bI1
          y3)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y3)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv
          64 (sxz (btab 1 (bI1 y2)))) p_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) p_a4 (Z_to_bv 64
          (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 2 + bI2 y4))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0)))) (Z_to_bv
          64 2147450880) (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv
          64 (sxz (btab 0 (bI0 y1)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) ws6 (Z_to_bv 64 (y4)) (Z_to_bv 64 (y3))
          (Z_to_bv 64 (y2)) (Z_to_bv 64 (y1)) (Z_to_bv 64 (y0)) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) (Z_to_bv 64 (sxz
          (btab 0 (bI0 y2)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y4)))) (Z_to_bv 64 (sxz (btab 1 (bI1 y0))))) F (Z_to_bv 64
          0x80cd8) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 RI RISH v0 wa2
      ws6 ib cnt y0 y1 y2 y3 y4 Hib RY0 RY1 RY2 RY3 RY4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2;
      @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @RI;
      @RISH; @v0; @wa2; @ws6; @ib; @cnt; @y0; @y1; @y2; @y3; @y4; @Hib; @RY0; @RY1; @RY2; @RY3; @RY4; @ALO]).
      intros mm p_a0 p_a4 HINV.
      pose proof HINV as (FR & ST & MU & WM & MI & BY). unfold crcz_frameb in FR.
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.AsanUbsan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
      pose_zr_lits. pose proof (zb_length bs) as ZBL.
      pose proof (btab_read mm 2 (bI2 y4) _ MI k2_range (bI2_range y4) (braid_wa 2 (bI2 y4))) as RDP. pose proof (bI2_range y4) as HRDP.
      zstep. zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 14 3 (bI3 y0) (braid_addrB3 y0) k3_range (bI3_range y0) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80d04.
      zstep. zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 15 3 (bI3 y1) (braid_addrB3 y1) k3_range (bI3_range y1) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 14 0x80d30.
      zstep. zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 10 3 (bI3 y2) (braid_addrB3 y2) k3_range (bI3_range y2) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80d5c.
      zstep. rewrite srliw24_form. zstep. zstep. zstep. zstep.
      btab_site 15 3 (bI3 y3) (braid_addrB3' y3) k3_range (bI3_range y3) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 10 0x80d84.
      zstep. rewrite srliw24_form. zstep. zstep.
      btab_site 14 3 (bI3 y4) (braid_addrB3' y4) k3_range (bI3_range y4) MU WA MI TLB.
      z3. zstep. b_tabv. b_join 15 0x80da4.
      b_done.
    Qed.
    Definition bseg6_post (mm : amem) : machine_state -> Prop := fun ms' => exists (q_ra q_t0 q_t1 q_s0 q_s1 q_a0 q_a4 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 q_t5 q_t6 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 q_t1 (Z_to_bv 64 (cnt + -1)) q_s0 q_s1 q_a0 (Z_to_bv 64 (A
        + ib + 20)) wa2 (Z_to_bv 64 (A + ib + 20)) q_a4 (Z_to_bv 64 (dLaneM y0)) (Z_to_bv 64 (dLaneM y4)) (Z_to_bv 64
        2147450880) (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table)) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table)
        (Z_to_bv 64 (dLaneM y2)) (Z_to_bv 64 (dLaneM y1)) ws6 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 (Z_to_bv 64 (dLaneM y3))
        q_t5 q_t6) F (Z_to_bv 64 0x80dfc) fc None mm (seg_rom asegs)).
    Lemma bseg6 : forall (mm : amem) (p_a0 p_a5 p_t4 : word), INVB mm (Z_to_bv 64 (sxz (btab 2 (bI2 y1)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y0)))) ->
      evtF asegs RNG (bseg6_post mm)
        (MS (mkR (Z_to_bv 64 (sxz (btab 2 (bI2 y2)))) (Z_to_bv 64 (SP + -144)) gp tp (Z_to_bv 64 (sxz (btab 1 (bI1
          y3)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y2)))) (Z_to_bv 64 (cnt)) (Z_to_bv 64 (sxz (btab 1 (bI1 y1)))) (Z_to_bv
          64 (sxz (btab 1 (bI1 y2)))) p_a0 (Z_to_bv 64 (A + ib)) wa2 (Z_to_bv 64 (A + ib)) (Z_to_bv 64
          (Symbols.AsanUbsan.s_crc_braid_table + 4 * (256 * 3 + bI3 y4))) p_a5 (Z_to_bv 64 (sxz (btab 1 (bI1 y0))))
          (Z_to_bv 64 2147450880) (Z_to_bv 64 (sxz (btab 1 (bI1 y4)))) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_braid_table)
          (Z_to_bv 64 (sxz (btab 0 (bI0 y1)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y3)))) ws6 (Z_to_bv 64 (sxz (btab 3 (bI3
          y3)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y2)))) (Z_to_bv 64 (sxz (btab 3 (bI3 y1)))) (Z_to_bv 64 (sxz (btab 3 (bI3
          y0)))) (Z_to_bv 64 (sxz (btab 2 (bI2 y4)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y0)))) p_t4 (Z_to_bv 64 (sxz (btab 0
          (bI0 y3)))) (Z_to_bv 64 (sxz (btab 0 (bI0 y4))))) F (Z_to_bv 64 0x80da4) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO BUF RI RISH RSTK v0 wa2 ws6
      ib cnt y0 y1 y2 y3 y4. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7;
      @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @BUF; @RI; @RISH; @RSTK; @v0; @wa2; @ws6; @ib; @cnt;
      @y0; @y1; @y2; @y3; @y4; @ALO; @CKSH]).
      intros mm p_a0 p_a5 p_t4 HINV.
      pose proof HINV as (FR & ST & MU & WM & MI & BY). unfold crcz_frameb in FR.
      pose proof BUF as (BY0 & BF & UNP & RB & RSH).
      pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
      pose proof (btab_shrng RNG RISH) as RSHT. unfold ABRAID in RSHT.
      assert (TLB : Symbols.AsanUbsan.s_crc_braid_table + 4 * 1024 <= lo) by lia.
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
      zstep. zstep.
      zstep. zstep. zstep. zstep.
      zstep. zstep. zstep.
      zstep. zstep. zstep. zstep. zstep.
      zstep. zstep.
      rewrite <- (dLaneM_unfold y0).
      rewrite <- (dLaneM_unfold y1).
      rewrite <- (dLaneM_unfold y2).
      rewrite <- (dLaneM_unfold y3).
      rewrite <- (dLaneM_unfold y4).
      b_done.
    Qed.
  End B.
End P.
End CrcB_zbraid.
Module CrcB_zbloop.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue C8_3.CrcBMirror C8.CrcB_zkit C8.CrcB_zbraid.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
    Variables (v0 wa2 ws6 : word) (i0 : Z).
    Hypothesis Hi0 : 0 <= i0 <= LEN.
    Notation INVB mm v24 v32 := (crcz_invb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 (Z_to_bv 64
      Symbols.AsanUbsan.s_crc_table) (Z_to_bv 64 0) v24 v32 m mm).
    Definition biter_post (ib cnt x0 x1 x2 x3 x4 : Z) : machine_state -> Prop := fun ms' => exists (mm3 : amem) (w24 w32 : word) (q_ra q_t0 q_t1 q_s0 q_s1 q_a0 q_a4 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 q_t5 q_t6 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 q_t1 (Z_to_bv 64 (cnt + -1)) q_s0 q_s1 q_a0 (Z_to_bv 64 (A
        + ib + 20)) wa2 (Z_to_bv 64 (A + ib + 20)) q_a4 (Z_to_bv 64 (dLaneM (dY0 (wdp bs ib) x0))) (Z_to_bv 64 (dLaneM
        (dY0 (wdp bs (ib + 16)) x4))) (Z_to_bv 64 2147450880) (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table)) (Z_to_bv 64
        Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (dLaneM (dY0 (wdp bs (ib + 8)) x2))) (Z_to_bv 64 (dLaneM (dY0
        (wdp bs (ib + 4)) x1))) ws6 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 (Z_to_bv 64 (dLaneM (dY0 (wdp bs (ib + 12)) x3)))
        q_t5 q_t6) F (Z_to_bv 64 0x80dfc) fc None mm3 (seg_rom asegs))
      /\ INVB mm3 w24 w32.
    Lemma braid_iter : forall (mm : amem) (v24 v32 : word) (ib cnt x0 x1 x2 x3 x4 : Z) (p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 : word),
      INVB mm v24 v32 -> 0 <= ib -> ib + 20 <= LEN -> (A + ib) mod 4 = 0 -> 1 <= cnt < 2^64 ->
      0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
      evtF asegs RNG (biter_post ib cnt x0 x1 x2 x3 x4)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 p_t1 (Z_to_bv 64 (cnt)) p_s0 p_s1 p_a0 (Z_to_bv 64 (A + ib))
          wa2 (Z_to_bv 64 (A + ib)) p_a4 (Z_to_bv 64 (x0)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) p_s2 (Z_to_bv 64
          Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (x2)) (Z_to_bv 64 (x1)) ws6 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3
          (Z_to_bv 64 (x3)) p_t5 p_t6) F (Z_to_bv 64 0x809f8) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH
      RSTK v0 wa2 ws6. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
      @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @v0; @wa2;
      @ws6]).
      intros mm v24 v32 ib cnt x0 x1 x2 x3 x4 p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 HINV Hib Hl Hal Rc R0 R1 R2 R3 R4.
      pose proof BUF as (_ & BF & _).
      pose proof (dY0_range (wdp bs ib) x0 R0) as DY0. pose proof (dY0_range (wdp bs (ib + 4)) x1 R1) as DY1.
      pose proof (dY0_range (wdp bs (ib + 8)) x2 R2) as DY2. pose proof (dY0_range (wdp bs (ib + 12)) x3 R3) as DY3.
      pose proof (dY0_range (wdp bs (ib + 16)) x4 R4) as DY4.
      eapply evtF_cut; [eapply (bseg1 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (v0 := v0) (wa2 := wa2) (ws6 := ws6); eassumption|].
      cbv beta. intros ms1 P1. unfold bseg1_post in P1. destruct_exs P1. subst ms1.
      eapply evtF_cut; [eapply (bseg2 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (v0 := v0) (wa2 := wa2) (ws6 := ws6); eassumption|].
      cbv beta. intros ms2 P2. unfold bseg2_post in P2. destruct_exs P2. subst ms2.
      eapply evtF_cut; [eapply (bseg3 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (v0 := v0) (wa2 := wa2) (ws6 := ws6); eassumption|].
      cbv beta. intros ms3 P3. unfold bseg3_post in P3. destruct_exs P3. subst ms3.
      eapply evtF_cut; [eapply (bseg4 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (v0 := v0) (wa2 := wa2) (ws6 := ws6); eassumption|].
      cbv beta. intros ms4 P4. unfold bseg4_post in P4. destruct_exs P4. destruct P4 as [-> HINV3].
      eapply evtF_cut; [eapply (bseg5 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (v0 := v0) (wa2 := wa2) (ws6 := ws6); eassumption|].
      cbv beta. intros ms5 P5. unfold bseg5_post in P5. destruct_exs P5. subst ms5.
      eapply evtF_cut; [eapply (bseg6 RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs) with (v0 := v0) (wa2 := wa2) (ws6 := ws6); eassumption|].
      cbv beta. intros ms6 P6. unfold bseg6_post in P6. destruct_exs P6. subst ms6.
      apply evtF_done. unfold biter_post. eexists. eexists. eexists. do 15 eexists. split; [reflexivity| exact HINV3].
    Qed.
    Definition bloop_post (c nb : Z) : machine_state -> Prop := fun ms' => exists (mm3 : amem) (w24 w32 : word) (X0 X1 X2 X3 X4 : Z) (q_ra q_t0 q_t1 q_t2 q_s0 q_s1 q_a0 q_a1 q_a3 q_a4 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3 q_t5 q_t6 : word),
      ms' = (MS (mkR q_ra (Z_to_bv 64 (SP + -144)) gp tp q_t0 q_t1 q_t2 q_s0 q_s1 q_a0 q_a1 wa2 q_a3 q_a4 (Z_to_bv 64
        (X0)) (Z_to_bv 64 (X4)) (Z_to_bv 64 2147450880) (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table)) (Z_to_bv 64
        Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (X2)) (Z_to_bv 64 (X1)) ws6 q_s7 q_s8 q_s9 q_s10 q_s11 q_t3
        (Z_to_bv 64 (X3)) q_t5 q_t6) F (Z_to_bv 64 0x80f98) fc None mm3 (seg_rom asegs))
      /\ INVB mm3 w24 w32
      /\ (0 <= X0 < 2^64 /\ 0 <= X1 < 2^64 /\ 0 <= X2 < 2^64 /\ 0 <= X3 < 2^64 /\ 0 <= X4 < 2^64)
      /\ [X0 mod 2^32; X1 mod 2^32; X2 mod 2^32; X3 mod 2^32; X4 mod 2^32]
           = braid_state [c; 0; 0; 0; 0] (Z.to_nat nb) (skipn (Z.to_nat i0) bs).
    Lemma braid_loop : forall (k : nat) (c nb : Z) (mm : amem) (v24 v32 : word) (t ib cnt x0 x1 x2 x3 x4 : Z) (p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 : word),
      INVB mm v24 v32 -> ib = i0 + 20 * t -> cnt = nb - t -> Z.of_nat (S k) = nb - t -> 0 <= t -> i0 + 20 * nb + 20 <= LEN -> (A + i0) mod 4 = 0 ->
      0 <= x0 < 2^64 -> 0 <= x1 < 2^64 -> 0 <= x2 < 2^64 -> 0 <= x3 < 2^64 -> 0 <= x4 < 2^64 ->
      [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
        = braid_state [c; 0; 0; 0; 0] (Z.to_nat t) (skipn (Z.to_nat i0) bs) ->
      evtF asegs RNG (bloop_post c nb)
        (MS (mkR p_ra (Z_to_bv 64 (SP + -144)) gp tp p_t0 p_t1 (Z_to_bv 64 (cnt)) p_s0 p_s1 p_a0 (Z_to_bv 64 (A + ib))
          wa2 (Z_to_bv 64 (A + ib)) p_a4 (Z_to_bv 64 (x0)) (Z_to_bv 64 (x4)) (Z_to_bv 64 2147450880) p_s2 (Z_to_bv 64
          Symbols.AsanUbsan.s_crc_braid_table) (Z_to_bv 64 (x2)) (Z_to_bv 64 (x1)) ws6 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3
          (Z_to_bv 64 (x3)) p_t5 p_t6) F (Z_to_bv 64 0x809f8) fc None mm (seg_rom asegs)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH
      RSTK v0 wa2 ws6 i0 Hi0. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7;
      @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @v0; @wa2;
      @ws6; @i0; @Hi0]).
      induction k as [|k IH]; intros c nb mm v24 v32 t ib cnt x0 x1 x2 x3 x4 p_ra p_t0 p_t1 p_s0 p_s1 p_a0 p_a4 p_s2 p_s7 p_s8 p_s9 p_s10 p_s11 p_t3 p_t5 p_t6 HINV Eib Ecnt Hk Ht Hl Hal R0 R1 R2 R3 R4 EL; subst ib cnt;
        pose proof BUF as (_ & BF & _); pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
        pose proof (braid_lanes_step c bs i0 t x0 x1 x2 x3 x4 BF ltac:(lia) Ht ltac:(lia) EL) as EL';
        (eapply evtF_cut; [eapply (braid_iter mm v24 v32 (i0 + 20 * t) (nb - t) x0 x1 x2 x3 x4); first [eassumption | lia | (Z.div_mod_to_equations; lia)]|]);
        cbv beta; intros ms1 P1; unfold biter_post in P1; destruct_exs P1; destruct P1 as [-> HINV3];
        zstep; if_cases K; zify_cond K.
      - exfalso. lia.
      - zstep. apply evtF_done. unfold bloop_post. eexists. eexists. eexists.
        eexists (dLaneM (dY0 (wdp bs (i0 + 20 * t)) x0)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 4)) x1)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 8)) x2)),
                (dLaneM (dY0 (wdp bs (i0 + 20 * t + 12)) x3)), (dLaneM (dY0 (wdp bs (i0 + 20 * t + 16)) x4)).
        do 18 eexists. split; [reflexivity|]. split; [exact HINV3|].
        split; [repeat split; apply dLaneM_range|].
        replace nb with (t + 1) by lia. exact EL'.
      - setreg 11 (Z_to_bv 64 (A + (i0 + 20 * (t + 1)))) ltac:(f_equal; lia).
        setreg 13 (Z_to_bv 64 (A + (i0 + 20 * (t + 1)))) ltac:(f_equal; lia).
        setreg 7 (Z_to_bv 64 (nb - (t + 1))) ltac:(f_equal; lia).
        eapply (IH c nb _ _ _ (t + 1) (i0 + 20 * (t + 1)) (nb - (t + 1))); first [exact HINV3 | exact EL' | apply dLaneM_range | reflexivity | lia].
      - exfalso. lia.
    Qed.
  End L.
End P.
End CrcB_zbloop.
Module CrcB_zentry.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue C8_3.CrcBMirror C8.CrcB_zkit C8.CrcB_zbloop.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Lemma rw_cells_CB16_C8C8 : forall m A pre bs post,
  rw_cells asegs m A (pre ++ CB 16 bs :: post) ->
  rw_cells asegs m A (pre ++ C8 (le_bytes_to_word (firstn 8 bs)) :: C8 (le_bytes_to_word (firstn 8 (skipn 8 bs))) :: post).
Proof.
  intros m A pre bs post H.
  apply (rw_cells_split_CB asegs m A pre 16 bs post [8;8]%nat) in H; [|reflexivity].
  cbn [mk_CB_cells app] in H.
  apply (rw_cells_CB8_C8 m A pre) in H.
  assert (E : forall (x : cell) (l : list cell), pre ++ x :: l = (pre ++ [x]) ++ l) by (intros; rewrite <- app_assoc; reflexivity).
  rewrite E in H. apply rw_cells_CB8_C8 in H. rewrite <- E in H. exact H.
Qed.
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
      (x1 x5 x6 x7 x8 x9 x10 x13 x14 x16 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 -> 0 <= i -> (A + i) mod 4 = 0 -> 20 <= LEN - i -> 0 <= c < 2^32 ->
    res = (let r := braid_from c (skipn (Z.to_nat i) bs) in Z.lxor (crc_bytes (fst r) (snd r)) M32) ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (LEN - i)) x13 x14
               (Z_to_bv 64 c) x16 (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table) x19 x20 x21
                 (Z_to_bv 64 (A + i))
               x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 0x8099c) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK
    LAST. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
    @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @LAST]).
    intros m1 i c res x1 x5 x6 x7 x8 x9 x10 x13 x14 x16 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31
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
    assert (AR : 0 <= A + i < 2 ^ 64) by lia.
    zstep. zstep. zstep. zstep.
    zstep. rewrite mulhu20_form, <- EQ.
    zstep. rewrite DQ.
    zstep. zstep. zstep. if_cases K; zify_cond K.
    -
      assert (BK : blks = 1) by (rewrite ?Z.mod_small in K by lia; lia).
      zstep. zstep. zstep. zstep.
      zstep. rewrite land3_mod, Hal.
      zstep. apply evtF_if_false; [reflexivity|].
      eapply (LAST _ i c 0 0 0 0 n1 blks res); try lia.
      + split; [eexists; eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
      + rewrite HR. cbv zeta.
        rewrite (braid_from_lanes c bs i blks c 0 0 0 0 Hi Ebl B1 BL).
        * cbn [fst snd]. rewrite BK. replace (i + 20 * (1 - 1)) with i by lia. reflexivity.
        * rewrite BK. cbn [Z.sub Z.to_nat Z.pos_sub Z.add Z.opp]. rewrite braid_state_0, (Z.mod_small c), !Z.mod_0_l by lia. reflexivity.
    -
      assert (BK : 2 <= blks) by (rewrite ?Z.mod_small in K by lia; lia).
      assert (RM : 0 <= blks * 20 < 2 ^ 64) by lia.
      zstep. zstep. zstep. zstep.
      zstep. rewrite land3_mod, Hal.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        lazymatch goal with H : rw_cells asegs mx (SP + -144) (C8 ?a :: C8 ?b :: C8 ?c0 :: CB 16 ?j :: ?rest) |- _ =>
          apply (rw_cells_CB16_C8C8 mx (SP + -144) [C8 a; C8 b; C8 c0] j rest) in H; cbn [app] in H
        end end.
      setreg 7 (Z_to_bv 64 (blks - 1)) ltac:(f_equal; lia).
      setreg 22 (Z_to_bv 64 (A + (i + 20 * (blks - 1)))) ltac:(f_equal; lia).
      eapply evtF_cut.
      { eapply (braid_loop RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK)
          with (v0 := Z_to_bv 64 blks) (wa2 := Z_to_bv 64 n1) (ws6 := Z_to_bv 64 (A + (i + 20 * (blks - 1))))
               (i0 := i) (k := Z.to_nat (blks - 2)) (c := c) (nb := blks - 1) (t := 0) (ib := i) (cnt := blks - 1) (x0 := c) (x1 := 0) (x2 := 0) (x3 := 0) (x4 := 0);
          try lia.
        - split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; eassumption.
        - cbn [Z.to_nat]. rewrite braid_state_0, (Z.mod_small c), !Z.mod_0_l by lia. reflexivity. }
      cbv beta. intros ms3 P3. unfold bloop_post in P3. destruct_exs P3.
      destruct P3 as (-> & HINV3 & (RX0 & RX1 & RX2 & RX3 & RX4) & EL).
      assert (AL : (A + (i + 20 * (blks - 1))) mod 4 = 0) by (clear - Hal; Z.div_mod_to_equations; lia).
      assert (ARL : 0 <= A + (i + 20 * (blks - 1)) < 2 ^ 64) by lia.
      zstep. zstep. rewrite land3_mod, AL.
      zstep. apply evtF_if_true; [reflexivity|].
      eapply (LAST _ (i + 20 * (blks - 1)) _ _ _ _ _ n1 blks res); try eassumption; try lia.
      all: first [ (eapply crcz_invb_invl; exact HINV3)
                 | (rewrite HR; cbv zeta; rewrite (braid_from_lanes c bs i blks _ _ _ _ _ Hi Ebl B1 BL EL); reflexivity)
                 | (Z.div_mod_to_equations; lia) ].
  Qed.
  Lemma crcz_align : forall (k : nat) (m1 : amem) (i c res : Z)
      (x1 x5 x6 x7 x8 x9 x10 x12 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 -> 0 <= i -> Z.of_nat (S k) = 4 - (A + i) mod 4 -> (A + i) mod 4 <> 0 ->
    i + (4 - (A + i) mod 4) + 20 <= LEN -> 0 <= c < 2^32 ->
    res = crcz_from A c bs i ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + i)) x12 (Z_to_bv 64 (-1)) (Z_to_bv 64 1)
               (Z_to_bv 64 c) (Z_to_bv 64 (LEN - i)) (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table)
                 x19 x20 x21 (Z_to_bv 64 (A + i))
               x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 0x8090c) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK
    LAST. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
    @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @LAST]).
    induction k as [|k IH];
      intros m1 i c res x1 x5 x6 x7 x8 x9 x10 x12 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 HINV Hi Hk Hna Hl Hc HR;
      pose proof HINV as (FRc & ST & MU & WM & MI & BY);
      pose proof BUF as (BY0 & BF & UNP & RB & RSH);
      pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia);
      pose proof (ctab_shrng RNG RISH) as RSHT; unfold ACRCTAB in RSHT;
      pose_zr_lits;
      pose proof (bz_range bs i BF) as BR;
      assert (TL : Symbols.AsanUbsan.s_crc_table + 4 * 256 <= lo) by lia;
      rewrite (crcz_from_step A c bs i ltac:(lia) ltac:(lia) Hna) in HR; change (bzp bs i) with (bz bs i) in HR;
      pose proof (crc_byte_range c (bz bs i) Hc) as CBR;
      assert (AR : 0 <= A + i < 2 ^ 64) by lia;
      zstep; (apply evtF_if_false; [apply guard_beq_m1; lia|]);
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + i) 1 UNP MU WA ALO KLO
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
      zstep; zstep; zstep; rewrite sxb_sval; zstep; ck_fast 12 0x80920 CK;
      pose proof (ck_buf_read m1 A bs i _ BY ltac:(lia) eq_refl) as RDB;
      zstep; cbv beta; rewrite (bz_val bs i BF);
      zstep; zstep; zstep; zstep;
      set (idx := Z.land (Z.lxor (bz bs i) c) 255);
      pose proof (land255_range (Z.lxor (bz bs i) c)) as Hidx; fold idx in Hidx;
      pose proof (ctab_range idx) as CR; pose proof (ctab_addr_range idx Hidx) as TR;
      setreg 12 (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * idx))
        ltac:(f_equal; subst idx; rewrite <- crc_idx_form by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2^2) with 4; ring);
      destruct (tab_check_mu _ lo m m1 Symbols.AsanUbsan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA TL KLO
        eq_refl Hidx) as (b2 & RD2 & CK2 & SR2);
      pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT;
      zstep; zstep; zstep; rewrite sxb_sval; zstep; ck_fast 6 0x80944 CK2;
      zstep; rewrite (zx32_lit (ctab idx) CR);
      zstep; zstep; zstep; zstep;
      change (Z.lxor (c ≫ 8) (ctab idx)) with (crc_byte c (bz bs i));
      zstep; zstep; (if_cases KE; zify_cond KE; [exfalso; rewrite ?Z.mod_small in KE by lia; lia|]);
      zstep; rewrite land3_mod; zstep; zstep; if_cases KA; zify_cond KA;
      try (exfalso; clear - KA Hk; lia).
    -
      zstep.
      setreg 11 (Z_to_bv 64 (A + (i + 1))) ltac:(f_equal; lia).
      setreg 22 (Z_to_bv 64 (A + (i + 1))) ltac:(f_equal; lia).
      setreg 12 (Z_to_bv 64 (LEN - (i + 1))) ltac:(f_equal; lia).
      eapply (crcz_blk m1 (i + 1) (crc_byte c (bz bs i)) res); try eassumption; try lia.
      all: first [ (rewrite HR; apply crcz_from_aligned; replace (A + (i + 1)) with (A + i + 1) by lia; exact KA)
                 | (clear - KA Hk Hl Hna; lia) ].
    -
      setreg 11 (Z_to_bv 64 (A + (i + 1))) ltac:(f_equal; lia).
      setreg 22 (Z_to_bv 64 (A + (i + 1))) ltac:(f_equal; lia).
      setreg 16 (Z_to_bv 64 (LEN - (i + 1))) ltac:(f_equal; lia).
      eapply (IH m1 (i + 1) (crc_byte c (bz bs i)) res); try eassumption; try lia.
      all: clear - KA Hk Hl Hna; lia.
  Qed.
  Lemma crcz_main : forall (c : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    mem_inv asegs m -> stk asegs m lo SP -> rt_got m -> rt_shbase m -> 0 <= c < 2^64 ->
    evtF asegs RNG (POST (crc32_z_model A c bs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 A) (Z_to_bv 64 LEN) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.AsanUbsan.s_crc32_z) fc None m (seg_rom asegs)).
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
        setreg 22 (Z_to_bv 64 (A + 0)) ltac:(f_equal; lia).
        setreg 12 (Z_to_bv 64 (LEN - 0)) ltac:(f_equal; lia).
        eapply (crcz_blk _ 0 (crc_pre c)); [exact HINV | lia | rewrite Z.add_0_r; exact KA | lia | exact CPR |].
        rewrite E0. apply crcz_from_aligned. rewrite Z.add_0_r. exact KA.
      + rewrite ?Z.mod_small in KA by lia.
        zstep. zstep. zstep. zstep.
        setreg 11 (Z_to_bv 64 (A + 0)) ltac:(f_equal; lia).
        setreg 22 (Z_to_bv 64 (A + 0)) ltac:(f_equal; lia).
        setreg 16 (Z_to_bv 64 (LEN - 0)) ltac:(f_equal; lia).
        eapply (crcz_align (Z.to_nat (4 - A mod 4 - 1)) _ 0 (crc_pre c)); [exact HINV | lia | | | | exact CPR | exact E0];
          rewrite ?Z.add_0_r; clear - KA K; lia.
  Qed.
End P.
End CrcB_zentry.
Module CrcB_zlast.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue C8_3.CrcBMirror C8.CrcB_zkit.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
  Notation INVL m1 v0 := (crcz_invl ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 SP lo A bs v0 m m1).
  Notation POST res := (ck_postA 144 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc res lo m).
  Ltac ctabY_site MU WA MI TL :=
    let w := getreg 10 in
    lazymatch w with
    | Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + Z.land ?y 255 ≪ 2) =>
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        setreg 10 (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * Z.land y 255)) ltac:(f_equal; apply ctab_addr_formB);
        let idx := fresh "idx" in let Hidx := fresh "Hidx" in let SX := fresh "SX" in let CR := fresh "CR" in
        set (idx := Z.land y 255);
        pose proof (land255_range y) as Hidx; fold idx in Hidx;
        pose proof (sxz_range (ctab idx)) as SX; pose proof (ctab_range64 idx) as CR;
        let TR := fresh "TR" in pose proof (ctab_addr_range idx Hidx) as TR;
        let b2 := fresh "b" in let RD2 := fresh "RD" in let CK2 := fresh "CK" in let SR2 := fresh "SR" in let RDT := fresh "RDT" in
        destruct (tab_check_mu _ lo m m1 Symbols.AsanUbsan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA TL KLO
          eq_refl Hidx) as (b2 & RD2 & CK2 & SR2);
        pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT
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
    | |- context [Z.lxor (sxz (ctab ?ix)) ((?y mod 4294967296) ≫ 8)] =>
        subst ix; rewrite <- (dY1B_unfold y);
        let R := fresh "R" Y' in let M := fresh "M" Y' in
        pose proof (dY1B_range y) as R; pose proof (dY1B_mod32 y) as M;
        let E := fresh "E" in remember (dY1B y) as Y' eqn:E; clear E
    end.
  Ltac round1 U OK Y' MU WA MI TL :=
    zstep; zstep; zstep; ctabY_site MU WA MI TL; tabY_ck U OK;
    zstep;
    lazymatch goal with |- context [sx32 (Z_to_bv 64 (ctab ?ix))] => rewrite (sx32_sxz (ctab ix) (ctab_range64 ix)) end;
    zstep; rewrite srliw8_form;
    zstep; absorb1 Y'.
  Ltac absorbN Y' :=
    lazymatch goal with
    | |- context [Z.lxor (Z.lxor (Z.lxor ((?y mod 4294967296) ≫ 8) ?x) (sxz ?w)) (sxz (ctab ?ix))] =>
        subst ix; rewrite <- (dYnB_unfold y x w);
        let R := fresh "R" Y' in let M := fresh "M" Y' in
        pose proof (dYnB_range y x w ltac:(assumption)) as R; pose proof (dYnB_mod32 y x w ltac:(assumption)) as M;
        let E := fresh "E" in remember (dYnB y x w) as Y' eqn:E; clear E
    end.
  Ltac roundN U1 OK1 a w U2 OK2 Y' UNP MU WA MI TL WK RW :=
    zstep; zstep; zstep; ctabY_site MU WA MI TL; tabY_ck U1 OK1;
    word_ck a U2 OK2 UNP MU WA WK;
    zstep; rewrite (sx32_sxz w RW);
    zstep; rewrite srliw8_form;
    zstep; zstep; zstep; absorbN Y'.
  Section D.
    Variables (m1 : amem) (iL x0 x1 x2 x3 x4 n1 blks : Z)
              (x1r x5 x7 x8 x9 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 : word).
    Hypothesis HINV : INVL m1 (Z_to_bv 64 blks).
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
    Notation DST pc x6 x10 x13 x14 x15 :=
      (MS (mkR x1r (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + iL)) (Z_to_bv 64 n1) x13 x14
               x15 (Z_to_bv 64 x4) (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table) x19 (Z_to_bv 64
                 x2) (Z_to_bv 64 x1)
               x22 x23 x24 x25 x26 x27 x28 (Z_to_bv 64 x3) x30 x31)
          F (Z_to_bv 64 pc) fc None m1 (seg_rom asegs)).
    Definition dword_post (pc : Z) (E : Z) : machine_state -> Prop :=
      fun ms' => exists (Y' : Z) (x6 x10 x14 x15 : word),
        ms' = DST pc x6 x10 (Z_to_bv 64 Y') x14 x15 /\ 0 <= Y' < 2^64 /\ Y' mod 2^32 = E.
    Lemma d_wk : forall off, off = 0 \/ off = 4 \/ off = 8 \/ off = 12 \/ off = 16 ->
      A <= A + iL + off /\ A + iL + off + 4 <= A + LEN /\ 1 <= 4 /\ (A + iL + off) mod 8 + 4 <= 8.
    Proof using A bs A1 iL Hi Hl Hal. ltac2:(PinC.pin_clear [@A; @bs; @A1; @iL; @Hi; @Hl; @Hal; @m1; @lo; @m; @CKSH;
      @KLO; @ALO; @HINV; @BUF; @sp; @RNG; @RISH]). intros off H. repeat split; try lia; Z.div_mod_to_equations; lia.
      Qed.
    Lemma d_rw : forall off, 0 <= off <= 16 ->
      ov_read_bytes asegs m1 (Z_to_bv 64 (A + iL + off)) 4 = Some (le4 (Z_to_bv 64 (wdp bs (iL + off)))).
    Proof using RNG ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs BUF A1 m1 iL blks HINV Hi Hl.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @lo; @A;
      @bs; @BUF; @A1; @m1; @iL; @blks; @HINV; @Hi; @Hl; @CKSH; @KLO; @ALO; @RISH]).
      intros off H. destruct HINV as (_ & _ & _ & _ & _ & BY). destruct BUF as (_ & BF & _).
      apply (ck_buf_read4 m1 A bs (iL + off) _ BY BF); [lia | lia | unfold wa; f_equal; lia].
    Qed.
    Lemma d_ar : forall off, 0 <= off <= 20 -> 0 <= A + iL + off < 2 ^ 64.
    Proof using ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs LOS KLO A1 ALO m1 iL blks HINV Hi Hl.
      ltac2:(PinC.pin_clear [@ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @lo; @A; @bs;
      @LOS; @KLO; @A1; @ALO; @m1; @iL; @blks; @HINV; @Hi; @Hl; @CKSH; @BUF; @RNG; @RISH]). intros off H. destruct HINV
      as (_ & ST & _). destruct ST as (L0 & _). pose proof KLO as K. unfold KHIGH in K. pose_sp_range sp. lia. Qed.
    Lemma d_tl : Symbols.AsanUbsan.s_crc_table + 4 * 256 <= lo.
    Proof using lo A bs KLO iL. ltac2:(PinC.pin_clear [@lo; @A; @bs; @KLO; @iL; @m1; @m; @CKSH; @ALO; @HINV; @BUF; @sp;
      @RNG; @RISH]). pose proof KLO as K. unfold KHIGH in K. lia. Qed.
    Lemma d_guard : forall k, 0 < k <= 64 -> bv_ltu (Z_to_bv 64 (- k)) (Z_to_bv 64 (A + iL)) = false.
    Proof using ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo A bs LOS KLO A1 ALO m1 iL blks HINV Hi Hl.
      ltac2:(PinC.pin_clear [@ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @lo; @A; @bs;
      @LOS; @KLO; @A1; @ALO; @m1; @iL; @blks; @HINV; @Hi; @Hl; @CKSH; @BUF; @RNG; @RISH]).
      intros k Hk. apply guard_bltu_neg; [lia| lia|].
      destruct HINV as (_ & ST & _). destruct ST as (L0 & _). pose proof KLO as K. unfold KHIGH in K. pose_sp_range sp. lia.
    Qed.
    Ltac d_setup :=
      pose proof HINV as (FRc & ST & MU & WM & MI & BY);
      pose proof BUF as (BY0 & BF & UNP & RB & RSH);
      pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
      assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia);
      pose proof (ctab_shrng RNG RISH) as RSHT; unfold ACRCTAB in RSHT;
      pose proof d_tl as TL; pose_zr_lits.
    Ltac d_close Y' :=
      apply evtF_done; unfold dword_post; exists Y'; do 4 eexists;
      split; [reflexivity|]; split; [assumption|].
    Lemma dword0 : forall (x6 x10 x13 x14 : word),
      evtF asegs RNG (dword_post 0x810c0
                        (Z.lxor (Z.lxor (x1 mod 2^32) (wdp bs (iL + 4))) (crc_word (Z.lxor (x0 mod 2^32) (wdp bs iL)))))
           (DST 0x80fc0 x6 x10 x13 x14 (Z_to_bv 64 x0)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x0 x1 x2 x3 x4 n1 blks x1r x5 x7 x8 x9 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 HINV Hi Hl Hal R0 R1.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
      @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x0; @x1; @x2; @x3; @x4; @n1;
      @blks; @x1r; @x5; @x7; @x8; @x9; @x19; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x30; @x31; @HINV; @Hi; @Hl;
      @Hal; @R0; @R1]).
      intros x6 x10 x13 x14. d_setup.
      set (w0 := wdp bs iL). set (w1 := wdp bs (iL + 4)).
      pose proof (wdp_range bs iL BF) as W0R. fold w0 in W0R. pose proof (sxz_range w0) as SW0.
      pose proof (wdp_range bs (iL + 4) BF) as W1R. fold w1 in W1R. pose proof (sxz_range w1) as SW1.
      pose proof (wdp_range64 bs iL BF) as W0R64. fold w0 in W0R64.
      pose proof (wdp_range64 bs (iL + 4) BF) as W1R64. fold w1 in W1R64.
      pose proof (d_rw 0 ltac:(lia)) as RW0. rewrite !Z.add_0_r in RW0. fold w0 in RW0.
      pose proof (d_rw 4 ltac:(lia)) as RW1. fold w1 in RW1.
      pose proof (d_wk 0 ltac:(lia)) as WK0. rewrite !Z.add_0_r in WK0.
      pose proof (d_wk 4 ltac:(lia)) as WK. pose proof (d_ar 4 ltac:(lia)) as AR.
      pose proof (d_ar 0 ltac:(lia)) as AR0. rewrite Z.add_0_r in AR0.
      pose proof (d_guard 5 ltac:(lia)) as G5. pose proof (d_guard 9 ltac:(lia)) as G9. pose proof (d_guard 13 ltac:(lia)) as G13.
      pose proof (d_guard 17 ltac:(lia)) as G17. pose proof (d_guard 21 ltac:(lia)) as G21.
      zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G5).
      zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G9).
      zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G13).
      zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G17).
      zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G21).
      clear G5 G9 G13 G17 G21.
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + iL) 4 UNP MU WA ALO KLO
                  (proj1 WK0) (proj1 (proj2 WK0)) (proj1 (proj2 (proj2 WK0))) (proj2 (proj2 (proj2 WK0)))) as (b & RD & CK & SR).
      zstep. zstep. zstep. rewrite sxb_sval. zstep. ck_fast 13 0x80ff8 CK. clear RD CK SR.
      zstep. rewrite (sx32_sxz w0 W0R64).
      zstep.
      rewrite <- (dY0_unfold w0 x0).
      pose proof (dY0_range w0 x0 R0) as RY00. pose proof (dY0_mod32 w0 x0 W0R) as MY00.
      remember (dY0 w0 x0) as Y00 eqn:EY; clear EY.
      round1 15 0x8101c Y01 MU WA MI TL.
      round1 15 0x81044 Y02 MU WA MI TL.
      round1 15 0x8106c Y03 MU WA MI TL.
      roundN 15 0x81094 (A + iL + 4) w1 6 0x810ac Y10 UNP MU WA MI TL WK W1R64.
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
      round1 15 OK1 Ya MU WA MI TL;
      round1 15 OK2 Yb MU WA MI TL;
      round1 15 OK3 Yc MU WA MI TL;
      roundN 15 OK4 (A + iL + off) w 6 OK5 Yd UNP MU WA MI TL WK WR64;
      d_close Yd;
      repeat match goal with M : ?y mod 2^32 = _ |- context [?y mod 2^32] => rewrite M end;
      reflexivity.
    Lemma dword1 : forall (Y : Z) (x6 x10 x14 x15 : word), 0 <= Y < 2^64 ->
      evtF asegs RNG (dword_post 0x81180
                        (Z.lxor (Z.lxor (x2 mod 2^32) (wdp bs (iL + 8))) (crc_word (Y mod 2^32))))
           (DST 0x810c0 x6 x10 (Z_to_bv 64 Y) x14 x15).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x1 x2 x3 x4 n1 blks x1r x5 x7 x8 x9 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 HINV Hi Hl Hal R2.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
      @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x1; @x2; @x3; @x4; @n1; @blks;
      @x1r; @x5; @x7; @x8; @x9; @x19; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x30; @x31; @HINV; @Hi; @Hl; @Hal;
      @R2]).
      intros Y x6 x10 x14 x15 RY. d_setup.
      dword_tac 8 0x810dc 0x81104 0x8112c 0x81154 0x8116c BF UNP MU WA MI TL.
    Qed.
    Lemma dword2 : forall (Y : Z) (x6 x10 x14 x15 : word), 0 <= Y < 2^64 ->
      evtF asegs RNG (dword_post 0x81240
                        (Z.lxor (Z.lxor (x3 mod 2^32) (wdp bs (iL + 12))) (crc_word (Y mod 2^32))))
           (DST 0x81180 x6 x10 (Z_to_bv 64 Y) x14 x15).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x1 x2 x3 x4 n1 blks x1r x5 x7 x8 x9 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 HINV Hi Hl Hal R3.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
      @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x1; @x2; @x3; @x4; @n1; @blks;
      @x1r; @x5; @x7; @x8; @x9; @x19; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x30; @x31; @HINV; @Hi; @Hl; @Hal;
      @R3]).
      intros Y x6 x10 x14 x15 RY. d_setup.
      dword_tac 12 0x8119c 0x811c4 0x811ec 0x81214 0x8122c BF UNP MU WA MI TL.
    Qed.
    Lemma dword3 : forall (Y : Z) (x6 x10 x14 x15 : word), 0 <= Y < 2^64 ->
      evtF asegs RNG (dword_post 0x81300
                        (Z.lxor (Z.lxor (x4 mod 2^32) (wdp bs (iL + 16))) (crc_word (Y mod 2^32))))
           (DST 0x81240 x6 x10 (Z_to_bv 64 Y) x14 x15).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH m1
      iL x1 x2 x3 x4 n1 blks x1r x5 x7 x8 x9 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 HINV Hi Hl Hal R4.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
      @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @m1; @iL; @x1; @x2; @x3; @x4; @n1; @blks;
      @x1r; @x5; @x7; @x8; @x9; @x19; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x30; @x31; @HINV; @Hi; @Hl; @Hal;
      @R4]).
      intros Y x6 x10 x14 x15 RY. d_setup.
      dword_tac 16 0x8125c 0x81284 0x812ac 0x812d4 0x812ec BF UNP MU WA MI TL.
    Qed.
    Lemma dword4 : forall (Y res : Z) (x6 x10 x14 x15 : word), 0 <= Y < 2^64 ->
      n1 - 20 * blks = LEN - (iL + 20) ->
      res = Z.lxor (crc_bytes (crc_word (Y mod 2^32)) (skipn (Z.to_nat (iL + 20)) bs)) M32 ->
      evtF asegs RNG (POST res) (DST 0x81300 x6 x10 (Z_to_bv 64 Y) x14 x15).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 RI RISH RSTK
      TAIL m1 iL x1 x2 x3 x4 n1 blks x1r x5 x7 x8 x9 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 HINV Hi Hl Rb.
      ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
      @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @RI; @RISH; @RSTK; @TAIL; @m1; @iL; @x1; @x2; @x3; @x4; @n1;
      @blks; @x1r; @x5; @x7; @x8; @x9; @x19; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x30; @x31; @HINV; @Hi; @Hl; @Rb;
      @ALO]).
      intros Y res x6 x10 x14 x15 RY Hn HR. d_setup. destruct FRc as [junk32 FR].
      round1 15 0x8131c Y1 MU WA MI TL.
      round1 15 0x81344 Y2 MU WA MI TL.
      round1 15 0x8136c Y3 MU WA MI TL.
      zstep; zstep; zstep. ctabY_site MU WA MI TL. tabY_ck 15 0x81394.
      zstep. zstep.
      lazymatch goal with |- context [zx32 (Z_to_bv 64 (ctab ?ix))] => rewrite (zx32_lit (ctab ix) (ctab_range ix)) end.
      zstep. rewrite srliw8_form.
      zstep. zstep. zstep. zstep. zstep.
      setreg 12 (Z_to_bv 64 (LEN - (iL + 20))) ltac:(apply (d_len n1 blks _ Hn)).
      setreg 11 (Z_to_bv 64 (A + (iL + 20))) ltac:(f_equal; apply Z.add_assoc).
      lazymatch goal with |- context [Z.lxor (ctab ?ix) ((?y mod 4294967296) ≫ 8)] =>
        subst ix; rewrite <- (dYfB_unfold y) end.
      eapply (TAIL m1 (iL + 20) (dYfB Y3) res); [exact (crcz_invl_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HINV)| lia | | ].
      - rewrite dYfB_eq1. apply crc_word1_range32. apply Z.mod_pos_bound. lia.
      - rewrite HR, dYfB_eq1. unfold crc_word. rewrite MY3, MY2, MY1. reflexivity.
    Qed.
    Lemma crcz_last_body : forall (res : Z) (x6 x10 x13 x14 : word),
      n1 - 20 * blks = LEN - (iL + 20) ->
      res = Z.lxor (crc_bytes (braid_last [x0 mod 2^32; x1 mod 2^32; x2 mod 2^32; x3 mod 2^32; x4 mod 2^32]
                                          (firstn 20 (skipn (Z.to_nat iL) bs)))
                              (skipn (Z.to_nat (iL + 20)) bs)) M32 ->
      evtF asegs RNG (POST res) (DST 0x80fc0 x6 x10 x13 x14 (Z_to_bv 64 x0)).
    Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH
      RSTK TAIL m1 iL x0 x1 x2 x3 x4 n1 blks x1r x5 x7 x8 x9 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31 HINV Hi Hl Hal R0
      R1 R2 R3 R4 Rb. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9;
      @s10; @s11; @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @TAIL; @m1; @iL;
      @x0; @x1; @x2; @x3; @x4; @n1; @blks; @x1r; @x5; @x7; @x8; @x9; @x19; @x22; @x23; @x24; @x25; @x26; @x27; @x28;
      @x30; @x31; @HINV; @Hi; @Hl; @Hal; @R0; @R1; @R2; @R3; @R4; @Rb]).
      intros res x6 x10 x13 x14 Hn HR.
      rewrite (braid_last_5 _ _ _ _ _ _ _ _ _ _ _ (block20_words bs iL Hi Hl)) in HR.
      eapply evtF_cut; [apply dword0|]. cbv beta. intros ms' (Y1 & y6 & y10 & y14 & y15 & -> & RY1 & MY1).
      eapply evtF_cut; [apply (dword1 Y1); exact RY1|]. cbv beta. intros ms' (Y2 & z6 & z10 & z14 & z15 & -> & RY2 & MY2).
      eapply evtF_cut; [apply (dword2 Y2); exact RY2|]. cbv beta. intros ms' (Y3 & u6 & u10 & u14 & u15 & -> & RY3 & MY3).
      eapply evtF_cut; [apply (dword3 Y3); exact RY3|]. cbv beta. intros ms' (Y4 & v6 & v10 & v14 & v15 & -> & RY4 & MY4).
      apply (dword4 Y4 res); [exact RY4| exact Hn|].
      rewrite HR, MY4, MY3, MY2, MY1. reflexivity.
    Qed.
  End D.
  Lemma crcz_last : crcz_last_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs.
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK
    TAIL. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
    @F; @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK; @TAIL; @m1; @iL; @x0; @x1; @x2;
    @x3; @x4; @n1; @blks; @x1r; @x5; @x7; @x8; @x9; @x19; @x22; @x23; @x24; @x25; @x26; @x27; @x28; @x30; @x31; @HINV;
    @Hi; @Hl; @Hal; @R0; @R1; @R2; @R3; @R4; @Rn; @Rb]).
    unfold crcz_last_stmt.
    intros m1 iL x0 x1 x2 x3 x4 n1 blks res x1r x5 x6 x7 x8 x9 x10 x13 x14 x19 x22 x23 x24 x25 x26 x27 x28 x30 x31
           HINV Hi Hl Hal R0 R1 R2 R3 R4 Rn Rb Hn HR.
    eapply crcz_last_body with (blks := blks); eassumption.
  Qed.
End P.
End CrcB_zlast.
Module CrcB_ztail.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue C8.CrcB_zkit.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
          F (Z_to_bv 64 0x817a8) fc None m1 (seg_rom asegs)).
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
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 -> 0 <= c < 2^32 -> res = Z.lxor c M32 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (Z_to_bv 64 c) x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 0x8179c) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS RSTK. ltac2:(PinC.pin_clear
    [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @A; @bs;
    @LOS; @RSTK]).
    intros m1 c res x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           HINV Hc HR.
    zstep. zstep. zstep.
    setreg 10 (Z_to_bv 64 res) ltac:(rewrite HR; reflexivity).
    apply crcz_ret. exact HINV.
  Qed.
  Lemma crcz_bytes_loop : forall (k : nat) (m1 : amem) (i c res : Z)
      (x1 x5 x6 x7 x8 x9 x13 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 -> Z.of_nat (S k) = LEN - i -> 0 <= i -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat i) bs)) M32 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (A + i)) (Z_to_bv 64 (LEN - i)) x13 (Z_to_bv 64 (-1))
               (Z_to_bv 64 c) x16 (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table) x19 x20 x21 x22 x23
                 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 0x81724) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    induction k as [|k IH];
      intros m1 i c res x1 x5 x6 x7 x8 x9 x13 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 HINV Hk Hi Hc HR;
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
      zstep; (apply evtF_if_false; [apply guard_beq_m1; lia|]);
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + i) 1 UNP MU WA
                  ltac:(lia) KLO ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
      zstep; zstep; zstep; rewrite sxb_sval; zstep;
      ck_branch 16 0x81738 CK;
      pose proof (ck_buf_read m1 A bs i _ BY ltac:(lia) eq_refl) as RDB;
      zstep; cbv beta; rewrite (bz_val bs i BF);
      zstep; zstep; zstep; zstep;
      setreg 13 (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * idx))
        ltac:(f_equal; subst idx; rewrite <- crc_idx_form by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2^2) with 4; lia);
      destruct (tab_check_mu _ lo m m1 Symbols.AsanUbsan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA
                  ltac:(lia) KLO ltac:(reflexivity) Hidx) as (b2 & RD2 & CK2 & SR2);
      pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT;
      zstep; zstep; zstep; rewrite sxb_sval; zstep;
      ck_branch 6 0x8175c CK2;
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
      (x1 x5 x6 x7 x8 x9 x10 x13 x14 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 -> 0 <= i <= LEN -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat i) bs)) M32 ->
    evtF asegs RNG (POST res)
      (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (LEN - i)) x13 x14
               (Z_to_bv 64 c) x16 (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table) x19 x20 x21 x22 x23
                 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 0x81718) fc None m1 (seg_rom asegs)).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    intros m1 i c res x1 x5 x6 x7 x8 x9 x10 x13 x14 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 HINV Hi Hc HR.
    pose proof HINV as (FRc & ST & MU & WM & MI & BY). pose proof BUF as (BY0 & BF & UNP & RB & RSH).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    zstep. if_cases K; zify_cond K.
    - rewrite ?Z.mod_small in K by lia.
      eapply crcz_epi; [exact HINV| exact Hc|].
      rewrite HR. replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; lia). reflexivity.
    - rewrite ?Z.mod_small in K by lia. zstep. zstep.
      eapply (crcz_bytes_loop (Z.to_nat (LEN - i - 1))); [exact HINV| lia | lia | exact Hc | exact HR].
  Qed.
End P.
End CrcB_ztail.
Module CrcB_zloop8.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue C8.CrcB_zkit C8.CrcB_ztail.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Lemma crc_fold : forall c b ix, ix = Z.land (Z.lxor b c) 255 -> Z.lxor (c ≫ 8) (ctab ix) = crc_byte c b.
Proof. intros c b ix ->. reflexivity. Qed.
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
  Definition crc8 (c i : Z) : Z :=
    crc_byte (crc_byte (crc_byte (crc_byte (crc_byte (crc_byte (crc_byte (crc_byte c (bz bs i)) (bz bs (i + 1))) (bz bs (i + 2)))
      (bz bs (i + 3))) (bz bs (i + 4))) (bz bs (i + 5))) (bz bs (i + 6))) (bz bs (i + 7)).
  Lemma crc8_skipn : forall c i, 0 <= i -> i + 8 <= LEN ->
    crc_bytes c (skipn (Z.to_nat i) bs) = crc_bytes (crc8 c i) (skipn (Z.to_nat (i + 8)) bs).
  Proof using bs. ltac2:(PinC.pin_clear [@bs; @lo; @m; @CKSH; @KLO; @A]).
    intros c i Hi Hl. unfold crc8.
    rewrite (bz_skipn bs i), crc_bytes_cons by lia.
    rewrite (bz_skipn bs (i + 1)), crc_bytes_cons by lia. replace (i + 1 + 1) with (i + 2) by lia.
    rewrite (bz_skipn bs (i + 2)), crc_bytes_cons by lia. replace (i + 2 + 1) with (i + 3) by lia.
    rewrite (bz_skipn bs (i + 3)), crc_bytes_cons by lia. replace (i + 3 + 1) with (i + 4) by lia.
    rewrite (bz_skipn bs (i + 4)), crc_bytes_cons by lia. replace (i + 4 + 1) with (i + 5) by lia.
    rewrite (bz_skipn bs (i + 5)), crc_bytes_cons by lia. replace (i + 5 + 1) with (i + 6) by lia.
    rewrite (bz_skipn bs (i + 6)), crc_bytes_cons by lia. replace (i + 6 + 1) with (i + 7) by lia.
    rewrite (bz_skipn bs (i + 7)), crc_bytes_cons by lia. replace (i + 7 + 1) with (i + 8) by lia.
    reflexivity.
  Qed.
  Ltac tab_site r MU WA MI :=
    let w := getreg r in
    lazymatch w with
    | Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + Z.lxor ?bexp (Z.land ?cexp 255) ≪ 2) =>
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        let idx := fresh "idx" in let Hidx := fresh "Hidx" in let CR := fresh "CR" in
        set (idx := Z.land (Z.lxor bexp cexp) 255);
        pose proof (land255_range (Z.lxor bexp cexp)) as Hidx; fold idx in Hidx;
        pose proof (ctab_range idx) as CR;
        setreg r (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * idx))
          ltac:(f_equal; subst idx; rewrite <- crc_idx_form by lia; rewrite Z.shiftl_mul_pow2 by lia; change (2^2) with 4; lia);
        let b2 := fresh "b" in let RD2 := fresh "RD" in let CK2 := fresh "CK" in let SR2 := fresh "SR" in let RDT := fresh "RDT" in
        destruct (tab_check_mu _ lo m m1 Symbols.AsanUbsan.s_crc_table 256 idx (ctab_unpoisoned m CKSH) MU WA
                    ltac:(lia) KLO ltac:(reflexivity) Hidx) as (b2 & RD2 & CK2 & SR2);
        pose proof (ctab_read m1 idx (Z_to_bv 64 (Symbols.AsanUbsan.s_crc_table + 4 * idx)) MI Hidx eq_refl) as RDT
      end
    | _ => fail "tab_site: register" r "holds" w
    end.
  Ltac fold_crc :=
    lazymatch goal with
    | |- context [Z.lxor (?c ≫ 8) (ctab ?ix)] =>
        let body := eval unfold ix in ix in
        lazymatch body with
        | Z.land (Z.lxor ?b c) 255 =>
            rewrite (crc_fold c b ix eq_refl);
            let R := fresh "CBR" in assert (R : 0 <= crc_byte c b < 2^32) by (apply crc_byte_range; lia)
        end
    end.
  Ltac byte_site_gen a T OK UNP MU WA PRE :=
    let b := fresh "b" in let RD := fresh "RD" in let CK := fresh "CK" in let SR := fresh "SR" in
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) a 1 UNP MU WA
                  ltac:(lia) KLO ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR)
    end;
    PRE; zstep; zstep; zstep; rewrite sxb_sval;
    zstep; rewrite zx32_lit by lia;
    zstep; ck_fast T OK CK; clear RD CK SR.
  Ltac byte_site a T OK UNP MU WA := byte_site_gen a T OK UNP MU WA ltac:(zstep).
  Ltac byte_site0 a T OK UNP MU WA := byte_site_gen a T OK UNP MU WA ltac:(idtac).
  Ltac tab_ck T OK :=
    zstep; zstep; zstep; rewrite sxb_sval; zstep;
    lazymatch goal with CK : sval _ = 0 \/ _ |- _ => ck_fast T OK CK; clear CK end.
  Ltac byte_blk i k ADR :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      lazymatch goal with BY : bytes_at asegs m1 A (zb bs), BF : Forall _ bs |- _ =>
        let RDB := fresh "RDB" in
        pose proof (ck_buf_read m1 A bs (i + k) (Z_to_bv 64 ADR) BY ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDB;
        zstep; cbv beta; rewrite (bz_val bs (i + k) BF)
      end
    end;
    zstep; zstep; fold_crc; zstep; zstep; zstep; zstep.
  Notation L8 pc x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 m1 t3v a1v a2v a6v cv :=
    (MS (mkR x1 (Z_to_bv 64 (SP + -144)) gp tp x5 (Z_to_bv 64 (-1)) (Z_to_bv 64 (-2)) x8 x9
             x10 (Z_to_bv 64 a1v) (Z_to_bv 64 a2v) x13 x14
             (Z_to_bv 64 cv) (Z_to_bv 64 a6v) (Z_to_bv 64 2147450880) (Z_to_bv 64 Symbols.AsanUbsan.s_crc_table) x19 x20
               x21 x22 x23 x24 x25 x26 x27
             (Z_to_bv 64 t3v) (Z_to_bv 64 7) x30 x31)
        F (Z_to_bv 64 pc) fc None m1 (seg_rom asegs)).
  Definition loop8_post (m1 : amem) (i0 j c : Z)
      (x1 x5 x9 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : machine_state -> Prop :=
    fun ms' => exists (x8 x10 x13 x14 x30 x31 : word),
      ms' = L8 0x8162c x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 m1
               (2147450880 + Z.shiftr (A + i0) 3 + (j + 1)) (A + i0) (LEN - (i0 + 8 * (j + 1))) (8 * (j + 1)) (crc8 c (i0 + 8 * j)).
  Lemma crcz_loop8_body : forall (m1 : amem) (i0 j c : Z)
      (x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 : word),
    INV m1 -> 0 <= i0 -> 0 <= j -> i0 + 8 * j + 8 <= LEN -> 0 <= c < 2^32 ->
    evtF asegs RNG (loop8_post m1 i0 j c x1 x5 x9 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (L8 0x813d4 x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 m1
          (2147450880 + Z.shiftr (A + i0) 3 + j) (A + i0) (LEN - (i0 + 8 * j)) (8 * j) c).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH]).
    intros m1 i0 j c x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 HINV Hi0 Hj Hk Hc.
    pose proof HINV as (FRc & ST & MU & WM & MI & BY).
    pose proof BUF as (BY0 & BF & UNP & RB & RSH).
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (WA : wabove [(SP - 144, SP)] lo) by (cbn; lia).
    pose proof (ctab_shrng RNG RISH) as RSHT. unfold ACRCTAB in RSHT.
    unfold loop8_post, crc8. set (i := i0 + 8 * j) in *.
    assert (G0 : bv_eqb (Z_to_bv 64 (A + i)) (Z_to_bv 64 (-1)) = false) by (apply guard_beq_m1; lia).
    assert (G1 : bv_eqb (Z_to_bv 64 (A + i + 1)) (Z_to_bv 64 (-1)) = false) by (apply guard_beq_m1; lia).
    assert (G2 : bv_eqb (Z_to_bv 64 (A + i + 2)) (Z_to_bv 64 (-1)) = false) by (apply guard_beq_m1; lia).
    assert (G3 : bv_eqb (Z_to_bv 64 (A + i + 3)) (Z_to_bv 64 (-1)) = false) by (apply guard_beq_m1; lia).
    assert (G4 : bv_eqb (Z_to_bv 64 (A + i + 4)) (Z_to_bv 64 (-1)) = false) by (apply guard_beq_m1; lia).
    assert (G5 : bv_eqb (Z_to_bv 64 (A + i + 5)) (Z_to_bv 64 (-1)) = false) by (apply guard_beq_m1; lia).
    assert (G6 : bv_eqb (Z_to_bv 64 (A + i + 5)) (Z_to_bv 64 (-2)) = false) by (apply guard_beq_m2; lia).
    assert (G7 : bv_eqb (Z_to_bv 64 (A + i + 7)) (Z_to_bv 64 (-1)) = false) by (apply guard_beq_m1; lia).
    pose proof (bz_range bs i BF) as BR0. pose proof (bz_range bs (i + 1) BF) as BR1.
    pose proof (bz_range bs (i + 2) BF) as BR2. pose proof (bz_range bs (i + 3) BF) as BR3.
    pose proof (bz_range bs (i + 4) BF) as BR4. pose proof (bz_range bs (i + 5) BF) as BR5.
    pose proof (bz_range bs (i + 6) BF) as BR6. pose proof (bz_range bs (i + 7) BF) as BR7.
    zstep.
    setreg 10 (Z_to_bv 64 (A + i)) ltac:(f_equal; subst i; lia).
    zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G0).
    zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G1).
    zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G2).
    zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G3).
    zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G4).
    zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G5).
    zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G6).
    zstep. zstep. apply (evtF_if_false _ _ _ _ _ _ _ _ _ _ _ G7).
    clear G0 G1 G2 G3 G4 G5 G6 G7.
    destruct (unpoisoned_check_mu _ lo m m1 A (A + LEN) (A + i) 1 UNP MU WA
                ltac:(lia) KLO ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b0 & RD0 & CK0 & SR0).
    replace (Z.shiftr (A + i) 3 + 2147450880) with (2147450880 + Z.shiftr (A + i0) 3 + j) in RD0
      by (subst i; replace (A + (i0 + 8 * j)) with (A + i0 + 8 * j) by lia; rewrite shiftr3_off by lia; lia).
    zstep. rewrite sxb_sval. zstep.
    ck_fast 31 0x81418 CK0. clear RD0 CK0 SR0.
    pose proof (ck_buf_read m1 A bs i (Z_to_bv 64 (A + i + 7 + -7)) BY ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RDB0.
    zstep. cbv beta. rewrite (bz_val bs i BF).
    zstep. zstep. zstep. zstep.
    tab_site 14 MU WA MI.
    tab_ck 8 0x8143c.
    byte_site0 (A + i + 1) 8 0x81450 UNP MU WA.
    byte_blk i 1 (A + i + 7 + -6). tab_site 13 MU WA MI. tab_ck 31 0x8147c. byte_site (A + i + 2) 8 0x81494 UNP MU WA.
    byte_blk i 2 (A + i + 7 + -5). tab_site 13 MU WA MI. tab_ck 31 0x814c0. byte_site (A + i + 3) 8 0x814d8 UNP MU WA.
    byte_blk i 3 (A + i + 7 + -4). tab_site 13 MU WA MI. tab_ck 31 0x81504. byte_site (A + i + 4) 8 0x8151c UNP MU WA.
    byte_blk i 4 (A + i + 7 + -3). tab_site 13 MU WA MI. tab_ck 31 0x81548. byte_site (A + i + 5) 8 0x81560 UNP MU WA.
    byte_blk i 5 (A + i + 7 + -2). tab_site 13 MU WA MI. tab_ck 31 0x8158c. byte_site (A + i + 6) 8 0x815a4 UNP MU WA.
    byte_blk i 6 (A + i + 7 + -1). tab_site 13 MU WA MI. tab_ck 31 0x815d0. byte_site (A + i + 7) 31 0x815e8 UNP MU WA.
    byte_blk i 7 (A + i + 7). tab_site 10 MU WA MI. tab_ck 15 0x81614.
    zstep. rewrite zx32_lit by lia.
    zstep. zstep. zstep. zstep. fold_crc. zstep.
    setreg 28 (Z_to_bv 64 (2147450880 + Z.shiftr (A + i0) 3 + (j + 1))) ltac:(f_equal; lia).
    setreg 12 (Z_to_bv 64 (LEN - (i0 + 8 * (j + 1)))) ltac:(f_equal; subst i; lia).
    setreg 16 (Z_to_bv 64 (8 * (j + 1))) ltac:(f_equal; lia).
    apply evtF_done. do 6 eexists. reflexivity.
  Qed.
  Lemma crcz_loop8 : forall (k : nat) (m1 : amem) (i0 j c res : Z)
      (x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 : word),
    INV m1 -> 0 <= i0 -> 0 <= j -> 8 * Z.of_nat (S k) <= LEN - (i0 + 8 * j) < 8 * Z.of_nat (S k) + 8 -> 0 <= c < 2^32 ->
    res = Z.lxor (crc_bytes c (skipn (Z.to_nat (i0 + 8 * j)) bs)) M32 ->
    evtF asegs RNG (POST res)
      (L8 0x813d4 x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 m1
          (2147450880 + Z.shiftr (A + i0) 3 + j) (A + i0) (LEN - (i0 + 8 * j)) (8 * j) c).
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    induction k as [|k IH];
      intros m1 i0 j c res x1 x5 x8 x9 x10 x13 x14 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 HINV Hi0 Hj Hk Hc HR;
      pose proof KLO as KLO'; unfold KHIGH in KLO'; pose_sp_range sp;
      pose proof HINV as (FRc & ST & MU & WM & MI & BY);
      assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
      rewrite (crc8_skipn c (i0 + 8 * j)) in HR by lia;
      assert (C8R : 0 <= crc8 c (i0 + 8 * j) < 2^32) by (unfold crc8; repeat apply crc_byte_range; exact Hc);
      (eapply evtF_cut; [eapply (crcz_loop8_body m1 i0 j c); first [exact HINV | lia]|]);
      cbv beta; intros ms' (y8 & y10 & y13 & y14 & y30 & y31 & ->);
      zstep; if_cases K; zify_cond K.
    - exfalso. lia.
    -
      zstep. zstep.
      setreg 11 (Z_to_bv 64 (A + (i0 + 8 * (j + 1)))) ltac:(f_equal; lia).
      eapply crcz_bytes with (i := i0 + 8 * (j + 1)) (c := crc8 c (i0 + 8 * j)); try eassumption; try lia.
      rewrite HR. replace (i0 + 8 * j + 8) with (i0 + 8 * (j + 1)) by lia. reflexivity.
    - eapply (IH m1 i0 (j + 1) (crc8 c (i0 + 8 * j))); [exact HINV| lia | lia | lia | exact C8R|].
      rewrite HR. replace (i0 + 8 * j + 8) with (i0 + 8 * (j + 1)) by lia. reflexivity.
    - exfalso. lia.
  Qed.
  Lemma crcz_tail : crcz_tail_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs.
  Proof using RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo A bs LOS KLO CKSH BUF A1 ALO RI RISH RSTK.
    ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F;
    @fc; @m; @lo; @A; @bs; @LOS; @KLO; @CKSH; @BUF; @A1; @ALO; @RI; @RISH; @RSTK]).
    unfold crcz_tail_stmt.
    intros m1 i c res x1 x5 x6 x7 x8 x9 x10 x13 x14 x16 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 HINV Hi Hc HR.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    pose proof HINV as (FRc & ST & MU & WM & MI & BY).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. zstep. if_cases K; zify_cond K.
    - eapply crcz_bytes with (i := i) (c := c); try eassumption.
    - zstep. zstep. zstep. zstep. zstep. zstep.
      setreg 28 (Z_to_bv 64 (2147450880 + Z.shiftr (A + i) 3 + 0)) ltac:(f_equal; lia).
      setreg 12 (Z_to_bv 64 (LEN - (i + 8 * 0))) ltac:(f_equal; lia).
      setreg 16 (Z_to_bv 64 (8 * 0)) ltac:(reflexivity).
      eapply (crcz_loop8 (Z.to_nat ((LEN - i) / 8 - 1)) m1 i 0 c); try eassumption; try lia.
      rewrite HR. replace (i + 8 * 0) with i by lia. reflexivity.
  Qed.
End P.
End CrcB_zloop8.
Module CrcB_z.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkWalk.
Import C78.CrcAGlue C78.CrcAMirror.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8_3.CrcBGlue C8_3.CrcBMirror C8.CrcB_zkit C8.CrcB_ztail C8.CrcB_zloop8 C8.CrcB_zlast
  C8.CrcB_zentry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Theorem crc32_z_proofA : crc32_z_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         Fr fc m lo c A bs MI ST LOS KLO GOT SHB CKSH E0 Hc E1 A1 ALO E2 BUF RI RISH RSTK.
  subst a0 a1 a2. unfold CK_CRC32Z_STACK in *. unfold ACK_CRC32Z.
  assert (TAIL : crcz_tail_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Fr fc m lo A bs)
    by (eapply crcz_tail; eassumption).
  assert (LAST : crcz_last_stmt RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Fr fc m lo A bs)
    by (eapply crcz_last; eassumption).
  eapply crcz_main; eassumption.
Qed.
Theorem crc32_z_null_proofA : crc32_z_null_stmtA.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         Fr fc m lo MI ST LOS KLO E1 RSTK.
  subst a1. unfold CK_CRC32Z_STACK in *. unfold ACK_CRC32Z.
  pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 144%nat ST.
  do 14 zstep.
  zstep. if_cases K0; zify_cond K0. 2:{ exfalso. apply K0. reflexivity. }
  zstep. zstep.
  do 15 zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Cells Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P7.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_AsanUbsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
(** From the walk of zshared/P7.v, with crc32's code in the ASan+UBSan build (a jump to crc32_z) checked by
    computation *)
Theorem crc32_proofA : crc32_stmtA.
Proof.
  assert (C : code_ok asegs Symbols.AsanUbsan.s_crc32 (P7.zext_jump_items Symbols.AsanUbsan.s_crc32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (P7.crc32_w asegs Rec_AsanUbsan.rec C crc32_z_proofA).
Qed.
Theorem crc32_null_proofA : crc32_null_stmtA.
Proof.
  assert (C : code_ok asegs Symbols.AsanUbsan.s_crc32 (P7.zext_jump_items Symbols.AsanUbsan.s_crc32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (P7.crc32_null_w asegs Rec_AsanUbsan.rec C crc32_z_null_proofA).
Qed.
End CrcB_z.
Module FuzzB_a.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import C78.FuzzAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_closed.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Definition fz_FRAME (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists junk,
  rw_cells asegs m1 (bv_unsigned sp + -112)
    [CB 8 junk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition fz_FRAME1 (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop :=
  rw_cells asegs m1 (bv_unsigned sp + -112)
    [C8 (Z_to_bv 64 1); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma fz_FRAME1_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1,
  fz_FRAME1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 -> fz_FRAME sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 F. exists (cells_bytes [C8 (Z_to_bv 64 1)]).
  exact (rw_cells_merge asegs m1 _ [] [C8 (Z_to_bv 64 1)] _ F).
Qed.
Definition fz_INVG (FRAME : amem -> Prop) (sp : word) (m : amem) (lo D : Z) (bs : list Z) (m1 : amem) : Prop :=
  FRAME m1 /\ stk asegs m1 lo (bv_unsigned sp + -112)
  /\ munch [(bv_unsigned sp - 288, bv_unsigned sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
  /\ bytes_at asegs m1 D (zb bs) /\ rt_got m1 /\ rt_shbase m1.
Definition fz_INV (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) := fz_INVG (fz_FRAME sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp.
Definition fz_INV1 (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) := fz_INVG (fz_FRAME1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp.
Lemma fz_INV1_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs m1,
  fz_INV1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs m1 -> fz_INV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs m1.
Proof. intros until m1. intros (F & R). split; [apply fz_FRAME1_0; exact F| exact R]. Qed.
Lemma fz_W_above : forall sp : word, wabove [(bv_unsigned sp - 288, bv_unsigned sp)] (bv_unsigned sp - 288).
Proof. intros sp. cbn. split; [lia| exact I]. Qed.
Lemma CRC32Z_u : crc32_z_stmtA -> ltac:(let T := eval unfold crc32_z_stmtA, CK_CRC32Z_STACK in crc32_z_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma CRC32_u : crc32_stmtA -> ltac:(let T := eval unfold crc32_stmtA, CK_CRC32Z_STACK in crc32_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma CRC32N_u : crc32_null_stmtA -> ltac:(let T := eval unfold crc32_null_stmtA, CK_CRC32Z_STACK in crc32_null_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma COMB_u : crc32_combine_stmtA -> ltac:(let T := eval unfold crc32_combine_stmtA, CK_COMBINE_STACK in crc32_combine_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma GEN_u : crc32_combine_gen_stmtA -> ltac:(let T := eval unfold crc32_combine_gen_stmtA, CK_GEN_STACK in crc32_combine_gen_stmtA in exact T).
Proof. exact (fun H => H). Qed.
Lemma ADLZ_u : ltac:(let T := eval unfold adler32_z_stmtA, CK_ADLER32Z_STACK in adler32_z_stmtA in exact T).
Proof. exact adler32_z_A. Qed.
Lemma ADL_u : ltac:(let T := eval unfold adler32_stmtA, CK_ADLER32Z_STACK in adler32_stmtA in exact T).
Proof. exact adler32_A. Qed.
Lemma ADLN_u : ltac:(let T := eval unfold adler32_null_stmtA, CK_ADLER32Z_STACK in adler32_null_stmtA in exact T).
Proof. exact adler32_null_A. Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 288.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 288, SP)].
  Notation POST res := (ck_postA 288 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV := (fz_INV sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Lemma fz_cksh : forall m1, INV m1 -> ck_sh m1.
  Proof using All.
    intros m1 (_ & _ & MU & _). eapply (ck_sh_mu W (SP - 288)); [exact CKSH| exact MU| apply fz_W_above|]. unfold KHIGH in *. lia.
  Qed.
  Lemma fz_buf : forall m1 (off k : nat), INV m1 -> (off + k <= length bs)%nat ->
    ck_buf RNG m1 (D + Z.of_nat off) (firstn k (skipn off bs)).
  Proof using All.
    intros m1 off k (_ & _ & MU & _ & _ & BY & _) Hk.
    apply ck_buf_sub; [|exact Hk].
    split; [exact BY|]. split; [exact BF|]. rewrite NL. split; [|split; [exact RB| exact RS]].
    eapply (unpoisoned_mu W (SP - 288)); [exact UNP| exact MU| apply fz_W_above| lia| unfold KHIGH in *; lia].
  Qed.
  Lemma fz_bufZ : forall m1 off k, INV m1 -> 0 <= off -> 0 <= k -> off + k <= n ->
    ck_buf RNG m1 (D + off) (fz_chunk bs off k).
  Proof using All.
    intros m1 off k I1 H0 Hk H. unfold fz_chunk.
    replace (D + off) with (D + Z.of_nat (Z.to_nat off)) by lia. apply fz_buf; [exact I1| lia].
  Qed.
  Lemma fz_buf_whole : forall m1, INV m1 -> ck_buf RNG m1 D bs.
  Proof using All.
    intros m1 (_ & _ & MU & _ & _ & BY & _).
    split; [exact BY|]. split; [exact BF|]. rewrite NL. split; [|split; [exact RB| exact RS]].
    eapply (unpoisoned_mu W (SP - 288)); [exact UNP| exact MU| apply fz_W_above| lia| unfold KHIGH in *; lia].
  Qed.
  Lemma fz_epi : forall m1 (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    INV m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x80774) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros m1 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           ([junk FRM] & ST & MU & WM & MI & BY & GOT & SHB).
    pose proof KLO as KLO'. unfold KHIGH in KLO'.
    do 16 zstep.
    release_frame FRM ST (bv_unsigned sp).
    finish.
    all: try assumption.
  Qed.
End P.
End FuzzB_a.
Module FuzzB_b.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import C78.FuzzAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_closed C8.FuzzB_a.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 288.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis NR : 1 <= n <= 2^20.
  Notation SP := (bv_unsigned sp).
  Notation POST res := (ck_postA 288 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV1 := (fz_INV1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Notation TO0 I := (fz_INV1_0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs _ I).
  Notation CTXA L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK).
  Local Ltac fz_reinv I :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (I : INV1 mx) by (split; [eassumption|]; repeat (split; [assumption|]); assumption) end.
  Lemma fz_adler_tail : forall off m1 (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= off <= n -> n - off < 2^29 -> INV1 m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) (Z_to_bv 64 off)
               x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 n) x20 (Z_to_bv 64 (n - off)) x22 x23 x24 x25 (Z_to_bv 64 4294967295) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x80714) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros off m1 x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 OFF RL INV1.
    pose proof INV1 as (FRM & ST & MU & WM & MI & BY & GOT & SHB). unfold fz_FRAME1 in FRM.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    pose proof (fz_adler_range bs off) as AR0.
    pose proof (CTXA fz_bufZ m1 off (n - off) (TO0 INV1) ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    do 2 zstep.
    setreg 10 (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 2 zstep.
    call_sp (ADLZ_u RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (adler_spec 1 (fz_pre bs off)) (D + off) (fz_chunk bs off (n - off)));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1. fz_reinv INV2.
    rewrite (fz_adler_step bs off (n - off) BF ltac:(lia) ltac:(lia)).
    replace (off + (n - off)) with n by lia. rewrite (fz_pre_all bs n ltac:(lia)).
    pose proof (adler_spec_1_range bs) as ADR. set (AD := adler_spec 1 bs) in *.
    pose proof (CTXA fz_buf_whole _ (TO0 INV2)) as BUFW.
    do 7 zstep.
    call_sp (ADL_u RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 D n bs);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| reflexivity| lia| reflexivity| lia| lia
      | reflexivity | lia | rewrite Z.mod_small by lia; lia | exact BUFW
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV2 BUFW. fz_reinv INV3.
    rewrite (fz_adler_whole bs BF). fold AD.
    do 2 zstep. if_false.
    do 2 zstep.
    setreg 9 (Z_to_bv 64 AD) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 3 zstep.
    leafcall (adler32_combine_A RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AD AD n); [eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| exact RI| ].
    do 5 zstep.
    leafcall (adler32_combine_A RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AD AD n); [eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| exact RI| ].
    zstep. if_false.
    eapply (CTXA fz_epi). exact (TO0 INV3).
  Qed.
  Lemma fz_loop2 : forall (k : nat) off q bsz m1 (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x23 x24 x25 x28 x29 x30 x31 : word),
    Z.of_nat k >= n - off -> 1 <= bsz <= 255 -> 0 <= q -> off = bsz * q -> off + bsz <= n -> INV1 m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) x11
               x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 n) (Z_to_bv 64 bsz) (Z_to_bv 64 (n mod bsz)) (Z_to_bv 64 off) x23 x24 x25
               (Z_to_bv 64 4294967295) (Z_to_bv 64 (18446744073709551615 - D)) x28 x29 x30 x31)
          FR (Z_to_bv 64 0x806e0) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros off q bsz m1 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x23 x24 x25 x28 x29 x30 x31
                                   HK BZ Q0 OQ OB INV1; [lia|].
    pose proof INV1 as (FRM & ST & MU & WM & MI & BY & GOT & SHB). unfold fz_FRAME1 in FRM.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    assert (OFF0 : 0 <= off) by nia.
    pose proof (fz_adler_range bs off) as AR0.
    pose proof (CTXA fz_bufZ m1 off bsz (TO0 INV1) ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    do 2 zstep.
    setreg 11 (Z_to_bv 64 off) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
    do 2 zstep.
    setreg 10 (Z_to_bv 64 (adler_spec 1 (fz_pre bs off))) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 2 zstep.
    call_sp (ADLZ_u RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (adler_spec 1 (fz_pre bs off)) (D + off) (fz_chunk bs off bsz));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1. fz_reinv INV2.
    rewrite (fz_adler_step bs off bsz BF ltac:(lia) ltac:(lia)).
    do 2 zstep.
    setreg 11 (Z_to_bv 64 (bsz + (off + bsz))) ltac:(f_equal; symmetry; apply swrap32_small; lia).
    zstep.
    if_cases KL; zify_cond KL.
    -
      eapply (IH (off + bsz) (q + 1) bsz); [lia|lia|lia|lia|lia|exact INV2].
    -
      do 2 zstep.
      setreg 11 (Z_to_bv 64 (off + bsz)) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
      zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
      replace (n mod bsz) with (n - (off + bsz)) by (symmetry; apply (fz_tail_len n bsz (q + 1) (off + bsz)); lia).
      eapply fz_adler_tail; [lia|lia|exact INV2].
  Qed.
End P.
End FuzzB_b.
Module FuzzB_c.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import C78.FuzzAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.FuzzB_a C8.FuzzB_b.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Lemma remu_mach : forall a b, 0 <= a < 2^64 -> 0 < b < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a mod b).
Proof.
  intros a b Ha Hb. unfold mul_div.
  assert (EB : bv_unsigned (Z_to_bv 64 b) = b) by (apply unsigned_lit; lia).
  assert (EA : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; lia).
  rewrite EB. destruct (Z.eqb_spec b 0); [lia|].
  apply bv_eq. rewrite bv_modu_unsigned, EA, EB.
  rewrite unsigned_lit; [reflexivity|]. pose proof (Z.mod_pos_bound a b ltac:(lia)). lia.
Qed.
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 288.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis NR : 1 <= n <= 2^20.
  Hypothesis CRC32Z : crc32_z_stmtA.
  Hypothesis CRC32 : crc32_stmtA.
  Hypothesis CRC32N : crc32_null_stmtA.
  Hypothesis COMB : crc32_combine_stmtA.
  Hypothesis GEN : crc32_combine_gen_stmtA.
  Hypothesis OP : crc32_combine_op_stmtA.
  Notation SP := (bv_unsigned sp).
  Notation POST res := (ck_postA 288 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV1 := (fz_INV1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Notation TO0 I := (fz_INV1_0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs _ I).
  Notation CTXA L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK).
  Notation CTXB L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK NR).
  Local Ltac fz_reinv I :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (I : INV1 mx) by (split; [eassumption|]; repeat (split; [assumption|]); assumption) end.
  Lemma fz_mid : forall off q bsz m1 (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    1 <= bsz <= 255 -> 0 <= q -> off = bsz * q -> off <= n -> n < off + bsz -> INV1 m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) x10 (Z_to_bv 64 off)
               x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (crc32_spec 0 (fz_pre bs off))) (Z_to_bv 64 n) (Z_to_bv 64 bsz) x21 (Z_to_bv 64 0)
               x23 x24 x25 (Z_to_bv 64 4294967295) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x80600) fc None m1 (seg_rom asegs)).
  Proof using All.
    intros off q bsz m1 x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x21 x23 x24 x25 x27 x28 x29 x30 x31 BZ Q0 OQ OL OH INV1.
    pose proof INV1 as (FRM & ST & MU & WM & MI & BY & GOT & SHB). unfold fz_FRAME1 in FRM.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    assert (OFF0 : 0 <= off) by nia.
    pose proof (fz_crc_range bs off BF) as CR0.
    pose proof (CTXA fz_bufZ m1 off (n - off) (TO0 INV1) ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    pose proof (CTXA fz_cksh m1 (TO0 INV1)) as SH1.
    assert (TL : n mod bsz = n - off) by (apply (fz_tail_len n bsz q off); lia).
    zstep.
    setreg 27 (Z_to_bv 64 (18446744073709551615 - D)) ltac:(first [reflexivity | f_equal; symmetry; apply zb_lxor_ones; lia]).
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
    do 2 zstep.
    rewrite (remu_mach n bsz ltac:(lia) ltac:(lia)).
    do 3 zstep.
    call_sp (CRC32Z_u CRC32Z RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crc32_spec 0 (fz_pre bs off)) (D + off) (fz_chunk bs off (n - off)));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| exact SH1| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; rewrite fz_chunk_length by lia; exact TL | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1 SH1. fz_reinv INV2. pose proof (CTXA fz_cksh _ (TO0 INV2)) as SH2.
    rewrite (fz_crc_step (D + off) bs off (n - off) BF ltac:(lia) ltac:(lia)).
    replace (off + (n - off)) with n by lia. rewrite (fz_pre_all bs n ltac:(lia)).
    pose proof (crc32_spec_range 0 bs BF) as CRR. set (CRC := crc32_spec 0 bs) in *.
    pose proof (CTXA fz_buf_whole _ (TO0 INV2)) as BUFW.
    do 6 zstep.
    call_sp (CRC32_u CRC32 RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 D n bs);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| exact SH2| reflexivity| lia| reflexivity| lia| lia
      | reflexivity | lia | rewrite Z.mod_small by lia; lia | exact BUFW
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV2 BUFW SH2. fz_reinv INV3. pose proof (CTXA fz_cksh _ (TO0 INV3)) as SH3.
    rewrite (fz_crc_whole D bs BF). fold CRC.
    do 2 zstep. if_false.
    do 2 zstep.
    setreg 22 (Z_to_bv 64 CRC) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 4 zstep.
    call_sp (COMB_u COMB RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC n); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV3 SH3. fz_reinv INV4. pose proof (CTXA fz_cksh _ (TO0 INV4)) as SH4.
    do 5 zstep.
    call_sp (COMB_u COMB RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC n); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV4 SH4. fz_reinv INV5. pose proof (CTXA fz_cksh _ (TO0 INV5)) as SH5.
    zstep. if_false.
    do 2 zstep.
    call_sp (GEN_u GEN RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV5 SH5. fz_reinv INV6. pose proof (CTXA fz_cksh _ (TO0 INV6)) as SH6.
    pose proof (crc32_combine_gen_range n) as OPR. pose proof (crc32_combine_gen_nz n ltac:(lia)) as NZ2.
    set (OP2 := crc32_combine_gen n) in *. assert (EOP2 : OP2 = crc32_combine_gen n) by reflexivity. clearbody OP2.
    zstep.
    setreg 24 (Z_to_bv 64 OP2) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 4 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC OP2); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ2| ].
    do 5 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC OP2); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ2| ].
    zstep. if_false.
    do 4 zstep.
    call_sp (COMB_u COMB RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC n); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| eassumption| reflexivity| reflexivity| reflexivity| lia| lia| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV6 SH6. fz_reinv INV7.
    rewrite (harness_assert5 CRC CRC n eq_refl). rewrite <- EOP2.
    do 5 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CRC CRC OP2); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ2| ].
    zstep. if_false.
    zstep.
    if_cases KB; zify_cond KB.
    -
      do 2 zstep.
      pose proof (CTXB fz_loop2 (Z.to_nat n) 0 0 bsz) as HL. rewrite fz_pre_0, harness_adler_init in HL.
      eapply HL; [lia|lia|lia|lia|lia|exact INV7].
    -
      do 3 zstep.
      pose proof (CTXB fz_adler_tail 0) as HT. rewrite fz_pre_0, harness_adler_init, Z.sub_0_r in HT.
      replace (n mod bsz) with n by (symmetry; apply Z.mod_small; lia).
      eapply HT; [lia|lia|exact INV7].
  Qed.
End P.
End FuzzB_c.
Module FuzzB_d.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk CkHarness.
Import C78.FuzzAGlue.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import C8_3.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.FuzzB_a C8.FuzzB_b C8.FuzzB_c.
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
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Section P.
  Variables (RNG : footprint)
            (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (D n : Z) (bs : list Z).
  Hypothesis LOS : lo <= bv_unsigned sp - 288.
  Hypothesis KLO : KHIGH <= lo.
  Hypothesis D1 : 1 <= D.
  Hypothesis NL : Z.of_nat (length bs) = n.
  Hypothesis DLO : D + n <= lo.
  Hypothesis BF : Forall (fun b => 0 <= b < 256) bs.
  Hypothesis UNP : unpoisoned m D (D + n).
  Hypothesis RB : rng RNG D n.
  Hypothesis RS : shrng RNG D (D + n).
  Hypothesis CKSH : ck_sh m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RISH : rng_aimg_sh RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis NR : 1 <= n <= 2^20.
  Hypothesis CRC32Z : crc32_z_stmtA.
  Hypothesis CRC32 : crc32_stmtA.
  Hypothesis CRC32N : crc32_null_stmtA.
  Hypothesis COMB : crc32_combine_stmtA.
  Hypothesis GEN : crc32_combine_gen_stmtA.
  Hypothesis OP : crc32_combine_op_stmtA.
  Notation SP := (bv_unsigned sp).
  Notation W := [(SP - 288, SP)].
  Notation POST res := (ck_postA 288 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m).
  Notation INV1 := (fz_INV1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs).
  Notation TO0 I := (fz_INV1_0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m lo D bs _ I).
  Notation CTXA L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK).
  Notation CTXC L := (L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                        LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK NR CRC32Z CRC32 CRC32N COMB GEN OP).
  Local Ltac fz_reinv I :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (I : INV1 mx) by (split; [eassumption|]; repeat (split; [assumption|]); assumption) end.
  Lemma fz_loop1 : forall (k : nat) off q bsz m1 (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x25 x28 x29 x30 x31 : word),
    Z.of_nat k > n - off -> 1 <= bsz <= 255 -> 0 <= q -> off = bsz * q -> off <= n -> INV1 m1 ->
    evtF asegs RNG (POST 0)
      (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 D) x10 x11
               x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (crc32_spec 0 (fz_pre bs off))) (Z_to_bv 64 n) (Z_to_bv 64 bsz) x21 (Z_to_bv 64 0)
               x23 (Z_to_bv 64 (crc32_combine_gen bsz)) x25 (Z_to_bv 64 4294967295) (Z_to_bv 64 off) x28 x29 x30 x31)
          FR (Z_to_bv 64 0x80574) fc None m1 (seg_rom asegs)).
  Proof using All.
    induction k as [|k IH]; intros off q bsz m1 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x25 x28 x29 x30 x31
                                   HK BZ Q0 OQ OL INV1.
    { exfalso. lia. }
    pose proof (crc32_combine_gen_range bsz) as OPR. pose proof (crc32_combine_gen_nz bsz ltac:(lia)) as NZ1.
    remember (crc32_combine_gen bsz) as OPG eqn:EOPG in *.
    pose proof INV1 as (FRM & ST & MU & WM & MI & BY & GOT & SHB). unfold fz_FRAME1 in FRM.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    assert (OFF0 : 0 <= off) by nia.
    pose proof (fz_crc_range bs off BF) as CR0.
    do 2 zstep.
    setreg 27 (Z_to_bv 64 (off + bsz)) ltac:(f_equal; symmetry; apply swrap32_small; lia).
    zstep.
    setreg 11 (Z_to_bv 64 off) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    zstep.
    if_cases KX; zify_cond KX.
    {
      eapply (CTXC fz_mid off q bsz); [lia|lia|lia|lia|lia|exact INV1]. }
    pose proof (CTXA fz_bufZ m1 off bsz (TO0 INV1) ltac:(lia) ltac:(lia) ltac:(lia)) as BUF1.
    pose proof (CTXA fz_cksh m1 (TO0 INV1)) as SH1.
    zstep.
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
    do 4 zstep.
    call_sp (CRC32Z_u CRC32Z RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 (D + off) (fz_chunk bs off bsz));
      [exact MI| exact ST| lia| exact KLO| exact GOT| exact SHB| exact SH1| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF1
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV1 BUF1 SH1. fz_reinv INV2. pose proof (CTXA fz_cksh _ (TO0 INV2)) as SH2.
    pose proof (CTXA fz_bufZ _ off bsz (TO0 INV2) ltac:(lia) ltac:(lia) ltac:(lia)) as BUF2.
    pose proof (crc32_z_model_range (D + off) 0 (fz_chunk bs off bsz) (fz_chunk_bytes bs off bsz BF)) as C3R.
    assert (E4 : crc32_combine_op (crc32_spec 0 (fz_pre bs off)) (crc32_z_model (D + off) 0 (fz_chunk bs off bsz)) OPG
                 = crc32_spec 0 (fz_pre bs (off + bsz))).
    { rewrite EOPG. rewrite <- (fz_assert1 (D + off) (D + off) bs off bsz BF ltac:(lia) ltac:(lia) ltac:(lia)).
      apply fz_crc_step; [exact BF| lia| lia]. }
    pose proof (fz_crc_range bs (off + bsz) BF) as CR1.
    set (CRC3 := crc32_z_model (D + off) 0 (fz_chunk bs off bsz)) in *.
    zstep.
    setreg 11 (Z_to_bv 64 CRC3) ltac:(f_equal; symmetry; apply land_M32_small; lia).
    do 3 zstep.
    leafcall (OP RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crc32_spec 0 (fz_pre bs off)) CRC3 OPG); [reflexivity| reflexivity| reflexivity| lia| lia| lia| exact NZ1| ].
    rewrite E4.
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
    do 2 zstep.
    setreg 23 (Z_to_bv 64 (crc32_spec 0 (fz_pre bs (off + bsz)))) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    do 4 zstep.
    call_sp (CRC32Z_u CRC32Z RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (crc32_spec 0 (fz_pre bs off)) (D + off) (fz_chunk bs off bsz));
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| exact SH2| reflexivity| lia| reflexivity| lia
      | rewrite fz_chunk_length by lia; lia | f_equal; symmetry; apply fz_chunk_length; lia | exact BUF2
      | eapply rng_sub'; [exact RSTK| lia] | ].
    clear INV2 BUF2 SH2. fz_reinv INV3.
    rewrite (fz_crc_step (D + off) bs off bsz BF ltac:(lia) ltac:(lia)).
    do 2 zstep.
    setreg 10 (Z_to_bv 64 (crc32_spec 0 (fz_pre bs (off + bsz)))) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    do 2 zstep.
    if_true.
    subst OPG.
    eapply (IH (off + bsz) (q + 1) bsz); [lia|lia|lia|lia|lia|exact INV3].
  Qed.
  Lemma fz_entry : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    mem_inv asegs m -> stk asegs m lo SP -> rt_got m -> rt_shbase m -> bytes_at asegs m D (zb bs) ->
    evtF asegs RNG (POST 0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 Symbols.AsanUbsan.s_LLVMFuzzerTestOneInput) fc None m (seg_rom asegs)).
  Proof using All.
    intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MI ST GOT SHB BY.
    pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (zb_length bs) as ZBL.
    carve_frame 112%nat ST.
    do 14 zstep.
    do 9 zstep.
    call_sp (CRC32N_u CRC32N RNG); [exact MI| exact ST| lia| exact KLO| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
    do 5 zstep.
    call_sp (ADLN_u RNG); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| reflexivity| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
    zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
    do 4 zstep.
    if_cases KS; zify_cond KS. { exfalso. Z.div_mod_to_equations. lia. }
    clear KS.
    zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      destruct (unpoisoned_check_mu W (SP - 288) m mx D (D + n) D 1 UNP MU (fz_W_above sp)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b & RD & CK & SR);
      pose proof (ck_buf_read mx D bs 0 _ BY ltac:(lia) eq_refl) as RDB
    end.
    rewrite Z.add_0_r in RDB.
    pose proof (bz_range bs 0 BF) as BR.
    do 3 zstep. rewrite sxb_sval. zstep.
    ck_branch 11 0x80534 CK. clear RD CK SR.
    zstep. zstep. cbv beta. rewrite (bz_val bs 0 BF). clear RDB.
    do 5 zstep.
    set (bsz := bz bs 0 + Z.b2z (bz bs 0 <? 1)) in *.
    assert (BZ : 1 <= bsz <= 255) by (subst bsz; destruct (Z.ltb_spec (bz bs 0) 1); cbn [Z.b2z]; lia).
    fz_reinv IE1. pose proof (CTXA fz_cksh _ (TO0 IE1)) as SH1.
    do 2 zstep.
    call_sp (GEN_u GEN RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bsz);
      [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| exact SH1| reflexivity| lia| eapply rng_sub'; [exact RSTK| lia] | ].
    clear IE1 SH1. fz_reinv INV2.
    pose proof (crc32_combine_gen_range bsz) as OPR.
    remember (crc32_combine_gen bsz) as OPG eqn:EOPG in *.
    do 4 zstep.
    setreg 19 (Z_to_bv 64 n) ltac:(f_equal; rewrite Z.add_0_r; symmetry; apply swrap32_small; lia).
    do 2 zstep.
    setreg 24 (Z_to_bv 64 OPG) ltac:(f_equal; symmetry; apply Z.mod_small; lia).
    zstep.
    subst OPG.
    pose proof (fz_loop1 (Z.to_nat (n + 1)) 0 0 bsz) as HL. rewrite fz_pre_0, harness_crc_init in HL.
    eapply HL; [lia|lia|lia|lia|lia|exact INV2].
  Qed.
End P.
Lemma fz_early : crc32_null_stmtA ->
  forall (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (Dreg nreg : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 288 -> KHIGH <= lo ->
  rt_got m -> rt_shbase m -> ck_sh m -> 0 <= nreg < 2^64 -> 1 <= Dreg < 2^64 -> ~ (1 <= nreg <= 2^20) ->
  rng_aimg RNG -> rng_aimg_sh RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ck_postA 288 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc 0 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dreg) (Z_to_bv 64 nreg) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 Symbols.AsanUbsan.s_LLVMFuzzerTestOneInput) fc None m (seg_rom asegs)).
Proof.
  intros CRC32N RNG ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo Dreg nreg
         MI ST LOS KLO GOT SHB CKSH NRR DRR NOUT RI RISH RSTK.
  pose proof KLO as KLO'. unfold KHIGH in KLO'. pose_sp_range sp.
  pose proof (munch_refl [(bv_unsigned sp - 288, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (UNP0 : unpoisoned m lo (lo + 0)) by (replace (lo + 0) with lo by lia; apply unpoisoned_nil; lia).
  assert (RB0 : rng RNG lo 0) by (eapply rng_sub'; [exact RSTK| lia]).
  assert (RS0 : shrng RNG lo (lo + 0)) by (intros H; lia).
  carve_frame 112%nat ST.
  do 14 zstep.
  do 9 zstep.
  call_sp (CRC32N_u CRC32N RNG); [exact MI| exact ST| lia| exact KLO| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
  do 5 zstep.
  call_sp (ADLN_u RNG); [eassumption| eassumption| lia| exact KLO| eassumption| eassumption| reflexivity| reflexivity| eapply rng_sub'; [exact RSTK| lia] | ].
  zstep. if_cases KT; zify_cond KT; [exfalso; lia|]. clear KT.
  do 4 zstep.
  if_cases KS; zify_cond KS. 2:{ exfalso. Z.div_mod_to_equations. lia. }
  eapply (fz_epi RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo lo 0 []
                 LOS KLO ltac:(lia) eq_refl ltac:(lia) (Forall_nil _) UNP0 RB0 RS0 CKSH RI RISH RSTK).
  split; [eexists; eassumption|]. do 4 (split; [assumption|]). split; [apply bytes_at_nil; lia|]. split; assumption.
Qed.
Theorem ck_fuzz_proofA :
  crc32_z_stmtA -> crc32_stmtA -> crc32_null_stmtA -> crc32_combine_stmtA -> crc32_combine_gen_stmtA -> crc32_combine_op_stmtA ->
  ck_fuzz_stmtA.
Proof.
  intros CRC32Z CRC32 CRC32N COMB GEN OP.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo D n MI ST LOS KLO GOT SHB CKSH A0 A1 NRR DRR BUF RI RISH RSTK.
  subst a0 a1. unfold CK_FUZZ_STACK in *. unfold ACK_FUZZ.
  destruct (Z_le_dec 1 n) as [L1|L1]; [destruct (Z_le_dec n (2^20)) as [L2|L2]|].
  - destruct (BUF (conj L1 L2)) as (bs & NL & (BY & BF & UNP & RB & RS) & D1 & DLO).
    rewrite NL in UNP, RB, RS.
    eapply (fz_entry RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m lo D n bs
                     LOS KLO D1 NL DLO BF UNP RB RS CKSH RI RISH RSTK (conj L1 L2) CRC32Z CRC32 CRC32N COMB GEN OP); assumption.
  - eapply (fz_early CRC32N); try eassumption. lia.
  - eapply (fz_early CRC32N); try eassumption. lia.
Qed.
End FuzzB_d.
Module CkB_closed.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require CkBImg.
Import CkBImg BothChecksumStatementsAndImage.CkBIface.
Import C8_3.CrcB_cop C8_3.CrcB_gen C8_3.CrcB_comb C8.CrcB_z C8.FuzzB_d.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem ck_fuzz_B : ck_fuzz_stmtA.
Proof.
  exact (ck_fuzz_proofA crc32_z_proofA crc32_proofA crc32_null_proofA crc32_combine_proofA crc32_combine_gen_proofA crc32_combine_op_proofA).
Qed.
End CkB_closed.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore
  AsanMachineSteps_MmapAnswers NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ProgramModel SizeHist
  AsanInv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ModelSafety_Progress PAAsan PTProgItems PAAsanStart
  PAAsanStartU.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ModelSafety PTsafeEv.
Module PTBsafeMain.
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require AcctCore ExecF ITreeA
  NodesA.
Import AcctCore ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX AsanMachineSteps_MmapAnswers.MmXfer NodesA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra AsanMainEntry.
Import BackingAlgebra AsanMainEntry.MainExport. From
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainFactsBoth
  MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad STree Stdio
  Driver ProgA AsanCtrl AsanCtrlProps SizeHist AsanEmbed AsanProgDeps AsanInv.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA AsanCtrl AsanCtrlProps SizeHist AsanEmbed AsanProgDeps
  AsanInv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PAAsan PTProgItems.
Import ModelSafety_Progress.AsanTotal OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PAAsan
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PTCostItems OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PTProgItems.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog. From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsanStart PAAsanStartU.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PTsafeEv.
Import ModelSafety.PTsafeCore OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PTsafeEv
  ModelSafety.PTsafeAlloc ModelSafety.PTsafeOps
  ModelSafety.PTsafeProg ModelSafety.PTsafeMainGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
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
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition K0 : Z := 600959 + 31 * ((2^15 + 3) + (2^14 + 2)) + (2^8 + 2).
Definition NMAXZ : Z := K0 + VMAX / 1024.
Definition NMAX : nat := Z.to_nat NMAXZ.
Lemma NMAX_Z : Z.of_nat NMAX = NMAXZ.
Proof using . ltac2:(PinC.pin_clear []). unfold NMAX. apply Z2Nat.id. vm_compute. discriminate. Qed.
Definition win_pages (SB c : Z) : list word :=
  range_pages (shad (SB + c * K_REGION) - 4096) (shlen UWIN + 4096) ++ range_pages (shad (SB + c * K_REGION + K_FREEARR_OFF)) (shlen K_FREEARR_MAX).
Definition ash_pages (V : nat -> Z) : list word :=
  concat (map (win_pages (a_space_beg0 V)) CLASSES) ++ range_pages (shad (a_ptr_array0 V)) (shlen K_PTRARR_RESERVE).
Definition Ahand (V : nat -> Z) : alw := fun p => bv_unsigned p mod 4096 = 0 /\ aallowed (allow_of ASHOFF V both_vis) p.
Definition A0 (V : nat -> Z) : alw := aunion (Ahand V) (ash_pages V).
Theorem A0_init : forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of ASHOFF V both_vis) p -> A0 V p.
Proof using . ltac2:(PinC.pin_clear [@V]). intros V p Hal Ha. left. split; assumption. Qed.
Lemma shad_div8_loc : forall a, shad a = 2147450880 + a / 8.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
  Qed.
Lemma shad_region_lo : forall SB c, 0 <= shad SB -> 1 <= c -> 4096 <= shad (SB + c * K_REGION) - shad SB.
Proof using . ltac2:(PinC.pin_clear []).
  intros SB c Hs Hc. rewrite !shad_div8_loc.
  assert (SB / 8 + 4096 <= (SB + c * K_REGION) / 8); [| lia].
  replace (SB / 8 + 4096) with ((SB + 4096 * 8) / 8) by (rewrite Z.div_add by lia; reflexivity). apply Z.div_le_mono; [lia| unfold K_REGION; lia].
Qed.
Theorem A0_ashc : forall V c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
  shad (a_space_beg0 V + c * K_REGION) - 4096 <= bv_unsigned p < shad (a_space_beg0 V + c * K_REGION) + shlen UWIN ->
  0 <= shad (a_space_beg0 V) -> A0 V p.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @V]).
  intros V c p Hal Hc Hp Hs. right. unfold ash_pages. apply in_app_iff. left.
  apply in_concat. exists (win_pages (a_space_beg0 V) c). split; [apply in_map; apply In_CLASSES; unfold K_NUM_CLASSES in Hc; lia|].
  unfold win_pages. apply in_app_iff. left.
  pose proof (shad_region_lo (a_space_beg0 V) c Hs ltac:(lia)) as LO.
  rewrite <- (ModelSafety.PTsafeAlloc.page_base_of_self 0%nat p Hal). apply range_pages_spec; lia.
Qed.
Lemma HLIM : NLK0 + Z.of_nat NMAX * 4096 <= HLIMIT.
Proof using . ltac2:(PinC.pin_clear []). rewrite NMAX_Z. vm_compute. discriminate. Qed.
Lemma shlen_vals : shlen UWIN + 4096 = 2^27 + 4096 /\ shlen K_FREEARR_MAX = 2^26 /\ shlen K_PTRARR_RESERVE = 2^20.
Proof using . ltac2:(PinC.pin_clear []). repeat split; reflexivity. Qed.
Lemma win_pages_length : forall SB c, 0 <= shad SB -> 1 <= c -> 0 <= SB -> Z.of_nat (length (win_pages SB c)) <= (2^15 + 3) + (2^14 + 2).
Proof using . ltac2:(PinC.pin_clear []).
  intros SB c Hs Hc HSB0. unfold win_pages. rewrite length_app, Nat2Z.inj_add. pose proof shlen_vals as (E1 & E2 & _).
  pose proof (shad_region_lo SB c Hs Hc) as LO.
  pose proof (range_pages_length (shad (SB + c * K_REGION) - 4096) (shlen UWIN + 4096) ltac:(lia) ltac:(rewrite E1; lia)) as L1.
  assert (0 <= shad (SB + c * K_REGION + K_FREEARR_OFF)) as Hf.
  { rewrite shad_div8_loc. pose proof (Z.div_pos (SB + c * K_REGION + K_FREEARR_OFF) 8 ltac:(unfold K_REGION, K_FREEARR_OFF; lia) ltac:(lia)). lia. }
  pose proof (range_pages_length (shad (SB + c * K_REGION + K_FREEARR_OFF)) (shlen K_FREEARR_MAX) Hf ltac:(rewrite E2; lia)) as L2.
  rewrite E1, E2 in *. change ((2^27 + 4096) / 4096) with (2^15 + 1) in L1. change (2^26 / 4096) with (2^14) in L2. lia.
Qed.
Lemma concat_map_length_le : forall (f : Z -> list word) (B : Z) l, (forall c, In c l -> Z.of_nat (length (f c)) <= B) ->
  Z.of_nat (length (concat (map f l))) <= Z.of_nat (length l) * B.
Proof using . ltac2:(PinC.pin_clear []).
  intros f B. induction l as [|c l IH]; intros H; [cbn; lia|]. cbn [map concat length]. rewrite length_app, Nat2Z.inj_add, Nat2Z.inj_succ.
  pose proof (H c (or_introl eq_refl)). specialize (IH ltac:(intros c' Hc'; apply H; right; exact Hc')). lia.
Qed.
Section V.
  Variable V : nat -> Z.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HAT : a_usp0 V - 8388608 = ATOP.
  Local Notation SB := (a_space_beg0 V).
  Local Notation PA := (a_ptr_array0 V).
  Lemma HSB : 0 <= SB /\ SB + K_SPACE_SIZE <= ATOP.
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT]). pose proof (placement_facts V HP) as (H1 & H2 &
    H3 & H4 & H5 & H6 & H7). unfold a_space_beg0, K_SPACE_SIZE, PRIM_SZ, a_usp0 in *. lia. Qed.
  Lemma HPA : 0 <= PA /\ PA + K_PTRARR_RESERVE <= ATOP.
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT]). pose proof (placement_facts V HP) as (H1 & H2 &
    H3 & H4 & H5 & H6 & H7). unfold a_ptr_array0, K_PTRARR_RESERVE, PTR_SZ, a_usp0 in *. lia. Qed.
  Lemma SB_al : SB mod 4096 = 0.
  Proof using rc V HP. ltac2:(PinC.pin_clear [@rc; @V; @HP]). pose proof (space_beg0_facts V HP) as (H1 & _). apply
    (Z.mod_divide _ 65536) in H1; [|lia]. destruct H1 as [q Hq]. rewrite Hq.
         replace (q * 65536) with ((q * 16) * 4096) by lia. apply Z.mod_mul. lia. Qed.
  Lemma PA_al : PA mod 4096 = 0.
  Proof using V HP. ltac2:(PinC.pin_clear [@V; @HP]). pose proof (space_beg0_facts V HP) as (_ & _ & H & _). exact H.
    Qed.
  Lemma region_al : forall c, (SB + c * K_REGION) mod 4096 = 0 /\ (SB + c * K_REGION + K_FREEARR_OFF) mod 4096 = 0.
  Proof using rc V HP. ltac2:(PinC.pin_clear [@rc; @V; @HP]).
    intros c. pose proof SB_al as A. split.
    - replace (c * K_REGION) with (c * 1048576 * 4096) by (unfold K_REGION; lia). rewrite Z_mod_plus_full. exact A.
    - replace (SB + c * K_REGION + K_FREEARR_OFF) with (SB + (c * 1048576 + 917504) * 4096) by (unfold K_REGION, K_FREEARR_OFF; lia). rewrite Z_mod_plus_full. exact A.
  Qed.
  Lemma ABASE_SH : forall z',
    ((exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION) <= z' < shad (SB + c * K_REGION + UWIN))
     \/ (exists c, 1 <= c <= 31 /\ shad (SB + c * K_REGION + K_FREEARR_OFF) <= z' < shad (SB + c * K_REGION + K_FREEARR_OFF + K_FREEARR_MAX))
     \/ shad PA <= z' < shad (PA + K_PTRARR_RESERVE)) -> A0 V (page_base_of z').
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT]).
    intros z' Hz. right. unfold ash_pages. apply in_or_app.
    pose proof HSB as [S1 S2]. pose proof HPA as [P1 P2].
    pose proof (shad_bounds 0%nat SB ltac:(unfold K_SPACE_SIZE in *; lia)) as SH1.
    pose proof (shad_bounds 0%nat PA ltac:(unfold K_PTRARR_RESERVE in *; lia)) as SH2.
    destruct Hz as [(c & Hc & Hz)|[(c & Hc & Hz)|Hz]].
    - left. apply in_concat. exists (win_pages SB c). split; [apply in_map; apply In_CLASSES; exact Hc|]. unfold win_pages. apply in_or_app. left.
      pose proof (shad_region_lo SB c ltac:(lia) ltac:(lia)) as LO. rewrite (shad8 0%nat _ UWIN (proj1 (region_al c))) in Hz.
      apply range_pages_spec; lia.
    - left. apply in_concat. exists (win_pages SB c). split; [apply in_map; apply In_CLASSES; exact Hc|]. unfold win_pages. apply in_or_app. right.
      rewrite (shad8 0%nat _ K_FREEARR_MAX (proj2 (region_al c))) in Hz.
      apply range_pages_spec; [| lia]. rewrite shad_div8_loc.
      pose proof (Z.div_pos (SB + c * K_REGION + K_FREEARR_OFF) 8 ltac:(unfold K_REGION, K_FREEARR_OFF; lia) ltac:(lia)). lia.
    - right. apply range_pages_spec; try lia. rewrite (shad8 0%nat PA K_PTRARR_RESERVE PA_al) in Hz. lia.
  Qed.
  Lemma A0_abud : forall sp fs mo, bmodel V sp fs mo -> abud (A0 V) K0.
  Proof using rc V HP HAT. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT; @sp]).
    intros sp fs mo HM. unfold A0, K0.
    pose proof HSB as [S1 S2]. pose proof HPA as [P1 P2]. pose proof shlen_vals as (_ & _ & E2).
    pose proof (shad_bounds 0%nat SB ltac:(unfold K_SPACE_SIZE in *; lia)) as SH1.
    pose proof (shad_bounds 0%nat PA ltac:(unfold K_PTRARR_RESERVE in *; lia)) as SH2.
    assert (HL : Z.of_nat (length (ash_pages V)) <= 31 * ((2^15 + 3) + (2^14 + 2)) + (2^8 + 2)).
    { unfold ash_pages. rewrite length_app, Nat2Z.inj_add.
      pose proof (concat_map_length_le (win_pages SB) ((2^15 + 3) + (2^14 + 2)) CLASSES
                    ltac:(intros c Hc; apply In_CLASSES in Hc; apply win_pages_length; lia)) as HW.
      replace (Z.of_nat (length CLASSES)) with 31 in HW by reflexivity.
      pose proof (range_pages_length (shad PA) (shlen K_PTRARR_RESERVE) ltac:(lia) ltac:(rewrite E2; lia)).
      rewrite E2 in *. change (2^20 / 4096) with (2^8) in *. lia. }
    apply (abud_mono _ (600959 + Z.of_nat (length (ash_pages V)))); [apply abud_union| lia].
    destruct (aallowed_fin (allow_of ASHOFF V both_vis) (bm_allow_wf _ _ _ _ HM)) as (L & ND & HLL & HIN).
    exists L. split; [exact ND|]. split; [| intros p [Hal Ha]; apply HIN; assumption].
    pose proof (bm_abytes _ _ _ _ HM) as AB. unfold both_abytes in AB. change MainEntryBoth.ASHOFF with ASHOFF in AB.
    pose proof (Z.div_le_mono _ _ 4096 ltac:(lia) AB) as AB'. change (2460728320 / 4096) with 600763 in AB'. lia.
  Qed.
End V.
Section Main.
  Variable V : nat -> Z.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HAT : a_usp0 V - 8388608 = ATOP.
  Variable sp : word.
  Hypothesis HSP : atop_of sp = ATOP.
  Local Notation SB := (a_space_beg0 V).
  Local Notation PA := (a_ptr_array0 V).
  Theorem progA_tsafe : forall rs inp mo, bmodel V sp (in_fs inp) mo ->
    tsafeA nstepA (nsafeA NMAX) fstepS NMAX (fp_ok (m_vm_lazy (MX mo [])) (A0 V)) (A0 V)
           (progA_tree AAllocAsan (aps_init SB PA (resv_of V) (atop_of sp)) rs (argv_Z (in_argv inp))) (MX mo []).
  Proof using rc V HP HAT sp HSP. ltac2:(PinC.pin_clear [@rc; @V; @HP; @HAT; @sp; @HSP]).
    intros rs inp mo HM. destruct (AI_init V sp (in_fs inp) mo HM HP) as (HAI & _).
    apply (progA_tsafe_gen NMAX SB PA (A0 V) K0 HLIM (ABASE_SH V HP HAT) (HSB V HP HAT) (HPA V HP HAT)).
    - split; [unfold K0; lia|]. rewrite NMAX_Z. unfold NMAXZ. lia.
    - eapply A0_abud; [exact HP| exact HAT| exact HM].
    - exact HAI.
    - exact HSP.
    - reflexivity.
    - reflexivity.
    - unfold QOK. cbn [aps_m aps_init]. rewrite all_chunks_ainit. constructor.
    - cbn [aps_m aps_init]. rewrite acost_ainit. lia.
  Qed.
End Main.
Corollary progA_tsafe_open : forall rs V sp inp mo,
  Forall (pfact_ok V) both_pure_facts -> a_usp0 V - 8388608 = ATOP -> atop_of sp = ATOP -> bmodel V sp (in_fs inp) mo ->
  tsafeA nstepA (nsafeA NMAX) fstepS NMAX (fp_ok (m_vm_lazy (MX mo [])) (A0 V)) (A0 V)
         (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of sp)) rs (argv_Z (in_argv inp))) (MX mo []).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @V; @sp; @HP; @HAT; @HSP]). intros rs V sp inp mo HP HAT HSP HM. exact
  (progA_tsafe V HP HAT sp HSP rs inp mo HM). Qed.
End CANSEC1.
End PTBsafeMain.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require TopLevelGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AMainBoth ARouteWB.
Module AsanUbsanModelOK.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF AcctCore TopLevelGen
  ITreeA NodesA SysStepF.
Import ExecF AcctCore TopLevelGen ITreeA NodesA AsanMachineSteps_MmapAnswers.ModelX SysStepF.
Import AsanMainEntry.MainExport.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Driver Prog ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsanStart PAAsanStartU.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
Import C8.PTBsafeMain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import AMainBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require ARouteWB.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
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
  Lemma model_ok : progA_model_ok PTBsafeMain.NMAX PTBsafeMain.A0.
  Proof using rc. ltac2:(PinC.pin_clear [@rc]).
    intros en inp w V m ms mo _ _ HM HA. pose proof HM as (_ & _ & PIN & _ & HP & _ & _ & _ & _ & _ & HMOD).
    apply Forall_app in HP as [HP _].
    assert (HAT : a_usp0 V - 8388608 = ATOP).
    { unfold a_usp0. destruct PIN as (_ & _ & _ & USP & _). rewrite USP. exact HA. }
    rewrite <- HA. exact (progA_tsafe_open ASTAGE V (en_sp en) inp mo HP HAT HA HMOD).
  Qed.
End CANSEC1.
Theorem model_ok_all : forall rc : runConstT, @progA_model_ok PTBsafeMain.NMAX PTBsafeMain.A0 rc.
Proof. exact (fun rc => @model_ok rc). Qed.
Theorem A0_init : A0_init_stmt PTBsafeMain.A0.
Proof. exact PTBsafeMain.A0_init. Qed.
Theorem asan_ubsan_walk_of_adrv :
  (forall rc : runConstT, @adrv_stmt PTBsafeMain.A0 rc) -> OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.ARouteWB.asan_ubsan_walk_stmt.
Proof.
  intros ADRV. exists PTBsafeMain.NMAX, PTBsafeMain.A0. split; [exact ADRV| split; [exact model_ok_all| exact A0_init]].
Qed.
End AsanUbsanModelOK.
