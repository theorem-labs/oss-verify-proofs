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
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8.v, SHA-256
   4cbeb3903e517b73fd23d09266969bdf7e5871427e77b1783a3ca6be4f56bd56; without the parts that belong to the first target's
   harness; without the facts about crc32's tables and adler32_combine; addresses, sizes and names are this target's;
   names the joined files without a walk for the modules that stand there now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one theorem that nothing uses left out; loads and names of other files brought up
   to date; a tactic called by another name; the number 1481231 corrected to 1481295. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8.v, SHA-256
   c08c39b7415c26292f2971a592153812876c182f2d8f422672ee0a94215ce56a; with the module paths, addresses and sizes of this
   target. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_13.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothChecksumStatementsAndImage_general
  BothRuntimeState_general C78_general C7_3_general C8_Iface_general.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module AdlB_zs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals.
Import Arr MemAnd3More.Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78.AdlAGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.CkB Require Import
  CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import BothChecksumStatementsAndImage_general.CkBShadow BothChecksumStatementsAndImage.CkBShadow.
Import C8_3.CkBShadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.CkB Require
  BothChecksumStatementsAndImage.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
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
          FR (Z_to_bv 64 0x96c20) fc None m1 (seg_rom asegs)).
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
          FR (Z_to_bv 64 0x9630c) fc None m1 (seg_rom asegs)).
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
    ck_branch 12 0x96320 CK.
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
          FR (Z_to_bv 64 0x967f4) fc None m1 (seg_rom asegs)).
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
          FR (Z_to_bv 64 0x96388) fc None m1 (seg_rom asegs)).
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
    ck_branch 14 0x9639c CK.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr.
Import Arr MemAnd3More.Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78_general.AdlAGlue C78.AdlAGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.CkB Require Import
  CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C7_3_general.CkAShadow C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_zs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import StepFAndExecF.StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition adl_FRAMET64 (v : word) (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j1 j2,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 32 j1; C8 (Z_to_bv 64 0x103d0); CB 24 j2; C8 v; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition adl_FRAMET (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j1 j2,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 32 j1; C8 (Z_to_bv 64 0x103d0); CB 32 j2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMET64_T : forall v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1,
  adl_FRAMET64 v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 -> adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros v sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 (j1 & j2 & F).
  exists j1, (cells_bytes [CB 24 j2; C8 v]).
  exact (rw_cells_merge asegs m1 _ [CB 32 j1; C8 (Z_to_bv 64 0x103d0)] [CB 24 j2; C8 v] _ F).
Qed.
Lemma adl_FRAMET_C : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1,
  adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 -> adl_FRAMEC sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 (j1 & j2 & F).
  exists (cells_bytes [CB 32 j1; C8 (Z_to_bv 64 0x103d0); CB 32 j2]).
  exact (rw_cells_merge asegs m1 _ [] [CB 32 j1; C8 (Z_to_bv 64 0x103d0); CB 32 j2] _ F).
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
          FR (Z_to_bv 64 0x96c18) fc None m1 (seg_rom asegs)).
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
          FR (Z_to_bv 64 0x96bd0) fc None m1 (seg_rom asegs)).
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
          FR (Z_to_bv 64 0x96c6c) fc None m1 (seg_rom asegs)).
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
    ck_branch 13 0x96c80 CK.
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
          FR (Z_to_bv 64 0x96878) fc None m1 (seg_rom asegs)).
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
    ck_branch 12 0x96904 CK. clear RD CK SR.
    ckK m1 MU BY (A + i0 + j + 1) (i0 + j) 16 0x9691c.
    pose proof (bz_range bs (i0 + j) BF) as BR0.
    ckK m1 MU BY (A + i0 + j + 2) (i0 + j + 1) 6 0x96934.
    pose proof (bz_range bs (i0 + j + 1) BF) as BR1.
    ckK m1 MU BY (A + i0 + j + 3) (i0 + j + 2) 6 0x9694c.
    pose proof (bz_range bs (i0 + j + 2) BF) as BR2.
    ckK m1 MU BY (A + i0 + j + 4) (i0 + j + 3) 7 0x96964.
    pose proof (bz_range bs (i0 + j + 3) BF) as BR3.
    ckK m1 MU BY (A + i0 + j + 5) (i0 + j + 4) 28 0x9697c.
    pose proof (bz_range bs (i0 + j + 4) BF) as BR4.
    ckK m1 MU BY (A + i0 + j + 6) (i0 + j + 5) 29 0x96994.
    pose proof (bz_range bs (i0 + j + 5) BF) as BR5.
    ckK m1 MU BY (A + i0 + j + 7) (i0 + j + 6) 30 0x969ac.
    pose proof (bz_range bs (i0 + j + 6) BF) as BR6.
    ckK m1 MU BY (A + i0 + j + 8) (i0 + j + 7) 31 0x969c4.
    pose proof (bz_range bs (i0 + j + 7) BF) as BR7.
    ckK m1 MU BY (A + i0 + j + 9) (i0 + j + 8) 8 0x969dc.
    pose proof (bz_range bs (i0 + j + 8) BF) as BR8.
    ckK m1 MU BY (A + i0 + j + 10) (i0 + j + 9) 9 0x969f4.
    pose proof (bz_range bs (i0 + j + 9) BF) as BR9.
    ckK m1 MU BY (A + i0 + j + 11) (i0 + j + 10) 18 0x96a0c.
    pose proof (bz_range bs (i0 + j + 10) BF) as BR10.
    ckK m1 MU BY (A + i0 + j + 12) (i0 + j + 11) 19 0x96a24.
    pose proof (bz_range bs (i0 + j + 11) BF) as BR11.
    ckK m1 MU BY (A + i0 + j + 13) (i0 + j + 12) 20 0x96a3c.
    pose proof (bz_range bs (i0 + j + 12) BF) as BR12.
    ckK m1 MU BY (A + i0 + j + 14) (i0 + j + 13) 21 0x96a54.
    pose proof (bz_range bs (i0 + j + 13) BF) as BR13.
    ckK m1 MU BY (A + i0 + j + 15) (i0 + j + 14) 13 0x96a6c.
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
          FR (Z_to_bv 64 0x9685c) fc None m1 (seg_rom asegs)).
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
          FR (Z_to_bv 64 0x96850) fc None m1 (seg_rom asegs)).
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr.
Import Arr MemAnd3More.Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78.AdlAGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.CkB Require Import
  CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import BothChecksumStatementsAndImage.CkBShadow.
Import C7_3_general.CkAShadow C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_zs C8.AdlB_zt.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import StepFAndExecF.StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition adl_FRAMEN (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (v40 v48 v56 v64 : word) (m1 : amem) : Prop := exists j0,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 0x103d0); C8 v40; C8 v48; C8 v56; C8 v64;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMEN_T : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 -> adl_FRAMET sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 (j0 & F).
  exists (cells_bytes [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064)]).
  exists (cells_bytes [C8 v40; C8 v48; C8 v56; C8 v64]).
  pose proof (rw_cells_merge asegs m1 _ [] [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064)] _ F) as F1.
  cbn [app] in F1.
  exact (rw_cells_merge asegs m1 _ [CB _ _; C8 (Z_to_bv 64 0x103d0)] [C8 v40; C8 v48; C8 v56; C8 v64] _ F1).
Qed.
Definition adl_FRAMEN0 (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : amem) : Prop := exists j0 j40,
  rw_cells asegs m1 (bv_unsigned sp + -176)
    [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 0x103d0); CB 32 j40;
     C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma adl_FRAMEN_0 : forall sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1,
  adl_FRAMEN sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 -> adl_FRAMEN0 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
Proof.
  intros sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v40 v48 v56 v64 m1 (j0 & F).
  exists j0, (cells_bytes [C8 v40; C8 v48; C8 v56; C8 v64]).
  exact (rw_cells_merge asegs m1 _ [CB 8 j0; C8 (Z_to_bv 64 65521); C8 (Z_to_bv 64 5552); C8 (Z_to_bv 64 18446744073709546064); C8 (Z_to_bv 64 0x103d0)]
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
              FR (Z_to_bv 64 0x96418) fc None m1 (seg_rom asegs))) ->
    evtF asegs RNG (POST res)
      (MS (mkR (Z_to_bv 64 (q - 347)) (Z_to_bv 64 (SP + -176)) gp tp (Z_to_bv 64 2147450880) (Z_to_bv 64 (i0 + 16 * q)) x7 x8 x9 x10
               (Z_to_bv 64 A) x12 x13 x14
               (Z_to_bv 64 sb) (Z_to_bv 64 (Z.shiftr (A + (i0 + 16 * q)) 3 + 2147450880)) (Z_to_bv 64 sa) x18 x19 x20 x21 x22 x23 x24
               (Z_to_bv 64 (-16)) (Z_to_bv 64 (-17)) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 0x964b0) fc None m1 (seg_rom asegs)).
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
    ck_branch 12 0x96534 CK. clear RD CK SR.
    ckK m1 MU BY (A + (i0 + 16 * q) + 1) (i0 + 16 * q) 7 0x9654c.
    pose proof (bz_range bs (i0 + 16 * q) BF) as BR0.
    ckK m1 MU BY (A + (i0 + 16 * q) + 2) (i0 + 16 * q + 1) 28 0x96564.
    pose proof (bz_range bs (i0 + 16 * q + 1) BF) as BR1.
    ckK m1 MU BY (A + (i0 + 16 * q) + 3) (i0 + 16 * q + 2) 28 0x9657c.
    pose proof (bz_range bs (i0 + 16 * q + 2) BF) as BR2.
    ckK m1 MU BY (A + (i0 + 16 * q) + 4) (i0 + 16 * q + 3) 29 0x96594.
    pose proof (bz_range bs (i0 + 16 * q + 3) BF) as BR3.
    ckK m1 MU BY (A + (i0 + 16 * q) + 5) (i0 + 16 * q + 4) 30 0x965ac.
    pose proof (bz_range bs (i0 + 16 * q + 4) BF) as BR4.
    ckK m1 MU BY (A + (i0 + 16 * q) + 6) (i0 + 16 * q + 5) 31 0x965c4.
    pose proof (bz_range bs (i0 + 16 * q + 5) BF) as BR5.
    ckK m1 MU BY (A + (i0 + 16 * q) + 7) (i0 + 16 * q + 6) 8 0x965dc.
    pose proof (bz_range bs (i0 + 16 * q + 6) BF) as BR6.
    ckK m1 MU BY (A + (i0 + 16 * q) + 8) (i0 + 16 * q + 7) 9 0x965f4.
    pose proof (bz_range bs (i0 + 16 * q + 7) BF) as BR7.
    ckK m1 MU BY (A + (i0 + 16 * q) + 9) (i0 + 16 * q + 8) 18 0x9660c.
    pose proof (bz_range bs (i0 + 16 * q + 8) BF) as BR8.
    ckK m1 MU BY (A + (i0 + 16 * q) + 10) (i0 + 16 * q + 9) 19 0x96624.
    pose proof (bz_range bs (i0 + 16 * q + 9) BF) as BR9.
    ckK m1 MU BY (A + (i0 + 16 * q) + 11) (i0 + 16 * q + 10) 20 0x9663c.
    pose proof (bz_range bs (i0 + 16 * q + 10) BF) as BR10.
    ckK m1 MU BY (A + (i0 + 16 * q) + 12) (i0 + 16 * q + 11) 21 0x96654.
    pose proof (bz_range bs (i0 + 16 * q + 11) BF) as BR11.
    ckK m1 MU BY (A + (i0 + 16 * q) + 13) (i0 + 16 * q + 12) 22 0x9666c.
    pose proof (bz_range bs (i0 + 16 * q + 12) BF) as BR12.
    ckK m1 MU BY (A + (i0 + 16 * q) + 14) (i0 + 16 * q + 13) 23 0x96684.
    pose proof (bz_range bs (i0 + 16 * q + 13) BF) as BR13.
    ckK m1 MU BY (A + (i0 + 16 * q) + 15) (i0 + 16 * q + 14) 14 0x9669c.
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
          FR (Z_to_bv 64 0x96484) fc None m1 (seg_rom asegs)).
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr.
Import Arr MemAnd3More.Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
Import C78.AdlAGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.CkB Require Import
  CkBImg.
Import BothChecksumStatementsAndImage.CkBTables.
Import BothChecksumStatementsAndImage_general.CkBShadow BothChecksumStatementsAndImage.CkBShadow.
Import C7_3_general.CkAShadow C8_3.CkBShadow.
Import BothChecksumStatementsAndImage.CkBIface.
Import C78.CrcATac C8_13.CkBKit C8.AdlB_zs C8.AdlB_zt C8.AdlB_zn.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import StepFAndExecF.StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shrng.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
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
Import C8_3.AdlB_wrap C8.AdlB_z.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Unset Keyed Unification.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem adler32_A : adler32_stmtA. Proof. exact (adler32_proofA adler32_z_proofA). Qed.
Theorem adler32_null_A : adler32_null_stmtA. Proof. exact (adler32_null_proofA adler32_z_null_proofA). Qed.
End AdlB_closed.
