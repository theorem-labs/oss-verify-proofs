(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core.v (release lines 92-93,
   96-97, 100, 102, 106-108, 117, 120-131, 133, 135-143, 145-149, 151-158, 163, 298-495, 501-528, 530-546, 551-575,
   577-597), F_vfprintf_stdout.v (release lines 56-60, 62-76, 78-95, 102-111, 113-122, 124-130, 132-133, 147-157,
   159-183, 185-401, 405-412; addresses written as Symbols names), F_vfprintf_stderr.v (release lines 63-72, 74-80,
   83-105, 113-123, 125-148, 150-323; addresses written as Symbols names), F_sysconf30.v (its Ltac, Require, Import,
   Unset and Open Scope lines only), I_printf_common.v (release lines 43, 46-47, 53-55, 57-62, 64-73, 86-93, 127-171,
   174-176, 178-181, 183-203, 206-216, 218-241, 244-255, 257-258, 260-262, 264-308, 311-351, 358, 360-380, 383-425, 437,
   451-453, 455-468, 471-476, 478-489, 503-507, 509-512, 514-522, 524-540, 542-560, 562-596, 598-637, 639-681; addresses
   written as Symbols names), I_printf_formats.v (release lines 28, 30, 32, 41-44, 69-78, 80-89, 91-100, 102, 104-113,
   120-138, 140-145, 147-150; addresses written as Symbols names), I_printf_icpt.v (release lines 31, 35-47, 49-61,
   63-77, 101-112, 134, 136-172, 176-199, 202-203, 218-252, 256-267, 290-343, 347-357, 359-369, 371-388, 393-395),
   AD_emit.v (release lines 44, 46-48, 52-53, 55-66, 68-80, 82-175), AD_target_run.v (release lines 27-35, 86, 88-98,
   104, 143-146, 148-152, 154-158, 160-161, 163-165, 167-173, 175-185, 187-190, 192-197, 199-208, 210-211, 213-217,
   219-265, 277-294, 296-328, 330-341, 344-387, 389-424, 426-438, 440-471, 473-624, 626-642, 644, 646, 648-715, 717-719,
   721-722, 724-727, 729-747, 749-755, 757-977, 980-1000; addresses written as Symbols names), AD_diag.v (release lines
   50-53, 58-68, 70-84, 86-156, 159-163, 169-181, 183-255, 257-273, 275-288, 290-378, 380-431), AD_main_A.v (release
   lines 31-33, 38, 61-63, 65-69, 72-76, 78-85, 87-89, 91-92, 94-95, 97-109, 111-120, 122-133, 136-150, 152-168,
   170-176, 178-219, 221-233, 235-248, 250-301; addresses written as Symbols names); in the 11 modules made from release
   files, these sentences that the release texts do not have: 45 Local redefinitions of lia, lia3, lia3_u, lia_tier0u,
   tlia and tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 10 of the 11
   modules); 17 Local redefinitions that set the tactic hooks acc_facts, addr_diff, transport_after_call, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C7_1.v; 15 other Local redefinitions, of acc_facts, transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (4 of
   them with names in the body written with a longer module path in front, for example BND_ok as C7_2.I_fwrite.BND_ok);
   Proof using lines on 121 lemmas, 119 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 79 sentences besides the Local redefinitions, names written with a longer module path
   in front (for example F_printf_core_common.ctx_all as C7_3.F_printf_core_common.ctx_all); in those modules, besides
   the Requires of ZArithSel, 122 Require, Import and Export sentences that the release texts do not have (60 Import
   sentences of modules of the merged ck/ files (for example Import C7_2.Stdio_kit C7_2.Stdio_kitI); 56 release
   sentences with some of their names only; 1 Require of lib/Symbols.v; 5 others (for example Export
   C7_3.F_printf_core_common)), in place of 19 of theirs; in the 11 modules made from release files, against the release
   texts, leaving out changes only of white space or of these kinds (Require, Import and Export sentences; numbers
   written as Symbols names; names written with a longer module path; Proof using lines; pin_clear steps; and Local
   redefinitions of tactics): 20 new or changed proofs, in the modules F_vfprintf_stdout, F_vfprintf_stderr,
   I_printf_common, AD_target_run and AD_main_A; 7 new or changed lemma statements, in the module I_printf_common; 1
   other new or changed sentence, in the module I_printf_common; besides the cited lines, the modules with cited lines
   copy word for word these lines of the same release files (each release line counted once): 138 lines of Require and
   Import sentences; 256 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 10 lines of Let
   definitions; 11 lines of Set and Unset sentences; 18 lines of Open Scope sentences; 360 lines of Ltac definitions,
   Ltac redefinitions and Tactic Notations; and 1 line of Notations; outside the cited lines, the modules with cited
   lines hold 14 release lines whose only change is white space (line breaks or indentation), and 2 whose only change,
   apart from white space, is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 28 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 12 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_9.v, SHA-256
   a81a2229ad0f11a250b53a219d2f161139aa340a2ba120c72e95b96c0b0f70bd; without the parts that belong to the first target's
   harness; addresses, sizes and names are this target's; names the joined files without a walk for the modules that
   stand there now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; tactics called by another name. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_9.v, SHA-256
   7f31e6e85be259ec91d09e579ae6bed9cda3eb112182892361edb357de55fdf9; with the module paths and addresses of this target.
   *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require AsanPrintfWalks.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AD_main_C_generalAnd6More C7_3_general
  C7_9_general C7_9_general2 C8_1_general C8_2_general C8_Iface_general C8_Iface_general2And3More
  StwPShared_generalAndF_printf_iface_general KitCore_general3 P5t_general PrintfCoreKit_general
  SFModel_generalAndF_memset_general BothRuntimeState_general2And3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_3_facts.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module F_printf_core.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  SysStepAndMonadX
  RegsEquivAnd2More MemAnd3More ITree Nodes Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  FmtFpAnd2More.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  Stdio_kitAndRtCells.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C7_Iface.Stdio_kit C7_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  F_stdio_writeAnd3More.
Import F_stdio_writeAnd3More.F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  MonadFAndAProto.
Import F_stdio_writeAnd3More.StdioFiles MonadFAndAProto.MonadF.
Import C7_2.MonadF C7_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndOutput.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model
  Printf_piecesAnd4More.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Printf_zfacts.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.Printf_zfacts
  StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
    AsanStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Import C7_3_facts.F_printf_core_common C7_3_general.F_printf_core_common.
Export C7_3.F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import PrintfCoreKit_general.PCore_3 C7_9_general.F_printf_core.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::= PrintfCoreKit_general.PCore_3.acc_enrich_of_PCore_3.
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
  Hypothesis HA : (A + zlength fmt <= 835584)%Z.
  Hypothesis SEP_F : ((860240 <= Fp /\ Fp + 232 <= 887160) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6798208 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt 68781 9.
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
  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (C7_3_general.F_printf_core_common.W Fp B BS q lo AP).
  Local Notation Fok_refl := (C7_3_general.F_printf_core_common.Fok_refl F).
  Local Notation POST := (C7_3.F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation sink_store := (C7_3.F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (C7_3.F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation out_callq := (C7_3.F_printf_core_common.out_callq (St:=St) Fp B BS RB SINK TOPOK OUT TOK HOUT RNG q gp
    tp m0 lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B).
  Local Notation S_EXIT := (C7_3.F_printf_core_common.S_EXIT (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e
    s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (C7_3.F_printf_core_common.S_SCAN Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (C7_3.F_printf_core_common.S_FLAGS Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (C7_3.F_printf_core_common.S_WLOOP Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (C7_3.F_printf_core_common.S_WIDTH Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (C7_3.F_printf_core_common.S_PLOOP Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (C7_3.F_printf_core_common.S_PREC Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (C7_3.F_printf_core_common.S_STATE Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (C7_3.F_printf_core_common.S_DIR Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (C7_3.F_printf_core_common.S_END (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (C7_3.F_printf_core_common.S_HEAD (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (C7_3.F_printf_core_common.S_CONV (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_TAIL := (C7_3.F_printf_core_common.S_TAIL (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (C7_3.F_printf_core_common.S_T6 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp
    tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (C7_3.F_printf_core_common.S_T5 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp
    tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (C7_3.F_printf_core_common.S_T4 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp
    tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (C7_3.F_printf_core_common.S_T3 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp
    tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (C7_3.F_printf_core_common.S_T2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp
    tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (C7_3.F_printf_core_common.S_T1 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp
    tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (C7_3.F_printf_core_common.S_INTC2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra
    q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (C7_3.F_printf_core_common.S_INTC (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DLOOP := (C7_3.F_printf_core_common.S_DLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (C7_3.F_printf_core_common.S_FMTU2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra
    q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (C7_3.F_printf_core_common.S_FMTU (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (C7_3.F_printf_core_common.S_CV_D (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (C7_3.F_printf_core_common.S_CV_U (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_XLOOP := (C7_3.F_printf_core_common.S_XLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (C7_3.F_printf_core_common.S_CV_X (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (C7_3.F_printf_core_common.S_CV_S (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (C7_3.F_printf_core_common.S_CV_FP (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra
    q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (C7_3.F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (C7_3.F_printf_core_common.S_EXIT1 Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (C7_3.F_printf_core_common.S_P1 Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (C7_3.F_printf_core_common.S_PRO Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hypMU := C7_9_general.F_printf_core.hypMU_with m0.
  Ltac hypWM := C7_9_general.F_printf_core.hypWM_with m0.
  Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms; [ | tac ]; [ mseq | .. ].
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Ltac out_call_with r :=
    ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 855648 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6798200 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | |
      | hypMU | hypWM
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Tactic Notation "out_call" constr(r) := out_call_with r.
  Tactic Notation "out_call" := out_call_with rfmt.
  Ltac mseq ::= C7_9_general.F_printf_core_2.mseq_of_F_printf_core_2 tregs.
  Lemma L_EXIT : S_EXIT.
  Proof using St Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo
    canary A fmt AP VA slots nla nlt LO RG_stk RG_img. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @RNG;
    @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0;
    @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @RG_stk; @RG_img; @RC_stk; @RR_stk; @KH; @GLO]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_exit.L_EXIT; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_exit.L_EXIT; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_END : S_END.
  Proof using St Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo
    canary A fmt AP VA slots nla nlt LO GLO SEP_F HAP VAHI RG_stk RG_img. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB;
    @SINK; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e;
    @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @SEP_F; @HAP; @VAHI; @RG_stk;
    @RG_img; @RC_stk; @RR_stk; @KH]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_end.L_END; first [eassumption | eexact L_EXIT]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_end.L_END; first [eassumption | eexact L_EXIT] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_EXIT1 : S_EXIT1.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt LO RG_stk RG_img. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q;
    @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @RG_stk; @RG_img; @RC_stk; @RR_stk; @KH; @GLO; @SINK]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_exit1.L_EXIT1; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_exit1.L_EXIT1; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_SCAN : S_SCAN.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF HA A0 RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q; @gp;
    @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @HA; @A0; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_scan.L_SCAN; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_scan.L_SCAN; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_FLAGS : S_FLAGS.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp;
    @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt;
    @AP; @VA; @slots; @nla; @nlt; @HF; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_flags.L_FLAGS; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_flags.L_FLAGS; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_WLOOP : S_WLOOP.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF LO RG_stk RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q;
    @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @RG_stk; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @GLO; @SINK]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_width.L_WLOOP; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_width.L_WLOOP; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_WIDTH : S_WLOOP -> S_WIDTH.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e;
    @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @HF; @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK]).
    first [ intro; apply AsanPrintfWalks.C7_8.F_printf_core_width.L_WIDTH; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_width.L_WIDTH; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_PLOOP : S_PLOOP.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF LO RG_stk RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q;
    @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @RG_stk; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @GLO; @SINK]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_prec.L_PLOOP; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_prec.L_PLOOP; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_PREC : S_PLOOP -> S_PREC.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp;
    @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt;
    @AP; @VA; @slots; @nla; @nlt; @HF; @RG_fmt; @RC_stk; @RR_stk; @KH; @RG_img; @LO; @GLO; @SINK]).
    first [ intro; apply AsanPrintfWalks.C7_8.F_printf_core_prec.L_PREC; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_prec.L_PREC; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_STATE : S_STATE.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF RG_img RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt; @ra; @q;
    @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @RG_img; @RG_fmt; @RC_stk; @RR_stk; @KH; @LO; @GLO; @SINK]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_state.L_STATE; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_state.L_STATE; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_DIR : S_DIR.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF LO RG_stk RG_img RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk; @rfmt;
    @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo;
    @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @RG_stk; @RG_img; @RG_fmt; @RC_stk; @RR_stk; @KH; @GLO;
    @SINK]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_dir.L_DIR; first [eassumption | eexact L_FLAGS | eexact (L_WIDTH
      L_WLOOP) | eexact
      (L_PREC L_PLOOP) | eexact L_STATE]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_dir.L_DIR; first [eassumption | eexact L_FLAGS | eexact
            (L_WIDTH L_WLOOP)
            | eexact (L_PREC L_PLOOP) | eexact L_STATE] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_T6 : S_T6.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RBI RG_stk RG_img RG_F RG_B RR_stk RR_B ENV0 RC_stk RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK;
    @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e;
    @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt;
    @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RBI; @RG_stk; @RG_img; @RG_F; @RG_B;
    @RR_stk; @RR_B; @ENV0; @RC_stk; @RC_B]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_t6.L_T6; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_t6.L_T6; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_T5 : S_T5.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RBI RG_stk RG_img RG_F RG_B RR_stk RR_B ENV0 RC_stk RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK;
    @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e;
    @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt;
    @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RBI; @RG_stk; @RG_img; @RG_F; @RG_B;
    @RR_stk; @RR_B; @ENV0; @RC_stk; @RC_B]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_t5.L_T5; first [eassumption | eexact L_T6]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_t5.L_T5; first [eassumption | eexact L_T6] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_T4 : S_T4.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RBI RG_stk RG_img RG_F RG_B RR_stk RR_B ENV0 RC_stk RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK;
    @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e;
    @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt;
    @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RBI; @RG_stk; @RG_img; @RG_F; @RG_B;
    @RR_stk; @RR_B; @ENV0; @RC_stk; @RC_B]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_t4.L_T4; first [eassumption | eexact L_T5]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_t4.L_T4; first [eassumption | eexact L_T5] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_T3 : S_T3.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RBI RG_stk RG_img RG_F RG_B RR_stk RR_B ENV0 RC_stk RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK;
    @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e;
    @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt;
    @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RBI; @RG_stk; @RG_img; @RG_F; @RG_B;
    @RR_stk; @RR_B; @ENV0; @RC_stk; @RC_B]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_t3.L_T3; first [eassumption | eexact L_T4]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_t3.L_T3; first [eassumption | eexact L_T4] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_T2 : S_T2.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_t2.L_T2; first [eassumption | eexact L_T3]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_t2.L_T2; first [eassumption | eexact L_T3] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_T1 : S_T1.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_t1.L_T1; first [eassumption | eexact L_T2]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_t1.L_T1; first [eassumption | eexact L_T2] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_TAIL : S_TAIL.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_tail.L_TAIL; first [eassumption | eexact L_T1 | eexact L_T2]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_tail.L_TAIL; first [eassumption | eexact L_T1 | eexact
            L_T2] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_INTC2 : S_INTC2.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_intc2.L_INTC2; first [eassumption | eexact L_TAIL]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_intc2.L_INTC2; first [eassumption | eexact L_TAIL] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_INTC : S_INTC.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_intc.L_INTC; first [eassumption | eexact L_INTC2]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_intc.L_INTC; first [eassumption | eexact L_INTC2] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_DLOOP : S_DLOOP.
  Proof using RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP
    VA slots nla nlt LO GLO QHI RG_stk. ltac2:(PinC.pin_clear [@RB; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @RG_stk; @RC_stk; @RR_stk; @KH; @RG_img; @SINK]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_dloop.L_DLOOP; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_dloop.L_DLOOP; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_FMTU2 : S_FMTU2.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_fmtu2.L_FMTU2; first [eassumption | eexact L_INTC]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_fmtu2.L_FMTU2; first [eassumption | eexact L_INTC] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_FMTU : S_FMTU.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_fmtu.L_FMTU; first [eassumption | eexact L_FMTU2 | eexact L_DLOOP]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_fmtu.L_FMTU; first [eassumption | eexact L_FMTU2 | eexact
            L_DLOOP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_CV_D : S_CV_D.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply C7_6.F_printf_core_cvd.L_CV_D; first [eassumption | eexact L_FMTU]
          | intros; eapply C7_6.F_printf_core_cvd.L_CV_D; first [eassumption | eexact L_FMTU] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_CV_U : S_CV_U.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_cvu.L_CV_U; first [eassumption | eexact L_FMTU]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_cvu.L_CV_U; first [eassumption | eexact L_FMTU] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_XLOOP : S_XLOOP.
  Proof using RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP
    VA slots nla nlt LO GLO QHI RG_stk RG_img. ltac2:(PinC.pin_clear [@RB; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e;
    @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @RG_stk; @RG_img; @RC_stk; @RR_stk; @KH; @SINK]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_xloop.L_XLOOP; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_xloop.L_XLOOP; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_CV_X : S_CV_X.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RSK
    RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_cvx.L_CV_X; first [eassumption | eexact L_INTC | eexact L_XLOOP]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_cvx.L_CV_X; first [eassumption | eexact L_INTC | eexact
            L_XLOOP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_CV_S : S_CV_S.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH
    RSK RPF RBI RG_stk RG_img RG_F RG_B RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B;
    @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @HSTRN; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e;
    @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk;
    @RG_img; @RG_F; @RG_B; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_cvs.L_CV_S; first [eassumption | eexact L_TAIL]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_cvs.L_CV_S; first [eassumption | eexact L_TAIL] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_CV_FP : S_CV_FP.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP TOK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RBI RG_stk RG_img
    RG_F RG_B RR_B ENV0 RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @TOK; @RNG;
    @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0;
    @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA;
    @BS0; @KH; @RBI; @RG_stk; @RG_img; @RG_F; @RG_B; @RR_B; @ENV0; @RC_B; @RC_stk; @RR_stk]).
    first [ apply AsanPrintfWalks.C7_7.F_printf_core_cvfp.L_CV_FP; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_cvfp.L_CV_FP; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_CONV : S_CONV.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO QHI TQ HA SEP_F SEP_B HAP HVA VAHI
    BS0 KH RSK RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @HSTRN; @RNG;
    @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0;
    @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP;
    @HVA; @VAHI; @BS0; @KH; @RSK; @RPF; @RBI; @RG_stk; @RG_img; @RG_ap; @RG_va; @RG_F; @RG_B; @RG_fmt; @RR_stk; @RR_fmt;
    @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ apply C7_6.F_printf_core_conv.L_CONV; first [eassumption | eexact L_CV_D | eexact L_CV_U | eexact L_CV_X |
      eexact L_CV_S | eexact L_CV_FP]
          | intros; eapply C7_6.F_printf_core_conv.L_CONV; first [eassumption | eexact L_CV_D | eexact L_CV_U | eexact
            L_CV_X | eexact L_CV_S | eexact L_CV_FP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_HEAD : forall fuel, S_HEAD fuel.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO QHI TQ HA SEP_F SEP_B HAP HVA A0
    VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @HSTRN; @RNG;
    @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0;
    @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP;
    @HVA; @A0; @VAHI; @BS0; @KH; @RSK; @RFM; @RPF; @RBI; @RG_stk; @RG_img; @RG_ap; @RG_va; @RG_F; @RG_B; @RG_fmt;
    @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B]).
    first [ intro; apply AsanPrintfWalks.C7_7.F_printf_core_head.L_HEAD; first [eassumption | eexact L_SCAN | eexact
      L_DIR | eexact
      L_CONV | eexact L_END]
          | intros; eapply AsanPrintfWalks.C7_7.F_printf_core_head.L_HEAD; first [eassumption | eexact L_SCAN | eexact
            L_DIR | eexact
            L_CONV | eexact L_END] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_P1 : S_P1.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF LO HA A0 RG_stk RG_img RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk;
    @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0;
    @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @HA; @A0; @RG_stk; @RG_img; @RG_fmt; @RC_stk;
    @RR_stk; @KH; @GLO; @SINK]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_p1.L_P1; first [eassumption | eexact L_SCAN | eexact L_DIR | eexact
      L_EXIT1]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_p1.L_P1; first [eassumption | eexact L_SCAN | eexact L_DIR
            | eexact
            L_EXIT1] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_PRO : S_PRO.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt LO GLO QHI HA HAP HVA RG_stk RG_img. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB; @RNG; @rstk;
    @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0;
    @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @HAP; @HVA; @RG_stk; @RG_img; @RC_stk;
    @RR_stk; @KH; @SINK]).
    first [ apply AsanPrintfWalks.C7_8.F_printf_core_pro.L_PRO; first [eassumption]
          | intros; eapply AsanPrintfWalks.C7_8.F_printf_core_pro.L_PRO; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Let HS_PRO := L_PRO.
  Let HS_HEAD := L_HEAD.
  Let HS_P1 := L_P1.
  Lemma L_CORE2 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (st : St) (i : Z) (args : list parg),
      let _ := ctx_all in
      SINK m0 st -> stk asegs m0 lo q -> mem_inv asegs m0 -> bytes_at asegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      rw_cells asegs m0 AP [C8 (Z_to_bv 64 (VA + 8 * i))] -> (0 <= i)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat i) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls (length fmt) fmt args) ->
      (0 < Fp)%Z -> (Fp + 232 <= 2^64)%Z ->
      implAM RNG (printf_model OUT OUTFP fmt args) st POST
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e FPv (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 0xc2eb4) fc0 None m0 (seg_rom asegs)).
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA
    A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt
    RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT; @HSTRN;
    @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F;
    @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @GLO; @QHI; @TQ; @FRM0; @HA; @SEP_F;
    @SEP_B; @HAP; @HVA; @A0; @VAHI; @BS0; @KH; @RSK; @RFM; @RPF; @RBI; @RG_stk; @RG_img; @RG_ap; @RG_va; @RG_F; @RG_B;
    @RG_fmt; @RR_stk; @RR_fmt; @RR_B; @ENV0; @RC_stk; @RC_fmt; @RC_B; @HS_PRO; @HS_HEAD]).
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 st i args _ HS0 ST0 MI0 BY0 VAA0 SSP0 APC0 Hi AOK FPC HF0 HF1.
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO.
    unfold printf_model. ienter.
    stmt HS_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 Fp); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    pose proof FI as FI'. destruct FI' as (MI & MU & WM & _).
    assert (HS : SINK m st).
    { eapply (SFR [(q + -544, q)]%Z m0 m st HS0 MUq WM); (apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]). }
    assert (APC : rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * i))]).
    { eapply rw_cells_transport; [ | exact MUq | exact WM | cbn [disjoint_from]; simpl_sizes; lia]. exact APC0. }
    stmt (HS_HEAD (length fmt)) as NXH.
    jumpM (eapply NXH with (i := 0%Z) (cnt := 0%Z) (l := 0%Z) (k := i) (args := args));
      [ exact FI | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC
      | exact FRM0 | apply Fok_refl | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  Lemma L_CORE1 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word),
      let _ := ctx_all in
      stk asegs m0 lo q -> mem_inv asegs m0 -> bytes_at asegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      pass1_ok fmt = true ->
      evtF asegs RNG (POST1 0)
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 0) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 0xc2eb4) fc0 None m0 (seg_rom asegs)).
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF LO GLO QHI HA HAP HVA A0 RG_stk RG_img RG_fmt. ltac2:(PinC.pin_clear [@Fp; @B; @BS; @RB;
    @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F;
    @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @GLO; @QHI; @HA; @HAP; @HVA; @A0;
    @RG_stk; @RG_img; @RG_fmt; @HS_PRO; @HS_P1; @RC_stk; @RR_stk; @KH; @SINK]).
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 _ ST0 MI0 BY0 VAA0 SSP0 P1.
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO.
    stmt HS_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 0%Z); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    stmt HS_P1 as NX1.
    jump (eapply NX1; [ exact FI | eapply munch_weaken; [|exact MUq]; unfold sub_fp; cbn [outside]; intros; lia | exact LOW | exact DIG | exact PAD | exact P1 ]).
  Qed.
End PrintfCore.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Theorem printf_core_proof : forall (St : Type) (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
    (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z),
  sink_frame_stmt Fp B BS SINK -> sink_flags_stmt Fp SINK -> topok_stmt TOPOK -> out_stmt Fp B BS RB SINK TOPOK OUT ->
  strnlen_a_stmt ->
  printf_core_stmt Fp B BS RB SINK TOPOK OUT OUTFP.
Proof using . ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @TOK; @HOUT;
  @HSTRN; @RNG; @rstk; @rfmt; @ra; @gp; @tp; @F; @lo; @canary; @fmt; @VA; @slots; @HF; @LO; @GLO; @TQ; @HA; @BS0; @HAP;
  @HVA; @VAHI; @KH; @RFM; @RPF; @RBI; @RC_stk; @RR_stk; @m0; @RG_img; @A; @q; @AP]).
  intros St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN.
  intros RNG rstk rfmt ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo canary fmt VA i slots args
         HS BY HF Ha0 APC VAA Hi AOK FPC ST LO GLO SPHI TQ SSP MI FRM HA BS0 SEPF SEPB HAP HVA VAHI
         KH ENV RCS RSlo RShi RCF RFM RPF RCB RBI RGstk RGimg RGap RGva RGF RGB RGfmt RRS RRF RRB.
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  pose proof (@L_CORE2 St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN RNG rstk rfmt ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                      (bv_unsigned a1) fmt (bv_unsigned a2) VA slots a3 a4 HF LO GLO SPHI TQ FRM HA SEPF SEPB HAP HVA (proj1 Ra1) VAHI BS0
                      KH (conj RSlo RShi) RFM RPF RBI RGstk RGimg RGap RGva RGF RGB RGfmt RRS RRF RRB ENV RCS RCF RCB
                      t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 st i args HS ST MI BY VAA SSP APC Hi AOK FPC) as C.
  cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
  eapply implAM_mono.
  { apply C; unfold PC_DEPTH, GLOBALS_TOP, zlength in *; lia. }
  cbv beta. intros r st' ms' P. unfold POST, W in P. unfold printf_core_post, SR.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & apv & m' & -> & MU & WM & MI' & FRM' & FOK & ST' & HS' & SSP' & APC' & Hr).
  exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', apv, m'.
  rewrite Z_to_bv_bv_unsigned.
  repeat (split; [assumption || reflexivity|]). exact Hr.
Qed.
Theorem printf_core1_proof : printf_core1_stmt.
Proof using . ltac2:(PinC.pin_clear [@RNG; @rstk; @rfmt; @ra; @gp; @tp; @F; @lo; @canary; @fmt; @HF; @LO; @GLO; @HA;
  @HAP; @KH; @RFM; @RPF; @RC_stk; @RR_stk; @m0; @RG_img; @slots; @A; @SINK; @q; @AP]).
  intros RNG rstk rfmt ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo canary fmt
         BY HF P1 Ha0 ST LO GLO SPHI SSP MI HA HAP A2HI KH ENV RCS RSlo RShi RCF RFM RPF RGstk RGimg RGfmt RGap RRS RRF.
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in LO, GLO, HA.
  pose proof (@L_CORE1 860240 68781 0 rfmt RNG rstk rfmt ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                      (bv_unsigned a1) fmt (bv_unsigned a2) (bv_unsigned a2 + 8)%Z [] a3 a4 HF
                      ltac:(unfold PC_DEPTH; lia) ltac:(unfold GLOBALS_TOP; lia) SPHI HA HAP ltac:(lia) (proj1 Ra1)
                      RGstk RGimg RGfmt
                      t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 ST MI BY) as C.
  cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
  eapply evtF_mono.
  { apply C; [ | exact SSP | exact P1 ]. unfold va_area. cbn [u64s map concat]. apply bytes_at_nil; lia. }
  cbv beta. intros ms' P. unfold POST1 in P. unfold printf_core1_post.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SSP').
  exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, m'.
  rewrite Z_to_bv_bv_unsigned.
  repeat (split; [assumption || reflexivity|]). exact SSP'.
Qed.
End CANSEC1.
End F_printf_core.
Module F_vfprintf_stdout.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio StdioAnd5More.Driver.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface_general2And3More.C8_Iface_general2.Stdio_kit C7_Iface.Stdio_kit.
Import F_stdio_writeAnd3More.F_syscalls.
Import C7_2.F_syscalls.
Import F_stdio_writeAnd3More.StdioFiles MonadFAndAProto.MonadF.
Import C7_2.MonadF C7_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Strnlen_iface.
Import C7_2.Printf_outsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  AsanStatementsAndOutput.F_printf_iface.
Import C7_3.F_printf_core_common AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_stdio_exit
  PrintfCoreKit_general.PCore
  C7_9.F_printf_core C7_2.F_vfprintf.
Import Printf_piecesAnd4More.Printf_pieces Printf_piecesAnd4More.Printf_fmts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Import C7_2.Stdio_kit2.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Import WalkAndLiaTier0U.LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import AD_main_C_generalAnd6More.AD_main_C_general.AD_diag.
Ltac ienter := C7_9_general.F_vfprintf_stdout.ienter_with (@implAM) (@implAM_from_evt).
Ltac ileave := C7_9_general.F_vfprintf_stdout.ileave_with (@implAM).
Ltac zs_canary := C7_9_general.F_vfprintf_stdout.zs_canary_with asegs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Import C7_9_general.F_vfprintf_stdout.
Section CANSEC1.
Context {rc : runConstT}.
Lemma sx32_mod128 : forall w : word, bv_unsigned (sx32 w) mod 128 = bv_unsigned w mod 128.
Proof using . ltac2:(PinC.pin_clear []).
  intros w. unfold sx32. rewrite unsigned_lit_wrap, swrap32_eq. pose proof (bv_unsigned_in_range 64 w) as R.
  unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z in R. change (2^64)%Z with 18446744073709551616%Z.
  rewrite <- (mod_128_of_32 (bv_unsigned w)). change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma flags_noerr_nowr : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.
Lemma flags_noerr_104 : forall (flags : word), Z.land (bv_unsigned flags) 72 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 104 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 104) with 72.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. exact H.
Qed.
Lemma flags_olderr_72 : forall (flags2 flags : word), Z.land (bv_unsigned flags2) 104 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32)) 72 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros flags2 flags H. rewrite Z.land_lor_distr_l. rewrite <- (Z.land_assoc _ 32 72). change (Z.land 32 72) with 0. rewrite Z.land_0_r, Z.lor_0_r.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. revert H. apply land_sub_mask. reflexivity.
Qed.
Section StdoutSinkProofs.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Let SINK := SINK_stdout (St:=St) get_so.
  Lemma stdout_sink_frame : sink_frame_stmt RSTDOUT RSTDOUT_BUF 1024 SINK.
  Proof using get_so.
    unfold sink_frame_stmt. intros W m m' st (ACT & flags & mode & tail & bufbytes & FC & FL & BUF & PFX & LEN) MU WM D1 D2.
    split; [exact ACT|]. exists flags, mode, tail, bufbytes.
    split; [|split; [exact FL | split; [| split; [exact PFX | exact LEN]]]].
    - eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size file_cells csize Nat.add]; lia | cbn [cells_size file_cells csize Nat.add]; lia].
    - eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
  Qed.
  Lemma file_cells_flags_byte : forall m A flags wend wpos wbase writefn buf bufsize fd mode lbf tail,
    rw_cells asegs m A (file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
    rw_cells asegs m A [CB 1 [Z_to_bv 8 (bv_unsigned flags)]].
  Proof using .
    intros until tail. intros FC. unfold file_cells in FC.
    apply (proj1 (rw_cells_app asegs m A [_] _)) in FC. destruct FC as [F0 _].
    pose proof (rw_cells_recast3 m A _ [CB 1 [Z_to_bv 8 (bv_unsigned flags)]; CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned flags) 8))] F0
                  ltac:(cbn; repeat split) ltac:(reflexivity)) as F1.
    apply (proj1 (rw_cells_app asegs m A [_] _)) in F1. exact (proj1 F1).
  Qed.
  Lemma stdout_sink_flags : sink_flags_stmt RSTDOUT SINK.
  Proof using get_so.
    unfold sink_flags_stmt. intros m st (ACT & flags & mode & tail & bufbytes & FC & FL & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_low by lia. eapply land_sub_mask; [|exact FL]. reflexivity.
  Qed.
End StdoutSinkProofs.
Section Stdout.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis GS : forall x so, get_so (set_so so x) = so.
  Hypothesis SS : forall x so so', set_so so' (set_so so x) = set_so so' x.
  Hypothesis FWX : fwritex_stdout_stmt.
  Hypothesis HSTRN : strnlen_a_stmt.
  Let OUT := stdout_fwritex get_so set_so.
  Let SINK := SINK_stdout (St:=St) get_so.
  Definition vfprintf_stdout_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary.
  Definition vfprintf_stdout_stmt : Prop :=
    forall RNG (rstk rfmt : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDOUT -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stdout_file m (get_so st) ->
      bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDOUT RSTDOUT_BUF 1024 RNG m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk asegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> q <= r_hi rstk ->
      rclean m rfmt -> inreg rfmt A (zlength fmt) -> inreg rfmt Symbols.Asan.Sec.s_rodata_p9cd 9 ->
      rclean m RBstdout ->
      rng RNG lo (q - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) ->
      rrng RNG rstk -> rrng RNG rfmt -> rrng RNG RBstdout ->
      implAM RNG (stdout_towrite get_so set_so ;;; outsk OUT ps (mret tt)) st
        (vfprintf_stdout_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 Symbols.Asan.s_vfprintf) fc None m (seg_rom asegs)).
  Theorem vfprintf_stdout_proof : vfprintf_stdout_stmt.
  Proof using FWX GS SS HSTRN.
    unfold vfprintf_stdout_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI
           KH ENV RCS RSlo RShi RCF RFM RPF RCB RGstk RGimg RGva RRS RRF RRB.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    assert (RGfmt : rng RNG A (Z.of_nat (length fmt))) by (eapply rng_sub'; [exact RGimg | unfold zlength in *; lia]).
    assert (RGF : rng RNG RSTDOUT 232) by (eapply rng_sub'; [exact RGimg | lia]).
    assert (RGB : rng RNG RSTDOUT_BUF 1024) by (eapply rng_sub'; [exact RGimg | lia]).
    assert (RBI : inreg RBstdout RSTDOUT_BUF 1024) by (unfold inreg, RBstdout; cbn; lia).
    assert (AW : appW [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z) by solve_appW.
    assert (AS : ashsafe [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z) by solve_ashsafe.
    assert (AW1 : appW [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)]%Z) by solve_appW.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & PFX & BLEN & INACT). unfold file_cells in FC.
    pose proof (rw_CB_length _ _ _ _ BUF) as LBB.
    unfold stdout_towrite, upd_so. apply implAM_upd_l.
    apply (printf_model_outsA OUT (OUTFP_stdout (St:=St)) RNG fmt args ps r (fun _ => mret tt) _ _ _ PP).
    ienter.
    carve_frame 104%nat ST. rename FR into FRhi.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -352) (bv_unsigned sp + -104) ST ltac:(lia)) as [ST' STP]. clear ST. rename ST' into ST.
    carve_frame 16%nat ST. rename FR into FRlo.
    do 12 zs. do 14 zs.
    lazymatch type of STP with stk _ ?mm _ _ =>
      destruct (stk_carve asegs mm (bv_unsigned sp + -352) (bv_unsigned sp + -104) 248 STP ltac:(lia)) as [_ [jB FRb]] end.
    replace (bv_unsigned sp + -104 - Z.of_nat 248)%Z with (bv_unsigned sp + -352)%Z in FRb by lia.
    lazymatch type of FRlo with rw_cells _ ?mm _ ?cl => lazymatch type of FRhi with rw_cells _ _ _ ?ch =>
      assert (FR : rw_cells asegs mm (bv_unsigned sp + -368) (cl ++ ([CB 248 jB] ++ ch)))
        by (apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRlo|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -368 + Z.of_nat 16)%Z with (bv_unsigned sp + -352)%Z by lia;
            apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRb|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -352 + Z.of_nat 248)%Z with (bv_unsigned sp + -104)%Z by lia; exact FRhi) end end.
    cbn [app] in FR. clear FRlo FRb FRhi.
    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1.
    pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS1. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF1.
    eapply evtF_cut.
    { eapply (PC1 RNG rstk rfmt); rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia
        | exact KH | exact ENV1 | exact RCS1 | lia | lia | exact RCF1 | exact RFM | exact RPF
        | eapply rng_sub'; [exact RGstk | lia] | exact RGimg | exact RGfmt | eapply rng_sub'; [exact RGstk | lia] | exact RRS | exact RRF ]. }
    clear ENV1 RCS1 RCF1.
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit. zs. zs. zs.
    destruct (so_active (get_so st)) eqn:ACT.
    -
      if_lit. cbv beta iota in FC.
      zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof St RSTDOUT RSTDOUT_BUF 1024 RBstdout SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS) HSTRN) as PC2.
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2.
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2.
      pose proof (rclean_transport _ _ _ _ RCB MU WM AW) as RCB2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implAM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt) (RNG := RNG) (rstk := rstk) (rfmt := rfmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try exact I.
        all: try first [ exact ENV2 | exact RCS2 | exact RCF2 | exact RCB2 | exact RFM | exact RPF | exact RBI | exact RGimg | exact RGva | exact RGF | exact RGB | exact RGfmt
                       | exact RRS | exact RRF | exact RRB
                       | lazymatch goal with |- rng _ _ _ => eapply rng_sub'; [exact RGstk | lia] end ].
        all: try lazymatch goal with
                 | |- (_ <= _ < _)%Z => lia | |- (_ <= _ <= _)%Z => lia | |- (_ < _ < _)%Z => lia
                 | |- (_ < _ <= _)%Z => lia | |- (_ <= _)%Z => lia | |- (_ < _)%Z => lia | |- (_ >= _)%Z => lia
                 | |- (_ > _)%Z => lia | |- @eq Z _ _ => lia | |- (_ <> _)%Z => lia
                 | |- (_ <= _)%nat => lia | |- (_ < _)%nat => lia | |- _ \/ _ => lia end.
        - unfold SINK, SINK_stdout. rewrite GS, ACT. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode, tail, bufbytes.
          split; [unfold file_cells; exact FC|]. split; [exact FL'|]. split; [exact BUF|]. split; [exact PFX | exact BLEN].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1 | exact WM | exact AW1].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - exact FRM. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1 ENV2 RCS2 RCF2 RCB2.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
      apply implAM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs_canary. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.
      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.
      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells asegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evtF_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
    -
      if_lit. cbv beta iota in FC. zs. zs. zs.
      pose proof towrite_proof as TW. unfold towrite_stmt in TW.
      eapply evtF_cut.
      { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption | exact RGF ].
        rewrite unsigned_lit; [apply flags_noerr_nowr; exact FL72|].
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      cbv beta. intros ms' P. clear TW.
      destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
      rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
      fix_ret.
      zs. if_lit. zs. zs. zs. zs. zs. zs.
      apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FR. destruct FR as [APC FR]. cbn [cells_size csize Nat.add app] in FR.
      replace (bv_unsigned sp + -368 + Z.of_nat 8) with (bv_unsigned sp + -360) in FR by lia.
      ileave.
      pose proof (printf_core_proof St RSTDOUT RSTDOUT_BUF 1024 RBstdout SINK TOPOK_none OUT (OUTFP_stdout (St:=St))
                    (stdout_sink_frame get_so) (stdout_sink_flags get_so) topok_none (FWX St get_so set_so GS SS) HSTRN) as PC2.
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2.
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2.
      pose proof (rclean_transport _ _ _ _ RCB MU WM AW) as RCB2.
      unfold printf_core_stmt in PC2.
      assert (FL' : Z.land (bv_unsigned (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583))) 104 = 0).
      { rewrite unsigned_lit. apply flags_noerr_104. exact FL72.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
        unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
      eapply implAM_bind.
      { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt) (RNG := RNG) (rstk := rstk) (rfmt := rfmt);
          clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
        all: try exact I.
        all: try first [ exact ENV2 | exact RCS2 | exact RCF2 | exact RCB2 | exact RFM | exact RPF | exact RBI | exact RGimg | exact RGva | exact RGF | exact RGB | exact RGfmt
                       | exact RRS | exact RRF | exact RRB
                       | lazymatch goal with |- rng _ _ _ => eapply rng_sub'; [exact RGstk | lia] end ].
        all: try lazymatch goal with
                 | |- (_ <= _ < _)%Z => lia | |- (_ <= _ <= _)%Z => lia | |- (_ < _ < _)%Z => lia
                 | |- (_ < _ <= _)%Z => lia | |- (_ <= _)%Z => lia | |- (_ < _)%Z => lia | |- (_ >= _)%Z => lia
                 | |- (_ > _)%Z => lia | |- @eq Z _ _ => lia | |- (_ <> _)%Z => lia
                 | |- (_ <= _)%nat => lia | |- (_ < _)%nat => lia | |- _ \/ _ => lia end.
        - unfold SINK, SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [reflexivity|].
          exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, bufbytes.
          change (zlength (@nil Z)) with 0. rewrite Z.add_0_r.
          split; [exact FCt|]. split; [exact FL'|]. split; [exact BUF|]. split; [reflexivity | lia].
        - exact BY.
        - exact HF.
        - reflexivity.
        - replace (VA + 8 * 0) with VA by lia. exact APC.
        - exact VAA.
        - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1 | exact WM | exact AW1].
        - rewrite FPC. apply Forall_nil.
        - exact STc.
        - split; [exact SSP1 | exact SSP2].
        - assumption.
        - exact FRM. }
      cbv beta. intros r' st' ms' P. clear PC2 MU1 ENV2 RCS2 RCF2 RCB2.
      unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
      destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
      unfold SR in MUc. cbn [app] in MUc.
      lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
      apply implAM_ret. fix_ret.
      destruct SNK3 as (ACT3 & flags2 & mode2 & tail2 & bufbytes2 & FC3 & FL3 & BUF3 & PFX3 & BLEN3). unfold file_cells in FC3.
      clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
      zs. zs. zs. if_lit.
      zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
      zs_canary. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
      do 9 zs.
      replace (Z.land (bv_unsigned (sx32 flags2)) 32) with 0
        by (rewrite land_low7, sx32_mod128, <- land_low7 by lia; symmetry; revert FL3; apply land_sub_mask; reflexivity).
      change (Z.b2z (0 <? 1) + -1) with 0. change (Z.land (bv_swrap 32 0) 18446744073709551615) with 0.
      rewrite land_W64_small by (unfold INT_MAX in Hr; lia). rewrite Z.lor_0_l.
      lazymatch goal with AP : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, FR : rw_cells _ ?mm (bv_unsigned sp + -360)%Z ?rest |- _ =>
        assert (FALL : rw_cells asegs mm (bv_unsigned sp + -368) ([C8 apv] ++ rest));
        [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact AP|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
        | clear AP FR ] end.
      cbn [app] in FALL.
      release_frame FALL ST3 (bv_unsigned sp).
      apply evtF_done. unfold vfprintf_stdout_post. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [exact ST3|].
      split.
      { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags2)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode2, tail2, bufbytes2.
        rewrite ACT3. split; [unfold file_cells; exact FC3|].
        split; [| split; [exact BUF3 | split; [exact PFX3 | split; [exact BLEN3 | intros; discriminate]]]].
        rewrite unsigned_lit; [apply flags_olderr_72; exact FL3|].
        pose proof (bv_unsigned_in_range 64 (sx32 flags2)) as R1. pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R2.
        unfold bv_modulus in R1, R2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R1, R2.
        pose proof (Z_land_range (bv_unsigned (sx32 flags)) 32).
        split; [apply Z.lor_nonneg; lia|].
        apply (lor_lt_pow2 _ _ 64); lia. }
      split; [exact SSP1 | exact SSP2].
  Qed.
End Stdout.
Lemma stdout_file_stk : forall m m' so lo hi, stdout_file m so -> munch [(lo, hi)] m m' -> wmono asegs m m' -> GLOBALS_TOP <= lo -> stdout_file m' so.
Proof using . ltac2:(PinC.pin_clear []).
  unfold GLOBALS_TOP.
  intros m m' so lo hi (flags & mode & tail & bufbytes & FC & FL & BUF & PFX & LEN & INACT) MU WM Hlo.
  exists flags, mode, tail, bufbytes. split; [|split; [exact FL | split; [| split; [exact PFX | split; [exact LEN | exact INACT]]]]].
  - eapply rw_cells_transport; [exact FC | exact MU | exact WM | cbn [disjoint_from cells_size file_cells csize Nat.add]; lia].
  - eapply rw_cells_transport; [exact BUF | exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; lia].
Qed.
End CANSEC1.
End F_vfprintf_stdout.
Module F_vfprintf_stderr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio StdioAnd5More.Driver.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface_general2And3More.C8_Iface_general2.Stdio_kit C7_Iface.Stdio_kit.
Import F_stdio_writeAnd3More.F_syscalls.
Import C7_2.F_syscalls.
Import F_stdio_writeAnd3More.StdioFiles MonadFAndAProto.MonadF.
Import C7_2.MonadF C7_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Strnlen_iface.
Import C7_2.Printf_outsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  AsanStatementsAndOutput.F_printf_iface.
Import C7_3.F_printf_core_common AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_stdio_exit
  PrintfCoreKit_general.PCore
  C7_9.F_printf_core C7_2.F_vfprintf.
Import Printf_piecesAnd4More.Printf_pieces Printf_piecesAnd4More.Printf_fmts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import ITreeA.
Import C7_9_general.F_vfprintf_stdout C7_9.F_vfprintf_stdout C8_2_general.Printf_bridge C7_2.Printf_bridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Import C7_2.Stdio_kit2.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Import WalkAndLiaTier0U.LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import AD_main_C_generalAnd6More.AD_main_C_general.AD_diag.
Ltac ienter := C7_9_general.F_vfprintf_stdout.ienter_with (@implAM) (@implAM_from_evt).
Ltac ileave := C7_9_general.F_vfprintf_stdout.ileave_with (@implAM).
Ltac zs_canary := C7_9_general.F_vfprintf_stdout.zs_canary_with asegs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Import C7_9_general.F_vfprintf_stderr.
Section CANSEC1.
Context {rc : runConstT}.
Section StderrSinkProofs.
  Context {St : Type}.
  Variable B : Z.
  Let SINK := SINK_stderr (St:=St) B.
  Lemma stderr_sink_frame : sink_frame_stmt RSTDERR B 80 SINK.
  Proof using .
    unfold sink_frame_stmt. intros W m m' [buf st] (flags & mode & tail & rest & FC & FL32 & FL8 & BUF & LEN & BHI & BLO) MU WM D1 D2.
    exists flags, mode, tail, rest.
    split; [|split; [exact FL32 | split; [exact FL8 | split; [| split; [exact LEN | split; [exact BHI | exact BLO]]]]]].
    - eapply rw_cells_transport; [exact FC | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D1 | lia | cbn [cells_size file_cells csize Nat.add]; lia | cbn [cells_size file_cells csize Nat.add]; lia].
    - eapply rw_cells_transport; [exact BUF | exact MU | exact WM |].
      eapply Forall_disjoint_from; [exact D2 | lia | cbn [cells_size csize Nat.add]; lia | cbn [cells_size csize Nat.add]; lia].
  Qed.
  Lemma stderr_sink_flags : sink_flags_stmt RSTDERR SINK.
  Proof using B.
    unfold sink_flags_stmt. intros m [buf st] (flags & mode & tail & rest & FC & FL32 & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_low by lia. exact FL32.
  Qed.
End StderrSinkProofs.
Lemma sflags_noerr_8 : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. apply flags40_8. exact H.
Qed.
Lemma sflags_noerr_32 : forall (flags : word),
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 32 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros flags. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 32) with 0. apply Z.land_0_r.
Qed.
Lemma sflags_olderr0 : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 -> Z.land (bv_unsigned (sx32 flags)) 32 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros flags H. rewrite land_low7, sx32_mod128, <- land_low7 by lia. apply
  flags40_32. exact H. Qed.
Lemma sflags_final_40 : forall (flags2 : word), Z.land (bv_unsigned flags2) 32 = 0 -> Z.land (bv_unsigned flags2) 8 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) 0) 40 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros flags2 H32 H8. rewrite Z.lor_0_r. rewrite land_low7, sx32_mod128, <- land_low7 by lia.
  replace 40 with (Z.lor 32 8) by reflexivity. rewrite Z.land_lor_distr_r, H32, H8. reflexivity.
Qed.
Section Stderr.
  Context {St : Type}.
  Hypothesis FWE : fwritex_stderr_stmt.
  Hypothesis FLS : stdio_write_flush_stmt.
  Hypothesis HSTRN : strnlen_a_stmt.
  Definition vfprintf_stderr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : St -> machine_state -> Prop :=
    fun st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stderr_wfile m'
      /\ ssp_cells m' canary.
  Definition vfprintf_stderr_stmt : Prop :=
    forall RNG (rstk rfmt : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stderr_wfile m ->
      bytes_at asegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDERR (q - 352) 80 RNG m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk asegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> q <= r_hi rstk ->
      rclean m rfmt -> inreg rfmt A (zlength fmt) -> inreg rfmt Symbols.Asan.Sec.s_rodata_p9cd 9 ->
      rng RNG lo (q - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng0 RNG ->
      rrng RNG rstk -> rrng RNG rfmt ->
      implAM RNG (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 Symbols.Asan.s_vfprintf) fc None m (seg_rom asegs)).
  Theorem vfprintf_stderr_proof : vfprintf_stderr_stmt.
  Proof using FLS FWE HSTRN.
    unfold vfprintf_stderr_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI
           KH ENV RCS RSlo RShi RCF RFM RPF RGstk RGimg RGva RG0 RRS RRF.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    assert (RGfmt : rng RNG A (Z.of_nat (length fmt))) by (eapply rng_sub'; [exact RGimg | unfold zlength in *; lia]).
    assert (RGF : rng RNG RSTDERR 232) by (eapply rng_sub'; [exact RGimg | lia]).
    assert (AW : appW [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z) by solve_appW.
    assert (AS : ashsafe [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z) by solve_ashsafe.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    apply (printf_model_outsA OUT_stderr (OUTFP_stderr (St:=St)) RNG fmt args ps r (fun _ => FLUSH_stderr) _ _ _ PP).
    match goal with |- implAM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    carve_frame 104%nat ST. rename FR into FRhi.
    destruct (stk_split asegs _ lo (bv_unsigned sp + -352) (bv_unsigned sp + -104) ST ltac:(lia)) as [ST' STP]. clear ST. rename ST' into ST.
    carve_frame 16%nat ST. rename FR into FRlo.
    do 12 zs. do 14 zs.
    lazymatch type of STP with stk _ ?mm _ _ =>
      destruct (stk_carve asegs mm (bv_unsigned sp + -352) (bv_unsigned sp + -104) 248 STP ltac:(lia)) as [_ [jB FRb]] end.
    replace (bv_unsigned sp + -104 - Z.of_nat 248)%Z with (bv_unsigned sp + -352)%Z in FRb by lia.
    lazymatch type of FRlo with rw_cells _ ?mm _ ?cl => lazymatch type of FRhi with rw_cells _ _ _ ?ch =>
      assert (FR : rw_cells asegs mm (bv_unsigned sp + -368) (cl ++ ([CB 248 jB] ++ ch)))
        by (apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRlo|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -368 + Z.of_nat 16)%Z with (bv_unsigned sp + -352)%Z by lia;
            apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRb|]; cbn [cells_size csize Nat.add];
            replace (bv_unsigned sp + -352 + Z.of_nat 248)%Z with (bv_unsigned sp + -104)%Z by lia; exact FRhi) end end.
    cbn [app] in FR. clear FRlo FRb FRhi.
    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1.
    pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS1. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF1.
    eapply evtF_cut.
    { eapply (PC1 RNG rstk rfmt); rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | lia | lia | lia
        | exact KH | exact ENV1 | exact RCS1 | lia | lia | exact RCF1 | exact RFM | exact RPF
        | eapply rng_sub'; [exact RGstk | lia] | exact RGimg | exact RGfmt | eapply rng_sub'; [exact RGstk | lia] | exact RRS | exact RRF ]. }
    clear ENV1 RCS1 RCF1.
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit.
    do 10 zs.
    pose proof towrite_proof as TW. unfold towrite_stmt in TW.
    eapply evtF_cut.
    { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption | exact RGF ].
      rewrite unsigned_lit; [apply sflags_noerr_8; exact FL40|].
      pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    cbv beta. intros ms' P. clear TW.
    destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
    rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
    fix_ret.
    zs. if_lit. do 6 zs.
    set (B := bv_unsigned sp + -352) in *.
    match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
    apply (rw_cells_split_CB asegs _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8)%Z with B in BUFc by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 80)%Z with (bv_unsigned sp + -272)%Z in FRv by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8)%Z with (bv_unsigned sp + -360)%Z in AP2 by lia.
    match type of BUFc with rw_cells _ _ _ [CB 80 ?b] => set (jb := b) in BUFc end. clearbody jb.
    match type of FRv with rw_cells _ _ _ (CB 168 ?b :: _) => set (jn := b) in FRv end. clearbody jn.
    pose proof (rw_CB_length _ _ _ _ BUFc) as LJB.
    replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * 0)) in APC by (f_equal; lia).
    ileave.
    pose proof (printf_core_proof (list Z * St) RSTDERR B 80 rstk (SINK_stderr B) TOPOK_none OUT_stderr (OUTFP_stderr (St:=St))
                  (stderr_sink_frame B) (stderr_sink_flags B) (topok_none) (FWE St B rstk) HSTRN) as PC2.
    pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2.
    pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2. pose proof (rclean_transport _ _ _ _ RCF MU WM AW) as RCF2.
    assert (RBI : inreg rstk B 80) by (unfold inreg; subst B; lia).
    unfold printf_core_stmt in PC2.
    assert (FR3 : 0 <= Z.land (bv_unsigned (sx32 flags)) 18446744073709551583 < 2^64).
    { pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    eapply implAM_bind.
    { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt) (RNG := RNG) (rstk := rstk) (rfmt := rfmt);
        clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
      all: try exact I.
      all: try first [ exact ENV2 | exact RCS2 | exact RCF2 | exact RFM | exact RPF | exact RBI | exact RGimg | exact RGva | exact RGF | exact RGfmt
                     | exact RRS | exact RRF
                     | lazymatch goal with |- rng _ _ _ => eapply rng_sub'; [exact RGstk | lia] end ].
      all: try lazymatch goal with
               | |- (_ <= _ < _)%Z => lia | |- (_ <= _ <= _)%Z => lia | |- (_ < _ < _)%Z => lia
               | |- (_ < _ <= _)%Z => lia | |- (_ <= _)%Z => lia | |- (_ < _)%Z => lia | |- (_ >= _)%Z => lia
               | |- (_ > _)%Z => lia | |- @eq Z _ _ => lia | |- (_ <> _)%Z => lia
               | |- (_ <= _)%nat => lia | |- (_ < _)%nat => lia | |- _ \/ _ => lia end.
      - unfold SINK_stderr. cbn [fst].
        exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, jb.
        change (zlength (@nil Z)) with 0. rewrite Z.add_0_r. cbn [zb map app].
        split; [exact FCt|]. rewrite unsigned_lit by lia.
        split; [apply sflags_noerr_32|]. split; [apply sflags_noerr_8; exact FL40|]. split; [exact BUFc|].
        unfold zlength. rewrite LJB. unfold GLOBALS_TOP. subst B. lia.
      - exact BY.
      - exact HF.
      - reflexivity.
      - exact APC.
      - exact VAA.
      - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1 | exact WM | exact AW].
      - rewrite FPC. apply Forall_nil.
      - exact STc.
      - split; [exact SSP1 | exact SSP2].
      - assumption.
      - exact FRM. }
    cbv beta. intros r' [buf3 st3] ms' P. clear PC2 MU1 ENV2 RCS2 RCF2.
    unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
    unfold SR in MUc. cbn [app] in MUc.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
    ienter. fix_ret.
    pose proof SNK3 as SNK3'. destruct SNK3' as (flags2 & mode2 & tail2 & rest2 & FC3 & FL32 & FL8 & BUF3 & LEN3 & BHI3 & BLO3). cbn [fst] in FC3, BUF3, LEN3.
    unfold file_cells in FC3.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    zs. zs. zs. if_lit.
    zs. zs. zs. zs. zs.
    ileave. unfold FLUSH_stderr, implAM. cbv beta iota.
    pose proof (FLS St B) as FL. unfold stdio_write_flush_stmt in FL.
    match goal with H : stk _ ?mm lo (bv_unsigned sp + -368)%Z |- _ => destruct (stk_split _ _ _ (bv_unsigned sp + -368 - 2368) _ H ltac:(lia)) as [ST4a ST4b]; clear H end.
    eapply implF_ebind.
    { unfold implAM in FL.
      eapply FL with (lo := bv_unsigned sp + -368 - 2368) (canary := canary) (RNG := RNG); clear FL; rewrite ?unsigned_lit by lia; unfold OUT_DEPTH, GLOBALS_TOP.
      all: try first [ exact RGimg | exact RG0 | lazymatch goal with |- rng _ _ _ => eapply rng_sub'; [exact RGstk | lia] end ].
      all: try lazymatch goal with
               | |- (_ <= _ < _)%Z => lia | |- (_ <= _ <= _)%Z => lia | |- (_ < _ < _)%Z => lia
               | |- (_ < _ <= _)%Z => lia | |- (_ <= _)%Z => lia | |- (_ < _)%Z => lia | |- (_ >= _)%Z => lia
               | |- (_ > _)%Z => lia | |- @eq Z _ _ => lia | |- (_ <> _)%Z => lia
               | |- (_ <= _)%nat => lia | |- (_ < _)%nat => lia | |- _ \/ _ => lia end.
      - exact SNK3.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact ST4b.
      - split; [exact SSP1 | exact SSP2].
      - assumption. }
    cbv beta. intros [[] st4] RNG' ms' [ERNG P]. subst RNG'.
    unfold stdio_write_flush_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & m4 & -> & MUc & WMc & MI4 & ST4b' & SNK4 & SSP4).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m4 MUc WMc; clear MUc WMc end.
    apply implAM_retF. cbn [fst snd]. fix_ret.
    cbn [fst snd] in SNK4 |- *. clear SNK3 FL.
    destruct SNK4 as (flags4 & mode4 & tail4 & rest4 & FC4 & FL32' & FL8' & BUF4 & LEN4 & _ & _). cbn [fst snd] in FC4, BUF4, LEN4.
    unfold file_cells in FC4. change (zlength (@nil Z)) with 0 in FC4. rewrite Z.add_0_r in FC4.
    clear SSP1 SSP2. destruct SSP4 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    do 9 zs.
    zs. zs. zs. zs. zs. zs. zs. zs. if_lit.
    zs_canary. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 9 zs.
    match goal with H : stk _ ?mm lo (bv_unsigned sp + -368 - 2368)%Z, H' : stk _ ?mm (bv_unsigned sp + -368 - 2368)%Z _ |- _ =>
      pose proof (stk_merge _ _ _ _ _ H H' ltac:(lia)) as ST5; clear H H' end.
    pose proof (rw_CB_length _ _ _ _ BUF4) as LB4.
    lazymatch goal with A1 : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, A2 : rw_cells _ ?mm (bv_unsigned sp + -360)%Z _,
                        BU : rw_cells _ ?mm B [CB 80 ?bb], FR : rw_cells _ ?mm (bv_unsigned sp + -272)%Z ?rest |- _ =>
      assert (FALL : rw_cells asegs mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB 80 bb] ++ rest));
      [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact A1|];
        apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact A2 | lia] |];
        apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact BU | subst B; lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
      | clear A1 A2 BU FR ] end.
    cbn [app] in FALL.
    release_frame FALL ST5 (bv_unsigned sp).
    apply evtF_done. subst QQ. cbn [epost fst snd]. unfold vfprintf_stderr_post. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [exact ST5|].
    split.
    { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags4)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode4, 0, 0, tail4.
      split; [unfold file_cells; exact FC4|].
      rewrite (sflags_olderr0 flags FL40). rewrite unsigned_lit; [apply sflags_final_40; [exact FL32' | exact FL8']|].
      rewrite Z.lor_0_r. pose proof (bv_unsigned_in_range 64 (sx32 flags4)) as R4. unfold bv_modulus in R4. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R4. lia. }
    split; [exact SSP1 | exact SSP2].
  Qed.
End Stderr.
End CANSEC1.
End F_vfprintf_stderr.
Module F_sysconf30.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac InitMem.
Import RegsEquivAnd2More.Image
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_Iface.FsKit.
Import STRW_memsetAndRunDraw.RunDraw.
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
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= solve_load_g.
Local Ltac solve_store ::= solve_store_g.
End F_sysconf30.
Module I_printf_common.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  Stdio_pureAndMM_syscalls.
Import StrFun Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.ShadowTac.
Import C7_6.F_irt C7_2.F_rip C7_6.I_printf_lib.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import AsanS
  _ZN11__sanitizer15internal_strlenEPKc_c
  _ZN11__sanitizer15internal_strchrEPKci_c __sanitizer_internal_memset_c _ZL21format_get_value_sizecPKcb_c
  __asan_region_is_poisoned_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require LinkLib Rec_Asan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P5t.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
Local Ltac mem_after_store ::= P5t_general.P5pc_2.mem_after_store_of_P5pc_2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::=
  C7_1.Defaults_ShadowTac.acc_facts_default B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(** The build's facts for the walk of printf_common: its code lists and read-only data, the image's extent. *)
Lemma lk_ok : P5t.pc_okb asegs Rec_Asan.rec (Symbols.Asan.Sec.s_rodata + 0x118) (Symbols.Asan.Sec.s_rodata + 0x5631)
  (Symbols.Asan.Sec.s_rodata + 0xc007) (Symbols.Asan.Sec.s_rodata + 0x6762) (Symbols.Asan.Sec.s_rodata + 0x41e8)
  (Symbols.Asan.Sec.s_rodata + 0xa5e3) (Symbols.Asan.Sec.s_rodata + 0x526) (Symbols.Asan.Sec.s_rodata + 0x3ae1)
  (Symbols.Asan.Sec.s_rodata + 0x6702) (Symbols.Asan.Sec.s_rodata + 0x2762) (Symbols.Asan.Sec.s_rodata + 0xdb76) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lk_img : (AsanS.img_hi asegs - AsanS.img_lo asegs =? 0x66e000)%Z = true.
Proof. vm_compute. reflexivity. Qed.
Local Ltac lk_lits H :=
  repeat match type of H with context [@BV 64 ?z ?p] => rewrite (LinkLib.bv64_lit z p) in H end.
Import C7_9_general.I_printf_common.
Section CANSEC1. Context {rc : runConstT}.
(** The callees' contracts, from this build's lemmas. *)
Lemma lk_istrlen : istrlen.istrlen_c asegs Rec_Asan.rec.
Proof. unfold istrlen.istrlen_c. rewrite ?(proj1 (Z.eqb_eq _ _) lk_img). pose proof (@istrlen_spec) as H. lk_lits H.
  first [exact H | exact (H rc)]. Qed.
Lemma lk_istrchr : istrchr.istrchr_c asegs Rec_Asan.rec.
Proof. unfold istrchr.istrchr_c. rewrite ?(proj1 (Z.eqb_eq _ _) lk_img). pose proof (@istrchr_spec) as H. lk_lits H.
  first [exact H | exact (H rc)]. Qed.
Lemma lk_imemset : imemset_specZ.imemset_specZ_c asegs Rec_Asan.rec.
Proof. unfold imemset_specZ.imemset_specZ_c. rewrite ?(proj1 (Z.eqb_eq _ _) lk_img). pose proof (@imemset_specZ) as H.
  lk_lits H. first [exact H | exact (H rc)]. Qed.
Lemma lk_fgvs : fgvs.fgvs_c asegs Rec_Asan.rec.
Proof. unfold fgvs.fgvs_c. rewrite ?(proj1 (Z.eqb_eq _ _) lk_img). pose proof (@fgvs_spec) as H. lk_lits H. first [exact
  H | exact (H rc)]. Qed.
Lemma lk_rip : rip.rip_c asegs Rec_Asan.rec.
Proof. unfold rip.rip_c. rewrite ?(proj1 (Z.eqb_eq _ _) lk_img). pose proof (@rip_spec) as H. lk_lits H. first [exact H
  | exact (H rc)]. Qed.
Section PC.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (FMT : Z) (fstr : list byte).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2320)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis A1 : a1 = Z_to_bv 64 FMT.
  Hypothesis FB : bytes_at asegs m FMT (fstr ++ [Z_to_bv 8 0]).
  Hypothesis NOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) fstr.
  Notation L := (Z.of_nat (length fstr)).
  Hypothesis FL : (1 <= L <= 62)%Z.
  Hypothesis FIMG : (0x10000 <= FMT /\ FMT + L + 1 <= 0x67e000)%Z.
  Notation SLO := (shad (FMT - 64))%Z.
  Notation SHI := (shad (FMT + L + 64))%Z.
  Hypothesis FZ : shadow_bytes m SLO SHI (fun _ => 0%Z).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSHF : rng RNG SLO (SHI - SLO).
  Notation POST := (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).
  Theorem printf_common_int1 : forall pre b37 bc post,
    fstr = pre ++ b37 :: bc :: post ->
    Forall (fun b : byte => bv_unsigned b <> 37%Z) pre -> Forall (fun b : byte => bv_unsigned b <> 37%Z) post ->
    bv_unsigned b37 = 37%Z -> intconv (bv_unsigned bc) -> post <> [] ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
      t4 t5 t6)
                          F (Z_to_bv 64 Symbols.Asan.s__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo FMT fstr MI ST LO KLO GOT SHB A1 FB NOZ FL FIMG FZ RI RSTK RSHF.
    exact (P5t.pcw_int1_sy asegs Rec_Asan.rec (Symbols.Asan.Sec.s_rodata + 0x118) (Symbols.Asan.Sec.s_rodata + 0x5631)
      (Symbols.Asan.Sec.s_rodata + 0xc007) (Symbols.Asan.Sec.s_rodata + 0x6762) (Symbols.Asan.Sec.s_rodata + 0x41e8)
      (Symbols.Asan.Sec.s_rodata + 0xa5e3) (Symbols.Asan.Sec.s_rodata + 0x526) (Symbols.Asan.Sec.s_rodata + 0x3ae1)
      (Symbols.Asan.Sec.s_rodata + 0x6702) (Symbols.Asan.Sec.s_rodata + 0x2762) (Symbols.Asan.Sec.s_rodata + 0xdb76)
      lk_ok lk_img lk_istrlen lk_istrchr lk_imemset lk_fgvs RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo FMT fstr MI ST LO KLO GOT SHB A1 FB NOZ FL FIMG FZ RI RSTK RSHF).
  Qed.
  Variables (Sa : Z) (sstr : list byte) (RLO RHI : Z).
  Hypothesis LAY : rt_layout m.
  Hypothesis VAQ : rw_cells asegs m (bv_unsigned a2) [C8 (Z_to_bv 64 Sa)].
  Hypothesis SEPV : (bv_unsigned sp <= bv_unsigned a2 /\ bv_unsigned a2 + 8 <= 2^64)%Z.
  Hypothesis SSTR : bytes_at asegs m Sa (sstr ++ [Z_to_bv 8 0]).
  Hypothesis SNOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) sstr.
  Notation NS := (Z.of_nat (length sstr) + 1)%Z.
  Hypothesis SEPS : (Sa + NS <= bv_unsigned sp - 2320 \/ bv_unsigned sp <= Sa)%Z.
  Hypothesis APPS : app_blk Sa (Sa + NS).
  Hypothesis SPOS : (0 < Sa)%Z.
  Hypothesis USTR : unpoisoned m Sa (Sa + NS).
  Hypothesis NSZ : (NS <= 2^40)%Z.
  Hypothesis R1 : (RLO <= Sa /\ Sa + NS <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at asegs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RVA : rng RNG (bv_unsigned a2) 8.
  Hypothesis RS : rng RNG Sa NS.
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Theorem printf_common_str1 : forall pre b37 bc post,
    fstr = pre ++ b37 :: bc :: post ->
    Forall (fun b : byte => bv_unsigned b <> 37%Z) pre -> Forall (fun b : byte => bv_unsigned b <> 37%Z) post ->
    bv_unsigned b37 = 37%Z -> sconv (bv_unsigned bc) -> post <> [] ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
      t4 t5 t6)
                          F (Z_to_bv 64 Symbols.Asan.s__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo FMT fstr MI ST LO KLO GOT SHB A1 FB NOZ FL FIMG FZ RI RSTK RSHF Sa sstr RLO RHI LAY VAQ SEPV SSTR SNOZ SEPS APPS
    SPOS USTR NSZ R1 WR1 RVA RS RSH1.
    exact (P5t.pcw_str1_sy asegs Rec_Asan.rec (Symbols.Asan.Sec.s_rodata + 0x118) (Symbols.Asan.Sec.s_rodata + 0x5631)
      (Symbols.Asan.Sec.s_rodata + 0xc007) (Symbols.Asan.Sec.s_rodata + 0x6762) (Symbols.Asan.Sec.s_rodata + 0x41e8)
      (Symbols.Asan.Sec.s_rodata + 0xa5e3) (Symbols.Asan.Sec.s_rodata + 0x526) (Symbols.Asan.Sec.s_rodata + 0x3ae1)
      (Symbols.Asan.Sec.s_rodata + 0x6702) (Symbols.Asan.Sec.s_rodata + 0x2762) (Symbols.Asan.Sec.s_rodata + 0xdb76)
      lk_ok lk_img no_image_asan lk_istrlen lk_istrchr lk_imemset lk_rip RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
      a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo FMT fstr MI ST LO KLO GOT SHB A1 FB NOZ FL FIMG FZ
      RI RSTK RSHF Sa sstr RLO RHI LAY VAQ SEPV SSTR SNOZ SEPS APPS SPOS USTR NSZ R1 WR1 RVA RS RSH1).
  Qed.
End PC.
End CANSEC1.
End I_printf_common.
Module I_printf_formats.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun.
Import StrFun Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import AFreeModelAnd4More.ShadowTac.
Import C7_6.F_irt C7_2.F_rip C7_6.I_printf_lib C7_9.I_printf_common.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import C7_9_general2.I_printf_formats.
Section CANSEC1.
Context {rc : runConstT}.
Definition FMT_D : Z := Symbols.Asan.Sec.s_rodata_p4916.
Definition FMT_TOOBIG : Z := Symbols.Asan.Sec.s_rodata_pa216.
End CANSEC1.
Section CANSEC2.
Context {rc : runConstT}.
Lemma fmt_d_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_D (zb8 FMT_D_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_D FMT_D_chars. Qed.
Lemma fmt_toobig_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_TOOBIG (zb8 FMT_TOOBIG_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_TOOBIG FMT_TOOBIG_chars. Qed.
End CANSEC2.
Ltac pc_inst := C7_9_general2.I_printf_formats.pc_inst_with printf_common_int1.
Section CANSEC3.
Context {rc : runConstT}.
Definition printf_common_int_stmt (A n : Z) : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> a1 = Z_to_bv 64 A ->
  shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64)) ->
  evtF asegs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
Theorem printf_common_d_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> a1 = Z_to_bv 64 FMT_D ->
  shadow_bytes m (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64)) (fun _ => 0%Z) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64) - shad (FMT_D - 64)) ->
  evtF asegs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []). pc_inst FMT_D fmt_d_bytes FMT_D_chars ([] : list Z). Qed.
Theorem printf_common_toobig_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> a1 = Z_to_bv 64 FMT_TOOBIG ->
  shadow_bytes m (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64)) (fun _ => 0%Z) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64) - shad (FMT_TOOBIG - 64)) ->
  evtF asegs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []). pc_inst FMT_TOOBIG fmt_toobig_bytes FMT_TOOBIG_chars ([99; 108; 105; 58; 32;
  105; 110; 112; 117; 116; 32; 62; 61; 32]%Z). Qed.
Definition FMT_USAGE : Z := Symbols.Asan.Sec.s_rodata_p5be4.
Definition FMT_CANTOPEN : Z := Symbols.Asan.Sec.s_rodata_pe7cc.
Definition FMT_CANTOPEN_chars : list Z := [99; 108; 105; 58; 32; 99; 97; 110; 110; 111; 116; 32; 111; 112; 101; 110; 32; 37; 115; 10]%Z.
Definition FMT_READERR : Z := Symbols.Asan.Sec.s_rodata_pe7e1.
Definition FMT_READERR_chars : list Z := [99; 108; 105; 58; 32; 114; 101; 97; 100; 32; 101; 114; 114; 111; 114; 32; 111; 110; 32; 37; 115; 10]%Z.
Lemma fmt_usage_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_USAGE (zb8 FMT_USAGE_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_USAGE FMT_USAGE_chars. Qed.
Lemma fmt_cantopen_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_CANTOPEN (zb8 FMT_CANTOPEN_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_CANTOPEN FMT_CANTOPEN_chars. Qed.
Lemma fmt_readerr_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_READERR (zb8 FMT_READERR_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_READERR FMT_READERR_chars. Qed.
End CANSEC3.
Ltac pcs_inst := C7_9_general2.I_printf_formats.pcs_inst_with printf_common_str1.
Section CANSEC4.
Context {rc : runConstT}.
Definition printf_common_s_stmt (A n : Z) : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (Sa : Z) (sstr : list byte) (RLO RHI : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2320)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m -> a1 = Z_to_bv 64 A ->
  shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z) ->
  rw_cells asegs m (bv_unsigned a2) [C8 (Z_to_bv 64 Sa)] ->
  (bv_unsigned sp <= bv_unsigned a2 /\ bv_unsigned a2 + 8 <= 2^64)%Z ->
  bytes_at asegs m Sa (sstr ++ [Z_to_bv 8 0]) -> Forall (fun b : byte => bv_unsigned b <> 0%Z) sstr ->
  (Sa + (Z.of_nat (length sstr) + 1) <= bv_unsigned sp - 2320 \/ bv_unsigned sp <= Sa)%Z ->
  app_blk Sa (Sa + (Z.of_nat (length sstr) + 1)) -> (0 < Sa)%Z ->
  unpoisoned m Sa (Sa + (Z.of_nat (length sstr) + 1)) -> (Z.of_nat (length sstr) + 1 <= 2^40)%Z ->
  (RLO <= Sa /\ Sa + (Z.of_nat (length sstr) + 1) <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z ->
  wr_at asegs m (shad RLO) (shad RHI - shad RLO) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64)) ->
  rng RNG (bv_unsigned a2) 8 -> rng RNG Sa (Z.of_nat (length sstr) + 1) -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
  evtF asegs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
Theorem printf_common_usage_spec : printf_common_s_stmt FMT_USAGE 16.
Proof using . ltac2:(PinC.pin_clear []). unfold printf_common_s_stmt. pcs_inst FMT_USAGE fmt_usage_bytes FMT_USAGE_chars
  ([117; 115; 97; 103; 101; 58; 32]%Z). Qed.
Theorem printf_common_cantopen_spec : printf_common_s_stmt FMT_CANTOPEN 20.
Proof using . ltac2:(PinC.pin_clear []). unfold printf_common_s_stmt. pcs_inst FMT_CANTOPEN fmt_cantopen_bytes
  FMT_CANTOPEN_chars ([99; 108; 105; 58; 32; 99; 97; 110; 110; 111; 116; 32; 111; 112; 101; 110; 32]%Z). Qed.
Theorem printf_common_readerr_spec : printf_common_s_stmt FMT_READERR 22.
Proof using . ltac2:(PinC.pin_clear []). unfold printf_common_s_stmt. pcs_inst FMT_READERR fmt_readerr_bytes
  FMT_READERR_chars ([99; 108; 105; 58; 32; 114; 101; 97; 100; 32; 101; 114; 114; 111; 114; 32; 111; 110; 32]%Z). Qed.
Corollary printf_common_d_stmt : printf_common_int_stmt FMT_D 3.
Proof using . ltac2:(PinC.pin_clear []). exact printf_common_d_spec. Qed.
Corollary printf_common_toobig_stmt : printf_common_int_stmt FMT_TOOBIG 32.
Proof using . ltac2:(PinC.pin_clear []). exact printf_common_toobig_spec. Qed.
End CANSEC4.
End I_printf_formats.
Module I_printf_icpt.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun.
Import StrFun Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import AFreeModelAnd4More.ShadowTac.
Import C7_6.F_irt C7_2.F_rip C7_2.F_tryinit KitCore_general3.I_printf_lib
  P5t_general.P5pc
  P5t_general.P5pc_2
  C7_6.I_printf_lib C7_9.I_printf_common C7_9.I_printf_formats.
Import STRW_memsetAndRunDraw.RunDraw.
Import WalkAndLiaTier0U.LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Notation rt_ckpf m := (rw_cells asegs m 0x16a4f8 [C8 (Z_to_bv 64 4294967296)]).
Section CANSEC1.
Context {rc : runConstT}.
Lemma vfprintf_i_post : forall RNG x1 sp gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (j16 : list byte) (rav s0v s1v s2v : word),
  mem_inv asegs m ->
  rw_cells asegs m (bv_unsigned sp) [CB 16 j16; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  rng RNG (bv_unsigned sp) 48 ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR rav (Z_to_bv 64 (bv_unsigned sp + 48)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (ret_pc rav) fc None m (seg_rom asegs))
    (MS (mkR x1 sp gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x50e60) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@MI; @m; @A]).
  intros until s2v. intros MI FR RR. pose proof (rw_cells_bound _ _ _ _ FR) as B. cbn in B.
  do 6 zstep. apply evtF_done. reflexivity.
Qed.
Lemma vprintf_i_post : forall RNG x1 sp gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (j24 : list byte) (rav s0v s1v : word),
  mem_inv asegs m ->
  rw_cells asegs m (bv_unsigned sp) [CB 24 j24; C8 s1v; C8 s0v; C8 rav] ->
  rng RNG (bv_unsigned sp) 48 ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR rav (Z_to_bv 64 (bv_unsigned sp + 48)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (ret_pc rav) fc None m (seg_rom asegs))
    (MS (mkR x1 sp gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x502f0) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@MI; @m; @A]).
  intros until s1v. intros MI FR RR. pose proof (rw_cells_bound _ _ _ _ FR) as B. cbn in B.
  do 5 zstep. apply evtF_done. reflexivity.
Qed.
Lemma fprintf_i_post : forall RNG x1 sp gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (j32 : list byte) (va : list cell) (rav s0v s1v s2v : word),
  mem_inv asegs m ->
  rw_cells asegs m (bv_unsigned sp) ([CB 32 j32; C8 s2v; C8 s1v; C8 s0v; C8 rav] ++ va) -> cells_size va = 48%nat ->
  rng RNG (bv_unsigned sp) 112 ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR rav (Z_to_bv 64 (bv_unsigned sp + 112)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (ret_pc rav) fc None m (seg_rom asegs))
    (MS (mkR x1 sp gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5127c) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@MI; @m; @A]).
  intros until s2v. intros MI FR SZ RR. pose proof (rw_cells_bound _ _ _ _ FR) as B.
  rewrite cells_size_app, SZ in B. cbn in B.
  apply (proj1 (rw_cells_app _ _ _ _ _)) in FR. destruct FR as [FR FRV].
  do 6 zstep. apply evtF_done. reflexivity.
Qed.
End CANSEC1.
Import C7_9_general.I_printf_icpt.
Section CANSEC2.
Context {rc : runConstT}.
Definition fprintf_i_mid (ra sp gp tp s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 x13 x14 x15 x16 x17 t3 t4 t5 t6 m' j32,
    ms' = MS (mkR (Z_to_bv 64 0x5127c) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp t0 t1 t2
                  a1 a0 a0 a1 (Z_to_bv 64 (bv_unsigned sp - 48)) x13 x14 x15 x16 x17
                  (Z_to_bv 64 (bv_unsigned sp - 48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0xc2d04) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2432, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp - 112)
    /\ rw_cells asegs m' (bv_unsigned sp - 112)
         [CB 32 j32; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]
    /\ rt_inited m'.
Section FPRINTF.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (A n : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2432)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis CKP : rt_ckpf m.
  Hypothesis RPF : rt_real_printf m.
  Hypothesis A1 : a1 = Z_to_bv 64 A.
  Hypothesis NA : (0 <= n /\ 65536 <= A - 64 /\ A + n + 64 < 2^47)%Z.
  Hypothesis FZ : shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSHF : rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64)).
  Notation MID := (fprintf_i_mid ra sp gp tp s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).
  Lemma fprintf_i_A : forall Q,
    (forall m1 j8 x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31,
       munch [(bv_unsigned sp + -2432, bv_unsigned sp)]%Z m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
       stk asegs m1 lo (bv_unsigned sp + -112) ->
       rw_cells asegs m1 (bv_unsigned sp + -112)
         [CB 8 j8; C8 (Z_to_bv 64 (bv_unsigned sp + -48)); C8 (Z_to_bv 64 (bv_unsigned sp + -48)); C8 (Z_to_bv 64 (bv_unsigned sp + -48));
          C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
       rt_got m1 -> rt_shbase m1 -> rt_inited m1 -> rt_real_printf m1 ->
       evtF asegs RNG Q (MS (mkR (Z_to_bv 64 0x5123c) (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 a1 a0
                              (Z_to_bv 64 0x200e3) a1 (Z_to_bv 64 (bv_unsigned sp + -48)) x13 x14 x15 x16 x17
                              (Z_to_bv 64 (bv_unsigned sp + -48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                            F (Z_to_bv 64 0x50328) fc None m1 (seg_rom asegs))) ->
    evtF asegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 0x511bc) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo MI ST LO KLO GOT SHB INI CKP RPF RI RSTK. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0;
    @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @lo; @MI; @ST; @LO; @KLO; @GOT; @SHB; @INI; @CKP; @RPF; @RI; @RSTK; @A]).
    intros Q K.
    pose proof (munch_refl [(bv_unsigned sp + -2432, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold KHIGH in KLO.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2432) 2432) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof ST as ST0. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof INI as INIc.
    pose proof CKP as CKPc. pose proof RPF as RPFc.
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in GOT;
    change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in INI; change (?P) with (sf_hide P) in CKP;
    change (?P) with (sf_hide P) in RPF.
    recell_general CKPc 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    carve_frame 112%nat ST0.
    do 15 zstep. zstep.
    call_sp tryinit_spec. all: match goal with |- ?g => idtac "=="; idtac g end. all: iprem_general.
    zstep. if_cases K1; zify_cond K1. { exfalso. clear -K1. cbv in K1. lia. } clear K1.
    zstep. zstep. zstep.
    call_sp tryinit_spec. all: iprem_general.
    zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2. cbv in K2. lia. } clear K2.
    do 3 zstep. zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. zstep. if_cases K3; zify_cond K3. { exfalso. clear -K3. cbv in K3. lia. } clear K3.
    do 4 zstep. zstep.
    eapply K; try assumption; eassumption.
  Qed.
  Hypothesis PCI : printf_common_int_stmt A n.
  Lemma fprintf_i_pre_int :
    evtF asegs RNG MID (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 0x511bc) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo A n MI ST LO KLO GOT SHB INI CKP RPF A1 NA FZ RI RSTK RSHF PCI. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp;
    @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
    @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @A; @n; @MI; @ST; @LO; @KLO; @GOT; @SHB; @INI; @CKP; @RPF; @A1; @NA; @FZ; @RI;
    @RSTK; @RSHF; @PCI]).
    apply fprintf_i_A. intros m1 j8 x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 MU1 WM1 MI1 ST1 FR1 GOT1 SHB1 INI1 RPF1.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold KHIGH in KLO.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2432) 2432) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (FZ1 : shadow_bytes m1 (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z)).
    { eapply shadow_bytes_munch; [exact FZ | exact MU1 |]. cbn [disjoint_from]. rewrite !shad_div. unfold ASHOFF. Z.div_mod_to_equations; lia. }
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in GOT;
    change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in INI; change (?P) with (sf_hide P) in CKP;
    change (?P) with (sf_hide P) in RPF; change (?P) with (sf_hide P) in FZ.
    call_sp PCI. all: iprem_general.
    do 4 zstep. do 3 zstep. zstep.
    apply evtF_done. unfold fprintf_i_mid.
    replace (bv_unsigned sp - 112)%Z with (bv_unsigned sp + -112)%Z by lia.
    replace (bv_unsigned sp - 48)%Z with (bv_unsigned sp + -48)%Z by lia.
    replace (bv_unsigned sp - 2432)%Z with (bv_unsigned sp + -2432)%Z by lia.
    lazymatch goal with |- context [MS _ _ _ _ _ ?mf _] =>
      lazymatch goal with FR : rw_cells asegs mf (bv_unsigned sp + -112) (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?rest) |- _ =>
        pose proof (rw_cells_merge asegs mf _ [] [c1; c2; c3; c4] rest FR) as FRm; cbn [app cells_size csize Nat.add] in FRm end end.
    do 14 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; try assumption. exact FRm.
  Qed.
  Variables (sstr : list byte) (RLO RHI : Z).
  Notation Sa := (bv_unsigned a2).
  Notation NS := (Z.of_nat (length sstr) + 1)%Z.
  Hypothesis LAY : rt_layout m.
  Hypothesis SSTR : bytes_at asegs m Sa (sstr ++ [Z_to_bv 8 0]).
  Hypothesis SNOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) sstr.
  Hypothesis SEPS : (Sa + NS <= bv_unsigned sp - 2432 \/ bv_unsigned sp <= Sa)%Z.
  Hypothesis APPS : app_blk Sa (Sa + NS).
  Hypothesis SPOS : (0 < Sa)%Z.
  Hypothesis USTR : unpoisoned m Sa (Sa + NS).
  Hypothesis NSZ : (NS <= 2^40)%Z.
  Hypothesis R1 : (RLO <= Sa /\ Sa + NS <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at asegs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RS : rng RNG Sa NS.
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Hypothesis PCS : printf_common_s_stmt A n.
  Lemma fprintf_i_pre_s :
    evtF asegs RNG MID (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 0x511bc) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo A n MI ST LO KLO GOT SHB INI CKP RPF A1 NA FZ RI RSTK RSHF sstr RLO RHI LAY SSTR SNOZ SEPS APPS SPOS USTR NSZ R1
    WR1 RS RSH1 PCS. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4;
    @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @A; @n;
    @MI; @ST; @LO; @KLO; @GOT; @SHB; @INI; @CKP; @RPF; @A1; @NA; @FZ; @RI; @RSTK; @RSHF; @sstr; @RLO; @RHI; @LAY; @SSTR;
    @SNOZ; @SEPS; @APPS; @SPOS; @USTR; @NSZ; @R1; @WR1; @RS; @RSH1; @PCS]).
    apply fprintf_i_A. intros m1 j8 x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 MU1 WM1 MI1 ST1 FR1 GOT1 SHB1 INI1 RPF1.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold KHIGH in KLO.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2432) 2432) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof APPS as APPS'. destruct APPS' as [LES AS']. unfold KLOW, KHIGH, KEND in AS'.
    assert (FZ1 : shadow_bytes m1 (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z)).
    { eapply shadow_bytes_munch; [exact FZ | exact MU1 |]. cbn [disjoint_from]. rewrite !shad_div. unfold ASHOFF. Z.div_mod_to_equations; lia. }
    assert (LAY1 : rt_layout m1).
    { eapply rw_cells_transport; [exact LAY | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (SSTR1 : bytes_at asegs m1 Sa (sstr ++ [Z_to_bv 8 0])).
    { eapply bytes_at_transport; [exact SSTR | exact MU1 |]. rewrite length_app. cbn [length disjoint_from]. lia. }
    assert (USTR1 : unpoisoned m1 Sa (Sa + NS)).
    { eapply unpoisoned_munch; [exact USTR | exact MU1 |]. cbn [disjoint_from]. rewrite !shad_div. unfold ASHOFF. Z.div_mod_to_equations; lia. }
    assert (WR11 : wr_at asegs m1 (shad RLO) (shad RHI - shad RLO)) by (eapply wr_at_transport; eassumption).
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in GOT;
    change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in INI; change (?P) with (sf_hide P) in CKP;
    change (?P) with (sf_hide P) in RPF; change (?P) with (sf_hide P) in FZ; change (?P) with (sf_hide P) in LAY;
    change (?P) with (sf_hide P) in SSTR; change (?P) with (sf_hide P) in USTR; change (?P) with (sf_hide P) in WR1.
    chunk_split FR1 8%nat FRV. chunk_split FRV 1%nat FRW.
    call_sp PCS. all: iprem_general.
    chunk_join FRV FRW. chunk_join FR1 FRV.
    do 4 zstep. do 3 zstep. zstep.
    apply evtF_done. unfold fprintf_i_mid.
    replace (bv_unsigned sp - 112)%Z with (bv_unsigned sp + -112)%Z by lia.
    replace (bv_unsigned sp - 48)%Z with (bv_unsigned sp + -48)%Z by lia.
    replace (bv_unsigned sp - 2432)%Z with (bv_unsigned sp + -2432)%Z by lia.
    lazymatch goal with |- context [MS _ _ _ _ _ ?mf _] =>
      lazymatch goal with FR : rw_cells asegs mf (bv_unsigned sp + -112) (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?rest) |- _ =>
        pose proof (rw_cells_merge asegs mf _ [] [c1; c2; c3; c4] rest FR) as FRm; cbn [app cells_size csize Nat.add] in FRm end end.
    do 14 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; try assumption. exact FRm.
  Qed.
End FPRINTF.
Definition vprintf_i_mid (ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 x13 x14 x15 x16 x17 t3 t4 t5 t6 m' j24 j16,
    ms' = MS (mkR (Z_to_bv 64 0x50e60) (Z_to_bv 64 (bv_unsigned sp - 96)) gp tp t0 t1 t2
                  a0 (Z_to_bv 64 0xd48a8) (Z_to_bv 64 0xd48a8) a0 a1 x13 x14 x15 x16 x17
                  a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0xc2d04) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2416, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp - 96)
    /\ rw_cells asegs m' (bv_unsigned sp - 48) [CB 24 j24; C8 s1; C8 s0; C8 ra]
    /\ rw_cells asegs m' (bv_unsigned sp - 96) [CB 16 j16; C8 s2; C8 a1; C8 a0; C8 (Z_to_bv 64 0x502f0)]
    /\ rt_inited m'.
Section VPRINTF.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (A n : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2416)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis CKP : rt_ckpf m.
  Hypothesis RPF : rt_real_printf m.
  Hypothesis A0 : a0 = Z_to_bv 64 A.
  Hypothesis NA : (0 <= n /\ 65536 <= A - 64 /\ A + n + 64 < 2^47)%Z.
  Hypothesis FZ : shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSHF : rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64)).
  Hypothesis PCI : printf_common_int_stmt A n.
  Lemma vprintf_i_pre :
    evtF asegs RNG (vprintf_i_mid ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x5028c) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo A n MI ST LO KLO GOT SHB INI CKP RPF A0 NA FZ RI RSTK RSHF PCI. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp;
    @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11;
    @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @A; @n; @MI; @ST; @LO; @KLO; @GOT; @SHB; @INI; @CKP; @RPF; @A0; @NA; @FZ; @RI;
    @RSTK; @RSHF; @PCI]).
    pose proof (munch_refl [(bv_unsigned sp + -2416, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold KHIGH in KLO.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2416) 2416) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof ST as ST0. pose proof GOT as GOTc. pose proof SHB as SHBc. pose proof INI as INIc.
    pose proof CKP as CKPc. pose proof RPF as RPFc.
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in GOT;
    change (?P) with (sf_hide P) in SHB; change (?P) with (sf_hide P) in INI; change (?P) with (sf_hide P) in CKP;
    change (?P) with (sf_hide P) in RPF.
    recell_general CKPc 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    carve_frame 48%nat ST0.
    do 7 zstep. zstep.
    call_sp tryinit_spec. all: iprem_general.
    zstep. if_cases K1; zify_cond K1. { exfalso. clear -K1. cbv in K1. lia. } clear K1.
    do 3 zstep. zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2. cbv in K2. lia. } clear K2.
    do 4 zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) => lazymatch goal with MU1 : munch _ m m1 |- _ =>
      assert (FZ1 : shadow_bytes m1 (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z))
        by (eapply shadow_bytes_munch; [exact FZ | exact MU1 |]; cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia)
    end end.
    change (?P) with (sf_hide P) in FZ.
    call_sp PCI. all: iprem_general.
    clear FZ1.
    do 4 zstep. zstep.
    do 7 zstep. zstep.
    match goal with H : stk asegs _ lo (bv_unsigned sp + -48) |- _ => carve_frame 48%nat H end.
    do 9 zstep. zstep.
    call_sp tryinit_spec. all: iprem_general.
    zstep. if_cases K3; zify_cond K3. { exfalso. clear -K3. cbv in K3. lia. } clear K3.
    do 3 zstep. zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. zstep. if_cases K4; zify_cond K4. { exfalso. clear -K4. cbv in K4. lia. } clear K4.
    do 4 zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) => lazymatch goal with MU1 : munch _ m m1 |- _ =>
      assert (FZ2 : shadow_bytes m1 (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z))
        by (unfold sf_hide in FZ; eapply shadow_bytes_munch; [exact FZ | exact MU1 |]; cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia)
    end end.
    call_sp PCI. all: iprem_general.
    clear FZ2.
    do 5 zstep. zstep.
    apply evtF_done. unfold vprintf_i_mid.
    replace (bv_unsigned sp - 96)%Z with (bv_unsigned sp + -96)%Z by lia.
    replace (bv_unsigned sp - 48)%Z with (bv_unsigned sp + -48)%Z by lia.
    replace (bv_unsigned sp - 2416)%Z with (bv_unsigned sp + -2416)%Z by lia.
    lazymatch goal with |- context [MS _ _ _ _ _ ?mf _] =>
      lazymatch goal with FRa : rw_cells asegs mf (bv_unsigned sp + -48) (?c1 :: ?c2 :: ?c3 :: ?rest) |- _ =>
        pose proof (rw_cells_merge asegs mf _ [] [c1; c2; c3] rest FRa) as FRm1; cbn [app cells_size csize Nat.add] in FRm1 end;
      lazymatch goal with FRb : rw_cells asegs mf (bv_unsigned sp + -96) (?c1 :: ?c2 :: ?rest) |- _ =>
        pose proof (rw_cells_merge asegs mf _ [] [c1; c2] rest FRb) as FRm2; cbn [app cells_size csize Nat.add] in FRm2 end end.
    do 15 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; try assumption. exact FRm1. exact FRm2.
  Qed.
End VPRINTF.
Corollary vprintf_i_pre_d : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2416)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_ckpf m -> rt_real_printf m ->
  a0 = Z_to_bv 64 FMT_D ->
  shadow_bytes m (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64)) (fun _ => 0%Z) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64) - shad (FMT_D - 64)) ->
  evtF asegs RNG (vprintf_i_mid ra sp gp tp s0 s1 a0 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5028c) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @A]). intros. eapply vprintf_i_pre; try eassumption. { unfold FMT_D. lia. }
  exact printf_common_d_stmt. Qed.
Corollary fprintf_i_pre_toobig : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2432)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_ckpf m -> rt_real_printf m ->
  a1 = Z_to_bv 64 FMT_TOOBIG ->
  shadow_bytes m (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64)) (fun _ => 0%Z) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64) - shad (FMT_TOOBIG - 64)) ->
  evtF asegs RNG (fprintf_i_mid ra sp gp tp s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x511bc) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @A]). intros. eapply fprintf_i_pre_int; try eassumption. { unfold FMT_TOOBIG.
  lia. } exact printf_common_toobig_stmt. Qed.
Definition fprintf_i_pre_s_stmt (A n : Z) : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (sstr : list byte) (RLO RHI : Z),
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2432)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_ckpf m -> rt_real_printf m -> rt_layout m ->
  a1 = Z_to_bv 64 A ->
  shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z) ->
  bytes_at asegs m (bv_unsigned a2) (sstr ++ [Z_to_bv 8 0]) -> Forall (fun b : byte => bv_unsigned b <> 0%Z) sstr ->
  (bv_unsigned a2 + (Z.of_nat (length sstr) + 1) <= bv_unsigned sp - 2432 \/ bv_unsigned sp <= bv_unsigned a2)%Z ->
  app_blk (bv_unsigned a2) (bv_unsigned a2 + (Z.of_nat (length sstr) + 1)) -> (0 < bv_unsigned a2)%Z ->
  unpoisoned m (bv_unsigned a2) (bv_unsigned a2 + (Z.of_nat (length sstr) + 1)) -> (Z.of_nat (length sstr) + 1 <= 2^40)%Z ->
  (RLO <= bv_unsigned a2 /\ bv_unsigned a2 + (Z.of_nat (length sstr) + 1) <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z ->
  wr_at asegs m (shad RLO) (shad RHI - shad RLO) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64)) ->
  rng RNG (bv_unsigned a2) (Z.of_nat (length sstr) + 1) -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
  evtF asegs RNG (fprintf_i_mid ra sp gp tp s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x511bc) fc None m (seg_rom asegs)).
End CANSEC2.
Ltac fis PC A := unfold fprintf_i_pre_s_stmt; intros; eapply fprintf_i_pre_s; try eassumption; [unfold A; lia | exact PC].
Section CANSEC3.
Context {rc : runConstT}.
Corollary fprintf_i_pre_usage : fprintf_i_pre_s_stmt FMT_USAGE 16. Proof using . ltac2:(PinC.pin_clear [@m; @A]). fis
  printf_common_usage_spec FMT_USAGE. Qed.
Corollary fprintf_i_pre_cantopen : fprintf_i_pre_s_stmt FMT_CANTOPEN 20. Proof using . ltac2:(PinC.pin_clear [@m; @A]).
  fis printf_common_cantopen_spec FMT_CANTOPEN. Qed.
Corollary fprintf_i_pre_readerr : fprintf_i_pre_s_stmt FMT_READERR 22. Proof using . ltac2:(PinC.pin_clear [@m; @A]).
  fis printf_common_readerr_spec FMT_READERR. Qed.
End CANSEC3.
End I_printf_icpt.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanOutputAndExit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prog.
