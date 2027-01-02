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
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require AsanPrintfWalks.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module F_printf_core.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit C7_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles MonadF.
Import C7_2.MonadF C7_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Strnlen_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AsanStatementsAndOutput.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Printf_zfacts.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Printf_zfacts
  AsanStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Export C7_3.F_printf_core_common.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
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
  Hypothesis SEP_F : ((636400 <= Fp /\ Fp + 232 <= 662008) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6244824 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
  Local Notation ctx_all := (C7_3.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (C7_3.F_printf_core_common.W Fp B BS q lo AP).
  Local Notation env_now := (C7_3.F_printf_core_common.env_now Fp B BS q m0 lo AP VA LO GLO SEP_F SEP_B HAP KH ENV0).
  Local Notation rc_now := (C7_3.F_printf_core_common.rc_now Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B).
  Local Notation Fok_refl := (C7_3.F_printf_core_common.Fok_refl F).
  Local Notation POST := (C7_3.F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation fmt_rng := (C7_3.F_printf_core_common.fmt_rng fmt HF).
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
  Local Notation tinv := (C7_3.F_printf_core_common.tinv (St:=St) Fp B BS RB SINK TOPOK OUTFP RNG ra q s0e s1e s2e s3e
    s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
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
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?zb_length, ?length_map, ?length_firstn, ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
  Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
  Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
  Ltac body_reg_stk := exists rstk; split; [ exact RC_stk | split; [ inreg_side | exact RR_stk ] ].
  Ltac hypMU := match goal with H : munch _ m0 _ |- _ => exact H end.
  Ltac hypWM := match goal with H : wmono _ m0 _ |- _ => exact H end.
  Ltac memset_pad PADa :=
    eapply (memset_callZ RNG (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk));
    [ exact PADa | match goal with H : mem_inv _ _ |- _ => exact H end | lia | lia | lia | lia
    | match goal with H : stk _ _ _ _ |- _ => exact H end | lia | exact KH
    | eapply env_now; [ hypMU | hypWM ]
    | apply rclean_shclean; eapply rc_now; [ exact RC_stk | hypMU | hypWM ]
    | lia | lia | lia | lia | exact RG_img | rng_side | rng_side | exact RR_stk ].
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
  Ltac the_mi k := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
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
        [ match goal with H : rw_cells _ _ 631824 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6244816 _ |- _ => exact H end ]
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
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call asegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [asegs asegs] in *; fold asegs in *.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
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
            F (Z_to_bv 64 0x8f4a8) fc0 None m0 (seg_rom asegs)).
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
            F (Z_to_bv 64 0x8f4a8) fc0 None m0 (seg_rom asegs)).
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
  pose proof (@L_CORE1 636400 68436 0 rfmt RNG rstk rfmt ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles MonadF.
Import C7_2.MonadF C7_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Strnlen_iface.
Import C7_2.Printf_outsA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
Import AsanStatementsAndOutput.F_printf_iface.
Import C7_3.F_printf_core_common C7_9.F_printf_core C7_2.F_vfprintf.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_pieces Printf_fmts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Import C7_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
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
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := ienterF.
Ltac ileave := ileaveF.
Ltac hide_low :=
  repeat match goal with H : rw_cells asegs _ ?A _ |- _ =>
    lazymatch A with Zpos _ => idtac | _ => fail end;
    lazymatch eval vm_compute in (A <? 0x200000)%Z with true => idtac | false => fail end;
    lazymatch type of H with ?T => change T with (sf_hide T) in H end
  end.
Ltac zs_canary := hide_low; zs; sf_unhide.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma land_mod_low : forall f c k, 0 <= k -> 0 <= c < 2^k -> Z.land f c = Z.land (f mod 2^k) c.
Proof using . ltac2:(PinC.pin_clear []).
  intros f c k Hk Hc. rewrite <- (Z.land_ones f k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) c), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma land_sub_mask : forall u a b, Z.land a b = b -> Z.land u a = 0 -> Z.land u b = 0.
Proof using . ltac2:(PinC.pin_clear []). intros u a b Hab Hu. rewrite <- Hab, Z.land_assoc, Hu. apply Z.land_0_l. Qed.
Lemma mod_128_of_32 : forall a, (a mod 2^32) mod 128 = a mod 128.
Proof using . ltac2:(PinC.pin_clear []).
  intros a. change 128 with (2^7). rewrite <- !Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma sx32_mod128 : forall w : word, bv_unsigned (sx32 w) mod 128 = bv_unsigned w mod 128.
Proof using . ltac2:(PinC.pin_clear []).
  intros w. unfold sx32. rewrite unsigned_lit_wrap, swrap32_eq. pose proof (bv_unsigned_in_range 64 w) as R.
  unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z in R. change (2^64)%Z with 18446744073709551616%Z.
  rewrite <- (mod_128_of_32 (bv_unsigned w)). change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Lemma land_low7 : forall a c, 0 <= c < 128 -> Z.land a c = Z.land (a mod 128) c.
Proof using . ltac2:(PinC.pin_clear []). intros a c Hc. change 128 with (2^7). apply land_mod_low; lia. Qed.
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
  Lemma topok_none : topok_stmt TOPOK_none.
  Proof using . unfold topok_stmt, TOPOK_none. intros. exact I. Qed.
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
      rclean m rfmt -> inreg rfmt A (zlength fmt) -> inreg rfmt Symbols.Asan.Sec.s_rodata_p874 9 ->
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles MonadF.
Import C7_2.MonadF C7_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Strnlen_iface.
Import C7_2.Printf_outsA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
Import AsanStatementsAndOutput.F_printf_iface.
Import C7_3.F_printf_core_common C7_9.F_printf_core C7_2.F_vfprintf.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_pieces Printf_fmts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ITreeA.
Import C7_9.F_vfprintf_stdout C7_2.Printf_bridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Import C7_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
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
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := ienterF.
Ltac ileave := ileaveF.
Ltac hide_low :=
  repeat match goal with H : rw_cells asegs _ ?A _ |- _ =>
    lazymatch A with Zpos _ => idtac | _ => fail end;
    lazymatch eval vm_compute in (A <? 0x200000)%Z with true => idtac | false => fail end;
    lazymatch type of H with ?T => change T with (sf_hide T) in H end
  end.
Ltac zs_canary := hide_low; zs; sf_unhide.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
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
Lemma flags40_8 : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros f. apply land_sub_mask. reflexivity. Qed.
Lemma flags40_32 : forall f, Z.land f 40 = 0 -> Z.land f 32 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros f. apply land_sub_mask. reflexivity. Qed.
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
      rclean m rfmt -> inreg rfmt A (zlength fmt) -> inreg rfmt Symbols.Asan.Sec.s_rodata_p874 9 ->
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Image Tac InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_2.FsKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= solve_load_g.
Local Ltac solve_store ::= solve_store_g.
End F_sysconf30.
Module I_printf_common.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import C7_6.F_irt C7_2.F_rip C7_6.I_printf_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS _ZN11__sanitizer15internal_strlenEPKc_c
  _ZN11__sanitizer15internal_strchrEPKci_c __sanitizer_internal_memset_c _ZL21format_get_value_sizecPKcb_c
  __asan_region_is_poisoned_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require LinkLib Rec_Asan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P5t.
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
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].
Local Ltac solve_store ::= solve_store_guarded.
Local Ltac mem_after_store ::= cbv beta; try rewrite le1_unsigned8; mem_after_store_fast.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::=
  C7_1.Defaults_ShadowTac.acc_facts_default B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(** The build's facts for the walk of printf_common: its code lists and read-only data, the image's extent. *)
Lemma lk_ok : P5t.pc_okb asegs Rec_Asan.rec (Symbols.Asan.Sec.s_rodata + 0xf0) (Symbols.Asan.Sec.s_rodata + 0x4f48)
  (Symbols.Asan.Sec.s_rodata + 0xaf08) (Symbols.Asan.Sec.s_rodata + 0x5f9f) (Symbols.Asan.Sec.s_rodata + 0x3d5c)
  (Symbols.Asan.Sec.s_rodata + 0x9664) (Symbols.Asan.Sec.s_rodata + 0x4fe) (Symbols.Asan.Sec.s_rodata + 0x36aa)
  (Symbols.Asan.Sec.s_rodata + 0x5f3f) (Symbols.Asan.Sec.s_rodata + 0x2438) (Symbols.Asan.Sec.s_rodata + 0xc803) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lk_img : (AsanS.img_hi asegs - AsanS.img_lo asegs =? 0x5e7000)%Z = true.
Proof. vm_compute. reflexivity. Qed.
Local Ltac lk_lits H :=
  repeat match type of H with context [@BV 64 ?z ?p] => rewrite (LinkLib.bv64_lit z p) in H end.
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
  Hypothesis FIMG : (0x10000 <= FMT /\ FMT + L + 1 <= 0x5f7000)%Z.
  Notation SLO := (shad (FMT - 64))%Z.
  Notation SHI := (shad (FMT + L + 64))%Z.
  Hypothesis FZ : shadow_bytes m SLO SHI (fun _ => 0%Z).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSHF : rng RNG SLO (SHI - SLO).
  Notation POST := (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).
  Definition intconv (c : Z) : Prop := c = 100%Z \/ c = 117%Z.
  Theorem printf_common_int1 : forall pre b37 bc post,
    fstr = pre ++ b37 :: bc :: post ->
    Forall (fun b : byte => bv_unsigned b <> 37%Z) pre -> Forall (fun b : byte => bv_unsigned b <> 37%Z) post ->
    bv_unsigned b37 = 37%Z -> intconv (bv_unsigned bc) -> post <> [] ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
      t4 t5 t6)
                          F (Z_to_bv 64 Symbols.Asan.s__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo FMT fstr MI ST LO KLO GOT SHB A1 FB NOZ FL FIMG FZ RI RSTK RSHF.
    exact (P5t.pcw_int1_sy asegs Rec_Asan.rec (Symbols.Asan.Sec.s_rodata + 0xf0) (Symbols.Asan.Sec.s_rodata + 0x4f48)
      (Symbols.Asan.Sec.s_rodata + 0xaf08) (Symbols.Asan.Sec.s_rodata + 0x5f9f) (Symbols.Asan.Sec.s_rodata + 0x3d5c)
      (Symbols.Asan.Sec.s_rodata + 0x9664) (Symbols.Asan.Sec.s_rodata + 0x4fe) (Symbols.Asan.Sec.s_rodata + 0x36aa)
      (Symbols.Asan.Sec.s_rodata + 0x5f3f) (Symbols.Asan.Sec.s_rodata + 0x2438) (Symbols.Asan.Sec.s_rodata + 0xc803)
      lk_ok lk_img lk_istrlen lk_istrchr lk_imemset lk_fgvs RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo FMT fstr MI ST LO KLO GOT SHB A1 FB NOZ FL FIMG FZ RI RSTK RSHF).
  Qed.
  Variables (Sa : Z) (sstr : list byte) (RLO RHI : Z).
  Hypothesis LAY : rt_layout m.
  Hypothesis VAQ : rw_cells asegs m (bv_unsigned a2) [C8 (Z_to_bv 64 Sa)].
  Hypothesis SEPV : (bv_unsigned sp <= bv_unsigned a2 /\ bv_unsigned a2 + 8 <= 2^64)%Z.
  Hypothesis SSTR : bytes_at asegs m Sa (sstr ++ [Z_to_bv 8 0]).
  Hypothesis SNOZ : Forall (fun b : byte => bv_unsigned b <> 0%Z) sstr.
  Notation LS := (Z.of_nat (length sstr)).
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
  Definition sconv (c : Z) : Prop := c = 115%Z.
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
    exact (P5t.pcw_str1_sy asegs Rec_Asan.rec (Symbols.Asan.Sec.s_rodata + 0xf0) (Symbols.Asan.Sec.s_rodata + 0x4f48)
      (Symbols.Asan.Sec.s_rodata + 0xaf08) (Symbols.Asan.Sec.s_rodata + 0x5f9f) (Symbols.Asan.Sec.s_rodata + 0x3d5c)
      (Symbols.Asan.Sec.s_rodata + 0x9664) (Symbols.Asan.Sec.s_rodata + 0x4fe) (Symbols.Asan.Sec.s_rodata + 0x36aa)
      (Symbols.Asan.Sec.s_rodata + 0x5f3f) (Symbols.Asan.Sec.s_rodata + 0x2438) (Symbols.Asan.Sec.s_rodata + 0xc803)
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import C7_6.F_irt C7_2.F_rip C7_6.I_printf_lib C7_9.I_printf_common.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].
Local Ltac solve_store ::= solve_store_guarded.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition zb8 (l : list Z) : list byte := map (Z_to_bv 8) l.
Definition FMT_D : Z := Symbols.Asan.Sec.s_rodata_p448a.
Definition FMT_TOOBIG : Z := Symbols.Asan.Sec.s_rodata_p935d.
End CANSEC1.
Ltac img_strz A B :=
  intros m MI; apply ro_bytes_at; [exact MI| unfold A; lia| unfold A, B, zb8; cbn; lia|];
  apply ro_bytes_b_sound; vm_compute; reflexivity.
Section CANSEC2.
Context {rc : runConstT}.
Lemma fmt_d_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_D (zb8 FMT_D_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_D FMT_D_chars. Qed.
Lemma fmt_toobig_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_TOOBIG (zb8 FMT_TOOBIG_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_TOOBIG FMT_TOOBIG_chars. Qed.
End CANSEC2.
Ltac norm_len CH :=
  unfold zb8, CH; repeat match goal with |- context [Z.of_nat (length ?l)] => let n := eval cbv in (Z.of_nat (length l)) in change (Z.of_nat (length l)) with n end.
Ltac pci A BY CH :=
  lazymatch goal with
  | |- _ = Z_to_bv 64 _ => eassumption
  | |- bytes_at _ _ _ _ => first [apply BY; assumption | eassumption]
  | |- Forall _ _ => first [assumption | unfold zb8, CH; cbn [map app]; noz_tac]
  | |- _ = zb8 _ ++ _ => unfold zb8, CH; cbn [map app]; reflexivity
  | |- shadow_bytes _ _ _ _ => norm_len CH; assumption
  | |- rng _ (shad _) _ => norm_len CH; assumption
  | |- intconv _ => unfold intconv; cbv; first [left; reflexivity | right; reflexivity]
  | |- sconv _ => unfold sconv; cbv; reflexivity
  | |- bv_unsigned _ = _ => cbv; reflexivity
  | |- _ <> [] => discriminate
  | |- rw_cells _ _ _ _ => eassumption
  | |- _ /\ _ => first [eassumption | norm_len CH; unfold A; lia]
  | |- _ => first [assumption | eassumption]
  end.
Ltac pc_inst A BY CH PRE :=
  intros; eapply printf_common_int1 with (pre := zb8 PRE); pci A BY CH.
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
Definition FMT_USAGE : Z := Symbols.Asan.Sec.s_rodata_p54fb.
Definition FMT_CANTOPEN : Z := Symbols.Asan.Sec.s_rodata_pd337.
Definition FMT_CANTOPEN_chars : list Z := [99; 108; 105; 58; 32; 99; 97; 110; 110; 111; 116; 32; 111; 112; 101; 110; 32; 37; 115; 10]%Z.
Definition FMT_READERR : Z := Symbols.Asan.Sec.s_rodata_pd34c.
Definition FMT_READERR_chars : list Z := [99; 108; 105; 58; 32; 114; 101; 97; 100; 32; 101; 114; 114; 111; 114; 32; 111; 110; 32; 37; 115; 10]%Z.
Lemma fmt_usage_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_USAGE (zb8 FMT_USAGE_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_USAGE FMT_USAGE_chars. Qed.
Lemma fmt_cantopen_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_CANTOPEN (zb8 FMT_CANTOPEN_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_CANTOPEN FMT_CANTOPEN_chars. Qed.
Lemma fmt_readerr_bytes : forall m, mem_inv asegs m -> bytes_at asegs m FMT_READERR (zb8 FMT_READERR_chars ++ [Z_to_bv 8 0]).
Proof using . ltac2:(PinC.pin_clear []). img_strz FMT_READERR FMT_READERR_chars. Qed.
End CANSEC3.
Ltac pcs_inst A BY CH PRE :=
  intros; eapply printf_common_str1 with (pre := zb8 PRE); pci A BY CH.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import C7_6.F_irt C7_2.F_rip C7_2.F_tryinit C7_6.I_printf_lib C7_9.I_printf_common C7_9.I_printf_formats.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].
Local Ltac solve_store ::= solve_store_guarded.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Notation rt_ckpf m := (rw_cells asegs m 0x133578 [C8 (Z_to_bv 64 4294967296)]).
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
        F (Z_to_bv 64 0x45b30) fc None m (seg_rom asegs)).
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
        F (Z_to_bv 64 0x44fc0) fc None m (seg_rom asegs)).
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
        F (Z_to_bv 64 0x45f4c) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@MI; @m; @A]).
  intros until s2v. intros MI FR SZ RR. pose proof (rw_cells_bound _ _ _ _ FR) as B.
  rewrite cells_size_app, SZ in B. cbn in B.
  apply (proj1 (rw_cells_app _ _ _ _ _)) in FR. destruct FR as [FR FRV].
  do 6 zstep. apply evtF_done. reflexivity.
Qed.
End CANSEC1.
Ltac iprem :=
  lazymatch goal with
  | |- evtF _ _ _ _ => idtac
  | |- mem_inv _ _ => first [assumption | eassumption]
  | |- context [bv_unsigned (Z_to_bv 64 _)] => rewrite !unsigned_lit by lia; iprem
  | |- stk _ _ _ _ => first [assumption | eassumption]
  | |- rw_cells _ _ _ _ => rewrite ?Z_to_bv_bv_unsigned; first [assumption | eassumption]
  | |- shadow_bytes _ _ _ _ => first [assumption | eassumption]
  | |- bytes_at _ _ _ _ => first [assumption | eassumption]
  | |- unpoisoned _ _ _ => first [assumption | eassumption]
  | |- wr_at _ _ _ _ => first [assumption | eassumption]
  | |- app_blk _ _ => first [assumption | eassumption]
  | |- Forall _ _ => first [assumption | eassumption]
  | |- _ = Z_to_bv 64 _ => first [reflexivity | assumption | symmetry; assumption]
  | |- rng _ _ _ => first [ assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | unfold KHIGH, sf_hide in *; lia] end]
  | |- ?g => unfold KHIGH, sf_hide in *; first [assumption | lia]
  end.
Section CANSEC2.
Context {rc : runConstT}.
Definition fprintf_i_mid (ra sp gp tp s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 x13 x14 x15 x16 x17 t3 t4 t5 t6 m' j32,
    ms' = MS (mkR (Z_to_bv 64 0x45f4c) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp t0 t1 t2
                  a1 a0 a0 a1 (Z_to_bv 64 (bv_unsigned sp - 48)) x13 x14 x15 x16 x17
                  (Z_to_bv 64 (bv_unsigned sp - 48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x8f2f8) fc None m' (seg_rom asegs)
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
       evtF asegs RNG Q (MS (mkR (Z_to_bv 64 0x45f0c) (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp x5 x6 x7 a1 a0
                              (Z_to_bv 64 0x1e98c) a1 (Z_to_bv 64 (bv_unsigned sp + -48)) x13 x14 x15 x16 x17
                              (Z_to_bv 64 (bv_unsigned sp + -48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                            F (Z_to_bv 64 0x44ff8) fc None m1 (seg_rom asegs))) ->
    evtF asegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 0x45e8c) fc None m (seg_rom asegs)).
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
    recell CKPc 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    carve_frame 112%nat ST0.
    do 15 zstep. zstep.
    call_sp tryinit_spec. all: match goal with |- ?g => idtac "=="; idtac g end. all: iprem.
    zstep. if_cases K1; zify_cond K1. { exfalso. clear -K1. cbv in K1. lia. } clear K1.
    zstep. zstep. zstep.
    call_sp tryinit_spec. all: iprem.
    zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2. cbv in K2. lia. } clear K2.
    do 3 zstep. zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. zstep. if_cases K3; zify_cond K3. { exfalso. clear -K3. cbv in K3. lia. } clear K3.
    do 4 zstep. zstep.
    eapply K; try assumption; eassumption.
  Qed.
  Hypothesis PCI : printf_common_int_stmt A n.
  Lemma fprintf_i_pre_int :
    evtF asegs RNG MID (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 0x45e8c) fc None m (seg_rom asegs)).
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
    call_sp PCI. all: iprem.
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
                         F (Z_to_bv 64 0x45e8c) fc None m (seg_rom asegs)).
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
    call_sp PCS. all: iprem.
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
    ms' = MS (mkR (Z_to_bv 64 0x45b30) (Z_to_bv 64 (bv_unsigned sp - 96)) gp tp t0 t1 t2
                  a0 (Z_to_bv 64 0x9de28) (Z_to_bv 64 0x9de28) a0 a1 x13 x14 x15 x16 x17
                  a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x8f2f8) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2416, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp - 96)
    /\ rw_cells asegs m' (bv_unsigned sp - 48) [CB 24 j24; C8 s1; C8 s0; C8 ra]
    /\ rw_cells asegs m' (bv_unsigned sp - 96) [CB 16 j16; C8 s2; C8 a1; C8 a0; C8 (Z_to_bv 64 0x44fc0)]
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
          F (Z_to_bv 64 0x44f5c) fc None m (seg_rom asegs)).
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
    recell CKPc 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    carve_frame 48%nat ST0.
    do 7 zstep. zstep.
    call_sp tryinit_spec. all: iprem.
    zstep. if_cases K1; zify_cond K1. { exfalso. clear -K1. cbv in K1. lia. } clear K1.
    do 3 zstep. zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2. cbv in K2. lia. } clear K2.
    do 4 zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) => lazymatch goal with MU1 : munch _ m m1 |- _ =>
      assert (FZ1 : shadow_bytes m1 (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z))
        by (eapply shadow_bytes_munch; [exact FZ | exact MU1 |]; cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia)
    end end.
    change (?P) with (sf_hide P) in FZ.
    call_sp PCI. all: iprem.
    clear FZ1.
    do 4 zstep. zstep.
    do 7 zstep. zstep.
    match goal with H : stk asegs _ lo (bv_unsigned sp + -48) |- _ => carve_frame 48%nat H end.
    do 9 zstep. zstep.
    call_sp tryinit_spec. all: iprem.
    zstep. if_cases K3; zify_cond K3. { exfalso. clear -K3. cbv in K3. lia. } clear K3.
    do 3 zstep. zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. zstep. if_cases K4; zify_cond K4. { exfalso. clear -K4. cbv in K4. lia. } clear K4.
    do 4 zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) => lazymatch goal with MU1 : munch _ m m1 |- _ =>
      assert (FZ2 : shadow_bytes m1 (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0%Z))
        by (unfold sf_hide in FZ; eapply shadow_bytes_munch; [exact FZ | exact MU1 |]; cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia)
    end end.
    call_sp PCI. all: iprem.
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
        F (Z_to_bv 64 0x44f5c) fc None m (seg_rom asegs)).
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
        F (Z_to_bv 64 0x45e8c) fc None m (seg_rom asegs)).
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
        F (Z_to_bv 64 0x45e8c) fc None m (seg_rom asegs)).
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AsanOutputAndExit.
Module AD_emit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib Printf_pieces Printf_fmts F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit C7_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles MonadF.
Import C7_2.MonadF C7_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Strnlen_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Strnlen_iface
  AsanStatementsAndOutput.F_printf_iface AsanOutputAndExit.F_fwritex_stdout.
Import C7_2.F_vfprintf C7_9.F_vfprintf_stdout C7_9.I_printf_formats C7_9.I_printf_icpt.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto
  AsanStatementsAndWalkKit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
Import AsanStatementsAndWalkKit.AUri_kit AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac is_zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac lit_frames :=
  repeat match goal with
  | H : context [(bv_unsigned ?sp + ?a - ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a - ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z by lia
  | H : context [(bv_unsigned ?sp + ?a + ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a + ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z by lia
  end.
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition AEMIT_DEPTH : Z := 5728.
Lemma out_pieces_outsk : forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) ps,
  out_pieces get_so set_so ps = outsk (stdout_fwritex get_so set_so) ps (mret tt).
Proof using . ltac2:(PinC.pin_clear []). intros St get_so set_so ps. induction ps as [|p ps IH]; cbn [out_pieces outsk];
  [reflexivity|]. rewrite IH. reflexivity. Qed.
Section Emit.
  Hypothesis HSTRN : strnlen_a_stmt.
  Notation get_so := aps_so.
  Notation set_so := aset_so.
  Definition emit_printf_postA (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : amem) : unit -> APS -> footprint -> machine_state -> Prop :=
    fun _ st' RNG' ms' => RNG' = RNG /\ exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stdout_file m' (get_so st')
      /\ ssp_cells m' canary.
  Definition emit_printf_stmtA : Prop :=
    forall RNG (rstk : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : APS) (lo : Z) (canary : word) (v : Z),
      stdout_file m (get_so st) ->
      (-2^31 <= v < 2^31) -> bv_unsigned a1 mod 2^32 = v mod 2^32 ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AEMIT_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      ashenv m -> rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m -> rclean m RBstdout ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rrng RNG rstk -> rrng RNG RFMT -> rrng RNG RBstdout ->
      implMA RNG (s_emit get_so set_so v) st
             (emit_printf_postA RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AEMIT_PRINTF) fc None m (seg_rom asegs)).
  Theorem emit_printf_proofA : emit_printf_stmtA.
  Proof using HSTRN. ltac2:(PinC.pin_clear [@HSTRN]).
    unfold emit_printf_stmtA. intros until v. intros SF VR VA1 ST LO KH SPHI SSP MI FRM ENV RCS RSlo RShi ROD RCB RGstk RGimg RRS RRF RRB.
    unfold AEMIT_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU1.
    unfold s_emit, stdout_vprintf.
    rewrite (out_pieces_outsk APS get_so set_so (pieces_pct_d v)).
    apply implMA_fold. unfold AEMIT_PRINTF. ienter.
    carve_frame 80%nat ST.
    do 15 zs.
    zs.
    assert (AW : appW [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z) by solve_appW.
    assert (AS : ashsafe [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z) by solve_ashsafe.
    xport_env ENV MU WM as ENV1. pose proof (rodata_sh0_frame _ _ _ ROD MU WM AW) as ROD1.
    pose proof ENV1 as (Hgot & _ & Hshb & Hini & _ & _ & Hrpf & _ & _ & _ & _ & _ & Hckp & _).
    assert (FZ : shadow_bytes m0 (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64)) (fun _ => 0)) by (apply (rodata_sh0_fmt _ FMT_D 3 ROD1); unfold FMT_D; lia).
    assert (RSHF : rng RNG (shad (FMT_D - 64)) (shad (FMT_D + 3 + 64) - shad (FMT_D - 64))).
    { unfold rrng, RFMT in RRF. cbn [r_rlo r_rhi] in RRF. eapply rng_sub'; [exact RRF|]. rewrite !shad_div. unfold FMT_D, ASHOFF. lia. }
    call_sp (vprintf_i_pre_d RNG).
    all: lazymatch goal with
         | |- evtF _ _ _ _ => idtac
         | |- stk _ _ _ _ => exact ST
         | |- rng _ _ _ => first [assumption | eapply rng_sub'; [exact RGstk | lia]]
         | |- _ => first [assumption | reflexivity | lia]
         end.
    lit_frames.
    apply (proj1 (rw_cells_app asegs _ _ [_;_;_] _)) in FR. destruct FR as [FR VAC]. cbn [cells_size csize Nat.add app] in VAC.
    replace (bv_unsigned sp + -80 + Z.of_nat 24)%Z with (bv_unsigned sp + -56)%Z in VAC by lia.
    pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
    change (le8 a1 ++ le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a1; a2; a3; a4; a5; a6; a7]) in VAA.
    clear ENV1 ROD1 Hgot Hshb Hini Hrpf Hckp FZ RSHF.
    xport_env ENV MU WM as ENV2. pose proof (rodata_sh0_frame _ _ _ ROD MU WM AW) as ROD2.
    pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2. pose proof (rclean_transport _ _ _ _ RCB MU WM AW) as RCB2.
    apply evtF_done.
    pose proof (vfprintf_stdout_proof get_so set_so aps_get_set' aps_set_set' fwritex_stdout_proof HSTRN) as VF.
    unfold vfprintf_stdout_stmt in VF. cbv zeta in VF.
    eapply implF_epost_evtF.
    { eapply VF with (A := FMT_D) (VA := (bv_unsigned sp + -56)%Z) (fmt := FMT_pct_d) (slots := [a1; a2; a3; a4; a5; a6; a7]) (args := [PA_i v])
                     (r := pct_d_len v) (lo := lo) (canary := canary) (rstk := rstk) (rfmt := RFMT);
        clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
      all: try reflexivity. all: try lia.
      - eapply stdout_file_stk; [exact SF | exact MU1 | exact WM | unfold GLOBALS_TOP; lia].
      - apply fmt_bytes_at; [assumption | vm_compute; reflexivity | unfold FMT_D; lia | vm_compute; discriminate].
      - unfold FMT_pct_d. forall_range.
      - exact VAA.
      - cbn [args_ok arg_ok]. split; [|exact I]. split; [lia | exact VA1].
      - apply printf_pieces_pct_d. lia.
      - assumption.
      - split; assumption.
      - assumption.
      - exact FRM.
      - unfold FMT_D. lia.
      - unfold FMT_D, FMT_pct_d. cbn [length]. lia.
      - exact ENV2.
      - exact RCS2.
      - apply rodata_sh0_rclean. exact ROD2.
      - unfold inreg, RFMT, FMT_D, FMT_pct_d. cbn. lia.
      - unfold inreg, RFMT. cbn. lia.
      - exact RCB2.
      - eapply rng_sub'; [exact RGstk | lia].
      - exact RGimg.
      - eapply rng_sub'; [exact RGstk | cbn; lia].
      - exact RRS.
      - exact RRF.
      - exact RRB. }
    cbv beta. intros [[] st'] RNG' ms' [-> P]. clear MU1.
    unfold vfprintf_stdout_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret. clear VF. cbn [fst snd] in *.
    eapply evtF_cut.
    { eapply (vfprintf_i_post RNG); rewrite ?unsigned_lit by lia; [exact MI3 | exact PC1 | eapply rng_sub'; [exact RGstk | lia]]. }
    cbv beta. intros ms' ->. rewrite !unsigned_lit by lia. lit_frames. fix_ret.
    eapply evtF_cut.
    { eapply (vprintf_i_post RNG); rewrite ?unsigned_lit by lia; [exact MI3 | eassumption | eapply rng_sub'; [exact RGstk | lia]]. }
    cbv beta. intros ms' ->. rewrite !unsigned_lit by lia. lit_frames. fix_ret.
    zs. zs. zs.
    lazymatch goal with P1 : rw_cells _ ?mm (bv_unsigned sp + -176)%Z _, S : stk _ _ lo _ |- _ => release_frame P1 S (bv_unsigned sp + -128)%Z end.
    lazymatch goal with P0 : rw_cells _ ?mm (bv_unsigned sp + -128)%Z _, S : stk _ _ lo _ |- _ => release_frame P0 S (bv_unsigned sp + -80)%Z end.
    lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80)%Z ?hd, VAC : rw_cells _ ?mm (bv_unsigned sp + -56)%Z ?rest |- _ =>
      assert (FALL : rw_cells asegs mm (bv_unsigned sp + -80) (hd ++ rest));
      [ apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FR|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact VAC | lia]
      | clear FR VAC ] end.
    cbn [app] in FALL.
    lazymatch goal with S : stk _ _ lo _ |- _ => release_frame FALL S (bv_unsigned sp) end.
    apply evtF_done. unfold emit_printf_postA. split; [reflexivity|]. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|]. split; [exact SF3|]. exact SSP3.
  Qed.
End Emit.
End CANSEC1.
End AD_emit.
Module AD_target_run.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver ProgramModel AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_syscalls.
Import AsanStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import MonadF.
Import C7_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Strnlen_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Strnlen_iface
  AsanStatementsAndOutput.F_printf_iface.
Import C7_2.I_memcpy.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface C7_2.AD_kit C7_9.AD_emit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ first [ fp_cover8
                        | unfold sub_fp; cbn [outside]; intros; Zify.zify; xlia zchecker
                        | unfold sub_fp; cbn [outside]; sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | unfold sub_fp; cbn [outside]; intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
Notation wz := (Z_to_bv 64).
Lemma bad_test : forall r, -2^31 <= r < 2^31 ->
  negb (bv_ltu (Z_to_bv 64 (bv_swrap 32 (Z.land r 18446744073709551615 + -1))) (Z_to_bv 64 (-2))) = ((r =? 0) || (r =? -1))%bool.
Proof.
  intros r Hr. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z. change (2 ^ Z.of_N 32)%Z with 4294967296%Z.
  change (4294967296 / 2)%Z with 2147483648%Z. change (2^64) with 18446744073709551616.
  destruct (Z.eqb_spec r 0) as [->|N0]; [vm_compute; reflexivity|].
  destruct (Z.eqb_spec r (-1)) as [->|N1]; [vm_compute; reflexivity|].
  cbn [orb]. apply Bool.negb_false_iff. apply Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.
Section CANSEC1.
Context {rc : runConstT}.
Section RUN.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Hypothesis ATEXIT : atexit_guard_specA_stmt.
  Let EMIT : emit_printf_stmtA := emit_printf_proofA HSTRN.
  Variables (L : alayout) (RNG00 : footprint) (rstk : region) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m0 : amem)
            (LB : list ablock) (p : AsanCtrl.aptr) (A cap Lc : Z) (content : list Z) (lo : Z) (canary : word).
  Hypothesis INLB : In (HB p A cap) LB.
  Hypothesis HLBH : forall b, In b LB -> exists p' A' n', b = HB p' A' n'.
  Hypothesis FC : Forall (fun c => 0 <= c < 256) content.
  Hypothesis LC : zlength content <= cap.
  Hypothesis CAP : cap <= 2^26.
  Hypothesis L0 : 0 <= Lc.
  Hypothesis L6 : 6 + Lc <= zlength content.
  Hypothesis SP16 : bv_unsigned sp mod 16 = 0.
  Hypothesis SPG : bv_unsigned sp + 128 = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= lo.
  Hypothesis CEIL : ATOP <= lo.
  Hypothesis SPHI : bv_unsigned sp < 2^47.
  Hypothesis LO : lo <= bv_unsigned sp - ATARGET_RUN_STACK.
  Hypothesis RSlo : r_lo rstk <= lo.
  Hypothesis RShi : bv_unsigned sp <= r_hi rstk.
  Hypothesis RSceil : ATOP <= r_rlo rstk.
  Hypothesis HUL : HU L.
  Hypothesis UM1 : In [AMALLOC_PC; Symbols.Asan.s_target_run_p64] (al_U L).
  Hypothesis UF1 : In [AFREE_PC; Symbols.Asan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Hypothesis HLB : forall b, In b LB -> 0x5f7000 <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Notation usp := (bv_unsigned sp).
  Notation tpv := (Z_to_bv 64 ATP).
  Notation SPF := (Z_to_bv 64 (bv_unsigned sp + -80)).
  Notation M2 := (Z_to_bv 64 (-2)).
  Definition plen : Z := zlength content - 6 - Lc.
  Definition PAY : Z := A + 6 + Lc.
  Definition payload : list Z := skipn (Z.to_nat (6 + Lc)) content.
  Definition cfg : Z := if 0 <? Lc then znth content 2 else 0.
  Definition calls : Z := 1 + Z.land cfg 3.
  Definition LBT (own : option (AsanCtrl.aptr * Z)) : list ablock :=
    match own with None => LB | Some (q, D) => HB q D plen :: LB end.
  Definition dptr (own : option (AsanCtrl.aptr * Z)) : Z := match own with None => AEMPTY | Some (_, D) => D end.
  Definition oreg (own : option (AsanCtrl.aptr * Z)) : Z := match own with None => 0 | Some (_, D) => D end.
  Definition omodel (own : option (AsanCtrl.aptr * Z)) : option AsanCtrl.aptr := match own with None => None | Some (q, _) => Some q end.
  Definition FRAME (m : amem) : Prop :=
    exists j0 : list byte, rw_cells asegs m (usp + -80) [CB 8 j0; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Definition RNGS (RNG : footprint) : Prop :=
    rng RNG lo (usp + 128 - lo) /\ rng RNG lo (al_top L - lo) /\ rng_aimg RNG /\ rng_aimg_sh RNG /\ rng_fs L RNG
    /\ rrng RNG rstk /\ rrng RNG RFMT /\ rrng RNG RBstdout /\ fp_le RNG00 RNG.
  Lemma RNGS_mono : forall R R', fp_le R R' -> RNGS R -> RNGS R'.
  Proof using rng_fs rng_fs_mono L RNG00 rstk sp lo. ltac2:(PinC.pin_clear [@rng_fs; @rng_fs_mono; @L; @RNG00; @rstk;
    @sp; @lo; @m; @m']).
    intros R R' LE (G0 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8). unfold RNGS, rrng in *.
    repeat match goal with |- _ /\ _ => split end; try (eapply rng_fp_le; [exact LE|]; assumption).
    - eapply rng_fs_mono; eauto.
    - eapply fp_le_trans; eauto.
  Qed.
  Definition BASE (c : Z) (st : APS) (m : amem) : Prop :=
    FRAME m /\ harness_invA m
    /\ rodata_sh0 m /\ rclean m rstk /\ rclean m RBstdout
    /\ mem_inv asegs m /\ stk asegs m lo (usp + -80)
    /\ stdout_file m (aps_so st) /\ aps_ok L st /\ rw_cells asegs m ssp_guard [C8 canary]
    /\ rw_cells asegs m AAEF_INCB [C1 (Z_to_bv 8 c)] /\ atx_cells2 m
    /\ adrv_pres AI LB usp m0 m.
  Definition INV0 (own : option (AsanCtrl.aptr * Z)) (st : APS) (m : amem) : Prop :=
    BASE 0 st m /\ bytes_at asegs m (dptr own) (zbytes payload).
  Definition INV (own : option (AsanCtrl.aptr * Z)) (RNG : footprint) (st : APS) (m : amem) : Prop :=
    AHEAP AI L RNG (aps_m st) (LBT own) m /\ RNGS RNG /\ INV0 own st m.
  Notation DST own pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 rcw k b t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 SPF gp tpv t0 t1 t2 (wz plen) (wz (dptr own)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (oreg own)) rcw (wz AINIT_FLAG) (wz k) (wz b) M2 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).
  Definition RUNST0 (own : option (AsanCtrl.aptr * Z)) (pc : Z) (k : Z) (rcw : word) (b : Z) (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : amem),
      ms = DST own pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 rcw k b t3 t4 t5 t6 F fc m
      /\ frm0 fc /\ INV own RNG st m.
  Definition RUNST (own : option (AsanCtrl.aptr * Z)) (pc : Z) (k b : Z) (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    (exists rcw, RUNST0 own pc k rcw b RNG st ms) /\ 0 <= b <= 1.
  Lemma facts : 0 <= plen /\ plen < 2^26 /\ zlength payload = plen /\ 0 <= cfg < 256 /\ 1 <= calls <= 4 /\ PAY = A + 6 + Lc.
  Proof using rc sp A cap Lc content FC LC CAP L0 L6. ltac2:(PinC.pin_clear [@rc; @sp; @A; @cap; @Lc; @content; @FC;
    @LC; @CAP; @L0; @L6; @m; @m']).
    unfold calls, cfg, plen, payload, PAY. unfold zlength in *. rewrite length_skipn.
    assert (CF : 0 <= (if 0 <? Lc then znth content 2 else 0) < 256).
    { destruct (0 <? Lc); [|lia]. unfold znth. destruct (Z.ltb_spec 2 0); [lia|].
      assert (LT : (Z.to_nat 2 < length content)%nat) by lia.
      pose proof (proj1 (Forall_forall _ _) FC _ (nth_In content 0 LT)) as X. cbn beta in X. lia. }
    pose proof (land3_range (if 0 <? Lc then znth content 2 else 0) ltac:(lia)).
    repeat split; lia.
  Qed.
  Lemma LO' : lo <= usp - 80 - AHARNESS_STACK.
  Proof using rc sp lo LO. ltac2:(PinC.pin_clear [@rc; @sp; @lo; @LO; @m; @m']). unfold ATARGET_RUN_STACK in LO. lia.
    Qed.
  Lemma geo : 0x10007fff8000 <= lo /\ 0x7fff7f800000 <= lo /\ lo <= usp - 80 - 16384 /\ 0 <= usp < 2^47 /\ usp mod 16 = 0.
  Proof using rc sp lo SP16 BOT CEIL SPHI LO. ltac2:(PinC.pin_clear [@rc; @sp; @lo; @SP16; @BOT; @CEIL; @SPHI; @LO; @m;
    @m']).
    pose proof LO' as L'. unfold AHARNESS_STACK in L'. pose proof CEIL as C. atop_facts.
    pose proof (bv_unsigned_in_range 64 sp). repeat split; try lia.
  Qed.
  Lemma trun_init : forall RNG (Q : machine_state -> Prop) (tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk asegs m lo usp -> mem_inv asegs m -> atrun_cells0 m ->
    rw_cells asegs m AGOT_FUZZ_INIT [C8 (wz AFUZZ_INIT)] ->
    rng RNG lo (usp + 128 - lo) -> rng_aimg RNG ->
    (forall (m' : amem) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
        FRAME m' -> stk asegs m' lo (usp + -80) ->
        munch [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1); (AATX, AATX + AATX_N)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
        rw_cells asegs m' AINIT_FLAG [C1 (Z_to_bv 8 1)] -> rw_cells asegs m' AAEF_INCB [C1 (Z_to_bv 8 0)] -> atx_cells2 m' ->
        evtF asegs RNG Q (MS (mkR x1 SPF gp tp x5 x6 x7 a3 a2 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                   a1 a0 (wz AINIT_FLAG) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                             F (Z_to_bv 64 0x8038c) fc None m' (seg_rom asegs))) ->
    evtF asegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 ATARGET_RUN) fc None m (seg_rom asegs)).
  Proof using rc ATEXIT ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo SP16 BOT CEIL SPHI LO. ltac2:(PinC.pin_clear
    [@rc; @ATEXIT; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @lo; @SP16; @BOT; @CEIL;
    @SPHI; @LO; @m; @m']).
    intros until m. intros ST MI TR GFI RSTK RIMG K. pose proof geo as (G1 & G2 & G3 & G4 & G5).
    destruct TR as (PI & CB0 & (AX1 & F1 & A1) & (cdt & thr & sec & tm1 & LIBC)).
    unfold AINIT_FLAG, AGOT_FUZZ_INIT, AFUZZ_INIT, AAEF_INCB, ALIBC in *.
    pose proof (munch_refl [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1); (AATX, AATX + AATX_N)] m) as MU. pose proof
      (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1)] m) as MU1.
    unfold AINIT_FLAG, AATX, AATX_N in MU. unfold AINIT_FLAG in MU1.
    assert (EATX : AATX = Symbols.Asan.s_finished_atexit) by reflexivity. assert (EATXN : AATX_N = 544) by reflexivity.
    unfold ATARGET_RUN. sort_lits.
    zstep. carve_frame 80%nat ST.
    do 9 zstep.
    do 8 zstep. if_cases K0; zify_cond K0; [| exfalso; lia]. clear K0.
    do 5 zstep.
    lazymatch type of MU1 with munch _ _ ?mx =>
      pose proof (atx_cells1_agree _ m mx (magree_of_munch asegs _ _ _ MU1 WM) ltac:(intros a Ha; unfold atx_addrA in
        Ha; rewrite EATX, EATXN in Ha; cbn; lia) AX1) as AX1' end.
    clear MU1. let T := type of F1 in change T with (id T) in F1. let T := type of A1 in change T with (id T) in A1.
    call_sp (ATEXIT RNG);
      try first [ eassumption
                | unfold AAEF_GUARD; reflexivity
                | lia
                | eapply rng_sub'; [exact RSTK | lia] ].
    clear F1 A1. zstep. if_cases K1; zify_cond K1; [| exfalso; revert K1; clear; intros K1; rewrite ?unsigned_lit in K1
      by lia; lia]. clear K1.
    do 3 zstep. if_cases K2; zify_cond K2; [| exfalso; revert K2; clear; intros K2; rewrite ?unsigned_lit in K2 by lia;
      lia]. clear K2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => eapply (K mx) end.
    - lazymatch goal with H : rw_cells asegs _ (usp + -80) _ |- _ => eexists; exact H end.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
  Qed.
  Section AfterCallee.
    Variables (LX : list ablock) (SP' : Z) (m m' : amem).
    Hypothesis HP : aheap_pres CI LX SP' m m'.
    Hypothesis HS : astk_shadow_pres SP' m m'.
    Hypothesis SPlo : lo <= SP'.
    Hypothesis SPhi : SP' <= usp + -80.
    Hypothesis SP8 : SP' mod 8 = 0.
    Hypothesis HL : forall b, In b LB -> In b LX.
    Let AG : magree asegs (dcli CI LX SP') m m' := magree_of_dpost CI LX SP' m m' HP HS.
    Lemma ci_drv : forall lo' hi' a, In (lo', hi') drv_img_ranges -> lo' <= a < hi' -> dcli CI LX SP' a.
    Proof using rc AI DRV_CI sp LX SP'. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @sp; @LX; @SP'; @m; @m']). intros lo'
      hi' a Hin Ha. left. right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin| cbn; lia]. Qed.
    Lemma ci_drv_sh : forall lo' hi' a, In (lo', hi') drv_img_ranges -> shad lo' <= a < shad hi' -> lo' mod 8 = 0 -> hi' mod 8 = 0 -> dcli CI LX SP' a.
    Proof using rc AI DRV_CI sp LX SP'. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @sp; @LX; @SP'; @m; @m']).
      intros lo' hi' a Hin Ha H8' H8. left. right; right; right. exists (8 * (a - ASHOFF)). split.
      - right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin|]. cbn. rewrite !shad_div in Ha. unfold ASHOFF in *. Z.div_mod_to_equations. lia.
      - rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia.
    Qed.
    Lemma stack_dcli : forall a, usp + -80 <= a < usp -> dcli CI LX SP' a.
    Proof using rc AI sp lo SP16 BOT CEIL SPHI LO LX SP' SPlo SPhi. ltac2:(PinC.pin_clear [@rc; @AI; @sp; @lo; @SP16;
      @BOT; @CEIL; @SPHI; @LO; @LX; @SP'; @SPlo; @SPhi; @m; @m']). intros a Ha. pose proof geo. left. left. lia. Qed.
    Lemma stack_sh_dcli : forall RLO RHI a, ATOP <= RLO -> RHI <= KEND -> shad RLO <= a < shad RHI -> dcli CI LX SP' a.
    Proof using rc AI sp lo BOT LX SP' SPlo SPhi SP8. ltac2:(PinC.pin_clear [@rc; @AI; @sp; @lo; @BOT; @LX; @SP'; @SPlo;
      @SPhi; @SP8; @m; @m']).
      intros RLO RHI a H1 H2 Ha. destruct (Z.lt_ge_cases a (shad SP')) as [LT|GE].
      - right. pose proof (shad_mono ATOP RLO H1). lia.
      - left. right; right; right. exists (8 * (a - ASHOFF)). split.
        + left. rewrite !shad_div in *. unfold ASHOFF, KEND in *. Z.div_mod_to_equations. lia.
        + rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia.
    Qed.
    Lemma BASE_after_dpost : forall c st st' RNG' LX',
      BASE c st m ->
      AHEAP AI L RNG' (aps_m st') LX' m' -> aps_rest st' = aps_rest st ->
      mem_inv asegs m' -> stk asegs m' lo (usp + -80) ->
      BASE c st' m'.
    Proof using rc AI DRV_CI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB lo canary SP16 BOT CEIL SPHI LO RSceil LX SP' m
      m' HP HS SPlo SPhi SP8 HL. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4;
      @s5; @s6; @s7; @m0; @LB; @lo; @canary; @SP16; @BOT; @CEIL; @SPHI; @LO; @RSceil; @LX; @SP'; @m; @m'; @HP; @HS;
      @SPlo; @SPhi; @SP8; @HL; @AG]).
      intros c st st' RNG' LX' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) AH' ESO MI' ST'.
      pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof RSceil as RSC. atop_facts.
      split. { unfold FRAME in *. destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros
        a Ha; apply stack_dcli; cbn in Ha; lia]. }
      split.
      { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha.
        destruct (Z.lt_ge_cases a 0x7fffc52c);
          [ apply (ci_drv_sh Symbols.Asan.s_crc_table 0x22960); [unfold drv_img_ranges; cbn; clear; tauto| rewrite
            !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity]
          | apply (ci_drv_sh Symbols.Asan.Sec.s_rodata_p12680 0x22a00); [unfold drv_img_ranges; cbn; clear; tauto|
            rewrite !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity] ]. }
      split. { eapply rodata_sh0_magree; [exact AG| | exact ROD]. intros a Ha. apply (ci_drv_sh 0x10000 0x20cc0);
        [unfold drv_img_ranges; cbn; clear; tauto| exact Ha| reflexivity| reflexivity]. }
      split. { eapply rclean_magree; [exact AG| | exact RCS]. intros a Ha. destruct RCS as [(_ & HL64 & _) _]. unfold
        hull64 in HL64.
               apply (stack_sh_dcli (r_rlo rstk) (r_rhi rstk)); [atop_facts; lia| lia| exact Ha]. }
      split. { eapply rclean_magree; [exact AG| | exact RCB]. intros a Ha. unfold RBstdout in Ha. cbn [r_rlo r_rhi] in
        Ha.
               apply (ci_drv_sh Symbols.Asan.s_ofl_lock 0x5f54d0); [unfold drv_img_ranges; cbn; clear; tauto| |
                 reflexivity
                 | reflexivity].
               rewrite !shad_div in *. unfold ASHOFF in *. lia. }
      split; [exact MI'|]. split; [exact ST'|].
      split. { rewrite (aps_so_of_rest _ _ ESO). eapply stdout_file_magree; [exact AG| | exact SO]. intros a [Ha|Ha].
               - apply (ci_drv RSTDOUT (RSTDOUT + 232)); [unfold drv_img_ranges; cbn; clear; tauto| exact Ha].
               - apply (ci_drv Symbols.Asan.s_ofl_lock 0x5f54d0); [unfold drv_img_ranges; cbn; clear; tauto| cbn in Ha
                 |- *; lia]. }
      split. { eapply aps_ok_rest; [exact ESO| exact RK]. }
      split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply (ci_drv
        Symbols.Asan.s___stack_chk_guard 0x5f49d8); [unfold
        drv_img_ranges; cbn; clear; tauto|].
               unfold ssp_guard in Ha. cbn in Ha. lia. }
      split. { eapply rw_cells_magree; [exact AG| exact CB|]. intros a Ha. apply (ci_drv
        Symbols.Asan.s_target_run_initialized 0x5d4070); [unfold
        drv_img_ranges; cbn; clear; tauto|]. unfold AAEF_INCB in Ha. cbn in Ha. lia. }
      split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply (ci_drv
        Symbols.Asan.s_finished_atexit 0x5f4c00); [unfold
        drv_img_ranges; cbn; clear; tauto|]. unfold atx_addrA, AATX, AATX_N in Ha. lia. }
      eapply adrv_pres_trans; [exact DP|]. intros a Ha [Hc|Hs] Hx.
      - apply AG; [exact Ha|]. eapply dcli_weaken; [left; exact Hc| lia| lia| lia| exact HL].
      - apply AG; [exact Ha|]. eapply dcli_weaken; [right; exact Hs| lia| lia| lia| exact HL].
    Qed.
    Lemma bytes_after_dpost : forall D bs,
      bytes_at asegs m D bs ->
      ((exists q n, In (HB q D n) LX /\ Z.of_nat (length bs) <= n) \/ (exists lo' hi', In (lo', hi') drv_img_ranges /\ lo' <= D /\ D + Z.of_nat (length bs) <= hi')
       \/ (exists q B n, In (HB q B n) LX /\ B <= D /\ D + Z.of_nat (length bs) <= B + n)) ->
      bytes_at asegs m' D bs.
    Proof using rc AI DRV_CI sp lo BOT LX SP' m m' HP HS SPlo SPhi. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @sp; @lo;
      @BOT; @LX; @SP'; @m; @m'; @HP; @HS; @SPlo; @SPhi; @AG]).
      intros D bs HBY HW. eapply bytes_at_magree; [exact AG| exact HBY|]. intros a Ha.
      destruct HW as [(q & n & Hin & Hn)|[(lo' & hi' & Hin & H1 & H2)|(q & B & n & Hin & H1 & H2)]].
      - left. right; right; left. exists (HB q D n). split; [exact Hin| cbn; lia].
      - apply (ci_drv lo' hi'); [exact Hin| lia].
      - left. right; right; left. exists (HB q B n). split; [exact Hin| cbn; lia].
    Qed.
  End AfterCallee.
  Lemma BASE_after_emit : forall cb st st' m m',
    BASE cb st m ->
    munch [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' -> wmono asegs m m' ->
    mem_inv asegs m' -> stk asegs m' lo (usp + -80) -> stdout_file m' (aps_so st') -> aps_resv st' = aps_resv st -> aps_atop st' = aps_atop st ->
    BASE cb st' m'
    /\ forall own, match own with None => plen = 0 | Some (_, D) => 0x5f7000 <= D /\ D + plen <= lo end ->
          bytes_at asegs m (dptr own) (zbytes payload) -> bytes_at asegs m' (dptr own) (zbytes payload).
  Proof using rc AI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB A cap Lc content lo canary FC LC CAP L0 L6 SP16 BOT CEIL
    SPHI LO HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7;
    @m0; @LB; @A; @cap; @Lc; @content; @lo; @canary; @FC; @LC; @CAP; @L0; @L6; @SP16; @BOT; @CEIL; @SPHI; @LO; @HLB;
    @CI_WF; @m; @m'; @AG]).
    intros cb st st' m m' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) MU WM MI' ST' SO' ERV EAT.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof facts as (PL0 & PLM & PLEN & _).
    pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
    assert (AW : appW [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z).
    { unfold appW. repeat constructor; cbn; unfold KLOW, KHIGH; lia. }
    assert (OUT : forall a, (usp + -80 <= a \/ (0x5f7000 <= a < lo) \/ (a < 0x10007fff8000 /\ ~
      (Symbols.Asan.s___stdout_FILE <= a < Symbols.Asan.s___stdout_FILE + 232) /\ ~ (Symbols.Asan.Sec.s_bss_p556d60 <= a
      < Symbols.Asan.Sec.s_bss_p556d60 + 1024)))
                            -> (fun a0 : Z => outside [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] a0) a).
    { intros a Ha. cbn. lia. }
    split.
    2:{ intros own HD PB. eapply bytes_at_magree; [exact AG| exact PB|]. intros a Ha. apply OUT. rewrite zbytes_length in Ha. unfold zlength in PLEN.
        destruct own as [[q D]|]; cbn [dptr] in Ha |- *; [lia| unfold AEMPTY in Ha; lia]. }
    split. { unfold FRAME in *. destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply OUT; cbn in Ha; lia]. }
    split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply OUT. lia. }
    split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact SO'|]. split; [destruct RK as [RK1 RK2]; split; [rewrite ERV; exact RK1| rewrite EAT; exact RK2]|].
    split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply OUT. unfold ssp_guard in Ha. cbn in Ha. lia. }
    split. { eapply rw_cells_magree; [exact AG| exact CB|]. intros a Ha. apply OUT. unfold AAEF_INCB in Ha. cbn in Ha. lia. }
    split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply OUT. unfold atx_addrA, AATX, AATX_N in Ha. lia. }
    eapply adrv_pres_trans; [exact DP|]. intros a Ha Hc Hx. apply AG; [exact Ha|]. apply OUT.
    unfold atrun_ivs, AINIT_FLAG in Hx. cbn in Hx. atop_facts.
    destruct Hc as [Hc|Hs].
    - destruct Hc as [X|[X|[(b & Hb & R)|(a' & X & ->)]]].
      + left; lia.
      + right; right. destruct X as (iv & Hiv & R). pose proof (AI_aci_img AI iv (DRV_CI' iv Hiv)) as B1 || pose proof (AI_aci_img AI iv Hiv) as B1.
        pose proof (CI_WF iv Hiv) as B0. unfold AIMG_HI in B1. lia.
      + right; left. destruct (HLB b Hb) as (B1 & B2 & B3). lia.
      + right; right. rewrite shad_div. unfold ASHOFF.
        assert (R : 0 <= a' < 2^47).
        { destruct X as [X|[(iv & Hiv & R)|(c & FA & n & Hin & R)]]; [atop_facts; lia| |].
          - pose proof (AI_aci_img AI iv Hiv). pose proof (CI_WF iv Hiv). unfold AIMG_HI in *. lia.
          - destruct (HLB _ Hin) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
        Z.div_mod_to_equations. lia.
    - right; right. rewrite !shad_div in Hs. unfold ASHOFF in Hs. pose proof geo. Z.div_mod_to_equations. lia.
  Qed.
  Lemma BASE_after_munch : forall cb st W m m',
    BASE cb st m -> munch W m m' -> wmono asegs m m' -> appW W ->
    (forall a, a < 0x5f7000 \/ 0x7fff7000 <= a < 0x10007fff8000 -> outside W a) ->
    (forall a, usp + -80 <= a -> outside W a) ->
    (forall b a, In b LB -> ab_addr b <= a < ab_addr b + ab_size b -> outside W a) ->
    mem_inv asegs m' -> stk asegs m' lo (usp + -80) ->
    BASE cb st m'.
  Proof using rc AI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB lo canary SP16 BOT CEIL SPHI LO HLB CI_WF.
    ltac2:(PinC.pin_clear [@rc; @AI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @m0; @LB; @lo;
    @canary; @SP16; @BOT; @CEIL; @SPHI; @LO; @HLB; @CI_WF; @m; @m'; @AG]).
    intros cb st W m m' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) MU WM AW Wlow Wstk Wblk MI' ST'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
    split. { unfold FRAME in *. destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply Wstk; cbn in Ha; lia]. }
    split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply Wlow. lia. }
    split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply stdout_file_magree; [exact AG| | exact SO]. intros a Ha. apply Wlow. lia. }
    split; [exact RK|].
    split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply Wlow. unfold ssp_guard in Ha. cbn in Ha. lia. }
    split. { eapply rw_cells_magree; [exact AG| exact CB|]. intros a Ha. apply Wlow. unfold AAEF_INCB in Ha. cbn in Ha. lia. }
    split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply Wlow. unfold atx_addrA, AATX, AATX_N in Ha. lia. }
    eapply adrv_pres_trans; [exact DP|]. intros a Ha Hc Hx. apply AG; [exact Ha|].
    destruct Hc as [Hc|Hs].
    - destruct Hc as [X|[X|[(b & Hb & R)|(a' & X & ->)]]].
      + apply Wstk. lia.
      + apply Wlow. destruct X as (iv & Hiv & R). pose proof (AI_aci_img AI iv Hiv). unfold AIMG_HI in *. lia.
      + apply (Wblk b a Hb R).
      + apply Wlow. rewrite shad_div. unfold ASHOFF.
        assert (R : 0 <= a' < 2^47).
        { destruct X as [X|[(iv & Hiv & R)|(c & FA & n & Hin & R)]]; [atop_facts; lia| |].
          - pose proof (AI_aci_img AI iv Hiv). pose proof (CI_WF iv Hiv). destruct R as [R1 R2]. unfold AIMG_HI in *. lia.
          - destruct (HLB _ Hin) as (B1 & B2 & B3). cbn in B1, B2, B3. atop_facts. lia. }
        right. Z.div_mod_to_equations. lia.
    - apply Wlow. rewrite !shad_div in Hs. unfold ASHOFF in Hs. right. atop_facts. Z.div_mod_to_equations. lia.
  Qed.
  Lemma AHEAP_after_emit : forall RNG st LX m m',
    AHEAP AI L RNG st LX m ->
    munch [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' -> wmono asegs m m' ->
    AHEAP AI L RNG st LX m'.
  Proof using rc AI DRV_CI L ra sp m0 lo SP16 BOT CEIL SPHI LO. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @L; @ra; @sp;
    @m0; @lo; @SP16; @BOT; @CEIL; @SPHI; @LO; @LX; @m; @m']).
    intros RNG st LX m m' AH MU WM. pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 & Y4 & _). atop_facts.
    eapply (AI_frame AI); [exact AH| exact MU| exact WM|].
    constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
    - left. left. lia.
    - left. right; left. exists (RSTDOUT, RSTDOUT + 232)%Z. split; [apply DRV_CI; cbn; clear; tauto| cbn; lia].
    - left. right; left. exists (Symbols.Asan.s_ofl_lock, 0x5f54d0)%Z. split; [apply DRV_CI; cbn; clear; tauto| cbn;
      lia].
  Qed.
  Lemma after_incb : forall c c' own RNG st m m',
    BASE c st m -> AHEAP AI L RNG (aps_m st) (LBT own) m -> bytes_at asegs m (dptr own) (zbytes payload) ->
    match own with None => plen = 0 | Some (_, D) => 0x5f7000 <= D end ->
    munch [(AAEF_INCB, AAEF_INCB + 1)] m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (usp + -80) ->
    rw_cells asegs m' AAEF_INCB [C1 (Z_to_bv 8 c')] ->
    BASE c' st m' /\ AHEAP AI L RNG (aps_m st) (LBT own) m' /\ bytes_at asegs m' (dptr own) (zbytes payload).
  Proof using rc AI DRV_CI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB A cap Lc content lo canary FC LC CAP L0 L6 SP16
    BOT CEIL SPHI LO. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6;
    @s7; @m0; @LB; @A; @cap; @Lc; @content; @lo; @canary; @FC; @LC; @CAP; @L0; @L6; @SP16; @BOT; @CEIL; @SPHI; @LO; @m;
    @m'; @AG]).
    intros c c' own RNG st m m' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) PX PB HD MU WM MI'
      ST' CB'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof facts as (PL0 & PLM & PLEN & _).
    pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
    assert (OUT : forall a, ~ (AAEF_INCB <= a < AAEF_INCB + 1) -> (fun a0 : Z => outside [(AAEF_INCB, AAEF_INCB + 1)]
      a0) a) by (intros a Ha; cbn; lia).
    assert (AW : appW [(AAEF_INCB, AAEF_INCB + 1)]%Z) by (unfold appW, AAEF_INCB; repeat constructor; cbn; unfold KLOW,
      KHIGH; lia).
    unfold AAEF_INCB in OUT.
    split; [| split].
    - split. { destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply OUT;
      cbn in Ha; lia]. }
      split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply OUT. lia. }
      split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
      split; [exact MI'|]. split; [exact ST'|].
      split. { eapply stdout_file_magree; [exact AG| | exact SO]. intros a Ha. apply OUT. rewrite ?RSTDOUT_eq,
        ?RSTDOUT_BUF_eq in Ha. cbn in Ha. lia. }
      split; [exact RK|].
      split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply OUT. unfold ssp_guard in Ha. cbn in Ha.
        lia. }
      split; [exact CB'|].
      split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply OUT. unfold atx_addrA, AATX, AATX_N
        in Ha. lia. }
      eapply adrv_pres_trans; [exact DP|]. intros a Ha Hc Hx. apply AG; [exact Ha|]. apply OUT. intros E. apply Hx.
      unfold atrun_ivs, AINIT_FLAG. cbn [rin_ivs]. right; right; left. lia.
    - eapply (AI_frame AI); [exact PX| exact MU| exact WM|].
      constructor; [| constructor]. cbn [fst snd]. left. right; left. exists (Symbols.Asan.s_target_run_initialized,
        0x5d4070)%Z. split; [apply
        DRV_CI; unfold drv_img_ranges; cbn; clear; tauto| cbn; unfold AAEF_INCB; lia].
    - eapply bytes_at_magree; [exact AG| exact PB|]. intros a Ha. apply OUT. rewrite zbytes_length in Ha. unfold zlength
      in PLEN.
      destruct own as [[q D]|]; cbn [dptr] in Ha |- *; [lia| unfold AEMPTY in Ha; lia].
  Qed.
  Lemma call_body : forall own k (rcw : word) b RNG st ms {B} (K : Z -> @Monad.M APS B) (Q : B -> APS -> footprint -> machine_state -> Prop),
    1 <= k <= 4 -> 0 <= b <= 1 -> match own with None => plen = 0 | Some _ => 0 < plen end -> RUNST0 own 0x803fc k rcw b RNG st ms ->
    (forall rc' RNG' st' ms', RUNST own (if k =? 1 then 0x80434 else 0x803fc) (k - 1) (bad_upd b rc') RNG' st' ms' -> implMA RNG' (K rc') st' Q ms') ->
    implMA RNG (rc' <- fuzz_oneA AAllocAsan payload ;; io_emit (ioA AAllocAsan) rc' ;;; K rc') st Q ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 m0 LB A cap Lc content lo canary HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO RSlo RShi RSceil HUL HLB CI_WF.
    ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @ASHENV; @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra;
    @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @A; @cap; @Lc; @content; @lo;
    @canary; @HLBH; @FC; @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @HLB;
    @CI_WF; @m; @EMIT; @m']).
    intros own k rcw b RNG st ms B K Q HK HB01 OWNZ R HKONT.
    destruct R as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & -> & FRM
      & (PX & RG & [BA PB])).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & LE00).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    assert (BOWN : match own with None => True | Some (_, D) => ablock_range D plen /\ 0x5f7000 <= D /\ D + plen <= ATOP
      end).
    { destruct own as [[q D]|]; [| exact I].
      pose proof (AI_block AI _ _ _ _ _ q D plen PX ltac:(left; reflexivity)) as (_ & BR & _).
      pose proof (AI_block_bounds AI _ _ _ _ _ (HB q D plen) PX ltac:(left; reflexivity)) as (B1 & B2 & B3). cbn in B1,
        B2, B3.
      unfold AIMG_HI in B1. split; [exact BR| lia]. }
    assert (HD : match own with None => plen = 0 | Some (_, D) => 0x5f7000 <= D end) by (destruct own as [[q D]|];
      [exact (proj1 (proj2 BOWN))| exact OWNZ]).
    pose proof BA as (_ & _ & _ & _ & _ & MI & ST & _ & _ & _ & CB & _ & _).
    pose proof (munch_refl [(AAEF_INCB, AAEF_INCB + 1)] m) as MU0. pose proof (wmono_refl asegs m) as WM0. unfold
      AAEF_INCB in MU0, CB.
    pose proof (conj BA (conj PX PB)) as KEEP. clear BA PX PB.
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
    destruct KEEP as (BA & PX & PB).
    lazymatch goal with |- implMA _ _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mA end.
    lazymatch goal with H : rw_cells asegs mA Symbols.Asan.s_oft_in_callback _ |- _ => rename H into CBA end.
    lazymatch goal with H : mem_inv asegs mA |- _ => rename H into MIA end.
    lazymatch goal with H : stk asegs mA _ _ |- _ => rename H into STA end.
    destruct (after_incb 0 1 own RNG st m mA BA PX PB HD MU0 WM0 MIA STA CBA) as (BA1 & P & PB1).
    clear MU0 WM0 BA PX PB. try clear MI. try clear ST.
    pose proof BA1 as (FRa & HIa & RODa & RCSa & RCBa & _ & _ & SOa & RKa & GUa & CBa & AX2a & DPa).
    eapply implMA_bind.
    {
      eapply (FUZZ L RNG) with (lo := lo) (LB := LBT own) (D := dptr own) (payload := payload) (rstk := rstk);
        rewrite ?(unsigned_lit (usp + -80)) by lia.
      - exact P.
      - intros b0 Hb. destruct own as [[q D]|]; cbn [LBT] in Hb; [destruct Hb as [<-|Hb]; [exists q, D, plen;
        reflexivity|]|]; exact (HLBH b0 Hb).
      - destruct own as [[q D]|]; cbn [dptr LBT].
        + left. exists q. rewrite PLEN. split; [left; reflexivity| lia].
        + right. split; [| reflexivity]. apply length_zero_iff_nil. unfold zlength in PLEN. lia.
      - exact PB1.
      - unfold payload. apply Forall_skipn'. exact FC.
      - destruct own as [[q D]|]; cbn [dptr]; [destruct BOWN as ((_ & _ & _ & X) & _); exact X| reflexivity].
      - lia.
      - exact HIa.
      - exact STA.
      - exact BOT.
      - pose proof LO'. lia.
      - lia.
      - clear -SP16 G4. Z.div_mod_to_equations. lia.
      - exact RCSa.
      - exact RSlo.
      - lia.
      - exact RSceil.
      - rewrite PLEN. reflexivity.
      - exact MIA.
      - exact FRM.
      - reflexivity.
      - reflexivity.
      - rewrite PLEN. reflexivity.
      - reflexivity.
      - exact HUL.
      - exact RGtop.
      - exact RGimg.
      - exact RGimsh.
      - exact RGfs.
      - exact RRS.
      - exact RKa. }
    cbv beta. intros r st1 RNG1 ms1 PO.
    destruct PO as (LE1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1
                    & -> & RR & MI1 & FRM1 & ST1 & HPR & HSP & P1 & HI1 & SOE).
    rewrite ?(unsigned_lit (usp + -80)) in ST1, HPR, HSP by lia.
    unfold ATRUN_RET. fix_ret.
    assert (RG1 : RNGS RNG1) by (eapply RNGS_mono; [exact LE1| exact RG]).
    pose proof RG1 as (RGstk1 & RGtop1 & RGimg1 & RGimsh1 & RGfs1 & RRS1 & RRF1 & RRB1 & LE01).
    assert (BA2 : BASE 1 st1 m1).
    { eapply (BASE_after_dpost (LBT own) (usp + -80) mA m1 HPR HSP); [lia| lia| clear -SP16 G4; Z.div_mod_to_equations;
      lia| | exact BA1| exact P1| exact SOE| exact MI1| exact ST1].
      intros bb Hb; destruct own as [[q D]|]; [right|]; exact Hb. }
    assert (PB2 : bytes_at asegs m1 (dptr own) (zbytes payload)).
    { eapply (bytes_after_dpost (LBT own) (usp + -80) mA m1 HPR HSP ltac:(lia) ltac:(lia)); [exact PB1|].
      rewrite zbytes_length. unfold zlength in PLEN. destruct own as [[q D]|]; cbn [dptr LBT].
      + left. exists q, plen. split; [left; reflexivity| lia].
      + right; left. exists Symbols.Asan.s_target_run_initialized, 0x5d4070. split; [unfold drv_img_ranges; cbn; clear;
        tauto
        |]. unfold AEMPTY. lia. }
    clear HPR HSP BA1 PB1 P FRa HIa RODa RCSa RCBa SOa RKa GUa CBa AX2a DPa MIA STA CBA.
    pose proof BA2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CB & _ & _). unfold AAEF_INCB in CB.
    pose proof (munch_refl [(AAEF_INCB, AAEF_INCB + 1)] m1) as MU1. pose proof (wmono_refl asegs m1) as WM1. unfold
      AAEF_INCB in MU1.
    pose proof (conj BA2 (conj P1 PB2)) as KEEP. clear BA2 P1 PB2.
    apply implMA_from_evtF. zstep. zstep. zstep. zstep. apply evtF_done.
    destruct KEEP as (BA2 & P1 & PB2).
    lazymatch goal with |- implMA _ _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mB end.
    lazymatch goal with H : rw_cells asegs mB Symbols.Asan.s_oft_in_callback _ |- _ => rename H into CBB end.
    lazymatch goal with H : mem_inv asegs mB |- _ => rename H into MIB end.
    lazymatch goal with H : stk asegs mB _ _ |- _ => rename H into STB end.
    destruct (after_incb 1 0 own RNG1 st1 m1 mB BA2 P1 PB2 HD MU1 WM1 MIB STB CBB) as (BA3 & P3 & PB3).
    clear MU1 WM1 BA2 P1 PB2. try clear MI1. try clear ST1.
    pose proof BA3 as (FR & HI & ROD & RCS & RCB & _ & _ & SO & RK & GU & CB3 & AX2 & DP).
    eapply implMA_bind.
    { eapply implMA_keeps with (f := aps_mra); [| apply s_emit_aps_mra].
      unfold io_emit, ioA, io_S. cbn [a_so a_set_so AAllocAsan].
      destruct (drv_got_of_aheap AI _ _ _ _ _ P3) as (_ & _ & _ & GSSP).
      eapply (EMIT RNG1 rstk) with (lo := lo) (canary := canary) (v := r);
        rewrite ?(unsigned_lit (usp + -80)) by lia.
      - exact SO.
      - lia.
      - apply unsigned_wz_mod32.
      - exact STB.
      - pose proof LO'. unfold AEMIT_DEPTH, AHARNESS_STACK in *. lia.
      - unfold KHIGH. lia.
      - lia.
      - split; [exact GSSP | exact GU].
      - exact MIB.
      - exact FRM1.
      - exact (ASHENV _ _ _ _ _ P3).
      - exact RCS.
      - exact RSlo.
      - lia.
      - exact ROD.
      - exact RCB.
      - eapply rng_sub'; [eapply rng_fp_le; [exact LE1 | exact RGstk] | lia].
      - eapply rng_fp_le; [exact LE1 | exact RGimg].
      - unfold rrng. eapply rng_fp_le; [exact LE1 | exact RRS].
      - unfold rrng. eapply rng_fp_le; [exact LE1 | exact RRF].
      - unfold rrng. eapply rng_fp_le; [exact LE1 | exact RRB]. }
    cbv beta. intros [] st2 RNG2 ms2 [PO EH].
    destruct PO as (ER & v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 & -> &
      MUc & WMc & MI2 & FRM2 & FEQ & ST2 & SO2 & SSP2).
    subst RNG2.
    rewrite ?(unsigned_lit (usp + -80)) in MUc, ST2 by lia.
    fix_ret.
    unfold aps_mra in EH. pose proof (f_equal snd EH) as EAT. apply (f_equal fst) in EH. pose proof (f_equal snd EH) as
      ERV. apply (f_equal fst) in EH. cbn [fst snd] in EH, ERV, EAT.
    assert (P4 : AHEAP AI L RNG1 (aps_m st2) (LBT own) m2).
    { rewrite EH. eapply AHEAP_after_emit; [exact P3| exact MUc| exact WMc]. }
    assert (IV4 : INV0 own st2 m2).
    { destruct (BASE_after_emit 0 st1 st2 mB m2 BA3 MUc WMc MI2 ST2 SO2 ERV EAT) as [BA4 PBK]. split; [exact BA4|].
      apply PBK; [| exact PB3]. destruct own as [[q D]|]; [| exact OWNZ]. destruct BOWN as (_ & B1 & B2). lia. }
    clear MUc WMc.
    assert (HB' : 0 <= bad_upd b r <= 1) by (apply bad_upd_01; exact HB01).
    assert (TAIL : forall (x19 x22 : word), x22 = wz (bad_upd b r) ->
      evtF asegs RNG1 (fun ms' => RUNST own (if k =? 1 then 0x80434 else 0x803fc) (k - 1) (bad_upd b r) RNG1 st2 ms')
          (MS (mkR (Z_to_bv 64 0x80420) SPF gp tpv v0 v1 v2 (wz plen) (wz (dptr own)) c0 c1 c2 c3 c4 c5 c6 c7
                   (wz (oreg own)) x19 (wz AINIT_FLAG) (wz k) x22 M2 s8 s9 s10 s11 v3 v4 v5 v6)
              F2 (Z_to_bv 64 0x8042c) fc2 None m2 (seg_rom asegs))).
    { intros x19 x22 ->. unfold AINIT_FLAG.
      zstep. rewrite (swrap32_small (k + -1)) by lia. zstep. if_cases KK; zify_cond KK.
      - replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
        apply evtF_done. split; [| exact HB']. eexists. unfold RUNST0. do 16 eexists. exists F2, fc2, m2.
        split; [unfold AINIT_FLAG; reflexivity|]. split; [exact FRM2|]. split; [exact P4| split; [exact RG1| exact
          IV4]].
      - replace (k =? 1) with true by (symmetry; apply Z.eqb_eq; lia).
        apply evtF_done. split; [| exact HB']. eexists. unfold RUNST0. do 16 eexists. exists F2, fc2, m2.
        split; [unfold AINIT_FLAG; reflexivity|]. split; [exact FRM2|]. split; [exact P4| split; [exact RG1| exact
          IV4]]. }
    eapply implMA_evtF; [| intros ms' H; exact (HKONT _ _ _ _ H)].
    unfold AINIT_FLAG in TAIL |- *.
    zstep. zstep. rewrite (bad_test r) by lia. if_cases KB.
    -
      eapply TAIL. unfold bad_upd. rewrite KB. reflexivity.
    - zstep. eapply TAIL. unfold bad_upd. rewrite KB. reflexivity.
  Qed.
  Lemma calls_loop : forall (n : nat) own b (rcw : word) RNG st ms,
    (1 <= n <= 4)%nat -> 0 <= b <= 1 -> match own with None => plen = 0 | Some _ => 0 < plen end ->
    RUNST0 own 0x803fc (Z.of_nat n) rcw b RNG st ms ->
    implMA RNG (run_calls (fuzz_oneA AAllocAsan) (io_emit (ioA AAllocAsan)) n payload b) st
           (fun b' st' RNG' ms' => RUNST own 0x80434 0 b' RNG' st' ms') ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 m0 LB A cap Lc content lo canary HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO RSlo RShi RSceil HUL HLB CI_WF.
    ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @ASHENV; @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra;
    @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @A; @cap; @Lc; @content; @lo;
    @canary; @HLBH; @FC; @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @HLB;
    @CI_WF; @m; @m']).
    induction n as [|n IH]; intros own b rcw RNG st ms HN HB01 OWNZ R; [lia|].
    cbn [run_calls].
    eapply (call_body own (Z.of_nat (S n)) rcw b RNG st ms (fun rc' => run_calls (fuzz_oneA AAllocAsan) (io_emit (ioA AAllocAsan)) n payload (bad_upd b rc')));
      [lia| exact HB01| exact OWNZ| exact R|].
    intros rc' RNG' st' ms' R'. destruct n as [|n'].
    - cbn [run_calls]. replace (Z.of_nat 1 =? 1) with true in R' by reflexivity. apply implMA_ret. apply evtF_done.
      replace (Z.of_nat 1 - 1) with 0 in R' by lia. exact R'.
    - replace (Z.of_nat (S (S n')) =? 1) with false in R' by (symmetry; apply Z.eqb_neq; lia).
      destruct R' as [[rcw' R'] HB01'].
      apply (IH own (bad_upd b rc') rcw' RNG'); [lia| exact HB01'| exact OWNZ|]. replace (Z.of_nat (S n')) with (Z.of_nat (S (S n')) - 1) by lia. exact R'.
  Qed.
  Notation POST s RNG := (atarget_run_postA AI L RNG ra sp gp tpv s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB lo canary m0).
  Definition retv (b : Z) : Z := if b =? 0 then 0 else 78.
  Lemma run_tail : forall own b RNG st ms,
    RUNST own 0x80434 0 b RNG st ms ->
    implMA RNG ((match omodel own with Some q => afree_M q | None => mret tt end) ;;; mret (retv b)) st
           (POST st RNG00) ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DFREE DFREEN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m0 LB A cap Lc content lo canary FC LC CAP L0 L6 SP16 BOT CEIL SPHI LO RSceil UF1 UF0. ltac2:(PinC.pin_clear [@rc;
    @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @DFREE; @DFREEN; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4;
    @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @A; @cap; @Lc; @content; @lo; @canary; @FC; @LC; @CAP; @L0; @L6;
    @SP16; @BOT; @CEIL; @SPHI; @LO; @RSceil; @UF1; @UF0; @m; @m'; @p]).
    intros own b RNG st ms [[rcw R] HB01].
    destruct R as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & -> & FRM
      & (P & RG & [BA PB])).
    pose proof BA as (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & LE00).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    unfold FRAME in FR. destruct FR as [j0 FR].
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind with (Q1 := fun _ st' RNG' ms' => fp_le RNG RNG' /\ exists (x1' t0' t1' t2' a0' a1' a2' a3' a4'
      a5' a6' a7' t3' t4' t5' t6' : word) (m' : amem),
        ms' = MS (mkR x1' SPF gp tpv t0' t1' t2' (wz plen) (wz (dptr own)) a0' a1' a2' a3' a4' a5' a6' a7'
                      (wz (oreg own)) rcw (wz Symbols.Asan.s_target_run_initialized) (wz 0) (wz b) M2 s8 s9 s10 s11 t3'
                        t4' t5' t6')
                 F (Z_to_bv 64 Symbols.Asan.s_target_run_pf8) fc None m' (seg_rom asegs)
        /\ AHEAP AI L RNG' (aps_m st') LB m' /\ FRAME m'
        /\ mem_inv asegs m' /\ stk asegs m' lo (usp + -80)
        /\ stdout_file m' (aps_so st') /\ aps_ok L st' /\ rw_cells asegs m' ssp_guard [C8 canary] /\ adrv_pres AI LB usp
          m0 m'
        /\ rw_cells asegs m' AAEF_INCB [C1 (Z_to_bv 8 0)] /\ atx_cells2 m').
    { destruct own as [[q D]|]; cbn [omodel oreg dptr LBT] in *.
      -
        eapply implMA_mono.
        { eapply (dfree_M AI DFREE L RNG) with (lo := lo) (p := q) (A := D) (n := plen); try reflexivity;
            rewrite ?(unsigned_lit (usp + -80)) by lia;
            first [ exact P | left; reflexivity | exact MI | exact ST | exact BOT | exact UF1
                  | exact UF0 | exact RGtop | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _
                    _ Hr); lia end | exact RK | unfold AFREE_STACK; pose proof LO'; lia | idtac ]. all: rewrite
                    ?unsigned_lit by lia; unfold AFREE_PC; lia. }
        cbv beta. intros [] st' RNG' ms' [SOE PO].
        destruct PO as (LE & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 &
          ST3 & HPR3 & HSP3 & HEAP3).
        rewrite ?(unsigned_lit (usp + -80)) in ST3, HPR3, HSP3 by lia.
        fix_ret. cbn [aps_m aset_m fst] in HEAP3.
        pose proof (AI_hb_ids AI _ _ _ _ _ P) as ND.
        rewrite (lb_remove_headA q D plen LB ND) in HPR3, HEAP3.
        destruct (BASE_after_dpost LB (usp + -80) m m3 HPR3 HSP3 ltac:(lia) ltac:(lia) ltac:(clear -SP16 G4;
          Z.div_mod_to_equations; lia)
                    ltac:(intros bb Hb; exact Hb) 0 st st' _ _ BA HEAP3 SOE MI3 ST3) as (FR3 & _ & _ & _ & _ & _ & _ &
                      SO3 & RK3 & GU3 & CB3 & AX3 & DP3).
        split; [exact LE|]. do 16 eexists. exists m3.
        split; [reflexivity|]. split; [exact HEAP3|]. split; [exact FR3|]. split; [exact MI3|]. split; [exact ST3|].
        split; [exact SO3|]. split; [exact RK3|]. split; [exact GU3|]. split; [exact DP3|]. split; [exact CB3| exact
          AX3].
      -
        apply implMA_ret.
        eapply evtF_mono.
        { eapply (DFREEN L RNG) with (lo := lo); try reflexivity; rewrite ?(unsigned_lit (usp + -80)) by lia;
            first [ exact P | exact MI | exact ST | exact BOT | exact UF1 | exact UF0 | exact RGtop | match goal with Hr
              : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | unfold AFREE_STACK; pose proof
              LO'; lia | idtac ].
          all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
        cbv beta. intros ms' PO.
        destruct PO as (w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3
          & HPR3 & HSP3 & HEAP3).
        rewrite ?(unsigned_lit (usp + -80)) in ST3, HPR3, HSP3 by lia. fix_ret.
        destruct (BASE_after_dpost LB (usp + -80) m m3 HPR3 HSP3 ltac:(lia) ltac:(lia) ltac:(clear -SP16 G4;
          Z.div_mod_to_equations; lia)
                    ltac:(intros bb Hb; exact Hb) 0 st st _ _ BA HEAP3 eq_refl MI3 ST3) as (FR3 & _ & _ & _ & _ & _ & _
                      & SO3 & RK3 & GU3 & CB3 & AX3 & DP3).
        split; [apply fp_le_refl|]. do 16 eexists. exists m3.
        split; [reflexivity|]. split; [exact HEAP3|]. split; [exact FR3|]. split; [exact MI3|]. split; [exact ST3|].
        split; [exact SO3|]. split; [exact RK3|]. split; [exact GU3|]. split; [exact DP3|]. split; [exact CB3| exact
          AX3]. }
    cbv beta. intros [] st' RNG' ms' (LE & x1' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' &
      t4' & t5' & t6' & m' & -> & P' & [j0' FR'] & MI' & ST' & SO' & RK' & GU' & DP' & CB' & AX').
    apply implMA_ret.
    pose proof (RNGS_mono _ _ LE RG) as (RGstk' & _).
    zstep. zstep. zstep.
    match goal with |- context [Z_to_bv 64 (Z.land ?e 78)] =>
      replace (Z.land e 78) with (retv b)
        by (unfold retv; assert (Eb : b = 0 \/ b = 1) by lia; destruct Eb as [-> | ->]; vm_compute; reflexivity) end.
    do 9 zstep. release_frame FR' ST' (bv_unsigned sp). zstep. zstep.
    apply evtF_done. unfold atarget_run_postA. split; [eapply fp_le_trans; [exact LE00| exact LE]|].
    destruct (drv_got_of_aheap AI _ _ _ _ _ P') as (_ & _ & _ & GSSP').
    do 14 eexists. exists F, fc, m'.
    split; [reflexivity|].
    split; [unfold retv; destruct (b =? 0); lia|]. split; [exact MI'|]. split; [exact FRM|]. split; [exact ST'|].
    split; [exact DP'|]. split; [exact P'|]. split; [exact SO'|]. split; [split; [exact GSSP'| exact GU']|]. split;
      [exact RK'|].
    split; [exact AX'| exact CB'].
  Qed.
  Lemma implMA_retb : forall {X Y} RNG (a : X) (f : X -> @Monad.M APS Y) (s : APS) Q ms,
    implMA RNG (f a) s Q ms -> implMA RNG (Monad.mbind (Monad.mret a) f) s Q ms.
  Proof using . ltac2:(PinC.pin_clear [@m; @m']). intros X Y RNG a f s Q ms H. exact H. Qed.
  Definition PRE1 (RNG : footprint) (s : APS) (m : amem) : Prop :=
    AHEAP AI L RNG (aps_m s) LB m /\ RNGS RNG /\ BASE 0 s m /\ bytes_at asegs m A (zbytes content).
  Notation EST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 SPF gp tpv t0 t1 t2 (Z_to_bv 64 plen) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 x19 (Z_to_bv 64 AINIT_FLAG) (Z_to_bv 64 calls) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).
  Lemma trun_empty : forall RNG s x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : amem),
    plen = 0 -> frm0 fc -> PRE1 RNG s m ->
    implMA RNG (runA AAllocAsan cfg payload) s (POST s RNG00) (EST 0x803ec x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 F fc m).
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DFREE DFREEN ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 m0 LB A cap Lc content lo canary HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO RSlo RShi RSceil
    HUL UF1 UF0 HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @DFREE; @DFREEN; @ASHENV;
    @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0;
    @LB; @A; @cap; @Lc; @content; @lo; @canary; @HLBH; @FC; @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO;
    @RSlo; @RShi; @RSceil; @HUL; @UF1; @UF0; @HLB; @CI_WF; @m; @m']).
    intros until m. intros PZ FRM (P & RG & BA & CT).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    unfold runA, ProgramModel.Adapter.target_run. rewrite PLEN. replace (plen =? 0) with true by (symmetry; apply
      Z.eqb_eq; exact PZ).
    change (1 + Z.land cfg 3) with calls.
    apply implMA_retb. cbv beta iota.
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (calls_loop (Z.to_nat calls) None 0 x19 RNG); [lia| lia| exact PZ|].
      unfold RUNST0. do 16 eexists. exists F, fc, m. rewrite Z2Nat.id by lia.
      split; [cbn [dptr oreg]; unfold AEMPTY, AINIT_FLAG; reflexivity|].
      split; [exact FRM|]. split; [exact P|]. split; [exact RG|]. split; [exact BA|].
      assert (PE : payload = []). { apply length_zero_iff_nil. unfold zlength in PLEN. lia. }
      cbn [dptr]. rewrite PE. cbn [zbytes map]. apply bytes_at_nil. unfold AEMPTY. lia. }
    cbv beta. intros b st' RNG' ms' R. apply (run_tail None b RNG' st' ms' R).
  Qed.
  Lemma implMA_bind_assoc : forall {X Y W} RNG (ma : @Monad.M APS X) (g : X -> @Monad.M APS Y) (f : Y -> @Monad.M APS W) s Q ms,
    implMA RNG (Monad.mbind ma (fun a => Monad.mbind (g a) f)) s Q ms -> implMA RNG (Monad.mbind (Monad.mbind ma g) f) s Q ms.
  Proof using . ltac2:(PinC.pin_clear [@m; @m']).
    intros X Y W RNG ma g f s Q ms H. unfold implMA, Monad.mbind, ebind in *.
    apply implF_bind_assoc. eapply implF_bind_cong; [| exact H].
    intros [|[a s']] RNG' ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
  Qed.
  Lemma trun_copy : forall RNG s x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : amem),
    plen <> 0 -> frm0 fc -> PRE1 RNG s m ->
    implMA RNG (runA AAllocAsan cfg payload) s (POST s RNG00) (EST 0x803a0 x1 t0 t1 t2 (Z_to_bv 64 PAY) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 F fc m).
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3
    s4 s5 s6 s7 s8 s9 s10 s11 m0 LB p A cap Lc content lo canary INLB HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO
    RSlo RShi RSceil HUL UM1 UF1 UM0 UF0 HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI;
    @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5;
    @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @p; @A; @cap; @Lc; @content; @lo; @canary; @INLB; @HLBH; @FC; @LC; @CAP;
    @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @UM1; @UF1; @UM0; @UF0; @HLB; @CI_WF;
    @m; @m']).
    intros until m. intros PZ FRM (P & RG & BA & CT). pose proof BA as (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK &
      GU & CB & AX2 & DP).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & LE00).
    pose proof (bytes_at_bound _ _ _ _ CT) as CTB. rewrite zbytes_length in CTB.
    assert (PLEN' : Z.of_nat (length payload) = plen) by (unfold zlength in PLEN; exact PLEN).
    pose proof LC as LC'. pose proof L6 as L6'. unfold zlength in LC', L6'.
    pose proof (AI_block AI _ _ _ _ _ p A cap P INLB) as (_ & BR & RGA & RGAS & SHA & WRA & _ & (RLO & RHI & AR1 & AR2 &
      AR3 & AR4 & ARR & ARW)).
    pose proof BR as (BQ1 & BQ2 & BQ3 & BQ4). pose proof (ablk_lin _ _ BQ1) as (BK1 & BK2 & BK3 & BK4). unfold AIMG_HI
      in BK1.
    unfold runA, ProgramModel.Adapter.target_run. rewrite !PLEN.
    replace (plen =? 0) with false by (symmetry; apply Z.eqb_neq; exact PZ).
    change (1 + Z.land cfg 3) with calls.
    apply implMA_bind_assoc.
    unfold FRAME in FR. destruct FR as [j0 FR].
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dmalloc_M AI DMALLOC L RNG) with (lo := lo); try reflexivity; rewrite ?(unsigned_lit (usp + -80)) by lia;
        first [ exact P | exact MI | exact ST | exact BOT | exact UM1 | exact UM0
              | exact RGtop | exact RK | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _
                Hr); lia end | unfold AMALLOC_STACK; pose proof LO'; lia | unfold AREQMAX; lia | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AMALLOC_PC; lia. }
    cbv beta. intros r s1' RNG1 ms1 [SOE PO].
    destruct PO as (LE1 & u0 & u1 & u2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MI1 &
      ST1 & HPR & HSP & RR).
    rewrite ?(unsigned_lit (usp + -80)) in ST1, HPR, HSP by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in RR.
    destruct r as [nb|]; [| destruct RR].
    destruct RR as (A' & junk' & -> & BR' & HEAP1 & NBLK & RGN & RGNS & _).
    pose proof BR' as (BN1 & BN2 & BN3 & BN4). pose proof (ablk_lin _ _ BN1) as (BL1 & BL2 & BL3 & BL4). unfold AIMG_HI
      in BL1.
    assert (RG1 : RNGS RNG1) by (eapply RNGS_mono; [exact LE1| exact RG]).
    pose proof RG1 as (RGstk1 & RGtop1 & RGimg1 & RGimsh1 & RGfs1 & RRS1 & RRF1 & RRB1 & LE01).
    pose proof (magree_of_dpost _ _ _ _ _ HPR HSP) as AG1.
    assert (BA1 : BASE 0 s1' m1).
    { eapply (BASE_after_dpost LB (usp + -80) m m1 HPR HSP); [lia| lia| clear -SP16 G4; Z.div_mod_to_equations; lia|
      intros bb Hb; exact Hb| exact BA| exact HEAP1| exact SOE| exact MI1| exact ST1]. }
    pose proof BA1 as (FR1 & _). unfold FRAME in FR1. destruct FR1 as [j1 FR1].
    assert (CT1 : bytes_at asegs m1 A (zbytes content)).
    { eapply bytes_at_magree; [exact AG1| exact CT|]. intros a Ha. left. right; right; left. exists (HB p A cap). split;
      [exact INLB|]. cbn. rewrite zbytes_length in Ha. lia. }
    pose proof (AI_hb_ids AI _ _ _ _ _ HEAP1) as ND.
    assert (DISJ : A' + plen <= A \/ A + cap <= A').
    { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB nb A' plen) (HB p A cap) HEAP1 ltac:(left; reflexivity)
      ltac:(right; exact INLB)) as D.
      cbn [ab_addr ab_size] in D. apply D. intros E. injection E. intros _ _ Eid.
      unfold hb_ids in ND. cbn [flat_map ab_kind] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI.
        rewrite Eid.
      apply in_flat_map. exists (HB p A cap). split; [exact INLB| left; reflexivity]. }
    assert (PB : bytes_at asegs m1 PAY (zbytes payload)).
    { rewrite <- (firstn_skipn (Z.to_nat (6 + Lc)) (zbytes content)) in CT1. apply bytes_at_app in CT1. destruct CT1 as
      [_ X].
      rewrite length_firstn, zbytes_length in X. unfold payload, zbytes. rewrite <- skipn_map. unfold zbytes in X.
      replace (A + Z.of_nat (Nat.min (Z.to_nat (6 + Lc)) (length content))) with PAY in X by (rewrite EPAY; lia). exact
        X. }
    apply implMA_retb. cbv beta iota.
    apply implMA_from_evtF.
    zstep. if_cases K1; zify_cond K1; [exfalso; rewrite ?unsigned_lit in K1 by lia; atop_facts; lia|]. clear K1.
    zstep. zstep. zstep.
    zstep. zstep.
    assert (EPP : PAY + plen = A + zlength content) by (unfold PAY, plen; lia).
    pose proof (AI_block AI _ _ _ _ _ p A cap HEAP1 ltac:(right; exact INLB)) as (_ & _ & RGA1 & _ & SHA1 & _ & _ &
      (RLOa & RHIa & Aa1 & Aa2 & Aa3 & Aa4 & ARRa & ARWa)).
    pose proof (AI_block AI _ _ _ _ _ nb A' plen HEAP1 ltac:(left; reflexivity)) as (_ & _ & _ & _ & SHN1 & _ & _ &
      (RLOb & RHIb & Ab1 & Ab2 & Ab3 & Ab4 & ARRb & ARWb)).
    pose proof (block_hull RNG1 m1 PAY plen RLOa RHIa ltac:(lia) Aa1 Aa2 ltac:(lia) ltac:(lia) ltac:(lia) ARRa ARWa) as
      (HRa & HWa & Ha1 & Ha2 & Ha3 & Ha4 & Ha5 & Ha6).
    pose proof (block_hull RNG1 m1 A' plen RLOb RHIb ltac:(lia) Ab1 Ab2 ltac:(lia) ltac:(lia) ltac:(lia) ARRb ARWb) as
      (HRb & HWb & Hb1 & Hb2 & Hb3 & Hb4 & Hb5 & Hb6).
    assert (UPa : unpoisoned m1 PAY (PAY + plen)).
    { eapply unpoisoned_sub; [apply (ablock_unpoisoned m1 A cap SHA1); first [clear -BQ4; Z.div_mod_to_equations; lia |
      lia] | lia | lia]. }
    assert (UPb : unpoisoned m1 A' (A' + plen)).
    { apply (ablock_unpoisoned m1 A' plen SHN1); first [clear -BN4; Z.div_mod_to_equations; lia | lia]. }
    pose proof (AI_rtcells AI _ _ _ _ _ HEAP1) as (_ & Rgot & Rric & Rmem & Rshb & _ & Rini & Rlay & _).
    pose proof (hull_props PAY plen ltac:(lia)) as (_ & _ & _ & _ & Pa5 & Pa6). pose proof (hull_props A' plen
      ltac:(lia)) as (_ & _ & _ & _ & Pb5 & Pb6).
    assert (EuP : bv_unsigned (Z_to_bv 64 PAY) = PAY) by (apply unsigned_lit; lia).
    assert (EuL : bv_unsigned (Z_to_bv 64 plen) = plen) by (apply unsigned_lit; lia).
    assert (EuA : bv_unsigned (Z_to_bv 64 A') = A') by (apply unsigned_lit; lia).
    name_sp sp (-80)%Z.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evtF_cut; [eapply (memcpy_i_spec RNG1) with (RLO1 := hull_lo PAY) (RHI1 := hull_hi PAY plen) (RLO2 :=
        hull_lo A') (RHI2 := hull_hi A' plen) | ] end.
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- _ => rewrite ?Hsp, ?EuP, ?EuL, ?EuA; rewrite ?unsigned_lit by lia
         end.
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- mem_inv _ _ => exact MI1
         | |- stk _ _ _ _ => exact ST1
         | |- bytes_at _ _ _ _ => exact PB
         | |- rw_cells _ _ _ [CB _ _] => exact NBLK
         | |- rw_cells _ _ _ _ => assumption
         | |- length _ = _ => rewrite zbytes_length; lia
         | |- app_blk _ _ => first [ eapply ablk_app_blk; [exact BN1| lia] | eapply ablk_app_blk; [eapply ablk_sub;
           [exact BQ1| unfold PAY; lia| lia]| lia] | unfold app_blk, KLOW, KHIGH, KEND in *; lia ]
         | |- unpoisoned _ _ _ => assumption
         | |- wr_at _ _ _ _ => assumption
         | |- rng _ (shad _) _ => assumption
         | |- rng _ lo _ => eapply rng_sub'; [exact RGstk1| lia]
         | |- rng _ PAY _ => eapply rng_sub'; [exact RGA1| lia]
         | |- rng _ _ _ => assumption
         | |- _ /\ _ => unfold KEND in *; repeat match goal with |- _ /\ _ => split end; lia
         | |- _ => unfold KHIGH in *; lia
         end.
    cbv beta. intros ms2 PO.
    destruct PO as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & -> & MUc & WMc & MI2 &
      ST2 & NB2 & _).
    rewrite ?Hsp in MUc. rewrite ?Hsp in ST2. unname_sp.
    rewrite !(unsigned_lit A') in MUc, NB2 by lia. rewrite !(unsigned_lit plen) in MUc, NB2 by lia.
    replace (bv_unsigned sp + -64 - 2240) with (bv_unsigned sp + -2304) in MUc by lia.
    clear PB CT1 NBLK ST1.
    transport_after_call asegs m1 m2 MUc WMc.
    fix_ret.
    assert (P2 : AHEAP AI L RNG1 (aps_m s1') (HB nb A' plen :: LB) m2).
    { eapply (AI_frame AI); [exact HEAP1| exact MUc| exact WMc|].
      pose proof (AI_layout AI _ _ _ _ _ HEAP1) as (Y1 & Y2 & Y3 & Y4 & _). atop_facts.
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left. left. lia.
      - right; left. exists (HB nb A' plen). split; [left; reflexivity| cbn; lia]. }
    assert (IV2 : INV0 (Some (nb, A')) s1' m2).
    { split.
      - eapply (BASE_after_munch 0 s1' _ m1 m2 BA1 MUc WMc); [| | | | exact MI2| exact ST2].
        + unfold appW. constructor; [cbn; unfold KLOW, KHIGH; lia|]. constructor; [cbn; pose proof BN1 as BN1'; unfold
          ablk, AIMG_HI, KLS in BN1'; unfold KLOW, KHIGH, KEND; first [clear - BN1' BN2 BN3; lia| lia]| constructor].
        + intros a Ha. cbn. pose proof BN1 as BN1'; unfold ablk, AIMG_HI, KLS in BN1'. first [clear - Ha BN1' BN3 CEIL
          G3; atop_facts; lia| lia].
        + intros a Ha. cbn. lia.
        + intros b a Hb R. cbn.
          pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB nb A' plen) b HEAP1 ltac:(left; reflexivity) ltac:(right;
            exact Hb)) as D.
          cbn [ab_addr ab_size] in D. destruct (HLB b Hb) as (B1 & B2 & B3). atop_facts.
          assert (NE : HB nb A' plen <> b).
          { intros E. unfold hb_ids in ND. cbn [flat_map ab_kind] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI
            _]. apply NI.
            subst b. apply in_flat_map. exists (HB nb A' plen). split; [exact Hb| left; reflexivity]. }
          specialize (D NE). first [clear - D R B3 CEIL G3; lia| lia].
      - cbn [dptr]. apply (rw_cells_bytes_at asegs) in NB2. cbn [cells_bytes cbytes app] in NB2. rewrite app_nil_r in
        NB2. exact NB2. }
    clear MUc WMc.
    zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (calls_loop (Z.to_nat calls) (Some (nb, A')) 0 x19 RNG1); [lia| lia| cbn; lia|].
      unfold RUNST0. do 16 eexists. exists F, fc, m2. rewrite Z2Nat.id by lia.
      split; [cbn [dptr oreg]; unfold AINIT_FLAG; reflexivity|].
      split; [exact FRM|]. split; [exact P2| split; [exact RG1| exact IV2]]. }
    cbv beta. intros b st' RNG' ms'' R. apply (run_tail (Some (nb, A')) b RNG' st' ms'' R).
  Qed.
  Lemma trun_main : forall (tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (s : APS),
    AHEAP AI L RNG00 (aps_m s) LB m0 -> bytes_at asegs m0 A (zbytes content) -> atrun_cells0 m0 -> harness_invA m0 ->
    stk asegs m0 lo usp -> mem_inv asegs m0 -> frm0 fc ->
    stdout_file m0 (aps_so s) -> ssp_cells m0 canary -> aps_ok L s ->
    rclean m0 rstk -> rodata_sh0 m0 -> rclean m0 RBstdout ->
    tp = tpv -> a0 = wz (A + 2) -> a1 = wz Lc -> a2 = wz PAY -> a3 = wz plen ->
    rng RNG00 lo (usp + 128 - lo) -> rng RNG00 lo (al_top L - lo) -> rng_aimg RNG00 -> rng_aimg_sh RNG00 -> rng_fs L RNG00 ->
    rrng RNG00 rstk -> rrng RNG00 RFMT -> rrng RNG00 RBstdout ->
    implMA RNG00 (runA AAllocAsan cfg payload) s (POST s RNG00)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ATARGET_RUN) fc None m0 (seg_rom asegs)).
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN ATEXIT L RNG00 rstk ra sp gp s0 s1
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m0 LB p A cap Lc content lo canary INLB HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI
    LO RSlo RShi RSceil HUL UM1 UF1 UM0 UF0 HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI;
    @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @ATEXIT; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3;
    @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @p; @A; @cap; @Lc; @content; @lo; @canary; @INLB; @HLBH; @FC;
    @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @UM1; @UF1; @UM0; @UF0;
    @HLB; @CI_WF; @AG; @m; @m']).
    intros until s. intros P0 CT TR0 HI0 ST0 MI0 FRM SO0 [GS0 GU0] RK RCS0 ROD0 RCB0 -> -> -> -> -> RGstk RGtop RGimg
      RGimsh RGfs RRS RRF RRB.
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof (bytes_at_bound _ _ _ _ CT) as CTB. rewrite zbytes_length in CTB.
    assert (PLEN' : Z.of_nat (length payload) = plen) by (unfold zlength in PLEN; exact PLEN).
    pose proof LC as LC'. pose proof L6 as L6'. unfold zlength in LC', L6'.
    destruct (HLB _ INLB) as (BA1 & BA2 & BA3). cbn [ab_addr ab_size] in BA1, BA2, BA3.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0) as (_ & _ & GFI0 & _).
    apply implMA_from_evtF.
    eapply trun_init; [exact ST0| exact MI0| exact TR0| exact GFI0| exact RGstk| exact RGimg|].
    intros m1 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR ST1 MU WM MI1 IF1 CB1 AX1.
    unfold AATX, AATX_N in MU.
    pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
    assert (OUT : forall a, (a < usp - 128 /\ ~ (AINIT_FLAG <= a < AINIT_FLAG + 1) /\ ~ (Symbols.Asan.s_finished_atexit
      <= a < Symbols.Asan.s_finished_atexit +
      544)) \/ usp <= a ->
                            outside [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1); (Symbols.Asan.s_finished_atexit,
                              Symbols.Asan.s_finished_atexit + 544)] a).
    { intros a Ha. unfold AINIT_FLAG in *. cbn. lia. }
    assert (AW : appW [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1); (Symbols.Asan.s_finished_atexit,
      Symbols.Asan.s_finished_atexit + 544)]).
    { unfold appW, AINIT_FLAG. constructor; [cbn; unfold KLOW, KHIGH; lia|]. constructor; [cbn; unfold KLOW, KHIGH;
      lia|]. constructor; [cbn; unfold KLOW, KHIGH; lia| constructor]. }
    assert (P1 : AHEAP AI L RNG00 (aps_m s) LB m1).
    { eapply (AI_frame AI); [exact P0| exact MU| exact WM|].
      pose proof (AI_layout AI _ _ _ _ _ P0) as (Y1 & Y2 & Y3 & Y4 & _). atop_facts.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left. left. lia.
      - left. right; left. exists (Symbols.Asan.s_target_run_initialized, 0x5d4070). split; [apply DRV_CI; unfold
        drv_img_ranges; cbn; clear; tauto|
        cbn [fst snd]; unfold AINIT_FLAG; lia].
      - left. right; left. exists (Symbols.Asan.s_finished_atexit, 0x5f4c00). split; [apply DRV_CI; unfold
        drv_img_ranges; cbn; clear; tauto|
        cbn [fst snd]; lia]. }
    assert (CT1 : bytes_at asegs m1 A (zbytes content)).
    { eapply bytes_at_magree; [exact AG| exact CT|]. intros a Ha. apply OUT. left. rewrite zbytes_length in Ha. unfold
      AINIT_FLAG in *. lia. }
    assert (BA : BASE 0 s m1).
    { split; [exact FR|]. split.
      { eapply harness_invA_magree; [exact AG| | exact HI0]. intros a Ha. apply OUT. unfold AINIT_FLAG. lia. }
      split; [eapply rodata_sh0_frame; [exact ROD0| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCS0| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCB0| exact MU| exact WM| exact AW]|].
      split; [exact MI1|]. split; [exact ST1|].
      split. { eapply stdout_file_magree; [exact AG| | exact SO0]. intros a Ha. apply OUT. left. rewrite ?RSTDOUT_eq,
        ?RSTDOUT_BUF_eq in Ha. unfold AINIT_FLAG. lia. }
      split; [exact RK|].
      split. { eapply rw_cells_magree; [exact AG| exact GU0|]. intros a Ha. apply OUT. left. unfold ssp_guard,
        AINIT_FLAG in *. cbn in Ha. lia. }
      split; [exact CB1|]. split; [exact AX1|].
      intros a Ha Hc Hx. apply AG; [exact Ha|]. apply OUT. unfold atrun_ivs in Hx. cbn [rin_ivs] in Hx. unfold
        AINIT_FLAG, AATX, AATX_N in *.
      destruct Hc as [Hc|Hs].
      - destruct Hc as [X|[X|[(b & Hb & R)|(a' & X & ->)]]].
        + right. lia.
        + left. destruct X as (iv & Hiv & R). pose proof (AI_aci_img AI iv Hiv). unfold AIMG_HI in *. lia.
        + left. pose proof (HLB _ Hb) as (B1 & B2 & B3). atop_facts. lia.
        + left. rewrite shad_div. unfold ASHOFF.
          assert (R : 0 <= a' < 2^47).
          { destruct X as [X|[(iv & Hiv & R)|(c & FA & n & Hin & R)]]; [atop_facts; lia| |].
            - pose proof (AI_aci_img AI iv Hiv). pose proof (CI_WF iv Hiv). unfold AIMG_HI in *. lia.
            - destruct (HLB _ Hin) as (B1 & B2 & B3). cbn in B1, B2, B3. atop_facts. lia. }
          rewrite shad_div in Ha, Hx. unfold ASHOFF in Ha, Hx. Z.div_mod_to_equations. lia.
      - left. rewrite !shad_div in Hs. unfold ASHOFF in *. Z.div_mod_to_equations. lia. }
    assert (PRE : PRE1 RNG00 s m1).
    { split; [exact P1|]. split; [| split; [exact BA| exact CT1]].
      unfold RNGS, rrng in *. repeat match goal with |- _ /\ _ => split end; first [assumption | apply fp_le_refl]. }
    pose proof (AI_block AI _ _ _ _ _ p A cap P1 INLB) as (_ & _ & RGA & _).
    clear AG OUT MU WM CT SO0 P0 ST0 MI0 TR0 HI0 RCS0 ROD0 RCB0 GS0 GU0 GFI0 CB1 AX1.
    zstep. if_cases KL; zify_cond KL.
    -
      assert (EC : calls = 1) by (unfold calls, cfg; replace (0 <? Lc) with false by (symmetry; apply Z.ltb_ge; lia);
        reflexivity).
      zstep. zstep. if_cases KP; zify_cond KP.
      + apply evtF_done. rewrite <- EC.
        eapply trun_copy; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
      + apply evtF_done. rewrite <- EC.
        eapply trun_empty; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
    -
      destruct (nth_error content 2) as [c2|] eqn:EC2; [| exfalso; apply nth_error_None in EC2; lia].
      pose proof (proj1 (Forall_forall _ _) FC c2 (nth_error_In _ _ EC2)) as C2R. cbn beta in C2R.
      pose proof (u8ro_read asegs m1 A (zbytes content) 2 (Z_to_bv 8 c2) (Z_to_bv 64 (A + 2)) CT1
                    ltac:(unfold zbytes; rewrite nth_error_map; try change (Z.to_nat 2) with 2%nat; rewrite EC2;
                      reflexivity) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
      zstep. clear RD.
      zstep. zstep.
      assert (EC : calls = Z.land c2 3 + 1).
      { unfold calls, cfg. replace (0 <? Lc) with true by (symmetry; apply Z.ltb_lt; lia). unfold znth.
        destruct (Z.ltb_spec 2 0); [lia|]. change (Z.to_nat 2) with 2%nat. rewrite (nth_error_nth _ _ _ EC2). lia. }
      replace (bv_unsigned (Z_to_bv 8 c2)) with c2
        by (rewrite Z_to_bv_unsigned; unfold bv_wrap; symmetry; apply Z.mod_small; unfold bv_modulus; cbn; lia).
      replace (Z.land c2 3 + 1) with calls by lia.
      zstep. if_cases KP; zify_cond KP.
      + apply evtF_done. eapply trun_empty; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
      + apply evtF_done. eapply trun_copy; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
  Qed.
End RUN.
Theorem atarget_run_proofA (AI : AMallocIface) (rng_fs : alayout -> footprint -> Prop) :
  (forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R') ->
  (forall iv, In iv drv_img_ranges -> In iv (aci AI)) ->
  (forall iv, In iv (aci AI) -> 0 <= fst iv) ->
  dmalloc_stmt AI -> dfree_stmt AI -> dfree_null_stmt AI -> ashenv_law AI ->
  fuzz_oneA_stmt AI rng_fs -> strnlen_a_stmt ->
  atarget_run_stmtA AI rng_fs.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @ATEXIT;
  @L; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @LB; @p; @A; @cap; @Lc;
  @content; @lo; @canary; @INLB; @HLBH; @FC; @LC; @CAP; @L0; @L6; @BOT; @LO; @SPG; @SP16; @SPHI; @RSlo; @RShi; @RSceil;
  @HUL; @UM1; @UF1; @UM0; @UF0; @AI; @rng_fs; @m']).
  intros MONO DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN.
  pose proof C7_2.AF_atexit_proof.atexit_guard_proofA as ATEXIT.
  intros L RNG rstk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s LB p A cap Lc content lo canary.
  intros P0 INLB HLBH CT FC LC CAP L0 L6 TR0 HI0 ST0 BOT LO SPG SP16 SPHI MI0 FRM SO0 SSP RK RCS RSlo RShi RSceil ROD RCB -> -> -> -> -> HUL UM1 UF1 UM0 UF0
         RGstk RGtop RGimg RGimsh RGfs RRS RRF RRB.
  pose proof (AI_layout AI _ _ _ _ _ P0) as (Y1 & Y2 & Y3 & Y4 & _).
  eapply (trun_main AI rng_fs MONO DRV_CI DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN ATEXIT L RNG rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            m LB p A cap Lc content lo canary INLB HLBH FC LC CAP L0 L6 SP16 SPG BOT ltac:(lia) SPHI LO RSlo RShi RSceil HUL UM1 UF1 UM0 UF0
            (fun b Hb => AI_block_bounds AI _ _ _ _ _ b P0 Hb) CI_WF);
    first [ exact P0 | exact CT | exact TR0 | exact HI0 | exact ST0 | exact MI0 | exact FRM | exact SO0 | exact SSP | exact RK
          | exact RCS | exact ROD | exact RCB | exact RGstk | exact RGtop | exact RGimg | exact RGimsh | exact RGfs
          | exact RRS | exact RRF | exact RRB | reflexivity ].
Qed.
End CANSEC1.
End AD_target_run.
Module AD_diag.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import FmtFp Printf_model Printf_mlib Printf_pieces Printf_fmts F_fmt_fp_lib DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit C7_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles MonadF.
Import C7_2.MonadF C7_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Strnlen_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Strnlen_iface
  AsanStatementsAndOutput.F_printf_iface.
Import C7_2.F_fwritex_stderr C7_2.F_stdio_flush C7_2.F_vfprintf C7_9.F_vfprintf_stderr C7_2.Printf_bridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_iface.
Import C7_2.F_fwrite C7_9.I_printf_formats C7_9.I_printf_icpt C7_2.I_fwrite.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AProto ABase.
Import C7_1.ABase.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac is_zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac lit_frames :=
  repeat match goal with
  | H : context [(bv_unsigned ?sp + ?a - ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a - ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z by lia
  | H : context [(bv_unsigned ?sp + ?a + ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a + ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z by lia
  | H : context [(bv_unsigned ?sp - ?a)%Z] |- _ =>
      is_zlit a; let v := eval vm_compute in (- a)%Z in replace (bv_unsigned sp - a)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp - ?a)%Z] =>
      is_zlit a; let v := eval vm_compute in (- a)%Z in replace (bv_unsigned sp - a)%Z with (bv_unsigned sp + v)%Z by lia
  end.
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition AFPRINTF : Z := 0x42768.
Definition AFWRITE : Z := 0x42750.
Definition AFWRITE_DEPTH : Z := 2368.
Definition AFPRINTF_DEPTH : Z := 5664.
Section Fwrite.
  Context {St : Type}.
  Definition afwrite_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (canary : word) (m : amem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'
      /\ ssp_cells m' canary
      /\ st' = st.
  Definition afwrite_diag_stmt : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word) (A : Z) (s : list Z),
      stderr_wfile0 m ->
      bytes_at asegs m A (zb s) -> Forall (fun c => 0 <= c < 256) s -> 0 < zlength s < 2^31 ->
      a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 (zlength s) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 RSTDERR ->
      0x10000 + 64 <= A -> A + zlength s + 64 <= 0x20cc0 ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFWRITE_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m ->
      ashenv m -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rrng RNG RFMT ->
      implAM RNG (stderr_fwrite s : M St unit) st
             (afwrite_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AFWRITE) fc None m (seg_rom asegs)).
  Theorem afwrite_diag_proof : afwrite_diag_stmt.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    unfold afwrite_diag_stmt. intros until s. intros SF BY HF LEN -> -> -> -> ALO AHI ST LO KH SPHI SSP MI ENV ROD RGstk RGimg RRF.
    unfold AFWRITE_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & _).
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. rewrite zb_length in AB. unfold zlength in *.
    unfold AFWRITE. ienterF.
    zs.
    eapply evtF_cut.
    { eapply (fwrite_i_pre RNG); first [exact MI | exact ST | lia | exact KH | exact Hini | exact Hrfw | exact RGimg | exact RGstk]. }
    cbv beta. intros ms1 MID.
    destruct MID as (u0 & u1 & u2 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1 & STM1 & FR1 & INI1).
    apply evtF_done.
    pose proof (magree_of_munch asegs _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, a < bv_unsigned sp - 2144 -> outside [(bv_unsigned sp - 2144, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
    assert (SF1 : stderr_wfile0 m1).
    { destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
      eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia]. }
    assert (BY1 : bytes_at asegs m1 A (zb s)).
    { eapply bytes_at_magree; [exact AG1 | exact BY | intros a Ha; apply OUT1; rewrite zb_length in Ha; lia]. }
    assert (SSP1 : ssp_cells m1 canary).
    { destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]). }
    eapply implAM_post_evt.
    { eapply (fwrite_diag_proof (St:=St) RNG) with (lo := lo) (s := s); first
        [ exact towrite_proof | exact SF1 | exact BY1 | exact HF | reflexivity | exact ST1 | exact SSP1 | exact MI1 | exact RGimg | idtac ];
        rewrite ?unsigned_lit by lia; unfold zlength, FWRITE_DEPTH, GLOBALS_TOP;
        first [ exact BY1 | exact ST1 | reflexivity | lia | eapply rng_sub'; [exact RGstk | lia] | eapply rng_sub'; [exact RGimg | lia] ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SF2 & SSP2 & ->).
    rewrite ?unsigned_lit in MU2, ST2 by lia. fix_ret.
    pose proof (magree_of_munch asegs _ _ _ MU2 WM2) as AG2.
    assert (OUT2 : forall a, (bv_unsigned sp - 2128 <= a /\ a < 2^47) \/ (a < 0x5f7000 /\ ~ (RSTDERR <= a < RSTDERR + 232)) ->
                             outside [(lo, bv_unsigned sp - 2128); (RSTDERR, RSTDERR + 232)] a) by (intros a Ha; cbn; lia).
    assert (FR2 : rw_cells asegs m2 (bv_unsigned sp - 56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_magree; [exact AG2 | exact FR1 | intros a Ha; apply OUT2; cbn in Ha; lia]. }
    assert (STM2 : stk asegs m2 (bv_unsigned sp - 2128) (bv_unsigned sp - 56)).
    { eapply stk_transport_disjoint; [exact STM1 | exact MU2 | exact WM2 | cbn; lia]. }
    assert (MU02 : munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m2).
    { apply (munch_trans _ m m1 m2).
      - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
      - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    pose proof (wmono_trans _ _ _ _ WM1 WM2) as WM02.
    assert (AW : appW [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]) by solve_appW.
    xport_env ENV MU02 WM02 as ENV2. pose proof (rodata_sh0_frame _ _ _ ROD MU02 WM02 AW) as ROD2.
    pose proof ENV2 as (Hgot2 & _ & Hshb2 & _ & Hlay2 & _).
    pose proof (rodata_sh0_rclean _ ROD2) as RCF2. destruct (rclean_shclean _ _ RCF2) as (UNP2 & _ & _ & APB2). cbn [r_lo r_hi r_rlo r_rhi RFMT] in UNP2, APB2.
    destruct ROD2 as [_ WRF2].
    eapply evtF_cut.
    { eapply (fwrite_i_post RNG) with (lo := lo) (res := 1) (size := Z.of_nat (length s)) (N := Z.of_nat (length s)) (RLO := 0x10000) (RHI := 0x20cc0);
        rewrite ?unsigned_lit by lia;
        first [ exact MI2 | exact ST2 | exact STM2 | exact FR2 | exact Hgot2 | exact Hshb2 | exact Hlay2 | exact WRF2 | exact RGimg | exact RGstk
              | reflexivity | idtac ].
      all: first [ lia | exact KH | unfold KEND; lia
                 | eapply app_blk_sub; [exact APB2 | lia | lia | lia]
                 | eapply unpoisoned_sub; [exact UNP2 | lia | lia]
                 | unfold rrng, RFMT in RRF; cbn [r_rlo r_rhi] in RRF; exact RRF ]. }
    cbv beta. intros ms3 PO3.
    destruct PO3 as (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & ST3).
    rewrite ?unsigned_lit in MU3 by lia.
    pose proof (magree_of_munch asegs _ _ _ MU3 WM3) as AG3.
    assert (OUT3 : forall a, (bv_unsigned sp - 2128 <= a \/ a < lo) -> outside [(bv_unsigned sp - 2208, bv_unsigned sp - 2128)] a) by (intros a Ha; cbn; lia).
    apply evtF_done. unfold afwrite_diag_post.
    do 15 eexists. exists m3. split; [reflexivity|].
    split. { apply (munch_trans _ m m2 m3); [exact MU02|]. eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM02 | exact WM3]|]. split; [exact MI3|]. split; [exact ST3|].
    split. { destruct SF2 as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
             eapply rw_cells_magree; [exact AG3 | exact Hc | intros a Ha; apply OUT3; cbn in Ha; lia]. }
    split; [| reflexivity].
    destruct SSP2 as [G1 G2]. split; (eapply rw_cells_magree; [exact AG3 | eassumption | intros a Ha; apply OUT3; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
  Qed.
End Fwrite.
Lemma forall_range_b : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof using . ltac2:(PinC.pin_clear []).
  intros l H. rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc).
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Section Fprintf.
  Context {St : Type}.
  Hypothesis HSTRN : strnlen_a_stmt.
  Definition afprintf_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : amem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stderr_wfile m'
      /\ ssp_cells m' canary
      /\ st' = st.
  Lemma afprintf_core : forall RNG (rstk : region)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x13 x14 x15 x16 x17 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : amem) (st : St) (A : Z) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (lo : Z) (canary : word) (j32 : list byte),
    let q := bv_unsigned sp - 112 in
    munch [(bv_unsigned sp - 2432, bv_unsigned sp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo q ->
    rw_cells asegs m1 q [CB 32 j32; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
    a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A ->
    stderr_wfile m1 -> ssp_cells m1 canary -> frm0 fc ->
    0x10000 + 64 <= A -> A + zlength fmt + 64 <= 0x20cc0 ->
    bytes_at asegs m1 A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    args_ok RSTDERR (q - 352) 80 RNG m1 lo q (q - VF_FRAME) [a2; a3; a4; a5; a6; a7] args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
    ashenv m1 -> rclean m1 rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m1 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
    implAM RNG (stderr_fprintf ps) st (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
           (MS (mkR (Z_to_bv 64 0x45f4c) (Z_to_bv 64 q) gp tp t0 t1 t2 a1 a0 a0 a1 (Z_to_bv 64 (bv_unsigned sp - 48)) x13 x14 x15 x16 x17
                    (Z_to_bv 64 (bv_unsigned sp - 48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x8f2f8) fc None m1 (seg_rom asegs)).
  Proof using St HSTRN. ltac2:(PinC.pin_clear [@St; @HSTRN]).
    intros until j32. cbv zeta.
    intros MU1 WM1 MI1 ST1 FR1 -> -> SF1 SSP1 FRM ALO AHI BYF HFF P1 AOK PP FPC LO KH SPHI ENV1 RCS1 RSlo RShi ROD1 RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BYF) as AB. rewrite zb_length in AB. unfold zlength in *.
    unfold stderr_fprintf.
    apply (implAM_mono RNG _ st (fun _ st' ms' => afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms'));
      [| intros [] st' ms' H; exact H].
    apply (stderr_bridgeA RNG ps [] st (fun st' ms' => afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms')).
    pose proof (vfprintf_stderr_proof (St:=St) fwritex_stderr_proof stdio_write_flush_proof HSTRN) as VF.
    unfold vfprintf_stderr_stmt in VF. cbv zeta in VF.
    pose proof FR1 as FR1'.
    apply (proj1 (rw_cells_app asegs _ _ [_;_;_;_;_] _)) in FR1'. destruct FR1' as [FRlo VAC]. cbn [cells_size csize Nat.add app] in VAC.
    replace (bv_unsigned sp - 112 + Z.of_nat 64)%Z with (bv_unsigned sp - 48)%Z in VAC by lia.
    pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
    change (le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a2; a3; a4; a5; a6; a7]) in VAA.
    eapply implAM_post_evt with
      (Q := fun _ bs ms' => vfprintf_stderr_post (Z_to_bv 64 0x45f4c) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp (Z_to_bv 64 A) (Z_to_bv 64 RSTDERR) (Z_to_bv 64 (bv_unsigned sp - 48))
                               s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m1 (snd bs) ms' /\ snd bs = st).
    { apply implAM_fold. eapply implF_mono.
      - eapply (implF_tforall asegs (at_nodeA asegs) fstepS RNG (fun rr => match rr with Ok qq => snd (snd qq) = st | Unr => True end));
          [apply outsk_flush_leaves|].
        apply implAM_unfold.
        eapply VF with (A := A) (VA := (bv_unsigned sp - 48)%Z) (fmt := fmt) (slots := [a2; a3; a4; a5; a6; a7]) (args := args)
                       (r := r) (lo := lo) (canary := canary) (rstk := rstk) (rfmt := RFMT);
          clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
        all: try reflexivity. all: try lia.
        all: try assumption.
        all: first [ exact VAA
                   | apply rodata_sh0_rclean; exact ROD1
                   | unfold inreg, RFMT; cbn; lia
                   | eapply rng_sub'; [exact RGstk | cbn; lia] ].
      - intros [|[[] [b st']]] RNG' ms'; cbn; intros [X EST]; [exact I | destruct X as [E P]; exact (conj E (conj P EST))]. }
    cbv beta. intros [] [buf st'] ms' [P EST]. cbn [snd] in P, EST. subst st'.
    unfold vfprintf_stderr_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MU3 & WM3 & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
    fix_ret.
    assert (FR3 : rw_cells asegs m3 (bv_unsigned sp - 112) [CB 32 j32; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
    { eapply rw_cells_transport; [exact FR1 | exact MU3 | exact WM3 | cbn; lia]. }
    eapply evtF_cut.
    { eapply (fprintf_i_post RNG); rewrite ?unsigned_lit by lia; [exact MI3 | exact FR3 | reflexivity | eapply rng_sub'; [exact RGstk | lia]]. }
    cbv beta. intros ms' ->. rewrite !unsigned_lit by lia.
    replace (bv_unsigned sp - 112 + 112)%Z with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned.
    release_frame FR3 ST3 (bv_unsigned sp).
    apply evtF_done. unfold afprintf_diag_post. cbn [fst snd].
    do 17 eexists. exists m3. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM3]|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|]. split; [exact SF3|]. split; [exact SSP3| reflexivity].
  Qed.
  Definition adiag_args (RNG : footprint) (d : diag_msg) (m : amem) (fmtp argw : word) (lo sp : Z) : Prop :=
    match d with
    | DUsage s | DCannotOpen s | DReadError s =>
        fmtp = Z_to_bv 64 (match d with DUsage _ => FMT_USAGE | DCannotOpen _ => FMT_CANTOPEN | _ => FMT_READERR end)
        /\ exists (slack : list byte) (r : region),
             bytes_at asegs m (bv_unsigned argw) (zb s ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) s
             /\ ((- (bv_unsigned argw + zlength s + 1)) mod 8 <= zlength slack)
             /\ (zlength s < INT_MAX - 256)
             /\ (bv_unsigned argw + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned argw)
             /\ (bv_unsigned argw + zlength s + 1 <= 2^47)
             /\ (GLOBALS_TOP <= bv_unsigned argw)
             /\ rclean m r /\ inreg r (bv_unsigned argw) (zlength s + 1 + zlength slack)
             /\ rng RNG (bv_unsigned argw) (zlength s + 1 + zlength slack) /\ rrng RNG r
    | DTooBig => fmtp = Z_to_bv 64 FMT_TOOBIG /\ bv_unsigned argw mod 2^32 = 67108864
    | _ => False
    end.
  Definition afprintf_diag_stmt : Prop :=
    forall RNG (rstk : region) (d : diag_msg)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word),
      stderr_wfile m ->
      a0 = Z_to_bv 64 RSTDERR -> adiag_args RNG d m a1 a2 lo (bv_unsigned sp) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      ashenv m -> rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
      implAM RNG (s_diag d) st
             (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AFPRINTF) fc None m (seg_rom asegs)).
  Lemma afprintf_s : forall (A n : Z) (fmt : list Z) (PIECES : list Z -> list (list Z)) (nf : Z),
    fprintf_i_pre_s_stmt A n ->
    0x10000 + 64 <= A -> A + zlength fmt + 64 <= 0x20cc0 -> zlength fmt = n + 1 -> 0 <= n ->
    ro_bytes_b asegs A (zb fmt) = true -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    (forall sarg, zlength sarg < INT_MAX - 256 -> printf_pieces fmt [PA_s sarg] = Some (PIECES sarg, nf + zlength sarg)) ->
    (forall sarg, fp_calls (length fmt) fmt [PA_s sarg] = []) ->
    forall RNG (rstk : region) (sarg : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word),
      stderr_wfile m ->
      (exists (slack : list byte) (r : region),
             bytes_at asegs m (bv_unsigned a2) (zb sarg ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) sarg
             /\ ((- (bv_unsigned a2 + zlength sarg + 1)) mod 8 <= zlength slack)
             /\ (zlength sarg < INT_MAX - 256)
             /\ (bv_unsigned a2 + zlength sarg + 1 + zlength slack <= lo \/ bv_unsigned sp <= bv_unsigned a2)
             /\ (bv_unsigned a2 + zlength sarg + 1 <= 2^47)
             /\ (GLOBALS_TOP <= bv_unsigned a2)
             /\ rclean m r /\ inreg r (bv_unsigned a2) (zlength sarg + 1 + zlength slack)
             /\ rng RNG (bv_unsigned a2) (zlength sarg + 1 + zlength slack) /\ rrng RNG r) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      ashenv m -> rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
      evtF asegs RNG (fun ms' => implAM RNG (stderr_fprintf (PIECES sarg)) st
                                        (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st) ms')
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 RSTDERR) (Z_to_bv 64 A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x45e8c) fc None m (seg_rom asegs)).
  Proof using St HSTRN. ltac2:(PinC.pin_clear [@St; @HSTRN]).
    intros A n fmt PIECES nf PRE ALO AHI NLEN N0 ROB HFF P1 PP FPC.
    intros RNG rstk sarg. intros until canary.
    intros SF DA ST LO KH SPHI SSP MI FRM ENV RCS RSlo RShi ROD RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & Hrsl & Hrmc & Hckp & Hisl).
    assert (AW1 : appW [(bv_unsigned sp - 2432, bv_unsigned sp)]) by solve_appW.
    pose proof (zb_length fmt) as LZF. unfold zlength in *.
    destruct DA as (slack & r & BY & HF & SLK & LEN & DJ & T47 & GA & RC & IR & RGs & RRr).
    pose proof (rclean_shclean _ _ RC) as (UNPr & HULr & WRr & APBr). unfold hull64 in HULr. unfold inreg in IR.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. rewrite length_app, zb_length in AB. cbn [length] in AB.
    pose proof (zlength_nonneg' slack) as SL0. unfold GLOBALS_TOP in GA. unfold zlength in *.
    assert (FZ : shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0)) by (apply (rodata_sh0_fmt _ A n ROD); lia).
    assert (RSHF : rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64))).
    { unfold rrng, RFMT in RRF. cbn [r_rlo r_rhi] in RRF. eapply rng_sub'; [exact RRF|]. rewrite !shad_div. unfold ASHOFF. lia. }
    assert (BY0 : bytes_at asegs m (bv_unsigned a2) (zb sarg ++ [Z_to_bv 8 0])).
    { pose proof BY as BY'. rewrite <- (firstn_skipn (length (zb sarg) + 1) (zb sarg ++ Z_to_bv 8 0 :: slack)) in BY'.
      apply bytes_at_app in BY'. destruct BY' as [BY' _].
      rewrite firstn_app, firstn_all2, Nat.add_comm, Nat.add_sub in BY' by lia. cbn [firstn Nat.add] in BY'. exact BY'. }
    assert (NZ : Forall (fun b : byte => bv_unsigned b <> 0) (zb sarg)).
    { unfold zb. apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (c & <- & Hc).
      pose proof (proj1 (Forall_forall _ _) HF c Hc) as Hc'. cbv beta in Hc'.
      rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small by (unfold bv_modulus; cbn; lia). lia. }
    eapply evtF_cut.
    { eapply (PRE RNG) with (lo := lo) (sstr := zb sarg) (RLO := r_rlo r) (RHI := r_rhi r);
        rewrite ?length_app, ?zb_length; cbn [length];
        first [ exact MI | exact ST | exact KH | exact FZ | exact BY0 | exact NZ | exact WRr | exact RGimg | exact RGstk | exact RSHF | exact RRr
              | reflexivity | idtac ].
      all: first [ assumption
                 | lia
                 | unfold INT_MAX in *; lia
                 | eapply app_blk_sub; [exact APBr | lia | lia | lia]
                 | eapply unpoisoned_sub; [exact UNPr | lia | lia]
                 | unfold KEND in *; lia
                 | eapply rng_sub'; [exact RGs | lia] ]. }
    cbv beta. intros ms1 MID.
    destruct MID as (u0 & u1 & u2 & x13 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & j32 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & INI1).
    apply evtF_done.
    pose proof (magree_of_munch asegs _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, (a < lo \/ bv_unsigned sp <= a \/ a < 0x5f7000) -> outside [(bv_unsigned sp - 2432, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
    xport_env ENV MU1 WM1 as ENV1. xport_reg RCS MU1 WM1 as RCS1. xport_reg RC MU1 WM1 as RC1.
    pose proof (rodata_sh0_frame _ _ _ ROD MU1 WM1 AW1) as ROD1.
    eapply (afprintf_core RNG rstk) with (m := m) (m1 := m1) (A := A) (fmt := fmt) (args := [PA_s sarg]) (ps := PIECES sarg)
             (r := nf + Z.of_nat (length sarg)) (lo := lo) (canary := canary) (j32 := j32);
      first [ exact MU1 | exact WM1 | exact MI1 | exact ST1 | exact FR1 | reflexivity | exact FRM | exact ENV1 | exact RCS1 | exact ROD1 | exact HFF | exact P1
            | idtac ].
    all: try assumption.
    all: try (unfold zlength, AFPRINTF_DEPTH in *; lia).
    - destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
      eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia].
    - destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
    - apply fmt_bytes_at; [exact MI1 | exact ROB | lia | unfold zlength; lia].
    - cbn [args_ok arg_ok]. split; [|exact I]. exists slack. unfold zlength. rewrite ?unsigned_lit by lia. unfold VF_FRAME.
      repeat match goal with |- _ /\ _ => split end;
        first [ assumption | lia
              | eapply bytes_at_magree; [exact AG1 | exact BY | intros a Ha; apply OUT1; rewrite length_app, zb_length in Ha; cbn [length] in Ha; lia]
              | exists r; split; [exact RC1|]; split; [unfold inreg; lia| exact RRr] ].
    - unfold zlength in PP. apply PP. lia.
    - apply FPC.
  Qed.
  Theorem afprintf_diag_proof : afprintf_diag_stmt.
  Proof using St HSTRN. ltac2:(PinC.pin_clear [@St; @HSTRN]).
    intros RNG rstk d. intros until canary. intros SF -> DA ST LO KH SPHI SSP MI FRM ENV RCS RSlo RShi ROD RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF. ienterF. zs.
    destruct d as [argv0 | path | path | | | |]; cbn [adiag_args] in DA; try contradiction; unfold s_diag.
    -
      destruct DA as [-> DA].
      eapply (afprintf_s FMT_USAGE 16 FMT_usage pieces_usage 14 fprintf_i_pre_usage); try eassumption; try reflexivity;
        first [ unfold FMT_USAGE; lia | lia | replace (zlength FMT_usage) with 17 by reflexivity; unfold FMT_USAGE; lia
              | apply forall_range_b; vm_compute; reflexivity | intros; apply printf_pieces_usage; assumption ].
    -
      destruct DA as [-> DA].
      eapply (afprintf_s FMT_CANTOPEN 20 FMT_cannot_open pieces_cannot_open 18 fprintf_i_pre_cantopen); try eassumption; try reflexivity;
        first [ unfold FMT_CANTOPEN; lia | lia | replace (zlength FMT_cannot_open) with 21 by reflexivity; unfold FMT_CANTOPEN; lia
              | apply forall_range_b; vm_compute; reflexivity | intros; apply printf_pieces_cannot_open; assumption ].
    -
      destruct DA as [-> DA].
      eapply (afprintf_s FMT_READERR 22 FMT_read_error pieces_read_error 20 fprintf_i_pre_readerr); try eassumption; try reflexivity;
        first [ unfold FMT_READERR; lia | lia | replace (zlength FMT_read_error) with 23 by reflexivity; unfold FMT_READERR; lia
              | apply forall_range_b; vm_compute; reflexivity | intros; apply printf_pieces_read_error; assumption ].
    -
      destruct DA as [-> Hu].
      unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
      pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
      pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & Hrsl & Hrmc & Hckp & Hisl).
      assert (AW1 : appW [(bv_unsigned sp - 2432, bv_unsigned sp)]) by solve_appW.
      assert (FZ : shadow_bytes m (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64)) (fun _ => 0)) by (apply (rodata_sh0_fmt _ FMT_TOOBIG 32 ROD); unfold FMT_TOOBIG; lia).
      assert (RSHF : rng RNG (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64) - shad (FMT_TOOBIG - 64))).
      { unfold rrng, RFMT in RRF. cbn [r_rlo r_rhi] in RRF. eapply rng_sub'; [exact RRF|]. rewrite !shad_div. unfold ASHOFF, FMT_TOOBIG. lia. }
      eapply evtF_cut.
      { eapply (fprintf_i_pre_toobig RNG) with (lo := lo);
          first [ exact MI | exact ST | exact KH | exact FZ | exact RGimg | exact RGstk | exact RSHF | reflexivity | assumption | lia ]. }
      cbv beta. intros ms1 MID.
      destruct MID as (u0 & u1 & u2 & x13 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & j32 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & INI1).
      apply evtF_done.
      pose proof (magree_of_munch asegs _ _ _ MU1 WM1) as AG1.
      assert (OUT1 : forall a, (a < lo \/ bv_unsigned sp <= a \/ a < 0x5f7000) -> outside [(bv_unsigned sp - 2432, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
      xport_env ENV MU1 WM1 as ENV1. xport_reg RCS MU1 WM1 as RCS1.
      pose proof (rodata_sh0_frame _ _ _ ROD MU1 WM1 AW1) as ROD1.
      eapply (afprintf_core RNG rstk) with (m := m) (m1 := m1) (A := FMT_TOOBIG) (fmt := FMT_too_big) (args := [PA_u 67108864]) (ps := pieces_too_big)
               (r := 38) (lo := lo) (canary := canary) (j32 := j32);
        first [ exact MU1 | exact WM1 | exact MI1 | exact ST1 | exact FR1 | reflexivity | exact FRM | exact ENV1 | exact RCS1 | exact ROD1
              | exact printf_pieces_too_big | idtac ].
      all: try assumption.
      all: try (replace (zlength FMT_too_big) with 33 by reflexivity; unfold FMT_TOOBIG, AFPRINTF_DEPTH in *; lia).
      + destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
        eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia].
      + destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
      + apply fmt_bytes_at; [exact MI1 | vm_compute; reflexivity | unfold FMT_TOOBIG; lia | replace (zlength FMT_too_big) with 33 by reflexivity; unfold FMT_TOOBIG; lia].
      + apply forall_range_b. vm_compute. reflexivity.
      + cbn [args_ok arg_ok]. split; [|exact I]. split; [lia | exact Hu].
  Qed.
End Fprintf.
End CANSEC1.
End AD_diag.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog.
Module AD_main_A.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_syscalls.
Import AsanStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Stdio_iface
  AsanStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.MonadF.
Import C7_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Strnlen_iface.
Import C7_9.I_printf_formats.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface C7_2.AD_kit C7_2.AD_ctx C7_9.AD_diag.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.Asan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Section A.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg0 := (map bv_unsigned (nth 0 argv [])).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Lemma nth_argv_Z : forall i, nth i (argv_Z argv) [] = map bv_unsigned (nth i argv []).
  Proof using argv. ltac2:(PinC.pin_clear [@argv]). intros i. unfold argv_Z. change (@nil Z) with (map bv_unsigned (@nil
    byte)) at 1. apply map_nth. Qed.
  Notation ABASE' j8 := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 RSTK canary).
  Notation AMFRAME' j8 := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 j8).
  Notation LO := (ALO usp).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Definition RNGS (RNG : footprint) : Prop :=
    rng RNG LO (usp + 24 - LO) /\ rng RNG LO (al_top L - LO) /\ rng_aimg RNG /\ rng_aimg_sh RNG /\ rng_fs L RNG
    /\ rrng RNG RSTK /\ rrng RNG RFMT /\ rrng RNG RBstdout /\ rng0 RNG
    /\ rng RNG P0 (zlength arg0 + 1 + zlength slack0) /\ rrng RNG RA0
    /\ (2 <= argc -> rng RNG P1 (zlength arg1 + 1 + zlength slack1) /\ rrng RNG RA1).
  Lemma RNGS_mono : forall R R', fp_le R R' -> RNGS R -> RNGS R'.
  Proof using rng_fs rng_fs_mono usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rng_fs;
    @rng_fs_mono; @usp; @RSTK; @L; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1]).
    intros R R' LE (G0 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11). unfold RNGS, rrng, rng0 in *.
    repeat match goal with |- _ /\ _ => split end; try (eapply rng_fp_le; [exact LE|]; assumption).
    - eapply rng_fs_mono; eauto.
    - intros b Hb. eapply rng_fp_le; [exact LE|]. apply G8. exact Hb.
    - intros H. destruct (G11 H) as [X Y]. split; (eapply rng_fp_le; [exact LE|]); assumption.
  Qed.
  Definition AARGV (mm : amem) : Prop :=
    bytes_at asegs mm (usp + 8) (u64s [wz P0]) /\ astring usp mm P0 arg0 slack0 RA0
    /\ (2 <= argc -> bytes_at asegs mm (usp + 16) (u64s [wz P1]) /\ astring usp mm P1 arg1 slack1 RA1).
  Lemma geoA : ATOP <= LO /\ LO + 6144512 = usp /\ KHIGH <= LO /\ usp + 24 <= 2^47 /\ usp mod 16 = 0.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @BOT]). clear BOT.
    unfold ALO, KHIGH in *. repeat split; lia. Qed.
  Lemma argc_facts : 1 <= argc <= 1024.
  Proof using argv VARGV. ltac2:(PinC.pin_clear [@argv; @VARGV]). destruct VARGV as (A & _). exact A. Qed.
  Lemma arg_facts : forall i, Forall (fun c => 0 < c < 256) (map bv_unsigned (nth i argv [])) /\ zlength (map bv_unsigned (nth i argv [])) <= 131071.
  Proof using rc usp argv VARGV. ltac2:(PinC.pin_clear [@rc; @usp; @argv; @VARGV]).
    intros i. destruct VARGV as (_ & _ & LEN & NONUL & _).
    destruct (Nat.lt_ge_cases i (length argv)) as [LT|GE].
    - pose proof (proj1 (Forall_forall _ _) LEN _ (nth_In argv [] LT)) as L1. pose proof (proj1 (Forall_forall _ _) NONUL _ (nth_In argv [] LT)) as N1.
      cbv beta in L1, N1. split.
      + apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (b & <- & Hb).
        pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R.
        assert (bv_unsigned b <> 0); [| lia]. intros E. apply N1. replace (Z_to_bv 8 0) with b; [exact Hb|].
        apply bv_eq. rewrite E. vm_compute. reflexivity.
      + unfold zlength in *. rewrite length_map. lia.
    - rewrite nth_overflow by lia. cbn. split; [constructor| unfold zlength; cbn; lia].
  Qed.
  Lemma AARGV_after_dpost : forall LB m m', aheap_pres CI LB (usp + -128) m m' -> astk_shadow_pres (usp + -128) m m' -> AARGV m -> AARGV m'.
  Proof using rc AI usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @AI; @usp;
    @USP16; @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @BOT]).
    clear BOT. intros LB m m' HP HS (B0 & A0 & A1). pose proof geoA as (G1 & G2 & G3 & G4 & G5).
    pose proof (magree_of_dpost _ _ _ _ _ HP HS) as AG.
    split; [| split].
    - eapply bytes_at_magree; [exact AG| exact B0|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. left. left. lia.
    - eapply astring_after_dpost; eauto.
    - intros H2. destruct (A1 H2) as [B1 A1']. split; [| eapply astring_after_dpost; eauto].
      eapply bytes_at_magree; [exact AG| exact B1|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. left. left. lia.
  Qed.
  Lemma AARGV_munch : forall hi W m m', ALO usp <= hi <= usp + 8 -> Forall (WOKb usp hi) W -> munch W m m' -> wmono asegs m m' -> AARGV m -> AARGV m'.
  Proof using rc usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @usp; @USP16;
    @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @BOT]).
    clear BOT. intros hi W m m' Hhi HW MU WM (B0 & A0 & A1). pose proof geoA as (G1 & G2 & G3 & G4 & G5).
    pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
    split; [| split].
    - eapply bytes_at_magree; [exact AG| exact B0|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. cbv beta.
      eapply (WOKb_outside usp USP16 USPLO USPHI); [| exact HW| left; lia]; lia.
    - eapply (astring_munch usp USP16 USPLO USPHI hi); [split; lia| exact HW| exact MU| exact WM| exact A0].
    - intros H2. destruct (A1 H2) as [B1 A1']. split; [| eapply (astring_munch usp USP16 USPLO USPHI hi); [split; lia| exact HW| exact MU| exact WM| exact A1']].
      eapply bytes_at_magree; [exact AG| exact B1|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. cbv beta.
      eapply (WOKb_outside usp USP16 USPLO USPHI); [| exact HW| left; lia]; lia.
  Qed.
  Definition AENTRY (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mm : amem),
      ms = MS (mkR (wz ASTAGE2_RET) (wz (usp + -48)) gpv tpv t0 t1 t2 S0 S1 (wz argc) (wz (usp + 8)) a2 a3 a4 a5 a6 a7
                   S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
              bvmap_empty (wz AMAIN_PC) (Z_to_bv 32 0) None mm (seg_rom asegs)
      /\ stk asegs mm LO usp /\ mem_inv asegs mm
      /\ ASTAT TID mm /\ stderr_wfile0 mm /\ rw_cells asegs mm ssp_guard [C8 canary]
      /\ atrun_cells0 mm /\ harness_invA mm /\ rodata_sh0 mm /\ rclean mm RSTK /\ rclean mm RBstdout
      /\ rclean mm RSTG
      /\ (exists errv, rw_cells asegs mm (errno_addr (Z_to_bv 64 ATP)) [C4 errv])
      /\ stdout_file mm stdout_init /\ aps_so st = stdout_init /\ aps_ok L st
      /\ AHEAP AI L RNG (aps_m st) [] mm
      /\ AARGV mm /\ RNGS RNG
      /\ bytes_at asegs mm (usp + -8) (le8 (wz 0))
      /\ ASTG mm.
  Lemma amain_prologue : forall RNG (Q : machine_state -> Prop) (ra s0 s1 a0 a1 a2 s2 s3 t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk asegs m LO (usp + -48) -> mem_inv asegs m -> rng RNG LO (usp + 24 - LO) ->
    (forall (j8 : list byte) m', rw_cells asegs m' (usp + -128) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
        stk asegs m' LO (usp + -128) ->
        munch [(usp - 128, usp - 48)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
        evtF asegs RNG Q (MS (mkR ra (wz (usp + -128)) gpv tpv t0 t1 t2 (wz 2) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (wz 0x800a0) fc None m' (seg_rom asegs))) ->
    evtF asegs RNG Q (MS (mkR ra (wz (usp + -48)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz AMAIN_PC) fc None m (seg_rom asegs)).
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI]).
    intros until m. intros ST MI RG K. pose proof geoA as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (munch_refl [(usp - 128, usp - 48)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    unfold AMAIN_PC. zstep. carve_frame 80%nat ST.
    do 10 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => eapply (K _ mx) end; [exact FR| exact ST| exact MU| exact WM| assumption].
  Qed.
  Definition AP1 (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc : bv 32) (mm : amem) (j8 : list byte),
      ms = MS (mkR (wz ASTAGE2_RET) (wz (usp + -128)) gpv tpv t0 t1 t2 (wz 2) S1 (wz 2) (wz (usp + 8)) a2 a3 a4 a5 a6 a7
                   S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
              bvmap_empty (wz 0x800a4) fc None mm (seg_rom asegs)
      /\ ABASE' j8 stdout_init mm /\ aps_so st = stdout_init /\ aps_ok L st /\ AHEAP AI L RNG (aps_m st) [] mm
      /\ AARGV mm /\ RNGS RNG /\ bytes_at asegs mm (usp + -8) (le8 (wz 0)) /\ frm0 fc /\ ASTG mm.
  Lemma amain_to_test : forall RNG st (ms : machine_state) (Q : machine_state -> Prop),
    AENTRY RNG st ms ->
    (forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mm : amem) (j8 : list byte),
        ABASE' j8 stdout_init mm -> aps_so st = stdout_init -> aps_ok L st -> AHEAP AI L RNG (aps_m st) [] mm -> AARGV mm -> RNGS RNG ->
        bytes_at asegs mm (usp + -8) (le8 (wz 0)) -> ASTG mm ->
        evtF asegs RNG Q (MS (mkR (wz ASTAGE2_RET) (wz (usp + -128)) gpv tpv t0 t1 t2 (wz 2) S1 (wz argc) (wz (usp + 8)) a2 a3 a4 a5 a6 a7
                               S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                          bvmap_empty (wz 0x800a0) (Z_to_bv 32 0) None mm (seg_rom asegs))) ->
    evtF asegs RNG Q ms.
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L USP16 USPLO USPHI argv P0 P1
    slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7;
    @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @USP16; @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1]).
    intros RNG st ms Q AM K.
    destruct AM as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m
                    & -> & ST & MI & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF & SOI & RK & AH & ARG & RG & U8 & SJ).
    pose proof geoA as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *. pose proof RG as (RGstk & _).
    destruct (stk_split _ _ LO (usp + -48) usp ST ltac:(lia)) as [ST1 ST2].
    eapply amain_prologue; [exact ST1| exact MI| exact RGstk|].
    intros j8 m1 FR ST3 MU WM MI1.
    assert (HW : Forall (WOKb usp (usp + -48)) [(usp - 128, usp - 48)]) by (constructor; [left; cbn; lia| constructor]).
    apply (K t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 j8).
    - pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
      eapply (ABASE_of_parts usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 RSTK USP16 USPLO USPHI canary (usp + -48) _ m m1);
        first [exact HW| exact MU| exact WM| eassumption| idtac].
      all: lazymatch goal with
           | |- _ /\ _ => split; lia
           | |- AMFRAME _ _ _ _ _ _ _ _ _ _ _ => unfold AMFRAME; exact FR
           | |- stderr_wfile0 _ =>
               destruct SE as (flags & mode & e & wend & tail & Hc & HR); exists flags, mode, e, wend, tail; split; [| exact HR];
               eapply rw_cells_magree; [exact AG| exact Hc|]; intros a Ha; cbn in Ha |- *; lia
           | |- exists errv, _ =>
               destruct ERR as [errv ERR]; exists errv; eapply rw_cells_magree; [exact AG| exact ERR|]; intros a Ha;
               rewrite ?errno_addr_ATP in Ha; cbn in Ha |- *; lia
           end.
    - exact SOI.
    - exact RK.
    - eapply (AI_frame AI); [exact AH| exact MU| exact WM|]. constructor; [| constructor]. left. left. cbn [fst snd].
      pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 & Y4 & _). unfold ALO in *. lia.
    - eapply (AARGV_munch (usp + -48)); [split; lia| exact HW| exact MU| exact WM| exact ARG].
    - exact RG.
    - eapply bytes_at_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact U8|]. intros a Ha. rewrite length_le8 in Ha. cbn. lia.
    - destruct SJ as [sj SJ]. exists sj. eapply rw_cells_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact SJ|].
      intros a Ha. pose proof ASTAGE_LEN_Z as STGZ. cbn in Ha |- *. unfold ASTAGE in Ha. lia.
  Qed.
  Lemma amain_to_P1 : forall RNG st (ms : machine_state) (Q : machine_state -> Prop),
    argc = 2 -> AENTRY RNG st ms ->
    (forall ms', AP1 RNG st ms' -> evtF asegs RNG Q ms') ->
    evtF asegs RNG Q ms.
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L USP16 USPLO USPHI argv P0 P1
    slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7;
    @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @USP16; @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1]).
    intros RNG st ms Q E2 AM K.
    eapply amain_to_test; [exact AM|]. intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 mm j8 BA SOI RK AH ARG RG U8 SJ.
    rewrite E2. pose proof BA as (ST & MI & _).
    zstep. if_cases K0; zify_cond K0; try (exfalso; lia). clear K0.
    apply K. unfold AP1. do 13 eexists. exists (Z_to_bv 32 0), mm, j8. split; [reflexivity|].
    split; [exact BA|]. split; [exact SOI|]. split; [exact RK|]. split; [exact AH|]. split; [exact ARG|]. split; [exact RG|]. split; [exact U8|].
    split; [vm_compute; reflexivity| exact SJ].
  Qed.
  Lemma after_diag : forall j8 so m m' W,
    ABASE' j8 so m -> Forall (WOK usp) W -> munch W m m' -> wmono asegs m m' ->
    AMFRAME' j8 m' /\ ASTAT TID m' /\ stdout_file m' so /\ atx_cells1 m'.
  Proof using rc usp TID S0 S1 S2 S3 S4 S5 S6 S7 RSTK canary USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @TID;
    @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @RSTK; @canary; @USP16; @USPLO; @USPHI; @WOKo]).
    intros j8 so m m' W (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF) HW MU WM.
    pose proof geoA as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
    split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR|]. intros a Ha. apply WOKo; [exact HW|]. cbn in Ha. lia. }
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a Ha. apply WOKo; [exact HW|]. right.
             unfold astat_addr, astat_app, astat_sh in Ha. rewrite ?shad_div in Ha. unfold ASHOFF in Ha. lia. }
    split. { eapply stdout_file_magree; [exact AG| | exact SOF]. intros a Ha. apply WOKo; [exact HW|]. right; left. cbn in Ha. lia. }
    destruct TR as (_ & _ & TX & _). eapply atx_cells1_agree; [exact AG| | exact (atx_cells1w_1 _ TX)]. intros a Ha. apply WOKo; [exact HW|]. right.
    unfold atx_addrA, AATX, AATX_N in Ha. lia.
  Qed.
  Lemma amain_usage : forall RNG st ms, AENTRY RNG st ms -> argc <> 2 ->
    implMA RNG (main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan)
                           (alloc_countA AAllocAsan) (argv_Z argv)) st
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi USP16 USPLO USPHI
    DRV_CI HT BOT ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 VARGV. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @USP16;
    @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @VARGV]).
    intros RNG st ms AM HARGC.
    unfold main_model. unfold argv_Z at 1. rewrite length_map.
    replace (argc =? 2) with false by (symmetry; apply Z.eqb_neq; exact HARGC). cbn [negb].
    apply implMA_from_evtF.
    eapply amain_to_test; [exact AM|]. intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 mm j8 BA SOI RK AH ARG RG U8 _.
    pose proof geoA as (G1 & G2 & G3 & G4 & G5). pose proof argc_facts as AC. unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & RGa0 & RRa0 & _).
    destruct ARG as (B0 & A0 & _). pose proof (astring_facts usp _ _ _ _ _ A0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8
      & F9).
    destruct (arg_facts 0) as [HF0 LEN0].
    destruct (drv_got_of_aheap AI _ _ _ _ _ AH) as (GSE & PSE & _ & GSSP).
    zstep. if_cases K0; zify_cond K0. 2: { exfalso. rewrite ?unsigned_lit in K0 by lia. lia. } clear K0.
    unfold AGOT_STDERRP, ASTDERRP in GSE, PSE.
    zstep. zstep. zstep.
    pose proof (u64ro_read asegs mm (usp + 8) [wz P0] 0 (wz P0) (wz (usp + 8)) B0 eq_refl ltac:(lia) ltac:(unfold wa;
      f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
    apply evtF_done.
    eapply implMA_bind.
    { unfold ioA, io_S, io_diag. rewrite (nth_argv_Z 0). apply implMA_of_implAM.
      eapply (afprintf_diag_proof HSTRN RNG RSTK (DUsage arg0)) with (lo := LO); rewrite ?unsigned_lit by lia;
        first [ apply stderr_wfile0_wfile; exact SE | reflexivity | exact ST | exact MI | exact RCS | exact ROD | exact
          RGimg | exact RG0 | exact RRS | exact RRF
              | split; [exact GSSP| exact GU] | exact (ASHENV _ _ _ _ _ AH) | idtac ].
      all: try (unfold AFPRINTF_DEPTH; lia).
      - cbn [adiag_args]. split; [reflexivity|]. exists slack0, RA0. destruct A0 as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 &
        Y8).
        rewrite ?unsigned_lit by lia. unfold GLOBALS_TOP, FmtFp.INT_MAX.
        repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
      - unfold KHIGH. lia.
      - eapply rng_sub'; [exact RGstk| lia]. }
    cbv beta. intros [] st' RNG' ms' [-> PO].
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MU2
      & WM2 & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
    rewrite ?unsigned_lit in MU2, ST2 by lia. fix_ret.
    apply implMA_ret.
    assert (HW2 : Forall (WOK usp) [(LO, usp + -128); (RSTDERR, RSTDERR + 232)]) by (constructor; [left; cbn; lia|
      constructor; [right; right; left; cbn; split; reflexivity| constructor]]).
    destruct (after_diag _ _ _ _ _ BA HW2 MU2 WM2) as (FR2 & AS2 & SOF2 & AX2).
    zstep.
    eapply (amain_return AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 USP16 USPLO USPHI canary);
      first [exact FR2 | exact ST2 | exact AS2 | exact (atx_exit_of_cells1 _ AX2) | exact MI2 | exact HT | exact RGimg |
        exact RGimsh | exact RG0 | idtac].
    - eapply (AI_frame AI); [exact AH| exact MU2| exact WM2|].
      pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 & Y4 & _).
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      + left. left. lia.
      + left. right; left. exists (RSTDERR, RSTDERR + 232)%Z. split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear;
        tauto| cbn; lia].
    - rewrite SOI. exact SOF2.
    - apply stderr_wfile_file. exact SEW.
    - exact (proj2 SSP2).
    - eapply rng_sub'; [exact RGstk| lia].
  Qed.
End A.
End CANSEC1.
End AD_main_A.
