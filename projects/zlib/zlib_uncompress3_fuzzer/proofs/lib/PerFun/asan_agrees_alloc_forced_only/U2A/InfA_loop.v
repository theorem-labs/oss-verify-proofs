(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_loop.v, SHA-256
   2af457e7e4c9ee9a82590b5fe0707a56f1db8c7003e4939de394d59249c18d52; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one theorem that nothing uses left out; loads and names of other files brought up
   to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_loop.v, SHA-256
   9b60d47fd6e7c7d3e2d36c225f24b7e1e0804c0cda9c46f5becd112ca2caeaa2; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac
  InitMem
  StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABase.

Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2AObj U2GlueAndU2Client U2ABlobAndU2AStore U2IfaceAnd2More InfABase InfAKit InfAGlue
  InfPure_entryAnd3More.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.

Lemma reach_cases : forall m, reach m ->
  m = HEAD \/ m = DICTID \/ m = DICT \/ m = TYPE \/ m = TYPEDO \/ m = STORED \/ m = COPY_ \/ m = COPY \/
  m = TABLE \/ m = LENLENS \/ m = CODELENS \/ m = LEN_ \/ m = LEN \/ m = LENEXT \/ m = DIST \/ m = DISTEXT \/
  m = MATCH \/ m = LIT \/ m = CHECK \/ m = LENGTH \/ m = DONE \/ m = BAD \/ m = MEM.
Proof. intros m H. unfold reach in H. cbv [HEAD DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM] in *. lia. Qed.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KDISPB cx ly B := (KDISP cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation KBADB cx ly B := (KBADMODE cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation KLLD cx ly := (KLEAVE_LD cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh).
  Notation KLV cx ly := (KLEAVE cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh).
  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation ARM cx ly Lb X := (arm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X).

  Lemma kbadmode_of_kdisp : forall cx ly B, inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx -> KDISPB cx ly B -> KBADB cx ly B.
  Proof.
    intros cx ly B CTX PLEN KD. unfold KBADMODE. intros until m. intros SI ME ARR VIS HID.
    pose proof (proj1 SI : IDefs.RNG cx st lf cf) as RN0.
    inf_arm_open_rn.
    zrunb [0x8e2dc].
    eapply (KD (bad_of (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)) lf cf wf fo);
      [exact SI| exact ME| exact ARR| unfold bad_of; change BAD with 16209; inf_vis_close| inf_hid_close].
    (* v240 is a vestige binder of KDISP at 1.4 (InfABase's inf_locals no longer holds it) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Lemma kleave_ld_of_kleave : forall cx ly, inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx -> KLV cx ly -> KLLD cx ly.
  Proof.
    intros cx ly CTX PLEN KL. unfold KLEAVE_LD, LEAVE_MS, L_LEAVE_LD. intros until m. intros SI ARR VIS HID.
    inf_arm_open.
    zrunb [0x929cc].
    eapply (KL (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) ret lf cf wf fo);
      [exact SI| exact ARR| exact VISf| exact HID].
  Qed.

  Section Step.
  Hypothesis PAYR : Forall (fun c => 0 <= c < 256) payload.
  Definition arms_ok (cx : ictx) (ly : ilay) : Prop :=
       ARM cx ly 0x8e334 HEAD
    /\ ARM cx ly 0x8e86c DICTID
    /\ ARM cx ly 0x8ed44 DICT
    /\ ARM cx ly 0x8edec TYPE
    /\ ARM cx ly 0x8edfc TYPEDO
    /\ ARM cx ly 0x8e93c STORED
    /\ ARM cx ly 0x8f03c COPY_
    /\ ARM cx ly 0x8f054 COPY
    /\ ARM cx ly 0x8e3c4 TABLE
    /\ ARM cx ly 0x8eb0c LENLENS
    /\ ARM cx ly 0x8f4cc CODELENS
    /\ ARM cx ly 0x90cac LEN_
    /\ ARM cx ly 0x90cc4 LEN
    /\ ARM cx ly 0x8e450 LENEXT
    /\ ARM cx ly 0x91224 DIST
    /\ ARM cx ly 0x8e430 DISTEXT
    /\ ARM cx ly 0x91680 MATCH
    /\ ARM cx ly 0x8e814 LIT
    /\ ARM cx ly 0x8e9b4 CHECK
    /\ ARM cx ly 0x90240 LENGTH.

  Lemma kall_of_kdisp : forall cx ly B, inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx -> KLV cx ly -> KDISPB cx ly B -> KALLB cx ly B.
  Proof.
    intros cx ly B CTX PLEN KL KD. unfold KALL. split; [exact KD|]. split; [apply kbadmode_of_kdisp; assumption|].
    split; [apply kleave_ld_of_kleave; assumption| exact KL].
  Qed.

  Lemma kdisp_mono : forall cx ly B B', B' <= B -> KDISPB cx ly B -> KDISPB cx ly B'.
  Proof. intros cx ly B B' HB KD. unfold KDISP. intros until m. intros SI ME. apply KD; [exact SI| lia]. Qed.

  Lemma kdisp_step : forall cx ly B, inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx -> KLV cx ly -> arms_ok cx ly -> KDISPB cx ly B -> KDISPB cx ly (B + 1).
  Proof.
    intros cx ly B CTX PLEN KL ARMS KD. unfold KDISP, DISP_MS, L_DISP. intros until m. intros SI ME ARR VIS HID.
    assert (KA : KALLB cx ly (meas cx st)).
    { apply kall_of_kdisp; [exact CTX| exact PLEN| exact KL|]. eapply kdisp_mono; [| exact KD]. lia. }
    clear KD.
    pose proof SI as (_ & _ & _ & MO). pose proof (reach_cases _ (proj1 MO)) as CASES. clear MO.
    inf_arm_open.
    destruct ARMS as (A_HEAD & A_DICTID & A_DICT & A_TYPE & A_TYPEDO & A_STORED & A_COPY_ & A_COPY & A_TABLE & A_LENLENS & A_CODELENS & A_LEN_ & A_LEN & A_LENEXT & A_DIST & A_DISTEXT & A_MATCH & A_LIT & A_CHECK & A_LENGTH).
    cbv [HEAD DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM] in CASES, MNE.
    assert (MR : 16180 <= mode <= 16210) by (clear - CASES; lia).
    zrunb [0x8e2fc].
    setreg 11 (Z_to_bv 64 (mode - 16180))
      ltac:(rewrite <- (Z_to_bv_mod64 (mode + 18446744073709535436)), <- (Z_to_bv_mod64 (mode - 16180)); f_equal;
            replace (mode + 18446744073709535436) with (mode - 16180 + 1 * 2 ^ 64) by lia; symmetry; apply Z_mod_plus_full).
    zrunb [0x8e314].
    Local Ltac fold_reg_lit r :=
      let w := getreg r in
      lazymatch w with Z_to_bv 64 ?e => let v := eval vm_compute in e in is_Zlit v; change e with v end.
    Local Ltac disp Lb := fold_reg_lit 11; zrunb [Lb].
    Local Ltac arm A :=
      lazymatch goal with
      | SI : sinv ?cx0 ?st0 ?lf0 ?cf0, KA : KALL ?cx0 ?ly0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
          eapply (A st0 lf0 cf0);
            [ lazymatch goal with H : inf_ctx _ _ _ _ _ |- _ => exact H end | assumption | assumption | reflexivity | exact SI | eassumption
            | inf_vis_close | inf_hid_close | exact KA ]
      end.
    decompose [or] CASES; clear CASES; match goal with Hc : mode = _ |- _ => rewrite Hc in *; clear Hc; try clear mode end.
    - disp 0x8e334. arm A_HEAD.
    - disp 0x8e86c. arm A_DICTID.
    - disp 0x8ed44. arm A_DICT.
    - disp 0x8edec. arm A_TYPE.
    - disp 0x8edfc. arm A_TYPEDO.
    - disp 0x8e93c. arm A_STORED.
    - disp 0x8f03c. arm A_COPY_.
    - disp 0x8f054. arm A_COPY.
    - disp 0x8e3c4. arm A_TABLE.
    - disp 0x8eb0c. arm A_LENLENS.
    - disp 0x8f4cc. arm A_CODELENS.
    - disp 0x90cac. arm A_LEN_.
    - disp 0x90cc4. arm A_LEN.
    - disp 0x8e450. arm A_LENEXT.
    - disp 0x91224. arm A_DIST.
    - disp 0x8e430. arm A_DISTEXT.
    - disp 0x91680. arm A_MATCH.
    - disp 0x8e814. arm A_LIT.
    - disp 0x8e9b4. arm A_CHECK.
    - disp 0x90240. arm A_LENGTH.
    -
      zrunb [0x929cc].
      destruct KA as (_ & _ & _ & KLV0).
      eapply (KLV0 (IST 16208 last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) 1 lf cf wf fo);
        [exact SI| exact ARR| inf_vis_close| inf_hid_close].
    -
      zrunb [0x929cc].
      destruct KA as (_ & _ & _ & KLV0).
      eapply (KLV0 (IST 16209 last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) (-3) lf cf wf fo);
        [exact SI| exact ARR| inf_vis_close| inf_hid_close].
    - exfalso. lia.
    (* v240 is a vestige binder at 1.4 (InfABase's inf_locals no longer holds it) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Lemma loop_nat : forall cx ly (k : nat), inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx -> KLV cx ly -> arms_ok cx ly -> KDISPB cx ly (Z.of_nat k).
  Proof.
    intros cx ly k CTX PLEN KL ARMS. induction k as [|k IH].
    - unfold KDISP. intros until m. intros SI ME. exfalso. pose proof (meas_nonneg _ _ _ _ SI). cbn [Z.of_nat] in ME. lia.
    - rewrite Nat2Z.inj_succ. apply kdisp_step; assumption.
  Qed.

  Theorem loop_kdisp : forall cx ly B, inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx -> KLV cx ly -> arms_ok cx ly -> KDISPB cx ly B.
  Proof. intros cx ly B CTX PLEN KL ARMS. apply (kdisp_mono cx ly (Z.of_nat (Z.to_nat B))); [lia| apply loop_nat; assumption]. Qed.

  End Step.
End S.
End CANSEC1.
