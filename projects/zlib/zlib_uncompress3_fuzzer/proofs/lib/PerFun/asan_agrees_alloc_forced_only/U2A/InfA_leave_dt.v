(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_leave_dt.v, SHA-256
   d1982d41ca3400a5ed4b86919eef131e0aef5dc54403e840d24615f2274d4aa7 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_pro.v, SHA-256
   58da14f20bd1d47d5d0e6386c30e9257be0814940a7c9309d43e00a02010b63f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InitA_pre.v, SHA-256
   05418cbf1b48402c427ed29ee79bf5e671da269a01cc3ceba0fb404bfbd6c5c8; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_leave_dtAnd2More.v, SHA-256
   85c873c1f0d30bcd352b56acf04be81fdf657628b07f8336efce223e6a79b907; one module of it, as a file of its own; loads and
   names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_leave_dt.v, SHA-256
   66a511b61bcbfb7d108dba9cf60f67bf59538059dbd20bcd7eebe8c5f25d769c; with the module paths and addresses of this target.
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


Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation VISR cx ly st lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v240 v504 vnext j512 j520
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) zti (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (c_osz cx - t_cout st))
            zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st)) back was pad m).

  Definition LV_K1 (cx : ictx) (ly : ilay) (st : ist) (rv : Z) (lf cf wf fo : Z -> Z)
      (v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word) : Prop :=
    forall (zdt' : word) (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y26 y28 y30 y31 : word) (m1 : amem),
      VISR cx ly st lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt' zadl zres zp1 zp2 zp3 havedict dmax check total back was pad m1 ->
      inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m1 ->
      evtF asegs RNG POST
        (* InfA_fin's inf_fin entry at 1.4 (out a1, rv s7, F0 shadow s8, F0 s9, have s11, left t4) *)
        (MS (mkR y1 (Z_to_bv 64 (l_SPA ly)) gp tp y5 y6 y7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) (Z_to_bv 64 (l_F0 ly))
                 (Z_to_bv 64 (t_out st)) y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 (Z_to_bv 64 rv)
                 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly)) y26 (Z_to_bv 64 (c_n cx - t_cin st)) y28
                 (Z_to_bv 64 (c_osz cx - t_cout st)) y30 y31)
            FR (Z_to_bv 64 0x92cc4) fc None m1 (seg_rom asegs)).
  Definition LV_K2 (cx : ictx) (ly : ilay) (st : ist) (rv : Z) (lf cf wf fo : Z -> Z)
      (v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word) : Prop :=
    forall (zdt' : word) (y5 y6 y7 y13 y14 y15 y16 y17 y22 y26 y28 y31 : word) (m1 : amem),
      VISR cx ly st lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt' zadl zres zp1 zp2 zp3 havedict dmax check total back was pad m1 ->
      inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m1 ->
      (c_w cx <> 0 \/ (t_out st <> c_osz cx - t_cout st /\ t_mode st <= 16208)) ->
      evtF asegs RNG POST
        (* the 1.4 call state at A_UPDATEWINDOW: left saved in s3, copy in s4, SHB s5, rv s7, F0 shadow s8, F0 s9, have
           s11, left t4, mode shadow t5 *)
        (MS (mkR (Z_to_bv 64 0x92c60) (Z_to_bv 64 (l_SPA ly)) gp tp y5 y6 y7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) (Z_to_bv 64 (l_Zs ly))
                 (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (t_out st - (c_osz cx - t_cout st))) y13 y14 y15 y16 y17 (Z_to_bv 64 (l_Zs ly))
                 (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (t_out st - (c_osz cx - t_cout st))) (Z_to_bv 64 2147450880) y22 (Z_to_bv 64 rv)
                 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly)) y26 (Z_to_bv 64 (c_n cx - t_cin st)) y28
                 (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880)) y31)
            FR (Z_to_bv 64 A_UPDATEWINDOW) fc None m1 (seg_rom asegs)).

  Lemma inf_leave_dt : forall (cx : ictx) (ly : ilay) (st : ist) (rv : Z) (lf cf wf fo : Z -> Z)
      (v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word)
      (x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x22 x26 x28 x31 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Z.of_nat (length payload) = c_n cx ->
    sinv cx st lf cf -> inf_arr_ok cx wf fo -> 0 <= rv < 18446744073709551616 ->
    VISR cx ly st lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad m ->
    inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m ->
    LV_K1 cx ly st rv lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zadl zres zp1 zp2 zp3 havedict dmax check total back was pad ->
    LV_K2 cx ly st rv lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zti zto zmsg zopq zadl zres zp1 zp2 zp3 havedict dmax check total back was pad ->
    evtF asegs RNG POST
      (* the 1.4 state (inf_leave_main's walk from LEAVE_MS): a1 = the bits shadow, s4 = out - left, s5 = SHB, s7 = rv,
         s8 / s9 = the fake frame, s11 = have, t4 = left *)
      (MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) (Z_to_bv 64 (l_F0 ly))
               (Z_to_bv 64 (Z.shiftr (c_p cx + 104) 3 + 2147450880)) x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (l_Zs ly)) x19
               (Z_to_bv 64 (t_out st - (c_osz cx - t_cout st))) (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 rv)
               (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly)) x26 (Z_to_bv 64 (c_n cx - t_cin st))
               x28 (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880)) x31)
          FR (Z_to_bv 64 0x92b8c) fc None m (seg_rom asegs)).
  Proof.
    intros until m. intros CTX PLEN SI ARR RRV VIS HID K1 K2.
    pose proof SI as (_ & _ & _ & MO). pose proof (proj1 MO) as REACH. clear MO.
    unfold LV_K1 in K1. unfold LV_K2 in K2.
    inf_arm_open.
    assert (MODER : 16180 <= mode <= 16210) by (unfold reach in REACH; cbv [HEAD DICTID MEM] in REACH; lia).
    destruct (Z.eqb_spec Wd 0) as [WZ|WNZ].
    -
      subst Wd. change (wsz (ICX u S D n 6336512 osz 0 cin0 cout0 W0 K0 zc)) with 0 in *.
      zrunb [0x92cc4; 0x939d8].
      zbr KOUT.
      +
        zrunb [0x92cc4; 0x939d8]. (* 1.4 joins ld a1,432(s1) *)
        eapply (K1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _); [inf_vis_close| inf_hid_close].
      + zrunb [0x92cc4; 0x939d8].
        zbr KMODE.
        *
          zrunb [0x92cc4; 0x939d8]. (* 1.4 joins ld a1,432(s1) *)
        eapply (K1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _); [inf_vis_close| inf_hid_close].
        * zrunb [0x92cc4; 0x939d8].
          eapply (K2 _ _ _ _ _ _ _ _ _ _ _ _ _); [inf_vis_close| inf_hid_close| right; split; lia].
    -
      assert (WSZ : wsz (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) = 32768)
        by (unfold wsz; cbn [c_w]; destruct (Z.eqb_spec Wd 0); [contradiction| reflexivity]).
      rewrite WSZ in *.
      zrunb [0x92cc4; 0x939d8].
      lazymatch goal with H : rw_cells asegs _ S (C8 _ :: _) |- _ => rewrite <- WSZ in H end.
      eapply (K2 _ _ _ _ _ _ _ _ _ _ _ _ _); [inf_vis_close| inf_hid_close| left; exact WNZ].
    (* v240 is a vestige binder at 1.4 *)
    Unshelve. all: try exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
