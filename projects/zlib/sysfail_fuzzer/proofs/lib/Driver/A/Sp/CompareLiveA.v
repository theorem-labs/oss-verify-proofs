(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_vop_libA A_nsiteS A_vsiteA A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vchk_lib SA_Vkit SA_Vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V4_SUB14_proof CoreCallsA CompareLiveWalkA CompareLiveLoopA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA CompareNotesA CompareLiveModelA.
From Stdlib Require Import Strings.String.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Section Live.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation LR := LibRepFullA.librepFullA.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSA.AI_SA.
  Local Ltac frame := CoreCallsA.operation_frame.

  Theorem live : CompareNotesA.check resv 4.
  Proof.
    unfold CompareNotesA.check, V_check_stmtSA.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FPA MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    destruct MI as (c & MC). pose proof MC as MC0. apply MemInvAc_iff in MC.
    destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & PAY & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    close_ctxSA F K SPE SP. unfold aroomSA in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.

    eapply (implMDA_bindDnSA _ _ _ d st (fun r st' RNG' ms' => chk_midSA LR HP AI F SPE RNG k s sv m r st' RNG' ms' /\ dconstSA K (snd r))).
    2: { intros ok d3 st3 RNG3 ms3 [H3 DC3]. eapply chk_finishSA; first [eassumption|frame]. }
    eapply (CompareLiveModelA.modeled _ _ _ _ c HP); [exact HS|exact WF|]. unfold CompareLiveModelA.report.
    apply SA_V4_SUB14_proof.implMDA_prefixvS14.
    unfold SA_V_ENTRY. cbn [Z.eqb Pos.eqb].
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    assert (PL0 : 0 < zlength (d_prog d)) by lia.
    destruct (vop_ctx_ofSA LR HP AI F K SPE RNG d st m c SP FPA MC0 PL0) as (ctx & _).
    eapply (CompareLiveWalkA.walk RNG _ F SPE c (to_bytes (d_prog d)) m FR fc); [exact ctx| | |].
    - intros y10 short. rewrite E3,E5 in short. eapply trSA_Nfail. apply ExecF.evtF_done.
      replace (d_fe d - d_pc d <? 2) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      eapply (vnote_midSA LR HP AI CompareNotesA.note F K SPE RNG d st m m k s sv c FMT_expect_live_short _ [] AddrAS.d_dsl____str__15 SA_K_R_SHORT false).
      all: try CompareNotesA.note_side.
      + apply Printf_lines.line_expect_live_short.
      + vm_compute; split; congruence.
      + intros. eapply trSA_Rshort. eassumption.
    - intros y10 y13 y14 mn enough invalid V1 MU WM MI. eapply trSA_Nfail2. apply ExecF.evtF_done.
      rewrite E3,E5 in enough. replace (d_fe d-d_pc d <? 2) with false by (symmetry; apply Z.ltb_ge; lia).
      set (kind := znth (d_prog d) (d_pc d)). set (want := znth (d_prog d) (d_pc d+1)).
      assert (kind_read : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = kind)
        by (unfold kind; rewrite E3; apply zbyte_at_to_bytesSA; [exact FB|lia]).
      assert (want_read : zbyte_at (to_bytes (d_prog d)) (mv_pc c+1) = want)
        by (unfold want; rewrite E3; apply zbyte_at_to_bytesSA; [exact FB|lia]).
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as KR.
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c+1)) as WR.
      rewrite kind_read, want_read in *. rewrite E3 in V1.
      destruct (CompareNotesA.advance F K SPE RNG d st m mn k s sv c (d_pc d+2)
        SP SPR DC MC0 ltac:(lia) V1 MU WM MI STK) as ((c' & MC') & SPR' & PR' & DC' & WF').
      change (DSL_KIND_MAX (dtD_limits _)) with 64.
      replace (64 <? kind) with true by (symmetry; apply Z.ltb_lt; lia).
      eapply (vnote_midSA LR HP AI CompareNotesA.note F K SPE RNG (sd_pc d (d_pc d+2)) st mn m k s sv c' FMT_expect_live_range _
        [PLm.PA_u kind] AddrAS.d_dsl____str__16 SA_FAIL_TAIL false).
      all: try CompareNotesA.note_side.
      + cbn [args_staticA arg_staticA app]. split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|exact I].
      + apply Printf_lines.line_expect_live_range. lia.
      + pose proof (SA_V4_SUB14_proof.udecZ_lenS14 kind). unfold zlength; rewrite ?length_app; cbn [List.length DslBytes.s]; lia.
      + intros. assumption.
    - intros y10 y13 y14 mn enough valid V1 MU WM MI. eapply trSA_L1184. apply ExecF.evtF_done.
      rewrite E3,E5 in enough. replace (d_fe d-d_pc d <? 2) with false by (symmetry; apply Z.ltb_ge; lia).
      set (kind := znth (d_prog d) (d_pc d)). set (want := znth (d_prog d) (d_pc d+1)).
      assert (kind_read : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = kind)
        by (unfold kind; rewrite E3; apply zbyte_at_to_bytesSA; [exact FB|lia]).
      assert (want_read : zbyte_at (to_bytes (d_prog d)) (mv_pc c+1) = want)
        by (unfold want; rewrite E3; apply zbyte_at_to_bytesSA; [exact FB|lia]).
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as KR.
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c+1)) as WR.
      rewrite kind_read, want_read in *. rewrite E3 in V1.
      destruct (CompareNotesA.advance F K SPE RNG d st m mn k s sv c (d_pc d+2)
        SP SPR DC MC0 ltac:(lia) V1 MU WM MI STK) as ((c' & MC') & SPR' & PR' & DC' & WF').
      change (DSL_KIND_MAX (dtD_limits _)) with 64.
      replace (64 <? kind) with false by (symmetry; apply Z.ltb_ge; lia).
      set (got := CompareLiveLoopA.count kind (mv_h c)) in *.
      pose proof (CompareLiveLoopA.count_range kind (mv_h c)) as GR. fold got in GR.
      pose proof (hs_rel_length _ _ _ HS) as rows_len. pose proof (vw_h_len _ WF) as handles.
      assert (bounded : 0 <= got <= 16) by lia.
      eapply (vnote_midSA LR HP AI CompareNotesA.note F K SPE RNG (sd_pc d (d_pc d+2)) st mn m k s sv c' FMT_expect_live _
        [PLm.PA_u kind; PLm.PA_u want; PLm.PA_u got; PLm.PA_s (pass_fail (want =? got))]
        AddrAS.d_dsl____str__17 SA_K_R_LINE2 (want =? got)).
      all: try CompareNotesA.note_side.
      + cbn [args_staticA arg_staticA app]. do 3 (split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|]).
        split; [|exact I]. destruct (want =? got); vm_compute; reflexivity.
      + pose proof (Printf_lines.line_expect_live kind want (Z.to_N got) (want =? got) ltac:(lia) ltac:(lia) ltac:(lia)) as rendered.
        unfold udecN in rendered. rewrite Z2N.id in rendered by lia. exact rendered.
      + pose proof (SA_V4_SUB14_proof.udecZ_lenS14 kind). pose proof (SA_V4_SUB14_proof.udecZ_lenS14 want).
        pose proof (SA_V4_SUB14_proof.udecZ_lenS14 got). unfold zlength, pass_fail.
        destruct (want =? got); rewrite ?length_app; cbn [List.length DslBytes.s]; lia.
      + intros. eapply trSA_R1194; [lia|lia|assumption].
  Qed.
End Live.
