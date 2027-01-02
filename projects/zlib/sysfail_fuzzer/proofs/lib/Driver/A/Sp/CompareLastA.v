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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V4_SUB14_proof CoreCallsA CompareLastWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA CompareNotesA.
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

Local Lemma evaluate :
  forall (tgt : DslRunD.DslTargetD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
         (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (st : ModelA.PStateA),
    let report := fun (dn : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
                      (line : list Z) (ok : bool) =>
      DslMonad.bindD
        (DslPrimD.dsl_vnote ModelA.psa_so ModelA.set_so_psa (DslRunD.dtD_limits tgt) line)
        (fun _ => DslMonad.retD ok) dn st in
    DslRunD.vop_checkD ModelA.psa_so ModelA.set_so_psa tgt 3 d st =
      if Z.leb (DState.d_fe d) (DState.d_pc d) then
        report d (DslBytes.s "expect last short FAIL"%string ++ [10]) false
      else
        let want := Prelim.znth (DState.d_prog d) (DState.d_pc d) in
        let dn := DState.sd_pc d (DState.d_pc d + 1) in
        if Z.ltb DslState.DSL_NONE want then
          report dn (DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++
                     DslBytes.s " unknown FAIL"%string ++ [10]) false
        else
          let got := DState.d_last_rc dn in
          let ok := Z.eqb want got in
          report dn (DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++
                     DslBytes.s " got="%string ++ DslBytes.sdecZ got ++
                     DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10]) ok.
Proof.
  intros tgt d st. unfold DslRunD.vop_checkD, DslPrimD.fr_avail.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.bindD_pure_evalSA.
  cbv beta iota zeta delta [fst snd DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT
                            DslRun.DSL_VOP_LAST Z.eqb Pos.eqb].
  destruct (Z.leb (DState.d_fe d) (DState.d_pc d)) eqn:Hend.
  - assert (Short : (1 <=? Z.to_N (DState.d_fe d - DState.d_pc d))%N = false).
    { apply N.leb_gt. apply Z.leb_le in Hend. lia. }
    rewrite Short. reflexivity.
  - assert (Avail : (1 <=? Z.to_N (DState.d_fe d - DState.d_pc d))%N = true).
    { apply N.leb_le. apply Z.leb_gt in Hend. lia. }
    rewrite Avail. cbv beta iota zeta delta [negb].
    unfold DslPrimD.dsl_u8. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.bindD_pure_evalSA.
    cbv beta. rewrite Hend. cbv beta iota zeta delta [fst snd].
    unfold DslMonad.bindD at 1. unfold DslMonad.getD.
    rewrite Monad.mbind_mret. cbv beta iota zeta delta [fst snd].
    destruct (Z.ltb DslState.DSL_NONE (Prelim.znth (DState.d_prog d) (DState.d_pc d)));
      reflexivity.
Qed.
Local Definition last_model (tgt : DslRunD.DslTargetD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
    (d : DS) :=
    let report := fun (dn : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
                      (line : list Z) (ok : bool) =>
      DslMonad.bindD
        (DslPrimD.dsl_vnote ModelA.psa_so ModelA.set_so_psa (DslRunD.dtD_limits tgt) line)
        (fun _ => DslMonad.retD ok) dn in
      if Z.leb (DState.d_fe d) (DState.d_pc d) then
        report d (DslBytes.s "expect last short FAIL"%string ++ [10]) false
      else
        let want := Prelim.znth (DState.d_prog d) (DState.d_pc d) in
        let dn := DState.sd_pc d (DState.d_pc d + 1) in
        if Z.ltb DslState.DSL_NONE want then
          report dn (DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++
                     DslBytes.s " unknown FAIL"%string ++ [10]) false
        else
          let got := DState.d_last_rc dn in
          let ok := Z.eqb want got in
          report dn (DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++
                     DslBytes.s " got="%string ++ DslBytes.sdecZ got ++
                     DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10]) ok.

Local Lemma modeled {rc : runConstT} RNG tgt (d : DS) st Q ms :
  implMDA RNG (last_model tgt d) st Q ms ->
  implMDA RNG (DslRunD.vop_checkD psa_so set_so_psa tgt 3 d) st Q ms.
Proof.
  unfold implMDA. rewrite (evaluate tgt d st). unfold last_model.
  destruct (d_fe d <=? d_pc d), (DSL_NONE <? znth (d_prog d) (d_pc d)); exact (fun h => h).
Qed.

Section Last.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation LR := LibRepFullA.librepFullA.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSA.AI_SA.
  Local Ltac frame := CoreCallsA.operation_frame.

  Theorem last : CompareNotesA.check resv 3.
  Proof.
    unfold CompareNotesA.check, V_check_stmtSA.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FPA MI SPR SINV DC DI AR FRM PC1 SUB -> -> -> ->.
    destruct MI as (c & MC). pose proof MC as MC0. apply MemInvAc_iff in MC.
    destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & PAY & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last_eq & _).
    close_ctxSA F K SPE SP. unfold aroomSA in AR. destruct AR as (AR1 & AR2 & AR3).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    pose proof (vw_last_rc _ WF) as GR.
    eapply (implMDA_bindDnSA _ _ _ d st (fun r st' RNG' ms' => chk_midSA LR HP AI F SPE RNG k s sv m r st' RNG' ms' /\ dconstSA K (snd r))).
    2: { intros ok d3 st3 RNG3 ms3 [H3 DC3]. eapply chk_finishSA; first [eassumption|frame]. }
    apply modeled. unfold last_model.
    apply SA_V4_SUB14_proof.implMDA_prefixvS14.
    unfold SA_V_ENTRY. cbn [Z.eqb Pos.eqb].
    replace (wz (ac_pay F)) with (wz (mv_prog c)) by (rewrite E1; reflexivity).
    replace (wz (d_fe d)) with (wz (mv_frame_end c)) by (rewrite E5; reflexivity).
    replace (wz (d_pc d - 1)) with (wz (mv_pc c - 1)) by (rewrite E3; reflexivity).
    replace (wz (d_pc d)) with (wz (mv_pc c)) by (rewrite E3; reflexivity).
    assert (PL0 : 0 < zlength (d_prog d)) by lia.
    destruct (vop_ctx_ofSA LR HP AI F K SPE RNG d st m c SP FPA MC0 PL0) as (ctx & _).
    eapply (CompareLastWalkA.walk RNG _ F SPE c (to_bytes (d_prog d)) m FR fc); [exact ctx| | |].
    - intros y10 short. rewrite E3,E5 in short. eapply trSA_Nfail. apply ExecF.evtF_done.
      replace (d_fe d <=? d_pc d) with true by (symmetry; apply Z.leb_le; lia). cbv iota.
      eapply (vnote_midSA LR HP AI CompareNotesA.note F K SPE RNG d st m m k s sv c FMT_expect_last_short _ [] AddrAS.d_dsl____str__12 SA_K_R_SHORT false).
      all: try CompareNotesA.note_side.
      + apply Printf_lines.line_expect_last_short.
      + vm_compute; split; congruence.
      + intros. eapply trSA_Rshort. eassumption.
    - intros y14 mn more invalid (V1 & MU & WM & MI). eapply trSA_Ncall2. apply ExecF.evtF_done.
      rewrite E3,E5 in more. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia).
      set (want := znth (d_prog d) (d_pc d)).
      assert (read : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = want)
        by (unfold want; rewrite E3; apply zbyte_at_to_bytesSA; [exact FB|lia]).
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as WR. rewrite read in *.
      rewrite E3 in V1.
      destruct (CompareNotesA.advance F K SPE RNG d st m mn k s sv c (d_pc d+1)
        SP SPR DC MC0 ltac:(lia) V1 MU WM MI STK) as ((c' & MC') & SPR' & PR' & DC' & WF').
      change DSL_NONE with 3. replace (3 <? want) with true by (symmetry; apply Z.ltb_lt; lia).
      eapply (vnote_midSA LR HP AI CompareNotesA.note F K SPE RNG (sd_pc d (d_pc d+1)) st mn m k s sv c' FMT_expect_last_unknown _
        [PLm.PA_u want] AddrAS.d_dsl____str__13 SA_FAIL_TAIL false).
      all: try CompareNotesA.note_side.
      + cbn [args_staticA arg_staticA app]. split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|exact I].
      + apply Printf_lines.line_expect_last_unknown. lia.
      + pose proof (SA_V4_SUB14_proof.udecZ_lenS14 want). unfold zlength; rewrite ?length_app; cbn [List.length DslBytes.s]; lia.
      + intros. assumption.
    - intros y10 mn more valid (V1 & MU & WM & MI). eapply trSA_Lfdc. apply ExecF.evtF_done.
      rewrite E3,E5 in more. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia).
      set (want := znth (d_prog d) (d_pc d)).
      assert (read : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = want)
        by (unfold want; rewrite E3; apply zbyte_at_to_bytesSA; [exact FB|lia]).
      pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as WR. rewrite read in *.
      rewrite E3 in V1.
      destruct (CompareNotesA.advance F K SPE RNG d st m mn k s sv c (d_pc d+1)
        SP SPR DC MC0 ltac:(lia) V1 MU WM MI STK) as ((c' & MC') & SPR' & PR' & DC' & WF').
      change DSL_NONE with 3. replace (3 <? want) with false by (symmetry; apply Z.ltb_ge; lia).
      change (d_last_rc (sd_pc d (d_pc d + 1))) with (d_last_rc d). rewrite last_eq.
      eapply (vnote_midSA LR HP AI CompareNotesA.note F K SPE RNG (sd_pc d (d_pc d+1)) st mn m k s sv c' FMT_expect_last _
        [PLm.PA_u want; PLm.PA_i (d_last_rc d); PLm.PA_s (pass_fail (want =? d_last_rc d))]
        AddrAS.d_dsl____str__14 SA_K_R_LINE (want =? d_last_rc d)).
      all: try CompareNotesA.note_side.
      + cbn [args_staticA arg_staticA app].
        split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [split; [lia|rewrite unsigned_lit by lia; reflexivity]|].
        split; [|exact I]. destruct (want =? d_last_rc d); vm_compute; reflexivity.
      + unfold pass_fail. apply Printf_lines.line_expect_last; lia.
      + pose proof (SA_V4_SUB14_proof.udecZ_lenS14 want).
        pose proof (SA_V4_SUB14_proof.udecZ_lenS14 (d_last_rc d)).
        unfold zlength, sdecZ, pass_fail. replace (d_last_rc d <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct (want =? d_last_rc d); rewrite ?length_app; cbn [List.length DslBytes.s]; lia.
      + intros. eapply trSA_Rfec; [lia|lia|assumption].
  Qed.
End Last.
