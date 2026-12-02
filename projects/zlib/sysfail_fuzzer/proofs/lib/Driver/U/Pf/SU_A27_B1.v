(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model PA_lib PA_minv PA_stageSU PA_zsite PA_sites U_u8 H_u16 H_hget H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS tr_hget_SU tr_hget_SU_proof U_u16_SU U_u16_SU_proof U_fill_SU U_fill_SU_proof F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2 dsl_flag_spec_r2_proof dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU report_siteGPSU HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require keep_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU keep_capSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A27.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A27_walk SU_A27_H SU_A27_Mi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac tr27 H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold SU_V_OFF, SU_DS_SAVES_OFF, VSIZE in *; lia].
Local Ltac tr27s H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; rewrite ?cs_mapC8_27U; unfold SU_V_OFF, SU_DS_SAVES_OFF, VSIZE in *; lia].
Local Ltac subfp27 := unfold sub_fp; intros xx HXX; cbn [outside] in HXX |- *;
  repeat match type of HXX with _ /\ _ => let H := fresh in destruct HXX as [H HXX] end; repeat split; try exact I; lia.
Local Ltac bnd27 := unfold SU_DS_FRAME, SU_DS_SAVES_OFF, SU_V_OFF in *; lia.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).


Section Br27_1.
  Context {rc : runConstT}.

  Lemma br27_trunc
    (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (librep    : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp        : option DslZlibS.zobj -> Z -> Prop) :
    tail27_T zkill_def zkill_inf zkill_gz librep hp -> close27_T zkill_def zkill_inf zkill_gz librep hp ->
    br27_T zkill_def zkill_inf zkill_gz librep hp 1 SU27_KIND.
  Proof using.
    intros TAIL CLOSE. cbv beta delta [br27_T].
    intros F d st sv FR fc m LA LBL kf d1 d3 d6 c6 mb o16 l16 xb sn p nn loc8 LA8 LBL8 m8 m9 m10 st1 p9 A9 COPY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
      c9 dz mode off l16m mask
      AOK ROOM LSV FC XK HP IB1 IB2 IB3 DI1 KP KC PC1 QP QC PS13 RP RC PS36 MF6 MBR O16R L16R XBR SNR OFR MDR Enn NNR CAP OC8 CH8 HP8 IB18 IB28 IB38 GZ8 ZC CB9 BR V9 SCR9 CH9 WF9 REL9 HP9 LR9 FRK9 STF9 SV9 LOC9 PRA9 LCOPY FBC MU10 WM10 MI10 DST10 OC9 STF10 SV10 LOC10 OC10 V10 PR910 PRA10 PC6 DI6 DIZ MFZ PCZ LOCm EARz EHVz MKR L16M L16L EM.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in ALS, AAB.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
     
    apply evt_done.
    replace (Z.to_N mode =? 0)%N with false by (rewrite EM; reflexivity).
     
    assert (E2F : (Z.to_N mode =? 2)%N = false) by (rewrite EM; reflexivity). rewrite E2F at 1.
    eapply (run_bind27MM _ (COPY, 1 + l16m) dz); [intros st0; reflexivity|].
    cbv beta iota zeta.
    eapply (TAIL F d m sv dz st1 m10 c9 loc8 COPY kf mode sn off (1 + l16m) (l16m + 1) mask nn (A9 + 16));
      [ exact AOK| exact LSV| | exact DIZ| exact MFZ| exact ROOM| exact SV10| exact LOC10| exact OC10| exact PRA10| exact LOCm
      | exact FBC| first [(unfold zlength; rewrite LCOPY; clear - NNR; lia)| (unfold zlength; rewrite LCOPY; lia)]
      | first [(clear - NNR CAP; lia)| lia]
      | first [(clear - BA1 BA2 BA3 BA4 BA5 AL AH; lia)| lia]
      | first [(clear - BA1 BA2 BA3 BA4 BA5 NNR CAP AL AH; lia)| lia]
      | first [exact MDR| lia]| first [exact SNR| lia]| first [exact OFR| lia]
      | first [(clear - L16M SNR; lia)| lia]
      | first [(clear - MKR; unfold mask; lia)| lia]
      | first [(intros _; apply Z.add_comm)| (intros; lia)]| exact FC].
    eapply (CLOSE F d6 dz st st1 m8 m9 m10 [(A9 + 16, A9 + 16 + nn)] c6 c9 LA8 LBL8 p9 A9 nn COPY);
      first [ exact AOK| exact IB18| exact IB28| exact IB38| exact ZC| exact CH9| exact SCR9| exact HP9| exact CB9| exact HP8| exact BR
            | exact GZ8| exact LR9| exact CH8| exact MU10| exact WM10| exact MI10| exact STF10| exact V10| exact REL9| exact WF9
            | exact EARz| exact EHVz| exact (rw_cells_CB_bytes27U _ _ _ _ DST10)| (unfold zlength; rewrite LCOPY; lia)| reflexivity| lia| idtac ].
    constructor; [right; right; cbn; lia| constructor].
  Qed.
End Br27_1.
