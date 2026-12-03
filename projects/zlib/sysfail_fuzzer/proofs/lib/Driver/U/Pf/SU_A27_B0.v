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


Section Br27_0.
  Context {rc : runConstT}.

  Lemma br27_flip
    (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit)
    (librep    : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp        : option DslZlibS.zobj -> Z -> Prop) :
    tail27_T zkill_def zkill_inf zkill_gz librep hp -> close27_T zkill_def zkill_inf zkill_gz librep hp ->
    br27_T zkill_def zkill_inf zkill_gz librep hp 0 SU27_FLIP.
  Proof using.
    intros TAIL CLOSE. cbv beta delta [br27_T].
    intros F d st sv FR fc m LA LBL kf d1 d3 d6 c6 mb o16 l16 xb sn p nn loc8 LA8 LBL8 m8 m9 m10 st1 p9 A9 COPY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
      c9 dz mode off l16m mask
      AOK ROOM LSV FC XK HP IB1 IB2 IB3 DI1 KP KC PC1 QP QC PS13 RP RC PS36 MF6 MBR O16R L16R XBR SNR OFR MDR Enn NNR CAP OC8 CH8 HP8 IB18 IB28 IB38 GZ8 ZC CB9 BR V9 SCR9 CH9 WF9 REL9 HP9 LR9 FRK9 STF9 SV9 LOC9 PRA9 LCOPY FBC MU10 WM10 MI10 DST10 OC9 STF10 SV10 LOC10 OC10 V10 PR910 PRA10 PC6 DI6 DIZ MFZ PCZ LOCm EARz EHVz MKR L16M L16L EM.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof PA_fr_lib.SU_V_OFF_val as EVO.
    unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in ALS, AAB.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
     
    assert (NNS : nn = sn) by (rewrite Enn; unfold su27_newn; rewrite EM; reflexivity).
    eapply (su27_s8x _ (ac_sp F - 352) (A9 + 16) off nn mask (to_bytes COPY) m10 FR fc);
      [clear - BA1; lia| clear - BA4 AH; lia| clear - OFR NNS; lia| clear - MKR; unfold mask; lia| exact MI10| exact DST10
      | rewrite PA_fr_lib.to_bytes_length; exact LCOPY|].
    intros m11 DST11 MU11 WM11 MI11 y10 y11.
    apply evt_done.
    replace (Z.to_N mode =? 0)%N with true by (rewrite EM; reflexivity).
    set (COPY' := set_nthN (Z.to_N off) COPY (Z.lxor (nthN (Z.to_N off) COPY 0) mask)).
    eapply (run_bind27MM _ (COPY', 0) dz); [intros st0; reflexivity|].
    cbv beta iota zeta.
    rewrite <- (flip_bytes27U COPY off mask FBC ltac:(clear - OFR NNS NNR LCOPY; unfold zlength; lia)) in DST11. fold COPY' in DST11.
    assert (MU911 : munch [(A9 + 16, A9 + 16 + nn)] m9 m11) by (eapply munch_trans; [exact MU10| exact MU11]).
    assert (WM911 : wmono psegsUS m9 m11) by (eapply wmono_trans; [exact WM10| exact WM11]).
    assert (STF11 : stk psegsUS m11 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact STF10| exact MU11| exact WM11| cbn; lia]).
    assert (SV11 : rw_cells psegsUS m11 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)) by tr27s SV10 MU11 WM11.
    assert (LOC11 : rw_cells psegsUS m11 (ac_sp F - 352) [CB 248 loc8]) by tr27 LOC10 MU11 WM11.
    assert (OC11 : rw_cells psegsUS m11 (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 sn)]) by tr27 OC10 MU11 WM11.
    assert (V11 : VAT psegsUS m11 (ac_sp F + SU_V_OFF) c9)
      by (unfold VAT in *; eapply rw_cells_transport; [exact V10| exact MU11| exact WM11| rewrite vcells_size; cbn; unfold SU_V_OFF, VSIZE in *; lia]).
    assert (PR911 : presSU F (winVSU F) m9 m11)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU_proof.presSU_heap_writeK F st1 LA8 LBL8 (p9, A9, 16 + nn)
                  m9 m11 (A9 + 16) nn AOK HP9 ltac:(cbn; lia) ltac:(cbn; lia) MU911 WM911).
    assert (PRA11 : presSU F (winArmSU F) m m11)
      by (eapply PA_fr_lib.presSU_trans; [exact PRA9| eapply SU_A15_lib.presSU_mono; [| exact PR911]; intros a X; left; exact X]).
    assert (ZLC' : zlength COPY' = nn) by (unfold zlength, COPY'; rewrite length_set_nthN, LCOPY; lia).
    eapply (TAIL F d m sv dz st1 m11 c9 loc8 COPY' kf mode sn off 0 (l16m + 1) mask nn (A9 + 16));
      [ exact AOK| exact LSV| | exact DIZ| exact MFZ| exact ROOM| exact SV11| exact LOC11| exact OC11| exact PRA11| exact LOCm
      | exact (flip_ok27U COPY off mask FBC ltac:(clear - MKR; unfold mask; lia))| exact ZLC'| clear - NNR CAP; lia| clear - BA1; lia
      | clear - BA4 AH; lia| exact MDR| exact SNR| exact OFR| clear - L16M SNR; lia| clear - MKR; unfold mask; lia
      | clear - EM; intros; lia| exact FC].
    eapply (CLOSE F d6 dz st st1 m8 m9 m11 [(A9 + 16, A9 + 16 + nn)] c6 c9 LA8 LBL8 p9 A9 nn COPY');
      first [ exact AOK| exact IB18| exact IB28| exact IB38| exact ZC| exact CH9| exact SCR9| exact HP9| exact CB9| exact HP8| exact BR
            | exact GZ8| exact LR9| exact CH8| exact MU911| exact WM911| exact MI11| exact STF11| exact V11| exact REL9| exact WF9
            | exact EARz| exact EHVz| exact (rw_cells_CB_bytes27U _ _ _ _ DST11)| exact ZLC'| reflexivity| lia| idtac ].
    constructor; [right; right; cbn; lia| constructor].
  Qed.
End Br27_0.
