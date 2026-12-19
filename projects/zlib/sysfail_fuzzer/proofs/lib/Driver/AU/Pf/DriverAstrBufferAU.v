(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrOperationsAU DriverAstrRepAU GzipPrintfErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzBufferS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk ZHooksS DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS A_hsiteSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation choiceDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_err := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_err.
#[local] Abbreviation gzbuffer_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBufferS.gzbuffer_m.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
 
#[local] Abbreviation sz37 sel :=
  (nthN (Z.to_N sel) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgArmsS.GZ_BUFFER_SIZES 0).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrBufferGetAU DriverAstrBufferNoteAU BufferPathAU DriverAstrByteAU BufferChoiceAU BufferLoadAU BufferErrnoAU DriverAstrBufferCallAU GzErrorCallAU DriverAstrBufferLocalAU SAU_A54_cl SAU_A37_tab_sh SAU_A37_tab_cell SAU_A37_tab_addr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module B := BufferContractAU.
Module U8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation st37c := (B.st37c librep hp AI).
Local Notation st37 := (B.st37 librep hp AI).
Local Ltac ret37 n := replace (ret_pc (wz n)) with (wz n) by (apply bv_eq;vm_compute;reflexivity).
Section Buffer.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  Local Notation ZS := (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io).
  Theorem buffer_operation : DriverAstrOperationsAU.operation resv 37%N.
  Proof.
    unfold DriverAstrOperationsAU.operation. apply arm_stmtSAUx_of. unfold arm_stmtSAU.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
       OK ESP BK FP MI LEN DF DK DI ROOM NB RSV -> -> FC CAP GZR.
    pose proof (CAP ltac:(lia)) as FILE.
    eapply (B.implMDA_ext37 RNG _ (ZS 37%N d)); [intros s0; apply SA_A37_proof.step37_eq;exact FILE|].
    assert (OP : ZS 37%N = @GzCfgArmsS.op_gz_buffer PStateA aptrA psa_so set_so_psa) by reflexivity.
    rewrite OP. unfold GzCfgArmsS.op_gz_buffer. rewrite BufferPathAU.entry_address.
    destruct MI as (c0 & MC0). pose proof (FrameAlignment.AU.arm_frame_aligned librep hp F FB RNG d s m c0 MC0) as F64.
    assert (CTX : B.ctx37 resv F FB sv) by exact (conj OK (conj ESP (conj BK (conj F64 (conj LEN RSV))))).
    assert (S0 : st37 F FB RNG d s m sv) by (exists c0;exact (conj FP (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) DK)))).
    pose proof ROOM as ((PCFE & AC & _) & _).
    assert (RM0 : B.room37 d 0 d) by exact (conj ROOM (conj GZR (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) (conj DI FILE)))).
    apply B.implMDA_prefix37. unfold arm_regsSAU. eapply BufferPathAU.entry. apply EF.evtF_done.
    eapply B.implMDA_bindD37.
    { eapply (DriverAstrBufferGetAU.get_handle resv F FB RNG d d s m sv); [exact CTX|exact S0|exact RM0|exact FC]. }
    cbv beta. intros w d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2.
    destruct PO2 as (FK2 & pv & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & PVR & WRES).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    destruct S2 as (FP2 & MC2 & REAL2 & FAKE2). destruct RM2 as (R00 & GR00 & MF2 & DI2 & C00).
    assert (PL : 0 < zlength (d_prog d2)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF2);exact (proj2 ROOM)).
    pose proof MC2 as (LA & LB & er & _ & REL & WF & _). pose proof REL as (_ & _ & PC & _ & FE & _).
    set (bz := U8.u8_val c2 (to_bytes (d_prog d2))). set (sel:=bz mod 21).
    set (d3:=sd_pc d2 (U8.u8_pc c2)). set (c3:=set_pc c2 (U8.u8_pc c2)).
    assert (BZR : 0<=bz<256) by (unfold bz,U8.u8_val; destruct (mv_pc c2 <? mv_frame_end c2); [apply USpTac.zbyte_at_range|lia]).
    assert (SELR : 0<=sel<21) by (unfold sel;apply Z.mod_pos_bound;lia).
    assert (CSEL : choiceDA 21%N d2 = (Z.to_N sel,d3)).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.u8_simA hp _ _ d2 c2 REL WF) as (UV & _).
      pose proof (SA_A28_proof.choice_state28A d2 c2 PC FE) as SD.
      change (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d2) = d3) in SD.
      change (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d2) = bz) in UV.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d2) as [b dd]. cbn in SD. subst dd.
      cbn [fst] in UV. fold bz in UV. rewrite UV. unfold sel. rewrite Z2N.inj_mod by lia. reflexivity. }
    assert (RM3 : B.room37 d 0 d3).
    { split; [exact ROOM|]. split; [exact GZR|]. split.
      - apply (ArmKitPA.mf_transA 0 0 d d2 d3 MF2); [|lia|lia].
        unfold d3,U8.u8_pc. rewrite PC,FE. apply SAU_A54_cl.mf_pc1_54. destruct MF2;lia.
      - split;[|exact FILE]. apply SA_A28_proof.dinv_sd_pc28A; [exact DI2|exact (proj1 (SA_A28_proof.choice_pc28A d2 c2 PC FE WF))]. }
    apply B.implMDA_prefix37. unfold arm_regsSAU. eapply BufferPathAU.read.
    eapply (DriverAstrByteAU.read_byte F FB RNG2 d2 s2 m2 c2 sv); [exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MC2|exact REAL2|exact FAKE2|exact PL|].
    intros m3 r3 z11 z12 z13 z14 z15 MC3 REAL3 FAKE3 PR23. ret37 SA37_RET_BYTE.
    change (MemInvAc librep hp AI (arm_ctxA F FB) RNG2 d3 s2 m3 c3) in MC3.
    assert (S3 : st37c F FB RNG2 d3 s2 m3 c3 sv) by exact (conj FP2 (conj MC3 (conj REAL3 FAKE3))).
    pose proof (B.presFA_trans37 AI _ _ _ _ _ PR2 PR23) as PR03.
    apply EF.evtF_done.
    eapply (B.implMDA_run_bind37 RNG2 _ _ d2 (choiceDA 21%N d2));
       [intros s0;apply ArmKitM1SA.dsl_choice_runAg|].
    rewrite CSEL. cbv beta. cbn [fst snd]. apply B.implMDA_prefix37.
    eapply (BufferChoiceAU.choice _ RNG2 pv bz); [exact PVR|exact BZR| |].
    - intros PV0. destruct w as [[slot e]|]; [destruct WRES as (g & (PVP & _));exfalso;lia|].
      apply EF.evtF_done. cbv beta iota zeta.
      apply (B.implMDA_run37 RNG2 _ (fun dx : DS => (DSL_SKIP,dx))); [intros s0;reflexivity|].
      apply EF.evtF_done. eapply (B.post37 librep hp AI F FB RNG RNG2 d d3 s2 m m3 sv _ _ DSL_SKIP 0);
        [exact FK2| exists c3;exact S3|exact FRM2|unfold DSL_SKIP;lia|exact PR03|exact RM3|lia].
    - intros PNZ q0 q1 q2. destruct w as [[slot e]|]; [|exfalso;exact (PNZ WRES)]. destruct WRES as (g & SRC).
      assert (SRC3 : ShadowGzipHandle.source d3 c3 slot e g pv) by exact SRC.
      destruct (DriverAstrBufferLocalAU.sizes_table resv F FB RNG2 d3 s2 m3 c3 sv sel CTX S3 SELR) as (MIT & SZT & RT & RSH).
      destruct (SAU_A37_tab_sh.sa37_tab_shadow m3 sel SZT SELR) as (ks & RDS & AOKT).
      pose proof SAU_A37_tab_addr.sa37_tab_hi as TH.
      assert (TL : 0<SA37_TAB) by (vm_compute;reflexivity).
      fold sel. eapply (BufferLoadAU.load_size _ RNG2 pv (SA37_TAB+4*sel) (sz37 sel) ks);
        [exact MIT|lia|lia|exact (SAU_A37_tab_cell.tbl37_cellA m3 sel MIT SELR)|exact RT|exact RDS|exact AOKT|exact RSH|].
      pose proof RM3 as (_ & _ & MF3 & DI3 & _).
      pose proof (SU_A37_proof.tbl37_rangeU sel SELR) as (SZ & SC & _).
      eapply (DriverAstrBufferCallAU.gzbuffer_call F FB RNG2 d d3 s2 m3 c3 sv slot e g pv (sz37 sel));
        [exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MC3|exact REAL3|exact FAKE3|exact AC|exact MF3|exact DI3|exact SRC3|exact SZ|exact SC|exact FRM2|].
      intros m4 r g1 y11 y12 y13 y14 y15 MODEL RC S4 PR34 MF4 DI4 SRC4.
      ret37 SA37_RET_GZB. apply EF.evtF_done.
      cbv beta iota zeta. pose proof SRC3 as (_ & _ & _ & _ & HP0 & _). rewrite HP0. cbv beta iota zeta.
      rewrite <- MODEL. cbv beta iota zeta.
      set (d4:=ShadowGzipHandle.store slot (h_n e) g1 d3) in *.
      eapply (B.implMDA_run_bind37 RNG2 _ _ d3 (tt,d4));[intros s0;reflexivity|]. cbv beta. cbn [fst snd].
      destruct (DriverAstrBufferLocalAU.open_slot resv F FB RNG2 d4 s2 m4 c3 sv CTX S4) as (sb4 & w4 & E4).
      pose proof (DriverAstrBufferLocalAU.slot_cells resv _ _ _ _ _ _ _ _ _ _ CTX E4)
        as (MI4 & _ & CS4 & CE4 & RS4 & RE4 & F0 & F1 & F8 & SH0 & SH1).
      apply B.implMDA_prefix37. eapply (BufferErrnoAU.open_errno _ RNG2 FB (shadow_of FB) (SA37_TAB+4*sel) sb4);
        [lia|exact F0|exact F1|exact SH0|exact SH1|exact MI4|exact CS4|exact RS4|].
      intros m5 MU5 WM5 MI5 CS5.
      destruct (DriverAstrBufferLocalAU.store_shadow resv _ _ _ _ _ _ _ _ _ _ _ _ CTX E4 MU5 WM5 MI5 CS5) as (E5 & PR45).
      pose proof (DriverAstrBufferLocalAU.slot_cells resv _ _ _ _ _ _ _ _ _ _ CTX E5) as (_ & _ & _ & CE5 & _).
      eapply (BufferErrnoAU.clear_errno _ RNG2 FB w4); [exact F0|exact F1|exact F8|exact MI5|exact CE5|exact RE4|].
      intros m6 MU6 WM6 MI6 CE6.
      destruct (DriverAstrBufferLocalAU.store_local resv _ _ _ _ _ _ _ _ _ _ _ _ CTX E5 MU6 WM6 MI6 CE6) as (E6 & PR56).
      pose proof SRC4 as (PVP & SLI & HNR & HK & HPE & NTH & PWS).
      destruct (proj1 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) (proj2 E6)) as [ordinary buffer].
      eapply (GzipPrintfErrorCallAU.gzerror_call F FB RNG2 d4 s2 m6 c3 sv slot g1 pv 304);
        [exact OK|exact ESP|exact BK|exact F64|exact LEN|exact DI4|exact (proj1 PVP)|exact SLI|rewrite NTH;reflexivity|exact PWS|reflexivity|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA,SAU_DS_LOC,SAU_DS_FKN;cbn;lia|exact ordinary|].
      intros m7 v7 j11 j12 j13 j14 j15 j16 ER after PR67 keep.
      pose proof (proj2 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) (conj after (keep buffer))) as ES7. ret37 SA37_RET_GZERR.
      assert (E7 : DriverAstrBufferLocalAU.slot F FB RNG2 d4 s2 m7 c3 sv (Z_to_bv 8 4) (wz (gz_err g1))) by exact (conj F64 ES7).
      pose proof (DriverAstrBufferLocalAU.slot_cells resv _ _ _ _ _ _ _ _ _ _ CTX E7) as (MI7 & _ & CS7 & CE7 & _).
      eapply (BufferErrnoAU.format_note _ RNG2 FB (shadow_of FB) (gz_err g1) (Z_to_bv 8 4));
        [exact ER|exact F0|exact F1|exact F8|exact SH0|exact SH1|exact MI7|exact CE7|exact CS7|exact RE4|exact RS4|].
      intros m8 MU8 WM8 MI8 CS8.
      destruct (DriverAstrBufferLocalAU.store_shadow resv _ _ _ _ _ _ _ _ _ _ _ _ CTX E7 MU8 WM8 MI8 CS8) as (E8 & PR78).
      pose proof (DriverAstrBufferLocalAU.close_slot resv _ _ _ _ _ _ _ _ _ CTX E8) as S8.
      assert (PR08 : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m8).
      { eapply B.presFA_trans37;[exact PR03|]. eapply B.presFA_trans37;[exact PR34|]. eapply B.presFA_trans37;[exact PR45|].
        eapply B.presFA_trans37;[exact PR56|]. eapply B.presFA_trans37;[exact PR67|exact PR78]. }
      assert (RR : -2^31<=r<2^31) by lia.
      apply EF.evtF_done. eapply B.implMDA_bindD37.
      { eapply (DriverAstrBufferNoteAU.buffer_note resv F FB RNG2 d d4 s2 m8 sv sel r g1);
          [exact CTX|exists c3;exact S8|exact (conj ROOM (conj GZR (conj MF4 (conj DI4 FILE))))|exact SELR|exact RR|exact ER|exact FRM2]. }
      cbv beta. intros [] d9 s9' RNG9 ms9 PO9. cbn [fst snd] in PO9.
      destruct PO9 as (FK9 & v9 & fc9 & m9 & RT9 & FRM9 & S9 & PR9 & RM9).
      destruct RT9 as (ra9 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR9 & ->).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK9) as FK09. pose proof (B.presFA_trans37 AI _ _ _ _ _ PR08 PR9) as PR09.
      apply (B.implMDA_run37 RNG9 _ (fun dx : DS => ((if r =? 0 then DSL_OK else DSL_LIBERR), dx))); [intros s0;reflexivity|].
      unfold arm_regsSAU. eapply (BufferPathAU.finish _ RNG9 r);[exact RR|]. apply EF.evtF_done.
      eapply (B.post37 librep hp AI F FB RNG RNG9 d d9 s9' m m9 sv _ _ (if r =? 0 then DSL_OK else DSL_LIBERR) 1);
        [exact FK09|exact S9|exact FRM9|destruct (r =? 0);unfold DSL_OK,DSL_LIBERR;lia|exact PR09|exact RM9|lia].
  Qed.
End Buffer.
