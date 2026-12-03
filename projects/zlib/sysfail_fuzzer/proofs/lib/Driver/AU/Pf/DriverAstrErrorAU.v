(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU DriverAstrHandleAU GzipNoteAU DriverAstrFinishAU ErrorWalkAU DriverAstrSlotAU GzErrorCallAU DriverAstrErrorMessageAU MessageHeapAU MessageStringAU DriverAstrSlotNoteAU DriverAstrSlotStringAU DriverAstrSlotReportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A57_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module B := BufferContractAU.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module W := ErrorWalkAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Local Ltac ret_to n := replace (ret_pc (wz n)) with (wz n) by (apply bv_eq;vm_compute;reflexivity).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Lemma error_format : DriverAstrSlotNoteAU.format_ok W.fmt_addr SU_A57_note.ZF_gz_error57.
Proof. vm_compute;reflexivity. Qed.
Definition what : list Z := [32;32;109;115;103].
Lemma error_tag : LiteralDataAU.literal_check W.tag_addr what=true.
Proof. vm_compute;reflexivity. Qed.
Section Error.
 Context {rc:runConstT}.
 Lemma finish F FB R R' d d' s m m' c sv r k w
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) FR fc :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 -> length sv=13%nat ->
   LK.slot_okA 832 4 (832/8) 1 -> DriverAstrSlotAU.at_slot F FB R' d' s c sv 832 m' (Z_to_bv 8 4) w ->
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' ->
   frm0 fc -> 0<=r<=2 -> mfSA k d d' -> 0<=k<=64 ->
   EF.evtF psegsAUS R' (fun ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ arm_postSAU librep hp AI F FB 57%N d m sv (wz (ac_gp F)) (wz RATP_A) (r,d') s R' ms')
    (MS (arm_regsSAU F FB (wz r) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz W.pc_close) fc None m' (seg_rom psegsAUS)).
 Proof.
   intros OK ESP BK F64 LEN SLOT E FK PR FC RRC MF KK.
   destruct (DriverAstrSlotAU.cells F FB R' d' s c sv 832 SLOT _ _ _ E) as (MI & SH & _ & SR & _).
   destruct (LK.arm_slot_numA FB BK) as (FB0 & FB1 & SH0 & SH1).
   unfold arm_regsSAU. eapply (W.close_errno _ R' (shadow_of FB));[lia|lia|exact MI|exact SH|exact SR|].
   intros mm MU WM MI' CS. replace (shadow_of FB+105) with (shadow_of FB+104+1) in MU by lia.
   destruct (DriverAstrSlotAU.shadow F FB R' d' s c sv 832 OK ESP BK F64 LEN SLOT _ _ _ _ _ E MU WM MI' CS) as (EE & PR').
   destruct (DriverAstrSlotAU.close_slot F FB R' d' s c sv 832 SLOT _ _ eq_refl EE) as (_ & MC & DF & DK).
   apply EF.evtF_done. eapply (DriverAstrFinishAU.post 57%N F FB R R' d d' s m mm sv k _ _ r);
       [exact FK|exact FC|exact RRC|exists c;exact MC|exact DF|exact DK|eapply B.presFA_trans37;[exact PR|exact PR']|exact MF|exact KK].
 Qed.
 Variable resv : list (Z*Z).
 Theorem error_operation : DriverAstrOperationsAU.operation resv 57%N.
 Proof.
    unfold DriverAstrOperationsAU.operation. apply arm_stmtSAUx_of. unfold arm_stmtSAU.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
      OK ESP BK FP MI LEN DF DK DI ROOM NB RSV -> -> FC CAP GZR.
    pose proof (CAP ltac:(lia)) as FILE.
    eapply (B.implMDA_ext37 RNG _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 57%N d));[intros s0;apply GzipModel.capped_step;[lia|exact FILE]|].
    assert (MODEL : ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 57%N = @ArmsGzqS.op_gz_error PStateA aptrA psa_so set_so_psa) by reflexivity.
    rewrite MODEL,W.entry_address. unfold ArmsGzqS.op_gz_error.
    destruct MI as (c & MC). pose proof ROOM as ((PC & AC & OB) & PL).
    pose proof (FrameAlignment.AU.arm_frame_aligned librep hp F FB RNG d s m c MC) as F64.
    apply B.implMDA_prefix37. unfold arm_regsSAU. eapply W.entry;[reflexivity|]. apply EF.evtF_done.
    eapply B.implMDA_bindD37.
    { apply DriverAstrHandleAU.query. eapply (DriverAstrHandleAU.get F FB RNG d s m c sv W.pc_hget);
        [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC|exists lo,mid;exact DF|exact DK|exact DI|exact PC|exact PL|exact FC]. }
    cbv beta. intros h d2 s2 RNG2 ms2 (w & HRES & POST). cbn [fst snd] in HRES,POST. subst h.
    unfold DriverAstrHandleAU.post in POST. cbn [fst snd] in POST. cbv zeta in POST.
    destruct POST as (FK2 & -> & D2 & pv & fc2 & m2 & RT2 & FC2 & FP2 & MC2 & DF2 & DK2 & PR2 & MF2 & DI2 & PVR & SRC).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    set (c2:=set_pc c (if d_pc d <? d_fe d then d_pc d+1 else d_pc d)) in *.

    assert (SL: LK.slot_okA 832 4 (832/8) 1) by (change (LK.slot_okA 832 4 104 1);unfold LK.slot_okA,SAU_DS_LOC,SAU_DS_FKN;lia).
    destruct (LK.arm_slot_numA FB BK) as (FB0 & FB1 & SH0 & SH1).
    assert (IMG0:0<=AddrAUS.img_hi) by (vm_compute;congruence).
    assert (FB8:FB mod 8=0) by (clear - F64;Z.div_mod_to_equations;lia).
    destruct (DriverAstrSlotAU.open_slot F FB RNG2 d2 s c2 sv 832 SL m2 FP2 MC2 DF2 DK2) as (sb & old & E2).
    destruct (DriverAstrSlotAU.cells F FB RNG2 d2 s c2 sv 832 SL _ _ _ E2) as (MI2 & SH2 & _ & RS2 & RE2).
    apply B.implMDA_prefix37. unfold arm_regsSAU.
    eapply (W.open_errno _ RNG2 (shadow_of FB) sb);[lia|lia|exact MI2|exact SH2|exact RS2|].
    intros m3 MU3 WM3 MI3 SH3. replace (shadow_of FB+105) with (shadow_of FB+104+1) in MU3 by lia.
    destruct (DriverAstrSlotAU.shadow F FB RNG2 d2 s c2 sv 832 OK ESP BK F64 LEN SL _ _ _ _ _ E2 MU3 WM3 MI3 SH3) as (E3 & PR3).
    pose proof (DriverAstrSlotAU.cells F FB RNG2 d2 s c2 sv 832 SL _ _ _ E3) as (_ & _ & CE3 & _).
    eapply (W.clear_errno _ RNG2 FB old);[lia|lia|exact FB8|exact MI3|exact CE3|exact RE2|].
    intros m4 MU4 WM4 MI4 CE4. replace (FB+836) with (FB+832+4) in MU4 by lia.
    destruct (DriverAstrSlotAU.store_preserves_frame F FB RNG2 d2 s c2 sv 832 OK ESP BK F64 LEN SL _ _ _ _ _ E3 MU4 WM4 MI4 CE4) as (E4 & PR4).
    assert (PR04:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m4).
    { eapply B.presFA_trans37;[exact PR2|]. eapply B.presFA_trans37;eassumption. }
    eapply (W.branch _ RNG2 pv);[exact PVR| |].
    - intros PZ. destruct w as [[i e]|];[destruct SRC as (g & (PVP & _));exfalso;lia|].
      apply EF.evtF_done. cbv beta iota zeta delta [DriverAstrHandleAU.query_payload].
      apply (B.implMDA_run37 RNG2 _ (fun dx:DS=>(DSL_SKIP,dx)));[intros;reflexivity|].
      eapply (finish F FB RNG RNG2 d d2 s m m4 c2 sv DSL_SKIP 0);first [eassumption|unfold DSL_SKIP;lia].
    - intros NZ. destruct w as [[i e]|];[|exfalso;exact (NZ SRC)]. destruct SRC as (g & SRC).
      pose proof SRC as (PVP & IS & HN & HK & HP0 & NTH & PWS).
      assert (HP2:h_p (nthN i (d_h d2) h_empty)=Some (ZO_gz g)) by (rewrite NTH;exact HP0).
      pose proof (GzErrorCallAU.handle_cells F FB RNG2 d2 s m2 c2 i g pv BK (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC2)) DI2 (proj1 PVP) IS HP2 PWS) as (_ & _ & _ & _ & _ & GV & _).
      eapply (DriverAstrErrorMessageAU.gzerror_value_call F FB RNG2 d2 s m4 c2 sv i g pv 832);
        [exact OK|exact ESP|exact BK|exact F64|exact LEN|exact DI2|exact (proj1 PVP)|exact IS|exact HP2|exact PWS|reflexivity|exact SL|exact E4|].
      intros m5 av j11 j12 j13 j14 j15 j16 (msg & CM & MR & ->) ER E5 PR5 _. ret_to W.pc_err.
      set (a:=GzqLeaf.gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 pv (GzStateS.gz_mode g) (GzStateS.gz_err g) msg) in *.
      pose proof E5 as (FP5 & MC5 & _).
      destruct (MessageHeapAU.view F FB RNG2 d2 s m5 c2 i g pv msg ESP OK FP5 (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC5)) DI2 (proj1 PVP) IS HP2 PWS CM MR) as (_ & AP).
      pose proof (DriverAstrSlotAU.cells F FB RNG2 d2 s c2 sv 832 SL _ _ _ E5) as (_ & _ & CE5 & _ & RE5).
      eapply (W.format_note _ RNG2 FB (V_A F) (GzStateS.gz_err g));[reflexivity|lia|lia|exact FB8|exact ER|exact CE5|exact RE5|].
      apply EF.evtF_done. cbv beta iota zeta delta [DriverAstrHandleAU.query_payload]. rewrite HP0. cbv beta iota zeta. unfold GzqS.gz_errnum. rewrite GV.
      eapply B.implMDA_bindD37.
      { eapply (DriverAstrSlotNoteAU.note F FB RNG2 d2 s m5 c2 sv 832 (Z_to_bv 8 4) (wz (GzStateS.gz_err g)) W.pc_note W.fmt_addr
          SU_A57_note.ZF_gz_error57 (SU_A57_note.ge57_line (GzStateS.gz_err g)) [PA_i (GzStateS.gz_err g)]);
        [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|reflexivity|exact SL|exact E5|exact DI2
        |destruct MF2;lia|destruct MF2;unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;lia|exact FC2|exact error_format
        |cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.args_staticA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.arg_staticA];split;[split;[exact ER|rewrite Z_to_bv_unsigned;apply SU_A57_note.mod64_mod32_57n]|exact I]|apply SU_A57_note.ge57_renders;exact ER|apply SU_A57_note.ge57_fp_calls
        |apply SU_A57_note.ge57_line_len|apply SU_A57_note.ge57_line_bytes]. }
      cbv beta. intros [] d6 s6' R6 ms6 P6.
      destruct P6 as (FK6 & v6 & fc6 & m6 & c6 & RT6 & FC6 & E6 & ED6 & EC6 & PR6 & MU6 & WM6 & MF6 & DI6).
      cbn [fst snd] in E6,ED6,EC6,MF6,DI6.
      destruct RT6 as (ra6 & t06 & t16 & t26 & b16 & b26 & b36 & b46 & b56 & b66 & b76 & t36 & t46 & t56 & t66 & FR6 & ->).
      assert (HH:d_h d6=d_h d2).
      { rewrite ED6. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA;cbv zeta. repeat match goal with |- context[if ?b then _ else _]=>destruct b end;reflexivity. }
      assert (HP6:h_p (nthN i (d_h d6) h_empty)=Some (ZO_gz g)) by (rewrite HH;exact HP2).
      assert (PW6:nthN i (pws c6) 0=pv) by (rewrite EC6;exact PWS).
      assert (CM6:rw_cells psegsAUS m6 (pv+128) [C8 (wz msg)]) by (eapply rw_cells_transport;[exact CM|exact MU6|exact WM6|exact AP]).
      pose proof E6 as (FP6 & MC6 & _). destruct (MessageHeapAU.view F FB R6 d6 s6' m6 c6 i g pv msg ESP OK FP6 (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC6)) DI6 (proj1 PVP) IS HP6 PW6 CM6 MR) as ((str & MODELSTR & DATA) & _).
      fold a in DATA. pose proof DATA as (A0 & _ & tail & _ & _ & AT & _). pose proof (@ATOP_hi rc) as AH.
      assert (AR:0<a<2^64) by (unfold zlength in AT;unfold ATOP_MAX in AH;lia).
      rewrite MODELSTR. cbv iota. pose proof (DriverAstrSlotAU.cells F FB R6 d6 s6' c6 sv 832 SL _ _ _ E6) as (_ & _ & CE6 & _ & RE6).
      apply B.implMDA_prefix37. unfold arm_regsSAU. eapply (W.strlen _ R6 FB (GzStateS.gz_err g) a);[exact AR|lia|lia|exact FB8|exact ER|exact CE6|exact RE6|].
      eapply (DriverAstrSlotStringAU.call F FB R6 d6 s6' m6 c6 sv 832 (Z_to_bv 8 4) (wz (GzStateS.gz_err g)) a str W.pc_strlen);
        [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|reflexivity|exact SL|exact E6|exact DATA|].
      intros m7 k0 k1 k2 l1 l2 l3 l4 l5 l6 l7 k3 k4 k5 k6 E7 PR7 MU7 WM7.
      assert (CM7:rw_cells psegsAUS m7 (pv+128) [C8 (wz msg)]).
      { eapply rw_cells_transport;[exact CM6|exact MU7|exact WM7|]. pose proof OK as (A32 & LO & DEP & AB & HI & _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA in AP. cbn [disjoint_from arm_ctxA push_fkA ac_lo] in AP.
        destruct AP as (ST & SH & _). cbn [cells_size csize disjoint_from]. unfold SAU_DS_FRAME,ARM_STACK_A in *. rewrite !shadow_of_div in *.
        repeat split;try exact I;Z.div_mod_to_equations;lia. }
      pose proof E7 as (FP7 & MC7 & _). destruct (MessageHeapAU.view F FB R6 d6 s6' m7 c6 i g pv msg ESP OK FP7 (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC7)) DI6 (proj1 PVP) IS HP6 PW6 CM7 MR) as ((str' & EQ & DATA7) & _).
      rewrite MODELSTR in EQ. injection EQ as <-. fold a in DATA7.
      unfold arm_regsSAU. eapply (W.report _ R6 (V_A F));[reflexivity|]. apply EF.evtF_done.
      eapply B.implMDA_bindD37.
      { eapply (DriverAstrSlotReportAU.report F FB R6 d6 s6' m7 c6 sv 832 (Z_to_bv 8 4) (wz (GzStateS.gz_err g))
         W.pc_report W.tag_addr a (GzStateS.gz_err g) what str);
        [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|reflexivity|exact SL|exact E7|exact DI6
        |destruct MF2,MF6;lia|destruct MF2,MF6;unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;lia|exact error_tag|cbn;lia|exact ER|exact FC6|exact DATA7]. }
      cbv beta. intros [] d8 s8' R8 ms8 P8.
      destruct P8 as (FK8 & v8 & fc8 & m8 & c8 & RT8 & FC8 & E8 & _ & _ & PR8 & _ & _ & MF8 & _).
      destruct RT8 as (ra8 & t08 & t18 & t28 & b18 & b28 & b38 & b48 & b58 & b68 & b78 & t38 & t48 & t58 & t68 & FR8 & ->).
      apply (B.implMDA_run37 R8 _ (fun dx:DS=>(DSL_OK,dx)));[intros;reflexivity|].
      unfold arm_regsSAU. eapply W.success. eapply (finish F FB RNG R8 d d8 s8' m m8 c8 sv DSL_OK 2);
       [exact OK|exact ESP|exact BK|exact F64|exact LEN|exact SL|exact E8|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact FK2|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption]
       |eapply B.presFA_trans37;[exact PR04|];eapply B.presFA_trans37;[exact PR5|];eapply B.presFA_trans37;[exact PR6|];eapply B.presFA_trans37;eassumption
       |exact FC8|unfold DSL_OK;lia|eapply (ArmKitPA.mf_transA 1 1);[eapply (ArmKitPA.mf_transA 0 1);[exact MF2|exact MF6|lia|lia]|exact MF8|lia|lia]|lia].
 Qed.
End Error.
