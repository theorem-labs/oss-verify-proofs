(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ItemInputPostsAU ItemWalkResultAU ItemWalkFinishAU ItemErrorSegmentAU ItemOutputAU ItemNoteFrameAU DriverAstrDeflateNewSpillAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A45_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU LiteralNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU SAU_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_finish_local SAU_A44_finish_frame SAU_A44_finish_note SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A44_note.
Section Finish44.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Local Notation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Variable gr : mem -> (N -> option ablk3) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Hypothesis LR_GZ53 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_slot.slot_rep53_law librep gr gz_defrep gz_infrep.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis NOTE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LiteralNoteAU.note_site_literal librep hp AI.

  Lemma finish : forall F FB R0 R d0 d s m0 m c sv slot g pv size ni (ov:bool) r fc s10 ms k,
    ctx53 RESV F FB sv -> FB mod 64=0 -> st53c librep hp AI F FB R d s m c sv ->
    gzslot53 d c slot g pv -> room53 d0 k d -> 0<=k<=63 -> frm0 fc -> 0<=size<17 -> 0<=ni<=32768 -> 0<=r<2^64 ->
    fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
    rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
    ret53 F FB (wz (FB+176)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemInputPostsAU.wrote45 (wz r) (wz ni) (wz pv) (wz (Z.b2z ov)) (wz size) s10 (wz (V_A F)) fc m ms ->
    implMDA R (bindD (znote psa_so set_so_psa (SU_A45_note.fw45_line size ni (Z.b2z ov) r (GzStateS.gz_err g)))
        (fun _=>retD (if (r=?0) && (ov || (negb (size=?0) && negb (ni=?0))) then DSL_LIBERR else DSL_OK)) d) s
      (fun res sx Rx msx=> fpk (ac_L F) R0 Rx /\ arm_postSAU librep hp AI F FB 45%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) res sx Rx msx) ms.
  Proof.
    intros F FB R0 R d0 d s m0 m c sv slot g pv size ni ov r fc s10 ms k CTX F64 ST SLOT RM K FC SR NR RR FK PR VM RT.
    pose proof CTX as (OK & SP & BK & NS & RSV). pose proof ST as (FP & MC & _). pose proof RM as (ROOM & GZ & MF & DI).
    assert (OB:d_out_bytes d+239<2^63) by (pose proof ROOM as ((_ & _ & OH) & _);pose proof (ArmKitPA.mf_out_bytesA _ _ _ MF);unfold ARM_OUT_MAX,ARM_NOTES_MAX in OH;lia).
    assert (BF:0<=Z.b2z ov<=1) by (destruct ov;cbn;lia).
    set (z:=if size=?0 then 1 else 0). assert (ZR:0<=z<=1) by (unfold z;destruct (size=?0);lia).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_slot.sa53_err_slot librep gr gz_defrep gz_infrep hp AI LR_GZ53 F FB R d s m c slot g pv MC DI SLOT) as (_ & _ & _ & _ & _ & VALID & _).
    assert (EV:GzqS.gz_errnum g=GzStateS.gz_err g) by (unfold GzqS.gz_errnum;rewrite VALID;reflexivity).
    destruct RT as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    assert (DE:DriverAstrDeflateNewSpillAU.ctx F FB sv) by exact (conj OK (conj SP (conj BK NS))).
    destruct (DriverAstrDeflateNewSpillAU.cell F FB R d s m c sv 80 DE ST ltac:(lia)) as (SP0 & AL8 & MI & WR & R80 & OLD).
    destruct (DriverAstrDeflateNewSpillAU.store F FB R d s m c sv 80 (wz z) DE ST ltac:(lia)) as (STx & PRx & ZC & MU & WM).
    set (mx:=write_to_mem m (wa (ac_s1 F+80)) (le8 (wz z))) in *.
    assert (VMx:rw_cells psegsAUS mx (ac_s1 F+88) [C8 (wz (V_A F))]).
    { eapply rw_cells_transport;[exact VM|exact MU|exact WM|];cbn [disjoint_from cells_size csize];lia. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkResultAU.result _ R (ac_s1 F) (Z.b2z ov) r size);[exact SP0|exact AL8|exact BF|exact RR|exact SR|exact MI|exact WR|exact R80|].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemErrorSegmentAU.error_segment RESV librep hp AI gr gz_defrep gz_infrep LR_GZ53 LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
      F FB R d s mx c sv slot g pv (wz z));[exact CTX|exact F64|exact STx|exact DI|exact SLOT|exact ZC|exact VMx|].
    intros m3 a7' ST3 PR3 ER CELL. rewrite EV in ER |- *. apply ExecF.evtF_done.
    eapply ASpKitTDSAU.implMDA_bindDA.
    { pose proof ST3 as (_ & MC3 & _).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemOutputAU.sa44_noteA librep hp AI NOTE F FB R d s m3 c size ni (Z.b2z ov) r (GzStateS.gz_err g));
        [exact OK|exact SP|exact BK|exact FP|exact MC3|exact SR|exact NR|exact BF|exact RR|exact ER|exact OB|exact FC]. }
    cbv beta. intros [] d4 s4 R4 ms4 PO. cbn [fst snd] in PO. destruct PO as (FK4 & NP).
    set (line:=SU_A45_note.fw45_line size ni (Z.b2z ov) r (GzStateS.gz_err g)) in *.
    assert (LEN:0<=zlength line<=239) by (unfold line;pose proof (SU_A45_note.fw45_line_len size ni (Z.b2z ov) r (GzStateS.gz_err g));lia).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemNoteFrameAU.sa_note_post44 RESV librep hp AI k F FB R d0 d s m3 c sv (wz z) (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+0x3344)) (wz (FB+176))
       (wz ni) (wz pv) (wz (Z.b2z ov)) (wz size) (wz r) (wz (Z.lor (Z.b2z ov) r)) line (tt,d4) s4 R4 ms4
       CTX ST3 RM CELL ltac:(lia) ltac:(apply bv_eq;vm_compute;reflexivity) LEN FK4 NP)
       as (_ & a0 & fc4 & m4 & RT4 & FC4 & CELL4 & S4 & PR4 & RM4).
    destruct RT4 as (ra4 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR4 & ->).
    set (status:=if (r=?0) && (ov || (negb (size=?0) && negb (ni=?0))) then DSL_LIBERR else DSL_OK).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run R4 _ (fun dx:DS=>(status,dx)));[intros;reflexivity|].
    destruct S4 as (c4 & ST4). pose proof ST4 as (FP4 & MC4 & _).
    destruct (DriverAstrDeflateNewSpillAU.bounds F R4 80 OK SP FP4 ltac:(lia)) as (_ & _ & RG4 & _).
    assert (MI4:mem_inv psegsAUS m4).
    { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC4) as (la & lb & er & MO);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto. }
    unfold arm_regsSAU. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFinishAU.finish _ R4 (ac_s1 F) (Z.b2z ov) r z ni);
      [exact SP0|exact AL8|exact BF|exact RR|exact ZR|lia|exact MI4|exact CELL4|exact RG4|].
    intros b0 b1'. apply ExecF.evtF_done.
    assert (STATUS:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFinishAU.res45 r (Z.b2z ov) z ni=status) by
      (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFinishAU.res45,status,z;destruct ov,(size=?0),(r=?0),(ni=?0);reflexivity).
    rewrite STATUS. eapply (post53 librep hp AI F FB R0 R4 d0 d4 s4 m0 m4 sv _ _ status (k+1)).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
    - exists c4;exact ST4.
    - exact FC4.
    - unfold status. destruct ((r=?0) && _);unfold DSL_LIBERR,DSL_OK;lia.
    - eapply ASpPresSAU.presFA_trans;[exact PR|]. eapply ASpPresSAU.presFA_trans;[exact PRx|]. eapply ASpPresSAU.presFA_trans;eassumption.
    - exact RM4.
    - lia.
  Qed.
End Finish44.
