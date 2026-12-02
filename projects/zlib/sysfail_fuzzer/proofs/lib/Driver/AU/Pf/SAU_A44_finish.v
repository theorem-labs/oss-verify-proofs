(* SPDX-License-Identifier: MIT *)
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
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable gr : mem -> (N -> option ablk3) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Hypothesis LR_GZ53 : SAU_A53_slot.slot_rep53_law librep gr gz_defrep gz_infrep.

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

  Hypothesis NOTE : LiteralNoteAU.note_site_literal librep hp AI.

  Lemma sa44_finish : forall F FB R0 R d0 d s m0 m c sv slot g pv n (sent : bool) r fc s9 s10 s11 ms k,
    ctx53 RESV F FB sv -> FB mod 64 = 0 -> st53c librep hp AI F FB R d s m c sv ->
    gzslot53 d c slot g pv -> room53 d0 k d -> 0 <= k <= 63 -> frm0 fc ->
    0 <= n <= 2^15 -> -2^31 <= r < 2^31 -> fpk (ac_L F) R0 R ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
    ret53 F FB (wz (FB+192)) SA44_RET_GZW (wz r) (wz n) (wz pv) (wz (Z.b2z sent)) s9 s10 s11 fc m ms ->
    implMDA R (bindD (znote psa_so set_so_psa (SU_A44_note.gw44_line n (Z.b2z sent) r (GzStateS.gz_err g)))
      (fun _ => retD (if (r =? 0) && (sent || negb (n =? 0)) then DSL_LIBERR else DSL_OK)) d) s
      (fun res s' R' ms' => fpk (ac_L F) R0 R' /\
       arm_postSAU librep hp AI F FB 44%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) res s' R' ms') ms.
  Proof.
    intros F FB R0 R d0 d s m0 m c sv slot g pv n sent r fc s9 s10 s11 ms k
      CTX F64 ST SLOT RM K FC NR RR FK PR RT.
    pose proof CTX as (OK & SP & BK & _). pose proof ST as (FP & MC & _).
    pose proof RM as (ROOM & GZ & MF & DI).
    assert (OB : d_out_bytes d + 239 < 2^63).
    { pose proof ROOM as ((_ & _ & OB0) & _). pose proof (ArmKitPA.mf_out_bytesA _ _ _ MF).
      unfold ARM_OUT_MAX, ARM_NOTES_MAX in OB0. lia. }
    assert (BF : 0 <= Z.b2z sent <= 1) by (destruct sent; cbn; lia).
    destruct (SAU_A53_slot.sa53_err_slot librep gr gz_defrep gz_infrep hp AI LR_GZ53 F FB R d s m c slot g pv MC DI SLOT)
      as (_ & _ & _ & _ & _ & VALID & _).
    assert (EV : GzqS.gz_errnum g = GzStateS.gz_err g) by (unfold GzqS.gz_errnum; rewrite VALID; reflexivity).
    destruct RT as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    apply A_zallocA.implMDA_prefix. unfold arm_regsSAU.
    eapply (sa44_error_segment RESV librep hp AI gr gz_defrep gz_infrep LR_GZ53 LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
      F FB R d s m c sv slot g pv); [exact CTX|exact F64|exact ST|exact DI|exact SLOT|].
    intros m3 a6' ST3 PR3 ER. rewrite EV in ER |- *. apply ExecF.evtF_done.
    eapply ASpKitTDSAU.implMDA_bindDA.
    { pose proof ST3 as (_ & MC3 & _).
      eapply (sa44_noteA librep hp AI NOTE F FB R d s m3 c n (Z.b2z sent) r (GzStateS.gz_err g));
        [exact OK|exact SP|exact BK|exact FP|exact MC3|exact NR|exact BF|exact RR|exact ER|exact OB|exact FC]. }
    cbv beta. intros [] d4 s4 R4 ms4 PO. cbn [fst snd] in PO. destruct PO as (FK4 & NP).
    set (line := SU_A44_note.gw44_line n (Z.b2z sent) r (GzStateS.gz_err g)).
    assert (LEN : 0 <= zlength line <= 239) by (unfold line; pose proof (SU_A44_note.gw44_line_len n (Z.b2z sent) r (GzStateS.gz_err g)); lia).
    destruct (sa_note_post44 RESV librep hp AI k F FB R d0 d s m3 c sv SA44_RET_NOTE (wz (FB+192))
      (wz n) (wz pv) (wz (Z.b2z sent)) (wz r) s10 s11 line (tt,d4) s4 R4 ms4
      CTX ST3 RM ltac:(lia) ltac:(apply bv_eq; vm_compute; reflexivity) LEN FK4 NP)
      as (_ & a0 & fc4 & m4 & RT4 & FC4 & S4 & PR4 & RM4).
    destruct RT4 as (ra4 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR4 & ->).
    set (status := if (r =? 0) && (sent || negb (n =? 0)) then DSL_LIBERR else DSL_OK).
    apply (A_hsiteSA.implMDA_run R4 _ (fun dx : DS => (status, dx))); [intros; reflexivity|].
    unfold arm_regsSAU. eapply (sa44_tail _ R4 r (Z.b2z sent) n m4 FR4 fc4); [exact RR|exact BF|exact NR|].
    intros a0'. apply ExecF.evtF_done.
    assert (STATUS : Z.b2z ((r =? 0) && (negb (Z.b2z sent =? 0) || negb (n =? 0))) = status).
    { unfold status. destruct sent, (r =? 0), (n =? 0); reflexivity. }
    rewrite STATUS. eapply (post53 librep hp AI F FB R0 R4 d0 d4 s4 m0 m4 sv _ _ status (k+1)).
    - eapply AFpZone.fpk_trans; eassumption.
    - exact S4.
    - exact FC4.
    - unfold status. destruct ((r =? 0) && (sent || negb (n =? 0))); unfold DSL_LIBERR, DSL_OK; lia.
    - eapply ASpPresSAU.presFA_trans; [exact PR|]. eapply ASpPresSAU.presFA_trans; eassumption.
    - exact RM4.
    - lia.
  Qed.
End Finish44.
