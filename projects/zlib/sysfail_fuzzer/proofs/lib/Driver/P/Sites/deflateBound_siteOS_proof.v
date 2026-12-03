(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflateBound_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma unsigned_lit_dbdS : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. exact Hz.
Qed.

Section DbdProofS.
  Context {rc : runConstT}.

   
  Lemma presS_none_dbdS : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> munch W m m' -> wmono psegsS m m' ->
    Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F - S_DS_FRAME) W ->
    presS F (fun _ => False) m m'.
  Proof.
    intros F st L m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : ac_sp F - 336 <= a \/ a < ac_lo F -> outside W a).
    { intros H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. lia. }
    unfold pclientS, GLOBALS_TOP, PRELRO_LO, S_DS_FRAME in HC. destruct HC as [HC|[HC|[HC _]]].
    - apply OUT. left. tauto.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      apply OUT. right. lia.
    - apply OUT. right. lia.
  Qed.

  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_SLOT_DEFHDR : LR_SLOT_DEFHDR_lawS librep srep_def trep tfp.
  Hypothesis ZD : ZdStmtDP.zd_libDP srep_def trep.

  Theorem deflateBound_siteOS_proof : deflateBound_siteOS_stmt librep hp.
  Proof.
    unfold deflateBound_siteOS_stmt, dbd_postOS.
    intros F sp d st m c frame slot z ds hnv slen x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC FRC FRB S16 SPLE ROOM SLT NTH NUL SLR RA FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold DBD_DEPTH_S in *. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *.
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    destruct (LR_SLOT_DEFHDR m d (pws c) LA LBL slot z ds LR SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & TREP & _).
    destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    eapply evt_cut.
    { eapply (ZdStmtDP.zd_bound _ _ ZD d (LibBlkMap.bmap (d_blocks d) LBL) HA LA (d_t d) m FR fc
                x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) (nthN slot (pws c) 0) slen z ds);
        [ exact SREP | exact TREP | exact NUL | exact MEMI
        | unfold wz; rewrite unsigned_lit_dbdS by lia; exact STL
        | unfold wz; rewrite unsigned_lit_dbdS by lia; unfold ZdStmtDP.ZD_STACK_P; lia
        | unfold wz; rewrite unsigned_lit_dbdS by lia; exact S16
        | exact RA | exact FRM | exact SLR ]. }
    intros ms' PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & BNDR
                    & MU & WM & MI' & ST').
    unfold wz in MU, ST'. rewrite unsigned_lit_dbdS in MU, ST' by lia.
    apply evt_done.
    assert (ST2 : stk psegsS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsS m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
      eapply (stk_transport_disjoint psegsS _ m m'); [exact STH| exact MU| exact WM| cbn; intuition lia]. }
    assert (V2 : VAT psegsS m' (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      rewrite vcells_size. cbn. unfold S_V_OFF in *; try unfold VSIZE; intuition lia. }
    exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact BNDR|].
    split.
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d st m m' _ c c);
        try first [exact AOK| exact MC| exact MU| exact WM| exact MI'| exact ST2| exact V2| exact REL| exact WF| reflexivity
                  | apply Z.le_refl].
      unfold wbelow; repeat constructor; cbn; unfold S_V_OFF in *; lia. }
    split.
    { eapply (presS_none_dbdS F st (LA ++ LBL) m m' _); [exact HP| exact AOK| exact MU| exact WM|].
      unfold S_DS_FRAME. constructor; [cbn; lia| constructor]. }
    eapply rw_cells_transport; [exact FRC| exact MU| exact WM| cbn; intuition lia].
  Qed.
End DbdProofS.
