(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflatePending_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma unsigned_lit_dpdS : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. exact Hz.
Qed.

 
Lemma stk_store2_dpdS : forall m m' lo hi A1 cs1 A2 cs2 W,
  stk psegsS m lo hi -> munch W m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' A1 cs1 -> rw_cells psegsS m' A2 cs2 ->
  disjoint_from W lo (A1 - lo) ->
  disjoint_from W (A1 + Z.of_nat (cells_size cs1)) (A2 - (A1 + Z.of_nat (cells_size cs1))) ->
  disjoint_from W (A2 + Z.of_nat (cells_size cs2)) (hi - (A2 + Z.of_nat (cells_size cs2))) ->
  lo <= A1 -> A1 + Z.of_nat (cells_size cs1) <= A2 -> A2 + Z.of_nat (cells_size cs2) <= hi -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi A1 cs1 A2 cs2 W S MU WM R1 R2 D1 D2 D3 L1 L2 L3.
  destruct (stk_split psegsS m lo A1 hi S ltac:(lia)) as [S1 S2].
  destruct (stk_split psegsS m A1 (A1 + Z.of_nat (cells_size cs1)) hi S2 ltac:(lia)) as [_ S3].
  destruct (stk_split psegsS m (A1 + Z.of_nat (cells_size cs1)) A2 hi S3 ltac:(lia)) as [S4 S5].
  destruct (stk_split psegsS m A2 (A2 + Z.of_nat (cells_size cs2)) hi S5 ltac:(lia)) as [_ S6].
  eapply (stk_merge psegsS m' lo A1 hi); [eapply stk_transport_disjoint; [exact S1| exact MU| exact WM| exact D1]| |lia].
  eapply (stk_merge psegsS m' A1 (A1 + Z.of_nat (cells_size cs1)) hi); [apply stk_of_rw_cells; exact R1| |lia].
  eapply (stk_merge psegsS m' (A1 + Z.of_nat (cells_size cs1)) A2 hi);
    [eapply stk_transport_disjoint; [exact S4| exact MU| exact WM| exact D2]| |lia].
  eapply (stk_merge psegsS m' A2 (A2 + Z.of_nat (cells_size cs2)) hi); [apply stk_of_rw_cells; exact R2| |lia].
  eapply stk_transport_disjoint; [exact S6| exact MU| exact WM| exact D3].
Qed.

Section DpdProofS.
  Context {rc : runConstT}.

  

  Lemma presS_munchW_dpdS : forall F st L m m' W (Wn : Z -> Prop),
    RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> munch W m m' -> wmono psegsS m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F - S_DS_FRAME)
                              \/ (ac_sp F - S_DS_FRAME <= fst iv /\ forall a, fst iv <= a < snd iv -> Wn a)) W ->
    presS F Wn m m'.
  Proof.
    intros F st L m m' W Wn HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : (ac_sp F - 336 <= a /\ ~ Wn a) \/ a < ac_lo F -> outside W a).
    { intros H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [[F1 F1']|[F1 F1']]; [lia|].
      destruct H1 as [[H1 H1']|H1]; [| lia]. intros X. apply H1'. apply F1'. lia. }
    unfold pclientS, GLOBALS_TOP, PRELRO_LO, S_DS_FRAME in HC. destruct HC as [HC|[HC|[HC _]]].
    - apply OUT. left. exact HC.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      apply OUT. right. lia.
    - apply OUT. right. lia.
  Qed.

  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_SLOT_DEF : LR_SLOT_DEF_lawS librep srep_def.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis ZD : ZdStmtDP.zd_libDP srep_def trep.

  Theorem deflatePending_siteOS_proof : deflatePending_siteOS_stmt librep hp.
  Proof.
    unfold deflatePending_siteOS_stmt, dpd_postOS.
    intros F sp d st m c frame slot z ds hnv jp jb x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC FRC FSZ FRB TOP S16 SPLE ROOM SLT NTH PCC BCC RA FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold DPD_PEND_OFF_S, DPD_BITS_OFF_S, DPD_DEPTH_S in *. unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *.
     
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    destruct (LR_SLOT_DEF m d (pws c) LA LBL slot z ds LR SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & _).
    destruct (LR_ZSTRM m d (pws c) LA LBL slot (ZO_def z ds) LR SLT HPS ltac:(left; exists z, ds; reflexivity))
      as (p & A & t & INA & ZA1 & ZA2).
    assert (INL : In (p, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as (Q1 & _ & _ & Q4 & _). cbn [blk_addr blk_size fst snd] in Q1, Q4.
    destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pend] bits] eqn:EPD.
    destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    eapply evt_cut.
    { eapply (ZdStmtDP.zd_pending _ _ ZD d (LibBlkMap.bmap (d_blocks d) LBL) HA m FR fc
                x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (ac_lo F) (nthN slot (pws c) 0) (sp + 64) (sp + 228) z ds jp jb);
        [ exact SREP | exact MEMI
        | unfold wz; rewrite unsigned_lit_dpdS by lia; exact STL
        | unfold wz; rewrite unsigned_lit_dpdS by lia; unfold ZdStmtDP.ZD_STACK_P; lia
        | unfold wz; rewrite unsigned_lit_dpdS by lia; exact S16
        | exact RA | exact FRM | exact PCC | exact BCC
        | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia
        | unfold wz; rewrite unsigned_lit_dpdS by lia; lia | unfold wz; rewrite unsigned_lit_dpdS by lia; lia | lia
        | intros a Ha; split; intros X ].
      - unfold LibRepP.fp_strm in X. change (Z.of_N SIZEOF_z_stream) with 112 in X. clear - Ha X ZA1 ZA2 Q4 CE ALO ROOM. lia.
      - destruct X as (b0 & blk0 & Hb0 & Hblk0 & R0).
        assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact Hblk0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & _ & R4 & _). clear - Ha R0 R4 CE ALO ROOM. lia. }
    intros ms' PO. rewrite EPD in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RCR & PR & BR
                    & MU & WM & MI' & ST' & PC' & BC').
    unfold wz in MU, ST'. rewrite unsigned_lit_dpdS in MU, ST' by lia.
    apply evt_done. cbv beta iota.
     
    assert (ST2 : stk psegsS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsS m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
      eapply (stk_store2_dpdS m m' sp (ac_sp F) (sp + 64) _ (sp + 228) _ _ STH MU WM PC' BC'); cbn; repeat split; lia. }
    assert (V2 : VAT psegsS m' (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      rewrite vcells_size. cbn. unfold S_V_OFF in *; try unfold VSIZE; intuition lia. }
    exists t0', t1', t2', a1, a2, a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|]. split; [exact PR|]. split; [exact BR|].
    split.
    { eapply (minvc_step librep hp LR_FRAME LR_VM F d d st m m' _ c c);
        try first [exact AOK| exact MC| exact MU| exact WM| exact MI'| exact ST2| exact V2| exact REL| exact WF| reflexivity
                  | apply Z.le_refl].
      unfold wbelow; repeat constructor; cbn; unfold S_V_OFF in *; lia. }
    split; [exact PC'|]. split; [exact BC'|].
    split.
    { eapply (presS_munchW_dpdS F st (LA ++ LBL) m m' _); [exact HP| exact AOK| exact MU| exact WM|].
      unfold S_DS_FRAME.
      constructor; [cbn; right; split; [lia| intros a Ha; left; lia]|].
      constructor; [cbn; right; split; [lia| intros a Ha; right; lia]|].
      constructor; [cbn; left; lia| constructor]. }
    split; [exact MU|]. split; [exact WM|].
    eapply rw_cells_transport; [exact FRC| exact MU| exact WM| cbn; intuition lia].
  Qed.
End DpdProofS.
