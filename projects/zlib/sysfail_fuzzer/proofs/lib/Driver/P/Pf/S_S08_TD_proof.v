(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzCloseS kill_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import P_dsl_hclear_seg_S P_dsl_hclear_seg_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_fr_td.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S08_TD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Local Ltac unf := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VH_OFF, S_VH_END, S_TD_HEAD, S_TD_OHEAD, S_TD_ISTEP, S_TD_ITAIL,
  S_TD_OTAIL, S_TD2_STEP, S_TD2_TAIL, S_E0 in *.

 
 
 
 
Lemma tr_TD_headS : forall (Q : machine_state -> Prop) (SPF : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 64) (Z_to_bv 64 64) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0)
                           (Z_to_bv 64 (SPF + S_VH_OFF)) x26 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_TD_ISTEP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_TD_HEAD) fc None m (seg_rom psegsS)).
Proof. intros. unf. zstep. zstep. zstep. zstep. assumption. Qed.

 
Lemma tr_TD_oheadS : forall (Q : machine_state -> Prop) (SPF k : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 k) (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0)
                           (Z_to_bv 64 (SPF + S_VH_OFF)) x26 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_TD_ISTEP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_TD_OHEAD) fc None m (seg_rom psegsS)).
Proof. intros. unf. zstep. zstep. zstep. assumption. Qed.

 
 
 


Lemma tr_TD_istepS {rc : runConstT} : forall (Q : machine_state -> Prop) (SPF k i : Z) (v : vmc) (kd p n : Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word),
  ATOP <= SPF -> SPF + S_TR_FRAME <= 2^64 -> SPF mod 16 = 0 -> 1 <= k <= 64 -> 0 <= i < 16 ->
  VAT psegsS m (SPF + S_V_OFF) v -> vmc_wf v -> mem_inv psegsS m -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
   
  (kd <> k -> forall y10 : word,
     evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 k) y10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                              (Z_to_bv 64 (SPF + S_VH_OFF + 24 * i)) x26 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S_TD_ITAIL) fc None m (seg_rom psegsS))) ->
   
  (kd = k -> k <> 3 -> k <> 4 -> k <> 5 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegsS m' (SPF + S_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
     munch [(SPF + S_VH_OFF + 24 * i, SPF + S_VH_OFF + 24 * i + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17
                              (Z_to_bv 64 i) (Z_to_bv 64 (SPF + S_VH_OFF + 24 * i)) x26 x28 x29 x30 x31)
                      FR (Z_to_bv 64 S_TD_ITAIL) fc None m' (seg_rom psegsS))) ->
   
  (forall dst, kd = k -> (k = 3 /\ dst = S_DEFLATE_END \/ k = 4 /\ dst = S_INFLATE_END \/ k = 5 /\ dst = S_GZCLOSE) ->
     forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegsS m' (SPF + S_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
     munch [(SPF + S_VH_OFF + 24 * i, SPF + S_VH_OFF + 24 * i + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (slregs SPF (Z_to_bv 64 S_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17
                              (Z_to_bv 64 i) (Z_to_bv 64 (SPF + S_VH_OFF + 24 * i)) x26 x28 x29 x30 x31)
                      FR (Z_to_bv 64 dst) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i)
                           (Z_to_bv 64 (SPF + S_VH_OFF + 24 * i)) x26 x28 x29 x30 x31)
                   FR (Z_to_bv 64 S_TD_ISTEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP16 KR IR V WF MI NTH KA KB KC.
  pose proof ATOP_lo as AL. unfold S_TR_FRAME, S_V_OFF in *. unf.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
  pose proof V as V0.
  apply (proj1 (VAT_hsplit psegsS m (SPF + 480) v HL)) in V. destruct V as (VLO & VH & VHI).
  destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
  apply (proj1 (hcells_split3 psegsS m (SPF + 480 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
  rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
  replace (SPF + 480 + 192 + 24 * i) with (SPF + 672 + 24 * i) in VE by lia.
  remember (SPF + 672 + 24 * i) as hA eqn:EhA.
   
  zstep. rewrite (sx32_small kd) by lia. zstep.
  destruct (Z.eq_dec kd k) as [EK|NK].
  2:{ br_t Br. clear Br. subst hA. apply (KA NK). }
  br_f Br. clear Br. subst kd.
   
  zstep. zstep. zstep. clear VLO VH1 VE VH2 VHI.
  eapply (P_dsl_hclear_seg_S _ (SPF + 480) i v k p n m FR fc); [exact V0| exact WF| lia| unfold VSIZE; lia| exact MI| lia| exact NTH| | | | |].
  - intros E0. exfalso. lia.
  - intros _ N3 N4 N5 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xd68)))) with (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xd68)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    eapply (KB eq_refl N3 N4 N5); [exact V'| replace (SPF + 672 + 24 * i) with (SPF + 480 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  - intros E3 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. unfold S_HCLR_DEFLATE_END in *.
    eapply (KC S_DEFLATE_END eq_refl (or_introl (conj E3 eq_refl)));
      [exact V'| replace (SPF + 672 + 24 * i) with (SPF + 480 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  - intros E4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. unfold S_HCLR_INFLATE_END in *.
    eapply (KC S_INFLATE_END eq_refl (or_intror (or_introl (conj E4 eq_refl))));
      [exact V'| replace (SPF + 672 + 24 * i) with (SPF + 480 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  - intros E5 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. unfold S_HCLR_GZCLOSE in *.
    eapply (KC S_GZCLOSE eq_refl (or_intror (or_intror (conj E5 eq_refl))));
      [exact V'| replace (SPF + 672 + 24 * i) with (SPF + 480 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
Qed.

 
Lemma td_kit_outsideS : forall (F : actxS) (W : Z -> Prop) a, ExitKitP.exit_kit_cellsP a -> pclientS F W a.
Proof.
  intros F W a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (R & N1 & N2 & N3 & N4).
  right; right. split; [exact R|]. unfold plib_wS. tauto.
Qed.

Lemma td_exit_kitS : forall (F : actxS) (W : Z -> Prop) (m m' : word -> option byte), presS F W m m' ->
  ExitKitP.exit_kitP m -> ExitKitP.exit_kitP m'.
Proof.
  intros F W m m' PR K. apply (ExitKitP.exit_kitP_frame m m' K).
  intros a Ha HC. exact (PR a Ha (td_kit_outsideS F W a HC)).
Qed.

 
Lemma td_ticksS : forall i (d d' : DS), SpinePure.hclear_rel i d d' -> d_alloc_n d' <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof.
  intros i d d' R. pose proof R as R0. eapply SpinePure.hclear_rel_keep in R0. destruct R0 as (T & _ & _).
  first [ exact (proj2 T)
        | (eapply Z.le_trans; [exact (proj2 T)|]; apply Z.add_le_mono_l; apply Z.le_refl) ].
Qed.

 
Lemma td1_tailS : forall k i (d d' : DS) (m' : word -> option byte), SpinePure.td1_rel k i d d' -> ExitKitP.exit_kitP m' ->
  SpinePure.td1_rel k i d d' /\ ExitKitP.exit_kitP m' /\ d_alloc_n d' <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof.
  intros k i d d' m' R K. split; [exact R|]. split; [exact K|].
  unfold SpinePure.td1_rel in R. revert R.
  match goal with |- (if ?b then _ else _) -> _ => destruct b end; intros R.
  - exact (td_ticksS i d d' R).
  - subst d'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S. lia.
Qed.

Section FragsTDS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LR_FRAME   : LR_FRAME_lawS librep.
  Hypothesis LR_CLEAR   : LR_CLEAR_lawS librep.
  Hypothesis LR_KINDS   : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis KILL_S     : KILL_S_stmt zkill_def zkill_inf zkill_gz librep hp.

  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation MINV := (MemInvS librep hp).

  Lemma frag_TD_head_proofS : frag_TD_head_stmtS.
  Proof using.
    unfold frag_TD_head_stmtS. intros. unfold lregsS, KLink.wz.
    eapply (tr_TD_headS _ (ac_sp F) m FR fc). apply evt_done. reflexivity.
  Qed.

  Lemma frag_TD_ohead_proofS : frag_TD_ohead_stmtS.
  Proof using.
    unfold frag_TD_ohead_stmtS. intros. unfold lregsS, KLink.wz.
    eapply (tr_TD_oheadS _ (ac_sp F) k m FR fc). apply evt_done. reflexivity.
  Qed.

   
  Lemma td1_rel_clearS : forall F (d : DS) c i, vm_rel hp (ac_pay F) (ac_cfg F) d c -> vmc_wf c -> 0 <= i < 16 ->
    vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N i) d) (set_h c (hclear_list (mv_h c) (Z.to_nat i))).
  Proof using LR_HP_NONE.
    intros F d c i REL WFC IR.
    unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
    repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
    repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
    all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
    all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply (hs_rel_clear hp LR_HP_NONE); [assumption| lia]).
  Qed.

  Lemma frag_TD1_body_proofS : frag_TD1_body_stmtS zkill_def zkill_inf zkill_gz librep hp.
  Proof using LR_FRAME LR_CLEAR LR_KINDS LR_HP_NONE KILL_S.
    unfold frag_TD1_body_stmtS. intros F K d st m s sv k i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc
      SP MI SPR DC DINV KR IR FRM XK HTR.
    pose proof MI as MI0.
    destruct MI as (c & LA & LBL & V & REL & WF & CH & SC & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                    & SYS & SB & MEMI & ST & AUX & G23).
    pose proof SP as (AOK & _). pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (SPL : ATOP <= ac_sp F) by (unfold ARM_STACK_S, S_DS_FRAME in *; lia).
    assert (SPH : ac_sp F + S_TR_FRAME <= 2^64) by lia.
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    destruct (slot_facts gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d c m (pws c) LA LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    assert (KG : kd = K_GZ <-> exists g, h_p e0 = Some (ZO_gz g)).
    { assert (IN : In e0 (d_h d)).
      { subst e0. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF) as DL. lia. }
      pose proof (proj1 (LR_KINDS m d (pws c) LA LBL LR) e0 IN) as (_ & _ & _ & _ & _ & _ & KGZ & _). rewrite EKD. exact KGZ. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N i) d) (set_h c (hclear_list (mv_h c) (Z.to_nat i))))
      by (apply td1_rel_clearS; assumption).
    pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16.
    assert (PWSC : pws (set_h c (hclear_list (mv_h c) (Z.to_nat i))) = set_nthN (Z.to_N i) (pws c) 0)
      by (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
    assert (ILEN : (N.to_nat (Z.to_N i) < length (mv_h c))%nat) by (rewrite Z_nat_N by lia; lia).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    assert (WBV : wbelow [(ac_sp F + S_V_OFF + VH_OFF + 24 * i, ac_sp F + S_V_OFF + VH_OFF + 24 * i + 24)] (ac_lo F) (ac_sp F + S_V_OFF + 648))
      by (unfold wbelow, S_V_OFF, VH_OFF, ARM_STACK_S, S_DS_FRAME in *; repeat constructor; cbn; lia).
    unfold lregsS, KLink.wz in *.
    unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply implM_prefix'.
    eapply (tr_TD_istepS _ (ac_sp F) k i c kd p n m FR fc); [exact SPL| exact SPH| exact A16| exact KR| exact IR| exact V| exact WFC
                                                           | exact MEMI| exact NTH| | |].
    -  
      intros NK y10. apply evt_done. rewrite (proj2 (Z.eqb_neq _ _) NK). apply implMD_ret. apply evt_done.
      exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presS_refl|]. split; [exact DINV|].
      apply td1_tailS; [| exact XK].
      unfold SpinePure.td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_neq _ _) NK). reflexivity.
    -  
      intros EK N3 N4 N5 m' y11 y12 y13 V' MU WM MI'. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killS.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [o|] eqn:EP; [destruct o|]; try reflexivity; exfalso.
        - apply N3. rewrite <- EK. apply (proj2 KD). eexists; eexists; reflexivity.
        - apply N4. rewrite <- EK. apply (proj2 KI). eexists; eexists; reflexivity.
        - apply N5. rewrite <- EK. apply (proj2 KG). eexists; reflexivity. }
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. unfold S_V_OFF, S_VH_OFF in *. cbn. lia. }
      assert (MINV' : MINV F (hclr (Z.to_N i) d) st m').
      { eapply (minv_reframe_clear librep hp LR_FRAME LR_CLEAR F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact CB| exact LR| exact AEF| exact SO| exact PAY
                    | exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact G23| exact AOK
                    | exact ABO| exact NLP| exact MU| exact WM| exact MI'| exact V'| exact REL'| exact ST'| exact PWSC| exact ILEN| reflexivity].
        all: try (unfold zlength in *; lia).
        replace (ac_sp F + S_VH_OFF + 24 * i) with (ac_sp F + S_V_OFF + VH_OFF + 24 * i) by (unfold S_V_OFF, S_VH_OFF, VH_OFF; lia).
        exact WBV. }
      assert (PR0 : presS F (winSpS F) m m').
      { eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| exact CE| exact MU| exact WM
                                                 | unfold wbelow, S_TR_FRAME, S_VH_OFF, ARM_STACK_S, S_DS_FRAME in *; repeat constructor; cbn; lia]. }
      pose proof (td_exit_kitS F _ m m' PR0 XK) as XK'.
      destruct (h_p e0) as [o|] eqn:EP; [destruct o|]; try discriminate NLP.
      all: apply implMD_ret; apply evt_done.
      all: exists (Z_to_bv 64 S_TD_ITAIL), x5, x6, x7, (Z_to_bv 64 p), y11, y12, y13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [exact MINV'|].
      all: split; [eapply sprivS_frame; [exact SPR| exact MU| exact WM| unfold S_V_OFF, S_VH_OFF in *; cbn; lia
                                         | unfold S_SAVES_OFF, S_TR_FRAME, S_VH_OFF in *; cbn; lia]|].
      all: split; [eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| exact CE| exact MU| exact WM
                                                            | unfold wbelow, S_TR_FRAME, S_VH_OFF, ARM_STACK_S, S_DS_FRAME in *; repeat constructor; cbn; lia]|].
      all: split; [apply SpinePure.dinv_clear_slot; exact DINV|].
      all: apply td1_tailS; [| exact XK'].
      all: unfold SpinePure.td1_rel; subst e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK); unfold SpinePure.hclear_rel; right;
             split; [rewrite <- EKD; lia| left; constructor; [reflexivity| apply incl_refl]].
    -  
      intros dst EK HDST m' y11 y12 y13 V' MU WM MI'. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killS.
      assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. unfold S_V_OFF, S_VH_OFF in *. cbn. lia. }
      assert (MK : MemInvSKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH).
        eapply (minvK_reframe librep hp LR_FRAME F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact CB| exact LR| exact AEF| exact SO| exact PAY
                    | exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact G23| exact AOK
                    | exact ABO| exact MU| exact WM| exact MI'| exact V'| exact REL'| exact ST'| exact PWSC| exact ILEN| reflexivity].
        all: try (unfold zlength in *; lia).
        replace (ac_sp F + S_VH_OFF + 24 * i) with (ac_sp F + S_V_OFF + VH_OFF + 24 * i) by (unfold S_V_OFF, S_VH_OFF, VH_OFF; lia).
        exact WBV. }
      assert (SPR' : sprivS F s sv m').
      { eapply sprivS_frame; [exact SPR| exact MU| exact WM| unfold S_V_OFF, S_VH_OFF in *; cbn; lia
                             | unfold S_SAVES_OFF, S_TR_FRAME, S_VH_OFF in *; cbn; lia]. }
      assert (PR1 : presS F (winSpS F) m m').
      { eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| exact CE| exact MU| exact WM
                                                 | unfold wbelow, S_TR_FRAME, S_VH_OFF, ARM_STACK_S, S_DS_FRAME in *; repeat constructor; cbn; lia]. }
      pose proof (td_exit_kitS F _ m m' PR1 XK) as XK'.
      assert (USP : bv_unsigned (Z_to_bv 64 (ac_sp F)) = ac_sp F) by (apply unsigned_lit; unfold S_TR_FRAME in SPH; lia).
      assert (URA : bv_unsigned (Z_to_bv 64 S_TD_ITAIL) mod 2 = 0) by (unfold S_TD_ITAIL; rewrite unsigned_lit by lia; reflexivity).
      pose proof (KILL_S F d (Z.to_N i) p) as KS. unfold kill_stmtS in KS. fold e0 in KS.
      destruct HDST as [[E3 ->]|[[E4 ->]|[E5 ->]]].
      + destruct (proj1 KD ltac:(unfold K_DEF; lia)) as (z & ds & EP). rewrite EP in KS |- *. unfold kill_stmtPS in KS.
        unfold slregs. eapply implMD_mono.
        { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite USP; unfold ARM_STACK_S, KILL_STACK_S, S_DS_FRAME in *; lia
                         | rewrite USP; exact A16| reflexivity| reflexivity| exact URA| reflexivity| exact FRM| exact (proj2 (proj2 XK'))| exact HTR]. }
        cbv beta. intros [[] d'] st' ms' PO. unfold kill_postPS in PO. cbn [snd] in PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2
                        & ABV & DINV' & KF & WV2).
        rewrite (ret_pc_even S_TD_ITAIL) by (unfold S_TD_ITAIL; lia).
        exists (Z_to_bv 64 S_TD_ITAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
        split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
        split. { eapply (sprivS_presS F _ s sv m' m'' SPR' PR2); [| lia| lia].
                 intros a Ha. right. unfold winTRS. rewrite USP in Ha. exact Ha. }
        split. { eapply presS_trans; [exact PR1|]. eapply presS_mono; [| exact PR2].
                 intros a Ha. right. unfold winTRS. rewrite USP in Ha. exact Ha. }
        split; [exact DINV'|].
        apply td1_tailS; [| exact (td_exit_kitS F _ m' m'' PR2 XK')].
        unfold SpinePure.td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK). unfold SpinePure.hclear_rel. right.
        split; [rewrite <- EKD; lia| left; exact KF].
      + destruct (proj1 KI ltac:(unfold K_INF; lia)) as (z & st0 & EP). rewrite EP in KS |- *. unfold kill_stmtPS in KS.
        unfold slregs. eapply implMD_mono.
        { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite USP; unfold ARM_STACK_S, KILL_STACK_S, S_DS_FRAME in *; lia
                         | rewrite USP; exact A16| reflexivity| reflexivity| exact URA| reflexivity| exact FRM| exact (proj2 (proj2 XK'))| exact HTR]. }
        cbv beta. intros [[] d'] st' ms' PO. unfold kill_postPS in PO. cbn [snd] in PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2
                        & ABV & DINV' & KF & WV2).
        rewrite (ret_pc_even S_TD_ITAIL) by (unfold S_TD_ITAIL; lia).
        exists (Z_to_bv 64 S_TD_ITAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
        split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
        split. { eapply (sprivS_presS F _ s sv m' m'' SPR' PR2); [| lia| lia].
                 intros a Ha. right. unfold winTRS. rewrite USP in Ha. exact Ha. }
        split. { eapply presS_trans; [exact PR1|]. eapply presS_mono; [| exact PR2].
                 intros a Ha. right. unfold winTRS. rewrite USP in Ha. exact Ha. }
        split; [exact DINV'|].
        apply td1_tailS; [| exact (td_exit_kitS F _ m' m'' PR2 XK')].
        unfold SpinePure.td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK). unfold SpinePure.hclear_rel. right.
        split; [rewrite <- EKD; lia| left; exact KF].
      + destruct (proj1 KG ltac:(unfold K_GZ; lia)) as (g & EP). rewrite EP in KS |- *. unfold kill_stmtPS in KS.
        unfold slregs. eapply implMD_mono.
        { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite USP; unfold ARM_STACK_S, GZCLOSE_STACK_S, S_DS_FRAME in *; lia
                         | rewrite USP; exact A16| reflexivity| reflexivity| exact URA| reflexivity| exact FRM| exact (proj2 (proj2 XK'))| exact HTR]. }
        cbv beta. intros [[] d'] st' ms' PO. unfold kill_postPS in PO. cbn [snd] in PO.
        destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2
                        & ABV & DINV' & KF & WV2).
        rewrite (ret_pc_even S_TD_ITAIL) by (unfold S_TD_ITAIL; lia).
        exists (Z_to_bv 64 S_TD_ITAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
        split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
        split. { eapply (sprivS_presS F _ s sv m' m'' SPR' PR2); [| lia| lia].
                 intros a Ha. right. unfold winTRS. rewrite USP in Ha. exact Ha. }
        split. { eapply presS_trans; [exact PR1|]. eapply presS_mono; [| exact PR2].
                 intros a Ha. right. unfold winTRS. rewrite USP in Ha. exact Ha. }
        split; [exact DINV'|].
        apply td1_tailS; [| exact (td_exit_kitS F _ m' m'' PR2 XK')].
        unfold SpinePure.td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK). unfold SpinePure.hclear_rel. right.
        split; [rewrite <- EKD; lia| right; exact KF].
  Qed.
End FragsTDS.
