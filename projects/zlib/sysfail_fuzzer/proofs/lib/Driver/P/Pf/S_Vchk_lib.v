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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_vop_lib.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_tr_V.        
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_V_stmts.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

 
 
 
Lemma dconstS_vnote_d : forall K b l (d : DS), dconstS K d -> dconstS K (PA_model.vnote_d b l d).
Proof. intros K b l d H. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (_ <? _)]; unfold dconstS in *; dvcbn; exact H. Qed.
Lemma vnote_d_n_failS : forall b l (d : DS), d_n_fail (PA_model.vnote_d b l d) = d_n_fail d.
Proof. intros b l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (_ <? _)]; dvcbn; reflexivity. Qed.

 
 
 
 
Lemma implMD_bind_eval : forall {A B} (m0 : MDP A) (k : A -> MDP B) (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegsS (k a d') st Q ms -> implM psegsS (bindD m0 k d) st Q ms.
Proof. intros A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

 
Lemma bindD_eval : forall {A B} (m0 : MDP A) (f : A -> MDP B) (d : DS) s (x : A * DS),
  m0 d s = Monad.mret x s -> bindD m0 f d s = f (fst x) (snd x) s.
Proof. intros A B m0 f d s x E. unfold bindD, Monad.mbind. cbv beta. rewrite E. reflexivity. Qed.

Section VchkLibS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation MINV := (MemInvS librep hp).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.

   
  Lemma minv_machineS : forall F K (d : DS) st m c LA LBL,
    spctx_okS F K -> dconstS K d ->
    VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrPS.img_hi + 65536 <= ac_sp F /\ ac_sp F + S_TR_FRAME <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  

  Lemma minv_advanceS : forall F K (d : DS) st m m' s sv c pc' W,
    spctx_okS F K -> sprivS F s sv m -> dconstS K d -> MemInvSc librep hp F d st m c ->
    d_pc d <= pc' <= d_fe d ->
    VAT psegsS m' (ac_sp F + S_V_OFF) (set_pc c pc') -> munch W m m' -> wmono psegsS m m' ->
    wbelow W (ac_lo F) (ac_sp F + S_V_OFF + 24) -> disjoint_from W (ac_sp F) S_V_OFF ->
    mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F) ->
    MINV F (sd_pc d pc') st m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m' /\ dconstS K (sd_pc d pc') /\ vm_wf (sd_pc d pc').
  Proof.
    intros F K d st m m' s sv c pc' W SP SPR DC MC PCR V' MU WM WB WD MI' ST'.
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME, S_V_OFF in *.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & _).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')).
    { pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
      repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbn; try assumption; lia).
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + 480 + 648)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (WBF : wbelow W (ac_lo F) (ac_sp F + 1232)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    split; [| split; [| split; [| split; [exact DC| exact WF2]]]].
    - exists (set_pc c pc').
      eapply (minvc_step librep hp LR_FRAME LR_VM F d (sd_pc d pc') st m m' W c (set_pc c pc')); try first [exact AOK| exact MC| exact MU| exact WM| exact WB'
               | exact MI'| exact ST'| exact V'| exact REL2| exact WF2]; dvcbn; first [reflexivity | apply Z.le_refl].
    - eapply sprivS_frame; [exact SPR| exact MU| exact WM| exact WD|].
      eapply wbelow_disjoint; [exact WB| unfold S_SAVES_OFF, S_TR_FRAME; lia].
    - eapply (presS_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| exact WBF].
  Qed.

  

  Lemma chk_finishS : forall F K s sv m0 (ok : bool) (d3 : DS) st3 ms3,
    spctx_okS F K -> dconstS K d3 -> chk_midS librep hp F s sv m0 (ok, d3) st3 ms3 ->
    implM psegsS ((if ok then ret tt else chk_fail) d3) st3 (vpostS librep hp F s sv m0) ms3.
  Proof.
    intros F K s sv m0 ok d3 st3 ms3 SP DC3
      (y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y25 & y26 & y28 & y29 & y30 & y31 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & NF3).
    pose proof (proj1 SP) as AOK. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    cbn [fst snd] in MI3, NF3 |- *. destruct ok.
    - apply implMD_ret. apply evt_done.
      exists y1, y5, y6, y7, y8, y10, y11, y12, y13, y14, y15, y16, y17, y20, y25, y26, y28, y29, y30, y31, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3| exact PR3].
    - unfold chk_fail, modify. apply implMD_modify.
      destruct MI3 as (c3 & MC3). pose proof MC3 as (LA3 & LBL3 & V3 & REL3 & WF3 & CH3 & SC3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3
                                                     & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZ3).
      pose proof (minv_machineS F K d3 st3 m3 c3 LA3 LBL3 SP DC3 V3 REL3 WF3 CH3 HP3) as (WFC3 & S1' & S2' & S3' & _).
      pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19' & _).
      unfold lregsS, slregs, wz, S_V_OFF, S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
      eapply (tr_TfailS _ (ac_sp F) c3 m3 FR3 fc3); [lia| unfold S_TR_FRAME; lia| exact V3| exact WFC3| exact MEMI3| rewrite E19'; lia|].
      intros m4 V4 MU4 WM4 MI4. apply evt_done.
      assert (WB4 : wbelow [(ac_sp F + 608, ac_sp F + 620)] (ac_lo F) (ac_sp F + 480 + 648)) by (unfold wbelow; repeat constructor; cbn; lia).
      assert (WV4 : wbelow [(ac_sp F + 608, ac_sp F + 620)] (ac_sp F + 608) (ac_sp F + 620)) by (unfold wbelow; repeat constructor; cbn; lia).
      assert (SPR4 : sprivS F s sv m4).
      { eapply sprivS_frame; [exact SPR3| exact MU4| exact WM4| |].
        - eapply wbelow_disjoint; [exact WV4| unfold S_V_OFF; lia].
        - eapply wbelow_disjoint; [exact WV4| unfold S_SAVES_OFF, S_TR_FRAME; lia]. }
      exists y1, y5, y6, y7, y8, (Z_to_bv 64 (mv_n_fail c3 + 1)), y11, y12, y13, y14, y15, y16, y17, y20, y25, y26, y28, y29, y30, y31, FR3, fc3, m4.
      split; [reflexivity|]. split; [exact FRM3|].
      split.
      { exists (fail_vmc c3).
        eapply (minvc_step librep hp LR_FRAME LR_VM F d3 _ st3 m3 m4 _ c3 (fail_vmc c3));
          try first [exact AOK| exact MC3| exact MU4| exact WM4| exact WB4| exact MI4| exact V4].
        all: try (dvcbn; reflexivity).
        all: try (dvcbn; apply Z.le_refl).    
        all: lazymatch goal with
             | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
             | |- vm_rel _ _ _ _ _ =>
                 pose proof REL3 as RL; unfold vm_rel, fail_vmc in RL |- *; dvcbn_in RL; dvcbn;
                 repeat match type of RL with _ /\ _ => destruct RL as [? RL] end; repeat split; try assumption; try reflexivity; try congruence
             | |- vm_wf _ => destruct WF3; constructor; dvcbn; try assumption; try lia
             end. }
      split; [exact SPR4|]. eapply presS_trans; [exact PR3|].
      eapply (presS_of_munch F st3 (LA3 ++ LBL3) m3 m4 [(ac_sp F + 608, ac_sp F + 620)]);
        [exact HP3| lia| exact MU4| exact WM4| unfold wbelow, S_TR_FRAME; repeat constructor; cbn; lia].
  Qed.
End VchkLibS.
