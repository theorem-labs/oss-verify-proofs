(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslMonad DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require PSpMD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm P_fr_lib PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_Vchk_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_frame_hdr_spec_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_S07_U0_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S07_U0.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation hbyte := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hbyte_r2 (only parsing).
#[local] Abbreviation frame_hdr_fun := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.frame_hdr_fun_r2 (only parsing).
#[local] Abbreviation hdr_fe := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_fe_r2 (only parsing).
#[local] Abbreviation hdr_pre := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2 (only parsing).

 
 
 
 
Lemma lor8_casesSU : forall b, 0 <= b < 256 -> (Z.lor b 8 =? 8) = ((b =? 0) || (b =? 8))%bool.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun c => Bool.eqb (Z.lor c 8 =? 8) ((c =? 0) || (c =? 8))%bool) ltac:(vm_compute; reflexivity) b Hb) as E.
  cbn beta in E. apply Bool.eqb_prop in E. exact E.
Qed.

 
Lemma implMD_bind_evalSU : forall {rc : runConstT} {A B} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
    (d : DS) (a : A) (d' : DS) st Q ms,
  m0 d st = Monad.mret (a, d') st -> implM psegsUS (k a d') st Q ms -> implM psegsUS (bindD m0 k d) st Q ms.
Proof. intros rc A B m0 k d a d' st Q ms E H. unfold implM, bindD, Monad.mbind in *. rewrite E. cbn [Monad.mret ebind fst snd]. exact H. Qed.

 
Lemma vm_wf_failSU : forall (d : DS) (n : Z), vm_wf d -> 0 <= n -> d_n_chk d + n < 2^63 -> d_n_fail d + n < 2^63 ->
  vm_wf (sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
Proof. intros d n WF N0 B1 B2. destruct WF; constructor; dvcbn; try assumption; try lia. Qed.

 
Lemma hbyte_fetchZSU : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
  hbyte (zlength prog) (to_bytes prog) p = fetchZ prog p.
Proof.
  intros prog p FB Hp. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hbyte_r2, fetchZ.
  destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
  rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma fetchZ_sndSU : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

Lemma frame_hdr_fun_hdrZSU : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
  frame_hdr_fun (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
Proof.
  intros prog pc FB Hpc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.frame_hdr_fun_r2, hdrZ.
  rewrite (hbyte_fetchZSU prog pc) by assumption. pose proof (fetchZ_sndSU prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
  rewrite (hbyte_fetchZSU prog p1) by (try assumption; lia). pose proof (fetchZ_sndSU prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
  destruct (lenb =? 255).
  - rewrite (hbyte_fetchZSU prog p2) by (try assumption; lia). pose proof (fetchZ_sndSU prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
    rewrite (hbyte_fetchZSU prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
  - reflexivity.
Qed.

Section SegU0SU.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvSU librep hp).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.
   
  Hypothesis note_sitePSU : note_sitePSU_stmt.
   
  Hypothesis frame_hdr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.dsl_frame_hdr_spec_r2_stmt.

   
  Lemma l0_preSU : forall F K (d : DS) st m c LA LBL,
    spctx_okSU F K -> dconstSU K d ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegsUS m (mv_prog c) (to_bytes (d_prog d)) /\ hdr_pre (ac_sp F + 432) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof using .
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold SU_V_OFF, SU_TR_FRAME in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

   
  Lemma ustep_simSU : forall PAY CFG (d : DS) (c : vmc),
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) ->
    let '(hit, d1) := ustep_fun d in
    let c1 := ubody_vmcSU c (to_bytes (d_prog d)) in
    vm_rel hp PAY CFG d1 c1 /\ vm_wf d1
    /\ ucntSU (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = (if hit then 1 else 0)
    /\ hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = d_pc d1
    /\ mv_pc c1 = d_pc d1 /\ mv_prog_len c1 = zlength (d_prog d1) /\ d_prog d1 = d_prog d /\ mv_prog_len c = zlength (d_prog d).
  Proof using .
    intros PAY CFG d c REL WF PC.
    pose proof REL as (E1 & E2 & E3 & Erest).
    pose proof (vw_prog _ WF) as FB.
    pose proof (frame_hdr_fun_hdrZSU (d_prog d) (d_pc d) FB ltac:(lia)) as HF.
    pose proof (hdrZ_pc (d_prog d) (d_pc d) PC FB) as HPc.
    unfold ustep_fun. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    destruct HPc as (HP1 & HP2 & HP3).
    assert (EFE : hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe')
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_fe_r2; rewrite E2, E3, HF; reflexivity).
    assert (EPC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_pc_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc')
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_pc_r2; rewrite E2, E3, HF; reflexivity).
    assert (ERAW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2; rewrite E2, E3, HF; reflexivity).
    dvcbn. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - unfold ubody_vmcSU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2. rewrite EPC, EFE. vm_rel_from REL.
    - destruct WF; constructor; dvcbn; try assumption; try lia.
    - unfold ucntSU.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_raw_r2,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_pc_r2,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_fe_r2 in ERAW, EPC, EFE.
      destruct (frame_hdr_fun (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c)) as [[raw0 pc0] fe0]. subst raw0 pc0 fe0.
      unfold DSL_OP_VM, DSL_VOP_SNAP, DSL_VOP_ALLOCS.
      destruct (raw =? 255); [| reflexivity]. cbn [andb].
      destruct (Z.eqb_spec fe' pc') as [->|NE]; [reflexivity|]. cbn [orb].
      rewrite (zbyte_at_to_bytes (d_prog d) pc') by (try exact FB; lia).
      rewrite lor8_casesSU by (apply znth_range; exact FB).
      destruct ((znth (d_prog d) pc' =? 0) || (znth (d_prog d) pc' =? 8))%bool; reflexivity.
    - exact EFE.
    - unfold ubody_vmcSU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2. dvcbn. exact EFE.
    - unfold ubody_vmcSU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.hdr_post_vmc_r2. dvcbn. exact E2.
    - reflexivity.
    - exact E2.
  Qed.

   
  Lemma uloop_simSU : forall fuel n (d : DS) (c : vmc) PAY CFG n' d',
    vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d < zlength (d_prog d) -> 0 <= n ->
    uloop_fun fuel n d = Some (n', d') ->
    exists c', uloopvSU fuel c (to_bytes (d_prog d)) n = (n', c') /\ vm_rel hp PAY CFG d' c' /\ vm_wf d'.
  Proof using .
    induction fuel as [|f IH]; intros n d c PAY CFG n' d' REL WF PC N0 E; cbn [uloop_fun] in E.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia). discriminate.
    - replace (d_pc d <? zlength (d_prog d)) with true in E by (symmetry; apply Z.ltb_lt; lia).
      pose proof (ustep_simSU PAY CFG d c REL WF PC) as S. pose proof (ustep_fun_pc d PC (vw_prog _ WF)) as SP.
      destruct (ustep_fun d) as [hit d1]. destruct S as (REL1 & WF1 & UC & HFE & MPC & MPL & PRG & PL0). destruct SP as (SP1 & SP2 & SP3).
      cbn [uloopvSU]. rewrite UC, HFE, PL0.
      replace (n + (if hit then 1 else 0)) with (if hit then n + 1 else n) by (destruct hit; lia).
      destruct (Z.ltb_spec (d_pc d1) (zlength (d_prog d))) as [LT|GE].
      + edestruct (IH (if hit then n + 1 else n) d1 (ubody_vmcSU c (to_bytes (d_prog d))) PAY CFG n' d' REL1 WF1) as (c' & UV & R' & W');
          [rewrite PRG; clear -SP1 LT PC; lia| clear -N0; destruct hit; lia| exact E|].
        rewrite PRG in UV. exists c'. split; [exact UV|]. split; [exact R'| exact W'].
      + assert (E' : Some ((if hit then n + 1 else n), d1) = Some (n', d')).
        { rewrite <- E. destruct f; cbn [uloop_fun]; rewrite PRG; replace (d_pc d1 <? zlength (d_prog d)) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity. }
        inversion E'; subst. exists (ubody_vmcSU c (to_bytes (d_prog d))). split; [reflexivity|]. split; [exact REL1| exact WF1].
  Qed.

  Theorem SU_S07_U0_proof : frag_U0_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM TW note_sitePSU frame_hdr.
    unfold frag_U0_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC PCLT ROOM FRM.
    destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_preSU F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL.
    pose proof (vw_step_max _ WF) as RSM. pose proof (vw_out_bytes _ WF) as ROB.
    unfold vroom in ROOM. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    unfold SU_V_OFF, SU_TR_FRAME in *.
     
    unfold dsl_unreachedD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp.PSpMD.implM_getD.
    replace (zlength (d_prog d) <=? d_pc d) with false by (symmetry; apply Z.leb_gt; exact PCLT).
    destruct (uloop_fun_total (length (d_prog d)) 0 d (vw_prog _ WF) ltac:(lia) ltac:(unfold zlength; lia)) as [[n' d'] UL].
    destruct (uloop_fun_frame _ _ _ _ _ (vw_prog _ WF) ltac:(lia) UL) as ([UE UPC UCR] & NB & PCE).
    destruct (uloop_simSU (length (d_prog d)) 0 d c (ac_pay F) (ac_cfg F) n' d' REL WF ltac:(lia) ltac:(lia) UL) as (c' & UV & REL' & WF').
    pose proof (uloopv_factsSU (length (d_prog d)) c (to_bytes (d_prog d)) 0 WFC ltac:(rewrite E2, E3; lia) ltac:(lia) ltac:(rewrite E2, E3; unfold zlength; lia)) as UF.
    rewrite UV in UF. cbn [fst snd] in UF. destruct UF as (UF1 & WFC' & UF3 & UF4 & UF5 & UF6 & UF7 & UF8 & UF9 & UF10 & UF11).
    eapply (implMD_bind_evalSU _ _ d n' d' st); [rewrite unreached_loopD_eq, UL; reflexivity|].
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp.PSpMD.implM_prefix. unfold lregsSU, wz in *.
    apply (tr_U0_entrySU _ (ac_sp F) rep).
    eapply (tr_U0_loopSU frame_hdr (length (d_prog d)) _ (ac_sp F) rep (ac_lo F) 0 c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| lia| unfold zlength in *; lia| rewrite E2, E3; unfold zlength; lia| exact ST| lia| exact PLO| exact V| exact PB| exact MEMI| exact PRE
      | rewrite E2, E3; exact PCLT|].
    intros m' y1 y10 y11 y12 y13 y14. rewrite UV. intros V' PB' ST' MU' WM' MI'.
     
    assert (EQS : d_n_chk d' = d_n_chk d /\ d_n_fail d' = d_n_fail d /\ d_step_max d' = d_step_max d /\ d_out_bytes d' = d_out_bytes d
                  /\ d_arena d' = d_arena d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_blocks d' = d_blocks d /\ d_prog d' = d_prog d
                  /\ d_cfg d' = d_cfg d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_repeats d' = d_repeats d /\ d_terse d' = d_terse d
                  /\ d_steps d' = d_steps d).
    { rewrite UE. dvcbn. repeat split; reflexivity. }
    destruct EQS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15).
    pose proof REL' as (E1' & E2' & E3' & E4' & E5' & E6' & E7' & E8' & E9' & E10' & E11' & E12' & E13' & E14' & E15' & E16' & E17' & E18' & E19' & E20' & E21' & E22' & E23' & E24' & Erest').
    assert (WB1 : wbelow [(ac_sp F + 432 + 16, ac_sp F + 432 + 40); (ac_sp F - 32, ac_sp F)] (ac_lo F) (ac_sp F + 432 + 648))
      by (unfold wbelow; repeat constructor; cbn; lia).
    assert (WBF1 : wbelow [(ac_sp F + 432 + 16, ac_sp F + 432 + 40); (ac_sp F - 32, ac_sp F)] (ac_lo F) (ac_sp F + 1184))
      by (unfold wbelow; repeat constructor; cbn; lia).
    eapply (tr_U0_tailSU _ (ac_sp F) rep n' c' m' FR fc);
      [lia| lia| lia| rewrite E18', Q1; unfold zlength in *; lia| rewrite E19', Q2; unfold zlength in *; lia| exact V'| exact WFC'| exact MI'| |].
    -  
      intros N0. apply evt_done. rewrite N0. cbn [Z.eqb]. apply implMD_ret. apply evt_done.
      exists y1, x5, x6, x7, y10, y11, y12, y13, y14, x15, x16, x17, (Z_to_bv 64 n'), x25, x27, x28, x29, x30, x31, FR, fc, m'.
      rewrite N0. split; [reflexivity|]. split; [exact FRM|].
      split. { exists c'. exact (minvc_step librep hp LR_FRAME LR_VM F d d' st m m' _ c c' AOK MC MU' WM' WB1 MI' ST' V' REL' WF'
                                  UF10 UF6 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 ltac:(first [exact Q15 | lia])). }
      split; [eapply sprivSU_frame; [exact SPR| exact MU'| exact WM'| unfold disjoint_from, SU_V_OFF; cbn; lia| unfold disjoint_from, SU_SAVES_OFF, SU_TR_FRAME; cbn; lia]|].
      eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU'| exact WM'| unfold SU_TR_FRAME; exact WBF1].
    -  
      intros m'' NZ V'' MU'' WM'' MI''. apply evt_done.
      replace (n' =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp.PSpMD.implMD_modify_bind.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp.PSpMD.implM_getD.
      set (d2 := sd_failed (sd_n_fail (sd_n_chk d' (d_n_chk d' + n')) (d_n_fail d' + n')) true).
      try change ((fun dd : DS => sd_failed (sd_n_fail (sd_n_chk dd (d_n_chk dd + n')) (d_n_fail dd + n')) true) d') with d2.
      set (Wall := [(ac_sp F + 432 + 16, ac_sp F + 432 + 40); (ac_sp F - 32, ac_sp F); (ac_sp F + 552, ac_sp F + 572)]).
      assert (MUall : munch Wall m m'').
      { subst Wall. eapply munch_trans; [eapply munch_weaken; [| exact MU']| eapply munch_weaken; [| exact MU'']]; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (WMall : wmono psegsUS m m'') by (eapply wmono_trans; [exact WM'| exact WM'']).
      assert (WBall : wbelow Wall (ac_lo F) (ac_sp F + 432 + 648)) by (subst Wall; unfold wbelow; repeat constructor; cbn; lia).
      assert (WBFall : wbelow Wall (ac_lo F) (ac_sp F + 1184)) by (subst Wall; unfold wbelow; repeat constructor; cbn; lia).
      assert (ST'' : stk psegsUS m'' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST'| exact MU''| exact WM''| cbn; lia]).
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (utail_vmcSU c' n')).
      { subst d2. pose proof REL' as RR. unfold vm_rel, utail_vmcSU in RR |- *. dvcbn_in RR. dvcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption; try reflexivity; try congruence. }
      assert (WF2 : vm_wf d2).
      { subst d2. apply vm_wf_failSU; [exact WF'| lia| rewrite Q1; unfold zlength in *; lia| rewrite Q2; unfold zlength in *; lia]. }
      assert (SPR2 : sprivSU F s sv m'')
        by (eapply sprivSU_frame; [exact SPR| exact MUall| exact WMall| subst Wall; unfold disjoint_from, SU_V_OFF; cbn; lia
                                  | subst Wall; unfold disjoint_from, SU_SAVES_OFF, SU_TR_FRAME; cbn; lia]).
      assert (MINV2 : MINV F d2 st m'').
      { exists (utail_vmcSU c' n').
        exact (minvc_step librep hp LR_FRAME LR_VM F d d2 st m m'' Wall c (utail_vmcSU c' n') AOK MC MUall WMall WBall MI'' ST'' V'' REL2 WF2
                 ltac:(unfold utail_vmcSU; cbn; exact UF10) ltac:(unfold utail_vmcSU; cbn; exact UF6)
                 ltac:(subst d2; dvcbn; exact Q5) ltac:(subst d2; dvcbn; exact Q6) ltac:(subst d2; dvcbn; exact Q7)
                 ltac:(subst d2; dvcbn; exact Q8) ltac:(subst d2; dvcbn; exact Q9) ltac:(subst d2; dvcbn; exact Q10)
                 ltac:(subst d2; dvcbn; exact Q11) ltac:(subst d2; dvcbn; exact Q12) ltac:(subst d2; dvcbn; first [exact Q15 | lia])). }
      assert (DC2 : dconstSU K d2) by (subst d2; unfold dconstSU; dvcbn; rewrite Q9, Q10, Q13, Q14, Q3; exact DC).
      assert (SMX : d_step_max d2 = d_step_max d) by (subst d2; dvcbn; exact Q3).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbn; rewrite Q4; lia).
      pose proof (PA_model.udecZ_length n') as LN1. pose proof (PA_model.udecZ_length (d_step_max d2)) as LN2.
      eapply implMD_mono.
      { eapply (note_sitePSU librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl
                  F K d2 st m'' s sv Printf_fmts.FMT_expect_unreached _ [Printf_model.PA_lu n'; Printf_model.PA_lu (d_step_max d2)] SU_FMT_UNREACHED []).
        - exact SP.
        - exact MINV2.
        - exact SPR2.
        - exact DC2.
        -   vm_compute. reflexivity.
        - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static app].
          rewrite !unsigned_lit by (rewrite ?UF9, ?E10, ?SMX; unfold zlength in *; lia).
          rewrite UF9, E10, SMX. unfold zlength in *. repeat split; lia.
        - apply Printf_lines.line_expect_unreached; [unfold zlength in *; lia| rewrite SMX; lia].
        - vm_compute. reflexivity.
        - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
        - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
        - apply bytes_at_nil. lia.
        - unfold zlength, SU_BAND_OFF. cbn [length Z.of_nat]. lia.
        - exact OB2.
        - exact FRM. }
      cbv beta. intros [[] d3] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3 & -> & FRM3 & MI3 & SPR3 & PR3 & ED3).
      cbn [snd] in MI3, ED3 |- *. unfold SU_TD_HEAD. rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0xa40))) by (cbn; lia).
      exists (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xa40))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 n'), x25, x27, t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|].
      eapply presSU_trans; [| exact PR3].
      eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MUall| exact WMall| unfold SU_TR_FRAME; exact WBFall].
  Qed.
End SegU0SU.
