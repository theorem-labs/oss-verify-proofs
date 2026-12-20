(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Spec Results.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import Strings.String.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzRepsC GzCallConcP GzCloseS GzqStmtPS GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzPutStmtPS Seg_S_A46.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzWriteRun GzqLeaf GzPutRun GzPut_m GzWrite_m GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno GzWriteGrowth GzWriteGrowthPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote P_u16_u64 PA_mut P_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import HStoreKitS S_A46_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof GzWriteRunPf GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSRefileP ZliftSExitP SysCellsP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf GzRefileMachS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma sd_pc_sd_pc46 : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma vm_wf_sd_pc46 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma cells_size_map_C8_46 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; [reflexivity| rewrite IH; lia]. Qed.
Lemma dinv_sd_pc46 : forall (d : DS) x, dinv d -> vm_wf (sd_pc d x) -> dinv (sd_pc d x).
Proof. intros d x [W L A H B I] W'. destruct d. constructor; cbn in *; assumption. Qed.

Section Pres46.
  Context {rc : runConstT}.
   
  Lemma presS_mono46 : forall F (W W' : Z -> Prop) m m', presS F W m m' -> (forall a, W a -> W' a) -> presS F W' m m'.
  Proof using.
    intros F W W' m m' H S a Ha HC. apply H; [exact Ha|].
    unfold pclientS in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply S; exact X] | right; exact HC].
  Qed.
   
  Lemma presS_V_of_munch46 : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - S_DS_FRAME ->
    munch Wl m m' -> wmono psegsS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVS F a) Wl ->
    presS F (winVS F) m m'.
  Proof using.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVS F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientS, winVS, PRELRO_LO, GLOBALS_TOP, S_V_OFF, S_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.
End Pres46.

 
Lemma ztinv_t46 : forall (d : DS) sy e, ZtInvU.ztinv d -> GzRdErrno.erange e ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) sy) e)).
Proof. intros d sy e Z HE. destruct d. destruct d_t. destruct Z as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _). exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11 (conj Z12 HE)))))))))))). Qed.

 
Lemma mf_zexit46 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

 
Lemma lfr_putc46P : forall garb g a c, GzRunFacts.gz_lfr garb (fun hk => GzPut_m.gzputc_m hk g a c).
Proof.
  intros garb g a c. unfold GzPut_m.gzputc_m.
  GzWriteRunPf.lfrK ltac:(first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_zero | apply GzWriteRunPf.lfr_write]).
Qed.



Lemma zlift_putc_addr46P : forall segs g a a' c (d : DS) (st : PState) Q ms x,
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWrite_m.gz_wok g) ->
  GzPut_m.gzputc_m (ZHooksS.hooksS ZHooksD.G0) g a c (ZHooksS.gs0 d) = Prog.MRet x ->
  Monad.implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c) d) st Q ms ->
  Monad.implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a' c) d) st Q ms.
Proof.
  intros segs g a a' c d st Q ms x W E H.
  pose proof (proj1 (GzipPutc.Results.scratch_independent (GzipPutc.Spec.put g c)
    (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) a a' x W) E) as E'.
  unfold GzipPutc.Spec.model in E'.
  cbn [GzipPutc.Spec.handle GzipPutc.Spec.character] in E'.
  unfold Monad.implM, ZHooksS.zliftS, bindD, getD in *. cbv beta in H |- *.
  rewrite Monad.mbind_mret in H. rewrite Monad.mbind_mret. cbv beta in H |- *. cbn [fst snd] in H |- *.
  rewrite E'. rewrite E in H. exact H.
Qed.

Section ArmS46.
  Context {rc : runConstT}.
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZERROR_STACK_S : Z.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis Z46 : zstepS 46%N = GzPutArmsS.op_gz_putc raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK46 : bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 46%N.
  Hypothesis BKK46 : blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 46%N.
   
  Hypothesis HG0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
  Hypothesis GZE : GzqStmtPS.gzerror_stmtPS.
   
  Hypothesis GZPUTC : @GzPutStmtPS.gzputc_stmtPS rc GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel
                        GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                        GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GZERROR_STACK_S.
  Hypothesis GZPUTC_LE : 0 <= GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S <= ARM_STACK_S.
   
  Hypothesis GZPUTC_RUN : GzPutRun.gzputc_run_stmt.

   
  Lemma S_ARM_ENTRY_46 : S_ARM_ENTRY 46%N = (addr! (AddrPS.f_dsl_step + 0x1de4)).
  Proof using. reflexivity. Qed.

  Lemma arm46_x : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 46%N.
  Proof using GZE GZPUTC GZPUTC_LE GZPUTC_RUN HG0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE TW Z46.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC Egp Etp FC FS GZROOM XK.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
    unfold z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 46)%N) with true by reflexivity.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z46. unfold GzPutArmsS.op_gz_putc.
    destruct MI as [c MC].
     
    rewrite S_ARM_ENTRY_46. unfold wz.
    apply PA_fr_lib.implM_prefix'.
    zstep. zstep. zstep. zstep.
    apply evt_done.
     
    eapply implMD_bind.
    { eapply (HG0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM LR_KINDS
                LR_HP_NZ F d s m c K_GZ);
        [exact AOK | exact MC | cbn; tauto]. }
    intros w d1 s1 ms1 HPO.
    destruct HPO as (y13 & y14 & y15 & y16 & m1 & -> & -> & ED & MC1 & A0R & FOUND & MU1 & WM1 & PR1).
    cbn [fst snd] in ED, MC1, A0R, FOUND |- *.
     
    eapply (PA_lib.implMD_run_bind _ A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    set (cv := fst (A26D.u16D d1)) in *. set (d3 := snd (A26D.u16D d1)) in *.
     
    pose proof MC1 as (LA & LBL & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & _).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL1 as (E1 & E2 & E3 & E4 & E5 & _).
    set (c1 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (P := to_bytes (d_prog d1)).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct (PA_lib.u8_pre_ofA hp F d1 s m1 c1 LA LBL AOK V1 REL1 WF1 CH1 HP1 IB1 IB2 IB3) as (WFC1 & PRE & _ & _).
    assert (PB : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite E1; exact PAY1).
    assert (OP : P_u16_u64.opnd_pre (ac_sp F + S_V_OFF) c1 P).
    { first [ (apply P_stage.opnd_of_u8_pre'; exact PRE)
            | (pose proof PRE as (WFp & A8p & VPp & VBp & PLp & LEp & FEp & PPp & SEPp);
               refine (conj WFp (conj _ (conj VBp (conj PLp (conj LEp (conj FEp (conj _ SEPp))))))); lia) ]. }
    destruct (PA_mut.u16_sim hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (UV3 & REL3 & WF3 & K3).
     
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x1df4)))) with (Z_to_bv 64 S46_RET_HGET)
      by (apply bv_eq; vm_compute; reflexivity).
    apply PA_fr_lib.implM_prefix'.
    apply s_a46_c1.
    eapply evt_cut.
    { eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c1 P m1 FR fc); [exact V1 | exact PB | exact MEMI1 | exact OP]. }
    cbv beta. intros ms3 PO. unfold P_u16_u64.P_dsl_u16_post in PO.
    destruct PO as (z11 & z12 & z13 & z14 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even S46_RET_U16) by (unfold S46_RET_U16; cbn; lia).
    assert (UVc : fst (P_u16_u64.u16_fun (mv_frame_end c1) P (mv_pc c1)) = cv) by (unfold cv; rewrite UV3; reflexivity).
    rewrite UVc in *.
    set (c3 := set_pc c1 (snd (P_u16_u64.u16_fun (mv_frame_end c1) P (mv_pc c1)))) in *.
    assert (C3E : set_pc c1 (PA_mut.u16_pc c1 (to_bytes (d_prog d1))) = c3) by reflexivity.
    rewrite C3E in REL3.
     
    assert (D1E : d1 = sd_pc d (hget0_siteS.hget0_pcS d)) by exact ED.
    assert (PCB1 : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { pose proof (vw_cur _ (di_wf _ DI)) as CUR. unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (MF1 : mf 0 d d1) by (rewrite D1E; apply mf_sd_pc37; exact PCB1).
    assert (DI1 : dinv d1) by (rewrite D1E; apply dinv_sd_pc46; [exact DI | rewrite <- D1E; exact WF1]).
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (PA_model.mf_pcfe _ _ _ MF1).
    pose proof (PA_mut.u16D_prstep d1) as PS3.
    pose proof (PA_model.prstep_mf _ _ PS3 PC1) as MF13.
    pose proof (PA_model.prstep_dinv _ _ PS3 PC1 DI1) as DI3.
    assert (MF3 : mf 0 d d3) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF1 | exact MF13 | lia | lia]).
    pose proof K3 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (DST3 : d_steps d3 = d_steps d1)
      by exact (af_steps _ _ (mf_arm_frame 0 d1 d3 MF13 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact ST1 | exact MU3 | exact WM3 |].
      cbn [disjoint_from]. split; [| exact I]. unfold S_V_OFF. lia. }
    assert (MC3 : MemInvSc librep hp F d3 s m3 c3).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d3 s m1 m3 _ c1 c3 AOK MC1 MU3 WM3);
        try first [exact MI3| exact ST3| exact V3| exact REL3| exact WF3| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact (Z.eq_le_incl _ _ (eq_sym DST3))| reflexivity].
      unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
      cbn. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia. }
     
    assert (MU13 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m1 m3) by exact MU3.
    assert (TR : forall A cs, rw_cells psegsS m A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F -> rw_cells psegsS m3 A cs).
    { intros A cs H HA.
      eapply (rw_cells_transport psegsS); [| exact MU13 | exact WM3 |].
      - eapply (rw_cells_transport psegsS); [exact H | exact MU1 | exact WM1 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia]. }
    assert (SV3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv))
      by (apply TR; [exact SVC | rewrite cells_size_map_C8_46, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF; lia]).
    assert (LOC3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) [CB 232 loc])
      by (apply TR; [exact LOC | cbn; unfold S_DS_FRAME; lia]).
    assert (PRA3 : presS F (winArmS F) m m3).
    { apply (PA_fr_lib.presS_trans F (winArmS F) m m1 m3).
      - eapply presS_mono46; [exact PR1 | intros a Ha; left; exact Ha].
      - eapply presS_mono46; [| intros a Ha; left; exact Ha].
        eapply (presS_V_of_munch46 F s (LA ++ LBL) _ m1 m3); [exact HP1 | | exact MU13 | exact WM3 |].
        + unfold ARM_STACK_S, S_DS_FRAME in *. lia.
        + apply Forall_cons; [| apply Forall_nil].
          cbn. intros x46 Hx46. unfold winVS, S_V_OFF in *. lia. }
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    subst gp tp.
    destruct w as [[slot e]|].
    2: {
       
      cbn [hget0_siteS.hget0_a0S] in *.
      apply s_a46_c2n. rewrite S_DEPI46_eq. apply evt_done.
      cbn [GzPutArmsS.gz_of]. cbv iota. apply implMD_ret. apply evt_done.
      unfold arm_postS. do 27 eexists. exists FR, fc, m3, loc.
      split; [reflexivity|]. split; [exact FC|]. split; [unfold DSL_SKIP; lia|].
      split; [exists c3; exact MC3|]. split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3|].
      eapply mf_arm_frame; [exact MF3 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct FOUND as (SL & EE & EK & EP & HPP & POS).
    destruct (proj1 (MemInvSc_NL librep hp F _ s m3 c3) MC3) as (LA3 & LBL3 & NL3 & LR3).
    pose proof NL3 as (V3' & REL3' & WF3' & CH3 & SCR3 & HP3 & CB3 & AEF3 & SO3 & PAY3 & CFG3 & IB31 & IB32 & IB33 & ERR3
                       & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3' & AUX3 & GB3).
    

    assert (GB3b : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g0) ->
                     GzBoundS.gz_runU (d_steps d3) g0)
      by (lazymatch type of GB3 with
          | _ /\ _ => exact (proj1 GB3)
          | _ => exact GB3
          end).
    pose proof WF3' as WF30. destruct WF30 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL3 WH3 _ _ _ _].
    assert (DH3 : d_h d3 = d_h d) by (rewrite KH, D1E; destruct d; reflexivity).
    assert (EN : nthN slot (d_h d3) h_empty = e) by (rewrite DH3; symmetry; exact EE).
    assert (EIN : In e (d_h d3)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL3; lia).
    destruct (LR_KINDS m3 _ (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
    pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
    destruct (proj1 KGZ EK) as (g & HPG).
    assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite EN; exact HPG).
    pose proof (KG slot g SL HPG3) as GHI.
    set (pv := nthN slot (pws c3) 0) in *.
    change (hget0_siteS.hget0_a0S c (Some (slot, e))) with pv in *.
    pose proof GHI as (GR & GRD & GWR).
    pose proof (gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g GR)
      as (CM & CS & CW & CE & (ma & CMSG) & BIS & P0 & P248 & GRG & GMODE).
    pose proof BIS as (k0 & Hk0 & HA0 & Hn0).
    assert (K0L : In k0 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
    assert (K0F : In k0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 K0F) as (KR1 & _ & KR3 & KR4 & KR5).
    assert (PVA : pv + 248 <= ATOP) by (clear - KR4 HA0 Hn0; lia).
    assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
    assert (SPH : ac_sp F + S_TR_FRAME <= 2^47) by (clear - ATR AB47; lia).
    assert (SPU : bv_unsigned (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) = ac_sp F - S_DS_FRAME)
      by (apply unsigned_lit; clear - SPA SPH AL; unfold S_TR_FRAME, S_DS_FRAME in *; lia).
    pose proof (LR_BLKS m3 _ (pws c3) LA3 LBL3 LR3) as (PB3' & LBR3).
    pose proof (di_ids _ DI3) as [LT3 ND3].
    assert (AR3 : arm_room d3).
    { pose proof (vw_cur _ WF3') as CUR3. split; [lia|].
      assert (DN3 : d_alloc_n d3 = d_alloc_n d) by (rewrite KN, D1E; destruct d; reflexivity).
      assert (DO3 : d_out_bytes d3 = d_out_bytes d) by (rewrite KOB, D1E; destruct d; reflexivity).
      rewrite DN3, DO3. split; assumption. }
    assert (NDL3 : List.NoDup (map blk_id LBL3)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. rewrite !map_app in ND.
      exact (nodup_app_r37 _ _ (nodup_app_r37 _ _ ND)). }
    assert (CVR : 0 <= cv < 2^16).
    { rewrite <- UVc. pose proof PRE as (_ & _ & _ & _ & _ & LEpc & _).
      pose proof (P_u16_u64.u16_bounds (mv_frame_end c1) P (mv_pc c1) LEpc) as [UB _]. exact UB. }
     
    apply (s_a46_c2c _ pv); [split; [exact POS | lia] |].
    apply evt_done.
     
    cbn [GzPutArmsS.gz_of]. rewrite HPG. cbv iota.
     
    set (pa := bv_unsigned (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) - 32 + 7).
    assert (SW3 : SysState.sys_wf (DslZlibS.zt_sys (d_t d3))) by exact (SysCellsP.sys_cells_wf _ _ _ _ SYS3).
    assert (WOKW : gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) by (intros MW; exact (proj1 (proj2 (GWR MW)))).
    assert (WOK : gz_mode g = GZ_WRITE -> GzWrite_m.gz_wok g) by (intros MW; exact (proj1 (WOKW MW))).
    pose proof (GZPUTC_RUN g pa cv WOKW) as RUNS.
    pose proof (GzRunFacts.gz_runL_of_runS_lfr _ _ _ _ _ _ RUNS (lfr_putc46P _ _ _ _)) as RUNL.
    destruct (RUNS (ZHooksS.gs0 d3) eq_refl SW3) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
     
    destruct GZROOM as (GRM1 & GRM2).
    assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
    pose proof (GRM2 slot g SL HPGd) as RUNg.
    assert (DS3 : d_steps d3 = d_steps d) by (rewrite DST3, D1E; destruct d; reflexivity).
    pose proof (vw_steps _ WF3') as STP3. pose proof (vw_budget _ WF3') as BUD3. pose proof (vw_step_max _ WF3') as SMX3.
    assert (SUM62 : GzBoundS.gz_sum g < 2^62).
    { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite DS3 in STP3.
      destruct SMX3 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD3; clear - SUMg STP3 BUD3; lia. }
    pose proof (vw_alloc_n _ WF3') as AN3.
    assert (TKS : ZHooksS.gs_tick gh' = d_alloc_n d3 + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh'))).
    { rewrite TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      assert (TSM : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k).
      { clear. induction k as [|k IH]; intros t H0 H1; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia|].
        rewrite IH by lia. rewrite ZliftSRefileP.rf_m32_small by lia. lia. }
      apply TSM; clear - AN3 NTR; lia. }
    clear TKR.
     
    assert (OUTV : forall a, ExitKitP.exit_kit_cellsP a -> outside [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] a).
    { intros a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (I1 & _).
      pose proof (@ATOP_range rc) as ARG. unfold ATOP_MIN, ATOP_MAX in ARG.
      cbn. split; [| exact I]. unfold S_V_OFF.
      clear - I1 ARG ALO ARS. unfold ARM_STACK_S, S_DS_FRAME in ARS. lia. }
    pose proof (ExitKitP.exit_kitP_munch _ m1 m3 MU3 WM3 OUTV (ExitKitP.exit_kitP_munch _ m m1 MU1 WM1 OUTV XK)) as XK3.
    pose proof (proj2 (proj2 XK3)) as LOC3'.
    assert (DR : 0 <= GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S <= ARM_STACK_S)
      by exact GZPUTC_LE.
    destruct (GzArmCallP.gzarm_sp_room F (GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) AOK DR) as (DLO & SP16).
     
    eapply implMD_bind.
    { eapply (zlift_putc_addr46P psegsS g pa GzPutArmsS.GZ_ADDR_ANY cv d3 s _ _ _ WOK EQR).
      eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d3 a0' gh' s _ _ EQR).
      eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free _ _ ZHooksD.G0 _ snd _ 16 16 d3 slot g s _ _ RUNL).
      - intros ax kept (RW & RN & _). destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [WMd|WMd].
        + exact (proj1 (proj2 (RW WMd))).
        + destruct (RN WMd) as [-> PRM]. exact PRM.
      - exact SW3.
      - exact HPG3.
      - exact PB3'.
      - exact ND3.
      - exact LT3.
      - lia.
      - destruct AR3 as (_ & AR32 & _). unfold ARM_TICKS_MAX in AR32. lia.
      - lazymatch goal with
        | |- implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                     ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
            eapply (GZPUTC w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26
                      w27 w28 w29 w30 w31 FR fc m3 s d3 (ac_lb F ++ LA3) LBL3 pv cv g (ac_lo F) (ac_ab F))
        end.
        + apply unsigned_lit. lia.
        + exact POS.
        + reflexivity.
        + lia.
        + rewrite SPU. clear - SPH. unfold S_TR_FRAME, S_DS_FRAME in *. lia.
        + exact GR.
        + exact (GzInHeapS.gz_in_heap_slotS d3 [] LBL3 slot g HPG3 ND3 PB3' LBR3 NDL3).
        + exact GWR.
        + intros MR. exact (proj1 (GRD MR)).
        + destruct RUNg as (RUNg1 & _). unfold GZ_OFF_MAX. unfold GzBoundS.gz_sum in SUM62. lia.
        + refine (GzArmCallP.minv_gz_call_pre librep hp F d3 s m3 c3 LA3 LBL3 (GzArmCallP.gzarm_sp F)
                    (GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) GzPutStmtPS.GZPUTC_TICKS_S _ fc AOK NL3 LR3 LR_BLKS DI3 AR3 _ DLO _
                    SP16 _ _ FC LOC3').
          * lia.
          * lia.
          * first [ (split; apply Z.leb_le; vm_compute; reflexivity)
                  | (unfold GzPutStmtPS.GZPUTC_TICKS_S, ARM_TICKS_MAX in *; lia)
                  | (unfold GzPutStmtPS.GZPUTC_TICKS_S, GzOpenS.GZERROR_TICKS, GzWriteS.GZZERO_TICKS_S, GzWriteDS.GZWRITE_TICKS_D,
                       ARM_TICKS_MAX in *; lia)
                  | (match goal with |- ?G => idtac "S46_TICKS_LEFT" G end; fail 1) ].
          *  
            first [ (vm_compute; reflexivity)
                  | (unfold S46_RET_PUTC; rewrite unsigned_lit by (vm_compute; split; discriminate); reflexivity)
                  | (match goal with |- ?G => idtac "S46_RA_LEFT" G end; fail 1) ]. }
     
    cbv beta. intros [r g'] d' s' ms' ((POST5 & RF) & EA5 & ZX & TKD & SO' & EZ').
    cbn [fst snd] in EA5, ZX, TKD, RF, EZ'.
    unfold GzPutStmtPS.gzput_post in POST5. cbv beta iota in POST5.
    destruct POST5 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & F' & fc' & m' & LBL'
                       & -> & GPOST & LK & GZR' & GIH' & HW' & HR').
    pose proof GPOST as ((MI' & STK' & AUX' & RH' & LRB' & RP' & SYSC' & ERRC' & SCH' & KEEP') & XP' & NDB' & IDS').
    pose proof EQR as EQ5. rewrite <- EA5 in EQ5.
     
    pose proof RR as RR5. rewrite <- EA5 in RR5. cbn [fst snd] in RR5. destruct RR5 as (RW5 & RN5 & RV5 & _).
    assert (RVR : -2^31 <= r < 2^31) by (clear - RV5; destruct RV5 as [RV5|RV5]; lia).
     
    destruct (GzWriteGrowthPf.gzputc_growth g _ cv (ZHooksS.gs0 d3) gh' r g' WOKW (proj1 GRG) (proj1 RUNg)
                ltac:(unfold GzBoundS.GZ_OFF_MAX; lia) SW3 EQ5) as (LOWg' & SUMg' & MODEg').
     
    assert (GH' : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m'
                    (LibBlkMap.bmap (d_blocks d') LBL') pv g').
    { split; [exact GZR'|]. split.
      - intros RM'. assert (RMg : gz_mode g = GZ_READ) by (rewrite <- MODEg'; exact RM').
        assert (NWg : gz_mode g <> GZ_WRITE) by (intros WMg; rewrite RMg in WMg; vm_compute in WMg; discriminate WMg).
        destruct (RN5 NWg) as [EQg _]. injection EQg as _ EQg'. rewrite EQg'.
        exact (GRD RMg).
      - exact HW'. }
    assert (ER' : GzRdErrno.erange (DslZlibS.zt_errno (d_t d'))).
    { rewrite EZ'. refine (GzWrErrno.gzputc_m_errno ZHooksD.G0 g pa cv (ZHooksS.gs0 d3) _ gh' _ EQR).
      pose proof (LR_ZTINV _ _ _ _ _ LR3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERZ3). exact ERZ3. }
    assert (ALN : 0 <= d_alloc_n d' < 2^31).
    { rewrite TKD, TKS. destruct AR3 as (_ & AR32 & _). unfold ARM_TICKS_MAX in AR32. clear - AN3 AR32 NTR. lia. }
    assert (SPR : ac_lo F <= GzArmCallP.gzarm_sp F <= GzArmCallP.gzarm_sp F)
      by (unfold GzArmCallP.gzarm_sp, ARM_STACK_S in *; lia).
    assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL3) pv g a -> in_block LBL3 a).
    { intros a [Ha|(b & k & Hb & _ & Hk & Hr)].
      - exists k0. split; [exact K0L | clear - Ha HA0 Hn0; lia].
      - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr]. }
    destruct (GzArmCallPf.minv_of_gz_call_post hp F d3 d' s s' m3 m' c3 LA3 LBL3 LBL' _ (GzArmCallP.gzarm_sp F) fc'
                AOK SPR NL3 GPOST XIN ZX ALN SO') as (NL' & PRC & MAG & FRM' & NDB'' & IDS'').
     
    cbn [snd] in RF.
    pose proof RF as (FB & nb & INCF & EB' & DH' & PERM' & NDB3 & FRESH).
    assert (NDL' : List.NoDup (map blk_id LBL')).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH') as ND. rewrite !map_app in ND.
      exact (nodup_app_r37 _ _ ND). }
    destruct (ZliftSRefileP.refile_lbl d3 d' FB nb LBL3 LBL' EB' LBR3 LRB' ND3 NDB' NDL' LK) as (NL & EL' & LRNB).
    destruct (GzRefileMachS.refile_mach hp F d3 d' s s' m3 m' c3 LA3 LBL3 LBL' (GzArmCallP.gzarm_sp F) fc' slot g g' 16
                AOK SPR NL3 GPOST SL HPG3 BIS PB3' ND3 LBR3 RF) as (M2 & M3).
    set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
    set (HS4 := set_nthN slot (d_h d') HE4).
    set (d4 := sd_h d' HS4).
    assert (ET' : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d3) (DslZlibS.zt_sys (d_t d')))
                                                 (DslZlibS.zt_errno (d_t d'))) by exact (f_equal d_t ZX).
    assert (EA' : d_arena d' = d_arena d3) by exact (f_equal d_arena ZX).
    assert (OB' : d_out_bytes d' = d_out_bytes d3) by exact (f_equal d_out_bytes ZX).
    assert (PC4 : d_pc d4 <= d_fe d4).
    { change (d_pc d4 <= d_fe d4) with (d_pc d' <= d_fe d'). rewrite ZX. exact (proj1 AR3). }
    assert (ALB : d_alloc_n d3 <= d_alloc_n d' <= d_alloc_n d3 + 16).
    { rewrite TKD, TKS. clear - NTR. lia. }
    assert (ZT4 : ZtInvU.ztinv d4).
    { pose proof (ztinv_t46 d3 (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) (LR_ZTINV _ _ _ _ _ LR3) ER') as ZT3.
      refine (ztinv_refile37 _ d4 slot HE4 ZT3 _ _ _ _ _).
      - change (d_t d4) with (d_t d'). rewrite ET'. reflexivity.
      - change (d_h d4) with HS4. unfold HS4. rewrite DH'. reflexivity.
      - intros z ds H. unfold HE4 in H. discriminate H.
      - intros z st0 H. unfold HE4 in H. discriminate H.
      - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
        unfold HE4. cbn [h_n].
        pose proof (LR_ZTINV _ _ _ _ _ LR3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
        destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right]; (split; [rewrite MODEg'; exact MM | exact NN]). }
    assert (LR4 : librep m' d4 (pws c3) LA3 LBL').
    { refine (LR_REFILE_GZ m3 m' d3 d4 (pws c3) LA3 LBL3 LBL' slot g g' (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d'))
                FB nb NL LR3 SL HPG3 _ _ _ INCF _ EL' LRNB ND3 _ _ ZT4 _ M2 M3).
      - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH', EN. reflexivity.
      - change (d_t d4) with (d_t d'). exact ET'.
      - change (d_arena d4) with (d_arena d'). exact EA'.
      - change (d_blocks d4) with (d_blocks d'). exact EB'.
      - change (d_blocks d4) with (d_blocks d'). exact NDB'.
      - change (d_blocks d4) with (d_blocks d'). change (d_h d4) with HS4.
        unfold HS4, HE4. rewrite DH'. unfold ZliftSRefileP.gz_refile_h in PERM'. rewrite EN in PERM'. exact PERM'.
      - exact GH'. }
     
    pose proof NL' as (V' & REL' & WF' & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
    pose proof WF' as WF'0. destruct WF'0 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL' WH' _ _ _ _].
    assert (HSR' : hs_rel hp (d_h d') (mv_h c3)).
    { pose proof REL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & _ & H & _). exact H. }
    assert (EN' : nthN slot (d_h d') h_empty = e) by (rewrite DH'; exact EN).
    assert (HSR4 : hs_rel hp HS4 (mv_h c3)).
    { unfold HS4. rewrite set_nthN_set_nth. apply (hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR').
      intros [[k p] n] HR. rewrite <- nthN_nth, EN' in HR. unfold HE4. cbn in HR |- *.
      destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ.
      split; [rewrite Hk; exact EK|]. split; [apply LR_HP_SOME; clear - PNZ Hp; lia|]. split; [exact Hp | exact Hn]. }
    assert (WF4 : vm_wf d4).
    { apply vm_wf_sd_h37; [exact WF' | unfold HS4; rewrite length_set_nthN; exact WHL' |].
      unfold HS4. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WH' |].
      assert (EIN' : In e (d_h d')) by (rewrite DH'; exact EIN).
      pose proof (proj1 (Forall_forall _ _) WH' e EIN') as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
      cbn [h_kind h_n]. rewrite <- EK. split; [exact W1 | exact W2]. }
    

    assert (SS' : d_steps d' = d_steps d3) by exact (f_equal d_steps ZX).
    assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS4)) h_empty) = Some (ZO_gz g0) ->
                    GzBoundS.gz_runU (d_steps (sd_h d' HS4)) g0).
    { intros i g0 Hi Hg0. change (d_h (sd_h d' HS4)) with HS4 in Hg0. change (d_steps (sd_h d' HS4)) with (d_steps d').
      rewrite SS', DS3. unfold HS4 in Hg0. rewrite set_nthN_set_nth, nthN_nth in Hg0.
      destruct (N.eq_dec i slot) as [->|NE].
      - rewrite nth_set_nth_same in Hg0 by (rewrite WHL'; clear - SL; lia).
        unfold HE4 in Hg0. cbn [h_p] in Hg0. injection Hg0 as <-.
        replace (d_steps d) with (d_steps d - 1 + 1) by lia.
        apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [lia| exact RUNg| exact LOWg'| unfold GzBoundS.GZ_STEP; lia].
      - rewrite nth_set_nth_other in Hg0 by (intros HH; apply NE; apply N2Nat.inj; exact HH).
        rewrite <- nthN_nth, DH' in Hg0. rewrite <- DS3. exact (GB3b i g0 Hi Hg0). }
    pose proof (minvnl_hstore37 hp F d' HS4 s' m' m' c3 LA3 LBL' _ [] AOK NL' (munch_refl [] m') (wmono_refl psegsS m') MEMI'
                  (Forall_nil _) (vm_rel_sd_h37 _ _ _ _ _ _ REL' HSR4) WF4 GB4) as NL4.
    assert (MC4 : MemInvSc librep hp F d4 s' m' c3) by (apply MemInvSc_NL; exists LA3, LBL'; split; [exact NL4 | exact LR4]).
     
    apply PA_fr_lib.implM_prefix'.
    replace (ret_pc (Z_to_bv 64 S46_RET_PUTC)) with (Z_to_bv 64 S46_RET_PUTC)
      by (apply bv_eq; vm_compute; reflexivity).
    assert (LOC' : rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply DrvAgree.rw_cells_magree; [exact MAG | exact LOC3 |]. intros a Ha. unfold GzArmCallP.gzarm_sp. clear - Ha. lia. }
    eapply (seg46_err _ (ac_sp F - S_DS_FRAME) loc m'); [exact LOC' | exact MI' |].
    intros m4 C4a C112 MU4 WM4 MI4.
     
    pose proof (gzrep_cells37 GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' _ pv g' GZR')
      as (CM' & CS' & CW' & CE' & (ma' & CMSG') & BIS' & P0' & P248' & GRG' & GMODE').
    pose proof GRG' as (_ & _ & RMODE' & _ & RSIZE' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RERR' & _ & _).
    assert (TRH : forall A cs, rw_cells psegsS m' A cs -> A + Z.of_nat (cells_size cs) <= pv + 248 -> rw_cells psegsS m4 A cs).
    { intros A cs H H2. eapply rw_cells_transport; [exact H | exact MU4 | exact WM4 |].
      cbn [disjoint_from]. split; [| exact I]. left. clear - H2 PVA SPA. lia. }
    assert (STT : GzqLeaf.gzerror_stores pv (gz_mode g') (ac_sp F - S_DS_FRAME + 112) = true).
    { unfold GzqLeaf.gzerror_stores, GzqLeaf.gz_mode_ok.
      rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - POS; lia).
      rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) by (clear - SPA AL; lia).
      destruct GMODE' as [E0|E0]; rewrite E0; reflexivity. }
     
    eapply (GZE _ pv (ac_sp F - S_DS_FRAME + 112) (gz_mode g') (gz_err g') (ma' mod 2^64) m4).
    + exact MI4.
    + right. unfold GzqLeaf.gzerror_cells.
      split; [clear - POS; lia|]. split; [exact P248'|]. split; [exact RMODE'|]. split; [exact RERR'|].
      split; [apply Z.mod_pos_bound; lia|].
      split; [exact (TRH _ _ CM' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
      split; [exact (TRH _ _ CE' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
      rewrite Z_to_bv_mod64.
      exact (TRH _ _ CMSG' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia)).
    + right. split; [clear - SPA AL; lia|].
      split; [clear - SPH; unfold S_TR_FRAME, S_DS_FRAME in *; lia|].
      split; [exists (Z_to_bv 64 0); exact C112|]. right. clear - PVA SPA. lia.
    + intros w11 w12 w13 HNS. exfalso. rewrite STT in HNS. discriminate HNS.
    + intros m5 w11 w12 w13 HS CQ MU5 WM5 MI5.
       
      replace (ret_pc (Z_to_bv 64 S46_RET_GZERR)) with (Z_to_bv 64 S46_RET_GZERR) by (apply bv_eq; vm_compute; reflexivity).
      eapply (seg46_note _ (ac_sp F - S_DS_FRAME) (gz_err g') m5); [exact CQ |].
      apply evt_done. cbv beta.
       
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      change (sd_h d' (set_nthN slot (d_h d') HE4)) with d4.
       
      assert (MU45 : munch [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] m4 m5).
      { intros x [Hx _]. apply MU5. split; [clear - Hx; lia | exact I]. }
      pose proof (munch_trans _ _ _ _ MU4 MU45) as MU35.
      pose proof (wmono_trans psegsS _ _ _ WM4 WM5) as WM35.
      assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c3).
      { unfold VAT in *. eapply rw_cells_transport; [exact V' | exact MU35 | exact WM35 |]. rewrite vcells_size.
        cbn [disjoint_from]. split; [| exact I]. right. clear - A16. unfold S_V_OFF, S_DS_FRAME. lia. }
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsS m' _ (ac_sp F - S_DS_FRAME + 112) _ ST'
                    ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SA SBC].
        destruct (stk_split psegsS m' _ (ac_sp F - S_DS_FRAME + 116) _ SBC
                    ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [_ SC].
        pose proof (stk_of_rw_cells psegsS m5 _ _ CQ) as SB5.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SB5.
        replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in SB5 by (clear; lia).
        eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 112)); [| | clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
        - eapply stk_transport_disjoint; [exact SA | exact MU35 | exact WM35 |].
          cbn [disjoint_from]. split; [| exact I]. left. clear; lia.
        - eapply (stk_merge psegsS m5 _ (ac_sp F - S_DS_FRAME + 116)); [exact SB5 | |
                                                                      clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
          eapply stk_transport_disjoint; [exact SC | exact MU35 | exact WM35 |].
          cbn [disjoint_from]. split; [| exact I]. right. clear; lia. }
      assert (MC5 : MemInvSc librep hp F d4 s' m5 c3).
      { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F _ _ s' m' m5
                  [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] c3 c3
                  AOK MC4 MU35 WM35 _ MI5 ST5 V5 (vm_rel_sd_h37 _ _ _ _ _ _ REL' HSR4) WF4
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)).
        unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil]. cbn.
        clear - ARS. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia. }
       
      assert (FR5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME)
                      [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]).
      { apply (rw_cells_mid_set37 m4 m5 _ [CB 112 (firstn 112 loc)] (C4 (Z_to_bv 64 0)) (C4 (Z_to_bv 64 (gz_err g')))
                 [CB 116 (skipn 116 loc)] [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)]);
          [exact C4a | exact MU45 | exact WM5 | | | exact CQ | reflexivity];
          cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; split; try exact I;
          clear - A16; lia. }
      change (DslBytes.s "gz_putc c=" ++ sdecZ cv ++ DslBytes.s " rc=" ++ sdecZ r ++ DslBytes.s " err="
              ++ sdecZ (GzPutArmsS.gz_errS g') ++ [10]) with (line46 cv r (gz_err g')).
      assert (CVR' : -2^31 <= cv < 2^31) by (clear - CVR; lia).
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - S_DS_FRAME) _ s' m5 c3 FMT46 (line46 cv r (gz_err g'))
                  [PA_i cv; PA_i r; PA_i (gz_err g')] AddrPS.a_dsl_step_46 []
                  [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]);
          first [ exact AOK | exact MC5 | exact FR5 | exact FRM'
                | (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold S_DS_FRAME; clear; lia)
                | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
                | (clear; lia)
                | (clear - ARS; unfold ARM_STACK_S, S_DS_FRAME, S_VNOTE_DEPTH in *; lia)
                | (apply bytes_at_nil; clear - SPA SPH AL; unfold S_TR_FRAME, S_DS_FRAME in *; lia)
                | (match goal with |- note_siteGS.fmt_static_S _ _ = true => vm_compute; reflexivity end)
                | (match goal with |- note_siteGS.args_static_S _ _ => idtac end;
                   cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app];
                   split; [split; [clear - CVR'; lia | rewrite unsigned_lit_wrap; apply mod64_mod32_37] |];
                   split; [split; [clear - RVR; lia | rewrite unsigned_lit_wrap; apply mod64_mod32_37] |];
                   split; [| exact I]; split; [exact RERR' |];
                   rewrite F_fmt_fp_lib.sx32_lit by exact RERR'; rewrite Z_to_bv_unsigned; apply mod64_mod32_37)
                | (apply line46_renders; [clear - CVR'; lia | clear - RVR; lia | exact RERR'])
                | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                | apply line46_len | apply line46_bytes
                | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF, S_DS_FRAME;
                   clear; lia)
                | (match goal with |- d_out_bytes ?x + 239 < 2^63 => change (d_out_bytes x) with (d_out_bytes d') end;
                   rewrite OB'; assert (DO3 : d_out_bytes d3 = d_out_bytes d) by (rewrite KOB, D1E; destruct d; reflexivity);
                   rewrite DO3; clear - RM3; lia)
                | (match goal with |- ?G => idtac "S46_NOTE_LEFT" G end; fail 1) ]. }
       
      cbv beta. intros [] d5 st5 ms5 PO5.
      destruct PO5 as (o0 & o1 & o2 & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FRM6
                       & Ed5 & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed5, MC6. subst d5.
      apply implMD_ret.
      replace (ret_pc (Z_to_bv 64 S_T46_RET_NOTE)) with (Z_to_bv 64 S_T46_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
      eapply (s_t46_t1 _ r m6); [clear - RVR; lia |]. rewrite S_DEPI46_eq. apply evt_done.
      assert (MF4 : mf 16 d3 d4) by (exact (mf_zexit46 d3 d' HS4 16 ZX ALB (proj1 AR3) ltac:(clear; lia))).
      pose proof (line46_len cv r (gz_err g')) as LL.
      unfold arm_postS. do 27 eexists.
      exists FR6, fc6, m6, (cells_bytes [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (gz_err g')); CB 116 (skipn 116 loc)]).
      split; [reflexivity|].
      split; [exact FRM6|].
      split; [match goal with |- context [if ?cc then _ else _] => destruct cc end; unfold DSL_OK, DSL_LIBERR; clear; lia|].
      split; [eexists; exact MC6|].
      split.
      {  
        assert (SVM : rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply DrvAgree.rw_cells_magree; [exact MAG | exact SV3 |]. intros a Ha.
          unfold GzArmCallP.gzarm_sp, S_DS_SAVES_OFF in *. clear - Ha. lia. }
        assert (SV5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply rw_cells_transport; [exact SVM | exact MU35 | exact WM35 |].
          cbn [disjoint_from]. split; [| exact I]. right. clear. unfold S_DS_SAVES_OFF. lia. }
        eapply (rw_cells_presS37 F (winVS F)); [exact SV5 | exact PR6 | unfold S_DS_SAVES_OFF; clear; lia |].
        intros q Hq X. rewrite cells_size_map_C8_46, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
        clear - Hq X; lia. }
      split.
      {  
        pose proof (rw_cells_merge37 _ _ _ FC6) as M. cbn [cells_size csize Nat.add] in M. exact M. }
      split.
      {  
        apply (PA_fr_lib.presS_trans F (winArmS F) m m3 m6); [exact PRA3|].
        apply (PA_fr_lib.presS_trans F (winArmS F) m3 m' m6); [exact PRC|].
        apply (PA_fr_lib.presS_trans F (winArmS F) m' m5 m6).
        + eapply (presS_win37 F (winArmS F) s' (LA3 ++ LBL') _ m' m5); [exact HP' | exact SPA | exact MU35 | exact WM35 |].
          apply Forall_cons; [| apply Forall_nil]. cbn. intros a Ha.
          split; [right; unfold winDS, S_DS_SAVES_OFF; clear - Ha; lia | clear - Ha; lia].
        + eapply presS_mono46; [exact PR6 | intros a Ha; left; exact Ha]. }
       
      pose proof (mf_trans 0 16 _ _ _ MF3 MF4 ltac:(clear; lia) ltac:(clear; lia)) as MF5.
      pose proof (mf_trans _ 1 _ _ _ MF5 (PA_model.vnote_d_mf true (line46 cv r (gz_err g')) _ ltac:(clear - LL; lia) PC4)
                    ltac:(clear; lia) ltac:(clear; lia)) as MF6.
      exact (mf_arm_frame _ _ _ MF6 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia)).
  Qed.

  Theorem S_A46_proof : Seg_S_A46.S_A46_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK46 BKK46 GZE GZPUTC GZPUTC_LE GZPUTC_RUN HG0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM
              LR_ZTINV NOTE TW Z46.
    exact (arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 46%N arm46_x BK46 BKK46). Qed.
End ArmS46.
