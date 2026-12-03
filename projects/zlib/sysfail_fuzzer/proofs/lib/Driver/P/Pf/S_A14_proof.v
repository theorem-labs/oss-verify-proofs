(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib PA_minv P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zinl_grantO_r2 zinl_mallocO_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS new_stream_siteS kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zalloc_siteAS inflateInit2_siteOS inflateInit__siteOS note_siteGS
     note_msg_siteOS minvc_reframe_hS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A14_m S_A14_m2 S_A14_m3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A14.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A14_mid.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma cells_size_map_C8_14S : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.

 
Lemma zgrant_fields14 : forall (d : DS) p t,
  d_arena (zinl_mallocO_r2.zgrant d p t) = (p, t) :: d_arena d /\ d_h (zinl_mallocO_r2.zgrant d p t) = d_h d
  /\ d_t (zinl_mallocO_r2.zgrant d p t) = d_t d /\ d_blocks (zinl_mallocO_r2.zgrant d p t) = d_blocks d
  /\ d_prog (zinl_mallocO_r2.zgrant d p t) = d_prog d /\ d_cfg (zinl_mallocO_r2.zgrant d p t) = d_cfg d
  /\ d_sched32 (zinl_mallocO_r2.zgrant d p t) = d_sched32 d /\ d_alloc_n (zinl_mallocO_r2.zgrant d p t) = d_alloc_n d
  /\ d_live (zinl_mallocO_r2.zgrant d p t) = d_live d + t /\ d_pc (zinl_mallocO_r2.zgrant d p t) = d_pc d
  /\ d_fe (zinl_mallocO_r2.zgrant d p t) = d_fe d /\ d_out_bytes (zinl_mallocO_r2.zgrant d p t) = d_out_bytes d
  /\ d_rng (zinl_mallocO_r2.zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zinl_mallocO_r2.zgrant. destruct d; cbn. repeat split; reflexivity. Qed.

Lemma zgrant_mf14 : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zinl_mallocO_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold zinl_mallocO_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma zgrant_dinv14 : forall (d : DS) p t, dinv d -> vm_wf (zinl_mallocO_r2.zgrant d p t) -> 16 <= t <= 16 + 65536 ->
  dinv (zinl_mallocO_r2.zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; [exact W'| | | exact H0| exact HB| exact HI].
  - change (d_live (zinl_mallocO_r2.zgrant d p t)) with (d_live d + t).
    change (d_arena (zinl_mallocO_r2.zgrant d p t)) with ((p, t) :: d_arena d). rewrite L.
    change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - change (d_arena (zinl_mallocO_r2.zgrant d p t)) with ((p, t) :: d_arena d). constructor; [cbn; lia| exact A].
Qed.

 
Lemma vm_wf_init14 : forall (d : DS) bl a, vm_wf d -> d_alloc_n d <= a -> a < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) a).
Proof. intros d bl a W L H. destruct W; constructor; cbn; try assumption; lia. Qed.

Lemma mf_init14 : forall (d : DS) bl a, d_pc d <= d_fe d ->
  d_alloc_n d <= a <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS ->
  mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS d (sd_alloc_n (sd_blocks d bl) a).
Proof.
  intros d bl a PF A. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.

Lemma nodup_app14 {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

 
Lemma u8_one14 : forall (v : vmc) (P : list byte), mv_frame_end v <= mv_pc v + 1 -> u8_val (set_pc v (u8_pc v)) P = 0.
Proof.
  intros v P L. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - destruct (S_A14_m.u8_at14 v P (mv_pc v) eq_refl LT) as [_ P1].
    exact (proj1 (S_A14_m.u8_end14 (set_pc v (u8_pc v)) P (mv_pc v + 1) P1 L)).
  - destruct (S_A14_m.u8_end14 v P (mv_pc v) eq_refl GE) as [_ P1].
    exact (proj1 (S_A14_m.u8_end14 (set_pc v (u8_pc v)) P (mv_pc v) P1 GE)).
Qed.

 
Lemma dinv_init14 : forall (d : DS) nb a, dinv d -> d_alloc_n d <= a -> a < 2^31 ->
  (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < a) -> List.NoDup (map fst nb) ->
  dinv (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) a).
Proof.
  intros d nb a DI LA HA NB ND5.
  assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
  { intros b x Hb Hx E. pose proof (NB b Hb) as Rb. destruct (di_ids _ DI) as [FI _].
    pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
  destruct DI as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
  - apply vm_wf_init14; [exact W| exact LA| exact HA].
  - split.
    + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (NB (fst x) (in_map _ _ _ Hx)); lia|].
      eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
    + rewrite map_app. apply nodup_app14; [exact ND5| exact ND|].
      intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex).
Qed.

Section ArmS14.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.                                      
  Hypothesis LR_VM : LR_VM_lawS librep.                                            
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.                                
  Hypothesis DSL_FLAG : flag_siteS.P_dsl_flag_S_stmt.                              
  Hypothesis ZALLOC : zalloc_siteAS.zalloc_siteAS_stmt librep hp.                  
  Hypothesis NEW_STREAM : new_stream_siteS.new_stream_siteS_stmt librep hp.        
  Hypothesis INIT2 : inflateInit2_siteOS.inflateInit2_siteOS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis INIT_ : inflateInit__siteOS.inflateInit__siteOS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.                                     
  Hypothesis NOTE_G : note_siteGS.note_siteGS_stmt.                                
  Hypothesis NOTE_MSG : note_msg_siteOS.note_msg_siteOS_stmt.                      
  Hypothesis KILL_S : kill_stmtS.KILL_S_stmt KD KI KG librep hp.                   
  Hypothesis HPUT_S : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.    
  Hypothesis Z14S : zstepS 14%N = ZArmsGen.op_inf_new raw_malloc raw_free ps_so set_so_ps.    
   
  Hypothesis BK14S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 14%N.
  Hypothesis BKK14S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 14%N.

  Theorem inf_new_coreS : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 14%N.
  Proof using LR_FRAME LR_VM LR_FA_READY DSL_FLAG ZALLOC NEW_STREAM INIT2 INIT_ TW NOTE_G NOTE_MSG KILL_S HPUT_S Z14S.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR EXK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_S, S_DS_FRAME in ARS. unfold S_TR_FRAME in ATR.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 14%N d) with (zstepS 14%N d).
    rewrite Z14S. unfold ZArmsGen.op_inf_new.
    rewrite <- S_A14_m.S_N14_ENTRY_arm. try unfold wz in *.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof (PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegsS m (mv_prog c) P) by (rewrite E1; exact PAY).
     
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 8)); [intros st0; apply A26D.dsl_choice_run|].
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 5)); [intros st0; apply A26D.dsl_choice_run|].
    pose proof (S_A14_m3.choices2_simS hp (ac_pay F) (ac_cfg F) d c REL WF) as (REL2 & WF2 & DK2 & PS2 & WBE & WBR).
    change (to_bytes (d_prog d)) with P in WBE, WBR.
    set (d2 := snd (A26D.choiceD 5 (snd (A26D.choiceD 8 d)))) in *.
    set (c2 := set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) in *.
     
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (FV & REL3 & WF3 & DK3).
    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    set (pl := fst (PA_model.flagD d2)) in *. set (d3 := snd (PA_model.flagD d2)) in *.
    assert (DI3 : dinv d3) by exact (PA_model.flagD_dinv d2 (PA_model.prstep_dinv d d2 PS2 RM1 DI)).
     
    assert (SPD16 : (ac_sp F - S_DS_FRAME) mod 16 = 0) by (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    assert (NSD : (new_stream_siteS.NEW_STREAM_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in NSD.
     
    apply PA_fr_lib.implM_prefix'.
    assert (MF2 : mf 0 d d2) by exact (PA_model.prstep_mf d d2 PS2 RM1).
    assert (DST2 : d_steps d2 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame 0 d d2 MF2 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK2 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MF3 : mf 0 d2 d3) by exact (PA_model.flagD_mf d2 (PA_model.mf_pcfe _ _ _ MF2)).
    assert (DST3 : d_steps d3 = d_steps d2)
      by exact (af_steps _ _ (mf_arm_frame 0 d2 d3 MF3 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK3 as (KP3 & KC3 & KFE3 & KH3 & KT3 & KA3 & KB3 & KS3 & KN3 & KOB3 & KOW3 & KDG3 & KTE3).
    assert (MF03 : mf (0 + 0) d d3) by (eapply mf_trans; [exact MF2| exact MF3| lia..]).
    

    match goal with |- evt psegsS ?Q _ =>
      assert (ST23 : forall (m2 : mem) (wbm : Z) (x11 x12 x13 x14 : word),
        wbm = S_A14_m3.wi_wbS c P ->
        MemInvSc librep hp F d3 st m2 (P_aflag.flag_vmc c2 P) ->
        rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
        rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
        presS F (winArmS F) m m2 ->
        evt psegsS Q (MS (mkR (Z_to_bv 64 S_A14_m.S_N14_RET_NEW) (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F))
                             (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 (ac_sp F + S_V_OFF))
                             x11 x12 x13 x14 a5 a6 a7 (Z_to_bv 64 (Z.b2z pl)) (Z_to_bv 64 wbm) (Z_to_bv 64 (u8_val c P mod 8))
                             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       FR (Z_to_bv 64 S_A14_m.S_N14_NEW) fc None m2 (seg_rom psegsS)))
    end.
    { intros m2 wbm z11' y12 y13 y14 WBM MC3 SV2 LOC2 PRA2. set (c3 := P_aflag.flag_vmc c2 P) in *.
      apply evt_done.
       
      assert (FAR : rw_cells psegsS m2 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
      { pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & _ & _ & LR3 & _). exact (LR_FA_READY _ _ _ _ _ LR3). }
      eapply implMD_bind.
      { eapply (NEW_STREAM ZALLOC F d3 st m2 c3 (ac_sp F - S_DS_FRAME) FR fc);
          first [ exact AOK| exact MC3| exact DI3| exact FAR| exact FRM| exact SPD16
                | (unfold S_DS_FRAME in *; lia)
                | (unfold S_A14_m.S_N14_RET_NEW; vm_compute; reflexivity)
                ]. }
      cbv beta. intros ok d4 st4 ms4 PO4.
      destruct PO4 as (q0 & q1 & q2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & m3 & -> & SO4 & KEEP4 & PR4 & RES4).
      rewrite (ret_pc_even S_A14_m.S_N14_RET_NEW) by (unfold S_A14_m.S_N14_RET_NEW; cbn; lia).
      destruct ok.
      2: {  
        destruct RES4 as (ED4 & A0 & MC4). subst d4. rewrite A0. cbn [negb].
        apply PA_fr_lib.implM_prefix'.
        eapply (S_A14_m.n14_s2 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) 0 (Z.b2z pl) _ m3 FR fc);
          [lia| destruct pl; cbn; lia| | intros PN; exfalso; apply PN; reflexivity| intros PN; exfalso; apply PN; reflexivity].
        intros _. apply evt_done. cbn beta iota zeta.
        apply implMD_ret. apply evt_done.
        unfold arm_postS.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c3; exact MC4|].
        split; [apply KEEP4; [exact SV2| unfold S_DS_FRAME, S_DS_SAVES_OFF in *; lia| rewrite cells_size_map_C8_14S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *; lia]|].
        split; [apply KEEP4; [exact LOC2| unfold S_DS_FRAME in *; lia| cbn; unfold S_DS_FRAME, S_V_OFF in *; lia]|].
        split.
        { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply P_fr_lib.presS_mono; [| exact PR4]. intros a Ha. left. exact Ha. }
        eapply mf_arm_frame; [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
       
      destruct RES4 as (p & A & ED4 & A0 & RB & LIVE & MC4 & FZ). rewrite A0. cbn [negb].
       
      pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & _).
      assert (DI4 : dinv d4) by (rewrite ED4; apply zgrant_dinv14; [exact DI3| rewrite <- ED4; exact WF4| lia]).
      pose proof (zgrant_fields14 d3 p (16 + 112)) as (EAR4 & EH4 & ET4 & EB4 & EP4 & EC4 & ES4 & EN4 & EL4 & EPC4 & EFE4 & EOB4 & ERNG4).
      rewrite <- ED4 in EAR4, EH4, ET4, EB4, EP4, EC4, ES4, EN4, EL4, EPC4, EFE4, EOB4, ERNG4.
      assert (FZ' : rw_cells psegsS m3 (A + 16) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.fresh_zstream_cells').
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.fresh_zstream_cells',
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.P_FA_ZALLOC_HOOK'',
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.P_FA_ZFREE_HOOK''. exact FZ. }
      assert (FR3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) (CB 232 loc :: map C8 sv)).
      { apply (proj2 (rw_cells_app psegsS _ _ [CB 232 loc] _)). split.
        - apply KEEP4; [exact LOC2| unfold S_DS_FRAME in *; lia| cbn; unfold S_DS_FRAME, S_V_OFF in *; lia].
        - cbn [cells_size csize Nat.add]. change (Z.of_nat 232) with 232.
          replace (ac_sp F - S_DS_FRAME + 232) with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) by (unfold S_DS_SAVES_OFF; lia).
          apply KEEP4; [exact SV2| unfold S_DS_FRAME, S_DS_SAVES_OFF in *; lia
                       | rewrite cells_size_map_C8_14S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *; lia]. }
      assert (FSZ3 : ac_sp F - S_DS_FRAME <= ac_sp F - S_DS_FRAME + Z.of_nat (cells_size (CB 232 loc :: map C8 sv)) <= ac_sp F).
      { cbn [cells_size csize]. rewrite cells_size_map_C8_14S, LSV. unfold S_DS_FRAME. lia. }
      assert (I2D : (inflateInit2_siteOS.INFLATEINIT2_DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in I2D.
       
      assert (SPLO : ac_lo F + inflateInit2_siteOS.INFLATEINIT2_DEPTH_S <= ac_sp F - S_DS_FRAME)
        by (clear - ALO ARS I2D; unfold S_DS_FRAME in *; lia).
      assert (SPLE : ac_sp F - S_DS_FRAME <= ac_sp F - S_DS_FRAME) by apply Z.le_refl.
      assert (AN0 : 0 <= d_alloc_n d4) by exact (proj1 (vw_alloc_n _ (di_wf _ DI4))).
      assert (ANB : d_alloc_n d4 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS < 2^31)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS in *; rewrite EN4, KN3, KN; lia).
      assert (EA4' : exists (pp : bptr) (tl : list (bptr * Z)), d_arena d4 = (pp, 128) :: tl) by (exists p, (d_arena d3); exact EAR4).
      assert (PVA : A + 16 = mv_arena (zinl_grantO_r2.zgrow_c c3 A 128) + 16) by (unfold zinl_grantO_r2.zgrow_c; vmcbn; reflexivity).
      assert (SZ' : Z_to_bv 64 112 = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZSTRM_SIZE')
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZSTRM_SIZE'; reflexivity).
      apply PA_fr_lib.implM_prefix'.
      destruct pl eqn:PLE.
      +  
        eapply (S_A14_m.n14_s2 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) (A + 16) 1 _ m3 FR fc);
          [clear - RB AH; unfold rblock_range in RB; lia| lia| intros P0; exfalso; clear - RB P0; unfold rblock_range in RB; lia
          | | intros _ L0; exfalso; discriminate L0].
        intros PN LN.
        apply evt_done. cbn beta iota zeta.
        assert (RAE1 : bv_unsigned (Z_to_bv 64 S_A14_m.S_N14_RET_I1) mod 2 = 0)
          by (unfold S_A14_m.S_N14_RET_I1; rewrite unsigned_lit by lia; reflexivity).
        assert (I1D : (inflateInit__siteOS.INFLATEINIT__DEPTH_S <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in I1D.
        assert (SPLO1 : ac_lo F + inflateInit__siteOS.INFLATEINIT__DEPTH_S <= ac_sp F - S_DS_FRAME)
          by (clear - ALO ARS I1D; unfold S_DS_FRAME in *; lia).
        assert (VER1 : Z_to_bv 64 S_A14_m.S_N14_VERSION = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.P_ZLIB_VERSION_STR')
          by reflexivity.
        eapply implMD_bind.
        { eapply (INIT_ F d4 st4 m3 (zinl_grantO_r2.zgrow_c c3 A 128) (A + 16) (ac_sp F - S_DS_FRAME) (CB 232 loc :: map C8 sv));
            first [ exact AOK| exact MC4| exact DI4| exact FR3| exact FSZ3| exact FRM| exact FZ'| exact SPD16| exact SPLO1| exact SPLE
                  | exact (vw_sched32 _ (di_wf _ DI4))| exact (vw_cfg _ (di_wf _ DI4))| exact (di_ids _ DI4)| exact AN0| exact ANB
                  | exact EA4'| exact PVA| exact RAE1| exact SZ'| exact VER1| exact eq_refl
                  ]. }
        cbv beta. intros [os zr] d5 st5 ms5 PO5.
        destruct PO5 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & nb & -> & FRM5 & RC5
                         & ED5 & AN5 & NB5 & ND5 & PR5 & FRAME5 & OS5).
        rewrite (ret_pc_even S_A14_m.S_N14_RET_I1) by (unfold S_A14_m.S_N14_RET_I1; cbn; lia).
        apply PA_fr_lib.implM_prefix'.
        eapply S_A14_m.n14_s3a.
        apply evt_done.
         
        pose proof ANB as ANB'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS in AN5, ANB'.
        assert (DI5 : dinv d5)
          by (rewrite ED5; apply dinv_init14; [exact DI4| clear - AN5; lia| clear - AN5 ANB'; lia| exact NB5| exact ND5]).
        destruct (proj1 (rw_cells_app psegsS _ _ [CB 232 loc] _) FRAME5) as [LOC5 SV5].
        cbn [cells_size csize Nat.add] in SV5. change (Z.of_nat 232) with 232 in SV5.
        replace (ac_sp F - S_DS_FRAME + 232) with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) in SV5 by (unfold S_DS_SAVES_OFF; lia).
        assert (PRA5 : presS F (winArmS F) m m5).
        { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans.
          - eapply P_fr_lib.presS_mono; [| exact PR4]. intros a Ha. left. exact Ha.
          - eapply P_fr_lib.presS_mono; [| exact PR5]. intros a []. }
        pose proof (PA_model.mf_pcfe _ _ _ MF3) as PCFE3.
        assert (MF34 : mf 0 d3 d4) by (rewrite ED4; apply zgrant_mf14; exact PCFE3).
        assert (MF45 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS d4 d5).
        { pose proof (PA_model.mf_pcfe _ _ _ MF34) as PCFE4. rewrite ED5. apply mf_init14; [exact PCFE4|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS. clear - AN5. lia. }
        assert (MF05 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS d d5).
        { eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia..]| exact MF45| ..]| ];
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; lia. }
        eapply S_A14_mid.S_A14_mid;
          first [ exact LR_FRAME| exact LR_VM| exact TW| exact NOTE_G| exact NOTE_MSG| exact KILL_S| exact HPUT_S| exact EXK
                | exact AOK| exact ROOM| exact DI5| exact LSV| exact FRM5| exact SV5| exact LOC5| exact PRA5| exact MF05| exact RC5
                | exact OS5
                | (destruct os as [ist|]; [exact OS5| destruct OS5 as (RN & _ & MN & XN); split; [exact RN| split; [exact MN| exact XN]]])
                | (clear - LN; lia)
                | (right; reflexivity)
                | (exists A; split; [reflexivity| exact RB])
                | (clear - RB AH; unfold rblock_range in RB; lia)
                ].
      +  
        eapply (S_A14_m.n14_s2 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) (A + 16) 0 _ m3 FR fc);
          [clear - RB AH; unfold rblock_range in RB; lia| lia| intros P0; exfalso; clear - RB P0; unfold rblock_range in RB; lia
          | intros _ L0; exfalso; apply L0; reflexivity| ].
        intros PN LN.
        rewrite WBM, <- WBE.    
        apply evt_done. cbn beta iota zeta.
        assert (WBR2 : -2^31 <= ZArmsGen.iwb_of (8 + Z.of_N (fst (A26D.choiceD 8 d))) (fst (A26D.choiceD 5 (snd (A26D.choiceD 8 d)))) < 2^31)
          by (rewrite WBE; clear - WBR; lia).
        assert (RAE : bv_unsigned (Z_to_bv 64 S_A14_m.S_N14_RET_I2) mod 2 = 0)
          by (unfold S_A14_m.S_N14_RET_I2; rewrite unsigned_lit by lia; reflexivity).
        assert (VER : Z_to_bv 64 S_A14_m.S_N14_VERSION = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.P_ZLIB_VERSION_STR')
          by reflexivity.
        eapply implMD_bind.
        { eapply (INIT2 F d4 st4 m3 (zinl_grantO_r2.zgrow_c c3 A 128) (A + 16) _ (ac_sp F - S_DS_FRAME) (CB 232 loc :: map C8 sv));
            first [ exact AOK| exact MC4| exact DI4| exact FR3| exact FSZ3| exact FRM| exact FZ'| exact SPD16| exact SPLO| exact SPLE
                  | exact (vw_sched32 _ (di_wf _ DI4))| exact (vw_cfg _ (di_wf _ DI4))| exact (di_ids _ DI4)| exact AN0| exact ANB
                  | exact EA4'| exact PVA| exact WBR2| exact RAE| exact SZ'| exact VER| exact eq_refl
                  ]. }
        cbv beta. intros [os zr] d5 st5 ms5 PO5.
        destruct PO5 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & nb & -> & FRM5 & RC5
                         & ED5 & AN5 & NB5 & ND5 & PR5 & FRAME5 & OS5).
        rewrite (ret_pc_even S_A14_m.S_N14_RET_I2) by (unfold S_A14_m.S_N14_RET_I2; cbn; lia).
        apply PA_fr_lib.implM_prefix'.
        eapply S_A14_m.n14_s3b.
        apply evt_done.
         
        pose proof ANB as ANB'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS in AN5, ANB'.
        assert (DI5 : dinv d5)
          by (rewrite ED5; apply dinv_init14; [exact DI4| clear - AN5; lia| clear - AN5 ANB'; lia| exact NB5| exact ND5]).
        destruct (proj1 (rw_cells_app psegsS _ _ [CB 232 loc] _) FRAME5) as [LOC5 SV5].
        cbn [cells_size csize Nat.add] in SV5. change (Z.of_nat 232) with 232 in SV5.
        replace (ac_sp F - S_DS_FRAME + 232) with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) in SV5 by (unfold S_DS_SAVES_OFF; lia).
        assert (PRA5 : presS F (winArmS F) m m5).
        { eapply PA_fr_lib.presS_trans; [exact PRA2|]. eapply PA_fr_lib.presS_trans.
          - eapply P_fr_lib.presS_mono; [| exact PR4]. intros a Ha. left. exact Ha.
          - eapply P_fr_lib.presS_mono; [| exact PR5]. intros a []. }
        pose proof (PA_model.mf_pcfe _ _ _ MF3) as PCFE3.
        assert (MF34 : mf 0 d3 d4) by (rewrite ED4; apply zgrant_mf14; exact PCFE3).
        assert (MF45 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS d4 d5).
        { pose proof (PA_model.mf_pcfe _ _ _ MF34) as PCFE4. rewrite ED5. apply mf_init14; [exact PCFE4|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS. clear - AN5. lia. }
        assert (MF05 : mf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS d d5).
        { eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia..]| exact MF45| ..]| ];
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.ZI_TICKS; lia. }
        eapply S_A14_mid.S_A14_mid;
          first [ exact LR_FRAME| exact LR_VM| exact TW| exact NOTE_G| exact NOTE_MSG| exact KILL_S| exact HPUT_S| exact EXK
                | exact AOK| exact ROOM| exact DI5| exact LSV| exact FRM5| exact SV5| exact LOC5| exact PRA5| exact MF05| exact RC5
                | exact OS5
                | (destruct os as [ist|]; [exact OS5| destruct OS5 as (RN & _ & MN & XN); split; [exact RN| split; [exact MN| exact XN]]])
                | (rewrite WBE; exact WBR)
                | (left; reflexivity)
                | (exists A; split; [reflexivity| exact RB])
                | (unfold rblock_range in RB; lia)
                ].
    }
    eapply (S_A14_m.n14_s0 _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) c P m FR fc); [exact V| exact PB| exact MEMI| exact PRE| |].
    -  
      intros m1 z11 z12 TWO V1 MI1 MU1 WM1.
       
      assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; unfold S_V_OFF in *; lia]).
      assert (MC1 : MemInvSc librep hp F d2 st m1 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d2 st m m1 _ c c2 AOK MC MU1 WM1);
          try first [exact MI1| exact ST1| exact V1| exact REL2| exact WF2| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                    | exact KS| exact KN| (rewrite DST2; apply Z.le_refl)
                    | (subst c2; vmcbn; reflexivity)].
        unfold PA_fr_lib.wbelow.
        apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
        apply Forall_nil. }
       
      pose proof MC1 as (LA1 & LBL1 & V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                         & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1' & AUX1 & GZ1).
      pose proof (PA_lib.u8_pre_ofA hp F d2 st m1 c2 LA1 LBL1 AOK V1' REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & PRE1 & _ & _).
      rewrite KP in PRE1. change (to_bytes (d_prog d)) with P in PRE1.
      pose proof REL1 as (F1 & _).
      assert (PB1 : u8ro psegsS m1 (mv_prog c2) P) by (rewrite F1; unfold u8ro; subst P; rewrite <- KP; exact PAY1).
      pose proof REL1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & EB1 & ENB1).
      assert (FOK : P_aflag.flag_ok c2).
      { pose proof (vw_bits _ WF1) as RB. pose proof (vw_nbits _ WF1) as RNB. unfold P_aflag.flag_ok. rewrite EB1, ENB1. lia. }
       
      eapply evt_cut.
      { eapply (DSL_FLAG (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) c2 P m1 FR fc); [exact V1| exact PB1| exact MI1| exact PRE1| exact FOK]. }
      cbv beta. intros ms2 (y1 & y11 & y12 & y13 & y14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
      rewrite (ret_pc_even S_A14_m.S_N14_RET_FLAG1) by (unfold S_A14_m.S_N14_RET_FLAG1; cbn; lia).
       
      rewrite KP in FV, REL3. change (to_bytes (d_prog d)) with P in FV, REL3. rewrite <- FV.
      set (c3 := P_aflag.flag_vmc c2 P) in *.
      assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; unfold S_V_OFF in *; lia]).
      assert (MC3 : MemInvSc librep hp F d3 st m2 c3).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m1 m2 _ c2 c3 AOK MC1 MU2 WM2);
          try first [exact MI2| exact ST2| exact V2| exact REL3| exact WF3| exact KA3| exact KH3| exact KT3| exact KB3| exact KP3| exact KC3
                    | exact KS3| exact KN3| (rewrite DST3; apply Z.le_refl)
                    | (subst c3; unfold P_aflag.flag_vmc; vmcbn; reflexivity)].
        unfold PA_fr_lib.wbelow.
        apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
        apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
        apply Forall_nil. }
       
      pose proof (Z.mod_pos_bound (u8_val c P) 8 eq_refl) as BS8.
      pose proof (Z.mod_pos_bound (u8_val (set_pc c (u8_pc c)) P) 5 eq_refl) as MD5.
      eapply (S_A14_m.n14_s1a _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) _ _ _ m2 FR fc); [exact BS8| exact MD5|].
      intros z11'.
       
      assert (SV2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [| exact MU2| exact WM2| cbn; rewrite cells_size_map_C8_14S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *; lia].
        eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| cbn; rewrite cells_size_map_C8_14S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *; lia]. }
      assert (LOC2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply rw_cells_transport; [| exact MU2| exact WM2| cbn; unfold S_DS_FRAME, S_V_OFF in *; lia].
        eapply rw_cells_transport; [exact LOC| exact MU1| exact WM1| cbn; unfold S_DS_FRAME, S_V_OFF in *; lia]. }
      assert (PRA2 : presS F (winArmS F) m m2).
      { eapply PA_fr_lib.presS_trans.
        - eapply (PA_minv.presS_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
          apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|]. apply PA_minv.wpres_nil.
        - eapply (PA_minv.presS_arm F st LA1 LBL1 m1 m2 _ []); [exact HP1| exact AOK| exact MU2| exact WM2| | intros iv []].
          apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
          apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|]. apply PA_minv.wpres_nil. }
      eapply ST23; [exact (S_A14_m3.wb14_wi c P)| exact MC3| exact SV2| exact LOC2| exact PRA2].
    -  
      intros m1 z11 z12 ONE V1 MI1 MU1 WM1.
      assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; unfold S_V_OFF in *; lia]).
      assert (MC1 : MemInvSc librep hp F d2 st m1 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d2 st m m1 _ c c2 AOK MC MU1 WM1);
          try first [exact MI1| exact ST1| exact V1| exact REL2| exact WF2| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                    | exact KS| exact KN| (rewrite DST2; apply Z.le_refl)
                    | (subst c2; vmcbn; reflexivity)].
        unfold PA_fr_lib.wbelow.
        apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
        apply Forall_nil. }
      pose proof MC1 as (LA1 & LBL1 & V1' & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                         & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1' & AUX1 & GZ1).
      pose proof (PA_lib.u8_pre_ofA hp F d2 st m1 c2 LA1 LBL1 AOK V1' REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & PRE1 & _ & _).
      rewrite KP in PRE1. change (to_bytes (d_prog d)) with P in PRE1.
      pose proof REL1 as (F1 & _).
      assert (PB1 : u8ro psegsS m1 (mv_prog c2) P) by (rewrite F1; unfold u8ro; subst P; rewrite <- KP; exact PAY1).
      pose proof REL1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & EB1 & ENB1).
      assert (FOK : P_aflag.flag_ok c2).
      { pose proof (vw_bits _ WF1) as RB. pose proof (vw_nbits _ WF1) as RNB. unfold P_aflag.flag_ok. rewrite EB1, ENB1. lia. }
      eapply evt_cut.
      { eapply (DSL_FLAG (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) c2 P m1 FR fc); [exact V1| exact PB1| exact MI1| exact PRE1| exact FOK]. }
      cbv beta. intros ms2 (y1 & y11 & y12 & y13 & y14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
      rewrite (ret_pc_even S_A14_m.S_N14_RET_FLAG2) by (unfold S_A14_m.S_N14_RET_FLAG2; cbn; lia).
      rewrite KP in FV, REL3. change (to_bytes (d_prog d)) with P in FV, REL3. rewrite <- FV.
      set (c3 := P_aflag.flag_vmc c2 P) in *.
      assert (ST2 : stk psegsS m2 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; unfold S_V_OFF in *; lia]).
      assert (MC3 : MemInvSc librep hp F d3 st m2 c3).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m1 m2 _ c2 c3 AOK MC1 MU2 WM2);
          try first [exact MI2| exact ST2| exact V2| exact REL3| exact WF3| exact KA3| exact KH3| exact KT3| exact KB3| exact KP3| exact KC3
                    | exact KS3| exact KN3| (rewrite DST3; apply Z.le_refl)
                    | (subst c3; unfold P_aflag.flag_vmc; vmcbn; reflexivity)].
        unfold PA_fr_lib.wbelow.
        apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
        apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF in *; lia|].
        apply Forall_nil. }
       
      pose proof (Z.mod_pos_bound (u8_val c P) 8 eq_refl) as BS8.
      eapply (S_A14_m.n14_s1b _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) _ _ m2 FR fc); [exact BS8|].
       
      assert (WB1 : S_A14_m.wb14 (u8_val c P mod 8) 0 = S_A14_m3.wi_wbS c P).
      { unfold S_A14_m3.wi_wbS. rewrite (u8_one14 c P ONE). apply S_A14_m2.wb14_iwb; [exact BS8| lia]. }
       
      assert (SV2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [| exact MU2| exact WM2| cbn; rewrite cells_size_map_C8_14S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *; lia].
        eapply rw_cells_transport; [exact SV| exact MU1| exact WM1| cbn; rewrite cells_size_map_C8_14S, LSV; unfold S_DS_FRAME, S_DS_SAVES_OFF, S_V_OFF in *; lia]. }
      assert (LOC2 : rw_cells psegsS m2 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply rw_cells_transport; [| exact MU2| exact WM2| cbn; unfold S_DS_FRAME, S_V_OFF in *; lia].
        eapply rw_cells_transport; [exact LOC| exact MU1| exact WM1| cbn; unfold S_DS_FRAME, S_V_OFF in *; lia]. }
      assert (PRA2 : presS F (winArmS F) m m2).
      { eapply PA_fr_lib.presS_trans.
        - eapply (PA_minv.presS_arm F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
          apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|]. apply PA_minv.wpres_nil.
        - eapply (PA_minv.presS_arm F st LA1 LBL1 m1 m2 _ []); [exact HP1| exact AOK| exact MU2| exact WM2| | intros iv []].
          apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
          apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|]. apply PA_minv.wpres_nil. }
      eapply ST23; [exact WB1| exact MC3| exact SV2| exact LOC2| exact PRA2].
  Qed.

   
  Theorem S_A14_proof : S_A14.S_A14_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using LR_FRAME LR_VM LR_FA_READY DSL_FLAG ZALLOC NEW_STREAM INIT2 INIT_ TW NOTE_G NOTE_MSG KILL_S HPUT_S Z14S BK14S BKK14S.
    unfold S_A14.S_A14_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 14%N
             inf_new_coreS
             BK14S BKK14S).
  Qed.
End ArmS14.
