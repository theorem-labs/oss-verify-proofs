(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require TeardownBodiesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require TeardownBodiesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverLoopModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS SpineGlueTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RDriver_ifaceXSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S01_TK SAU_S02_RK SAU_S03_L SAU_S04_FL SAU_S05_J SAU_S06_VOP SAU_S07_U0
  SAU_S08_TD SAU_S09_EK SAU_S10_SREK SAU_S11_X.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LawsGlueAU EkitPresAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DispatchSAU ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import KeepDefsSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA SAUSpFrame SAUSpInv StdioFilesA StackA ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslRunDFacts DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells Step.
Import -(notations) Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require MonadF2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverDFacts.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation LIT := (SpinePureSA.LI (fun _ : DS => True)).

Lemma l0_d_eq : forall d : DS, l0_dA d = (fst (hdr_dA d), sd_budget (sd_nbits (snd (hdr_dA d)) 0) (d_budget (snd (hdr_dA d)) + 1)).
Proof. intros d. unfold l0_dA. destruct (hdr_dA d); reflexivity. Qed.
Lemma hdr_d_eq : forall d : DS, hdr_dA d = (let '(raw, p, fe) := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe)).
Proof. reflexivity. Qed.

 
Lemma l0_factsS : forall nb (d : DS), LIT nb d -> loop_live d = true ->
  let raw := fst (l0_dA d) in let d2 := snd (l0_dA d) in
  0 <= raw < 256 /\ dinv d2 /\ vroomA d /\ vroomA d2
  /\ d_budget d2 = d_budget d + 1 /\ d_step_max d2 = d_step_max d /\ d_prog d2 = d_prog d /\ d_cfg d2 = d_cfg d
  /\ d_repeats d2 = d_repeats d /\ d_terse d2 = d_terse d /\ d_steps d2 = d_steps d /\ d_n_ok d2 = d_n_ok d
  /\ d_n_liberr d2 = d_n_liberr d /\ d_n_skip d2 = d_n_skip d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d
  /\ d_n_chk d2 = d_n_chk d /\ d_n_fail d2 = d_n_fail d /\ d_h d2 = d_h d /\ d_t d2 = d_t d /\ d_blocks d2 = d_blocks d
  /\ d_arena d2 = d_arena d /\ d_sched32 d2 = d_sched32 d /\ d_pc d < d_pc d2 /\ d_pc d2 <= d_fe d2 <= zlength (d_prog d)
  /\ d_budget d < d_step_max d.
Proof.
  intros nb d HLI Hlive. destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
  unfold loop_live in Hlive. apply andb_prop in Hlive. destruct Hlive as [Hpc Hbud]. apply Z.ltb_lt in Hpc. apply Z.ltb_lt in Hbud.
  pose proof (di_wf _ Hd) as W. pose proof (vw_cur _ W) as Hcur.
  rewrite l0_d_eq. cbn [fst snd]. rewrite hdr_d_eq.
  destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe] eqn:E.
  pose proof (SpinePureSA.dinv_hdr d raw p fe Hd E ltac:(lia)) as [Hd1 Hraw].
  pose proof (hdrZ_pc (d_prog d) (d_pc d) ltac:(lia) (vw_prog _ W)) as Hh. rewrite E in Hh. cbn [fst snd].
  split; [exact Hraw|]. split; [apply SpinePureSA.dinv_bump; [exact Hd1| cbn; lia]|].
  destruct W. unfold vroomA, SpinePureSA.FRAME_OUT in *. cbn. repeat split; try reflexivity; try lia.
Qed.

 
Lemma vop_factsS : forall nb (d d3 : DS), LIT nb d -> loop_live d = true -> SpinePureSA.vf 17 1 1 (snd (l0_dA d)) d3 ->
  LIT nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d d3 HLI Hlive V. pose proof (l0_factsS nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
  assert (Hd3 : dinv d3).
  { eapply (SpinePureSA.dinv_vf 17 1 1 _ d3 Hd2 V); try lia; unfold vroomA in Hvr2; lia. }
  destruct V. split; [| repeat split; cbn; congruence].
  constructor; cbn; try exact I; unfold ARM_TICKS_MAX, SpinePureSA.FRAME_OUT in *; try lia. apply SpinePureSA.dinv_pcfe. exact Hd3.
Qed.

 
Lemma fl_preS : forall nb (d : DS), LIT nb d -> loop_live d = true ->
  let d2 := snd (l0_dA d) in
  d_steps d2 + 1 <= d_budget d2 /\ d_n_ok d2 < d_budget d2 /\ d_n_liberr d2 < d_budget d2 /\ d_n_skip d2 < d_budget d2
  /\ dinv (sd_steps d2 (d_steps d2 + 1)) /\ arm_room (sd_steps d2 (d_steps d2 + 1)).
Proof.
  intros nb d HLI Hlive. pose proof (l0_factsS nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. destruct W. cbv zeta.
  assert (Hd3 : dinv (sd_steps (snd (l0_dA d)) (d_steps (snd (l0_dA d)) + 1))) by (apply SpinePureSA.dinv_steps; [exact Hd2| lia]).
  unfold arm_room, ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, SpinePureSA.FRAME_OUT, SpinePureSA.NB_MAX in *. cbn.
  split; [lia| split; [lia| split; [lia| split; [lia| split; [exact Hd3| lia]]]]].
Qed.

 
Lemma fl_factsS : forall nb (d : DS) raw d3, LIT nb d -> loop_live d = true ->
  SpinePureSA.fl_rel raw (sd_steps (snd (l0_dA d)) (d_steps (snd (l0_dA d)) + 1)) d3 ->
  LIT nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d raw d3 HLI Hlive (r & d4 & Hr & Hd4 & AF & ->).
  pose proof (l0_factsS nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  pose proof (fl_preS nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6).
  destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
  destruct AF. cbn in *.
  pose proof (SpinePureSA.account_frame d4 raw r) as AFr. cbv zeta in AFr. destruct AFr as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9).
  assert (Hd5 : dinv (SpinePureSA.account_fun raw r d4)) by (apply SpinePureSA.dinv_account; [exact Hd4| lia| lia| lia]).
  split; [| rewrite ?C1, ?C2, ?C3; repeat split; try congruence].
  - constructor; cbn; try exact I; rewrite ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; unfold ARM_TICKS_MAX, SpinePureSA.FRAME_OUT, ARM_OUT_MAX, ARM_NOTES_MAX in *; try lia.
    apply SpinePureSA.dinv_pcfe. exact Hd5.
  - unfold SpinePureSA.account_fun. destruct (SpinePureSA.norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold SpinePureSA.account_fun. destruct (SpinePureSA.norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold SpinePureSA.account_fun. destruct (SpinePureSA.norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
Qed.

Lemma dconstS_eq : forall K (d d' : DS), dconstSAU K d ->
  d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_repeats d' = d_repeats d -> d_terse d' = d_terse d -> d_step_max d' = d_step_max d ->
  dconstSAU K d'.
Proof. intros K d d' (A1 & A2 & A3 & A4 & A5) E1 E2 E3 E4 E5. unfold dconstSAU. rewrite E1, E2, E3, E4, E5. auto. Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
Section GlueSAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable ordinary : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Local Notation astr := KeepDefsSAU.astr_okSAU.
  Let librep m d ps LA LBL := ordinary m d ps LA LBL /\ astr m.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.

Hypothesis FL0 : SAU_S03_L.frag_L0_stmtSAU librep hp AI.
  Hypothesis FFL : SAU_S04_FL.frag_FLx_stmtSAU_for RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI
    exit_kitA (fun F SPE sv d => SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ unw_okSAU F SPE sv /\ DriverSlotsA.slot F).
   
  Hypothesis FJ : SAU_S05_J.frag_J_stmtSAU librep hp AI.
  Hypothesis FVOP : SAU_S06_VOP.frag_VOP_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
  Hypothesis FL0x : SAU_S03_L.frag_L0x_stmtSAU librep hp AI.
  Hypothesis FU0 : SAU_S07_U0.frag_U0_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
  Hypotheses (FTDh : SAU_S08_TD.frag_TD_head_stmtSAU) (FTDoh : SAU_S08_TD.frag_TD_ohead_stmtSAU)
             (FTD1 : TeardownBodiesAU.frag_TD1_body_stmtSAU RESV zkill_def zkill_inf zkill_gz librep hp AI exit_kitA)
             (FTDit : SAU_S08_TD.frag_TD_itail_stmtSAU) (FTDot : SAU_S08_TD.frag_TD_otail_stmtSAU)
             (FTD2 : TeardownBodiesAU.frag_TD2_body_stmtSAU RESV zkill_def zkill_inf zkill_gz librep hp AI exit_kitA) (FTD2t : SAU_S08_TD.frag_TD2_tail_stmtSAU).
  
  
  Hypothesis EKK : DispatchSAU.EXIT_KIT_KEEP_lawA AI exit_kitA.
  
  Hypotheses (FE0aK : SAU_S09_EK.frag_E0a_keep_stmtSAU librep hp AI) (FE0K : SAU_S09_EK.frag_E0_keep_stmtSAU hp AI)
             (FS0K : SAU_S10_SREK.frag_S0_keep_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp AI).
  
  Hypothesis LRSTAT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueAU.LR_STATICS_lawA librep.
  Hypothesis LR_FA_READY_lawA : forall m d ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)].
  Hypothesis LREMPTY : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueAU.LR_EMPTY_lawA librep.
  Hypothesis LRHPN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueAU.LR_HP_NONE_lawA hp.
  Hypothesis LRBEGIN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueAU.LR_BEGIN_lawA ordinary.
  Hypotheses (FRK : SAU_S02_RK.frag_R_keep_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp AI)
             (FREK : SAU_S10_SREK.frag_RE_keep_stmtSAU hp AI) (FX : SAU_S11_X.frag_X_stmtSAU AI).
  
  Hypothesis FTK : SAU_S01_TK.frag_T_keep_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd AI.
  
  Hypothesis ENI : forall (e0 e0' bitmap : Z) (config payload : list Z) (s : PStateA),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNI.teq
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA_e RESV zstepS zkill_def zkill_inf zkill_gz
         zser_def zser_inf zser_gz zser_fd e0 bitmap config payload s)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA_e RESV zstepS zkill_def zkill_inf zkill_gz
         zser_def zser_inf zser_gz zser_fd e0' bitmap config payload s).

#[local] Abbreviation TGT := (DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
#[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).
#[local] Abbreviation MINV := (MemInvA librep hp AI).
  Lemma presFA_reflG : forall F W m, presFA AI F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| intros H; exact H]. Qed.
  Lemma presFA_transG : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha Hc. destruct (H1 a Ha Hc) as [E1 V1]. destruct (H2 a Ha Hc) as [E2 V2].
    split; [congruence| intros H; apply V2; apply V1; exact H].
  Qed.
  Lemma implMDA_evtF : forall {A} RNG (c : Monad.M PStateA A) s Q (P : machine_state -> Prop) ms,
    evtF psegsAUS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q P ms H K. unfold implMDA in *. eapply implF_evtF; [exact H| exact K]. Qed.

  Lemma glue_bindA : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma glue_getA : forall {B} RNG (f : DS -> MDA B) d s Q ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof.
    intros B RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
  Lemma glue_modifyA : forall {B} RNG g (f : unit -> MDA B) d s Q ms,
    implMDA RNG (f tt (g d)) s Q ms -> implMDA RNG (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify g) f d) s Q ms.
  Proof.
    intros B RNG g f d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, g d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
  Lemma glue_pureA : forall {A B} RNG (h : DS -> A * DS) (f : A -> MDA B) d s Q ms,
    implMDA RNG (f (fst (h d)) (snd (h d))) s Q ms -> implMDA RNG (bindD (pureD h) f d) s Q ms.
  Proof.
    intros A B RNG h f d s Q ms H. unfold bindD, pureD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = h d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.
  Lemma glue_retA : forall {A} RNG (a : A) d s (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    evtF psegsAUS RNG (Q (a, d) s RNG) ms -> implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD. apply implMDA_ret. exact H. Qed.
  Lemma glue_modify_endA : forall RNG g d s (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    evtF psegsAUS RNG (Q (tt, g d) s RNG) ms -> implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify g d) s Q ms.
  Proof. intros RNG g d s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. apply implMDA_ret. exact H. Qed.
Lemma tall_state {A} RNG (op : MDA A) (d : DS) (s : PStateA) (K : DS -> Prop) Q ms : implMDA RNG (op d) s Q ms -> DriverLoopModel.dspecT (DriverLoopModel.atT d) op (DriverLoopModel.stT K) -> implMDA RNG (op d) s (fun r s' R' ms' => Q r s' R' ms' /\ K (snd r)) ms.
Proof. intros H T. exact (ArmBudLemSAU.implMDA_tall_and RNG (op d) s Q (fun p => K (snd (fst p))) ms H (T d s eq_refl)). Qed.
  Definition loop_pcA (d : DS) : Z := if d_pc d <? zlength (d_prog d) then SAU_LOOP_HEAD else SAU_TD_HEAD.

  

  Definition at_headA (F : actxA) (K : spconstSAU) (SPE : Z) (sv : svregsSAU) (af : bool) (rep nb : Z)
      (RNG0 : footprint) (m0 : mem) (d : DS) (st : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
           (m : mem) (s : trslotsSAU),
      ms = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) FR (wz (loop_pcA d)) fc None m
              (seg_rom psegsAUS)
      /\ frm0 fc /\ MINV F RNG d st m /\ sprivSAU F SPE s sv m /\ slots_invSAU F K s /\ flags_slotsSAU s af /\ ta_rep s = rep
      /\ PRES F SPE m0 m /\ fpk (ac_L F) RNG0 RNG /\ LIT nb d /\ dconstSAU K d
      /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).

  Section ScopedFrames.
  Variable slot_rule : list (handle zobj) -> Prop.
  Hypothesis slots_empty : forall d : DS, SpinePureSA.slots_empty d -> slot_rule (d_h d).
  Hypothesis slots_step : forall d : DS, slot_rule (d_h d) ->
    DriverLoopModel.dspecT (DriverLoopModel.atT d) (frame_iterD psa_so set_so_psa TGT)
      (DriverLoopModel.stT (fun d' => slot_rule (d_h d'))).
  Hypothesis frame_for_slots : SAU_S04_FL.frag_FLx_stmtSAU_for RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI
    exit_kitA (fun F SPE sv d => SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ slot_rule (d_h d) /\ unw_okSAU F SPE sv /\ DriverSlotsA.slot F).

  Section RepresentedFrames.
  Hypothesis represented_step : forall F R d st m, MINV F R d st m -> dinv d -> slot_rule (d_h d) ->
    DriverLoopModel.dspecT (DriverLoopModel.atT d) (frame_iterD psa_so set_so_psa TGT)
      (DriverLoopModel.stT (fun dx => slot_rule (d_h dx))).

  Lemma frame_glueA : forall F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    unw_okSAU F SPE sv -> DriverSlotsA.slot F -> spctx_okSAU F K SPE -> fpA F RNG0 -> AMalloc_iface.aresv_ok (ac_L F) RESV ->
    slot_rule (d_h d) -> loop_live d = true -> at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms -> exit_kitA m0 ->
    implMDA RNG (frame_iterD psa_so set_so_psa TGT d) st
      (fun r st' RNG' ms' => at_headA F K SPE sv af rep nb RNG0 m0 (snd r) st' RNG' ms'
                             /\ d_budget (snd r) = d_budget d + 1 /\ d_step_max (snd r) = d_step_max d) ms.
  Proof.
    intros F K SPE sv af rep nb RNG0 m0 d st RNG ms UW SLOT HC FP0 RV table Hlive
      (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x22 & x24 & x28 & x29 & x30 & x31 & FR & fc & m & s
       & -> & Hfc & HM & HS & HSI & HF & HR & HP & LE & HLI & HK & HBUD) EK0.
    assert (FP : fpA F RNG) by (eapply (AFpZoneSAU.fpA_fpk_minv AI); [exact (proj1 HC)|exact HM|exact LE|exact FP0]).
    pose proof (l0_factsS nb d HLI Hlive) as LF. cbv zeta in LF.
    destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16
                    & B17 & B18 & B19 & B20 & B21 & B22).
    assert (HK2 : dconstSAU K (snd (l0_dA d))) by (eapply dconstS_eq; [exact HK| ..]; assumption).
    pose proof (vw_cur _ (di_wf _ (SpinePureSA.li_dinv _ _ _ HLI))) as Hcur.
    unfold loop_pcA. replace (d_pc d <? zlength (d_prog d)) with true by (symmetry; apply Z.ltb_lt; lia).
     
    pose proof (FL0 F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
                  HC FP HM HS HK Hlive Hvr) as EV.
    rewrite (surjective_pairing (l0_dA d)) in EV. cbv beta iota zeta in EV.
    eapply implMDA_evtF; [exact EV|].
    intros ms2 (y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & _ & HM2 & HS2 & HP2).
    clear EV.
    assert (EK2 : exit_kitA m2). { eapply EKK; [exact EK0|eapply presFA_transG; [exact HP|exact HP2]|]. destruct HM2 as [c (LA & LBL & er & MC)]. unfold MemInvAc in *. tauto. }
     
    unfold frame_iterD. rewrite SegBaseSA.frame_hdrD_eqA. apply glue_pureA. apply glue_modifyA.
    replace (sd_budget (sd_nbits (snd (hdr_dA d)) 0) (d_budget (snd (hdr_dA d)) + 1)) with (snd (l0_dA d))
      by (rewrite l0_d_eq; reflexivity).
    replace (fst (hdr_dA d)) with (fst (l0_dA d)) by (rewrite l0_d_eq; reflexivity).
    change DSL_OP_VM with 255.
    eapply (glue_bindA RNG _ _ _ st
              (fun r st' RNG' ms' => exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z20 z22 z24 z28 z29 z30 z31 : word)
                   FR' fc' m' s',
                 ms' = MS (lregsSAU F SPE z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z20 z22 z24 z28 z29 z30 z31) FR' (wz SAU_JOIN)
                          fc' None m' (seg_rom psegsAUS)
                 /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE s' sv m' /\ slots_invSAU F K s' /\ flags_slotsSAU s' af
                 /\ ta_rep s' = rep /\ PRES F SPE m0 m' /\ AFpZone.fpk (ac_L F) RNG0 RNG'
                 /\ LIT nb (sd_pc (snd r) (d_fe (snd r))) /\ d_budget (snd r) = d_budget d + 1 /\ d_step_max (snd r) = d_step_max d
                 /\ dconstSAU K (snd r) /\ SysAbsentOk.sys_absent_ok (zt_sys (d_t (snd r))))).
    - destruct (Z.eqb_spec (fst (l0_dA d)) 255) as [E255|NE255].
      +  
        rewrite E255. eapply implMDA_mono.
        * eapply tall_state; [| apply DriverLoopModel.dsl_vopD_vfT].
          eapply (FVOP F K SPE RNG (snd (l0_dA d)) st m2 s sv); try eassumption.
        * intros [u d3] st' RNG' ms'
            ((LE3 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z20 & z22 & z24 & z28 & z29 & z30 & z31
              & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3) & V3).
          cbn [fst snd] in *.
          pose proof (vop_factsS nb d d3 HLI Hlive V3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          assert (BU3 : SysAbsentOk.sys_absent_ok (zt_sys (d_t d3))) by (rewrite (SpinePureSA.vf_t _ _ _ _ _ V3), B16; exact HBUD).
          exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z20, z22, z24, z28, z29, z30, z31, FR', fc', m', s.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|]. split; [exact HSI|].
          split; [exact HF|]. split; [exact HR|].
          split; [eapply presFA_transG; [exact HP| eapply presFA_transG; [exact HP2| exact HP3]]|].
          split; [eapply AFpZone.fpk_trans; [exact LE| exact LE3]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|]. split; [eapply dconstS_eq; [exact HK| ..]; assumption| exact BU3].
      + pose proof (fl_preS nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6).
        eapply implMDA_mono.
        * eapply (frame_for_slots F K SPE RNG (snd (l0_dA d)) st m2 s sv (fst (l0_dA d))); try eassumption; first [split; [exact P6|change (0 < zlength (d_prog (snd (l0_dA d)))); rewrite B3;lia]|rewrite l0_d_eq; reflexivity|split; [rewrite B16;exact HBUD|split; [rewrite B15;exact table|exact (conj UW SLOT)]]].
        * intros [u d3] st' RNG' ms' (LE3 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z20 & z22 & z24 & z28 & z29 & z30 & z31 & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3 & FR3 & BU3). cbn [fst snd] in *.
          pose proof (fl_factsS nb d _ d3 HLI Hlive FR3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z20, z22, z24, z28, z29, z30, z31, FR', fc', m', s.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|]. split; [exact HSI|].
          split; [exact HF|]. split; [exact HR|].
          split; [eapply presFA_transG; [exact HP| eapply presFA_transG; [exact HP2| exact HP3]]|].
          split; [eapply AFpZone.fpk_trans; [exact LE| exact LE3]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|]. split; [eapply dconstS_eq; [exact HK| ..]; assumption| exact BU3].
    -  
      intros [] d3 st' RNG' ms'
        (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z20 & z22 & z24 & z28 & z29 & z30 & z31 & FR' & fc'
         & m' & s' & -> & Hfc' & HM3 & HS3 & HSI3 & HF3 & HR3 & HP3 & LE3 & L3 & C1 & C2 & HK3 & BU3).
      cbn [fst snd]. apply glue_modify_endA.
      assert (FP3 : fpA F RNG') by (eapply (AFpZoneSAU.fpA_fpk_minv AI); [exact (proj1 HC)|exact HM3|exact LE3|exact FP0]).
      pose proof (FJ F K SPE RNG' d3 st' m' s' sv z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z20 z22 z24 z28 z29 z30 z31
                    FR' fc' HC FP3 HM3 HS3 HK3) as EV.
      eapply evtF_mono; [exact EV|]. intros ms4 (m4 & -> & HM4 & HS4 & HP4).
      split; [| cbn; auto].
      exists z1, z5, z6, z7, (wz (zlength (d_prog d3))), (wz (d_fe d3)), z12, z13, z14, z15, z16, z17, z20, z22, z24, z28, z29, z30, z31,
        FR', fc', m4, s'.
      split; [unfold loop_pcA; cbn; reflexivity|]. split; [exact Hfc'|]. split; [exact HM4|]. split; [exact HS4|].
      split; [exact HSI3|]. split; [exact HF3|]. split; [exact HR3|].
      split; [eapply presFA_transG; [exact HP3| exact HP4]|]. split; [exact LE3|]. split; [exact L3|].
      split; [eapply dconstS_eq; [exact HK3| ..]; reflexivity|].
      exact BU3.
  Qed.
  Lemma frames_glueA : forall fuel F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    unw_okSAU F SPE sv -> DriverSlotsA.slot F -> spctx_okSAU F K SPE -> fpA F RNG0 -> AMalloc_iface.aresv_ok (ac_L F) RESV ->
    slot_rule (d_h d) -> Z.of_nat fuel = d_step_max d - d_budget d ->
    at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms -> exit_kitA m0 ->
    implMDA RNG (run_framesD psa_so set_so_psa TGT fuel d) st
      (fun r st' RNG' ms' => at_headA F K SPE sv af rep nb RNG0 m0 (snd r) st' RNG' ms' /\ loop_live (snd r) = false) ms.
  Proof.
    induction fuel as [|f IH]; intros F K SPE sv af rep nb RNG0 m0 d st RNG ms UW SLOT HC FP0 RV table Hfuel HA EK0;
      cbn [run_framesD]; apply glue_getA.
    - destruct (loop_live d) eqn:E.
      + exfalso. unfold loop_live in E. apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E. cbn in Hfuel. lia.
      + apply glue_retA. apply evtF_done. cbn [fst snd]. auto.
    - destruct (loop_live d) eqn:E.
      + eapply glue_bindA.
        { eapply tall_state; [apply frame_glueA; [exact UW|exact SLOT|exact HC|exact FP0|exact RV|exact table|exact E|exact HA|exact EK0]|].
          unfold at_headA in HA. repeat lazymatch type of HA with ex _ => let w:=fresh in destruct HA as [w HA] end.
          destruct HA as (_ & _ & memory & _ & _ & _ & _ & _ & _ & loop_inv & _).
          exact (represented_step _ _ _ _ _ memory (SpinePureSA.li_dinv _ _ _ loop_inv) table). }
        intros [] d1 st1 RNG1 ms1 ((HA1 & HB1 & HS1) & table1). cbn [fst snd] in *.
        apply IH; [exact UW|exact SLOT|exact HC| exact FP0| exact RV|exact table1| lia| exact HA1| exact EK0].
      + apply glue_retA. apply evtF_done. cbn [fst snd]. auto.
  Qed.
  Definition at_tdSA (F : actxA) (K : spconstSAU) (SPE : Z) (sv : svregsSAU) (af : bool) (rep : Z) (m0 : mem)
      (RNG : footprint) (d : DS) (st : PStateA) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : trslotsSAU),
      ms = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) FR (wz SAU_TD_HEAD) fc None m
              (seg_rom psegsAUS)
      /\ frm0 fc /\ fpA F RNG /\ MINV F RNG d st m /\ sprivSAU F SPE s sv m /\ slots_invSAU F K s /\ flags_slotsSAU s af
      /\ ta_rep s = rep /\ PRES F SPE m0 m /\ dinv d /\ dconstSAU K d.
  Lemma unreached_glueA : forall F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    spctx_okSAU F K SPE -> fpA F RNG0 -> loop_live d = false ->
    at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms ->
    implMDA RNG (dsl_unreachedD psa_so set_so_psa TGT d) st
      (fun r st' RNG' ms' => fpk (ac_L F) RNG0 RNG' /\ at_tdSA F K SPE sv af rep m0 RNG' (snd r) st' ms' /\ d_alloc_n (snd r) = d_alloc_n d) ms.
  Proof.
    intros F K SPE sv af rep nb RNG0 m0 d st RNG ms HC FP0 Hdead
      (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x22 & x24 & x28 & x29 & x30 & x31 & FR & fc & m & s
       & -> & Hfc & HM & HS & HSI & HF & HR & HP & LE & HLI & HK & _).
    assert (FP : fpA F RNG) by (eapply (AFpZoneSAU.fpA_fpk_minv AI); [exact (proj1 HC)|exact HM|exact LE|exact FP0]).
    pose proof (SpinePureSA.li_dinv _ _ _ HLI) as Hd. pose proof (di_wf _ Hd) as W.
    unfold loop_pcA. destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))) as [Hlt|Hge].
    -  
      assert (Hbud : d_step_max d <= d_budget d).
      { unfold loop_live in Hdead. rewrite (proj2 (Z.ltb_lt _ _) Hlt) in Hdead. cbn in Hdead. apply Z.ltb_ge in Hdead. exact Hdead. }
      assert (Hvr : vroomA d).
      { destruct HLI as [Hd' HL Hnb Hsm Han Hob Hnc Hnf]. destruct W. unfold vroomA, SpinePureSA.FRAME_OUT in *. lia. }
      eapply implMDA_evtF; [apply (FL0x F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
                                     FR fc); assumption|].
      intros ms1 ->.
      eapply implMDA_mono.
      + eapply tall_state; [| apply (DriverLoopModel.dsl_unreachedD_T RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd nb); [exact HLI| exact Hdead]].
        eapply (FU0 F K SPE RNG d st m s sv); eassumption.
      + intros [u d'] st' RNG' ms'
          ((LE' & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y24 & y28 & y29 & y30 & y31 & FR' & fc'
            & m' & -> & Hfc' & HM' & HS' & HP') & Hd' & UK).
        cbn [fst snd] in *.
        split; [eapply fpk_trans; eassumption|]. split; [|exact (DriverLoopModel.uk_alloc_n _ _ UK)].
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y20, y22, y24, y28, y29, y30, y31, FR', fc', m', s.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [eapply (AFpZoneSAU.fpA_fpk_minv AI); [exact (proj1 HC)|exact HM'|exact LE'|exact FP]|]. split; [exact HM'|]. split; [exact HS'|]. split; [exact HSI|].
        split; [exact HF|]. split; [exact HR|].
        split; [eapply presFA_transG; [exact HP| exact HP']|]. 
        split; [exact Hd'|]. destruct UK. eapply dconstS_eq; [exact HK| ..]; assumption.
    -  
      unfold dsl_unreachedD. apply glue_getA.
      rewrite (proj2 (Z.leb_le _ _) Hge). apply glue_retA. apply evtF_done. cbn [fst snd]. split; [exact LE|]. split; [|reflexivity].
      exists x1, x5, x6, x7, x10, x11, x12, x13, x14, x15, x16, x17, x20, x22, x24, x28, x29, x30, x31, FR, fc, m, s.
      repeat (split; [first [reflexivity| eassumption]|]). exact HK.
  Qed.
  Definition at_endSA (F : actxA) (K : spconstSAU) (SPE : Z) (sv : svregsSAU) (af : bool) (rep : Z) (m0 : mem)
      (RNG : footprint) (d : DS) (st : PStateA) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : trslotsSAU),
      ms = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) FR (wz SAU_E0) fc None m
              (seg_rom psegsAUS)
      /\ frm0 fc /\ fpA F RNG /\ MINV F RNG d st m /\ sprivSAU F SPE s sv m /\ slots_invSAU F K s /\ flags_slotsSAU s af
      /\ ta_rep s = rep /\ PRES F SPE m0 m /\ dinv d /\ dconstSAU K d /\ SpinePureSA.slots_empty d.

  Definition td_cut_schema : Prop := forall F K SPE sv af rep m0 R d st ms, spctx_okSAU F K SPE -> at_tdSA F K SPE sv af rep m0 R d st ms -> exit_kitA m0 -> d_alloc_n d + SpinePureSA.TD_TICKS_S < 2^31 -> AMalloc_iface.aresv_ok (ac_L F) RESV -> implMDA R (teardownD TGT d) st (fun r st' R' ms' => fpk (ac_L F) R R' /\ at_endSA F K SPE sv af rep m0 R' (snd r) st' ms' /\ d_alloc_n (snd r) <= d_alloc_n d + SpinePureSA.TD_TICKS_S) ms.
  Definition err_origin (e : Z) : Prop := -2^31 <= e < 2^31 \/ exists m d ps LA LBL, ordinary m d ps LA LBL /\ zt_errno (d_t d) = e.

  #[local] Abbreviation frameblk F := (ABase.mkABlock (ABase.ABFake SAU_TR_FKC) (ac_fr F) (AFake_iface.fk_fsize SAU_TR_FKC)).
  Lemma caller_pres_from_head : forall F K SPE RNG d st m LF m0 m', spctx_okSAU F K SPE -> RepHeadSAU AI F RNG d st m ->
    ac_fk F = LF ++ [frameblk F] -> PRES F SPE m0 m' -> RDriver_ifaceXSAU.pdrv_presA AI (ac_lb F) LF SPE m0 m'.
  Proof.
    intros F K SPE R d st m LF m0 m' HC (_ & _ & _ & HP & _) EFK P a B C. apply P; [exact B|].
    pose proof (spctx_tr_stackSAU F K SPE HC) as ROOM. destruct HC as (AO & _ & _ & SP & A16 & _). destruct AO as (_ & LO & AL & _).
    pose proof ATOP_range as [AT _]. unfold ATOP_MIN in AT. unfold TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in ROOM. unfold ARM_STACK_A in AL.
    assert (SL : ac_sp F <= SPE) by (destruct (sau_tr_s1_cases SPE ltac:(lia) A16) as ([SS|SS] & _); lia).
    all: assert (FIn : In (frameblk F) (map to_ablock (ac_lb F) ++ ac_fk F)) by (apply in_or_app; right; rewrite EFK; apply in_or_app; right; now left).
    all: pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP FIn) as (_ & _ & FB); cbn [ABase.ab_addr ABase.ab_size] in FB.
    all: assert (stack_out : forall x, SPE <= x -> ~ winFSAU F SPE x) by (unfold winFSAU; intros; lia).
    all: assert (fake_out : forall b x, In b LF -> ABase.ab_addr b <= x < ABase.ab_addr b + ABase.ab_size b -> ~ winFSAU F SPE x).
    all: try solve [intros b x IB XB; assert (IB' : In b (map to_ablock (ac_lb F) ++ ac_fk F)) by (apply in_or_app; right; rewrite EFK; apply in_or_app; left; exact IB);
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IB') as (_ & _ & UB);
      assert (NE : b <> frameblk F) by (intro EB; subst b; pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND; rewrite EFK, app_assoc in ND; apply NoDup_remove_2 in ND; apply ND; rewrite app_nil_r; apply in_or_app; now right);
      pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IB' FIn NE) as DJ; cbn [ABase.ab_addr ABase.ab_size] in DJ; unfold winFSAU; lia].
    all: assert (LFsub : incl LF (ac_fk F)) by (rewrite EFK; intros b I; apply in_or_app; now left).
    all: destruct C as [ST|[HE|[(b & I & BB)|[IM|(y & [SY|(b & I & BB)] & EY)]]]];
      [left; split; [lia|apply stack_out; lia]|right; left; exact HE|right; right; left; exists b; repeat split; first [apply LFsub; exact I|lia|exact (fake_out b a I BB)]|right; right; right; now left|right; right; right; right; exists y; split; [left; lia|split; [apply stack_out; lia|exact EY]]|right; right; right; right; exists y; split; [right; exists b; split; [now apply LFsub|exact BB]|split; [exact (fake_out b y I BB)|exact EY]]].
  Qed.

  Lemma pack_target_post F K SPE R d st m0 m LF sv (af : bool) ms' :
    0 <= SPE < 2^64 -> spctx_okSAU F K SPE -> RepHeadSAU AI F R d st m -> ac_fk F = LF ++ [frameblk F] ->
    PRES F SPE m0 m -> 0 <= d_alloc_n d < 2^31 -> 
    (fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                           (m' : mem) (errv bits : word),
             ms' = MS (mkR (sv1 sv) (wz SPE) (wz (ac_gp F)) (wz RTlsA.RATP_A) t0 t1 t2 (sv8 sv) (sv9 sv)
                           (wz (if af then 3 else 0)) a1 a2 a3 a4 a5 a6 a7
                           (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv)
                           (sv27 sv) t3 t4 t5 t6)
                      FR' (ret_pc (sv1 sv)) fc' None m' (seg_rom psegsAUS)
             /\ frm0 fc' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' (ac_lo F) SPE
             /\ rw_cells psegsAUS m' RERRNO_A [C4 errv] /\ rauxv_okA m' (ac_ab F)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m st)
                  (map to_ablock (ac_lb F) ++ LF) m'
             /\ stdout_file m' (psa_so st)
             /\ rw_cells psegsAUS m' (PAEF_BLOCK + 4) [C4 bits; C4 (wz (d_alloc_n d))]
             /\ stk_shz0 psegsAUS m' SPE (SAU_TR_FRAME + ARM_STACK_A) /\ stk_shw psegsAUS m' SPE (SAU_TR_FRAME + ARM_STACK_A)
             /\ PRES F SPE m m' /\ glob_shzSAU m'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m'
                  (zt_sys (d_t d))) ms' ->
    RDriver_ifaceXSAU.target_result AI (fun _ _ => True) (ac_L F) (sv1 sv) (wz SPE) (wz (ac_gp F)) (wz RTlsA.RATP_A) (sv8 sv) (sv9 sv) (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv) (sv27 sv) st (ac_lb F) LF (ac_ab F) (ac_lo F) m0 ((if af then 3 else 0),d_alloc_n d) st R ms'.
  Proof. intros SP HC RH FK P N (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & m' & er & bits & -> & F0 & MI & SK & ER & AU & HE & SO & CN & SZ & SW & P' & GL & SY).
    unfold RDriver_ifaceXSAU.target_result. exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc,m',er,LF.
    replace (bv_unsigned (wz SPE)) with SPE by (symmetry; apply Mem.wa_unsigned; exact SP).
    split; [reflexivity|]. split; [destruct af; lia|]. split; [exact N|]. split; [exact MI|]. split; [exact F0|]. split; [exact SK|]. split; [exact ER|]. split; [exact AU|]. split.
    - apply (caller_pres_from_head F K SPE R d st m LF m0 m' HC RH FK). intros a B C. destruct (P a B C) as [E W], (P' a B C) as [E' W']. split; [now rewrite E'|auto].
    - split; [exact HE|]. split; [exact SO|]. split; [now exists bits|]. split; [exact SZ|]. split; [exact SW|]. split; [exact GL|]. split; [now exists (zt_sys (d_t d))|exact I].
  Qed.
Lemma statics_live_iff_ready : LawsGlueAU.LR_STATICS_lawA librep ->
  forall F RNG d st m, MemInvA librep hp AI F RNG d st m ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.statics_liveSAU m <-> LibRepA.fa_ready1A m).
Proof. intros S F R d st m (c & LA & LBL & ev & VAT & VR & WF & AR & SC & HE & LR & Rest).
  destruct (S m d (pws c) LA LBL LR) as (HA & (cs & LEN & [ [CWF CBytes] CW ]) & _).
  split; [intros (_ & Ready & _); exact Ready|]. intro Ready. split; [exact HA|]. split; [exact Ready|]. exists (cells_bytes cs).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite cells_bytes_length by exact CWF; exact LEN|exact I].
  - cbn [cells_bytes cbytes]. now rewrite app_nil_r.
  - rewrite LEN in CW. exact CW.
Qed.
  Lemma at_end_statics : forall F RNG d st m, MINV F RNG d st m -> statics_liveSAU m.
  Proof. intros F RNG d st m H. apply (proj2 (statics_live_iff_ready LRSTAT F RNG d st m H)). destruct H as (c & LA & LBL & ev & VAT & VR & WF & AR & SC & HE & LR & Rest). exact (LR_FA_READY_lawA m d (pws c) LA LBL LR). Qed.
  Lemma orig_minv : forall F R d st m, MINV F R d st m -> err_origin (zt_errno (d_t d)).
  Proof. intros F R d st m (c & LA & LBL & er & _ & _ & _ & _ & _ & _ & L & _). right. exists m,d,(pws c),LA,LBL. split; [exact (proj1 L)|reflexivity]. Qed.
  Lemma se_kinds d : SpinePureSA.slots_empty d -> Forall (fun e => h_kind e = 0) (d_h d).
  Proof. unfold SpinePureSA.slots_empty. intros ->. rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros e I. apply repeat_spec in I. now subst. Qed.
  #[local] Abbreviation SUMST := (SpinePureSA.summary_state RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  Lemma glue_endA : forall {B} R (f : unit -> MDA B) d st Q ms, implMDA R (f tt (sd_t d (zt_end (d_t d)))) st Q ms -> implMDA R (bindD (dtD_end TGT) f d) st Q ms.
  Proof. intros B R f d st Q ms H. eapply (glue_bindA R _ _ _ st (fun r st' R' ms' => r = (tt,sd_t d (zt_end (d_t d))) /\ st'=st /\ R'=R /\ ms'=ms)).
    - cbn [dtD_end DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e]. unfold DslZlibDS.z_endS,tget. apply glue_pureA. cbn [fst snd]. unfold tput. apply glue_modify_endA. apply evtF_done. auto.
    - intros [] d' st' R' ms' (E & -> & -> & ->). inversion E; subst; exact H.
  Qed.
  Lemma dinv_sd_tS : forall (d : DS) t, dinv d -> dinv (sd_t d t).
  Proof. intros d t [W L A H00 HB HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
  Lemma dinv_summaryS : forall rep (d : DS), dinv d -> dinv (SUMST rep d).
  Proof.
    intros rep d [W L A H00 HB HID]. unfold SpinePureSA.summary_state. destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    all: constructor.
  Qed.
  Definition at_summedA (F : actxA) (K : spconstSAU) (SPE : Z) (sv : svregsSAU) (af : bool) (rep : Z)
      (RNG0 : footprint) (m0 : mem) (d : DS) (st : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
           (m : mem) (s : trslotsSAU),
      
      ms = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (wz (ac_cfg F)) x24 x28 x29 x30 x31)
              FR (wz SAU_RE) fc None m (seg_rom psegsAUS)
      /\ frm0 fc /\ SummedSAU hp AI F RNG d st m /\ sprivSAU F SPE s sv m /\ slots_invSAU F K s /\ flags_slotsSAU s af
      /\ ta_rep s = rep /\ PRES F SPE m0 m /\ fpk (ac_L F) RNG0 RNG /\ dinv d /\ dconstSAU K d /\ SpinePureSA.slots_empty d /\ d_arena d = []
      /\ d_blocks d = [] /\ astr m /\ err_origin (zt_errno (d_t d)).
  Lemma body_glueA : td_cut_schema -> forall F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    DriverSlotsA.slot F -> spctx_okSAU F K SPE -> fpA F RNG0 -> AMalloc_iface.aresv_ok (ac_L F) RESV ->
    unw_okSAU F SPE sv -> slot_rule (d_h d) -> 0 <= rep < k_repeats K ->
    at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms -> d_budget d = 0 -> exit_kitA m0 ->
    implMDA RNG (rbodyD afreeD psa_so set_so_psa TGT rep d) st
      (fun r st' RNG' ms' => at_summedA F K SPE sv af rep RNG0 m0 (snd r) st' RNG' ms'
                             /\ fst r = (d_failed (snd r), d_saw_liberr (snd r)) /\ d_alloc_n (snd r) <= nb + ARM_TICKS_MAX * 65536 + SpinePureSA.TD_TICKS_S) ms.
  Proof.
    intros TD F K SPE sv af rep nb RNG0 m0 d st RNG ms SLOT HC FP0 RV UW table Hrep HA HB0 EK0.
    assert (HLI : LIT nb d)
      by (destruct HA as (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x22 & x24 & x28 & x29 & x30 & x31
                          & FR & fc & m & s & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLI & _); exact HLI).
    pose proof (di_wf _ (SpinePureSA.li_dinv _ _ _ HLI)) as W.
    unfold rbodyD. apply glue_getA.
     
    eapply glue_bindA; [apply (frames_glueA _ F K SPE sv af rep nb RNG0 m0);
                        [exact UW|exact SLOT|exact HC| exact FP0| exact RV|exact table
                        | rewrite Z2Nat.id; [reflexivity| pose proof (vw_budget _ W); lia]| exact HA
                        | exact EK0]|].
    intros [] d2 st2 RNG2 ms2 [HA2 Hdead2]. cbn [fst snd] in *.
    assert (HLI2 : LIT nb d2)
      by (destruct HA2 as (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x22 & x24 & x28 & x29 & x30 & x31
                           & FR & fc & m & s & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLI2 & _); exact HLI2).
     
    eapply glue_bindA; [apply (unreached_glueA F K SPE sv af rep nb RNG0 m0); [exact HC| exact FP0| exact Hdead2| exact HA2]|].
    intros [] d3 st3 RNG3 ms3 (LE3 & HT3 & EQ3). cbn [fst snd] in *.
    pose proof (SpinePureSA.li_alloc_n _ _ _ HLI2) as HN. pose proof (SpinePureSA.li_step_max _ _ _ HLI2) as HSM. pose proof (SpinePureSA.li_nb _ _ _ HLI2) as NB. pose proof (vw_budget _ (di_wf _ (SpinePureSA.li_dinv _ _ _ HLI2))) as HB.
    assert (TDROOM : d_alloc_n d3 + SpinePureSA.TD_TICKS_S < 2^31) by (clear - EQ3 HN HSM NB HB; unfold ARM_TICKS_MAX, SpinePureSA.NB_MAX, SpinePureSA.TD_TICKS_S in *; lia).
    eapply glue_bindA; [apply (TD F K SPE sv af rep m0); [exact HC|exact HT3|exact EK0|exact TDROOM|exact RV]|].
    intros [] d4 st4 RNG4 ms4 (LE4 & HE4 & TK4). cbn [fst snd] in *. destruct HE4 as (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x22 & x24 & x28 & x29 & x30 & x31 & FR & fc & m & s & -> & Hfc & FP4 & HM & HS & HSI & HF & HR & HP & Hd4 & HK4 & HE4).
    pose proof (se_kinds d4 HE4) as HK0. assert (HBL : d_blocks d4 = []) by (destruct HM as (c & LA & LBL & er & _ & _ & _ & _ & _ & _ & LR & _); exact (proj2 (LREMPTY _ _ _ _ _ LR HK0))).
    pose proof HM as (vm & aa & ll & er & _ & _ & _ & _ & _ & _ & [_ AS4] & _).
    pose proof (orig_minv _ _ _ _ _ HM) as OR4.
    apply glue_endA. eapply implMDA_evtF; [eapply (FE0aK F K SPE RNG4 d4 st4 m s sv); try eassumption; eapply at_end_statics; eassumption|].
    intros ms5 (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR5 & fc5 & m5 & -> & Hfc5 & HEnd & HS5 & HP5 & AS5).
    set (de := sd_t d4 (zt_end (d_t d4))) in *. assert (HK5 : dconstSAU K de) by (eapply dconstS_eq; [exact HK4|..]; reflexivity). assert (Hd5 : dinv de) by (apply dinv_sd_tS; exact Hd4).
    eapply glue_bindA; [eapply (FE0K F K SPE RNG4 de st4 m5 s sv); eassumption|].
    intros [] d5 st5 RNG5 ms6 (LE5 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z20 & z28 & z29 & z30 & z31 & FR6 & fc6 & m6 & -> & Hfc6 & Ed5 & HFr & HS6 & HP6 & AS6). cbn [fst snd] in *. subst d5.
    assert (FP5 : fpA F RNG5) by (destruct HFr as (c & _ & _ & _ & _ & HPF & _); eapply (AFpZoneSAU.fpA_fpk_ok AI); [exact (proj1 HC)|exact HPF|exact LE5|exact FP4]).
    eapply glue_bindA. { eapply (tall_state _ _ _ _ (fun d' => d' = SUMST rep de)); [eapply (FS0K F K SPE RNG5 de st5 m6 s sv rep); eassumption|]. eapply DriverLoopModel.resT_stT; [apply DriverLoopModel.summaryD_T|reflexivity]. }
    intros [] d6 st6 RNG6 ms7 ((LE6 & w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & FR7 & fc7 & m7 & -> & Hfc7 & HSum & HS7 & HP7 & AS7) & Ed6). cbn [fst snd] in *. change (d6 = SUMST rep de) in Ed6. subst d6.
    apply glue_getA. apply glue_retA. apply evtF_done. cbn [fst snd]. split; [| split; [reflexivity|change (d_alloc_n d4 <= nb + ARM_TICKS_MAX * 65536 + SpinePureSA.TD_TICKS_S); unfold ARM_TICKS_MAX in *; lia]].
    exists w1,w5,w6,w7,w10,w11,w12,w13,w14,w15,w16,w17,z20,x24,w28,w29,w30,w31,FR7,fc7,m7,s.
    split; [reflexivity|]. split; [exact Hfc7|]. split; [exact HSum|]. split; [exact HS7|]. split; [exact HSI|]. split; [exact HF|]. split; [exact HR|]. split; [eapply presFA_transG; [exact HP|eapply presFA_transG; [exact HP5|eapply presFA_transG; eassumption]]|]. split; [eapply fpk_trans; [exact LE3|eapply fpk_trans; [exact LE4|eapply fpk_trans; eassumption]]|]. split; [apply dinv_summaryS; exact Hd5|]. split; [eapply dconstS_eq; [exact HK4|..]; reflexivity|]. split; [exact HE4|]. split; [reflexivity|]. split; [exact HBL|]. exact (conj (AS7 (AS6 (AS5 AS4))) OR4).
  Qed.
Lemma nthN_repeat_sameS : forall {A} (x : A) n i, nthN i (repeat x n) x = x.
Proof. intros A x n. induction n as [|n IH]; intros i; cbn; [reflexivity|]. destruct (i =? 0)%N; [reflexivity| apply IH]. Qed.
  Lemma pws_emptyA : forall n (cs : list (Z * Z * Z)),
    hs_rel hp (repeat h_empty n) cs -> map (fun x : Z * Z * Z => snd (fst x)) cs = repeat 0 n.
  Proof.
    intros n. induction n as [|n IH]; intros [|[[k p] mm] cs] HS; cbn in HS |- *; try tauto.
    destruct HS as [(_ & Hp & _ & _) HS']. f_equal; [apply (proj1 (LRHPN p)); exact Hp| apply IH; auto].
  Qed.

   
  Lemma Begun_MemInvA : forall F RNG d st m, astr m -> err_origin (zt_errno (d_t d)) -> BegunSAU hp AI F RNG d st m ->
    SpinePureSA.slots_empty d -> d_blocks d = [] ->
    zt_heads (d_t d) = [] -> zt_ibufs (d_t d) = [] -> zt_ihdr (d_t d) = 0 -> 1 <= zt_next_hid (d_t d) ->
    zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true -> zt_dict_ok (d_t d) = true ->
    zt_win_ok (d_t d) = true ->
    zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 -> MINV F RNG d st m.
  Proof.
    intros F RNG d st m AS EO HBG HSE HBL HZ1 HZ2 HZ3 HZ4 HO1 HO2 HO3 HO4 HW.
    destruct HBG as (c & LA & armed & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & V & VR & WF & AC & EA & ELA & HP & R1 & R2 & R3 & R4
                     & Ha & ARM & FA & IH & SI & SO & SD & SW & SZV & B & VHU).
    destruct B as (ev & AEF & SOF & BP & BC & I1 & I2 & I3 & ER & UP & MI & STK & AU & RTC & SZ0 & SW0 & GLOB & PE & ERV & SYS & SB). subst ev.
    assert (LR : librep m d (pws c) LA []).
    { split; [|exact AS]. rewrite ELA. apply (LRBEGIN m d (pws c) p1 p2 p3 p4 A1 A2 A3 A4).
      - split; [| auto]. unfold SpinePureSA.slots_empty in HSE. rewrite HSE, repeatN_repeat. apply Forall_forall. intros e He.
        apply repeat_spec in He. exact He.
      - assert (HS : hs_rel hp (d_h d) (mv_h c)) by (unfold vm_rel in VR; decompose [and] VR; assumption).
        unfold SpinePureSA.slots_empty in HSE. rewrite HSE, repeatN_repeat in HS. change (N.to_nat 16) with 16%nat in HS. unfold pws.
        exact (pws_emptyA 16 (mv_h c) HS).
      - exact (vw_h_len _ WF).
      - exact HW.
      - exact SI.
      - exact SO.
      - exact SD.
      - exact SW.
      - exact FA.
      - exact IH.
      - exact R4.
      - exists armed. split; [exact Ha| exact ARM].
      - exact EO. }
    exists c, LA, [], (wz (zt_errno (d_t d))). rewrite app_nil_r.
    split; [exact V|]. split; [exact VR|]. split; [exact WF|]. split; [exact AC|].
    split.
    { split; [exact HO1|]. split; [exact HO2|]. split; [exact HO3|]. split; [exact HO4|].
      exists [], p1, p2, p3, p4, A1, A2, A3, A4, (repeat (Z_to_bv 8 0) (Z.to_nat 8192)), (repeat (Z_to_bv 8 0) (Z.to_nat 16384)),
        (repeat (Z_to_bv 8 0) (Z.to_nat 32768)).
      split; [exact ELA|]. split; [exact SI|]. split; [exact SO|]. split; [exact SD|]. split; [exact SW|].
      split; [exact R1|]. split; [exact R2| exact R3]. }
    split; [exact HP|]. split; [exact LR|]. split; [exact AEF|]. split; [exact SOF|]. split; [exact BP|]. split; [exact BC|].
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact ER|]. split; [exact UP|]. split; [exact MI|].
    split; [exact STK|]. split; [exact AU|]. split; [exact RTC|]. split; [exact SZ0|]. split; [exact SW0|].
    split; [exact SZV|]. split; [exact GLOB|]. split; [exact VHU|].
    split; [exact PE|]. split; [reflexivity|]. split; [exact SYS|]. split; [exact SB|]. intros i g Hi Hg. unfold SpinePureSA.slots_empty in HSE. rewrite HSE, KitFacts.repeatN_repeat, nthN_repeat_sameS in Hg. discriminate.
  Qed.

Lemma spctx_inputsA : forall F K SPE, spctx_okSAU F K SPE ->
    SpinePureSA.inputs_ok (k_cfg K) (k_prog K) /\ 1 <= k_repeats K <= 4 /\ SpinePureSA.step_max_ok (k_step_max K).
  Proof.
    intros F K SPE (AOK & OWN & NO & ESP & SPE16 & SAB & BC1 & BC2 & BC3 & BSZ & B8 & FPG & FCF & REP & SM).
    assert (0 <= zlength (k_cfg K)) by (unfold zlength; lia). assert (0 <= zlength (k_prog K)) by (unfold zlength; lia).
    split; [constructor; [exact FCF| exact FPG| lia| lia]|]. split; [exact REP| exact (proj1 SM)].
  Qed.
#[local] Abbreviation RTK := (ARM_TICKS_MAX * 65536 + SpinePureSA.TD_TICKS_S).
Definition fin_post F SPE sv LF RNG0 m0 (r : Z * DS) st' R' ms' : Prop := ms_pc ms' = ret_pc (sv1 sv) /\ fpk (ac_L F) RNG0 R' /\ ( RDriver_ifaceXSAU.target_result AI (fun _ _ => True) (ac_L F) (sv1 sv) (wz SPE) (wz (ac_gp F)) (wz RATP_A) (sv8 sv) (sv9 sv) (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv) (sv27 sv) st' (ac_lb F) LF (ac_ab F) (ac_lo F) m0 (fst r,d_alloc_n (snd r)) st' R' ms').

  Lemma rep_loopSA : td_cut_schema -> forall fuel F K SPE sv nb RNG0 m0 (rep:Z) d st RNG af LF (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31:word) FR fc m s,
    DriverSlotsA.slot F -> spctx_okSAU F K SPE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG -> unw_okSAU F SPE sv -> AMalloc_iface.aresv_ok (ac_L F) RESV -> rng RNG0 (ac_lo F) (SPE-ac_lo F) -> ac_fk F = LF ++ [ABase.mkABlock (ABase.ABFake SAU_TR_FKC) (ac_fr F) (AFake_iface.fk_fsize SAU_TR_FKC)] -> 0 <= SPE < 2^64 -> (1 <= fuel)%nat -> rep + Z.of_nat fuel = k_repeats K -> 0 <= rep -> frm0 fc -> RepHeadSAU AI F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s -> flags_slotsSAU s af -> SpinePureSA.ginv (fun _ => True) nb d -> d_arena d = [] -> d_blocks d = [] -> d_prog d = k_prog K -> d_cfg d = k_cfg K -> nb + RTK * Z.of_nat fuel + 2^23 <= SpinePureSA.NB_MAX -> PRES F SPE m0 m -> exit_kitA m0 -> astr m -> err_origin (zt_errno (d_t d)) ->
    implMDA RNG (run_repeatsD afreeD psa_so set_so_psa TGT fuel rep (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) 0 af d) st (fin_post F SPE sv LF RNG0 m0) (MS (hregsSAU F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31) FR (wz SAU_REPEAT_HEAD) fc None m (seg_rom psegsAUS)).
  Proof. intros TD fuel. induction fuel as [|fuel IH]; intros F K SPE sv nb RNG0 m0 rep d st RNG af LF x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 FR fc m s SLOT HC FP0 LE UW RV RLO EFK SP Hk Hrep Hrep0 Hfc HRH HS HSI HFS G Har Hbl Hprog Hcfg Hroom HP EK0 AS EO; [lia|].
    assert (FP : fpA F RNG) by (destruct HRH as (_ & _ & _ & H & _); eapply (AFpZoneSAU.fpA_fpk_ok AI); [exact (proj1 HC)|exact H|exact LE|exact FP0]).
    pose proof (spctx_inputsA F K SPE HC) as (IO & Hreps & Hsm). cbn [run_repeatsD]. eapply glue_bindA.
    { eapply tall_state; [| eapply (DriverLoopModel.rinitD_T RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd nb); eassumption].
      eapply (FRK F K SPE RNG d st m s sv rep); try eassumption; [|lia]. apply di_wf. eapply (SpinePureSA.dinv_fresh RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd); eassumption. }
    intros [] d1 st1 RNG1 ms1 ((LE1 & y1 & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y24 & y28 & y29 & y30 & y31 & FR1 & fc1 & m1 & s1 & -> & Hfc1 & HB1 & HS1 & HSI1 & HR1 & HF1 & HP1 & AS1) & RP1 & Hpc1 & Hsch1 & Hbl1 & _ & _ & _ & HSE1 & (HZ1 & HZ2 & HZ3 & HZ4) & (HO1 & HO2 & HO3 & HO4) & _ & HW1 & ER1 & ABS1). cbn [fst snd] in *. destruct RP1 as (L1 & B1 & SM1 & PR1 & CF1 & RE1 & TE1 & LL1). destruct G as [GL GH GS GA GNB].
    assert (HMI : MINV F RNG1 d1 st1 m1). { eapply Begun_MemInvA; [exact (AS1 AS)|rewrite ER1;exact EO|exact HB1|exact HSE1|congruence|exact HZ1|exact HZ2|exact HZ3|exact HZ4|exact HO1|exact HO2|exact HO3|exact HO4|exact HW1]. }
    eapply glue_bindA; [eapply (body_glueA TD F K SPE sv af rep nb RNG0 m0); [exact SLOT|exact HC|exact FP0|exact RV|exact UW|exact (slots_empty d1 HSE1)|lia| |exact B1|exact EK0]|].
    { exists y1,y5,y6,y7,(wz (zlength (k_prog K))),(wz 0),y12,y13,y14,y15,y16,y17,y20,y22,y24,y28,y29,y30,y31,FR1,fc1,m1,s1. split; [unfold loop_pcA;rewrite Hpc1,PR1;reflexivity|]. split; [exact Hfc1|]. split; [exact HMI|]. split; [exact HS1|]. split; [exact HSI1|]. split; [exact (HF1 _ HFS)|]. split; [exact HR1|]. split; [eapply presFA_transG;eassumption|]. split; [eapply fpk_trans;eassumption|]. split; [destruct L1;constructor;try assumption;unfold SpinePureSA.NB_MAX in *;lia|]. split; [unfold dconstSAU;auto|exact ABS1]. }
    intros [failed saw] d6 st6 RNG6 ms6 (HS6 & Efs & HA6). cbn [fst snd] in *. inversion Efs; subst failed saw. destruct HS6 as (w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w20 & w24 & w28 & w29 & w30 & w31 & FR6 & fc6 & m6 & s6 & -> & Hfc6 & HSum & HS6 & HSI6 & HF6 & HR6 & HP6 & LE6 & Hd6 & HK6 & HE6 & Har6 & Hbl6 & AS6 & EO6).
    assert (FP6 : fpA F RNG6) by (destruct HSum as [(c & _ & _ & _ & _ & H & _) _]; eapply (AFpZoneSAU.fpA_fpk_ok AI); [exact (proj1 HC)|exact H|exact LE6|exact FP0]).
    eapply implMDA_evtF; [eapply (FREK F K SPE RNG6 d6 st6 m6 s6 sv rep af); try eassumption; lia|]. intros ms7 (m7 & s7 & -> & RH7 & HS7 & SI7 & HF7 & HR7 & HP7 & AS7). pose proof (di_wf _ Hd6) as W6.
    assert (HP07 : PRES F SPE m0 m7) by (eapply presFA_transG; eassumption). destruct fuel as [|j].
    - replace (rep + 1 =? k_repeats K) with true by (symmetry;apply Z.eqb_eq; lia). cbn [run_repeatsD]. apply glue_retA. eapply evtF_mono; [eapply (FX F K SPE RNG6 d6 st6 m7 s7 sv rep (af || d_failed d6) LF); try eassumption|].
      { eapply AFpZone.rng_fpk; [exact LE6|exact RLO|]. apply AFpZoneSAU.stack_zapart; [apply actx_okA_site;exact (proj1 HC)|lia]. }
      intros ms8 HX. split; [destruct HX as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & _); reflexivity|]. split; [exact LE6|]. eapply (pack_target_post F K SPE RNG6 d6 st6 m0 m7 LF sv (af || d_failed d6) ms8); [exact SP|exact HC|exact RH7|exact EFK|exact HP07|exact (vw_alloc_n _ W6)|exact HX].
    - replace (rep+1 =? k_repeats K) with false by (symmetry;apply Z.eqb_neq;lia). eapply (IH F K SPE sv (nb+RTK) RNG0 m0 (rep+1) d6 st6 RNG6); try eassumption; try lia.
      all: first [(constructor; [exact I|exact HE6|exact (vw_sched32 _ W6)|pose proof (vw_alloc_n _ W6);lia|unfold ARM_TICKS_MAX,SpinePureSA.TD_TICKS_S,SpinePureSA.NB_MAX in *;lia]) | (destruct HK6 as (K1 & K2 & _);assumption) | (unfold ARM_TICKS_MAX,SpinePureSA.TD_TICKS_S,SpinePureSA.NB_MAX in *;lia) |exact (AS7 AS6)].
  Qed.
Lemma glue_teqA {A} R (c c' : Monad.M PStateA A) st Q ms : ErrnoNI.teq (c st) (c' st) -> implMDA R c st Q ms -> implMDA R c' st Q ms.
Proof. intros T H. unfold implMDA in *. eapply MonadF2.implF_teq; [|exact H]. clear H. induction T; constructor; auto. Qed.
  Lemma target_from_td : td_cut_schema ->
    DriverSlotsA.target true RESV AI exit_kitA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA RESV zstepS zkill_def zkill_inf zkill_gz
         zser_def zser_inf zser_gz zser_fd) (fun _ _ => True).
  Proof. intros TD L R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB LF p A cap Lc content AB lo errv bitmap. intros.
    match goal with H : _ /\ DriverSlotsA.available L _ |- _ => destruct H as [tr_slot operation_slot] end.
    eapply implMDA_evtF; [eapply (FTK L R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB LF p A cap Lc content AB lo errv bitmap); eassumption|]. cbv zeta.
    intros ms1 (Ff & x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x24 & x28 & x29 & x30 & x31 & FR1 & fc1 & m1 & s & -> & FC & RH & SPR & SI & FL & HC & FP & UW & PRES1 & AS & OD & IMG).
    set (config := DriverD.hdr_config Lc content) in *. set (payload := DriverD.hdr_payload Lc content) in *. set (c0 := nth 0 config 0) in *. set (SPE := bv_unsigned sp) in *. set (F := ACTXA (sau_tr_s1 SPE) (sau_tr_s1 SPE - SAU_DS_FRAME) Ff (bv_unsigned gp) (p, A, cap) LB
                            (LF ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) Ff (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)])
                            (A + 6 + Lc) (A + 2) lo AB L ) in *.
    assert (SLOT : DriverSlotsA.slot F) by (apply (DriverSlotsA.target_capacity L (map to_ablock LB) LF Ff); exact operation_slot).
    set (K := SPCSAU payload config (1+c0 mod 4) (Z.testbit c0 2) (Z.shiftl 1024 (2*((c0/8) mod 4)))) in *. set (sv := SVRSAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in *.
    assert (EK1: exit_kitA m1). { eapply EKK; [eassumption|exact PRES1|]. destruct RH as (_ & _ & _ & _ & B & _). destruct B as [ev B]; unfold BaseSAU in *; tauto. }
    assert (valid : astr m1) by (apply AS;assumption).
    assert (ORG: err_origin (bv_unsigned errv)). { left. match goal with H : RDriverBaseSA.errno0_ok errv |- _ => destruct H as [->|H]; [change (-2^31 <= 0 < 2^31); lia|lia] end. }
    assert (RNG0 : rng R (ac_lo F) (SPE-ac_lo F)) by assumption.
    set (d0 := init_dstate (RDriverBaseSA.TGT_eSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (bv_unsigned errv)) bitmap config payload) in *.
    assert (HI : SpinePureSA.ginv (fun _=>True) 0 d0). { constructor; [exact I|reflexivity|change (0<=bitmap<2^32); match goal with H : bitmap = DriverD.hdr_bitmap _ _ |- _ => rewrite H;apply DriverDFacts.hdr_bitmap_ok;assumption end|change (0<=0<=0);lia|unfold SpinePureSA.NB_MAX;lia]. }
    pose proof (Z.mod_pos_bound c0 4 ltac:(lia)) as M4.
    eapply glue_teqA; [exact (ENI (bv_unsigned errv) 0 bitmap config payload st)|].
    unfold DslZlibDSA.runD_zlibSA_e, DslZlibDS.runD_zlibS_e, target_runD. cbv zeta. fold c0 d0. eapply implMDA_bind.
      + apply (rep_loopSA TD (Z.to_nat (k_repeats K)) F K SPE sv 0 R m 0 d0 st R false LF x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 FR1 fc1 m1 s); try eassumption; try reflexivity; try apply fpk_refl; try (unfold SPE; apply bv_unsigned_in_range); try (unfold K; cbn [k_repeats]; lia); try (unfold K;cbn [k_repeats];unfold ARM_TICKS_MAX,SpinePureSA.TD_TICKS_S,SpinePureSA.NB_MAX;lia); try (exact ORG).
      + intros [status dF] st' R' ms' (PC & LE & POST). cbn [fst snd] in *. apply implMDA_ret. apply evtF_done. split; [exact LE|]. change (ac_gp F) with (bv_unsigned gp) in POST. unfold SPE in POST. rewrite !Z_to_bv_bv_unsigned in POST. match goal with H : tp = wz RATP_A |- _ => rewrite H end. exact POST.
  Qed.

  Lemma td_cut_from_segments : td_cut_schema.
  Proof. intros F K SPE sv af rep m0 R d st ms HC HT EK HB RV.
    eapply implMDA_mono; [eapply (SpineGlueTDSAU.teardown_glue_tdticksSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA FTDh FTDoh FTDit FTDot FTD2t FTD1 FTD2 EKK F K SPE sv af rep m0 R d st ms); eassumption|].
    intros r st' R' ms' (LE & AE & TK). split; [exact LE|]. split; [exact AE|exact (proj2 (SpineGlueTDSAU.tkA_alloc_n _ _ _ TK))].
  Qed.
  Theorem target_for_represented_slots :
    DriverSlotsA.target true RESV AI exit_kitA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA RESV zstepS zkill_def zkill_inf zkill_gz
         zser_def zser_inf zser_gz zser_fd) (fun _ _ => True).

  Proof using slots_empty represented_step frame_for_slots FL0 FJ FVOP FL0x FU0 FTDh FTDoh FTD1 FTDit FTDot FTD2 FTD2t EKK FE0aK FE0K FS0K LRSTAT LR_FA_READY_lawA LREMPTY LRHPN
    LRBEGIN FRK FREK FX FTK ENI.
    exact (target_from_td td_cut_from_segments).
  Qed.
  End RepresentedFrames.

  Theorem target_for_slots :
    DriverSlotsA.target true RESV AI exit_kitA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA RESV zstepS zkill_def zkill_inf zkill_gz
         zser_def zser_inf zser_gz zser_fd) (fun _ _ => True).

  Proof. apply target_for_represented_slots. intros F R d st m memory inv table. exact (slots_step d table). Qed.
  End ScopedFrames.

  Theorem target_run_glueSAU :
    DriverSlotsA.target true RESV AI exit_kitA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.runD_zlibSA RESV zstepS zkill_def zkill_inf zkill_gz
         zser_def zser_inf zser_gz zser_fd) (fun _ _ => True).

  Proof using FL0 FFL FJ FVOP FL0x FU0 FTDh FTDoh FTD1 FTDit FTDot FTD2 FTD2t EKK FE0aK FE0K FS0K LRSTAT LR_FA_READY_lawA LREMPTY LRHPN
    LRBEGIN FRK FREK FX FTK ENI.
    apply (target_for_slots (fun _ => True)).
    - intros;exact I.
    - intros d _ dx s _. apply DriverLoopModel.tall_true'.
    - unfold SAU_S04_FL.frag_FLx_stmtSAU_for in FFL |- *. intros.
      eapply FFL; first [eassumption | tauto].
  Qed.
End GlueSAU.
