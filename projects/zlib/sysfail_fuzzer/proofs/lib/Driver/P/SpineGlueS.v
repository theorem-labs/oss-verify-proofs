(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame Mem Cells Step RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibDS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure SpineTall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpineTallErrno.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame SSpInv SpineGlueSL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S02_R S_S03_L S_S04_FL S_S05_J S_S06_VOP S_S07_U0 S_S08_TD S_S09_E S_S10_SRE S_S11_X.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_ifaceX.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S01_T.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S01_TK S_S02_RK S_S09_EK S_S10_SREK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD DriverDFacts.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma exit_kit_outside_winS : forall (F : actxS) (W : Z -> Prop) a, ExitKitP.exit_kit_cellsP a -> pclientS F W a.
Proof.
  intros F W a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (R & N1 & N2 & N3 & N4).
  right; right. split; [unfold GLOBALS_TOP in *; lia|].
  unfold plib_wS. tauto.
Qed.

 
Lemma exit_kitS_pres : forall (F : actxS) (W : Z -> Prop) (m m' : mem), presS F W m m' -> ExitKitP.exit_kitP m -> ExitKitP.exit_kitP m'.
Proof.
  intros F W m m' PR K. apply (ExitKitP.exit_kitP_frame m m' K).
  intros a Ha HC. exact (PR a Ha (exit_kit_outside_winS F W a HC)).
Qed.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).



Section GlueMemS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LRHPN : LR_HP_NONE_lawS hp.
  Hypothesis LRBEGIN : LR_BEGIN_lawS librep.
  Hypothesis LREMPTY : LR_EMPTY_lawS librep.
  Hypothesis LRSTAT : LR_STATICS_lawS librep.

   
  Lemma hs_rel_empty_pwsS : forall n cs, hs_rel hp (repeat h_empty n) cs -> map (fun x : Z * Z * Z => snd (fst x)) cs = repeat 0 n.
  Proof.
    induction n as [|n IH]; intros [|[[k p] q] cs] R; cbn in R |- *; try contradiction; [reflexivity|].
    destruct R as [(E1 & HPN & _ & _) R']. cbn in HPN. apply (proj1 (LRHPN p)) in HPN. subst p. f_equal. apply IH. exact R'.
  Qed.
  Lemma pws_emptyS : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> d_h d = repeat h_empty 16 -> pws c = repeat 0 16%nat.
  Proof.
    intros PAY CFG d c REL HSE.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    rewrite HSE in HS. unfold pws. exact (hs_rel_empty_pwsS _ _ HS).
  Qed.

  Lemma MemInv_statics_okS : forall F d st m, MemInvS librep hp F d st m -> exists cs, cells_size cs = 88%nat /\ rw_cells psegsS m PDSL_STATICS cs.
  Proof. intros F d st m (c & LA & LBL & _ & _ & _ & _ & _ & _ & _ & LR & _). exact (LRSTAT m d (pws c) LA LBL LR). Qed.

  Lemma MemInv_empty_okS : forall F d st m, MemInvS librep hp F d st m -> Forall (fun e => h_kind e = 0) (d_h d) -> d_blocks d = [].
  Proof. intros F d st m (c & LA & LBL & _ & _ & _ & _ & _ & _ & _ & LR & _) HK. exact (proj2 (LREMPTY m d (pws c) LA LBL LR HK)). Qed.

  Lemma forall_empty_repeatS : forall (l : list (handle DslZlibS.zobj)), Forall (fun e => e = h_empty) l -> l = repeat h_empty (length l).
  Proof. induction l as [|e l IH]; intros H; [reflexivity|]. inversion H; subst. cbn. f_equal. apply IH. assumption. Qed.

   
  Lemma Begun_MemInv_okS : forall F (d : DS) st m, BegunPS hp F d st m -> begun_okS m d ->
    zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true -> zt_dict_ok (d_t d) = true -> zt_win_ok (d_t d) = true ->
    zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d \/ (exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL' /\ zt_errno (d_t d') = zt_errno (d_t d)) ->
    astr_okS m ->
    MemInvS librep hp F d st m.
  Proof.
    intros F d st m (c & LA & armed & far & pad1 & pad2 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & V & VR & WF & AC & EA & ELA & HP & R1 & R2 & R3
                     & R4 & Ha & Hf & L1 & L2 & ST & B) BOK HO1 HO2 HO3 HO4 HW HER HASTR.
    destruct B as (AEF & SO & BP & BC & I1 & I2 & I3 & ER & UP & UR & SYS & SB & BRK & MI & STK & AU).
    pose proof BOK as (HE & HBL & _).
    assert (HSE : d_h d = repeat h_empty 16).
    { rewrite (forall_empty_repeatS _ HE). rewrite (vw_h_len _ WF). reflexivity. }
    exists c, LA, []. rewrite app_nil_r.
    unfold statics_cells in ST.
    apply (proj1 (Startup_kit.rw_cells_app psegsS m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2;
             C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]
             [CB 48 (repeat (Z_to_bv 8 0) 48)])) in ST as [ST40 STI].
    cbn [cells_size csize Z.of_nat Nat.add Pos.of_succ_nat Pos.succ] in STI.
    assert (LR : librep m d (pws c) LA []).
    { rewrite ELA. apply (LRBEGIN m d (pws c) p1 p2 p3 p4 A1 A2 A3 A4
               [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16));
                C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
      - exact BOK.
      - exact (pws_emptyS _ _ d c VR HSE).
      - exact (vw_h_len _ WF).
      - exact HW.
      - reflexivity.
      - exact ST40.
      -  
        subst far. apply (proj1 (Startup_kit.rw_cells_app psegsS m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1] _)) in ST40 as [_ X].
        cbn [cells_size csize Nat.add] in X. replace (PDSL_STATICS + Z.of_nat 4) with (PDSL_STATICS + 4) in X by lia.
        apply (proj1 (Startup_kit.rw_cells_app psegsS m _ [C1 (Z_to_bv 8 1)] _)) in X as [X1 _].
        eapply rw_cells_recast; [exact X1| cbn; split; [reflexivity| exact I]| reflexivity| reflexivity].
      - exact STI.
      - exact R4.
      - exact HER. }
    assert (SC : scratch_ok m d LA).
    { split; [exact HO1|]. split; [exact HO2|]. split; [exact HO3|]. split; [exact HO4|].
      exists [], p1, p2, p3, p4, A1, A2, A3, A4, (repeat (Z_to_bv 8 0) (Z.to_nat 8192)), (repeat (Z_to_bv 8 0) (Z.to_nat 16384)),
        (repeat (Z_to_bv 8 0) (Z.to_nat 32768)).
      split; [exact ELA|]. split; [| split; [exact R1| split; [exact R2| exact R3]]].
      apply (proj1 (Startup_kit.rw_cells_app psegsS m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2] _)) in ST40
        as [_ ST'].
      cbn [cells_size csize Z.of_nat Nat.add Pos.of_succ_nat Pos.succ] in ST'. exact ST'. }
    repeat (split; [assumption|]).
     
    split; [intros i g _ Hg; rewrite HSE, KitFacts.nthN_nth, nth_repeat in Hg; discriminate| exact HASTR].
  Qed.
End GlueMemS.

#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation libT := (fun _ : DS => True).
#[local] Abbreviation LIT := (SpinePure.LI libT).

 
Lemma glue_getS : forall {B} (f : DS -> MDP B) d s Q ms,
  implM psegsS (f d d) s Q ms -> implM psegsS (bindD getD f d) s Q ms.
Proof.
  intros B f d s Q ms H. eapply (implMD_bind _ _ _ _ _ (fun r s' ms' => r = (d, d) /\ s' = s /\ ms' = ms)).
  - apply implMD_get. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
Qed.
Lemma glue_modifyS : forall {B} g (f : unit -> MDP B) d s Q ms,
  implM psegsS (f tt (g d)) s Q ms -> implM psegsS (bindD (modify g) f d) s Q ms.
Proof.
  intros B g f d s Q ms H. eapply (implMD_bind _ _ _ _ _ (fun r s' ms' => r = (tt, g d) /\ s' = s /\ ms' = ms)).
  - unfold modify. apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H.
Qed.
Lemma glue_pureS : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s Q ms,
  implM psegsS (f (fst (h d)) (snd (h d))) s Q ms -> implM psegsS (bindD (pureD h) f d) s Q ms.
Proof.
  intros A B h f d s Q ms H. eapply (implMD_bind _ _ _ _ _ (fun r s' ms' => r = h d /\ s' = s /\ ms' = ms)).
  - apply implMD_pure. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). rewrite <- E in H. cbn in H. exact H.
Qed.
Lemma glue_retS : forall {A} (a : A) d s (Q : A * DS -> PState -> machine_state -> Prop) ms,
  Q (a, d) s ms -> implM psegsS (ret a d) s Q ms.
Proof. intros A a d s Q ms H. unfold ret. apply implMD_ret. apply evt_done. exact H. Qed.



Section GlueS.
  Context {rc : runConstT}.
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
  #[local] Abbreviation MINV := (MemInvS librep hp).

  Hypothesis FL0 : S_S03_L.frag_L0_stmtS librep hp.
  Hypothesis FFL : S_S04_FL.frag_FLx_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Hypothesis FJ : S_S05_J.frag_J_stmtS librep hp.
  Hypothesis FVOP : S_S06_VOP.frag_VOP_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Hypothesis FL0x : S_S03_L.frag_L0x_stmtS librep hp.
  Hypothesis FU0 : S_S07_U0.frag_U0_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Hypotheses (FTDh : S_S08_TD.frag_TD_head_stmtS) (FTDoh : S_S08_TD.frag_TD_ohead_stmtS)
             (FTD1 : S_S08_TD.frag_TD1_body_stmtS zkill_def zkill_inf zkill_gz librep hp)
             (FTDit : S_S08_TD.frag_TD_itail_stmtS) (FTDot : S_S08_TD.frag_TD_otail_stmtS)
             (FTD2 : S_S08_TD.frag_TD2_body_stmtS zkill_def zkill_inf zkill_gz librep hp) (FTD2t : S_S08_TD.frag_TD2_tail_stmtS).
  Hypotheses (FE0aK : S_S09_EK.frag_E0a_keep_stmtS librep hp) (FE0K : S_S09_EK.frag_E0_keep_stmtS hp)
             (FS0K : S_S10_SREK.frag_S0_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp).
  Hypothesis LRSTAT : LR_STATICS_lawS librep.
  Hypothesis LREMPTY : LR_EMPTY_lawS librep.
  Hypothesis LRHPN : LR_HP_NONE_lawS hp.
  Hypothesis LRBEGIN : LR_BEGIN_lawS librep.
  Hypotheses (FRK : S_S02_RK.frag_R_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp)
             (FREK : S_S10_SREK.frag_RE_keep_stmtS hp) (FX : S_S11_X.frag_X_stmtS).
  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation TD1BODY k := (fun i : N => bindD (handle_at i) (fun e => if h_kind e =? k then dsl_hclear KILL i else ret tt)).
  #[local] Abbreviation GZT := GZCLOSE_TICKS_S.

  

  Definition loop_pcS (d : DS) : Z := if d_pc d <? zlength (d_prog d) then S_LOOP_HEAD else S_UNREACHED.
  Definition loop_a0S (d : DS) : word := wz (Z.b2z (d_pc d <? zlength (d_prog d))).

   
  Definition at_headS (F : actxS) (K : spconstS) (sv : svregsS) (af : bool) (rep nb : Z) (m0 : mem) (d : DS) (st : PState)
      (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : pslotsS),
      ms = MS (lregsS F x1 x5 x6 x7 x8 (loop_a0S d) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz (loop_pcS d)) fc None m
              (seg_rom psegsS)
      /\ frm0 fc /\ MINV F d st m /\ sprivS F s sv m /\ slots_invS F K s /\ flags_slotsS s af /\ ps_rep s = rep
      /\ presS F (winSpS F) m0 m /\ LIT nb d /\ dconstS K d /\ bud_post d /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t d)).

   
  Lemma frame_glueS : forall F K sv af rep nb m0 d st ms,
    spctx_okS F K -> loop_live d = true -> at_headS F K sv af rep nb m0 d st ms -> ExitKitP.exit_kitP m0 ->
    implM psegsS (frame_iterD ps_so set_so_ps TGT d) st
          (fun r st' ms' => at_headS F K sv af rep nb m0 (snd r) st' ms'
                            /\ d_budget (snd r) = d_budget d + 1 /\ d_step_max (snd r) = d_step_max d) ms.
  Proof.
    intros F K sv af rep nb m0 d st ms HC Hlive
      (x1 & x5 & x6 & x7 & x8 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x25 & x26 & x28 & x29 & x30 & x31 & FR & fc & m & s
       & -> & Hfc & HM & HS & HSI & HF & HRP & HP & HLI & HK & HBUD & HSOK) EK0.
    assert (HSOK2 : SysOkD.sys_ok (DslZlibS.zt_sys (d_t (snd (l0_d d))))) by (exact (sysok_sameS d _ (l0_d_t d) HSOK)).
    pose proof (l0_factsS nb d HLI Hlive) as LF. cbv zeta in LF.
    destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16
                    & B17 & B18 & B19 & B20 & B21 & B22).
    assert (HK2 : dconstS K (snd (l0_d d))) by (eapply dconstS_eq; [exact HK| ..]; assumption).
     
    assert (PCL : (d_pc d <? zlength (d_prog d)) = true)
      by (pose proof Hlive as H; unfold loop_live in H; apply andb_prop in H; exact (proj1 H)).
    unfold loop_pcS, loop_a0S. rewrite PCL. change (Z.b2z true) with 1.
    pose proof (FL0 F K d st m s sv x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc HC HM HS HK Hlive Hvr) as EV.
    rewrite (surjective_pairing (l0_d d)) in EV. cbv beta iota zeta in EV.
    eapply implM_evt; [exact EV|]. intros ms2 (y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & _ & HM2 & HS2 & HP2). clear EV.
    assert (EK2 : ExitKitP.exit_kitP m2) by exact (exit_kitS_pres _ _ _ _ HP2 (exit_kitS_pres _ _ _ _ HP EK0)).
     
    unfold frame_iterD. rewrite frame_hdrD_eq. apply glue_pureS. apply glue_modifyS.
    replace (sd_budget (sd_nbits (snd (hdr_d d)) 0) (d_budget (snd (hdr_d d)) + 1)) with (snd (l0_d d)) by (rewrite l0_d_eq; reflexivity).
    replace (fst (hdr_d d)) with (fst (l0_d d)) by (rewrite l0_d_eq; reflexivity).
    change DSL_OP_VM with 255.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => exists (z1 z5 z6 z7 z8 z10 z11 z12 z13 z14 z15 z16 z17 z20 z25 z26 z28 z29 z30 z31 : word) FR' fc' m',
              ms' = MS (lregsS F z1 z5 z6 z7 z8 z10 z11 z12 z13 z14 z15 z16 z17 z20 z25 z26 z28 z29 z30 z31) FR' (wz S_JOIN) fc' None m' (seg_rom psegsS)
              /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m'
              /\ LIT nb (sd_pc (snd r) (d_fe (snd r))) /\ d_budget (snd r) = d_budget d + 1 /\ d_step_max (snd r) = d_step_max d
              /\ dconstS K (snd r) /\ bud_post (snd r) /\ SysOkD.sys_ok (DslZlibS.zt_sys (d_t (snd r))))).
    - destruct (Z.eqb_spec (fst (l0_d d)) 255) as [E255|NE255].
      +  
        rewrite E255. cbn [Z.eqb Pos.eqb]. eapply implMD_mono.
        * eapply SpineTall.implMD_tallS; [| apply SpineTall.dsl_vopD_vfT].
          eapply (FVOP F K (snd (l0_d d)) st m2 s sv); try eassumption.
        * intros [u d3] st' ms' ((z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z20 & z25 & z26 & z28 & z29 & z30
                                  & z31 & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3) & V3). cbn [fst snd] in *.
          pose proof (vop_factsS nb d d3 HLI Hlive V3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          eexists z1, z5, z6, z7, z8, z10, z11, z12, z13, z14, z15, z16, z17, z20, z25, z26, z28, z29, z30, z31, FR', fc', m'.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|].
          split; [eapply presS_trans; [exact HP| eapply presS_trans; [exact HP2| exact HP3]]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|]. split; [eapply dconstS_eq; [exact HK| ..]; assumption|].
          split; [eapply (bud_post_sameS d d3); [rewrite (SpinePure.vf_h _ _ _ _ _ V3); exact B15| rewrite (SpinePure.vf_steps _ _ _ _ _ V3); exact B7| exact HBUD]|].
          exact (sysok_sameS _ d3 (SpinePure.vf_t _ _ _ _ _ V3) HSOK2).
      +  
        replace (fst (l0_d d) =? 255) with false by (symmetry; apply Z.eqb_neq; exact NE255).
        pose proof (fl_preS nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6). cbv zeta in P1.
        eapply implMD_mono.
        * eapply (FFL F K (snd (l0_d d)) st m2 s sv (fst (l0_d d))); try eassumption.
          all: first [unfold l0_d; destruct (hdr_d d); reflexivity
                     | eapply (bud_pre_bumpS d); [exact B15| exact B7| pose proof (vw_steps _ (di_wf _ (SpinePure.li_dinv _ _ _ HLI))); lia| exact HBUD]].
        * intros [u d3] st' ms' (z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z20 & z25 & z26 & z28 & z29 & z30 & z31
                                 & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3 & FR3 & BU3 & SO3). cbn [fst snd] in *.
          pose proof (fl_factsS nb d _ d3 HLI Hlive FR3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          eexists z1, z5, z6, z7, z8, z10, z11, z12, z13, z14, z15, z16, z17, z20, z25, z26, z28, z29, z30, z31, FR', fc', m'.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|].
          split; [eapply presS_trans; [exact HP| eapply presS_trans; [exact HP2| exact HP3]]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|].
          split; [eapply dconstS_eq; [exact HK| ..]; assumption| split; [exact BU3| exact SO3]].
    -  
      intros [] d3 st' ms' (z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z20 & z25 & z26 & z28 & z29 & z30 & z31
                            & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3 & L3 & C1 & C2 & HK3 & BU3 & SO3).
      cbn [fst snd]. unfold modify. apply implMD_modify. cbn [fst snd].
      pose proof (FJ F K d3 st' m' s sv z1 z5 z6 z7 z8 z10 z11 z12 z13 z14 z15 z16 z17 z20 z25 z26 z28 z29 z30 z31 FR' fc' HC HM3 HS3 HK3) as EV.
      eapply evt_mono; [exact EV|]. intros ms4 (m4 & -> & HM4 & HS4 & HP4).
      split; [| cbn; auto].
      eexists z1, z5, z6, z7, z8, (wz (d_fe d3)), (wz (zlength (d_prog d3))), z13, z14, z15, z16, z17, z20, z25, z26, z28, z29, z30, z31,
        FR', fc', m4, s.
      split; [unfold loop_pcS, loop_a0S; cbn; destruct (d_fe d3 <? zlength (d_prog d3)); reflexivity|].
      split; [exact Hfc'|]. split; [exact HM4|]. split; [exact HS4|]. split; [exact HSI|]. split; [exact HF|]. split; [exact HRP|].
      split; [eapply presS_trans; [exact HP3| exact HP4]|]. split; [exact L3|]. split; [eapply dconstS_eq; [exact HK3| ..]; reflexivity|].
      split; [eapply (bud_post_sameS d3); [reflexivity| reflexivity| exact BU3]| exact SO3].
  Qed.

   
  Lemma frames_glueS : forall fuel F K sv af rep nb m0 d st ms,
    spctx_okS F K -> Z.of_nat fuel = d_step_max d - d_budget d -> at_headS F K sv af rep nb m0 d st ms -> ExitKitP.exit_kitP m0 ->
    implM psegsS (run_framesD ps_so set_so_ps TGT fuel d) st
          (fun r st' ms' => at_headS F K sv af rep nb m0 (snd r) st' ms' /\ loop_live (snd r) = false) ms.
  Proof.
    induction fuel as [|f IH]; intros F K sv af rep nb m0 d st ms HC Hfuel HA EK0; cbn [run_framesD]; apply glue_getS.
    - destruct (loop_live d) eqn:E.
      + exfalso. unfold loop_live in E. apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E. cbn in Hfuel. lia.
      + apply glue_retS. cbn [fst snd]. auto.
    - destruct (loop_live d) eqn:E.
      + eapply implMD_bind; [apply frame_glueS; [exact HC| exact E| exact HA| exact EK0]|].
        intros [] d1 st1 ms1 (HA1 & HB1 & HS1). cbn [fst snd] in *. apply IH; [exact HC| lia| exact HA1| exact EK0].
      + apply glue_retS. cbn [fst snd]. auto.
  Qed.

   
  Definition at_tdS (F : actxS) (K : spconstS) (sv : svregsS) (af : bool) (rep : Z) (m0 : mem) (d : DS) (st : PState)
      (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : pslotsS),
      ms = MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_TD_HEAD) fc None m (seg_rom psegsS)
      /\ frm0 fc /\ MINV F d st m /\ sprivS F s sv m /\ slots_invS F K s /\ flags_slotsS s af /\ ps_rep s = rep
      /\ presS F (winSpS F) m0 m /\ dinv d /\ dconstS K d.

   
  Lemma unreached_glueS : forall F K sv af rep nb m0 d st ms,
    spctx_okS F K -> loop_live d = false -> at_headS F K sv af rep nb m0 d st ms ->
    implM psegsS (dsl_unreachedD ps_so set_so_ps TGT d) st
          (fun r st' ms' => at_tdS F K sv af rep m0 (snd r) st' ms' /\ pkeepS d (snd r)) ms.
  Proof.
    intros F K sv af rep nb m0 d st ms HC Hdead HA.
    destruct HA as (x1 & x5 & x6 & x7 & x8 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x25 & x26 & x28 & x29 & x30 & x31 & FR & fc & m & s
                    & -> & Hfc & HM & HS & HSI & HF & HRP & HP & HLI & HK & _ & _).
    pose proof (SpinePure.li_dinv _ _ _ HLI) as Hd. pose proof (di_wf _ Hd) as W.
    assert (Hvr : vroom d).
    { destruct HLI as [Hd' Hl Hnb Hsm Han Hob Hnc Hnf]. destruct W. unfold vroom, SpinePure.FRAME_OUT in *. lia. }
     
    assert (POST : forall ms0, implM psegsS (dsl_unreachedD ps_so set_so_ps TGT d) st
                    (fun r st' ms' => (exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31 : word)
                                               (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                         ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31)
                                  FR' (wz S_TD_HEAD) fc' None m' (seg_rom psegsS)
                         /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m') /\ dinv (snd r)
                         /\ SpineTall.ukeep d (snd r)) ms0 ->
                    implM psegsS (dsl_unreachedD ps_so set_so_ps TGT d) st
                      (fun r st' ms' => at_tdS F K sv af rep m0 (snd r) st' ms' /\ pkeepS d (snd r)) ms0).
    { intros ms0 H. eapply implMD_mono; [exact H|].
      intros [u d'] st' ms' ((y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y25 & y26 & y28 & y29 & y30 & y31
                              & FR' & fc' & m' & -> & Hfc' & HM' & HS' & HP') & Hd' & UK). cbn [fst snd] in *.
      destruct UK. split; [| constructor; assumption].
      eexists y1, y5, y6, y7, y8, y10, y11, y12, y13, y14, y15, y16, y17, y20, y25, y26, y28, y29, y30, y31, FR', fc', m', s.
      split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM'|]. split; [exact HS'|]. split; [exact HSI|]. split; [exact HF|].
      split; [exact HRP|]. split; [eapply presS_trans; [exact HP| exact HP']|]. split; [exact Hd'|].
      eapply dconstS_eq; [exact HK| ..]; assumption. }
    apply POST.
    assert (TU : forall ms0, implM psegsS (dsl_unreachedD ps_so set_so_ps TGT d) st
                   (fun r st' ms' => (exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31 : word)
                                              (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                        ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31)
                                 FR' (wz S_TD_HEAD) fc' None m' (seg_rom psegsS)
                        /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m')) ms0 ->
                   implM psegsS (dsl_unreachedD ps_so set_so_ps TGT d) st
                     (fun r st' ms' => (exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31 : word)
                                                (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                          ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31)
                                   FR' (wz S_TD_HEAD) fc' None m' (seg_rom psegsS)
                          /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m') /\ dinv (snd r)
                          /\ SpineTall.ukeep d (snd r)) ms0).
    { intros ms0 H. eapply implMD_mono.
      - eapply SpineTall.implMD_tallS; [exact H|].
        exact (SpineTall.dsl_unreachedD_T zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd nb d HLI Hdead).
      - intros p s' ms' [A B]. exact (conj A B). }
    apply TU.
    unfold loop_pcS, loop_a0S. destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))) as [Hlt|Hge].
    -  
      change (Z.b2z true) with 1.
      assert (Hbud : d_step_max d <= d_budget d).
      { unfold loop_live in Hdead. rewrite (proj2 (Z.ltb_lt _ _) Hlt) in Hdead. cbn in Hdead. apply Z.ltb_ge in Hdead. exact Hdead. }
      eapply implM_evt; [apply (FL0x F K d st m s sv); eassumption|]. intros ms1 ->.
      replace (wz 1) with (wz (if d_pc d <? zlength (d_prog d) then 1 else 0)) by (rewrite (proj2 (Z.ltb_lt _ _) Hlt); reflexivity).
      eapply (FU0 F K d st m s sv); eassumption.
    -  
      change (Z.b2z false) with 0.
      replace (wz 0) with (wz (if d_pc d <? zlength (d_prog d) then 1 else 0)) by (rewrite (proj2 (Z.ltb_ge _ _) Hge); reflexivity).
      eapply (FU0 F K d st m s sv); eassumption.
  Qed.

   
  Lemma td1_loopS : forall cnt F K sv (rep : Z) m0 (k i : Z) acc d st
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okS F K -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i -> 1 <= k <= 64 ->
    frm0 fc -> MINV F d st m -> sprivS F s sv m -> presS F (winSpS F) m0 m -> dinv d -> dconstS K d ->
    ExitKitP.exit_kitP m0 -> d_alloc_n d + Z.of_nat cnt * GZT < 2^31 ->
    implM psegsS (mrep_aux cnt (Z.to_N i) (TD1BODY k) acc d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsS F y1 y5 y6 y7 (wz k) y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) (wz (ac_sp F + S_VH_OFF + 24 * 16)) x26
                            y28 y29 y30 y31)
                    FR' (wz S_S08_TD.S_TD_OTAIL) fc' None m' (seg_rom psegsS)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m' /\ dinv (snd r)
           /\ tkeepS (Z.of_nat cnt * GZT) d (snd r))
      (MS (lregsS F x1 x5 x6 x7 (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz (ac_sp F + S_VH_OFF + 24 * i)) x26 x28 x29 x30 x31)
          FR (wz S_S08_TD.S_TD_ISTEP) fc None m (seg_rom psegsS)).
  Proof.
    induction cnt as [|cnt IH]; intros F K sv rep m0 k i acc d st x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc m s
      HC Hcnt Hsum Hi Hk Hfc HM HS HP Hd HK EK0 HB; [lia|].
    pose proof (proj1 HC) as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in CE, ALO, AAB.
    cbn [mrep_aux]. eapply implMD_bind.
    - eapply (FTD1 F K d st m s sv k i); try eassumption.
       
      all: first [exact (exit_kitS_pres _ _ _ _ HP EK0) | lia
                 | (lazymatch goal with |- _ + ?c < _ => change c with 15 end; unfold GZCLOSE_TICKS_S in HB; lia)].
    - intros e d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m'
                           & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & TR1 & _ & _).
      cbn [fst snd] in *. pose proof (td1_rel_tkeepS _ _ _ _ TR1) as [TK1 L1].
      pose proof (tk_alloc_n _ _ _ TK1) as TA1.
      eapply implM_evt; [apply (FTDit F k i); unfold S_TR_FRAME; lia|]. intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      +  
        replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux]. apply glue_retS. cbn [fst snd].
        replace (i + 1) with 16 by lia.
        eexists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [eapply presS_trans; [exact HP| exact HP1]|]. split; [exact Hd1|].
        eapply tkeepS_mono; [exact TK1| lia].
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implMD_mono; [eapply (IH F K sv rep m0 k (i + 1)); try eassumption; try lia|].
        { eapply presS_trans; [exact HP| exact HP1]. }
        { eapply tkeepS_dconst; [exact TK1| exact HK]. }
        intros [l d2] st2 ms3 (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2
                               & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2).
        cbn [fst snd] in *.
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]).
        eapply tkeepS_mono; [eapply tkeepS_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; lia].
  Qed.

   
  Lemma td_desc_loopS : forall k F K sv (rep : Z) m0 d st
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okS F K -> (1 <= k <= 64)%nat ->
    frm0 fc -> MINV F d st m -> sprivS F s sv m -> presS F (winSpS F) m0 m -> dinv d -> dconstS K d ->
    ExitKitP.exit_kitP m0 -> d_alloc_n d + Z.of_nat k * (16 * GZT) < 2^31 ->
    implM psegsS (clear_kinds_descD TGT k d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 (wz 0) y25 x26 y28 y29 y30 y31)
                    FR' (wz S_S08_TD.S_TD2_STEP) fc' None m' (seg_rom psegsS)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m' /\ dinv (snd r)
           /\ tkeepS (Z.of_nat k * (16 * GZT)) d (snd r))
      (MS (lregsS F x1 x5 x6 x7 (wz (Z.of_nat k)) x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (ac_sp F + S_VH_OFF)) x26 x28 x29 x30 x31)
          FR (wz S_S08_TD.S_TD_ISTEP) fc None m (seg_rom psegsS)).
  Proof.
    induction k as [|k IH]; intros F K sv rep m0 d st x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc m s
      HC Hk Hfc HM HS HP Hd HK EK0 HB; [lia|].
    cbn [clear_kinds_descD].
    set (PI := fun (d1 : DS) st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsS F y1 y5 y6 y7 (wz (Z.of_nat (S k))) y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) (wz (ac_sp F + S_VH_OFF + 24 * 16))
                            x26 y28 y29 y30 y31)
                    FR' (wz S_S08_TD.S_TD_OTAIL) fc' None m' (seg_rom psegsS)
           /\ frm0 fc' /\ MINV F d1 st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m' /\ dinv d1 /\ tkeepS (16 * GZT) d d1).
    eapply (implMD_bind _ _ _ _ _ (fun r => PI (snd r))).
    -  
      unfold clear_kindD. cbn [dtD_limits dtD_kill zlib_targetSP zlib_targetS zlib_targetS_e]. unfold mrep.
      eapply (implMD_bind _ _ _ _ _ (fun r => PI (snd r))).
      + replace (ac_sp F + S_VH_OFF) with (ac_sp F + S_VH_OFF + 24 * 0) by lia. change 0%N with (Z.to_N 0). subst PI.
        exact (td1_loopS (N.to_nat (DSL_HANDLES Lz)) F K sv rep m0 (Z.of_nat (S k)) 0 [] d st
                 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc m s
                 HC ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia) Hfc HM HS HP Hd HK
                 EK0 ltac:(cbn; unfold GZCLOSE_TICKS_S in HB |- *; lia)).
      + intros l d1 st1 ms1 H1. apply glue_retS. exact H1.
    - subst PI. intros [] d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m'
                                      & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & TK1).
      cbn [fst snd] in *.
      eapply implM_evt; [apply (FTDot F (Z.of_nat (S k))); lia|]. intros ms2 ->.
      destruct k as [|k'].
      +  
        cbn [clear_kinds_descD]. apply glue_retS. cbn [fst snd Z.of_nat Pos.of_succ_nat Z.ltb Z.compare Pos.compare].
        eexists y1, y5, y6, y7, (wz 1), (wz (1 - 1)), y11, y12, y13, y14, y15, y16, y17, (wz (ac_sp F + S_VH_OFF + 24 * 16)), y28, y29, y30, y31,
          FR', fc', m'.
        repeat (split; [first [reflexivity| eassumption]|]). eapply tkeepS_mono; [exact TK1| lia].
      + replace (1 <? Z.of_nat (S (S k'))) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implM_evt; [apply (FTDoh F (Z.of_nat (S (S k')) - 1))|]. intros ms3 ->.
        replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia.
        pose proof (tk_alloc_n _ _ _ TK1) as TA1.
        eapply implMD_mono; [eapply (IH F K sv rep m0 d1 st1); try eassumption;
                             [lia| eapply tkeepS_dconst; [exact TK1| exact HK]| unfold GZCLOSE_TICKS_S in HB, TA1 |- *; lia]|].
        intros [u d2] st2 ms4 (z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z25 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2
                               & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2).
        cbn [fst snd] in *.
        eexists z1, z5, z6, z7, z8, z10, z11, z12, z13, z14, z15, z16, z17, z25, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]).
        eapply tkeepS_mono; [eapply tkeepS_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; lia].
  Qed.

   
  Lemma td2_loopS : forall cnt F K sv (rep : Z) m0 (i : Z) acc d st
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okS F K -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    frm0 fc -> MINV F d st m -> sprivS F s sv m -> presS F (winSpS F) m0 m -> dinv d -> dconstS K d ->
    length (d_h d) = 16%nat -> (forall j, (j < Z.to_N i)%N -> nthN j (d_h d) h_empty = h_empty) ->
    ExitKitP.exit_kitP m0 -> d_alloc_n d + Z.of_nat cnt * GZT < 2^31 ->
    implM psegsS (mrep_aux cnt (Z.to_N i) (fun j => dsl_hclear KILL j) acc d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsS F y1 y5 y6 y7 x8 y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) x25 x26 y28 y29 y30 y31)
                    FR' (wz S_E0) fc' None m' (seg_rom psegsS)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m' /\ dinv (snd r)
           /\ tkeepS (Z.of_nat cnt * GZT) d (snd r) /\ SpinePure.slots_empty (snd r))
      (MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x25 x26 x28 x29 x30 x31) FR (wz S_S08_TD.S_TD2_STEP) fc None m
          (seg_rom psegsS)).
  Proof.
    induction cnt as [|cnt IH]; intros F K sv rep m0 i acc d st x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 FR fc m s
      HC Hcnt Hsum Hi Hfc HM HS HP Hd HK Hlen Hbelow EK0 HB; [lia|].
    cbn [mrep_aux]. eapply implMD_bind.
    - eapply (FTD2 F K d st m s sv i); try eassumption.
       
      all: first [exact (exit_kitS_pres _ _ _ _ HP EK0) | lia
                 | (lazymatch goal with |- _ + ?c < _ => change c with 15 end; unfold GZCLOSE_TICKS_S in HB; lia)].
    - intros e d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m'
                           & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & HR1 & _ & _).
      cbn [fst snd] in *. pose proof (hclear_rel_tkeepS _ _ _ HR1) as (TK1 & L1 & S1 & S2).
      pose proof (tk_alloc_n _ _ _ TK1) as TA1.
      assert (Hbelow1 : forall j, (j < Z.to_N (i + 1))%N -> nthN j (d_h d1) h_empty = h_empty).
      { intros j Hj. destruct (N.eq_dec j (Z.to_N i)) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Hbelow. lia. }
      eapply implM_evt; [apply (FTD2t F i); lia|]. intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      + replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux]. apply glue_retS. cbn [fst snd].
        replace (i + 1) with 16 in * by lia.
        eexists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [eapply presS_trans; [exact HP| exact HP1]|]. split; [exact Hd1|]. split; [eapply tkeepS_mono; [exact TK1| lia]|].
        apply SpinePure.slots_empty_of; [rewrite L1; exact Hlen|]. intros j Hj. apply Hbelow1. lia.
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implMD_mono;
          [eapply (IH F K sv rep m0 (i + 1)); try eassumption; try lia;
           first [eapply presS_trans; [exact HP| exact HP1]| eapply tkeepS_dconst; [exact TK1| exact HK]| rewrite L1; exact Hlen
                 | (unfold GZCLOSE_TICKS_S in HB, TA1 |- *; lia)]|].
        intros [l d2] st2 ms3 (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2
                               & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2 & SE2).
        cbn [fst snd] in *.
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]).
        split; [eapply tkeepS_mono; [eapply tkeepS_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; lia]| exact SE2].
  Qed.

   
  Definition at_endS (F : actxS) (K : spconstS) (sv : svregsS) (af : bool) (rep : Z) (m0 : mem) (d : DS) (st : PState)
      (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : pslotsS),
      ms = MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_E0) fc None m (seg_rom psegsS)
      /\ frm0 fc /\ MINV F d st m /\ sprivS F s sv m /\ slots_invS F K s /\ flags_slotsS s af /\ ps_rep s = rep
      /\ presS F (winSpS F) m0 m /\ dinv d /\ dconstS K d /\ SpinePure.slots_empty d.

   
  Lemma teardown_glueS : forall F K sv af rep m0 d st ms,
    spctx_okS F K -> at_tdS F K sv af rep m0 d st ms ->
    ExitKitP.exit_kitP m0 -> d_alloc_n d + (64 * (16 * GZT) + 16 * GZT) < 2^31 ->
    implM psegsS (teardownD TGT d) st
          (fun r st' ms' => at_endS F K sv af rep m0 (snd r) st' ms' /\ tkeepS (64 * (16 * GZT) + 16 * GZT) d (snd r)) ms.
  Proof.
    intros F K sv af rep m0 d st ms HC (x1 & x5 & x6 & x7 & x8 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x25 & x26 & x28 & x29
                                        & x30 & x31 & FR & fc & m & s & -> & Hfc & HM & HS & HSI & HF & HRP & HP & Hd & HK) EK0 HB.
    eapply implM_evt; [apply (FTDh F)|]. intros ms1 ->.
    unfold teardownD. cbn [dtD_limits dtD_kill zlib_targetSP zlib_targetS zlib_targetS_e]. eapply implMD_bind.
    - change (Z.to_nat (DSL_KIND_MAX Lz)) with 64%nat. replace (wz 64) with (wz (Z.of_nat 64)) by reflexivity.
      eapply (td_desc_loopS 64 F K sv rep m0 d st); try eassumption.
      all: first [lia | (unfold GZCLOSE_TICKS_S in HB |- *; lia)].
    - intros [] d1 st1 ms2 (y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y25 & y28 & y29 & y30 & y31 & FR' & fc'
                            & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & TK1).
      cbn [fst snd] in *.
      set (PI := fun (d2 : DS) st' ms' => exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word) FR2 fc2 m2,
           ms' = MS (lregsS F z1 z5 z6 z7 y8 z10 z11 z12 z13 z14 z15 z16 z17 (wz 16) y25 x26 z28 z29 z30 z31) FR2 (wz S_E0) fc2 None m2
                    (seg_rom psegsS)
           /\ frm0 fc2 /\ MINV F d2 st' m2 /\ sprivS F s sv m2 /\ presS F (winSpS F) m0 m2 /\ dinv d2
           /\ tkeepS (Z.of_nat 16 * GZT) d1 d2 /\ SpinePure.slots_empty d2).
      eapply (implMD_bind _ _ _ _ _ (fun r => PI (snd r))); subst PI.
      + unfold mrep. change 0%N with (Z.to_N 0).
        eapply (td2_loopS (N.to_nat (DSL_HANDLES Lz)) F K sv rep m0 0 []); try eassumption; try (cbn; lia).
        all: try exact (vw_h_len _ (di_wf _ Hd1)). all: try (intros j Hj; lia). all: try (eapply tkeepS_dconst; [exact TK1| exact HK]).
        all: try (pose proof (tk_alloc_n _ _ _ TK1) as TA1; cbn; unfold GZCLOSE_TICKS_S in HB, TA1 |- *; lia).
      + intros l d2 st2 ms3 (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2
                             & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2 & SE2).
        cbn [fst snd] in *. apply glue_retS. cbn [fst snd].
        assert (TK : tkeepS (64 * (16 * GZT) + 16 * GZT) d d2).
        { eapply tkeepS_mono; [eapply tkeepS_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; cbn; lia]. }
        split; [| exact TK].
        eexists z1, z5, z6, z7, y8, z10, z11, z12, z13, z14, z15, z16, z17, (wz 16), y25, x26, z28, z29, z30, z31, FR2, fc2, m2, s.
        repeat (split; [first [reflexivity| eassumption]|]). split; [eapply tkeepS_dconst; [exact TK| exact HK]| exact SE2].
  Qed.

   
  #[local] Abbreviation SUMST := (SpinePure.summary_state zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Lemma glue_endS : forall {B} (f : unit -> MDP B) (d : DS) s Q ms,
    implM psegsS (f tt (sd_t d (zt_end (d_t d)))) s Q ms -> implM psegsS (bindD (dtD_end TGT) f d) s Q ms.
  Proof.
    intros B f d s Q ms H. eapply (implMD_bind _ _ _ _ _ (fun r s' ms' => r = (tt, sd_t d (zt_end (d_t d))) /\ s' = s /\ ms' = ms)).
    - cbn [dtD_end zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_endS, tget. apply glue_pureS. cbn [fst snd].
      unfold tput, modify. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.

  Lemma dinv_sd_tS : forall (d : DS) t, dinv d -> dinv (sd_t d t).
  Proof. intros d t [W L A H00 HB HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
  Lemma dinv_summaryS : forall rep (d : DS), dinv d -> dinv (SUMST rep d).
  Proof.
    intros rep d [W L A H00 HB HID]. unfold SpinePure.summary_state. destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    all: constructor.
  Qed.

   
  Definition at_summedS (F : actxS) (K : spconstS) (sv : svregsS) (af : bool) (rep : Z) (m0 : mem) (d : DS) (st : PState)
      (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem) (s : pslotsS),
      ms = MS (lregsS F x1 x5 x6 x7 (wz 0x4010) x10 x11 x12 x13 x14 x15 x16 x17 (wz (pk_cfg_len (ac_k F))) (wz (ac_cfg F)) x26
                      x28 x29 x30 x31) FR (wz S_S10_SRE.S_RE) fc None m (seg_rom psegsS)
      /\ frm0 fc /\ SummedPS hp F d st m /\ sprivS F s sv m /\ slots_invS F K s /\ flags_slotsS s af /\ ps_rep s = rep
      /\ presS F (winSpS F) m0 m /\ dinv d /\ dconstS K d /\ SpinePure.slots_empty d /\ d_arena d = [] /\ d_blocks d = []
      /\ astr_okS m.

  Lemma body_glueS : forall F K sv af rep nb m0 d st ms,
    spctx_okS F K -> 0 <= rep < k_repeats K -> at_headS F K sv af rep nb m0 d st ms -> d_budget d = 0 -> ExitKitP.exit_kitP m0 ->
    implM psegsS (rbodyD raw_free ps_so set_so_ps TGT rep d) st
          (fun r st' ms' => at_summedS F K sv af rep m0 (snd r) st' ms' /\ fst r = (d_failed (snd r), d_saw_liberr (snd r))
                            /\ d_alloc_n (snd r) <= nb + ARM_TICKS_MAX * 65536 + SpinePure.TD_TICKS_S
                            /\ (exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL' /\ zt_errno (d_t d') = zt_errno (d_t (snd r)))) ms.
  Proof.
    intros F K sv af rep nb m0 d st ms HC Hrep HA HB0 EK0.
    assert (HLI : LIT nb d).
    { destruct HA as (x1 & x5 & x6 & x7 & x8 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x25 & x26 & x28 & x29 & x30 & x31 & FR & fc & m & s
                      & _ & _ & _ & _ & _ & _ & _ & _ & HLI & _). exact HLI. }
    pose proof (di_wf _ (SpinePure.li_dinv _ _ _ HLI)) as W.
    unfold rbodyD. apply glue_getS.
     
    eapply implMD_bind; [apply (frames_glueS _ F K sv af rep nb m0); [exact HC| rewrite Z2Nat.id; [reflexivity| pose proof (vw_budget _ W); lia]
                                                                    | exact HA| exact EK0]|].
    intros [] d2 st2 ms2 [HA2 Hdead2]. cbn [fst snd] in *.
    assert (HLI2 : LIT nb d2).
    { destruct HA2 as (x1 & x5 & x6 & x7 & x8 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x25 & x26 & x28 & x29 & x30 & x31 & FR & fc & m
                       & s & _ & _ & _ & _ & _ & _ & _ & _ & HLI2 & _). exact HLI2. }
     
    eapply implMD_bind; [apply (unreached_glueS F K sv af rep nb m0); [exact HC| exact Hdead2| exact HA2]|].
    intros [] d3 st3 ms3 [HT3 PK3]. cbn [fst snd] in *.
     
    assert (TDB : d_alloc_n d3 + (64 * (16 * GZT) + 16 * GZT) < 2^31).
    { pose proof (pk_alloc_n _ _ PK3) as PA3. pose proof (SpinePure.li_alloc_n _ _ _ HLI2) as HA2b.
      pose proof (SpinePure.li_step_max _ _ _ HLI2) as HSM2b. pose proof (SpinePure.li_nb _ _ _ HLI2) as HNB2b.
      pose proof (vw_budget _ (di_wf _ (SpinePure.li_dinv _ _ _ HLI2))) as HB2b.
      clear - PA3 HA2b HSM2b HNB2b HB2b. unfold ARM_TICKS_MAX, GZCLOSE_TICKS_S, SpinePure.NB_MAX in *. first [lia| nia]. }
    eapply implMD_bind; [apply teardown_glueS; [exact HC| exact HT3| exact EK0| exact TDB]|].
    intros [] d4 st4 ms4 [HE4 TK4]. cbn [fst snd] in *.
    destruct HE4 as (x1 & x5 & x6 & x7 & x8 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x25 & x26 & x28 & x29 & x30 & x31 & FR & fc & m
                     & s & -> & Hfc & HM & HS & HSI & HF & HRP & HP & Hd4 & HK4 & HE4).
     
    assert (HA4 : astr_okS m)
      by (destruct HM as (c & LA & LBL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                           & HAs4); exact HAs4).
     
    apply glue_endS.
    assert (Hk0 : Forall (fun e => h_kind e = 0) (d_h d4)).
    { unfold SpinePure.slots_empty in HE4. rewrite HE4, KitFacts.repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e.
      reflexivity. }
    pose proof (FE0aK F K d4 st4 m s sv x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 FR fc
                  HC HM HS HSI HK4 Hk0 (MemInv_statics_okS librep hp LRSTAT _ _ _ _ HM) Hfc) as EV.
    eapply implM_evt; [exact EV|]. clear EV.
    intros ms5 (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m5 & -> & Hfc5 & HEnd & HS5 & HP5 & HKa5).
    assert (HK5 : dconstS K (sd_t d4 (zt_end (d_t d4)))) by (eapply dconstS_eq; [exact HK4| ..]; reflexivity).
    assert (Hd5 : dinv (sd_t d4 (zt_end (d_t d4)))) by (apply dinv_sd_tS; exact Hd4).
     
    eapply implMD_bind; [eapply (FE0K F K (sd_t d4 (zt_end (d_t d4))) st4 m5 s sv); eassumption|].
    intros [] d6 st5 ms6 (z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR6 & fc6 & m6
                          & -> & Hfc6 & Ed6 & HFr & HS6 & HP6 & HKb6).
    cbn [fst snd] in *. subst d6.
     
    eapply implMD_bind.
    { eapply SpineTall.implMD_tallR; [| apply (SpineTall.summaryD_T zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd)].
      eapply (FS0K F K (sd_t d4 (zt_end (d_t d4))) st5 m6 s sv rep); try eassumption; try lia. }
    intros [] d7 st6 ms7 ((w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & FR7 & fc7 & m7 & -> & Hfc7
                           & HSum & HS7 & HP7 & HKc7) & [_ Ed7]).
    cbn [fst snd] in *. subst d7.
     
    apply glue_getS. apply glue_retS. cbn [fst snd].
    destruct PK3. destruct TK4 as [TKa _ _ _ _ _ _ _].
    pose proof (SpinePure.li_alloc_n _ _ _ HLI2) as HA2n. pose proof (SpinePure.li_step_max _ _ _ HLI2) as HSM2.
    pose proof (vw_budget _ (di_wf _ (SpinePure.li_dinv _ _ _ HLI2))) as HB2.
    assert (EA : d_alloc_n (SUMST rep (sd_t d4 (zt_end (d_t d4)))) = d_alloc_n d4)
      by (unfold SpinePure.summary_state; destruct d4; reflexivity).
     
    assert (WIT : exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL'
                    /\ zt_errno (d_t d') = zt_errno (d_t (SUMST rep (sd_t d4 (zt_end (d_t d4)))))).
    { destruct HM as (c & LA & LBL & _ & _ & _ & _ & _ & _ & _ & LR & _). exists m, d4, (pws c), LA, LBL. split; [exact LR|].
      unfold SpinePure.summary_state; destruct d4; reflexivity. }
    split; [| split; [reflexivity| split; [rewrite EA; unfold ARM_TICKS_MAX, GZCLOSE_TICKS_S, SpinePure.TD_TICKS_S in *; nia| exact WIT]]].
    eexists w1, w5, w6, w7, w10, w11, w12, w13, w14, w15, w16, w17, x26, w28, w29, w30, w31, FR7, fc7, m7, s.
    split; [reflexivity|]. split; [exact Hfc7|]. split; [exact HSum|]. split; [exact HS7|]. split; [exact HSI|]. split; [exact HF|].
    split; [exact HRP|].
    split; [eapply presS_trans; [exact HP| eapply presS_trans; [exact HP5| eapply presS_trans; [exact HP6| exact HP7]]]|].
    split; [apply dinv_summaryS; exact Hd5|].
    split; [eapply dconstS_eq; [exact HK4| ..]; reflexivity|].
    split; [unfold SpinePure.slots_empty in *; cbn; exact HE4|]. split; [reflexivity|].
    split; [cbn; exact (MemInv_empty_okS librep hp LREMPTY _ _ _ _ HM Hk0)| exact (HKc7 (HKb6 (HKa5 HA4)))].
  Qed.

   
  Lemma spctx_inputs_okS : forall F K, spctx_okS F K ->
    SpinePure.inputs_ok (k_cfg K) (k_prog K) /\ 1 <= k_repeats K <= 4 /\ SpinePure.step_max_ok (k_step_max K) /\ 0 <= ac_sp F
    /\ ac_sp F + S_TR_FRAME <= 2^64.
  Proof.
    intros F K (AOK & P1 & P2 & P3 & SZ & BP & BC & REP & SM).
    destruct AOK as (A16 & ALO & ASP & AAB & A47 & AIN & PKC).
    pose proof (@ATOP_lo rc) as HAT.
    split; [| split; [exact REP| split; [exact SM| unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *; lia]]].
    assert (0 <= zlength (k_cfg K)) by (unfold zlength; lia). assert (0 <= zlength (k_prog K)) by (unfold zlength; lia).
    constructor; [exact BC| exact BP| lia| lia].
  Qed.

   
  Definition XPOSTS (F : actxS) (sv : svregsS) (m0 : mem) (r : Z * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv bits : word),
      ms' = MS (mkR (sv1 sv) (wz (ac_sp F + S_TR_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (sv8 sv) (sv9 sv)
                   (wz (fst r)) a1 a2 a3 a4 a5 a6 a7
                   (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv) (sv27 sv) t3 t4 t5 t6)
               FR' (ret_pc (sv1 sv)) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ mem_inv psegsS m' /\ stk psegsS m' (ac_lo F) (ac_sp F + S_TR_FRAME) /\ rw_cells psegsS m' RERRNO [C4 errv]
      /\ rauxv_ok m' (ac_ab F) /\ RHEAP st' (ac_lb F) m' /\ stdout_file m' (ps_so st')
      /\ rw_cells psegsS m' (PAEF_BLOCK + 4) [C4 bits; C4 (wz (d_alloc_n (snd r)))]
      /\ presS F (winSpS F) m0 m' /\ 0 <= fst r <= 3 /\ 0 <= d_alloc_n (snd r) < 2^31
      /\ TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys (d_t (snd r))).

  Lemma LI_nb_monoS : forall nb nb' d, LIT nb d -> nb <= nb' <= SpinePure.NB_MAX -> LIT nb' d.
  Proof. intros nb nb' d [A1 A2 A3 A4 A5 A6 A7 A8] H. constructor; try assumption; lia. Qed.

  #[local] Abbreviation RTK := (ARM_TICKS_MAX * 65536 + SpinePure.TD_TICKS_S).

  

  Lemma rinitD_absentT : forall (d0 : DS) config payload repeats terse step_max,
    SpineTall.dspecT (SpineTall.atT d0) (rinitD TGT config payload repeats terse step_max)
                     (SpineTall.stT (fun d' => SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d')))).
  Proof.
    intros d0 config payload repeats terse step_max.
    assert (TRIV : forall {A} (m : MDP A) (P : SpineTall.tassn), SpineTall.dspecT P m (SpineTall.stT (fun _ : DS => True)))
      by (intros A m P d s _; exact (SpineTall.tall_true' _)).
    unfold rinitD.
    eapply (SpineTall.bind_stT _ _ _ (fun _ : DS => True)); [apply TRIV| intros ? ? _].
    eapply (SpineTall.bind_stT _ _ _ (fun _ : DS => True)); [apply TRIV| intros ? ? _].
    cbn [dtD_begin zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_beginS.
    do 3 (eapply (SpineTall.bind_stT _ _ _ (fun _ : DS => True)); [apply TRIV| intros ? ? _]).
    eapply (SpineTall.bind_stT _ _ _ (fun _ : DS => True)); [apply TRIV| intros ? dz _].
    eapply SpineTall.bind_T; [unfold tget; apply SpineTall.pure_T|]. cbn [fst snd].
    eapply SpineTall.resT_stT; [unfold tput; apply SpineTall.modify_T|].
    exact (SysAbsentOk.sys_absent_ok_reset _).
  Qed.
  Lemma minv_sysokS : forall F (d : DS) st m, MINV F d st m -> SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d)) ->
    SysOkD.sys_ok (DslZlibS.zt_sys (d_t d)).
  Proof.
    intros F d st m [c HMC] HA.
    pose proof HMC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS & _).
    split; [exact (SysCellsP.sys_cells_wf _ _ _ _ SYS)| exact HA].
  Qed.

  Lemma rep_loopS : forall k F K sv nb m0 (rep : Z) d st (af : bool)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okS F K -> (1 <= k)%nat -> rep + Z.of_nat k = k_repeats K -> 0 <= rep ->
    frm0 fc -> RepHeadPS F d st m -> sprivS F s sv m -> slots_invS F K s -> flags_slotsS s af ->
    SpinePure.ginv libT nb d -> d_arena d = [] -> d_blocks d = [] -> d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    nb + RTK * Z.of_nat k + 2^23 <= SpinePure.NB_MAX ->
    presS F (winSpS F) m0 m -> ExitKitP.exit_kitP m0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d \/ (exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL' /\ zt_errno (d_t d') = zt_errno (d_t d)) ->
    astr_okS m ->
    implM psegsS (run_repeatsD raw_free ps_so set_so_ps TGT k rep (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) 0 af d) st
          (XPOSTS F sv m0)
          (MS (hregsS F rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) FR (wz S_REPEAT_HEAD) fc None m (seg_rom psegsS)).
  Proof.
    induction k as [|k IH]; intros F K sv nb m0 rep d st af x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc m s
      HC Hk Hrep Hrep0 Hfc HRH HS HSI HFS G Har Hbl Hprog Hcfg Hroom HP EK0 HER HAST; [lia|].
    pose proof (spctx_inputs_okS F K HC) as (IO & Hreps & Hsm & Hsp0 & Hsp1).
    cbn [run_repeatsD].
     
    eapply implMD_bind.
    { eapply SpineTall.implMD_tallS;
        [| apply (SpineTallErrno.rinitD_errno_T zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd)].
      eapply SpineTall.implMD_tallS; [| apply rinitD_absentT].
      eapply SpineTall.implMD_tallS;
        [| apply (SpineTall.rinitD_T zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd nb); try eassumption].
      eapply (FRK F K d st m s sv rep); try eassumption; [| lia].
      exact (di_wf _ (SpinePure.dinv_fresh zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd libT _ _ _ _ _ _ _ _ nb d
                        IO Hreps Hsm G Hbl)). }
    intros [] d1 st1 ms1 ((((y1 & y5 & y6 & y7 & y8 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y20 & y25 & y28 & y29 & y30 & y31 & FR1 & fc1
                            & m1 & -> & Hfc1 & HB1 & HS1 & HP1 & HKR1)
                           & (RP1 & Hpc1 & Hsch1 & Hbl1 & _ & _ & _ & HSE1 & (HZ1 & HZ2 & HZ3 & HZ4) & (HO1 & HO2 & HO3 & HO4) & _ & HW1))
                          & HAB1)
                          & HED1).
    cbn [fst snd] in *.
    destruct RP1 as (L1 & B1 & SM1 & PR1 & CF1 & RE1 & TE1 & LL1).
    destruct G as [GL GH GS GA GNB].
    assert (HM1 : MINV F d1 st1 m1).
    { apply (Begun_MemInv_okS librep hp LRHPN LRBEGIN F d1 st1 m1 HB1); [| exact HO1| exact HO2| exact HO3| exact HO4| exact HW1|
        destruct HER as [R0|(m' & d' & ps' & LA' & LBL' & LR' & E')];
          [left; exact (eq_ind_r (fun z => - 2 ^ 31 <= z < 2 ^ 31) R0 HED1)
          | right; exists m', d', ps', LA', LBL'; split; [exact LR'| exact (eq_trans E' (eq_sym HED1))]]
        | exact (HKR1 HAST)].
      split; [| split; [rewrite Hbl1; exact Hbl| split; [exact HZ1| split; [exact HZ2| split; [exact HZ3| exact HZ4]]]]].
      unfold SpinePure.slots_empty in HSE1. rewrite HSE1, KitFacts.repeatN_repeat. apply Forall_forall. intros e He.
      apply repeat_spec in He. exact He. }
    assert (HA1 : at_headS F K sv af rep nb m0 d1 st1
              (MS (lregsS F y1 y5 y6 y7 y8 (wz (Z.b2z (0 <? zlength (k_prog K)))) y11 y12 y13 y14 y15 y16 y17 y20 y25 x26 y28 y29 y30 y31)
                  FR1 (wz (if 0 <? zlength (k_prog K) then S_LOOP_HEAD else S_UNREACHED)) fc1 None m1 (seg_rom psegsS))).
    { eexists y1, y5, y6, y7, y8, y11, y12, y13, y14, y15, y16, y17, y20, y25, x26, y28, y29, y30, y31, FR1, fc1, m1, (S_S02_R.set_repS s rep).
      split; [unfold loop_pcS, loop_a0S; rewrite Hpc1, PR1; reflexivity|]. split; [exact Hfc1|].
      split; [exact HM1|].
      split; [exact HS1|]. split; [exact HSI|]. split; [exact HFS|]. split; [reflexivity|]. split; [eapply presS_trans; [exact HP| exact HP1]|].
      split; [eapply LI_nb_monoS; [exact L1| unfold SpinePure.NB_MAX in *; lia]|]. split; [unfold dconstS; auto|].
       
      split; [unfold bud_post; split; [apply dbud_slots_emptyS; exact HSE1| apply dblk_slots_emptyS; exact HSE1]|].
      exact (minv_sysokS F d1 st1 m1 HM1 HAB1). }
     
    eapply implMD_bind; [apply (body_glueS F K sv af rep nb m0 d1 st1); [exact HC| lia| exact HA1| exact B1| exact EK0]|].
    intros [failed saw] d6 st6 ms6 (HSM6 & Efs & HA6 & HW6). cbn [fst snd] in *. inversion Efs; subst failed saw. clear Efs.
    destruct HSM6 as (w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w26 & w28 & w29 & w30 & w31 & FR6 & fc6 & m6 & s6
                      & -> & Hfc6 & HSum & HS6 & HSI6 & HF6 & HRP6 & HP6 & Hd6 & HK6 & HE6 & Har6 & Hbl6 & HAS6).
     
    eapply implM_evt; [eapply (FREK F K d6 st6 m6 s6 sv rep af); try eassumption; lia|].
    intros ms7 (m7 & s7 & -> & HRH7 & HS7 & HSI7 & HRP7 & HFS7 & HP7 & HKE7).
    pose proof (HKE7 HAS6) as HAST7. clear HAS6 HKE7.
    pose proof (di_wf _ Hd6) as W6.
    destruct k as [|k'].
    -  
      replace (rep + 1 =? k_repeats K) with true by (symmetry; apply Z.eqb_eq; cbn in Hrep; lia).
      cbn [run_repeatsD]. unfold ret. apply implMD_ret.
      eapply evt_mono; [eapply (FX F K d6 st6 m7 s7 sv (rep + 1)); try eassumption|].
      intros ms8 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m8 & errv & bits & -> & MI & STK & ER & AU & RH & SO & AEF
                  & HP8 & SYS8).
      eexists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR6, fc6, m8, errv, bits. cbn [fst snd].
      split; [reflexivity|]. split; [exact Hfc6|]. repeat (split; [assumption|]).
      split; [eapply presS_trans; [exact HP6| eapply presS_trans; [exact HP7| exact HP8]]|].
      split; [destruct (af || d_failed d6); lia|]. split; [exact (vw_alloc_n _ W6)| exact SYS8].
    -  
      replace (rep + 1 =? k_repeats K) with false by (symmetry; apply Z.eqb_neq; lia).
      assert (HRk : nb + RTK + RTK * Z.of_nat (S k') + 2^23 <= SpinePure.NB_MAX).
      { clear - Hroom. unfold ARM_TICKS_MAX, SpinePure.TD_TICKS_S, SpinePure.NB_MAX in *. lia. }
      assert (GNB' : 0 <= nb + RTK /\ nb + RTK + 2^23 <= SpinePure.NB_MAX).
      { clear - GNB HRk. unfold ARM_TICKS_MAX, SpinePure.TD_TICKS_S, SpinePure.NB_MAX in *. lia. }
      assert (HER6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d6
                     \/ (exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL' /\ zt_errno (d_t d') = zt_errno (d_t d6)))
        by (right; exact HW6).
      eapply (IH F K sv (nb + RTK) m0 (rep + 1) d6 st6); try eassumption; try lia.
      + constructor; [exact I| exact HE6| exact (vw_sched32 _ W6)| pose proof (vw_alloc_n _ W6); lia| exact GNB'].
      + destruct HK6 as (K1 & _). exact K1.
      + destruct HK6 as (_ & K2 & _). exact K2.
      + eapply presS_trans; [exact HP6| exact HP7].
  Qed.

   
  #[local] Abbreviation TGT_e e0 :=
    (@zlib_targetS_e PState bptr raw_malloc ps_so set_so_ps zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0).

   
  Hypothesis FTK : S_S01_TK.frag_T_keep_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd.
  

  Hypothesis ENI : forall (e0 e0' bitmap : Z) (config payload : list Z) (s : PState),
    ErrnoNI.teq (runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0 bitmap config payload s)
                (runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd e0' bitmap config payload s).

   
  Lemma implM_teqS : forall {A : Type} (c c' : Monad.M PState A) (s : PState) (Q : A -> PState -> machine_state -> Prop)
      (ms : machine_state), ErrnoNI.teq (c' s) (c s) -> implM psegsS c' s Q ms -> implM psegsS c s Q ms.
  Proof using Type. intros A c c' s Q ms H HI. unfold implM in *. exact (ErrnoNI.teq_impl _ _ _ _ _ _ H HI). Qed.

   
  Lemma run_repeatsD_eS : forall e k rep cfg pay reps terse sm status af d,
    run_repeatsD raw_free ps_so set_so_ps (TGT_e e) k rep cfg pay reps terse sm status af d
    = run_repeatsD raw_free ps_so set_so_ps TGT k rep cfg pay reps terse sm status af d.
  Proof. intros. reflexivity. Qed.

   
  Lemma pdrv_pres_of_presS : forall F m m', presS F (winSpS F) m m' -> pdrv_pres (ac_lb F) (ac_sp F + S_TR_FRAME) m m'.
  Proof.
    intros F m m' HP a Ha Hc Hx. apply HP; [exact Ha|]. unfold pclientS, winSpS, winFS, winTRS.
    destruct Hc as [H1|[[H2 H3]|H4]].
    - left. unfold S_DS_FRAME, S_TR_FRAME in *. split; [lia| intros [[E1 E2]|E1]; lia].
    - right; right. split; [unfold PRELRO_LO, GLOBALS_TOP; lia|].
      unfold plib_wS. cbn [rin_ivs pstdout_ivs] in Hx.
      intros [E|[E|[E|E]]]; [apply Hx; right; right; left; exact E| exact (H3 E)| apply Hx; left; exact E| apply Hx; right; left; exact E].
    - right; left; exact H4.
  Qed.

  Theorem target_run_glueS : RDriver_ifaceX.ptarget_run_stmtx (runD_zlibSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  Proof using FL0 FFL FJ FVOP FL0x FU0 FTDh FTDoh FTD1 FTDit FTDot FTD2 FTD2t FE0aK FE0K FS0K LRSTAT LREMPTY LRHPN LRBEGIN
    FRK FREK FX FTK ENI.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB p A cap L content AB lo
           errv bitmap HRH HIn HBA HFC Hlen Hcap HL0 HL6 Hbm HTC1 HSZ HASTR0 HAU HspAB HAB Hstk Hlo Hlo2 HER HE0 HBRK HMI Hfc HSO Htp Hsp16
           Ha0 Ha1 Ha2 Ha3 EK.
     
    eapply implM_evt; [eapply FTK; eassumption|].
    cbv zeta. intros ms1 (x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x26 & x28 & x29 & x30 & x31 & FR1 & fc1 & m1 & s
                          & -> & Hfc1 & HRH1 & HS1 & HSI1 & HFS1 & HC & HP1 & HKT1).
    pose proof (HKT1 HASTR0) as HAST1. clear HKT1.
    set (config := DriverD.hdr_config L content) in *. set (payload := DriverD.hdr_payload L content) in *.
    set (F := ACTXS (bv_unsigned sp - S_TR_FRAME) (bv_unsigned gp) (p, A, cap) LB (A + 6 + L) (A + 2) lo AB
                    (S_S01_T.t_sconst A L content config)) in *.
    set (c0 := nth 0 config 0) in *.
    set (K := SPCS payload config (1 + c0 mod 4) (Z.testbit c0 2) (Z.shiftl 1024 (2 * ((c0 / 8) mod 4)))) in *.
    set (sv := SVRS s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in *.
    assert (KP : k_prog K = payload) by reflexivity. assert (KC : k_cfg K = config) by reflexivity.
    assert (KR : k_repeats K = 1 + c0 mod 4) by reflexivity. assert (KT : k_terse K = Z.testbit c0 2) by reflexivity.
    assert (KS : k_step_max K = Z.shiftl 1024 (2 * ((c0 / 8) mod 4))) by reflexivity.
    pose proof (Z.mod_pos_bound c0 4 ltac:(lia)) as Hm4.
     
    change (runD_zlibSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd bitmap config payload)
      with (runD_zlibSP_e zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd 0 bitmap config payload).
    eapply implM_teqS; [exact (ENI (bv_unsigned errv) 0 bitmap config payload st)|].
     
    unfold runD_zlibSP_e, runD_zlibS_e, target_runD. cbv zeta.
    fold config. fold c0.
    change (Z.of_N (DSL_STEPS (dtD_limits (TGT_e (bv_unsigned errv))))) with 1024.
    rewrite run_repeatsD_eS.
     
    assert (HER0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE (init_dstate (TGT_e (bv_unsigned errv)) bitmap config payload)
                   \/ (exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL'
                         /\ zt_errno (d_t d') = zt_errno (d_t (init_dstate (TGT_e (bv_unsigned errv)) bitmap config payload)))).
    { left. change (- 2 ^ 31 <= bv_unsigned errv < 2 ^ 31).
      destruct HE0 as [E|E]; [subst errv; change (bv_unsigned (Z_to_bv 64 0)) with 0; lia| lia]. }
    eapply implM_bind.
    - pose proof (rep_loopS (Z.to_nat (k_repeats K)) F K sv 0 m 0 (init_dstate (TGT_e (bv_unsigned errv)) bitmap config payload) st false
                    x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR1 fc1 m1 s HC) as R.
      rewrite KP, KC, KR, KT, KS, Z2Nat.id in R by lia. apply R; clear R; try assumption; try lia.
      + constructor; [exact I| reflexivity| cbn; rewrite Hbm; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverDFacts.hdr_bitmap_ok; exact HFC| cbn; lia| unfold SpinePure.NB_MAX; lia].
      + reflexivity.
      + reflexivity.
      + unfold ARM_TICKS_MAX, SpinePure.TD_TICKS_S, SpinePure.NB_MAX. lia.
    - intros [status dF] st' ms' XP. cbn [fst snd]. apply implM_ret. apply evt_done.
      destruct XP as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & errv' & bits & -> & Hfc' & MI & STK
                      & ER & AU & RH & SO & AEF & HP' & Hst & Hn & SYS).
      cbn [fst snd] in *. unfold ptarget_run_post.
      eexists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR', fc', m', errv'.
      change (sv1 sv) with ra. change (sv8 sv) with s0. change (sv9 sv) with s1. change (sv18 sv) with s2. change (sv19 sv) with s3.
      change (sv20 sv) with s4. change (sv21 sv) with s5. change (sv22 sv) with s6. change (sv23 sv) with s7. change (sv24 sv) with s8.
      change (sv25 sv) with s9. change (sv26 sv) with s10. change (sv27 sv) with s11.
      replace (wz (ac_sp F + S_TR_FRAME)) with sp
        by (subst F; cbn [ac_sp]; unfold wz; rewrite <- (Z_to_bv_bv_unsigned sp) at 1; f_equal; lia).
      replace (wz (ac_gp F)) with gp by (subst F; cbn [ac_gp]; unfold wz; symmetry; apply Z_to_bv_bv_unsigned).
      subst tp.
      split; [reflexivity|]. split; [exact Hst|]. split; [exact Hn|]. split; [exact MI|]. split; [exact Hfc'|].
      split; [subst F; cbn [ac_lo ac_sp] in STK; replace (bv_unsigned sp - S_TR_FRAME + S_TR_FRAME) with (bv_unsigned sp) in STK by lia;
              exact STK|].
      split; [exact ER|]. split; [exact AU|].
      split; [pose proof (pdrv_pres_of_presS F m m' HP') as TP; subst F; cbn [ac_lb ac_sp] in TP;
              replace (bv_unsigned sp - S_TR_FRAME + S_TR_FRAME) with (bv_unsigned sp) in TP by lia; exact TP|].
      split; [exact RH|]. split; [exact SO|]. split; [exists bits; exact AEF|].
      exists (DslZlibS.zt_sys (d_t dF)). exact SYS.
  Qed.
End GlueS.
