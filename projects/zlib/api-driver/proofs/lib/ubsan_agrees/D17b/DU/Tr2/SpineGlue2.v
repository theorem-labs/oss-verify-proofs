(*                       (api r2          UBSAN pin            , lps         ): D17b/DU/Tr2/SpineGlue2.v = the UBSan
   P_C_COMPOSE layer G, made by                                 from the plain r2 glue D17b/DP/Tr2/SpineGlue2.v (itself the
   11-15 D17b/DP/Sp/SpineGlueP.v over the r2 vocabulary). The r2 UBSan target_run inlines dsl_step, so the plain shape
   holds; register roles are the DU ones (s5 rides where plain has s3; no a0 flag at the loop head; s1 / s2 ride through
   E0 / S0 / RE). Section hypotheses: AMP and the twenty UBSan spine statements (D17b/DU/Tr2/Seg/U_S01_T .. U_S11_X);
   RREP_R2 is a lemma by reflexivity (         's DslRunD         ). Conclusion: D17b/DU/RDriver_ifaceX.ptarget_run_stmtx
   RUN. Generator:                      (edition 2: the header only). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_ifaceX.   (* the x form of the top *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S01_T U_S02_R U_S03_L U_S04_FL U_S05_J
  U_S06_VOP U_S07_U0 U_S08_TD U_S09_E U_S10_SRE U_S11_X.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation libT := (fun _ : dstate bptr DslZlib.zt DslZlib.zobj => True).

(** 11-15 D17b/DP/Sp/PExitKitPres.v l.23-34 over the r2 UBSan actxP (DU/Tr2/ArmStmtP): the kit's cells are client data *)
Lemma exit_kit_outside_winU : forall (F : actxP) (W : Z -> Prop) a, ExitKitU.exit_kit_cellsU a -> pclient F W a.
Proof.
  intros F W a Ha. pose proof (ExitKitU.exit_kit_cells_img a Ha) as (R & N1 & N2 & N3 & N4).
  right; right. split; [unfold GLOBALS_TOP; exact R|].
  unfold plib_w. tauto.
Qed.
Lemma exit_kitU_pres : forall (F : actxP) (W : Z -> Prop) (m m' : mem), presP F W m m' -> ExitKitU.exit_kitU m -> ExitKitU.exit_kitU m'.
Proof.
  intros F W m m' PR K. apply (ExitKitU.exit_kitU_frame m m' K).
  intros a Ha HC. exact (PR a Ha (exit_kit_outside_winU F W a HC)).
Qed.

(** D17b/DP/Tr2/Pf/P_fr_lib.v l.333-343 (          ), same text over the DU vocabulary *)
Lemma presP_refl : forall F W m, presP F W m m.
Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.
Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

Section Glue.
  Context {rc : runConstT}.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (@z_killD PState bptr zkill_def zkill_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation RUN := (runDP zstepD zkill_def zkill_inf zser_def zser_inf).

  (** M2's machine record: the glue uses three of its representation laws (lr_begin, lr_empty, lr_statics) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

  (** the twenty fragments: the r2 statements of D17b/DU/Tr2/Seg/U_S01_T .. U_S11_X (        rows U_S01 .. U_S11) *)
  Hypotheses (FT : frag_T_stmtP zstepD zkill_def zkill_inf zser_def zser_inf)
             (FRR : frag_R_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp)
             (FL0x : frag_L0x_stmtP librep hp) (FL0 : frag_L0_stmtP librep hp)
             (FFL : frag_FLx_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp)   (* Orig r1: the B form *)
             (FJ : frag_J_stmtP librep hp)
             (FVOP : frag_VOP_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp)
             (FU0 : frag_U0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp)
             (FTDh : frag_TD_head_stmtP) (FTDoh : frag_TD_ohead_stmtP)
             (FTD1 : frag_TD1_body_stmtP zkill_def zkill_inf librep hp)
             (FTDit : frag_TD_itail_stmtP) (FTDot : frag_TD_otail_stmtP)
             (FTD2 : frag_TD2_body_stmtP zkill_def zkill_inf librep hp) (FTD2t : frag_TD2_tail_stmtP)
             (FE0a : frag_E0a_stmtP librep hp) (FE0 : frag_E0_stmtP hp)
             (FS0 : frag_S0_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp)
             (FRE : frag_RE_stmtP hp) (FX : frag_X_stmtP).

  (** RREP_R2 (                section 4): the S case of the repeat loop with the status argument passed through
      unchanged, as r2 does (no status word; the result is any_failed ? 3 : status, and status stays 0). The O case is
      unchanged.          's DslSpec/DslRunD 929f97c8 is this form, so it holds by reflexivity. *)
  Lemma RREP_R2 : forall (k : nat) (rep : Z) (config payload : list Z) (repeats : Z) (terse : bool)
      (step_max status : Z) (any_failed : bool),
    run_repeatsD raw_free ps_so set_so_ps TGT (S k) rep config payload repeats terse step_max status any_failed
    = (rinitD TGT config payload repeats terse step_max ;;;
       fs <- rbodyD raw_free ps_so set_so_ps TGT rep ;;
       let '(failed, _) := fs in
       run_repeatsD raw_free ps_so set_so_ps TGT k (rep + 1) config payload repeats terse step_max status (any_failed || failed)).
  Proof. intros; reflexivity. Qed.

  (* =================================================================== *)
  (** ** The vocabulary laws (gs's DslClosedU.*_ok, on rl's definitions) *)
  (* =================================================================== *)
  Lemma spctx_inputs_ok : forall F K, spctx_ok F K ->
    inputs_ok (k_cfg K) (k_prog K) /\ 1 <= k_repeats K <= 4 /\ step_max_ok (k_step_max K) /\ 0 <= ac_sp F /\ ac_sp F + P_TR_FRAME <= 2^64.
  Proof.
    intros F K (AOK & P1 & P2 & P3 & SZ & BP & BC & REP & SM).
    destruct AOK as (A16 & ALO & ASP & AAB & A47 & AIN).
    pose proof (ATOP_lo (runConstT:=rc)) as HAT.
    split; [| split; [exact REP| split; [exact SM| unfold ARM_STACK_P, P_TR_FRAME in *; lia]]].
    assert (0 <= zlength (k_cfg K)) by (unfold zlength; lia). assert (0 <= zlength (k_prog K)) by (unfold zlength; lia).
    constructor; [exact BC| exact BP| lia| lia].
  Qed.

  (** the empty handle table's address words are all 0 ([lr_hp_none]) *)
  Lemma hs_rel_empty_pws : forall n cs, hs_rel hp (repeat h_empty n) cs -> map (fun x : Z * Z * Z => snd (fst x)) cs = repeat 0 n.
  Proof.
    induction n as [|n IH]; intros [|[[k p] q] cs] R; cbn in R |- *; try contradiction; [reflexivity|].
    destruct R as [(E1 & HPN & _ & _) R']. cbn in HPN. apply (proj1 (lr_hp_none _ _ _ _ _ _ _ AMP p)) in HPN. subst p. f_equal. apply IH. exact R'.
  Qed.
  Lemma pws_empty : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> slots_empty d -> pws c = repeat 0 16%nat.
  Proof.
    intros PAY CFG d c REL HSE.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    unfold slots_empty in HSE. rewrite HSE, repeatN_repeat in HS. unfold pws. exact (hs_rel_empty_pws _ _ HS).
  Qed.

  Lemma Begun_MemInv_ok : forall F d st m s sv, BegunP hp F d st m -> spriv F s sv m -> slots_empty d -> d_blocks d = [] ->
    zt_heads (d_t d) = [] -> zt_ibufs (d_t d) = [] -> zt_ihdr (d_t d) = 0 -> 1 <= zt_next_hid (d_t d) ->   (* next id: LibRepU revision 3, the current statement *)
    zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true -> zt_dict_ok (d_t d) = true -> zt_win_ok (d_t d) = true ->
    zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 -> MINV F d st m.
  Proof.
    intros F d st m s sv (c & LA & armed & far & pad1 & pad2 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & V & VR & WF & AC & EA & ELA & HP & R1 & R2 & R3 & R4 & Ha & Hf & L1 & L2 & ST & B)
           SPR HSE HBL HZ1 HZ2 HZ3 HZ4 HO1 HO2 HO3 HO4 HW.
    destruct B as (errv & ALLOCINJ & SO & BP & BC & I1 & I2 & I3 & ER & UP & UR & MI & STK & AU).
    exists c, LA, [], errv. rewrite app_nil_r.
    unfold statics_cells in ST.
    apply (proj1 (Startup_kit.rw_cells_app psegs m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))] [CB 48 (repeat (Z_to_bv 8 0) 48)])) in ST as [ST40 STI].
    cbn [cells_size csize Z.of_nat Nat.add Pos.of_succ_nat Pos.succ] in STI.
    assert (LR : librep m d (pws c) LA []).
    { rewrite ELA. apply (lr_begin _ _ _ _ _ _ _ AMP m d (pws c) p1 p2 p3 p4 A1 A2 A3 A4
               [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
      - split; [| auto]. unfold slots_empty in HSE. rewrite HSE, repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. exact He.
        (* r2: the auto above now closes 1 <= zt_next_hid by HZ4 *)
      - exact (pws_empty _ _ d c VR HSE).
      - exact (vw_h_len _ WF).
      - exact HW.
      - reflexivity.
      - exact ST40.
      - (* fa_ready = 1 (the byte at +4 of the statics block) *)
        subst far. apply (proj1 (Startup_kit.rw_cells_app psegs m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1] _)) in ST40 as [_ X].
        cbn [cells_size csize Nat.add] in X. replace (PDSL_STATICS + Z.of_nat 4) with (PDSL_STATICS + 4) in X by lia.
        apply (proj1 (Startup_kit.rw_cells_app psegs m _ [C1 (Z_to_bv 8 1)] _)) in X as [X1 _].
        eapply rw_cells_recast; [exact X1| cbn; split; [reflexivity| exact I]| reflexivity| reflexivity].
      - exact STI.
      - exact R4. }
    assert (SC : scratch_ok m d LA).
    { split; [exact HO1|]. split; [exact HO2|]. split; [exact HO3|]. split; [exact HO4|].
      exists [], p1, p2, p3, p4, A1, A2, A3, A4, (repeat (Z_to_bv 8 0) (Z.to_nat 8192)), (repeat (Z_to_bv 8 0) (Z.to_nat 16384)), (repeat (Z_to_bv 8 0) (Z.to_nat 32768)).
      split; [exact ELA|]. split; [| split; [exact R1| split; [exact R2| exact R3]]].
      apply (proj1 (Startup_kit.rw_cells_app psegs m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2] _)) in ST40 as [_ ST].
      cbn [cells_size csize Z.of_nat Nat.add Pos.of_succ_nat Pos.succ] in ST. exact ST. }
    pose proof (spriv_band _ _ _ _ SPR) as BAND.
    repeat (split; [assumption|]). assumption.
  Qed.

  Lemma MemInv_empty_ok : forall F d st m, MINV F d st m -> slots_empty d -> d_blocks d = [].
  Proof.
    intros F d st m (c & LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & LR & _) HSE.
    apply (proj2 (lr_empty _ _ _ _ _ _ _ AMP m d (pws c) LA LBL LR ltac:(unfold slots_empty in HSE; rewrite HSE, repeatN_repeat; apply Forall_forall; intros e He; apply repeat_spec in He; subst e; reflexivity))).
  Qed.

  Lemma MemInv_statics_ok : forall F d st m, MINV F d st m -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs.
  Proof. intros F d st m (c & LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & LR & _). exact (lr_statics _ _ _ _ _ _ _ AMP m d (pws c) LA LBL LR). Qed.

  Lemma Ended_vm_ok : forall F d d' st m, EndedP hp F d st m -> d_h d' = d_h d -> (forall pay cfg c, vm_rel hp pay cfg d c -> vm_rel hp pay cfg d' c) ->
    vm_wf d' -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    EndedP hp F d' st m.
  Proof.
    intros F d d' st m (c & LA & V & REL & WF & CH & HP & S0 & B) EH RV WF' EA EP EC ES EN.
    exists c, LA. split; [exact V|]. split; [apply RV; exact REL|]. split; [exact WF'|]. split; [rewrite EA; exact CH|]. split; [exact HP|]. split; [exact S0|].
    destruct B as (errv & ALLOCINJ & SO & P1 & P2 & I1 & I2 & I3 & ER & UP & UR & MI & ST & AU). exists errv.
    unfold allocinj_cells in *. rewrite EP, EC, ES, EN. repeat (split; [assumption|]). assumption.
  Qed.

  (* =================================================================== *)
  (** ** Plumbing (gs) *)
  (* =================================================================== *)
  #[local] Abbreviation LIT := (SpinePure.LI libT).

  Lemma l0_d_eq : forall d, l0_d d = (fst (hdr_d d), sd_budget (sd_nbits (snd (hdr_d d)) 0) (d_budget (snd (hdr_d d)) + 1)).
  Proof. intros d. unfold l0_d. destruct (hdr_d d); reflexivity. Qed.
  Lemma hdr_d_eq : forall d, hdr_d d = (let '(raw, p, fe) := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe)).
  Proof. reflexivity. Qed.

  (** what the loop head establishes (pure) *)
  Lemma l0_facts : forall nb d, LIT nb d -> loop_live d = true ->
    let raw := fst (l0_d d) in let d2 := snd (l0_d d) in
    0 <= raw < 256 /\ dinv d2 /\ vroom d /\ vroom d2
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
    pose proof (dinv_hdr d raw p fe Hd E ltac:(lia)) as [Hd1 Hraw].
    pose proof (hdrZ_pc (d_prog d) (d_pc d) ltac:(lia) (vw_prog _ W)) as Hh. rewrite E in Hh. cbn [fst snd].
    split; [exact Hraw|]. split; [apply dinv_bump; [exact Hd1| cbn; lia]|].
    destruct W. unfold vroom, FRAME_OUT in *. cbn. repeat split; try reflexivity; try lia.
  Qed.

  Lemma vop_facts : forall nb d d3, LIT nb d -> loop_live d = true -> vf 17 1 1 (snd (l0_d d)) d3 ->
    LIT nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
    /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
  Proof.
    intros nb d d3 HLI Hlive V. pose proof (l0_facts nb d HLI Hlive) as LF. cbv zeta in LF.
    destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
    destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
    assert (Hd3 : dinv d3).
    { eapply (dinv_vf 17 1 1 _ d3 Hd2 V); try lia; unfold vroom in Hvr2; lia. }
    destruct V. split; [| repeat split; cbn; congruence].
    constructor; cbn; try exact I; unfold ARM_TICKS_MAX, FRAME_OUT in *; try lia. apply dinv_pcfe. exact Hd3.
  Qed.

  Lemma fl_pre : forall nb d, LIT nb d -> loop_live d = true ->
    let d2 := snd (l0_d d) in
    d_steps d2 + 1 <= d_budget d2 /\ d_n_ok d2 < d_budget d2 /\ d_n_liberr d2 < d_budget d2 /\ d_n_skip d2 < d_budget d2
    /\ dinv (sd_steps d2 (d_steps d2 + 1)) /\ arm_room (sd_steps d2 (d_steps d2 + 1)).
  Proof.
    intros nb d HLI Hlive. pose proof (l0_facts nb d HLI Hlive) as LF. cbv zeta in LF.
    destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
    destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. destruct W. cbv zeta.
    assert (Hd3 : dinv (sd_steps (snd (l0_d d)) (d_steps (snd (l0_d d)) + 1))) by (apply dinv_steps; [exact Hd2| lia]).
    unfold arm_room, ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, FRAME_OUT, NB_MAX in *. cbn.
    split; [lia| split; [lia| split; [lia| split; [lia| split; [exact Hd3| lia]]]]].
  Qed.

  Lemma fl_facts : forall nb d raw d3, LIT nb d -> loop_live d = true ->
    fl_rel raw (sd_steps (snd (l0_d d)) (d_steps (snd (l0_d d)) + 1)) d3 ->
    LIT nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
    /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
  Proof.
    intros nb d raw d3 HLI Hlive (r & d4 & Hr & Hd4 & AF & ->).
    pose proof (l0_facts nb d HLI Hlive) as LF. cbv zeta in LF.
    destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
    pose proof (fl_pre nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6).
    destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
    destruct AF. cbn in *.
    pose proof (account_frame d4 raw r) as AFr. cbv zeta in AFr. destruct AFr as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
    assert (Hd5 : dinv (account_fun raw r d4)) by (apply dinv_account; [exact Hd4| lia| lia| lia]).
    split; [| rewrite ?C1, ?C2, ?C3; repeat split; try congruence].
    - constructor; cbn; try exact I; rewrite ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; unfold ARM_TICKS_MAX, FRAME_OUT, ARM_OUT_MAX, ARM_NOTES_MAX in *; try lia.
      apply dinv_pcfe. exact Hd5.
    - unfold account_fun. destruct (norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
    - unfold account_fun. destruct (norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
    - unfold account_fun. destruct (norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
  Qed.

  (* =================================================================== *)
  (** ** Stepping the model without moving the machine (gs) *)
  (* =================================================================== *)
  Lemma glue_get : forall {B} (f : DS -> MDP B) d s Q ms,
    implM psegs (f d d) s Q ms -> implM psegs (bindD getD f d) s Q ms.
  Proof.
    intros B f d s Q ms H. eapply (implMD_bind _ _ _ _ _ (fun r s' ms' => r = (d, d) /\ s' = s /\ ms' = ms)).
    - apply implMD_get. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.
  Lemma glue_modify : forall {B} g (f : unit -> MDP B) d s Q ms,
    implM psegs (f tt (g d)) s Q ms -> implM psegs (bindD (modify g) f d) s Q ms.
  Proof.
    intros B g f d s Q ms H. eapply (implMD_bind _ _ _ _ _ (fun r s' ms' => r = (tt, g d) /\ s' = s /\ ms' = ms)).
    - unfold modify. apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H.
  Qed.
  Lemma glue_pure : forall {A B} (h : DS -> A * DS) (f : A -> MDP B) d s Q ms,
    implM psegs (f (fst (h d)) (snd (h d))) s Q ms -> implM psegs (bindD (pureD h) f d) s Q ms.
  Proof.
    intros A B h f d s Q ms H. eapply (implMD_bind _ _ _ _ _ (fun r s' ms' => r = h d /\ s' = s /\ ms' = ms)).
    - apply implMD_pure. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). rewrite <- E in H. cbn in H. exact H.
  Qed.
  Lemma glue_ret : forall {A} (a : A) d s (Q : A * DS -> PState -> machine_state -> Prop) ms,
    Q (a, d) s ms -> implM psegs (ret a d) s Q ms.
  Proof. intros A a d s Q ms H. unfold ret. apply implMD_ret. apply evt_done. exact H. Qed.

  Lemma frame_hdrD_pure : @frame_hdrD PState bptr DslZlib.zt DslZlib.zobj = pureD hdr_d.
  Proof. reflexivity. Qed.

  (* =================================================================== *)
  (** ** The frame loop *)
  (* =================================================================== *)
  Definition loop_pc (d : DS) : Z := if d_pc d <? zlength (d_prog d) then P_LOOP_HEAD else P_TD_HEAD.
  (** P: the loop test's flag stays in a0; s3 = 16 once the cursor left the payload (dsl_unreached's entry ran) *)
  Definition loop_a0 (d : DS) : word := wz (Z.b2z (d_pc d <? zlength (d_prog d))).
  Definition loop_s3 (d : DS) (x21 : word) : word := if d_pc d <? zlength (d_prog d) then x21 else wz 16.

  (** "at the loop head for D-state [d]" *)
  Definition at_head (F : actxP) (K : spconst) (sv : svregs) (af : bool) (rep nb : Z) (m0 : mem) (d : DS) (st : PState) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem) (s : pslots),
      ms = MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31) FR (wz (loop_pc d)) fc None m (seg_rom psegs)
      /\ frm0 fc /\ MINV F d st m /\ spriv F s sv m /\ slots_inv F K s /\ flags_slots s af /\ ps_rep s = rep /\ presP F (winF F) m0 m
      /\ LIT nb d /\ dconst K d
      /\ bud_post d.   (* C: the arm budget at the loop head (as the lead glue) *)

  Lemma dconst_eq : forall K d d', dconst K d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_repeats d' = d_repeats d -> d_terse d' = d_terse d -> d_step_max d' = d_step_max d ->
    dconst K d'.
  Proof. intros K d d' (A1 & A2 & A3 & A4 & A5) E1 E2 E3 E4 E5. unfold dconst. rewrite E1, E2, E3, E4, E5. auto. Qed.

  (** C (the lead glue, word for word): the budget reads only the slots and d_steps *)
  Lemma nthN_repeat_same : forall {A} (x : A) n i, nthN i (repeat x n) x = x.
  Proof. intros A x n. induction n as [|n IH]; intros i; cbn; [reflexivity|]. destruct (i =? 0)%N; [reflexivity| apply IH]. Qed.
  Lemma dbud_slots_empty : forall B (d : DS), slots_empty d -> dbud B d.
  Proof.
    intros B d HSE i z ds Hi. unfold slots_empty in HSE. rewrite HSE, repeatN_repeat, nthN_repeat_same in Hi.
    discriminate Hi.
  Qed.
  (**                  , A LABELLED TRIAL EDITION (the dsk_blk carrier;             's word B2): bud_pre / bud_post
      carry BlkDef.dblk as their last conjunct: the empty slots meet it, and it reads only the slots. Three proof
      spots of this text follow the new conjunct (bud_post_same, bud_pre_bump, the fresh repeat); one new lemma
      (dblk_slots_empty); no statement changes. *)
  Lemma dblk_slots_empty : forall (d : DS), slots_empty d -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.BlkDef.dblk d.
  Proof.
    intros d HSE i z ds Hi. unfold slots_empty in HSE. rewrite HSE, repeatN_repeat, nthN_repeat_same in Hi.
    discriminate Hi.
  Qed.
  Lemma bud_post_same : forall (d d' : DS), d_h d' = d_h d -> d_steps d' = d_steps d -> bud_post d -> bud_post d'.
  Proof.
    intros d d' EH ES H. unfold bud_post in *. destruct H as [H HK]. rewrite ES.
    split; [eapply dbud_eqh; [exact H| exact EH]| exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.BlkDef.dblk_eqh d d' HK EH)].
  Qed.
  Lemma bud_pre_bump : forall (d d2 : DS), d_h d2 = d_h d -> d_steps d2 = d_steps d -> 0 <= d_steps d -> bud_post d ->
    bud_pre (sd_steps d2 (d_steps d2 + 1)).
  Proof.
    intros d d2 EH ES H0 H. unfold bud_pre, bud_post in *. destruct H as [H HK]. cbn [d_steps sd_steps]. split; [lia|].
    replace (d_steps d2 + 1 - 1) with (d_steps d) by lia.
    split; [eapply dbud_eqh; [exact H|]; cbn; exact EH|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.BlkDef.dblk_eqh; [exact HK|]. cbn. exact EH.
  Qed.

  (** one live frame *)
  Lemma frame_glue : forall F K sv af rep nb m0 d st ms,
    spctx_ok F K -> loop_live d = true -> at_head F K sv af rep nb m0 d st ms -> ExitKitU.exit_kitU m0 ->
    implM psegs (frame_iterD ps_so set_so_ps TGT d) st
          (fun r st' ms' => at_head F K sv af rep nb m0 (snd r) st' ms'
                            /\ d_budget (snd r) = d_budget d + 1 /\ d_step_max (snd r) = d_step_max d) ms.
  Proof.
    intros F K sv af rep nb m0 d st ms HC Hlive (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR & fc & m & s & -> & Hfc & HM & HS & HSI & HF & HRP & HP & HLI & HK & HBUD) EK0.
    pose proof (l0_facts nb d HLI Hlive) as LF. cbv zeta in LF.
    destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
    assert (HK2 : dconst K (snd (l0_d d))) by (eapply dconst_eq; [exact HK| ..]; assumption).
    (* the machine runs the loop head (silent) *)
    unfold loop_pc.
    replace (d_pc d <? zlength (d_prog d)) with true by (symmetry; apply Z.ltb_lt; pose proof (vw_cur _ (di_wf _ (li_dinv _ _ _ HLI))); lia).
    pose proof (FL0 F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc HC HM HS HK Hlive Hvr) as EV.
    rewrite (surjective_pairing (l0_d d)) in EV. cbv beta iota zeta in EV.
    eapply implM_evt; [exact EV|]. intros ms2 (y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & _ & HM2 & HS2 & HP2). clear EV.
    assert (EK2 : ExitKitU.exit_kitU m2) by exact (exit_kitU_pres _ _ _ _ HP2 (exit_kitU_pres _ _ _ _ HP EK0)).
    (* the model: header, budget *)
    unfold frame_iterD. rewrite frame_hdrD_pure. apply glue_pure. apply glue_modify.
    replace (sd_budget (sd_nbits (snd (hdr_d d)) 0) (d_budget (snd (hdr_d d)) + 1)) with (snd (l0_d d)) by (rewrite l0_d_eq; reflexivity).
    replace (fst (hdr_d d)) with (fst (l0_d d)) by (rewrite l0_d_eq; reflexivity).
    change DSL_OP_VM with 255.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => exists (z1 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z21 z28 z29 z30 z31 : word) FR' fc' m',
              ms' = MS (lregsP F z1 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z21 z28 z29 z30 z31) FR' (wz P_JOIN) fc' None m' (seg_rom psegs)
              /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m'
              /\ LIT nb (sd_pc (snd r) (d_fe (snd r))) /\ d_budget (snd r) = d_budget d + 1 /\ d_step_max (snd r) = d_step_max d
              /\ dconst K (snd r) /\ bud_post (snd r))).
    - destruct (Z.eqb_spec (fst (l0_d d)) 255) as [E255|NE255].
      + (* a VM frame *)
        rewrite E255. eapply implMD_mono.
        * eapply implMD_tallS; [| apply dsl_vopD_vfT].
          eapply (FVOP F K (snd (l0_d d)) st m2 s sv); try eassumption.
        * intros [u d3] st' ms' ((z1 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z21 & z28 & z29 & z30 & z31 & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3) & V3). cbn [fst snd] in *.
          pose proof (vop_facts nb d d3 HLI Hlive V3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          eexists z1, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z21, z28, z29, z30, z31, FR', fc', m'.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|].
          split; [eapply presP_trans; [exact HP| eapply presP_trans; [exact HP2| exact HP3]]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|]. split; [eapply dconst_eq; [exact HK| ..]; assumption|].
          (* C: a VM frame moves neither the slots nor d_steps *)
          eapply (bud_post_same d d3); [rewrite (vf_h _ _ _ _ _ V3); exact B15| rewrite (vf_steps _ _ _ _ _ V3); exact B7| exact HBUD].
      + (* a library frame *)
        pose proof (fl_pre nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6). cbv zeta in P1.
        eapply implMD_mono.
        * eapply (FFL F K (snd (l0_d d)) st m2 s sv (fst (l0_d d))); try eassumption.
          all: first [unfold l0_d; destruct (hdr_d d); reflexivity
                     | (* C: the arm budget headroom, from the loop head bound *)
                       eapply (bud_pre_bump d); [exact B15| exact B7| pose proof (vw_steps _ (di_wf _ (li_dinv _ _ _ HLI))); lia| exact HBUD]].
        * intros [u d3] st' ms' (z1 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z21 & z28 & z29 & z30 & z31 & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3 & FR3 & BU3). cbn [fst snd] in *.
          pose proof (fl_facts nb d _ d3 HLI Hlive FR3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          eexists z1, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z21, z28, z29, z30, z31, FR', fc', m'.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|].
          split; [eapply presP_trans; [exact HP| eapply presP_trans; [exact HP2| exact HP3]]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|]. split; [eapply dconst_eq; [exact HK| ..]; assumption| exact BU3].
    - (* the join: pc := frame_end (silent) *)
      intros [] d3 st' ms' (z1 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z21 & z28 & z29 & z30 & z31 & FR' & fc' & m' & -> & Hfc' & HM3 & HS3 & HP3 & L3 & C1 & C2 & HK3 & BU3).
      cbn [fst snd]. unfold modify. apply implMD_modify. cbn [fst snd].
      pose proof (FJ F K d3 st' m' s sv z1 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z21 z28 z29 z30 z31 FR' fc' HC HM3 HS3 HK3) as EV.
      eapply evt_mono; [exact EV|]. intros ms4 (m4 & -> & HM4 & HS4 & HP4).
      split; [| cbn; auto].
      eexists z1, z5, z6, z7, z8, z9, (wz (zlength (d_prog d3))), (wz (d_fe d3)), z12, z13, z14, z15, z16, z17, z18, z21, z28, z29, z30, z31, FR', fc', m4, s.
      split; [unfold loop_pc; cbn; destruct (d_fe d3 <? zlength (d_prog d3)); reflexivity|].
      split; [exact Hfc'|]. split; [exact HM4|]. split; [exact HS4|]. split; [exact HSI|]. split; [exact HF|]. split; [exact HRP|].
      split; [eapply presP_trans; [exact HP3| exact HP4]|]. split; [exact L3|]. split; [eapply dconst_eq; [exact HK3| ..]; reflexivity|].
      eapply (bud_post_same d3); [reflexivity| reflexivity| exact BU3].
  Qed.

  (** the frame loop: fuel exact; ends with the loop dead, the head shape kept *)
  Lemma frames_glue : forall fuel F K sv af rep nb m0 d st ms,
    spctx_ok F K -> Z.of_nat fuel = d_step_max d - d_budget d -> at_head F K sv af rep nb m0 d st ms -> ExitKitU.exit_kitU m0 ->
    implM psegs (run_framesD ps_so set_so_ps TGT fuel d) st
          (fun r st' ms' => at_head F K sv af rep nb m0 (snd r) st' ms' /\ loop_live (snd r) = false) ms.
  Proof.
    induction fuel as [|f IH]; intros F K sv af rep nb m0 d st ms HC Hfuel HA EK0; cbn [run_framesD]; apply glue_get.
    - destruct (loop_live d) eqn:E.
      + exfalso. destruct HA as (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR & fc & m & s & _ & _ & _ & _ & _ & _ & _ & _ & HLI & _).
        unfold loop_live in E. apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E. cbn in Hfuel. lia.
      + apply glue_ret. cbn [fst snd]. auto.
    - destruct (loop_live d) eqn:E.
      + eapply implMD_bind; [apply frame_glue; [exact HC| exact E| exact HA| exact EK0]|].
        intros [] d1 st1 ms1 (HA1 & HB1 & HS1). cbn [fst snd] in *. apply IH; [exact HC| lia| exact HA1| exact EK0].
      + apply glue_ret. cbn [fst snd]. auto.
  Qed.

  (** what the post-loop part of a repeat keeps of the D-state *)
  Record pkeep (d0 d : DS) : Prop := mkPkeep {
    pk_alloc_n : d_alloc_n d = d_alloc_n d0;  pk_arena : d_arena d = d_arena d0;  pk_prog : d_prog d = d_prog d0;  pk_cfg : d_cfg d = d_cfg d0;
    pk_repeats : d_repeats d = d_repeats d0;  pk_terse : d_terse d = d_terse d0;  pk_step_max : d_step_max d = d_step_max d0;
    pk_sched32 : d_sched32 d = d_sched32 d0 }.
  Lemma pkeep_refl : forall d, pkeep d d.  Proof. intros d; constructor; reflexivity. Qed.
  Lemma pkeep_trans : forall d0 d1 d2, pkeep d0 d1 -> pkeep d1 d2 -> pkeep d0 d2.
  Proof. intros d0 d1 d2 [A1 A2 A3 A4 A5 A6 A7 A8] [B1 B2 B3 B4 B5 B6 B7 B8]; constructor; congruence. Qed.
  Lemma pkeep_dconst : forall K d0 d, pkeep d0 d -> dconst K d0 -> dconst K d.
  Proof. intros K d0 d [A1 A2 A3 A4 A5 A6 A7 A8] HK. eapply dconst_eq; [exact HK| ..]; assumption. Qed.

  (** "at P_TD_HEAD for D-state [d]" (teardown entry; s3 = 16) *)
  Definition at_td (F : actxP) (K : spconst) (sv : svregs) (af : bool) (rep : Z) (m0 : mem) (d : DS) (st : PState) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem) (s : pslots),
      ms = MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31) FR (wz P_TD_HEAD) fc None m (seg_rom psegs)
      /\ frm0 fc /\ MINV F d st m /\ spriv F s sv m /\ slots_inv F K s /\ flags_slots s af /\ ps_rep s = rep /\ presP F (winF F) m0 m /\ dinv d /\ dconst K d.

  (** dsl_unreached: either the cursor already left the payload (no machine code) or the budget ran out (L0x, then U0) *)
  Lemma unreached_glue : forall F K sv af rep nb m0 d st ms,
    spctx_ok F K -> loop_live d = false -> at_head F K sv af rep nb m0 d st ms ->
    implM psegs (dsl_unreachedD ps_so set_so_ps TGT d) st
          (fun r st' ms' => at_td F K sv af rep m0 (snd r) st' ms' /\ pkeep d (snd r)) ms.
  Proof.
    intros F K sv af rep nb m0 d st ms HC Hdead HA.
    destruct HA as (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR & fc & m & s & -> & Hfc & HM & HS & HSI & HF & HRP & HP & HLI & HK & _).
    pose proof (li_dinv _ _ _ HLI) as Hd. pose proof (di_wf _ Hd) as W.
    unfold loop_pc. destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))) as [Hlt|Hge].
    - (* budget exhausted: L0x then U0 *)
      assert (Hbud : d_step_max d <= d_budget d).
      { unfold loop_live in Hdead. rewrite (proj2 (Z.ltb_lt _ _) Hlt) in Hdead. cbn in Hdead. apply Z.ltb_ge in Hdead. exact Hdead. }
      assert (Hvr : vroom d).
      { destruct HLI as [Hd' Hl Hnb Hsm Han Hob Hnc Hnf]. destruct W. unfold vroom, FRAME_OUT in *. lia. }
      eapply implM_evt; [apply (FL0x F K d st m s sv); eassumption|]. intros ms1 ->.
      eapply implMD_mono.
      + eapply implMD_tallS; [| apply (dsl_unreachedD_T zstepD zkill_def zkill_inf zser_def zser_inf nb); [exact HLI| exact Hdead]].
        eapply (FU0 F K d st m s sv); eassumption.
      + intros [u d'] st' ms' ((y1 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc' & HM' & HS' & HP') & Hd' & UK). cbn [fst snd] in *.
        destruct UK. split; [| constructor; assumption].
        eexists y1, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, x21, y28, y29, y30, y31, FR', fc', m', s.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM'|]. split; [exact HS'|]. split; [exact HSI|]. split; [exact HF|]. split; [exact HRP|].
        split; [eapply presP_trans; [exact HP| exact HP']|]. split; [exact Hd'|]. eapply dconst_eq; [exact HK| ..]; assumption.
    - (* the cursor left the payload: the model's test returns at once *)
      unfold dsl_unreachedD. cbn [dtD_limits zlib_targetDP zlib_targetD]. apply glue_get.
      rewrite (proj2 (Z.leb_le _ _) Hge). apply glue_ret. cbn [fst snd]. split; [| apply pkeep_refl].
      eexists x1, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x21, x28, x29, x30, x31, FR, fc, m, s.
      repeat (split; [first [reflexivity| eassumption]|]). exact HK.
  Qed.

  (* =================================================================== *)
  (** ** Teardown *)
  (* =================================================================== *)
  Lemma hclear_rel_pkeep : forall i d d', hclear_rel i d d' -> pkeep d d' /\ length (d_h d') = length (d_h d)
    /\ nthN i (d_h d') h_empty = h_empty /\ (forall j, j <> i -> nthN j (d_h d') h_empty = nthN j (d_h d) h_empty).
  Proof.
    intros i d d' HR. pose proof (hclear_rel_slots i d d' HR) as (S1 & S2 & S3).
    split; [| auto]. destruct HR as [[_ ->]|[_ [E _]]]; [apply pkeep_refl|]. rewrite E. destruct d; constructor; reflexivity.
  Qed.
  Lemma td1_rel_pkeep : forall k i d d', td1_rel k i d d' -> pkeep d d' /\ length (d_h d') = length (d_h d).
  Proof.
    intros k i d d' HR. unfold td1_rel in HR. destruct (h_kind (nthN i (d_h d) h_empty) =? k).
    - pose proof (hclear_rel_pkeep i d d' HR) as (A & B & _). auto.
    - subst d'. split; [apply pkeep_refl| reflexivity].
  Qed.

  #[local] Abbreviation TD1BODY k := (fun i : N => bindD (handle_at i) (fun e => if h_kind e =? k then dsl_hclear KILL i else ret tt)).

  (** the inner loop of the first teardown pass, from slot [i] with [cnt] slots to go (i in s0, k in s1, &V.h[i] in s2) *)
  Lemma td1_loop : forall cnt F K sv (rep : Z) m0 (k i : Z) acc d st
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word) FR fc m s,
    spctx_ok F K -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i -> 1 <= k <= 64 ->
    frm0 fc -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> presP F (winF F) m0 m -> dinv d -> dconst K d ->
    implM psegs (mrep_aux cnt (Z.to_N i) (TD1BODY k) acc d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsP F y1 y5 y6 y7 (wz 16) (wz k) y10 y11 y12 y13 y14 y15 y16 y17 (wz (ac_sp F + P_VH_OFF + 24 * 16)) x21 y28 y29 y30 y31)
                    FR' (wz P_TD_OTAIL) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m' /\ dinv (snd r) /\ pkeep d (snd r))
      (MS (lregsP F x1 x5 x6 x7 (wz i) (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz (ac_sp F + P_VH_OFF + 24 * i)) x21 x28 x29 x30 x31)
          FR (wz P_TD_ISTEP) fc None m (seg_rom psegs)).
  Proof.
    induction cnt as [|cnt IH]; intros F K sv rep m0 k i acc d st x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 FR fc m s
      HC Hcnt Hsum Hi Hk Hfc HM HS HSI HP Hd HK; [lia|].
    pose proof (spctx_inputs_ok F K HC) as (_ & _ & _ & Hsp0 & Hsp1).
    cbn [mrep_aux]. eapply implMD_bind.
    - eapply (FTD1 F K d st m s sv k i); try eassumption. lia.
    - intros e d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & TR1).
      cbn [fst snd] in *. pose proof (td1_rel_pkeep _ _ _ _ TR1) as [PK1 L1].
      eapply implM_evt; [apply (FTDit F k i); lia|]. intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      + (* that was the last slot *)
        replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux]. apply glue_ret. cbn [fst snd].
        replace (i + 1) with 16 by lia.
        eexists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [eapply presP_trans; [exact HP| exact HP1]|]. split; [exact Hd1| exact PK1].
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implMD_mono; [eapply (IH F K sv rep m0 k (i + 1)); try eassumption; try lia|].
        { eapply presP_trans; [exact HP| exact HP1]. }
        { eapply pkeep_dconst; [exact PK1| exact HK]. }
        intros [l d2] st2 ms3 (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & PK2).
        cbn [fst snd] in *.
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]). eapply pkeep_trans; [exact PK1| exact PK2].
  Qed.

  (** the first pass: kinds k, k-1, .., 1; ends at the second pass's first body (P_TD2_STEP, i = 0 in s0) *)
  Lemma td_desc_loop : forall k F K sv (rep : Z) m0 d st
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word) FR fc m s,
    spctx_ok F K -> (1 <= k <= 64)%nat ->
    frm0 fc -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> presP F (winF F) m0 m -> dinv d -> dconst K d ->
    implM psegs (clear_kinds_descD TGT k d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsP F y1 y5 y6 y7 (wz 0) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 x21 y28 y29 y30 y31)
                    FR' (wz P_TD2_STEP) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m' /\ dinv (snd r) /\ pkeep d (snd r))
      (MS (lregsP F x1 x5 x6 x7 (wz 0) (wz (Z.of_nat k)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (ac_sp F + P_VH_OFF)) x21 x28 x29 x30 x31)
          FR (wz P_TD_ISTEP) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros F K sv rep m0 d st x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 FR fc m s
      HC Hk Hfc HM HS HSI HP Hd HK; [lia|].
    cbn [clear_kinds_descD].
    set (PI := fun (d1 : DS) st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsP F y1 y5 y6 y7 (wz 16) (wz (Z.of_nat (S k))) y10 y11 y12 y13 y14 y15 y16 y17 (wz (ac_sp F + P_VH_OFF + 24 * 16)) x21 y28 y29 y30 y31)
                    FR' (wz P_TD_OTAIL) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F d1 st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m' /\ dinv d1 /\ pkeep d d1).
    eapply (implMD_bind _ _ _ _ _ (fun r => PI (snd r))).
    - (* clear_kindD (S k): the inner loop then ret *)
      unfold clear_kindD. cbn [dtD_limits zlib_targetDP zlib_targetD]. unfold mrep.
      eapply (implMD_bind _ _ _ _ _ (fun r => PI (snd r))).
      + replace (ac_sp F + P_VH_OFF) with (ac_sp F + P_VH_OFF + 24 * 0) by lia. change 0%N with (Z.to_N 0). subst PI.
        eapply (td1_loop (N.to_nat (DSL_HANDLES Lz)) F K sv rep m0 (Z.of_nat (S k)) 0 []); try eassumption; cbn; lia.
      + intros l d1 st1 ms1 H1. apply glue_ret. exact H1.
    - subst PI. intros [] d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & PK1).
      cbn [fst snd] in *.
      eapply implM_evt; [apply (FTDot F (Z.of_nat (S k))); lia|]. intros ms2 ->.
      destruct k as [|k'].
      + (* k = 1: on to the second pass *)
        cbn [clear_kinds_descD]. apply glue_ret. cbn [fst snd Z.of_nat Pos.of_succ_nat Z.ltb Z.compare Pos.compare].
        eexists y1, y5, y6, y7, (wz 1), (wz (1 - 1)), y11, y12, y13, y14, y15, y16, y17, (wz (ac_sp F + P_VH_OFF + 24 * 16)), y28, y29, y30, y31, FR', fc', m'.
        repeat (split; [first [reflexivity| eassumption]|]). exact PK1.
      + replace (1 <? Z.of_nat (S (S k'))) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implM_evt; [apply (FTDoh F (Z.of_nat (S (S k')) - 1))|]. intros ms3 ->.
        replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia.
        eapply implMD_mono; [eapply (IH F K sv rep m0 d1 st1); try eassumption; [lia| eapply pkeep_dconst; [exact PK1| exact HK]]|].
        intros [u d2] st2 ms4 (z1 & z5 & z6 & z7 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & PK2).
        cbn [fst snd] in *.
        eexists z1, z5, z6, z7, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]). eapply pkeep_trans; [exact PK1| exact PK2].
  Qed.

  (** the second pass: clear every slot; afterwards every slot is the empty entry (i in s0) *)
  Lemma td2_loop : forall cnt F K sv (rep : Z) m0 (i : Z) acc d st
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) FR fc m s,
    spctx_ok F K -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    frm0 fc -> MINV F d st m -> spriv F s sv m -> slots_inv F K s -> presP F (winF F) m0 m -> dinv d -> dconst K d ->
    length (d_h d) = 16%nat -> (forall j, (j < Z.to_N i)%N -> nthN j (d_h d) h_empty = h_empty) ->
    implM psegs (mrep_aux cnt (Z.to_N i) (fun j => dsl_hclear KILL j) acc d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsP F y1 y5 y6 y7 (wz 16) x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x21 y28 y29 y30 y31)
                    FR' (wz P_E0a) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F (snd r) st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m' /\ dinv (snd r) /\ pkeep d (snd r)
           /\ slots_empty (snd r))
      (MS (lregsP F x1 x5 x6 x7 (wz i) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31)
          FR (wz P_TD2_STEP) fc None m (seg_rom psegs)).
  Proof.
    induction cnt as [|cnt IH]; intros F K sv rep m0 i acc d st x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc m s
      HC Hcnt Hsum Hi Hfc HM HS HSI HP Hd HK Hlen Hbelow; [lia|].
    cbn [mrep_aux]. eapply implMD_bind.
    - eapply (FTD2 F K d st m s sv i); try eassumption. lia.
    - intros e d1 st1 ms1 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & HR1).
      cbn [fst snd] in *. pose proof (hclear_rel_pkeep _ _ _ HR1) as (PK1 & L1 & S1 & S2).
      assert (Hbelow1 : forall j, (j < Z.to_N (i + 1))%N -> nthN j (d_h d1) h_empty = h_empty).
      { intros j Hj. destruct (N.eq_dec j (Z.to_N i)) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Hbelow. lia. }
      eapply implM_evt; [apply (FTD2t F i); lia|]. intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      + replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux]. apply glue_ret. cbn [fst snd].
        replace (i + 1) with 16 in * by lia.
        eexists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [eapply presP_trans; [exact HP| exact HP1]|]. split; [exact Hd1|]. split; [exact PK1|].
        apply slots_empty_of; [rewrite L1; exact Hlen|]. intros j Hj. apply Hbelow1. lia.
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implMD_mono; [eapply (IH F K sv rep m0 (i + 1)); try eassumption; try lia|].
        { eapply presP_trans; [exact HP| exact HP1]. }
        { eapply pkeep_dconst; [exact PK1| exact HK]. }
        intros [l d2] st2 ms3 (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & PK2 & SE2).
        cbn [fst snd] in *.
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]). split; [eapply pkeep_trans; [exact PK1| exact PK2]| exact SE2].
  Qed.

  (** "at P_E0a for D-state [d]" (dsl_end entry), every slot empty *)
  Definition at_end (F : actxP) (K : spconst) (sv : svregs) (af : bool) (rep : Z) (m0 : mem) (d : DS) (st : PState) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem) (s : pslots),
      ms = MS (lregsP F x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31) FR (wz P_E0a) fc None m (seg_rom psegs)
      /\ frm0 fc /\ MINV F d st m /\ spriv F s sv m /\ slots_inv F K s /\ flags_slots s af /\ ps_rep s = rep /\ presP F (winF F) m0 m
      /\ dinv d /\ dconst K d /\ slots_empty d.

  Lemma teardown_glue : forall F K sv af rep m0 d st ms,
    spctx_ok F K -> at_td F K sv af rep m0 d st ms ->
    implM psegs (teardownD TGT d) st (fun r st' ms' => at_end F K sv af rep m0 (snd r) st' ms' /\ pkeep d (snd r)) ms.
  Proof.
    intros F K sv af rep m0 d st ms HC (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR & fc & m & s & -> & Hfc & HM & HS & HSI & HF & HRP & HP & Hd & HK).
    eapply implM_evt; [apply (FTDh F)|]. intros ms1 ->.
    unfold teardownD. cbn [dtD_limits zlib_targetDP zlib_targetD]. eapply implMD_bind.
    - change (Z.to_nat (DSL_KIND_MAX Lz)) with 64%nat. replace (wz 64) with (wz (Z.of_nat 64)) by reflexivity.
      eapply (td_desc_loop 64 F K sv rep m0 d st); try eassumption. lia.
    - intros [] d1 st1 ms2 (y1 & y5 & y6 & y7 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & PK1).
      cbn [fst snd] in *.
      set (PI := fun (d2 : DS) st' ms' => exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word) FR2 fc2 m2,
           ms' = MS (lregsP F z1 z5 z6 z7 (wz 16) y9 z10 z11 z12 z13 z14 z15 z16 z17 y18 x21 z28 z29 z30 z31) FR2 (wz P_E0a) fc2 None m2 (seg_rom psegs)
           /\ frm0 fc2 /\ MINV F d2 st' m2 /\ spriv F s sv m2 /\ presP F (winF F) m0 m2 /\ dinv d2 /\ pkeep d1 d2 /\ slots_empty d2).
      eapply (implMD_bind _ _ _ _ _ (fun r => PI (snd r))); subst PI.
      + unfold mrep. change 0%N with (Z.to_N 0).
        eapply (td2_loop (N.to_nat (DSL_HANDLES Lz)) F K sv rep m0 0 []); try eassumption; try (cbn; lia).
        all: try exact (vw_h_len _ (di_wf _ Hd1)). all: try (intros j Hj; lia). all: try (eapply pkeep_dconst; [exact PK1| exact HK]).
      + intros l d2 st2 ms3 (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & PK2 & SE2).
        cbn [fst snd] in *. apply glue_ret. cbn [fst snd].
        assert (PK : pkeep d d2) by (eapply pkeep_trans; [exact PK1| exact PK2]).
        split; [| exact PK].
        eexists z1, z5, z6, z7, (wz 16), y9, z10, z11, z12, z13, z14, z15, z16, z17, y18, x21, z28, z29, z30, z31, FR2, fc2, m2, s.
        repeat (split; [first [reflexivity| eassumption]|]). split; [eapply pkeep_dconst; [exact PK| exact HK]| exact SE2].
  Qed.

  (* =================================================================== *)
  (** ** One repeat body *)
  (* =================================================================== *)
  #[local] Abbreviation SUMST := (summary_state zstepD zkill_def zkill_inf zser_def zser_inf).

  Lemma dinv_sd_t : forall d t, dinv d -> dinv (sd_t d t).
  Proof. intros d t [W L A H00 HB HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
  Lemma dinv_summary : forall rep d, dinv d -> dinv (SUMST rep d).
  Proof.
    intros rep d [W L A H00 HB HID]. unfold summary_state. destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia.
    all: constructor.
  Qed.

  (** "at P_RE after the summary of repeat [rep]" *)
  Definition at_summed (F : actxP) (K : spconst) (sv : svregs) (af : bool) (rep : Z) (m0 : mem) (d : DS) (st : PState) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem) (s : pslots),
      ms = MS (lregsP F x1 x5 x6 x7 (wz rep) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31) FR (wz P_RE) fc None m (seg_rom psegs)
      /\ frm0 fc /\ SummedP hp F d st m /\ spriv F s sv m /\ slots_inv F K s /\ flags_slots s af /\ ps_rep s = rep /\ presP F (winF F) m0 m
      /\ dinv d /\ dconst K d /\ slots_empty d /\ d_arena d = [] /\ d_blocks d = [].

  Lemma body_glue : forall F K sv af rep nb m0 d st ms,
    spctx_ok F K -> 0 <= rep < k_repeats K -> at_head F K sv af rep nb m0 d st ms -> d_budget d = 0 -> ExitKitU.exit_kitU m0 ->
    implM psegs (rbodyD raw_free ps_so set_so_ps TGT rep d) st
          (fun r st' ms' => at_summed F K sv af rep m0 (snd r) st' ms' /\ fst r = (d_failed (snd r), d_saw_liberr (snd r))
                            /\ d_alloc_n (snd r) <= nb + 2^22) ms.
  Proof.
    intros F K sv af rep nb m0 d st ms HC Hrep HA HB0 EK0.
    assert (HLI : LIT nb d) by (destruct HA as (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR & fc & m & s & _ & _ & _ & _ & _ & _ & _ & _ & HLI & _); exact HLI).
    pose proof (di_wf _ (li_dinv _ _ _ HLI)) as W.
    unfold rbodyD. apply glue_get.
    (* the frame loop *)
    eapply implMD_bind; [apply (frames_glue _ F K sv af rep nb m0); [exact HC| rewrite Z2Nat.id; [reflexivity| pose proof (vw_budget _ W); lia]| exact HA| exact EK0]|].
    intros [] d2 st2 ms2 [HA2 Hdead2]. cbn [fst snd] in *.
    assert (HLI2 : LIT nb d2) by (destruct HA2 as (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR & fc & m & s & _ & _ & _ & _ & _ & _ & _ & _ & HLI2 & _); exact HLI2).
    (* dsl_unreached *)
    eapply implMD_bind; [apply (unreached_glue F K sv af rep nb m0); [exact HC| exact Hdead2| exact HA2]|].
    intros [] d3 st3 ms3 [HT3 PK3]. cbn [fst snd] in *.
    (* teardown *)
    eapply implMD_bind; [apply teardown_glue; [exact HC| exact HT3]|].
    intros [] d4 st4 ms4 [HE4 PK4]. cbn [fst snd] in *.
    destruct HE4 as (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR & fc & m & s & -> & Hfc & HM & HS & HSI & HF & HRP & HP & Hd4 & HK4 & HE4).
    (* dsl_end (silent): the model's tput, the machine's stores *)
    cbn [dtD_end zlib_targetDP zlib_targetD]. unfold z_endD, tput.
    assert (Hk0 : Forall (fun e => h_kind e = 0) (d_h d4)).
    { rewrite HE4, repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He. subst e. reflexivity. }
    pose proof (FE0a F K d4 st4 m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
                  HC HM HS HSI HK4 Hk0 (MemInv_statics_ok _ _ _ _ HM) Hfc) as EV.
    eapply implM_evt; [exact EV|]. clear EV.
    intros ms5 (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m5 & -> & Hfc5 & HEnd & HS5 & HP5).
    apply glue_modify.
    assert (HK5 : dconst K (sd_t d4 DslZlib.zt_init)) by (eapply dconst_eq; [exact HK4| ..]; reflexivity).
    (* arena release *)
    eapply implMD_bind; [eapply (FE0 F K (sd_t d4 DslZlib.zt_init) st4 m5 s sv); try eassumption; apply dinv_sd_t; exact Hd4|].
    intros [] d5 st5 ms6 (z1 & z5 & z6 & z7 & z8 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & FR6 & fc6 & m6 & -> & Hfc6 & Ed5 & HFr & HS6 & HP6).
    cbn [fst snd] in *. subst d5.
    (* summary *)
    eapply implMD_bind.
    { eapply implMD_tallR; [| apply (summaryD_T zstepD zkill_def zkill_inf zser_def zser_inf)].
      eapply (FS0 F K (sd_t d4 DslZlib.zt_init) st5 m6 s sv rep); try eassumption; try lia. all: apply dinv_sd_t; exact Hd4. }
    intros [] d6 st6 ms7 ((w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & FR7 & fc7 & m7 & -> & Hfc7 & HSum & HS7 & HP7) & [_ Ed6]).
    cbn [fst snd] in *. subst d6.
    (* read the flags and return *)
    apply glue_get. apply glue_ret. cbn [fst snd].
    destruct PK3, PK4. pose proof (li_alloc_n _ _ _ HLI2) as HA2n. pose proof (li_step_max _ _ _ HLI2) as HSM2.
    pose proof (vw_budget _ (di_wf _ (li_dinv _ _ _ HLI2))) as HB2.
    split; [| split; [reflexivity| cbn; unfold ARM_TICKS_MAX in *; lia]].
    eexists w1, w5, w6, w7, x9, w10, w11, w12, w13, w14, w15, w16, w17, x18, x21, w28, w29, w30, w31, FR7, fc7, m7, s.
    split; [reflexivity|]. split; [exact Hfc7|]. split; [exact HSum|]. split; [exact HS7|]. split; [exact HSI|]. split; [exact HF|]. split; [exact HRP|].
    split; [eapply presP_trans; [exact HP| eapply presP_trans; [exact HP5| eapply presP_trans; [exact HP6| exact HP7]]]|].
    split; [apply dinv_summary; apply dinv_sd_t; exact Hd4|].
    split; [eapply dconst_eq; [exact HK4| ..]; reflexivity|].
    split; [unfold slots_empty in *; cbn; exact HE4|]. split; [reflexivity|]. cbn. exact (MemInv_empty_ok _ _ _ _ HM HE4).
  Qed.

  (* =================================================================== *)
  (** ** The repeat loop *)
  (* =================================================================== *)
  (** what target_run's last fragment establishes, as a post over the model's result (status, final D-state) *)
  Definition XPOST (F : actxP) (sv : svregs) (m0 : mem) (r : Z * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv bits : word),
      ms' = MS (mkR (sv1 sv) (wz (ac_sp F + P_TR_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (sv8 sv) (sv9 sv)
                   (wz (fst r)) a1 a2 a3 a4 a5 a6 a7
                   (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv) (sv27 sv) t3 t4 t5 t6)
               FR' (ret_pc (sv1 sv)) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ mem_inv psegs m' /\ stk psegs m' (ac_lo F) (ac_sp F + P_TR_FRAME) /\ rw_cells psegs m' RERRNO [C4 errv]
      /\ rauxv_ok m' (ac_ab F) /\ RHEAP st' (ac_lb F) m' /\ stdout_file m' (ps_so st')
      /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (wz (d_alloc_n (snd r)))]
      /\ presP F (winF F) m0 m' /\ 0 <= fst r <= 3 /\ 0 <= d_alloc_n (snd r) < 2^31.

  Lemma LI_nb_mono : forall nb nb' d, LIT nb d -> nb <= nb' <= NB_MAX -> LIT nb' d.
  Proof. intros nb nb' d [A1 A2 A3 A4 A5 A6 A7 A8] H. constructor; try assumption; lia. Qed.

  Lemma rep_loop : forall k F K sv nb m0 (rep : Z) d st (af : bool)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word) FR fc m s,
    spctx_ok F K -> (1 <= k)%nat -> rep + Z.of_nat k = k_repeats K -> 0 <= rep ->
    frm0 fc -> RepHeadP F d st m -> spriv F s sv m -> slots_inv F K s -> flags_slots s af ->
    ginv libT nb d -> d_arena d = [] -> d_blocks d = [] -> d_prog d = k_prog K -> d_cfg d = k_cfg K -> nb + 2^22 * Z.of_nat k + 2^23 <= NB_MAX ->
    presP F (winF F) m0 m -> ExitKitU.exit_kitU m0 ->
    implM psegs (run_repeatsD raw_free ps_so set_so_ps TGT k rep (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) 0 af d) st
          (XPOST F sv m0)
          (MS (hregsP F rep x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31) FR (wz P_REPEAT_HEAD) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros F K sv nb m0 rep d st af x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc m s
      HC Hk Hrep Hrep0 Hfc HRH HS HSI HFS G Har Hbl Hprog Hcfg Hroom HP EK0; [lia|].
    pose proof (spctx_inputs_ok F K HC) as (IO & Hreps & Hsm & Hsp0 & Hsp1).
    rewrite RREP_R2.   (* r2: the S case keeps status (                section 4) *)
    (* R: V re-initialised, dsl_begin *)
    eapply implMD_bind.
    { eapply implMD_tallS; [| apply (rinitD_T zstepD zkill_def zkill_inf zser_def zser_inf nb); try eassumption].
      eapply (FRR F K d st m s sv rep); try eassumption; [| lia].
      eapply (dinv_fresh zstepD zkill_def zkill_inf zser_def zser_inf); [exact IO| exact Hreps| exact Hsm| exact G| exact Hbl]. }
    intros [] d1 st1 ms1 ((y1 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31 & FR1 & fc1 & m1 & -> & Hfc1 & HB1 & HS1 & HP1)
                            & (RP1 & Hpc1 & Hsch1 & Hbl1 & _ & _ & _ & HSE1 & (HZ1 & HZ2 & HZ3 & HZ4) & (HO1 & HO2 & HO3 & HO4) & _ & HW1)). cbn [fst snd] in *.
    destruct RP1 as (L1 & B1 & SM1 & PR1 & CF1 & RE1 & TE1 & LL1).
    destruct G as [GL GH GS GA GNB].
    assert (HA1 : at_head F K sv af rep nb m0 d1 st1
              (MS (lregsP F y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18
                          x21 y28 y29 y30 y31)
                  FR1 (wz (if 0 <? zlength (k_prog K) then P_LOOP_HEAD else P_TD_HEAD)) fc1 None m1 (seg_rom psegs))).
    { eexists y1, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, x21, y28, y29, y30, y31, FR1, fc1, m1, (set_rep s rep).
      split; [unfold loop_pc; rewrite Hpc1, PR1; reflexivity|]. split; [exact Hfc1|].
      split; [apply (Begun_MemInv_ok F d1 st1 m1 (set_rep s rep) sv); [exact HB1| exact HS1| exact HSE1| rewrite Hbl1; exact Hbl| exact HZ1| exact HZ2| exact HZ3| exact HZ4| exact HO1| exact HO2| exact HO3| exact HO4| exact HW1]|].
      split; [exact HS1|]. split; [exact HSI|]. split; [exact HFS|]. split; [reflexivity|]. split; [eapply presP_trans; [exact HP| exact HP1]|].
      split; [eapply LI_nb_mono; [exact L1| unfold NB_MAX in *; lia]|]. split; [unfold dconst; auto|].
      (* C: the fresh repeat has no live slot *)
      unfold bud_post. split; [apply dbud_slots_empty; exact HSE1| apply dblk_slots_empty; exact HSE1]. }
    (* the body *)
    eapply implMD_bind; [apply (body_glue F K sv af rep nb m0 d1 st1); [exact HC| lia| exact HA1| exact B1| exact EK0]|].
    intros [failed saw] d6 st6 ms6 (HSM6 & Efs & HA6). cbn [fst snd] in *. inversion Efs; subst failed saw. clear Efs.
    destruct HSM6 as (w1 & w5 & w6 & w7 & w9 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w18 & w21 & w28 & w29 & w30 & w31 & FR6 & fc6 & m6 & s6 & -> & Hfc6 & HSum & HS6 & HSI6 & HF6 & HRP6 & HP6 & Hd6 & HK6 & HE6 & Har6 & Hbl6).
    (* RE: flags, rep test *)
    eapply implM_evt; [eapply (FRE F K d6 st6 m6 s6 sv rep af); try eassumption; lia|].
    intros ms7 (m7 & s7 & -> & HRH7 & HS7 & HSI7 & HRP7 & HFS7 & HP7).
    pose proof (di_wf _ Hd6) as W6.
    destruct k as [|k'].
    - (* the last repeat: return *)
      replace (rep + 1 =? k_repeats K) with true by (symmetry; apply Z.eqb_eq; cbn in Hrep; lia).
      cbn [run_repeatsD]. unfold ret. apply implMD_ret.
      eapply evt_mono; [eapply (FX F K d6 st6 m7 s7 sv (rep + 1)); try eassumption|].
      intros ms8 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m8 & errv & bits & -> & MI & STK & ER & AU & RH & SO & ALLOCINJ & HP8).
      eexists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR6, fc6, m8, errv, bits. cbn [fst snd].
      split; [reflexivity|]. split; [exact Hfc6|]. repeat (split; [assumption|]).
      split; [eapply presP_trans; [exact HP6| eapply presP_trans; [exact HP7| exact HP8]]|].
      split; [destruct (af || d_failed d6); lia|]. exact (vw_alloc_n _ W6).
    - (* another repeat *)
      replace (rep + 1 =? k_repeats K) with false by (symmetry; apply Z.eqb_neq; lia).
      eapply (IH F K sv (nb + 2^22) m0 (rep + 1) d6 st6); try eassumption; try lia.
      + constructor; [exact I| exact HE6| exact (vw_sched32 _ W6)| pose proof (vw_alloc_n _ W6); lia| unfold NB_MAX in *; lia].
      + destruct HK6 as (K1 & _). exact K1.
      + destruct HK6 as (_ & K2 & _). exact K2.
      + eapply presP_trans; [exact HP6| exact HP7].
  Qed.

  (* =================================================================== *)
  (** ** THE TARGET of this file: rl's main's hypothesis on P *)
  (* =================================================================== *)
  Lemma pdrv_pres_of_presP : forall F m m', presP F (winF F) m m' -> pdrv_pres (ac_lb F) (ac_sp F + P_TR_FRAME) m m'.
  Proof.
    intros F m m' HP a Ha Hc Hx. apply HP; [exact Ha|]. unfold pclient, winF. unfold P_TR_FRAME in *.
    destruct Hc as [H1|[[H2 H3]|H4]]; [left; lia| | right; left; exact H4].
    right; right. split; [unfold PRELRO_LO, GLOBALS_TOP; lia|].
    unfold plib_w. unfold rin_ivs, pstdout_ivs in Hx. intros [A|[A|[A|A]]]; apply Hx; [right; right; left; exact A| | left; exact A| right; left; exact A].
    exfalso. exact (H3 A).
  Qed.

  Theorem target_run_glueP : ptarget_run_stmtx RUN.   (* Orig r1: the x form *)
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB p A cap L content AB lo errv bitmap
           HRH HIn HBA HFC Hlen Hcap HL0 HL6 Hbm (HAEF & HDSLC & HUP & HUR) HAU HspAB HAB Hstk Hlo Hlo2 HER HMI Hfc HSO Htp Hsp16 Ha0 Ha1 Ha2 Ha3 EK.
    (* the prologue *)
    eapply implM_evt; [eapply FT; try eassumption; exact HUR|].
    cbv zeta. intros ms1 (x1 & x5 & x6 & x7 & x8 & x9 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x21 & x28 & x29 & x30 & x31 & FR1 & fc1 & m1 & s & -> & Hfc1 & HRH1 & HS1 & HSI1 & HFS1 & HC & HP1).
    set (config := hdr_config L content) in *. set (payload := hdr_payload L content) in *.
    set (F := ACTX (bv_unsigned sp - P_TR_FRAME) (bv_unsigned gp) (p, A, cap) LB (A + 6 + L) (A + 2) lo AB (t_pconst A L content config)) in *.
    set (c0 := nth 0 config 0) in *.
    set (K := SPC payload config (1 + c0 mod 4) (Z.testbit c0 2) (Z.shiftl 1024 (2 * ((c0 / 8) mod 4)))) in *.
    set (sv := SVR s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in *.
    assert (KP : k_prog K = payload) by reflexivity. assert (KC : k_cfg K = config) by reflexivity.
    assert (KR : k_repeats K = 1 + c0 mod 4) by reflexivity. assert (KT : k_terse K = Z.testbit c0 2) by reflexivity.
    assert (KS : k_step_max K = Z.shiftl 1024 (2 * ((c0 / 8) mod 4))) by reflexivity.
    pose proof (spctx_inputs_ok F K HC) as (IO & Hreps & Hsm & Hsp0 & Hsp1).
    pose proof (Z.mod_pos_bound c0 4 ltac:(lia)) as Hm4.
    (* the repeat loop, then the result map *)
    unfold runDP, runD_zlibP, runD_zlib, target_runD. cbn [dtD_limits zlib_targetDP zlib_targetD]. cbv zeta.
    fold config. fold c0. change (Z.of_N (DSL_STEPS Lz)) with 1024.
    eapply implM_bind.
    - pose proof (rep_loop (Z.to_nat (k_repeats K)) F K sv 0 m 0 (init_dstate TGT bitmap config payload) st false
                    x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR1 fc1 m1 s HC) as R.
      rewrite KP, KC, KR, KT, KS, Z2Nat.id in R by lia. apply R; clear R; try assumption; try lia.
      + constructor; [exact I| reflexivity| cbn; rewrite Hbm; apply hdr_bitmap_ok; exact HFC| cbn; lia| unfold NB_MAX; lia].
      + reflexivity.
      + reflexivity.
      + unfold NB_MAX. lia.
    - intros [status dF] st' ms' XP. cbn [fst snd]. apply implM_ret. apply evt_done.
      destruct XP as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & errv' & bits & -> & Hfc' & MI & STK & ER & AU & RH & SO & ALLOCINJ & HP' & Hst & Hn).
      cbn [fst snd] in *. unfold ptarget_run_post.
      eexists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR', fc', m', errv'.
      change (sv1 sv) with ra. change (sv8 sv) with s0. change (sv9 sv) with s1. change (sv18 sv) with s2. change (sv19 sv) with s3.
      change (sv20 sv) with s4. change (sv21 sv) with s5. change (sv22 sv) with s6. change (sv23 sv) with s7. change (sv24 sv) with s8.
      change (sv25 sv) with s9. change (sv26 sv) with s10. change (sv27 sv) with s11.
      replace (wz (ac_sp F + P_TR_FRAME)) with sp by (subst F; cbn [ac_sp]; unfold wz; rewrite <- (Z_to_bv_bv_unsigned sp) at 1; f_equal; lia).
      replace (wz (ac_gp F)) with gp by (subst F; cbn [ac_gp]; unfold wz; symmetry; apply Z_to_bv_bv_unsigned).
      rewrite <- Htp.
      split; [reflexivity|]. split; [exact Hst|]. split; [exact Hn|]. split; [exact MI|]. split; [exact Hfc'|].
      split; [subst F; cbn [ac_lo ac_sp] in STK; replace (bv_unsigned sp - P_TR_FRAME + P_TR_FRAME) with (bv_unsigned sp) in STK by lia; exact STK|].
      split; [exact ER|]. split; [exact AU|].
      split; [pose proof (pdrv_pres_of_presP F m m' HP') as TP; subst F; cbn [ac_lb ac_sp] in TP; replace (bv_unsigned sp - P_TR_FRAME + P_TR_FRAME) with (bv_unsigned sp) in TP by lia; exact TP|].
      split; [exact RH|]. split; [exact SO|]. exists bits. exact ALLOCINJ.
  Qed.
End Glue.
