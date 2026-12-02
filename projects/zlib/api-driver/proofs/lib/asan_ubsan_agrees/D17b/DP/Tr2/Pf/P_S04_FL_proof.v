(*                          target_run segment P_S04_FL (api r2          PLAIN, pin            , lps         ), the PROOF
   of the fixed statement D17b/DP/Tr2/Seg/P_S04_FL.frag_FLx_stmtP: entry target_run+0x400 (dispatch), exit target_run+0x3b30
   (join) through the arm (entry = op-table target k) and the [li s11,255] at target_run+0x3b2c; 21 own instructions.
   Port of the 11-15 D17b/DP/Sp/P_fr_loop.v (minv_machine, frag_FLx_proof): the same steps over the r2 frame (Tr2/PSpFrame:
   V @520, the step counter @V+80 = SPF+600, frame 1328), the r2 loop register file (Tr2/PSpInv.lregsP: s10 = cfg_len fixed,
   no x26 binder) and the r2 arm contract (Tr2/ArmStmtP.arm_stmtPxB, arm_postP without s10).
   Built on, read only: (RULING    )          's spine walks, tree path D17b/DP/Tr2/Seg/: SP1Walk (          tr_D, the r2 walk
   of target_run+0x400 .. the arm entry, all 28 residues; it needs H_frame_hdr2         ); (           ,    ) w2's built
                           (          's r2 copy of the 11-15 P_fr_lib: minv_reframe, spriv_frame, presP_of_munch,
   spriv_presP, ...) and DP/Sp/PSpMD.
   Section hypotheses (        R1,    ), with their 11-15 sources:
     AMP  : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp   (11-15 D17b/DP/Sp/P_fr_loop.v:48);
            this proof reads its fields lr_frame and lr_vm only (as the 11-15 proof);
     ARMS : forall k, (k < 28)%N -> arm_stmtPxB .. k                           (11-15 D17b/DP/Sp/P_fr_loop.v:135).
   The closing lemma frag_FLx_proof_A states the same with ARMS given as the 28 fixed arm statements P_A00_stmt .. P_A27_stmt
   (D17b/DP/Tr2/Seg/P_Akk.v), the form P_C_COMPOSE discharges. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A00 P_A01 P_A02 P_A03 P_A04 P_A05 P_A06 P_A07 P_A08 P_A09
  P_A10 P_A11 P_A12 P_A13 P_A14 P_A15 P_A16 P_A17 P_A18 P_A19 P_A20 P_A21 P_A22 P_A23 P_A24 P_A25 P_A26 P_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SP1Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S04_FL.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the six conjuncts of [pactx_ok] this file reads (by projection, so a conjunct appended later (RULING R6) keeps it) *)
Lemma pactx_facts {rc : runConstT} : forall F : actxP, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

(**            (small pure lemmas with no built r2 twin, proved here under the 11-15 names): the exit kit rides across any
    [presP], over the r2 [presP] / [pclient] of               11-15                                      (exit_kit_outside_winP)
    and :30 (exit_kitP_pres), word for word. *)
Lemma exit_kit_outside_winP : forall (F : actxP) (W : Z -> Prop) a, ExitKitP.exit_kit_cellsP a -> pclient F W a.
Proof.
  intros F W a Ha. pose proof (ExitKitP.exit_kit_cells_imgP a Ha) as (R & N1 & N2 & N3 & N4).
  right; right. split; [unfold GLOBALS_TOP; exact R|].
  unfold plib_w. tauto.
Qed.

Lemma exit_kitP_pres : forall (F : actxP) (W : Z -> Prop) (m m' : word -> option byte),
  presP F W m m' -> ExitKitP.exit_kitP m -> ExitKitP.exit_kitP m'.
Proof.
  intros F W m m' PR K. apply (ExitKitP.exit_kitP_frame m m' K).
  intros a Ha HC. exact (PR a Ha (exit_kit_outside_winP F W a HC)).
Qed.

Section FrLoop.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** everything a segment lemma wants, out of the opened invariant + the context *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrP.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1328 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof (pactx_facts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  Ltac open_minv MI :=
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).

  (** the side goals [minv_reframe] leaves, by shape *)
  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- wbelow _ _ _ => unfold wbelow; repeat constructor; cbn; lia
    | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  (* ------------------------------------------------------------------ *)
  (** ** frag_FL: steps++ and op (tr_D), the INLINED arm (premise, accounting included), [li s11,255] *)
  (* ------------------------------------------------------------------ *)
  Hypothesis ARMS : forall k, (k < 28)%N -> arm_stmtPxB zstepD zkill_def zkill_inf zser_def zser_inf librep hp k.

  Lemma frag_FLx_proof : frag_FLx_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold frag_FLx_stmtP. intros F K d st m s sv raw x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR DC RB RNE SB NOK NLE NSK NB DINV ROOM FRM EKX BUD.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & Erest).
    pose proof (vw_steps _ WF) as VS. pose proof (vw_budget _ WF) as VB. pose proof (vw_step_max _ WF) as VSM.
    unfold lregsP, wz, P_V_OFF in *.
    (* steps++ ; op ; the table jump, up to the arm's entry *)
    apply implM_prefix.
    eapply (tr_D _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) raw c m FR fc); [lia| lia| lia| exact V| exact WFC| rewrite E12; lia| exact MEMI|].
    intros k m1 y10 y13 KR EK V1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (SPR1 : spriv F s sv m1) by (eapply spriv_frame; [exact SPR| exact MU1| exact WM1| cbn; lia| cbn; lia]).
    assert (MINV1 : MINV F (sd_steps d (d_steps d + 1)) st m1).
    { eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d _ st m m1 _ c (inc_steps c) LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact MU1| exact WM1| exact MI1| exact V1| exact ST1| reflexivity].
      all: reframe_sides.
      - eapply spriv_band. exact SPR1.
      - unfold inc_steps. vm_rel_from REL.
      - destruct WF; constructor; dvcbn; try assumption; try lia. }
    assert (PR1 : presP F (winF F) m m1) by (eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU1| exact WM1| unfold wbelow; repeat constructor; cbn; lia]).
    pose proof (spriv_pscratch F s sv m1 SPR1) as SC1.
    clear V REL CH SC HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX V1 MU1 WM1 MI1 ST1 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 Erest VS VB VSM WF IB1 IB2 IB3.
    clear LA LBL errv.
    (* the model: modify, then the arm with its accounting *)
    apply implMD_modify_bind. cbv zeta.
    assert (EOP : Z.of_N (Z.to_N raw mod dtD_ops (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf))%N = raw mod 28).
    { cbn [dtD_ops zlib_targetDP zlib_targetD]. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    assert (EK2 : (Z.to_N raw mod dtD_ops (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf))%N = Z.to_N k).
    { apply N2Z.inj. rewrite EOP, Z2N.id by lia. exact EK. }
    rewrite EK2.
    eapply implM_post_evt.
    { eapply (ARMS (Z.to_N k) ltac:(lia) F (sd_steps d (d_steps d + 1)) st);
        [exact AOK| exact MINV1| exact SC1| exact DINV| exact ROOM| dvcbn; exact NOK| dvcbn; exact NLE| dvcbn; exact NSK| dvcbn; exact NB| reflexivity| reflexivity| rewrite Z2N.id by lia; reflexivity| exact FRM
        | exact (exit_kitP_pres _ _ _ _ PR1 EKX)| exact BUD]. }
    cbv beta. intros [rv d'] st' ms' [PO BPO]. unfold arm_postP in PO. destruct rv.
    destruct PO as (ra' & t0 & t1 & t2 & q8 & q9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & q18 & q19 & q27 & t3 & t4 & t5 & t6 & FR' & fc' & m2 & -> & FRM' & MI2 & SC2 & PR2 & FL).
    (* li s11,255 : back at the join *)
    unfold arm_regsP, wz, P_ARM_EXIT. pose proof MI2 as MI2'.
    destruct MI2' as (c2 & LA2 & LBL2 & errv2 & V2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & _).
    zstep. apply evt_done.
    exists ra', t0, t1, t2, q8, q9, a0, a1, a2, a3, a4, a5, a6, a7, q18, q19, t3, t4, t5, t6, FR', fc', m2.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI2|]. split.
    - eapply (spriv_presP F (winArmP F)); [exact SPR1| exact PR2| exact SC2| intros a Ha; left; exact Ha| lia| lia].
    - split; [| split; [rewrite EK; first [exact FL| rewrite Z2N.id in FL by lia; exact FL]| cbn [snd] in BPO |- *; exact BPO]].
      eapply presP_trans; [exact PR1|]. eapply presP_mono; [| exact PR2].
      unfold winArmP, winF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, P_TR_FRAME. intros a Ha. lia.
  Qed.
End FrLoop.

(** the same with the 28 fixed arm statements (D17b/DP/Tr2/Seg/P_Akk.P_Akk_stmt) as the hypotheses in place of ARMS *)
Lemma frag_FLx_proof_A {rc : runConstT} : forall zstepD zkill_def zkill_inf zser_def zser_inf librep hp,
  arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A00.P_A00_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A01.P_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A02.P_A02_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A03.P_A03_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A04.P_A04_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A05.P_A05_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A06.P_A06_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A07.P_A07_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A08.P_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A09.P_A09_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A10.P_A10_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A11.P_A11_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A12.P_A12_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A13.P_A13_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A14.P_A14_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A15.P_A15_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A16.P_A16_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A17.P_A17_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A18.P_A18_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A19.P_A19_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A20.P_A20_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A21.P_A21_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A22.P_A22_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A23.P_A23_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A24.P_A24_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A25.P_A25_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A26.P_A26_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  P_A27.P_A27_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
  frag_FLx_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
Proof.
  intros zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP
    H00 H01 H02 H03 H04 H05 H06 H07 H08 H09 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27.
  apply (frag_FLx_proof zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP).
  intros k Hk.
  assert (KC : forall z : Z, 0 <= z < 28 -> z = 0 \/ z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7 \/ z = 8 \/ z = 9 \/ z = 10
             \/ z = 11 \/ z = 12 \/ z = 13 \/ z = 14 \/ z = 15 \/ z = 16 \/ z = 17 \/ z = 18 \/ z = 19 \/ z = 20 \/ z = 21 \/ z = 22 \/ z = 23
             \/ z = 24 \/ z = 25 \/ z = 26 \/ z = 27) by (intros z Hz; lia).
  rewrite <- (N2Z.id k).
  destruct (KC (Z.of_N k) ltac:(lia)) as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]];
    rewrite E; assumption.
Qed.

(* Print Assumptions of frag_FLx_proof and frag_FLx_proof_A: in the separate check file P_S04_FL_check.v (RULING      each
   Print Assumptions takes over 2 s here); result: the 13 PrimInt63 / PrimString / PrimArray names only. *)
