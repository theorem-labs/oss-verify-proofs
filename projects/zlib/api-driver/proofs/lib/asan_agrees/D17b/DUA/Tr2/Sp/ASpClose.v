(*                         (claim               ; RULING     names kept): r2 port of the 11-15 D17b/DUA/Sp/ASpClose.v to
   D17b/DUA/Tr2/Sp/ASpClose.v =           's relabel e4 base with          's one edit (                        the 11-15
   ASpFrags import becomes D17b.DUA.Tr2.Seg.A_SegBase, where r2 keeps sprivXA / spctx_okA), nothing else. Imports: Tr2/Sp ASpPres,
   A_minvA, ASpKit, ASpKitF (     ) and ASpKitS (                     ). The 11-15 header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT over the
   mover's twin of           's                 (closing a silent fragment), FOR THE ORIGINAL's FRAME.
   ONLY [frag_closeA] IS PORTED HERE; the twin's second lemma [frag_closeA'] (a window with a callee's stack shadow)
   comes with the first fragment that needs it.
   A LABELLED       of Orig/DUA/Sp/ASpFrags r0 (its statements are with            for ruling): it closes over that
   text's frame predicate [sprivXA].
   WHAT DIFFERS FROM THE TWIN:
   - the window is ASpKitS's [win_vs1] / [win_vss1]: pieces of V, of a callee's frame BELOW THE FRAME BASE
     [LOW, ac_s1 F), of that frame's shadow (twin: below ac_sp F, which was the base). Such a window is a twin
     window too ([win_vs1_vs], [win_vss1_vss]), so the MemInvA half is the twin's, line for line;
   - the private half is [sprivXA F SPE T sv m] (ASpFrags): ASpInv r1's sprivA by ASpKitS.sprivA_munchVS / VSS, and
     the arms' locals [afkA] by the new [afkA_munchVSS];
   - the caller gives the stack BELOW THE FRAME BASE at the new memory ([stk psegs m' (ac_lo F) (ac_s1 F)]: what a
     callee's spec at sp = s1 gives); the frame's own part is kept by the window ([stk_frame_upA]). Twin: the caller
     gave it up to ac_sp F;
   - [afrag_openA]: the context's two frame equations in the Orig order (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE,
     ES1 : ac_s1 F = tr_s1 SPE), 704 for 512. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* r2: sprivXA (ASpFrags is no r2 module) *)
 From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitS ASpKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

(** the prelude the fragment proofs share: MemInvA opened at its witnesses, the context's facts named *)
(** Orig/: ESP and ES1 are the context's two frame equations in ITS order; 704 <= SPE *)
Ltac afrag_openA librep hp AI glob_shzA F SPE SP FP MI :=
  destruct MI as (c & MC); apply MemInvAc_iff in MC; destruct MC as (LA & LBL & errv & MO);
  pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _);
  pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC;
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                     & VAB & SMF0 & SMF3b & _);
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                    & SZ0 & SW & SHZV & GLOB & VHU & PENA);
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9);
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & _);
  pose proof (@ATOP_lo _) as AL; pose proof (@ATOP_hi _) as AH;
  (* target_run's fake frame (2048 bytes, V at + 480) lies below the run's stack *)
  pose proof (FKA _ FK5) as FKF;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF;
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF;
  assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia);
  pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _);
  assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).

(** a window below the frame base is a window below the frame's top *)
Lemma win_vs1_vs : forall F LOW W, win_vs1 F LOW W -> ac_s1 F <= ac_sp F -> win_vs F LOW W.
Proof.
  intros F LOW W HW LE. eapply Forall_impl; [| exact HW]. intros [l h] [X|X]; cbn in *; [left; exact X| right; lia].
Qed.
Lemma win_vss1_vss : forall F LOW W, win_vss1 F LOW W -> ac_s1 F <= ac_sp F -> win_vss F LOW W.
Proof.
  intros F LOW W HW LE. eapply Forall_impl; [| exact HW].
  pose proof (div8_bounds (ac_s1 F)). pose proof (div8_bounds (ac_sp F)).
  intros [l h] [X|[X|X]]; cbn in *; [left; exact X| right; left; lia| right; right; rewrite !shadow_of_div in *; lia].
Qed.

(** a [win_vs] window from [LOW >= ac_lo + 4096] is an arm footprint without scratch pieces *)
Lemma warmA_of_vs : forall F LOW W, win_vs F LOW W -> ac_lo F + 4096 <= LOW -> warmA F W [].
Proof.
  intros F LOW W HW HL. eapply Forall_impl; [| exact HW].
  intros [l h] [X|X]; cbn [fst snd] in X; unfold warm_bodyA, warm_baseA; cbn [fst snd].
  - right. right. left. lia.
  - left. lia.
Qed.

(** a window below the frame base misses a range at or above it that is apart from V *)
Lemma disjoint_from_vss1 : forall F LOW W A k, win_vss1 F LOW W ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> ac_s1 F <= A -> (A + k <= shadow_of LOW \/ shadow_of (ac_s1 F) <= A) ->
  disjoint_from W A k.
Proof.
  intros F LOW W A k HW H1 H2 H3. induction W as [|[l h] W IH]; cbn [disjoint_from fst snd]; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn [fst snd] in F1. split; [lia| apply IH; exact F2].
Qed.

Section CloseK.
  Context {rc : runConstT}.

  (** the stack up to the frame's top, from the stack below the frame base at the new memory and the frame's own
      bytes, which a window below the base keeps *)
  Lemma stk_frame_upA : forall F LOW W m m', stk psegs m (ac_lo F) (ac_sp F) -> stk psegs m' (ac_lo F) (ac_s1 F) ->
    munch W m m' -> wmono psegs m m' -> win_vss1 F LOW W ->
    V_A F + A_V_SIZE <= ac_s1 F -> ac_s1 F <= ac_sp F -> ac_sp F <= 2^47 -> HIGHMEM_LO <= LOW -> LOW <= ac_s1 F ->
    ac_lo F <= ac_s1 F ->
    stk psegs m' (ac_lo F) (ac_sp F).
  Proof.
    intros F LOW W m m' ST ST1 MU WM HW VB LE S47 L0 LS LL.
    assert (UP : stk psegs m' (ac_s1 F) (ac_sp F)).
    { eapply stk_munchA; [| exact MU| exact WM|].
      - destruct ST as (S0 & S1 & S2). split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia.
      - eapply disjoint_from_vss1; [exact HW| right; lia| lia|].
        right. pose proof (div8_bounds (ac_s1 F)). rewrite shadow_of_div. unfold SHB, HIGHMEM_LO in *. lia. }
    destruct ST1 as (S0 & S1 & S2). destruct UP as (_ & U1 & U2).
    split; [exact S0|]. split; [exact U1|]. intros a Ha.
    destruct (Z.lt_ge_cases a (ac_s1 F)) as [LT|GE]; [apply S2; lia| apply U2; lia].
  Qed.

  (** the arms' locals in the fake frame across a window below the frame base *)
  Lemma afkA_munchVSS : forall F m m' W LOW, afkA F m -> munch W m m' -> wmono psegs m m' -> win_vss1 F LOW W ->
    0 <= ac_fr F -> amem_rng (ac_fr F) 2048 -> ac_fr F + 2048 <= LOW -> HIGHMEM_LO <= LOW -> LOW <= ac_s1 F ->
    ac_s1 F <= 2^47 -> afkA F m'.
  Proof.
    intros F m m' W LOW ((bs & HB) & HS) MU WM HW F0 FS F1 HL LS S47. unfold amem_rng in FS.
    pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_s1 F)).
    assert (K : forall a, (ac_fr F + 32 <= a < ac_fr F + 480)
                          \/ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> eqon m m' a).
    { intros a Ha. rewrite shadow_of_div in Ha.
      apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; lia|].
      eapply outside_vss1; [exact HW| | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
        unfold SHB, HIGHMEM_LO in *; lia. }
    split.
    - exists bs. eapply rw_cells_eqon; [exact HB|]. intros a Ha. cbn [cells_size csize] in Ha.
      unfold A_FK_LOC, A_FK_LOCSZ in Ha. rewrite Nat.add_0_r in Ha. change (Z.of_nat 448) with 448 in Ha. apply K. left. lia.
    - eapply rw_cells_eqon; [exact HS|]. intros a Ha. rewrite fkloc_shcells_size in Ha. change (Z.of_nat 56) with 56 in Ha.
      apply K. right. lia.
  Qed.

  (** r1 (          ): the fragment predicate across a SITE the spine calls at or below its frame base (a note, a
      vnote, a stage:       's kit sites, whose posts have these three facts): the callers' view outside V
      ([presFA] over [winVA]), every byte from the call's sp up to 2^47 (values), and what was writable stays
      writable. The patched twin crossed a site by ASpKit.sprivA_presFA over V alone: there the frame lay at or above
      ac_sp F; here the frame's own 704 bytes come back by the sp clause. Nothing above this line differs from r0
      7a5e6c02 *)
  Lemma sprivXA_siteA : forall AI F K SPE T sv m m' SPV,
    spctx_okA F K SPE -> sprivXA F SPE T sv m -> presFA AI F (winVA F) m m' ->
    (forall a, SPV <= a < 2^47 -> m' (Mem.wa a) = m (Mem.wa a)) -> SPV <= ac_s1 F -> wmono psegs m m' ->
    sprivXA F SPE T sv m'.
  Proof.
    intros AI F K SPE T sv m m' SPV SP SPR PR KSP SPL WM.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    eapply (sprivXA_close F SPE T X0 hv0 sn0 sw0 h20 fsv0 sv m' FSZ).
    - eapply aframeA_eqonA; [exact FSZ| exact AF0|]. intros a Ha.
      split; [apply KSP; lia| intros X; apply WM; exact X].
    - eapply (sprestA_presFA AI F SPE sv fsv0 m m' SR0);
        [eapply presFA_weaken; [exact PR| intros a0' Ha0'; unfold winVA, winArmA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia]
        | exact FK5| exact FR32| | | exact A32| |];
        unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia.
    - exact (afk_keepVA AI F m m' AOK PR AK0).
  Qed.
End CloseK.

Section Close.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma frag_closeA : forall F K SPE RNG (d d' : DS) st m m' T sv (c c' : vmc) LA LBL errv W LOW,
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivXA F SPE T sv m ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_s1 F) ->
    win_vs1 F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_s1 F ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvA librep hp AI glob_shzA F RNG d' st m' /\ sprivXA F SPE T sv m' /\ presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F K SPE RNG d d' st m m' T sv c c' LA LBL errv W LOW SP MO SPR MU WM MI' ST1 HW1 HL1 HL2 V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    assert (HW : win_vs F LOW W) by (apply (win_vs1_vs F LOW W HW1); lia).
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply (stk_frame_upA F LOW W m m' STK ST1 MU WM (win_vs1_vss1 F LOW W HW1));
        unfold A_V_SIZE, ARM_STACK_A, HIGHMEM_LO in *; lia. }
    pose proof (warmA_of_vs _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W) by (eapply win_vs_amem; [exact HW| exact RV| unfold HIGHMEM_LO; lia| lia]).
    (* a range below the stack floor and apart from V misses the window *)
    assert (DJ : forall A k, A + k <= ac_lo F -> (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> disjoint_from W A k).
    { intros A k H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    assert (DJI : forall A k, A + k <= V_A F -> A + k <= ac_lo F -> disjoint_from W A k) by (intros A k H1 H2; apply DJ; lia).
    split; [| split].
    - exists c'.
      refine (minvc_close_armA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' st st m m'
                W [] c c' LA LBL errv MO (actx_okA_site F AOK) MU WM WA SI MI' ST' _ eq_refl _ _ V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN).
      + eapply stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; unfold V_A, A_V_OFF in *; lia.
      + unfold stk_shz0 in *. eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia.
      + eapply scratch_okA_munchD; [exact SCR| exact ET| exact MU| apply DJI; unfold V_A, A_V_OFF in *; lia..|].
        intros b Hb. assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) b HbL) as VB.
        pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (_ & _ & BR).
        apply DJ; lia.
    - destruct SPR as ((X & hv & sn & sw & h2 & SPR0) & AK). split.
      + exists X, hv, sn, sw, h2.
        eapply sprivA_munchVS; [exact SPR0| exact MU| exact WM| exact HW1| | | | | | exact ESP| |];
          unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia.
      + eapply (afkA_munchVSS F m m' W LOW AK MU WM (win_vs1_vss1 F LOW W HW1));
          unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia.
    - eapply presFA_weaken; [exact (presF_armA AI F RNG st LA LBL m m' _ _ HP (actx_okA_site F AOK) MU WM WA SI)|].
      intros a Ha. unfold winFA. right. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Ha.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
  Qed.
End Close.
