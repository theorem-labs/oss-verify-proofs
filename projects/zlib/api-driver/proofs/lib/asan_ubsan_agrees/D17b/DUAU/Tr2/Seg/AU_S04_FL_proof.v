(*                         (api r2          ASAN+UBSAN, pin                     , lps         ;                 ): PROOF of the
   fixed statement                     (D17b/DUAU/Tr2/Seg/AU_S04_FL.AU_S04_FL_stmt = ASpFrags.frag_FL_stmtA), r2 ASan+UBSan.
   No 11-15 text proves this statement: the 11-15 Both FL route (A_fr_FLW / A_tr_FLW) is the out-of-line dsl_step design, and
   r2 inlines the arm (                      , "NO AU TWIN"). The proof follows the shape of the 11-15 ASan FL proof,        
   D17b/DUA/Sp/A_fr_FL.v (frag_FL_proofA; my r2 ASan port src/a/seg/A_S04_FL_proof.v), over the AU vocabulary.
   Section hypotheses (the 11-15 A_fr_FL.v line they stand for):
     LR_FRAME (A_fr_FL.v:140) and LR_VM (:146): librep's frame laws (premise form;            's AsanLawsA_r2 header);
     LAWS : Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (                  ; R3 /     /     one home) for GS_FRAME (:148),
       ACI_FILE (:153), ACI_BUF (:155): its fields al_gs_frame / al_aci_file / al_aci_buf are those three, word for word;
     EKP (:159): ASpFrags.ekit_presA;
     ARMS (:162) carried as the 28 arm statements A00 .. A27 : ArmStmtA.arm_stmtAxB .. librep hp .. k over FL's own Section
       librep / hp (                                    , RA-1 edition 2, fixes AU_Akk_stmt at LibRepA.librepA / hpA, and
       FL is a spine fragment with librep / hp free; at the composition's instance each is AU_Akk_stmt); [ARMS] below
       is derived from them.
   The route: the dispatch walk AU_S04_FL_walk.tr_DAU (target_run+0x67c .. +0x6d0: steps++ through the slot 448(s1), s6 =
   raw mod 28, s4 := the slot 456(s1) = V + 192), ASpClose.frag_closeA at d1 = steps + 1, ASpKitF.sprivA_openA (the arm's
   pslotsA / pscratchA), the arm, ASpKitF.sprivA_closeA with spctx_closeA_side (sprivA back at the join). Local helpers:
   rw_cells_skipU / takeU (A_tr_T0's rw_cells_skipT / takeT over the AU image), slot448U (the two slot words of run 4),
   trrec_ofU (11-15 A_fr_FL.trrec_ofA over AU sprivA's saves), implMDA_modify_bindU (A_tr_closeA.implMDA_modify_bindA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitF A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState DslMonad BudDef DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S04_FL AU_S04_FL_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).

Section KitFL.
  Context {rc : runConstT}.

  (** cell-list plumbing over the AU image (A_tr_T0's rw_cells_skipT / takeT) *)
  Lemma rw_cells_skipU : forall m A cs k, rw_cells psegs m A cs ->
    rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) (skipn k cs).
  Proof.
    intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply (proj1 (rw_cells_app psegs m A _ _)) in H. destruct H as [_ H]. exact H.
  Qed.
  Lemma rw_cells_takeU : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m A (firstn k cs).
  Proof.
    intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply (proj1 (rw_cells_app psegs m A _ _)) in H. destruct H as [H _]. exact H.
  Qed.

  (** the two slot words the dispatch reads: s1 + 448 = V + 80 (ta_vp80) and s1 + 456 = V + 192 (ta_vh), words 10 and 11
      of slot run 4 (s1 + 368) *)
  Lemma slot448U : forall F s m, slots_ctxA F s -> slots_cellsA F s m ->
    rw_cells psegs m (ac_s1 F + 448) [C8 (Z_to_bv 64 (V_A F + 80))]
    /\ rw_cells psegs m (ac_s1 F + 456) [C8 (Z_to_bv 64 (V_A F + 192))].
  Proof.
    intros F s m CTX (_ & _ & _ & R4).
    assert (VP : ta_vp80 s = V_A F + 80 /\ ta_vh s = V_A F + 192).
    { unfold slots_ctxA in CTX. cbv zeta in CTX. decompose [and] CTX. split; assumption. }
    destruct VP as [E1 E2].
    unfold A_SLOT_RUN4, wcells, slotsA_run4 in R4.
    pose proof (rw_cells_takeU _ _ _ 1 (rw_cells_skipU _ _ _ 10 R4)) as H1.
    pose proof (rw_cells_takeU _ _ _ 1 (rw_cells_skipU _ _ _ 11 R4)) as H2.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1, H2.
    rewrite E1 in H1. rewrite E2 in H2.
    match type of H1 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 448) in H1 by lia end.
    match type of H2 with rw_cells _ _ ?A _ => replace A with (ac_s1 F + 456) in H2 by lia end.
    split; [exact H1| exact H2].
  Qed.

  (** target_run's frame record as an inlined arm's heap call walks it (11-15 A_fr_FL.trrec_ofA, over AU sprivA's saves;
      AU trrec_okA walks from the arm's sp with the depth 25) *)
  Lemma trrec_ofU : forall F K SPE s sv m, ASpFrags.spctx_okA F K SPE -> sprivA F SPE s sv m -> unw_okA F SPE sv ->
    bv_unsigned (sv1 sv) = A_MAIN_TR_RA ->
    trrec_okA (ac_L F) m (ac_sp F) (bv_unsigned (Z_to_bv 64 SPE)).
  Proof.
    intros F K SPE s sv m HC SPR UW RAM.
    pose proof HC as (AOK & FK5 & ES1 & ESP & S16 & SLO & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in SLO; lia).
    pose proof (tr_s1_cases SPE SPA S16) as (TS & _). rewrite <- ESP in TS.
    pose proof UW as (U1 & U2 & U3 & CS & _).
    destruct SPR as (_ & _ & _ & _ & SV & _).
    unfold A_TR_SAVES in SV.
    pose proof (rw_cells_takeU _ _ _ 1 (rw_cells_skipU _ _ _ 11 SV)) as S8.
    pose proof (rw_cells_skipU _ _ _ 12 SV) as S1.
    unfold sv_cells, saves_cells in S8, S1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S8, S1.
    match type of S8 with rw_cells _ _ ?A _ => replace A with (SPE - 16) in S8 by lia end.
    match type of S1 with rw_cells _ _ ?A _ => replace A with (SPE - 8) in S1 by lia end.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at in S8.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at in S1.
    cbn [cells_bytes cbytes] in S8, S1. rewrite app_nil_r in S8, S1.
    pose proof (bv_unsigned_in_range 64 (sv8 sv)) as R8. pose proof (bv_unsigned_in_range 64 (sv1 sv)) as R1.
    unfold bv_modulus in R8, R1. cbn in R8, R1.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit SPE) by (unfold ARM_STACK_A in ALS; lia).
    unfold trrec_okA.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      Z.div_mod_to_equations. lia. }
    split; [lia|]. split; [lia|].
    assert (CH : forall pc, bv_unsigned (sv1 sv) <> pc ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F))
                pc (ac_sp F) SPE 25
                (if SPE + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) then [A_MAIN_TR_RA] else [])).
    2: { split; apply CH; [exact U2| exact U3]. }
    intros pc NEpc.
    destruct (Z.ltb_spec (SPE + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F))) as [LT|GE].
    - replace [A_MAIN_TR_RA]
        with ((if bv_unsigned (sv1 sv) =? pc then []
               else [bv_unsigned (sv1 sv)]) ++ []) by (rewrite (proj2 (Z.eqb_neq _ _) NEpc), RAM; reflexivity).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_step _ _ _ _ _ _ (bv_unsigned (sv8 sv)) (bv_unsigned (sv1 sv)) []).
      + lia.
      + lia.
      + Z.div_mod_to_equations. lia.
      + lia.
      + rewrite Z_to_bv_bv_unsigned. exact S8.
      + rewrite Z_to_bv_bv_unsigned. exact S1.
      + lia.
      + lia.
      + apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop. unfold atr_cstop in CS.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit SPE) in CS by (unfold ARM_STACK_A in ALS; lia).
        intros (X1 & X2 & X3 & _). apply CS. lia.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop. lia.
  Qed.

  (** the steps++ modify in front of the dispatch (A_tr_closeA.implMDA_modify_bindA over the AU ImplAKit) *)
  Lemma implMDA_modify_bindU : forall {B} RNG (f : DS -> DS)
      (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj B) (d : DS) s Q ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (k tt (f d)) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
End KitFL.

Section FrFL.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** 11-15 A_fr_FL.v:140 *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  (** 11-15 A_fr_FL.v:146 *)
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d ->
    librep m d' ps LA LBL.
  (** 11-15 A_fr_FL.v:148 (GS_FRAME), :153 (ACI_FILE), :155 (ACI_BUF): the ASan layer's laws, ONE hypothesis (                  ) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Variable exit_kitA : mem -> Prop.
  (** 11-15 A_fr_FL.v:159 *)
  Hypothesis EKP : ASpFrags.ekit_presA AI glob_shzA exit_kitA.
  (** 11-15 A_fr_FL.v:162 (ARMS), carried as the 28 arm statements ArmStmtA.arm_stmtAxB k over FL's own librep / hp
      (                  , RA-1 edition 2:                  states AU_Akk_stmt at the instance LibRepA.librepA / hpA;
      the composition instantiates FL there, where each hypothesis is literally AU_Akk_stmt) *)
  Hypothesis A00 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 0%N.
  Hypothesis A01 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 1%N.
  Hypothesis A02 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 2%N.
  Hypothesis A03 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 3%N.
  Hypothesis A04 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 4%N.
  Hypothesis A05 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 5%N.
  Hypothesis A06 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 6%N.
  Hypothesis A07 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 7%N.
  Hypothesis A08 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 8%N.
  Hypothesis A09 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 9%N.
  Hypothesis A10 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 10%N.
  Hypothesis A11 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 11%N.
  Hypothesis A12 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 12%N.
  Hypothesis A13 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 13%N.
  Hypothesis A14 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 14%N.
  Hypothesis A15 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 15%N.
  Hypothesis A16 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 16%N.
  Hypothesis A17 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 17%N.
  Hypothesis A18 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 18%N.
  Hypothesis A19 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 19%N.
  Hypothesis A20 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 20%N.
  Hypothesis A21 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 21%N.
  Hypothesis A22 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 22%N.
  Hypothesis A23 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 23%N.
  Hypothesis A24 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 24%N.
  Hypothesis A25 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 25%N.
  Hypothesis A26 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 26%N.
  Hypothesis A27 : arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA 27%N.
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the 11-15 ARMS hypothesis, from the 28 statements: one sentence per arm (   ) *)
  Lemma ARMS : forall k, (k < 28)%N ->
    arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k.
  Proof.
    intros k Hk.
    assert (CASES : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N \/ k = 9%N
                    \/ k = 10%N \/ k = 11%N \/ k = 12%N \/ k = 13%N \/ k = 14%N \/ k = 15%N \/ k = 16%N \/ k = 17%N \/ k = 18%N
                    \/ k = 19%N \/ k = 20%N \/ k = 21%N \/ k = 22%N \/ k = 23%N \/ k = 24%N \/ k = 25%N \/ k = 26%N \/ k = 27%N) by lia.
    destruct CASES as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]]]]]]]]]]]]]]]]]];
      subst k.
    - exact A00. - exact A01. - exact A02. - exact A03. - exact A04. - exact A05. - exact A06.
    - exact A07. - exact A08. - exact A09. - exact A10. - exact A11. - exact A12. - exact A13.
    - exact A14. - exact A15. - exact A16. - exact A17. - exact A18. - exact A19. - exact A20.
    - exact A21. - exact A22. - exact A23. - exact A24. - exact A25. - exact A26. - exact A27.
  Qed.

  Lemma dtD_ops_28 : dtD_ops TGT = 28%N.
  Proof. reflexivity. Qed.

  Theorem frag_FL_proofAU : AU_S04_FL.AU_S04_FL_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Proof.
    unfold AU_S04_FL.AU_S04_FL_stmt, ASpFrags.frag_FL_stmtA.
    intros F K SPE RNG d st m s sv raw x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLI DC RB RNE NB BS BOK BLE BSK DI AR RVF FC EK SM2 UW RAM BUD.
    (* LAWS' fields 3-5 (al_gs_frame, al_aci_file, al_aci_buf); the later fields are not used *)
    pose proof LAWS as LW. destruct LW as [_ _ GSF AFI ABU].
    (* the dispatch's two slot words, from the spine-private slot cells *)
    destruct (slot448U F s m (proj1 SLI) (proj1 SPR)) as (W448 & W456).
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    rewrite <- ESP in TS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E12 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_step_max _ WF) as WSM.
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { clear - SP0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
      Z.div_mod_to_equations. lia. }
    rewrite dtD_ops_28. cbv zeta.
    set (d1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_steps d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d + 1)) in *.
    apply implMDA_modify_bindU. cbv beta.
    fold d1.
    (* the dispatch block: steps++, op := raw % 28, s4 := V + 192, the table jump (AU_S04_FL_walk.tr_DAU) *)
    apply A_zallocA.implMDA_prefix.
    pose proof (wf_steps _ WFC) as WST. unfold zu64 in WST.
    apply (AU_S04_FL_walk.tr_DAU RNG _ F SPE raw c m FR fc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    - exact VIM.
    - exact V.
    - exact WST.
    - rewrite E12. clear - BS WB WSM. lia.
    - exact MEMI.
    - exact W448.
    - exact W456.
    - right. clear - VF ALS ES1. unfold A_V_SIZE, ARM_STACK_A in *. lia.
    - exact FP6.
    - eapply ExecF.rng_sub; [exact FP1| |]; clear - ALS ES1 TS TOPB; unfold ARM_STACK_A in ALS; lia.
    - exact FP3.
    - exact RB.
    - intros k m1 y10 y11 y12 y13 HK0 EK0 V1 MU1 WM1 MI1. subst k. apply ExecF.evtF_done.
      (* MemInvA at d1 (steps + 1), the spine-private cells, presFA *)
      assert (C1 : MemInvA librep hp AI glob_shzA F RNG d1 st m1 /\ sprivA F SPE s sv m1 /\ presFA AI F (winFA F SPE) m m1).
      { eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GSF AFI ABU F K SPE RNG d d1 st m m1 s sv
                  c (AU_S04_FL_walk.inc_stepsA c) LA LBL errv _ (ac_lo F + 4096) SP MO SPR MU1 WM1 MI1);
          [eapply stk_munchA; [| exact MU1| exact WM1| cbn; split; [lia| exact I]];
             destruct STK as (S0 & S1 & S2); split; [exact S0|]; split; [lia|]; intros a Ha; apply S2; unfold ARM_STACK_A in *; lia
          | constructor; [left; cbn; unfold A_V_SIZE; lia| constructor]
          | lia| unfold ARM_STACK_A in ALS; lia| exact V1
          | unfold AU_S04_FL_walk.inc_stepsA, d1; vm_rel_fromA REL
          | unfold d1; destruct WF; constructor; dvcbnA; try assumption; lia| reflexivity..]. }
      destruct C1 as (MI1' & SPR1 & PR1).
      assert (EK1 : exit_kitA m1).
      { eapply ASpFrags.ekit_MemInvA; [exact EKP| exact PR1| exact MI1'| exact EK]. }
      (* the arm's slots and scratch, opened from the spine-private cells (ASpKitF) *)
      destruct (ASpKitF.sprivA_openA F K SPE s sv m1 SPR1 SLI) as (PSL1 & PSC1).
      (* the arm, entered at its op-table target *)
      assert (HK : (Z.to_N raw mod 28 < 28)%N) by (apply N.mod_lt; discriminate).
      assert (EOP : Z.of_N (Z.to_N raw mod 28) = raw mod 28) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      assert (EKN : Z.to_N (raw mod 28) = (Z.to_N raw mod 28)%N).
      { apply N2Z.inj. rewrite EOP. apply Z2N.id. pose proof (Z.mod_pos_bound raw 28 ltac:(lia)). lia. }
      rewrite EKN.
      assert (S536 : ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F))
        by (clear - ES1 TS TOPB; lia).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (ARMS (Z.to_N raw mod 28)%N HK F RNG d1 st
                  x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) y10 y11 y12 y13 x14 x15 x16 x17
                  x18 x19 (Z_to_bv 64 (V_A F + 192)) (Z_to_bv 64 (raw mod 28)) x25 x28 x29 x30 x31 FR fc m1).
        all: try (first [exact AOK| exact ES1| exact S536| exact FP| exact MI1'| exact PSL1| exact PSC1| exact DI| exact AR
                        | exact RVF| exact BOK| exact BLE| exact BSK| exact NB| exact FC| exact EK1| exact SM2| exact BUD
                        | exact (trrec_ofU F K SPE s sv m1 SP SPR1 UW RAM)| reflexivity]).
        rewrite EOP. reflexivity. }
      (* at the join: the arm's post is the fragment's *)
      intros [u d'] s' RNG' ms' (FPL & AP & BPO). cbn [snd] in BPO |- *.
      unfold arm_postA in AP.
      destruct AP as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s6' & s9'
                      & t3' & t4' & t5' & t6' & FR' & fc' & m' & EMS & FC' & MI' & PSL' & PSC' & PRV & FLR).
      split; [exact FPL|].
      exists ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', s2', s3', s4', s6', s9', t3', t4', t5', t6', FR', fc', m'.
      split; [exact EMS|]. split; [exact FC'|]. split; [exact MI'|]. split; [| split; [| split]].
      + (* the spine-private cells back at the join (ASpKitF) *)
        destruct (ASpKitF.spctx_closeA_side F K SPE SP) as (IN5 & FRm & FR0 & FRS & S1E & SPm & SPB & SP47).
        exact (ASpKitF.sprivA_closeA AI F SPE s sv m1 m' SPR1 PSC' PRV IN5 FRm FR0 FRS S1E SPm SPB SP47).
      + eapply presFA_trans; [exact PR1|]. eapply presFA_weaken; [exact PRV|].
        intros a Ha. unfold winFA.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048.
        unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_SCR1, A_SCR2, A_SCR3, A_SCR4, A_TR_LOCALS in Ha.
        clear - Ha ES1 TS. lia.
      + rewrite EOP in FLR. exact FLR.
      + exact BPO.
  Qed.
End FrFL.
