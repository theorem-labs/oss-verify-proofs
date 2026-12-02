(*                      (claim AU_A23;         R1, R3,    ,    ,     ,     ): the PROOF of                  (ASan+UBSan arm 23,
   OP_INF_COPY; AU_A23_stmt = ArmStmtA.arm_stmtAxB 23, RA-1 EDITION 2           at the AU instance LibRepA.librepA .. /
   LibRepA.hpA) on the r2 ASAN+UBSAN pin (            82286177), symbol plus offset. Premise list APPROVED by            
   (      ; zalloc's own premises in its standing form       ). Route:          's AU_A21_proof over the AU vocabulary, the core
   icopy_AU23 (arm_stmtA 23) directly AT the instance (the icopy site is stated over the four representations), then
   ArmBudA.arm_stmtAxB_of0 with BK23 / BKK23 (   ). Machine pieces: Pf/AU_A23_walkF (        ); pure facts: Pf/AU_A23_lib;
   frame lemmas: the placed                / AU_A21_lib (Required, not restated). The hn word s1 + A_SCR4 (target_run's
   real frame, above sp): the walk's store by Sp/A_hnslotA.minvo_hnA / presFA_hnA, the scratch run SCR4 rebuilt after
   want_inf by pscratchA_hnA below (hn's shadow byte from want_inf_siteA_r2_stmt3's r3 conjunct).
   EDITION 2 (                  ;              a round candidate over the      stage) = ed.1          with ONE item added at
   the one icopy call: icopy_call_site_r2 ed.2 (e75755cf) takes PenvA.penvA RNG2 m2 after the grant (zinl_grantA). PEN2g
   derives it in the granted branch as the refused branch does (A_ksiteA.penvA_m_zkeepA over the grant's zpresA, AHEAPa at
   m1 and m2; MI.penvA_rng_mono over FPLE2). Built with dcopy_call_site_r2 ed.3 (45a10f39). Nothing else changed.
   EDITION 3 (            route S via                      ;          's finding) = ed.2          with the icopy site at its
   NEW sibling Sites/icopy_call_site_r2R (70df2af1: ed.2 + aresv_ok (ac_L F) RESV after actx_siteA F -> fpA F RNG): the
   Require and `Module IC` name the R module, so hypothesis icopy_call_site_r2's type is the R statement, and the icopy
   call passes the arm's own reservation premise RESVOK (one bullet). The row's conclusion and every other premise are
   unchanged; no new hypothesis. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step FP InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKit ASpKitE0 ArmKit25A A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslZlibDA DslPrimD ZArmsGen ZArmsD ZHooksD BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS A_ksiteA AFpZoneA ShadowKitA A_hnslotA A_hputLS A_zallocA A_sitesA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_inf_siteA_r2 zalloc_siteA_r2 dcopy_call_site_r2 icopy_call_site_r2R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 acct_post_r2 acct_tailK_r2 AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.   (* tail_sepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.   (* RA-1 ed.2: the AU instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A23.   (* the row statement, ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A23_walkF AU_A23_lib AU_A21_lib AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation SDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA.
#[local] Abbreviation SIA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.
#[local] Abbreviation TRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA.
#[local] Abbreviation TFA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA SDA SIA TRA TFA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Module W23 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A23_walkF.
Module L23 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A23_lib.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module LP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module HL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.
Module MI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module WI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.
Module IC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.icopy_call_site_r2R.   (* ed.3: the R site *)
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.

Lemma AU23_ENTRY_arm : W23.P_AU23_ENTRY = A_ARM_ENTRY 23.
Proof. vm_compute. reflexivity. Qed.

(** ---- the frame facts across a step whose window also takes the hn word s1 + A_SCR4 (want_inf's post window, and the
   walk's own store before it).     copies of the placed                pslotsA_presFA / pscratchA_presFA (         ),
   with the window premise narrowed: the slot runs end at s1 + 480; the scratch run SCR4 [s1 + 504, s1 + 536) is rebuilt
   from the hn word's cell and shadow at the new memory and the other 24 bytes (and their shadow), which the step keeps ---- *)
Section HnFrameA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac slot_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *; lia.

  Lemma pslotsA_presFA480 : forall F (W : Z -> Prop) m m', ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 TOP NW P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply LF.rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply LF.rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha. apply LF.aclient_stk; [slot_lia| apply NW; slot_lia].
  Qed.

  #[local] Ltac scr_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  Lemma pscratchA_hnA : forall F (W : Z -> Prop) m m' w, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 ->
       ~ (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 <= a
          < ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) -> ~ W a) ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pscratchA F m ->
    rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [C8 w] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 8 ->
    pscratchA F m'.
  Proof.
    intros F W m m' w AOK S1 TOP NWs NWf P (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) HC HZ HW.
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    (* SCR4's shadow at m': the hn word's 8 (given) and the other 24 (kept) *)
    assert (Z4b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z4]; scr_lia).
    assert (W4b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact W4]; scr_lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in Z1, W1, Z2, W2, Z3, W3, Z4b, W4b.
    assert (Z4c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro.
      eapply LF.bytes_at_presFA; [exact P| |exact Z4b]; intros a Ha; rewrite repeat_length in Ha.
      apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24 a);
        [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]. }
    assert (W4c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      eapply LF.wr_at_presFA; [exact P| |exact W4b]; intros a Ha.
      apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24 a);
        [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]. }
    split; [destruct P1 as (j & P1); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P2 as (j & P2); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P3 as (j & P3); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split.
    { (* SCR4's cells: the hn word (given at m') and the other 24 bytes (kept) *)
      destruct P4 as (j & P4).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                    [] 32 j [] [8; 24]%nat P4 ltac:(reflexivity)) as SP.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells app] in SP.
      lazymatch type of SP with rw_cells _ _ _ (CB 8 ?a :: CB 24 ?b :: _) => set (j1 := a) in SP; set (j2 := b) in SP end.
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ [CB 8 j1] [CB 24 j2])) in SP.
      destruct SP as (_ & SP2).
      assert (K2 : rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + Z.of_nat (cells_size [CB 8 j1])) [CB 24 j2]).
      { eapply LF.rw_cells_presFA; [exact P| |exact SP2]. intros a Ha. change (Z.of_nat (cells_size [CB 8 j1])) with 8 in Ha.
        change (Z.of_nat (cells_size [CB 24 j2])) with 24 in Ha.
        apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]. }
      assert (X : rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) ([] ++ [C8 w; CB 24 j2] ++ [])).
      { cbn [app]. apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ [C8 w] [CB 24 j2])).
        split; [exact HC| exact K2]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m' _ [] _ [] X) as Y.
      cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    split.
    { destruct P5 as (j & P5); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P5]; intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; scr_lia]. }
    split.
    { eapply LF.rw_cells_presFA; [exact P| |exact P6]; intros a Ha.
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 56 in Ha.
      apply (LF.aclient_shadow_fk AI F W _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        try scr_lia.
      - intros x Hx. apply NWf. lia.
      - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. lia. }
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro; eapply LF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw; eapply LF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro; eapply LF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw; eapply LF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro; eapply LF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw; eapply LF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split.
    { replace 32 with (8 + 24) by reflexivity.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app; [scr_lia| lia| lia| scr_lia| scr_lia| scr_lia| exact HZ| exact Z4c]. }
    replace 32 with (8 + 24) by reflexivity.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_app; [scr_lia| lia| lia| scr_lia| scr_lia| scr_lia| exact HW| exact W4c].
  Qed.
End HnFrameA.

(** a machine walk that ends at a memory with some facts (the walk STORES: au23_s0's hn := 0), in front of a model
    action; Pf/AU_A21_libF.implMDA_evtF with the post "some m' with R m', at msf m'" *)
Lemma implMDA_walkM : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s
    (Q : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop)
    (ms : machine_state) (R : mem -> Prop) (msf : mem -> machine_state),
  (forall P : machine_state -> Prop, (forall m', R m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG P (msf m')) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG P ms) ->
  (forall m', R m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q (msf m')) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms R msf W K.
  apply (LF.implMDA_evtF RNG c s Q (fun ms' => exists m', ms' = msf m' /\ R m') ms).
  - apply W. intros m' Rm'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. exists m'. split; [reflexivity| exact Rm'].
  - intros ms' (m' & -> & Rm'). exact (K m' Rm').
Qed.

(** hn's shadow (zero and writable) across the walk's 8-byte store at hn: the shadow lies below HIGHMEM_LO <= hn *)
Lemma hn_shadow_munchA : forall (m m' : mem) hn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= hn -> hn + 8 <= 2^47 ->
  munch [(hn, hn + 8)] m m' -> wmono psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m hn 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m hn 8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m' hn 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m' hn 8.
Proof.
  intros m m' hn HL H47 MU WM HZ HW. split.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact HZ| exact MU|].
    intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [| exact I]. intros X.
    assert (Hi' : Z.of_nat i < Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz hn 8)) by lia.
    clear Hi. rename Hi' into Hi.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val in Hi
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in HL; lia).
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
    Z.div_mod_to_equations. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wr_at_transport; [exact HW| exact WM].
Qed.

(** an 8-aligned hn's zero writable shadow (ONE byte) rides through a step that keeps that byte and its writability
    (want_inf_siteA_r2_stmt3's r3 conjunct) *)
Lemma hn_shadow_keep1A : forall (m m' : mem) hn, 0 <= hn -> hn mod 8 = 0 -> hn + 8 <= 2^47 ->
  m' (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn))
    = m (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn)) ->
  (wview psegs m (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn)) <> None ->
   wview psegs m' (Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn)) <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m hn 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m hn 8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m' hn 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m' hn 8.
Proof.
  intros m m' hn H0 H8 H47 E WV HZ HW.
  assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz hn 8) = 1).
  { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia. Z.div_mod_to_equations. lia. }
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
  split.
  - destruct HZ as (Z0 & Z1 & Z2). split; [exact Z0|]. split; [exact Z1|].
    intros i Hi. rewrite repeat_length in Hi. assert (I0 : i = 0%nat) by lia. subst i.
    rewrite <- (Z2 0%nat ltac:(rewrite repeat_length; lia)). unfold mrd.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn + Z.of_nat 0)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn) by lia.
    rewrite E. reflexivity.
  - destruct HW as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. assert (I0 : i = 0) by lia. subst i.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn + 0)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn) by lia.
    apply WV. specialize (W2 0 ltac:(lia)).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn + 0)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn) in W2 by lia. exact W2.
Qed.

(** the arm's frame chain over the placed                 (         ): A_ksiteS.mfA is the same record field for field;
    the grant and dsl_hput's D-state shapes as 0-graded frames (    copies of          's AU_A14_proof mf_zgrant14A
    l.719 / mf0_hput14 l.773); an empty caller frame (AU_A14_proof rw_cells_nil14 l.783) *)
Lemma mf_of_mfA : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d'.
Proof. intros k d d' H. destruct H. constructor; assumption. Qed.

Lemma mf_zgrantA : forall (d : DS) p t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma mf0_hputA : forall (dA dk : DS) slot X,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.kill_frame
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr slot (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA dA))) dk ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc dA <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe dA ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 dA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_mf _ _
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma rw_cells_nilA : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A H. split; [split; [cbn; first [exact I| constructor| tauto] | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; exact H]|].
  split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** an 8-byte block cell as its word (    copy of          's AU_A14_proof rw_cells_CB8_C8_14 l.790) *)
Lemma rw_cells_CB8_C8A : forall (m : mem) A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.

Section ArmAU23.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the arm-family equation, at the ASan allocator and stdout (as AU_A16's Z16) *)
  Hypothesis Z23 : zstepD 23%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_inf_copy
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  (** the five law premises of the accounting tail (acct_post_r2; the AU_A21 form) *)
  Hypothesis LRF : AP.lr_frame_lawA LIBA.
  Hypothesis LRV : AP.lr_vm_lawA LIBA.
  Hypothesis GSF : AP.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : AP.aci_file_factA AI.
  Hypothesis ACIB : AP.aci_buf_factA AI.
  (** zalloc_siteA_r2's other premises (                    LAWS + four separate) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b ->
    LIBA m b ps LA LBL -> LIBA m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  (** the callee sites *)
  Hypothesis want_inf_siteA_r2 : WI.want_inf_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis zalloc_siteA_r2 : ZS.zalloc_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis icopy_call_site_r2 : IC.icopy_call_site_r2_stmt RESV SDA SIA TRA TFA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : NS.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NSITE_P : forall o pv n nb, NS.note_siteA_r2_stmt (HL.librepPendA SDA SIA TRA TFA o pv n nb) HPA AI glob_shzA.
  Hypothesis HPUT : HL.hput_siteLA_stmt SDA SIA TRA TFA HPA AI glob_shzA
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_def (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_inf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).
  Hypothesis acct_post_clamp_r2A : AP.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.

  Theorem icopy_AU23 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA HPA AI glob_shzA 23%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP S1TOP FP [c MIc] PSL PSC DI ROOM RESVOK NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (MI.MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MIc) as (LA & LBL & errv & MO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    (* ==== the accounting after the op: accountD = modify account_funA ==== *)
    eapply (IK.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA LIBA HPA AI glob_shzA F 23 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 23) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply IK.implMDA_ret. exact H. }
    (* ==== the op: dtD_step 23 = zstepD 23 = op_inf_copy ==== *)
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 23%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 23%N d) with (zstepD 23%N d) end.
    rewrite Z23. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_inf_copy.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF23 & ATR).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    destruct ROOM as (RM & PROG0).
    unfold arm_regsA. rewrite <- AU23_ENTRY_arm.
    (* ==== the hn word s1 + 504 (pscratchA's SCR4 run): its cell, rng and shadow at the entry ==== *)
    pose proof PSC as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                  [] 32 j4 [] [8; 24]%nat P4 ltac:(reflexivity)) as SP4.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells app] in SP4.
    lazymatch type of SP4 with rw_cells _ _ _ (CB 8 ?a :: CB 24 ?b :: _) => set (j41 := a) in SP4; set (j42 := b) in SP4 end.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ [CB 8 j41] [CB 24 j42])) in SP4.
    destruct SP4 as (HC0 & _). apply rw_cells_CB8_C8A in HC0.
    assert (HZ0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z4];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4, ARM_STACK_A in *; lia).
    assert (HW0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact W4];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4, ARM_STACK_A in *; lia).
    assert (RG0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 504) 8).
    { destruct FP as (FP1 & _). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP1| |];
        unfold ARM_STACK_A in *; lia. }
    assert (HIL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= ac_s1 F + 504)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, ARM_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN in *; lia).
    assert (IMG0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= ac_s1 F)
      by (unfold ARM_STACK_A in *; lia).
    (* ==== +0x2184: hn := 0 ; want_inf(V, &hn) ==== *)
    eapply implMDA_walkM.
    { intros P KP.
      eapply (W23.au23_s0 P RNG (ac_s1 F) (V_A F) _ m FR fc); [exact IMG0| lia| exact MI| exact HC0| exact RG0|].
      intros m' C' MU' WM' MI'. exact (KP m' (conj C' (conj MU' (conj WM' MI')))). }
    intros m1' (C1 & MU1 & WM1 & MI1). cbv beta.
    assert (MU1h : munch [(ac_s1 F + 504, ac_s1 F + 504 + 8)] m m1')
      by (replace (ac_s1 F + 504 + 8) with (ac_s1 F + 512) by lia; exact MU1).
    clear MU1. rename MU1h into MU1.
    (* the invariant and hn's shadow across the store *)
    assert (MO1 : MI.MemInvAo LIBA HPA AI glob_shzA F RNG d s m1' c LA LBL errv)
      by (eapply (HS.minvo_hnA LIBA HPA AI glob_shzA LRF GSF F RNG d s m m1' c LA LBL errv (ac_s1 F + 504));
          [exact AOKs| exact MO| exact MU1| exact WM1| exact MI1| lia| lia]).
    destruct (hn_shadow_munchA m m1' (ac_s1 F + 504) HIL ltac:(lia) MU1 WM1 HZ0 HW0) as (HZ1 & HW1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ01 & SW1 & _).
    eapply IK.implMDA_bind.
    { match goal with |- context [@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.want_inf ?A1 ?A2 ?A3 ?A4 ?A5 ?A6 d] =>
        change (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.want_inf A1 A2 A3 A4 A5 A6 d) with (WI.want_infA RESV d) end.
      eapply (want_inf_siteA_r2 F RNG d s m1' c LA LBL errv (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)).
      - exact AOKs.
      - exact FP.
      - exact MO1.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| left; reflexivity].
      - exact PROG0.
      - exact RM.
      - exact RESVOK.
      - exact S1SP.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ01]; unfold ARM_STACK_A, WI.WI_STACK_A, KILL_STACK_A in *; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SW1]; unfold ARM_STACK_A, WI.WI_STACK_A, KILL_STACK_A in *; lia.
      - right. split; [reflexivity|]. split; [eexists; exact C1|]. split; [exact HZ1|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4. split; lia.
      - unfold W23.P_AU23_RET_WI. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] s1 RNG1 ms1 [FPK1 PO1].
    unfold WI.wiA_postA3 in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m1 & c1 & pv
                     & -> & FRM1 & MC1 & PR1 & DI1 & MF1 & BW1 & HNC1 & HSH1 & WRES).
    cbn [fst snd].
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W23.P_AU23_RET_WI)
      by (unfold W23.P_AU23_RET_WI; cbn; lia).
    (* ---- the frame facts at m1 (want_inf's window is V and the hn word) ---- *)
    assert (HN0 : ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 <> 0)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia).
    assert (PR01 : presFA AI F (fun a => winVA F a
                                 \/ (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 <> 0
                                     /\ ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 <= a
                                        < ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8)) m m1).
    { eapply LF.presFA_trans; [| exact PR1].
      exact (HS.presFA_hnA AI F RNG s LA LBL m m m1' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
               AOKs HP MU1 WM1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia)
               ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia)). }
    assert (T47 : ac_s1 F + 536 <= 2^47) by lia.
    assert (PSL1 : pslotsA F m1).
    { eapply (pslotsA_presFA480 AI F _ m m1); [exact S1SP| exact T47| | exact PR01| exact PSL].
      intros a Ha [X|(_ & X)]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in X; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in X. lia. }
    destruct (HNC1 HN0) as (w1 & HC1 & HW1v).
    destruct (HSH1 HN0) as (SHE1 & SHW1).
    destruct (hn_shadow_keep1A m1' m1 (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia)
                ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; rewrite S1SP; clear - A32; Z.div_mod_to_equations; lia)
                ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia)
                SHE1 SHW1 HZ1 HW1) as (HZ1m & HW1m).
    assert (PSC1 : pscratchA F m1).
    { eapply (pscratchA_hnA AI F _ m m1 w1); [exact AOK| exact S1SP| exact T47| | | exact PR01| exact PSC| exact HC1| exact HZ1m| exact HW1m].
      - intros a Ha NH [X|(_ & X)]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in X; lia| exact (NH X)].
      - intros a Ha [X|(_ & X)]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in X; lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in X. lia. }
    assert (PRA1 : presFA AI F (winArmA F) m m1).
    { eapply (LF.presFA_widen AI F); [| exact PR01]. intros x [X|(_ & X)]; [left; exact X|].
      unfold winArmA. right; right; right; right; left. lia. }
    destruct w as [[[[slot hnv] z] ist]|].
    - (* ===== a stream: zalloc, inflateCopy, the note, hput ===== *)
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      cbv beta iota in HW1v. subst w1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG1 RNG1 d1 s1 m1 c1
                    AOKs MC1 FPK1 FP) as FP1.
      destruct (proj1 (MI.MemInvAc_iff LIBA HPA AI glob_shzA F RNG1 d1 s1 m1 c1) MC1) as (LA1 & LBL1 & errv1 & MO1z).
      pose proof MO1z as (_ & _ & _ & _ & _ & HP1 & _ & _ & _ & _ & _ & IB11 & IB12 & IB13 & _ & _ & _ & STK1 & _ & _ & SZ1 & SW1z & _).
      (* ---- +0x2194 li s4,2 ; bnez a0 ; s3 := the source ; dsl_zalloc(V, 112) ---- *)
      eapply LF.implMDA_walk.
      { intros P HPw. eapply (W23.au23_s1 P RNG1 (V_A F) pv m1 FR1 fc1); [lia| intros PZ; exfalso; lia| intros _; exact HPw]. }
      eapply IK.implMDA_bind.
      { eapply (zalloc_siteA_r2 MSETF LRF LR_ARENA GSF
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS)
                  ACI_GOTSTD ACI_STDC
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                  ACIF ACIB F RNG1 d1 s1 m1 c1 LA1 LBL1 errv1 (ac_sp F) 112 FR1 fc1).
        - exact AOKs.
        - exact FP1.
        - exact MO1z.
        - exact RESVOK.
        - exact STK1.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *. lia.
        - lia.
        - clear - A32. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZ1]; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia.
        - lia. }
      cbv beta. intros [ok d2] s2' RNG2 ms2 [FPLE2 PO2].
      unfold ZS.zallocA_siteA_post in PO2.
      destruct PO2 as (z0 & z1 & z2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m2 & -> & ZC2 & VH2 & ZR2).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W23.P_AU23_RET_ZA)
        by (unfold W23.P_AU23_RET_ZA; cbn; lia).
      destruct ok.
      + (* ---- granted: inflateCopy ---- *)
        destruct ZR2 as (p & A & -> & -> & BR2 & LIVE2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & BLK2 & RA2 & RSA2).
        assert (ZG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2.zinl_grantA SDA SIA TRA TFA HPA AI glob_shzA
                        F d1 s1 c1 LA1 LBL1 m1 (ac_sp F) 112 errv1 s2' RNG2 m2 p A).
        { split; [exact ZC2|]. split; [exact VH2|]. split; [exact BR2|]. split; [exact LIVE2|]. split; [exact V2|].
          split; [exact REL2|]. split; [exact WF2|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|].
          split; [exact LR2|]. split; [exact BLK2|]. split; [exact RA2| exact RSA2]. }
        pose proof ZC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ2 & SW2 & _ & _ & FRK2 & PR12 & _).
        assert (FP2 : fpA F RNG2)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.fpA_monoA; [exact FPLE2| exact FP1]).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_alloc_n _ _ _ MF1) as MAN1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF1) as MPC1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF1) as MFE1.
        pose proof RM as (RMpc & RMal & RMob).
        assert (BRr : 0 < A + 16 < 2^64).
        { pose proof BR2 as (BK2 & _ & BT2 & _).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK2.
          pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
          clear - BK2 BT2 AR. lia. }
        cbn [negb].
        (* ed.2: the environment cells at the granted memory m2 (icopy_call_site_r2 ed.2's premise after zinl_grantA), as the
           refused branch below derives them: penvA_m by the grant's zpresA (ZC2's last conjunct), penvA_rng by FPLE2 *)
        assert (PEN2g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA RNG2 m2).
        { pose proof ZC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZP2g).
          pose proof MO1z as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PEN1g).
          destruct PEN1g as (PEN1mg & PEN1rg).
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
            all: first [ exact AOKs | exact ZP2g | exact HP1 | exact HP2 | exact PEN1mg
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS)
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS)
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                       | exact ACI_GOTSTD | exact ACI_STDC
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                       | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) ].
          - eapply MI.penvA_rng_mono; [exact FPLE2| exact PEN1rg]. }
        (* ---- +0x21b0 bnez a0 ; s2 := q ; inflateCopy(q, the source) ---- *)
        eapply LF.implMDA_walk.
        { intros P HPw. eapply (W23.au23_s2 P RNG2 (A + 16) m2 FR1 fc1);
            [lia| intros QZ; exfalso; lia| intros _; exact HPw]. }
        eapply IK.implMDA_bind.
        { eapply (icopy_call_site_r2 F d1 s1 s2' RNG2 m1 m2 c1 LA1 LBL1 errv1 p A pv hnv slot z ist).
          - exact AOKs.
          - exact FP2.
          - exact RESVOK.   (* ed.3: the R site's aresv_ok, the arm's own premise *)
          - exact ZG2.
          - exact PEN2g.
          - exact IB11.
          - exact IB12.
          - exact IB13.
          - exact DI1.
          - lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RMal. lia.
          - exact SLT.
          - exact NTH.
          - exact PWSL.
          - lia.
          - lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
              [| | | | | exact SZ2]; unfold ARM_STACK_A, IC.ICOPY_STACK_A in *; lia.
          - unfold W23.P_AU23_RET_COPY. vm_compute. reflexivity.
          - exact FRM1. }
        cbv beta. intros [[od rcv] d3] s3' RNG3 ms3 [FPK3 PO3].
        unfold IC.icopy_postA in PO3. cbv beta iota in PO3.
        destruct PO3 as (i0 & i1 & i2 & ia1 & ia2 & ia3 & ia4 & ia5 & ia6 & ia7 & i3 & i4 & i5 & i6 & FR3 & fc3 & m3 & -> & FRM3
                         & RCR3 & DI3 & MF3 & PR23 & OD3).
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W23.P_AU23_RET_COPY)
          by (unfold W23.P_AU23_RET_COPY; cbn; lia).
        assert (FK03 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG3).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [| exact FPK3].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK1|].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le. exact FPLE2. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF1) as MOB1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_out_bytes _ _ _ MF3) as MOB3.
        assert (OBG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 p (16 + 112))
                      = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d1) by reflexivity.
        rewrite OBG in MOB3.
        (* ---- +0x21c4: s3 := rc ; dsl_note(V, "inf_copy rc=%d\n", rc) ---- *)
        eapply LF.implMDA_walk.
        { intros P HPw. eapply (W23.au23_s3 P RNG3 (V_A F) (wz rcv) m3 FR3 fc3). exact HPw. }
        destruct od as [dd|].
        * (* the copy is the pending stream *)
          destruct OD3 as (RC0 & nb & MC3).
          eapply IK.implMDA_bind.
          { eapply (NSITE_P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z dd) (A + 16) hnv nb F RNG3 d3 s3' m3 _
                      L23.FMT_inf_copy_rcA (L23.copy_line_r2A rcv)
                      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv] OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__67
                      (ac_sp F) []).
            - exact AOKs.
            - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI _ HPA glob_shzA F RNG RNG3 RNG3 d3 s3' m3 _
                       AOKs MC3 FK03 FP).
            - exact MC3.
            - exact SMF0.
            - exact SMF3.
            - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
            - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
            - clear - A32. Z.div_mod_to_equations. lia.
            - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
            - exact L23.fmt_static_inf_copyA.
            - apply L23.args1_staticA. exact RCR3.
            - apply L23.line_inf_copy_rcA. exact RCR3.
            - apply L23.fp_calls_inf_copyA.
            - apply L23.copy_line_r2A_len.
            - apply L23.copy_line_r2A_bytes.
            - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RMob. lia.
            - exact FRM3. }
          cbv beta. intros [[] d4] s4' RNG4 ms4 [FPK4 PO4].
          unfold NS.note_postA in PO4.
          destruct PO4 as (r0 & r1 & r2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r3 & r4 & r5 & r6 & FR4 & fc4 & m4
                           & -> & FRM4 & Ed4 & MC4 & PR34 & MU4 & WM4 & KP4).
          cbn [snd] in Ed4. subst d4. cbn [snd] in MC4.
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W23.P_AU23_RET_NOTE)
            by (unfold W23.P_AU23_RET_NOTE; cbn; lia).
          assert (FK04 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4)
            by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FPK4).
          assert (PR14 : presFA AI F (winVA F) m1 m4)
            by (eapply LF.presFA_trans; [exact PR12|]; eapply LF.presFA_trans; [exact PR23| exact PR34]).
          pose proof (L23.copy_line_r2A_len rcv) as LL.
          set (d4 := NS.vnote_dA true (L23.copy_line_r2A rcv) d3) in *.
          assert (FP4 : fpA F RNG4)
            by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI _ HPA glob_shzA F RNG RNG4 RNG4 _ s4' m4 _
                        AOKs MC4 FK04 FP).
          assert (DI4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4).
          { apply LP.vnote_dA_dinv; [lia| | exact DI3].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RMob. lia. }
          (* the arm frame up to the note: want_inf (1), the grant (0), inflateCopy (2), the note (1) *)
          assert (MFC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf (1 + 0 + 2 + 1) d d4).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [| | lia| lia].
            2: { apply mf_of_mfA. apply LP.vnote_dA_mf; [lia|].
                 pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF3) as MPC3.
                 pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF3) as MFE3.
                 lia. }
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [| exact (mf_of_mfA _ _ _ MF3)| lia| lia].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact (mf_of_mfA _ _ _ MF1)| | lia| lia].
            apply mf_zgrantA. lia. }
          (* the hn word at m4 (want_inf wrote hnv; zalloc, inflateCopy and the note keep it) *)
          assert (HC4 : rw_cells psegs m4 (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [C8 (wz hnv)]).
          { eapply (HS.hn_cell_keepA AI F m1 m4); [exact AOKs| exact PR14
              | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia
              | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia| exact HC1]. }
          assert (RG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG4 (ac_s1 F + 504) 8).
          { destruct FP4 as (FP41 & _). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FP41| |];
              unfold ARM_STACK_A in *; lia. }
          (* the model: Some dd => if rc =? Z_OK then (dsl_hput ;; ret DSL_OK) else .. ; here rc = Z_OK *)
          rewrite (proj2 (Z.eqb_eq _ _) RC0).
          (* ---- +0x21dc beqz s3 (to +0x2e6c) ; +0x2e6c the put piece: dsl_hput(V, K_INF, the copy, hn) ---- *)
          eapply LF.implMDA_walk.
          { intros P HPw. eapply (W23.au23_s4 P RNG4 rcv m4 FR4 fc4);
              [lia| intros RNZ; exfalso; apply RNZ; rewrite RC0; reflexivity| intros _].
            eapply (W23.au23_put P RNG4 (ac_s1 F) (V_A F) (wz hnv) m4 FR4 fc4); [exact IMG0| lia| exact HC4| exact RG4| exact HPw]. }
          destruct (proj1 (MI.MemInvAc_iff (HL.librepPendA SDA SIA TRA TFA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z dd) (A + 16) hnv nb)
                              HPA AI glob_shzA F RNG4 d4 s4' m4 _) MC4) as (LA4 & LBL4 & errv4 & MO4).
          eapply IK.implMDA_bind.
          { eapply (HPUT F RNG4 d4 s4' m4 _ LA4 LBL4 errv4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z dd) (A + 16) hnv nb (ac_sp F) []).
            - exact AOKs.
            - exact FP4.
            - exact MO4.
            - exact DI4.
            - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_prog _ _ _ MFC). exact PROG0.
            - exact (rw_cells_nilA m4 (ac_sp F) ltac:(lia)).
            - cbn. lia.
            - clear - A32. Z.div_mod_to_equations. lia.
            - unfold ARM_STACK_A, KILL_STACK_A. lia.
            - right. split; [reflexivity| exists z, dd; reflexivity].
            - lia.
            - unfold W23.P_AU23_RET_HPUT. vm_compute. reflexivity.
            - exact FRM4. }
          cbv beta. intros [slot5 d5] s5' RNG5 ms5 [FPK5 PO5].
          unfold HL.hputLA_postA in PO5.
          destruct PO5 as (ra5 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & dk & c5
                           & -> & FRM5 & MC5 & FRC5 & PR45 & SLOT5 & KF5 & DIK & ED5 & DI5 & SLT5 & PW5 & BW5).
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W23.P_AU23_RET_HPUT)
            by (unfold W23.P_AU23_RET_HPUT; cbn; lia).
          assert (FK05 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG5)
            by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK04 FPK5).
          assert (PR15 : presFA AI F (winVA F) m1 m5) by (eapply LF.presFA_trans; [exact PR14| exact PR45]).
          (* the model: ret DSL_OK *)
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
          apply IK.implMDA_ret.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
          (* ---- +0x2e80 li s4,0 ; j +0x35e4 ---- *)
          eapply (W23.au23_ok _ RNG5 m5 FR5 fc5).
          change DSL_OK with (Z.min 0 2).
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FK05| exact H'']].
          change W23.P_AU_ACCT with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
          eapply (acct_post_clamp_r2A LRF LRV GSF ACIF ACIB F RNG5 23%N d d5 m m5 s5' c5 0); [lia|].
          unfold AP.acct_preA.
          split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|].
          split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG5 RNG5 d5 s5' m5 c5
                           AOKs MC5 FK05 FP)|].
          split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
          split; [exact MC5|].
          split.
          { eapply (LF.pslotsA_presFA AI F (winVA F) m1 m5); [exact S1SP| lia| | exact PR15| exact PSL1].
            intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia. }
          split.
          { eapply (LF.pscratchA_presFA AI F (winVA F) m1 m5); [exact AOK| exact S1SP| lia| | | exact PR15| exact PSC1].
            - intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia.
            - intros a Ha Hw. unfold winVA, V_A, A_V_OFF in Hw. lia. }
          split.
          { eapply LF.presFA_trans; [exact PRA1|].
            eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)| exact PR15]. }
          split; [exact DI5|]. split; [| exact FRM5].
          (* the arm frame: + dsl_hput (0) *)
          rewrite ED5.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame (1 + 0 + 2 + 1 + 0));
            [| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MFC| | lia| lia].
          eapply mf0_hputA; [exact KF5| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MFC)].
        * (* no copy: the note, then LIBERR (rc 1) through the clamp *)
          destruct OD3 as (RCN & MC3).
          eapply IK.implMDA_bind.
          { eapply (note_siteA_r2 F RNG3 d3 s3' m3 _
                      L23.FMT_inf_copy_rcA (L23.copy_line_r2A rcv)
                      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv] OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__67
                      (ac_sp F) []).
            - exact AOKs.
            - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG3 RNG3 d3 s3' m3 _
                       AOKs MC3 FK03 FP).
            - exact MC3.
            - exact SMF0.
            - exact SMF3.
            - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
            - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
            - clear - A32. Z.div_mod_to_equations. lia.
            - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
            - exact L23.fmt_static_inf_copyA.
            - apply L23.args1_staticA. exact RCR3.
            - apply L23.line_inf_copy_rcA. exact RCR3.
            - apply L23.fp_calls_inf_copyA.
            - apply L23.copy_line_r2A_len.
            - apply L23.copy_line_r2A_bytes.
            - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RMob. lia.
            - exact FRM3. }
          cbv beta. intros [[] d4] s4' RNG4 ms4 [FPK4 PO4].
          unfold NS.note_postA in PO4.
          destruct PO4 as (r0 & r1 & r2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r3 & r4 & r5 & r6 & FR4 & fc4 & m4
                           & -> & FRM4 & Ed4 & MC4 & PR34 & MU4 & WM4 & KP4).
          cbn [snd] in Ed4. subst d4. cbn [snd] in MC4.
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W23.P_AU23_RET_NOTE)
            by (unfold W23.P_AU23_RET_NOTE; cbn; lia).
          assert (FK04 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4)
            by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FPK4).
          assert (PR14 : presFA AI F (winVA F) m1 m4)
            by (eapply LF.presFA_trans; [exact PR12|]; eapply LF.presFA_trans; [exact PR23| exact PR34]).
          pose proof (L23.copy_line_r2A_len rcv) as LL.
          (* the model: None => ret DSL_LIBERR *)
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
          apply IK.implMDA_ret.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
          (* ---- +0x21dc beqz s3 ; li s4,1 ; j +0x35e4 ---- *)
          eapply (W23.au23_s4 _ RNG4 rcv m4 FR4 fc4);
            [lia| intros _| intros RZ; exfalso; apply RCN; rewrite RZ; reflexivity].
          change DSL_LIBERR with (Z.min 1 2).
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FK04| exact H'']].
          change W23.P_AU_ACCT with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
          eapply (acct_post_clamp_r2A LRF LRV GSF ACIF ACIB F RNG4 23%N d _ m m4 s4' _ 1); [lia|].
          unfold AP.acct_preA.
          split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|].
          split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG4 RNG4 _ s4' m4 _
                           AOKs MC4 FK04 FP)|].
          split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
          split; [exact MC4|].
          split.
          { eapply (LF.pslotsA_presFA AI F (winVA F) m1 m4); [exact S1SP| lia| | exact PR14| exact PSL1].
            intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia. }
          split.
          { eapply (LF.pscratchA_presFA AI F (winVA F) m1 m4); [exact AOK| exact S1SP| lia| | | exact PR14| exact PSC1].
            - intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia.
            - intros a Ha Hw. unfold winVA, V_A, A_V_OFF in Hw. lia. }
          split.
          { eapply LF.presFA_trans; [exact PRA1|].
            eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)| exact PR14]. }
          split.
          { apply LP.vnote_dA_dinv; [lia| | exact DI3].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RMob. lia. }
          split; [| exact FRM4].
          (* the arm frame: want_inf (1), the grant (0), inflateCopy (2), the note (1) *)
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame (1 + 0 + 2 + 1));
            [| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [| | lia| lia].
          2: { apply mf_of_mfA. apply LP.vnote_dA_mf; [lia|].
               pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_pc _ _ _ MF3) as MPC3.
               pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_fe _ _ _ MF3) as MFE3.
               lia. }
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [| exact (mf_of_mfA _ _ _ MF3)| lia| lia].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact (mf_of_mfA _ _ _ MF1)| | lia| lia].
          apply mf_zgrantA. lia.
      + (* ---- dsl_zalloc refused: the rc-2 exit (AU_A14_proof l.1718-1726's close) ---- *)
        pose proof ZC2 as (MI2 & STA2 & ERR2 & AUX2 & SOE2 & AEF2 & SO2 & PAY2 & CFG2 & UP2 & RT2 & SZ2 & SW2 & SZV2 & GS2
                           & FRK2 & PR12 & ZP2).
        destruct ZR2 as (-> & -> & V2 & CH2 & SCR2 & HP2 & LR2).
        pose proof MO1z as (_ & REL1 & WF1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PEN1).
        pose proof PEN1 as (PEN1m & PEN1r).
        assert (PEN2m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m2).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
          all: first [ exact AOKs | exact ZP2 | exact HP1 | exact HP2 | exact PEN1m
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                     | exact ACI_GOTSTD | exact ACI_STDC
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) ]. }
        assert (PEN2r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_rng RNG2)
          by (eapply MI.penvA_rng_mono; [exact FPLE2| exact PEN1r]).
        assert (FK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG1 RNG2)
          by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le; exact FPLE2).
        assert (MC2 : MemInvAc LIBA HPA AI glob_shzA F RNG2 d1 s2' m2 c1).
        { apply (proj2 (MI.MemInvAc_iff LIBA HPA AI glob_shzA F RNG2 d1 s2' m2 c1)). exists LA1, LBL1, errv1.
          split; [exact V2|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH2|]. split; [exact SCR2|].
          split; [exact HP2|]. split; [exact LR2|]. split; [exact AEF2|]. split; [exact SO2|].
          split; [exact PAY2|]. split; [exact CFG2|]. split; [exact IB11|]. split; [exact IB12|]. split; [exact IB13|].
          split; [exact ERR2|]. split; [exact UP2|]. split; [exact MI2|]. split; [exact STA2|]. split; [exact AUX2|].
          split; [exact RT2|]. split; [exact SZ2|]. split; [exact SW2|]. split; [exact SZV2|]. split; [exact GS2|].
          split; [exact VH2|]. split; [exact PEN2m| exact PEN2r]. }
        assert (FK02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG2)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FK2).
        cbn [negb]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
        apply IK.implMDA_ret.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
        eapply (W23.au23_s2 _ RNG2 0 m2 FR1 fc1); [lia| intros _| intros QNZ; exfalso; exact (QNZ eq_refl)].
        change DSL_SKIP with (Z.min 2 2).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FK02| exact H'']].
        change W23.P_AU_ACCT with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
        eapply (acct_post_clamp_r2A LRF LRV GSF ACIF ACIB F RNG2 23%N d d1 m m2 s2' c1 2); [lia|].
        unfold AP.acct_preA.
        split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG2 RNG2 d1 s2' m2 c1 AOKs MC2 FK02 FP)|].
        split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
        split; [exact MC2|].
        split.
        { eapply (LF.pslotsA_presFA AI F (winVA F) m1 m2); [exact S1SP| lia| | exact PR12| exact PSL1].
          intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia. }
        split.
        { eapply (LF.pscratchA_presFA AI F (winVA F) m1 m2); [exact AOK| exact S1SP| lia| | | exact PR12| exact PSC1].
          - intros a Ha Hw. unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw. lia.
          - intros a Ha Hw. unfold winVA, V_A, A_V_OFF in Hw. lia. }
        split.
        { eapply LF.presFA_trans; [exact PRA1|].
          eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)| exact PR12]. }
        split; [exact DI1|]. split; [exact (LP.arm_frame_mfA1 d d1 MF1)| exact FRM1].
    - (* ===== NULL: the rc-2 exit through the clamp ===== *)
      subst pv. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply IK.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      eapply (W23.au23_s1 _ RNG1 (V_A F) 0 m1 FR1 fc1); [lia| intros _| intros PNZ; exfalso; exact (PNZ eq_refl)].
      change DSL_SKIP with (Z.min 2 2).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FPK1| exact H'']].
      change W23.P_AU_ACCT with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
      eapply (acct_post_clamp_r2A LRF LRV GSF ACIF ACIB F RNG1 23%N d d1 m m1 s1 c1 2); [lia|].
      unfold AP.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG RNG1 RNG1 d1 s1 m1 c1 AOKs MC1 FPK1 FP)|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
      split; [exact MC1|]. split; [exact PSL1|]. split; [exact PSC1|]. split; [exact PRA1|].
      split; [exact DI1|]. split; [exact (LP.arm_frame_mfA1 d d1 MF1)| exact FRM1].
  Qed.

  (** ---- the row statement, RA-1 EDITION 2 (                         ): icopy_AU23 above is already at the AU instance
     LIBA / HPA (its icopy site needs the four representations), so the row is the     lift with BK23 / BKK23 ---- *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis BK23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 23%N.
  Hypothesis BKK23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 23%N.

  Theorem AU_A23_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A23.AU_A23_stmt
                           RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A23.AU_A23_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK23| exact BKK23|].
    exact icopy_AU23.
  Qed.
End ArmAU23.
