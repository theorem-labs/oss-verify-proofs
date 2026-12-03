(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                     (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA; DslSpec: shared:KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD | Both:PenvA); body whole paths to twinned texts given `Both.`: AsanW.ABase 13, AsanW.AMalloc_iface 5, D6A.Callee6a 3, D6A.CalleeF6a 1, D6A.CalleeI6a 1, D6A.ImplAKit 2, DUA.Sp.A_hsiteA 8, DUA.Sp.A_ksiteA 2, DUA.Sp.A_notemsgWA 4, DUA.Sp.A_rsiteSo 1, DUA.Sp.A_tr_IA 2, DUA.Sp.A_zallocA 5, DUA.Zd.A_dkitF 3; `       ` -> `       ` at l.351. EDITION r1 (g-residue           ,        's cascade of       ): the report site's added premise `(0 < zlength p -> 0 < P)` (                       ) is met by the message's own `0 < ma` (MA0, the statement's non-NULL branch): proof only. *)
(*         (the ASan note_msg site, r0 PROOF           ; claim ACK                 , statement FIT       ): the proof of
   A_notemsgS.note_msg_siteAo_stmt. note_msg's walk (A_notemsgWA.nmA_run: the frame, the shadow check of s->msg's cell,
   the load) brings the machine to dsl_note's entry (msg = NULL) or, through strlen, to dsl_report's, at the caller's sp;
   the opened invariant rides through note_msg's 32 bytes below sp ([minvo_close_nmA]: A_minvA.minvc_close_armA's proof
   with the witnesses kept, as A_csiteA.minvo_close_csA); the opened note site (A_nsiteSo, a Section hypothesis) prints
   "  msg none".
   r1 (                  ,          's              ): A_rsiteSo r1 asks the string's shz only when it is not empty;
   the report call passes it under that guard. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeI6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import note_siteA_r2.   (* REDIRECT: Sp.A_nsiteS is the AU site note_siteA_r2 (as A_notemsgS /          's A_nsiteSo) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_nsiteSo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_notemsgS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_rsiteSo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serStrA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

Section NoteMsgA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** A_minvA's laws (minvc_close_armA's Section hypotheses, word for word) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegs m (wa (shadow_of a)) <> None -> wview psegs m' (wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the strlen interceptor's runtime slots, in RTMS's form (A_infoA's RTSL) *)
  Hypothesis RTSL : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeI6a.rt_real_slots m.
  (**       's opened note site;        's opened report site *)
  Hypothesis NOTEO : note_siteAo_stmt librep hp AI glob_shzA.
  Hypothesis RSITEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteSo.report_siteAo_stmt librep hp AI glob_shzA.

  #[local] Abbreviation MINVO := (MemInvAo librep hp AI glob_shzA).

  (** a partial-granule shadow fact survives a write away from its shadow bytes (A_igdF.shz_transport) *)
  Lemma shz_frameNM : forall Wl (m m' : mem) P n, 0 <= P -> 0 < n -> shz psegs m P n -> munch Wl m m' ->
    disjoint_from Wl (shadow_of P) (Z.of_nat (nshz P n)) -> shz psegs m' P n.
  Proof.
    intros Wl m m' P n P0 N (r & RL & U) MU DJ. exists r. split; [exact RL|].
    unfold u8ro in *. eapply bytes_at_transport; [exact U| exact MU|].
    unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
    replace (Nat.pred (nshz P n) + 1)%nat with (nshz P n); [exact DJ|].
    unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (P / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia.
  Qed.

  (** A_minvA.minvc_close_armA with the witnesses kept (A_csiteA.minvo_close_csA's text) *)
  Lemma minvo_close_nmA : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MINVO F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINVO F RNG d' s' m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { rewrite HEQ. fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** the opened invariant after the strlen interceptor at the call's sp': it changed only [sp' - 4096, sp') and that
      window's shadow (A_infoA.strlen_closeA with the witnesses kept) *)
  Lemma strlen_closeNM : forall F RNG (d : DS) s m m' c LA LBL errv sp',
    actx_siteA F -> MINVO F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgWA.strlen_keptA m m' sp' ->
    sp' mod 8 = 0 -> ac_sp F - ARM_STACK_A + 8192 <= sp' -> sp' <= ac_sp F ->
    MINVO F RNG d s m' c LA LBL errv /\ presFA AI F (winVA F) m m'
    /\ munch [(sp' - 4096, sp'); (shadow_of (sp' - 4096), shadow_of (sp' - 4096) + 512)] m m'
    /\ wmono psegs m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv sp AOK MO (AG & SZ' & GR & MI') S8 SPLO SPHI.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    assert (SHS : shadow_of (sp - 4096) = (sp - 4096) / 8 + SHB) by apply shadow_of_div.
    set (W := [(sp - 4096, sp); (shadow_of (sp - 4096), shadow_of (sp - 4096) + 512)]).
    assert (MU : munch W m m').
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.agree_out_munch _ m m' AG) as X.
      unfold StackA.stk_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.fr_ivs in X.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in X.
      rewrite nshz_val in X by lia. replace (sp - 4096 + 4096) with sp in X by lia.
      replace ((sp - 1) / 8 - (sp - 4096) / 8 + 1) with 512 in X by (clear - S8; Z.div_mod_to_equations; lia).
      exact X. }
    assert (WM : wmono psegs m m') by (apply (ShadowKitA.wmono_grow psegs); exact GR).
    assert (WA : warmA F W []).
    { subst W. apply warmA_cons_stk; [lia| lia|].
      apply warmA_cons_stksh; [| |apply warmA_nil]; rewrite ?SHS, !shadow_of_div;
        unfold SHB in *; clear - S8 SPLO SPHI A32 ALS ALO AL; Z.div_mod_to_equations; lia. }
    (* W against the image, the heap's blocks and V *)
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAU.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      repeat split; Z.div_mod_to_equations; lia. }
    assert (DBLK : forall A0 n0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A0 (A0 + n0) -> 0 <= n0 ->
                   disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
      subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      repeat split; Z.div_mod_to_equations; lia. }
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DBLK; [| unfold VSIZE; lia].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub; [exact VBK| |]; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia. }
    split.
    { apply (minvo_close_nmA F RNG d d s s m m' W [] c c LA LBL errv MO AOK MU WM WA).
      - intros iv [].
      - exact MI'.
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dkitF.stk_wmonoA m m' _ _ STK ltac:(lia) WM).
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |];
          apply DIMG; lia.
      - reflexivity.
      - unfold stk_shz0, shz0, u8ro in SZ0, SZ' |- *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.bytes_at_zero_patchA m m' W); [exact SZ0| exact SZ'| exact MU|].
        intros x Hx Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, ARM_STACK_A in Hx, Hn |- *.
        rewrite nshz_val in Hx, Hn by lia. rewrite !shadow_of_div in Hx, Hn.
        subst W. cbn [outside]. rewrite SHS. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA W m m' d d LA);
          [exact SCR| reflexivity| exact MU| exact WM| | | | |].
        1-4: apply DIMG; lia.
        intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (BK & BS & BT).
        apply DBLK; [exact BK| lia].
      - exact V'.
      - exact REL.
      - exact WF.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    split; [exact (presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA (fun iv H => match H with end))|].
    split; [exact MU| exact WM].
  Qed.

  Theorem note_msg_siteAo : note_msg_siteAo_stmt librep hp AI glob_shzA.
  Proof.
    unfold note_msg_siteAo_stmt.
    intros F RNG d s m c LA LBL errv z pv ma sp x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 FR fc AOK FP MO SF0 SF3 SPL SPH SP16 MC MC8 PV0 PVS PVH MSH RMC RMS MN MS OB FRM0.
    pose proof MO as MO0.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, NOTE_STACK_A in *.
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL STH].
    (* V in target_run's fake frame, below ATOP (A_rsiteA) *)
    assert (VT : V_A F + 648 <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the invariant after writes to note_msg's frame [sp - 32, sp) only *)
    assert (DJS : forall A0 n0, A0 + n0 <= sp - 32 \/ sp <= A0 -> disjoint_from [(sp - 32, sp)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (WA : warmA F [(sp - 32, sp)] []) by (apply warmA_cons_stk; [lia| lia| apply warmA_nil]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FRAME : forall m1, munch [(sp - 32, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
                    stk psegs m1 (ac_lo F) sp ->
                    MINVO F RNG d s m1 c LA LBL errv /\ presFA AI F (winVA F) m m1).
    { intros m1 MU WM MI1 ST1.
      assert (STA1 : stk psegs m1 (ac_lo F) (ac_sp F)).
      { eapply stk_merge; [exact ST1| eapply stk_transport_disjoint; [exact STH| exact MU| exact WM| apply DJS; lia]| lia]. }
      assert (SZ01 : stk_shz0 psegs m1 (ac_sp F) 131072).
      { unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
        apply DJS. left. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      assert (V1 : VAT psegs m1 (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DJS.
        unfold VSIZE. lia. }
      split.
      - eapply (minvo_close_nmA F RNG d d s s m m1 [(sp - 32, sp)] [] c c LA LBL errv MO0 AOK MU WM WA SI MI1 STA1);
          [ | reflexivity| exact SZ01| | exact V1| exact REL| exact WF| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
            apply DJS; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| reflexivity| exact MU| exact WM| | | | |]; try (apply DJS; lia).
          intros b Hb. apply DJS. left.
          assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb). lia.
      - eapply (presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU | exact WM | exact WA | exact SI ]. }
    destruct (Z.eqb_spec (zs_msg z) MSG_NULL) as [EN|NEN].
    - (* ===== msg == NULL: dsl_note(V, "  msg none\n") ===== *)
      pose proof (MN EN) as M0. subst ma.
      unfold ZArmsGen.note_msg, nm_lineA. rewrite EN, Z.eqb_refl.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgWA.nmA_run FR fc _ RNG m (ac_lo F) sp (V_A F) pv 0 [] []).
      + exact STL.
      + lia.
      + unfold HIGHMEM_LO. lia.
      + lia.
      + exact SP16.
      + exact MEMI.
      + exact (proj1 RTC).
      + exact MC.
      + exact MC8.
      + exact PV0.
      + exact PVS.
      + exact PVH.
      + exact MSH.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
      + exact FIMG.
      + exact RMC.
      + exact RMS.
      + intros _ m1 y12 y13 MU WM MI1 ST1.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        destruct (FRAME m1 MU WM MI1 ST1) as [MO1 PR1].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NOTEO F RNG d s m1 c LA LBL errv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_msg_none
                   (DslBytes.s "  msg none"%string ++ DslZlib.nl) [] OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgWA.A_NM_NONE
                   sp [] x1 x5 x6 x7 x8 x9 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
          - exact AOK.
          - exact FP.
          - exact MO1.
          - exact SF0.
          - exact SF3.
          - unfold ARM_STACK_A, NOTE_STACK_A. lia.
          - replace (8 * zlength (@nil word)) with 0 by reflexivity. lia.
          - exact SP16.
          - cbn [u64s]. unfold bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]].
          - vm_compute. reflexivity.
          - cbn. exact I.
          - unfold DslZlib.nl. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlinesD.zline_msg_none.
          - vm_compute. reflexivity.
          - vm_compute. split; discriminate.
          - vm_compute. repeat constructor; discriminate.
          - exact OB.
          - exact FRM0. }
        intros r s' RNG' ms' [FPLE POST]. split; [exact FPLE|].
        unfold note_postAo in POST |- *.
        destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM'
                          & ESND & MO'' & PR & MU2 & WM2 & KEEP).
        exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
        split; [reflexivity|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MO''|].
        split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR1| exact PR]. }
        split. { eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU2].
                 unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _]. split; [lia| exact I]. }
        split. { eapply wmono_trans; [exact WM| exact WM2]. }
        intros a Ha. rewrite (KEEP a Ha). apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
      + intros X. exfalso. apply X. reflexivity.
      + intros X. exfalso. apply X. reflexivity.
    - (* ===== a string: strlen, then dsl_report(V, "  msg", 0, msg, len) ===== *)
      destruct (MS NEN) as (MA0 & slack & RDm & NNm & SLm & FBm & IMLm & IMHm & SHZm & AWm).
      set (str := ZApiMisc.zmsg (zs_msg z)) in *.
      (* r2: the string may be empty ("" for ERR_MSG(Z_OK)) *)
      assert (L0 : 0 <= zlength str) by (unfold zlength; lia).
      assert (LS : Z.of_nat (length (to_bytes str)) = zlength str)
        by (unfold to_bytes, zlength; rewrite length_map; reflexivity).
      assert (ENf : (zs_msg z =? MSG_NULL) = false) by (apply Z.eqb_neq; exact NEN).
      unfold ZArmsGen.note_msg, nm_lineA. rewrite ENf. fold str.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      (* the string's bytes with its NUL and slack, in the image *)
      assert (BAm : bytes_at psegs m ma (to_bytes str ++ Z_to_bv 8 0 :: slack)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.bytes_at_of_rdnK; [exact RDm| lia|].
        rewrite Nat2Z.inj_add, Nat2Z.inj_succ. unfold zlength in *. lia. }
      (* the image and its shadow lie below every stack write here *)
      (* RETARGET (           ,    ): the 11-15 decimal         =          = 11-15 Both AddrA.img_hi; the AU image ends at
         AddrAU.img_hi (        ) *)
      assert (SHI : forall P n, 0 <= P -> 0 < n -> P + n <= AddrAU.img_hi ->
                    shadow_of P + Z.of_nat (nshz P n) <= 2 ^ 41).
      { intros P n P0 N0 PH. rewrite nshz_val by lia. rewrite shadow_of_div. unfold SHB.
        Z.div_mod_to_equations. lia. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgWA.nmA_run FR fc _ RNG m (ac_lo F) sp (V_A F) pv ma
                (to_bytes str) slack).
      + exact STL.
      + lia.
      + unfold HIGHMEM_LO. lia.
      + lia.
      + exact SP16.
      + exact MEMI.
      + exact (proj1 RTC).
      + exact MC.
      + exact MC8.
      + exact PV0.
      + exact PVS.
      + exact PVH.
      + exact MSH.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
      + exact FIMG.
      + exact RMC.
      + exact RMS.
      + intros X. exfalso. lia.
      + (* ---- strlen's premises at the frame's memory m0 ---- *)
        intros _ m0 MU WM MI0 ST0.
        destruct (FRAME m0 MU WM MI0 ST0) as [MOf _].
        pose proof MOf as (_ & _ & _ & _ & _ & HP0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK0 & _ & RTC0 & SZ00 & _).
        fold (LBa F LA LBL) in HP0.
        assert (BA0 : bytes_at psegs m0 ma (to_bytes str ++ Z_to_bv 8 0 :: slack)).
        { eapply bytes_at_transport; [exact BAm| exact MU|]. apply DJS. left.
          rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, LS. unfold HIGHMEM_LO in *. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serStrA.strlen_okA.
        split.
        { assert (E : (length (to_bytes str) + S (length slack))%nat = length (to_bytes str ++ Z_to_bv 8 0 :: slack))
            by (rewrite length_app; reflexivity).
          rewrite E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_rdn psegs m0 ma _ 0 _ BA0 (le_n _)) as R.
          cbn [skipn] in R. rewrite firstn_all, Z.add_0_r in R. exact R. }
        rewrite LS.
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO in *.
        split; [exact NNm|].
        split; [exact SLm|].
        split; [lia|]. split; [lia|].
        split. { eapply shz_frameNM; [lia| lia| exact SHZm| exact MU|]. apply DJS. left.
                 pose proof (SHI ma (zlength str + 1) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
        split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dkitF.asan_win_wmono; [exact AWm| exact WM]. }
        split; [exact RTC0|]. split; [exact (RTSL _ _ _ _ _ HP0)|].
        split; [exact MI0|]. split; [lia|]. split; [lia|].
        split. { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegs m0 (ac_sp F - 131072) 131072); [| | | | | exact SZ00]; lia. }
        split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.stk_mapped; [exact STK0| | |]; lia. }
        split; [left; lia|].
        split; [exact FIMG|].
        split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]. }
        split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| |]; lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
          rewrite ?shadow_of_div, ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
          Z.div_mod_to_equations; lia.
      + (* ---- back from strlen: dsl_report(V, "  msg", 0, msg, len) (       's opened report site) ---- *)
        intros _ m0 m' z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 MU WM MI0 ST0 KEPT STs.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        destruct (FRAME m0 MU WM MI0 ST0) as [MOf PR0].
        destruct (strlen_closeNM F RNG d s m0 m' c LA LBL errv (sp - 32) AOK MOf KEPT ltac:(Z.div_mod_to_equations; lia)
                    ltac:(unfold ARM_STACK_A; lia) ltac:(lia)) as (MO' & PR' & MU' & WM').
        set (W' := [(sp - 32 - 4096, sp - 32); (shadow_of (sp - 32 - 4096), shadow_of (sp - 32 - 4096) + 512)]) in MU'.
        assert (DJW : forall A0 n0, 0 <= A0 -> 0 <= n0 -> A0 + n0 <= 2 ^ 41 -> disjoint_from W' A0 n0).
        { intros A0 n0 H1 H2 H3. subst W'. cbn [disjoint_from]. rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO in *.
          repeat split; Z.div_mod_to_equations; lia. }
        (* the string's bytes and their shadow at m' *)
        assert (BA' : bytes_at psegs m' ma (to_bytes str ++ Z_to_bv 8 0 :: slack)).
        { eapply bytes_at_transport; [| exact MU'|].
          - eapply bytes_at_transport; [exact BAm| exact MU|]. apply DJS. left.
            rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, LS. unfold HIGHMEM_LO in *. lia.
          - apply DJW; [lia| lia|]. rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add, Nat2Z.inj_succ, LS.
            unfold HIGHMEM_LO in *. lia. }
        assert (SHZ' : shz psegs m' ma (zlength str + 1)).
        { pose proof (SHI ma (zlength str + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as SB.
          eapply shz_frameNM; [lia| lia| | exact MU'|].
          2: { apply DJW; [rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia| lia| exact SB]. }
          eapply shz_frameNM; [lia| lia| exact SHZm| exact MU|]. apply DJS. left. unfold HIGHMEM_LO in *. lia. }
        rewrite LS.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (RSITEO F RNG d s m' c LA LBL errv (DslBytes.s "  msg"%string) str
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgWA.A_NM_STR ma 0 sp (wz 0)
                   x1 z5 z6 z7 x8 x9 z15 z16 z17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31 FR fc).
          - exact AOK.
          - exact FP.
          - exact MO'.
          - exact SF0.
          - exact SF3.
          - unfold ARM_STACK_A, NOTE_STACK_A. lia.
          - lia.
          - exact SP16.
          - vm_compute. reflexivity.
          - unfold zlength. cbn. lia.
          - lia.
          - reflexivity.
          - exact FBm.
          - apply (proj1 (proj1 (bytes_at_app _ _ _ _ _) BA')).
          - intros LP. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dkitF.shz_sub; [exact SHZ'| lia| lia| lia| lia].
          - lia.
          - intros _. exact MA0.   (* the cascade's guarded 0 < P: the message is not NULL here *)
          - lia.
          - left. unfold HIGHMEM_LO in *. lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| |]; lia.
          - (* r2: the empty string's shadow window is its NUL's granule, or none *)
            destruct (Z.eq_dec (zlength str) 0) as [Z0|NZ0].
            + rewrite Z0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
              eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
                rewrite !shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia.
            + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
                rewrite ?nshz_val by lia; rewrite !shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia.
          - exact OB.
          - exact FRM0. }
        intros r s' RNG' ms' [FPLE POST]. split; [exact FPLE|].
        unfold note_postAo in POST |- *.
        destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM'
                          & ESND & MO'' & PR & MU2 & WM2 & KEEP).
        exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
        split; [reflexivity|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MO''|].
        split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|].
                 eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR'| exact PR]. }
        split. { eapply munch_trans; [eapply munch_weaken; [| exact MU]|].
                 { unfold sub_fp, noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _]. split; [lia| exact I]. }
                 eapply munch_trans; [eapply munch_weaken; [| exact MU']| exact MU2].
                 unfold sub_fp, noteWA. subst W'. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 [O2 _]].
                 rewrite !shadow_of_div in *. unfold SHB in *.
                 split; [lia| split; [Z.div_mod_to_equations; lia| exact I]]. }
        split. { eapply wmono_trans; [exact WM| eapply wmono_trans; [exact WM'| exact WM2]]. }
        intros a Ha. rewrite (KEEP a Ha).
        assert (OW : outside W' (bv_unsigned (Mem.wa a))).
        { rewrite Mem.wa_unsigned by lia. subst W'. cbn [outside]. rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO in *.
          split; [lia| split; [Z.div_mod_to_equations; lia| exact I]]. }
        rewrite (MU' _ OW). apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  Qed.
End NoteMsgA.
