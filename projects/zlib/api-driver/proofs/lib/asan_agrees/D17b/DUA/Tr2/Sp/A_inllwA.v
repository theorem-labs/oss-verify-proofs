(*           r2 port, claim                (          ):         D17b/DUA/Sp/A_inllwA.v (md5
   45a7b10c60c54b03219490065f4bf4a7, replay 0) retargeted by           's relabel_a1 / repath_a1 / strmap_a1
   (                ) and the two hand rows (                 ); names and statements kept. By hand: the 11-15 decimal
   img_hi (x5) -> AddrA.img_hi and its shadow -> (AddrA.img_hi / 8 + 2147450880) (                 ); the uncited imports
   A8_axA, A_csiteA, A_csiteS dropped (                  ). Kept, not an address:        = ARM_STACK_A - A_TRF_SIZE, a
   stack length (            rows). *)
(*        (                ),            (G2, the ASan ORIGINAL image; the kit): THE LOCAL WRITE OF AN INLINED ARM AT
   THE PHASE INVARIANT, r0. A       DRAFT: its one statement is NOT frozen.

   WHY. In the original the arms' locals live in target_run's fake frame, at [ac_fr F + 32, ac_fr F + 480), below V;
   an arm writes them itself (arm 1: destLen, at + 32) and writes their shadow bytes at scope start and end
   (shadow + 4 .. shadow + 60). The patched kit had one lemma per arm for this, over dsl_step's own fake frame
   (A1_fkwA.minvo_fkw1, A1_headA.ax8A_fkw1). Here it is stated ONCE, with no code point in it.

   THE STATEMENT, [lw_close_stmt]: a machine step that writes only inside the locals (NOT V) or inside the locals'
   shadow keeps the phase invariant over any window that holds the contract's window [winArmA F], at the SAME model
   state and VM record; with it the step fact. V's record is untouched, so the caller gives no VAT.
   [lw_piecesA] names the pieces.

   THE PROOF stands on A_minvA r3's second footprint [warmLA] (      's edition): [minvo_close_armLA] below is
   A_csiteA.minvo_close_csA's proof over warmLA (the opened invariant with its witnesses kept). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_hsiteS A_hsiteA ArmReadA A_sitesA A_ksiteA ShadowKitA RelroLawsA A_inlrdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV A_inlrdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.

(** the pieces a local write of an inlined arm may touch: the arms' locals in target_run's fake frame (below V), and
    the locals' shadow bytes *)
Definition lw_piecesA (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (ac_fr F + A_FK_LOC <= fst iv /\ snd iv <= V_A F)
                            \/ (shadow_of (ac_fr F) + A_FK_LSH_LO <= fst iv
                                /\ snd iv <= shadow_of (ac_fr F) + A_FK_LSH_HI)) W.

(* ===================================================================== *)
(** * THE STATEMENT                                                       *)
(* ===================================================================== *)
Section AInlLwS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Definition lw_close_stmt : Prop :=
    forall (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) (c : vmc)
           pre errv (W : list (Z * Z)),
      (forall a, winArmA F a -> win a) ->
      axWA librep hp AI glob_shzA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F ->
      mem_inv psegs m' -> munch W m m' -> wmono psegs m m' -> lw_piecesA F W ->
      axWA librep hp AI glob_shzA win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c pre errv
      /\ kstepWA AI win F pre m m'.
End AInlLwS.

(* ===================================================================== *)
(** * THE PROOF                                                           *)
(* ===================================================================== *)
(** the pieces are a footprint of the second kind (A_minvA.warmLA), with no scratch piece *)
Lemma lw_pieces_warmLA : forall F W, lw_piecesA F W -> warmLA F W [].
Proof.
  intros F W LP. induction LP as [|[l h] W' Hiv LP' IH]; [apply warmLA_nil|].
  cbn [fst snd] in Hiv. destruct Hiv as [Hl|Hs].
  - apply warmLA_cons_loc; [lia| unfold A_V_SIZE; lia| exact IH].
  - apply warmLA_cons_locsh; [lia| lia| exact IH].
Qed.

(** a range apart from the locals and from their shadow is apart from the pieces *)
Lemma lw_pieces_disjoint : forall F W a n, lw_piecesA F W ->
  (a + n <= ac_fr F + A_FK_LOC \/ V_A F <= a) ->
  (a + n <= shadow_of (ac_fr F) + A_FK_LSH_LO \/ shadow_of (ac_fr F) + A_FK_LSH_HI <= a) -> disjoint_from W a n.
Proof.
  intros F W a n LP H1 H2. induction LP as [|[lo hi] W' Hiv LP' IH]; cbn [disjoint_from]; [exact I|].
  split; [cbn [fst snd] in Hiv; lia| exact IH].
Qed.

Lemma lw_pieces_outside : forall F W x, lw_piecesA F W ->
  ~ (ac_fr F + A_FK_LOC <= x < V_A F) ->
  ~ (shadow_of (ac_fr F) + A_FK_LSH_LO <= x < shadow_of (ac_fr F) + A_FK_LSH_HI) -> outside W x.
Proof.
  intros F W x LP H1 H2. induction LP as [|[lo hi] W' Hiv LP' IH]; cbn [outside]; [exact I|].
  split; [cbn [fst snd] in Hiv; lia| exact IH].
Qed.

Section AInlLwA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (* A8_axA's Section hypotheses that the close reads (the same words) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.

  (** A_csiteA.minvo_close_csA over the second footprint: the opened invariant, its witnesses kept, across the
      footprint of an arm that writes its locals (A_minvA.minvc_close_armGA's lines without the three witnesses) *)
  Lemma minvo_close_armLA : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmLA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo librep hp AI glob_shzA F RNG d' s' m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK MU WM WA0 SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    assert (WA : warmGA true F W S) by exact WA0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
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
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** THE STATEMENT's PROOF *)
  Lemma lw_close : lw_close_stmt librep hp AI glob_shzA.
  Proof.
    unfold lw_close_stmt.
    intros win F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv W WIN AX AOK MI' MU WM LP.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
    set (fs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf) in *.
    assert (FS : 1128 <= fs) by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    pose proof (lw_pieces_warmLA F W LP) as WA.
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    (* every heap block of the invariant: apart from the fake frame, and app memory *)
    assert (BF : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                 (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + fs <= ab3_addr b)
                 /\ ((AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2147446784)
                     \/ (17594333495296 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP))
                 /\ 1 <= ab3_size b).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m _ HP Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      unfold ab3_addr, ab3_size in *. cbn in D, R1, R2 |- *. subst fs. split; [lia| split; [exact R1| exact R2]]. }
    (* the pieces against a block *)
    assert (BD : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) -> disjoint_from W (ab3_addr b) (ab3_size b)).
    { intros b Hb. destruct (BF b Hb) as (B1 & B2 & B3).
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (FRM' : rw_cells psegs m' sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|].
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|].
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div.
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, SHB; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (SCR' : scratch_okA m' d (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| reflexivity| exact MU| exact WM| | | | |];
        try (apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
             Z.div_mod_to_equations; lia).
      intros b Hb. apply BD. apply in_or_app; right; apply in_or_app; left; exact Hb. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, VSIZE, amem_rng, A_V_SIZE, HIGHMEM_LO, SHB in *;
        rewrite ?SHE, ?VE in *; Z.div_mod_to_equations; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG d s m' c (pre ++ LA2) LBL errv).
    { eapply minvo_close_armLA with (d := d) (m := m) (W := W) (S := []) (c := c); try eassumption; try reflexivity. }
    assert (PV : presFA AI F win m m').
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdA.presFA_win_mono AI F (winArmA F) win m m' WIN).
      eapply presF_armLA; eassumption. }
    assert (LR2' : librep m' d2 ps LA2 LBL).
    { apply (LR_FRAME m m' d2 ps LA2 LBL LR2); [| exact ABO2].
      intros a Ha HA. split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia.
      assert (INL : forall b, In b (ac_lb F ++ LA2 ++ LBL) -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL)).
      { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [X|X]; [left; exact X| right].
        apply in_app_or in X. apply in_or_app. destruct X as [X|X]; [left; apply in_or_app; right; exact X| right; exact X]. }
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - destruct (BF b (INL _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hb)))))) as (B1 & B2 & B3).
        apply (lw_pieces_outside F W a LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
          Z.div_mod_to_equations; lia.
      - destruct (BF b (INL _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ Hb)))))))
          as (B1 & B2 & B3).
        apply (lw_pieces_outside F W a LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
          Z.div_mod_to_equations; lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd.
        apply (lw_pieces_outside F W a LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
          Z.div_mod_to_equations; lia.
      - assert (HB : exists b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply INL;
            apply in_or_app; right; apply in_or_app; [right; exact Hb| left; apply In_lib_arenaA; exact Hb]. }
        destruct HB as (b & Hb & Hr). destruct (BF b Hb) as (B1 & B2 & B3).
        apply (lw_pieces_outside F W _ LP); rewrite !shadow_of_div; unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, SHB;
          rewrite ?SHE, ?VE; Z.div_mod_to_equations; lia. }
    assert (NK : nkeepA pre m m').
    { apply (nkeep_munchA pre W m m' MU WM). intros b Hb.
      assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb).
      destruct (BF b Hb') as (B1 & B2 & B3). split; [lia|]. split; [lia|]. exact (BD b Hb'). }
    split.
    - split; [exact MO'|]. split; [exact FRM'|]. split; [exact FSZ|]. split; [exact SPL4|].
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PV]. }
      split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
      split; [exact MF|]. split; [exact DI|]. split; [exact PWS|].
      split; [exact LR2'| exact ABO2].
    - exact (conj NK PV).
  Qed.

  (** r2 (ADDED; the lead's        (3) on the board,       ): THE SAME CLOSE OVER THE PLAIN OPENED INVARIANT, for a top
      that writes a local before it has a phase invariant (or never builds one): the invariant at the same model
      state and VM record, its witnesses kept, and the arm-level preservation over the contract's window. The
      material is       's A7_getdictA r0 [minvo_lw7]; the lines are [lw_close]'s. [minvc_lwA]: the closed form. *)
  Lemma minvo_lwA : forall F RNG (d : DS) s (m m' : mem) (c : vmc) LA LBL errv (W : list (Z * Z)),
    actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> lw_piecesA F W ->
    MemInvAo librep hp AI glob_shzA F RNG d s m' c LA LBL errv /\ presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv W AOK MO0 MU WM MI' LP.
    pose proof MO0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                       & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
    set (fs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf) in *.
    assert (FS : 1128 <= fs) by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    pose proof (lw_pieces_warmLA F W LP) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    (* every heap block of the invariant: apart from the fake frame, and app memory *)
    assert (BF : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                 (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + fs <= ab3_addr b)
                 /\ ((AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2147446784)
                     \/ (17594333495296 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP))
                 /\ 1 <= ab3_size b).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      unfold ab3_addr, ab3_size in *. cbn in D, R1, R2 |- *. subst fs. split; [lia| split; [exact R1| exact R2]]. }
    (* the pieces against a block *)
    assert (BD : forall b, In b (ac_lb F ++ LA ++ LBL) -> disjoint_from W (ab3_addr b) (ab3_size b)).
    { intros b Hb. destruct (BF b Hb) as (B1 & B2 & B3).
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|].
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
        apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div.
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, SHB; rewrite ?SHE, ?VE;
        Z.div_mod_to_equations; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| reflexivity| exact MU| exact WM| | | | |];
        try (apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI; rewrite ?SHE, ?VE;
             Z.div_mod_to_equations; lia).
      intros b Hb. apply BD. apply in_or_app; right; apply in_or_app; left; exact Hb. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply (lw_pieces_disjoint F W _ _ LP); unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, VSIZE, amem_rng, A_V_SIZE, HIGHMEM_LO, SHB in *;
        rewrite ?SHE, ?VE in *; Z.div_mod_to_equations; lia. }
    split.
    - eapply minvo_close_armLA with (d := d) (m := m) (W := W) (S := []) (c := c); try eassumption; try reflexivity.
    - eapply presF_armLA; eassumption.
  Qed.

  Lemma minvc_lwA : forall F RNG (d : DS) s (m m' : mem) (c : vmc) LA LBL errv (W : list (Z * Z)),
    actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> lw_piecesA F W ->
    MemInvAc librep hp AI glob_shzA F RNG d s m' c /\ presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv W AOK MO MU WM MI' LP.
    destruct (minvo_lwA F RNG d s m m' c LA LBL errv W AOK MO MU WM MI' LP) as [MO' PR].
    split; [| exact PR].
    apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m' c)). exists LA, LBL, errv. exact MO'.
  Qed.
End AInlLwA.

(* ===================================================================== *)
(** * r1 (ADDED; nothing above differs from r0b 193c89a5): THE LOCALS ACROSS A SITE *)
(* ===================================================================== *)
(** Inside an arm the locals and their shadow lie in the contract's window, so the invariant's kept-since fact over
    that window says nothing of them. Across a SITE (a call that the kit states at V's window: stage_bytes, a note,
    a report, keep, a library call) the arm re-bases at V's window first (A_inlrdS statements 9 and 10); the site
    then keeps every client address outside V, and the locals and their shadow are such addresses (they lie in
    target_run's fake frame below V). [lw_keepVA] is that step for ANY cells there: a local's value, a shadow byte
    the arm has unpoisoned. (      's ASpKitS.afk_keepVA is the same fact for the contract's [afkA], the
    between-arms pattern; this one serves the middle of an arm, where that pattern does not hold.) *)
Section AInlLwK.
  Context {rc : runConstT}.

  Lemma lw_keepVA : forall AI (F : actxA) (ma mb : mem) (A : Z) (cs : list cell),
    actx_siteA F -> presFA AI F (winVA F) ma mb -> rw_cells psegs ma A cs ->
    (ac_fr F + A_FK_LOC <= A /\ A + Z.of_nat (cells_size cs) <= V_A F)
    \/ (shadow_of (ac_fr F) + A_FK_LSH_LO <= A
        /\ A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + A_FK_LSH_HI) ->
    rw_cells psegs mb A cs.
  Proof.
    intros AI F ma mb A cs AOK PR CS H.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact CS|]. intros a Ha.
    destruct H as [[H1 H2]|[H1 H2]].
    - refine (proj1 (PR a _ _)); [lia|]. right. right. left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
      split; [lia|]. unfold winVA. lia.
    - refine (proj1 (PR a _ _)).
      + rewrite SHF0 in *. unfold SHB in *. clear - Ha H1 H2 FKF AH VSZ. Z.div_mod_to_equations. lia.
      + right. right. right. right.
        exists (ac_fr F + 8 * (a - shadow_of (ac_fr F))).
        assert (EQS : shadow_of (ac_fr F + 8 * (a - shadow_of (ac_fr F))) = a).
        { rewrite (shadow_of_div (ac_fr F + 8 * (a - shadow_of (ac_fr F)))).
          clear - Ha H1 H2 FR32 SHF0. Z.div_mod_to_equations. lia. }
        split; [right; eexists; split; [exact INF|]|].
        * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
          clear - Ha H1 H2 VSZ. lia.
        * split; [unfold winVA; rewrite VE; clear - Ha H1 H2; lia| symmetry; exact EQS].
  Qed.
End AInlLwK.

(* ===================================================================== *)
(** * r2 (ADDED; nothing of r1 865bd9d3 differs but the two lemmas added before [End AInlLwA]): ONE LOCAL OUT OF afkA,
      AND THE LOCALS POINT BY POINT ACROSS A SITE (the lead's        (3) on the board,       )                        *)
(* ===================================================================== *)
(** Between two arms the contract gives the arms' locals as ONE junk run and their shadow as the prologue's pattern
    ([ArmStmtA.afkA]). An arm with a local takes that local and its shadow byte out ([afk_splitA]), carries the rest
    ([loc_restA]) across its own steps ([loc_rest_agreeA], [loc_rest_lwA]: a write into the local, its shadow byte or
    V; [loc_rest_keepVA]: a site at V's window), and puts the two back before the arm's exit ([afk_joinA]).
    The local is named by three numbers: [o] = its offset in the locals (its address is ac_fr F + 32 + o), [n] = its
    bytes, [k] = the index of its shadow byte in the locals' shadow (its address is shadow_of (ac_fr F) + 4 + k);
    [v] is that byte between two arms (A_FKLOC_SHPAT at k: -8, out of scope).
    The material is       's A7_getdictA r0 ([gd_rest7], [afk_split7], [afk_join7], [gd_rest_agree7], [loc_keepV7]),
    which had them for dlen (o = 128, n = 4, k = 16); here they are stated for any local. The contract's [afkA]
    itself across a site is       's ASpKitS.afk_keepVA; [loc_keepVA] is its pointwise form. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.

Lemma c1_cells_sizeA : forall vs : list Z, cells_size (map (fun v => C1 (Z_to_bv 8 v)) vs) = length vs.
Proof. induction vs as [|v vs IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. reflexivity. Qed.

Lemma fkloc_firstn_sizeA : forall k, (k <= 56)%nat -> cells_size (firstn k fkloc_shcells) = k.
Proof.
  intros k K. unfold fkloc_shcells. rewrite firstn_map, c1_cells_sizeA, firstn_length.
  change (length A_FKLOC_SHPAT) with 56%nat. lia.
Qed.

Lemma fkloc_skipn_sizeA : forall k, (k <= 56)%nat -> cells_size (skipn k fkloc_shcells) = (56 - k)%nat.
Proof.
  intros k K. unfold fkloc_shcells. rewrite skipn_map, c1_cells_sizeA, skipn_length.
  change (length A_FKLOC_SHPAT) with 56%nat. reflexivity.
Qed.

Lemma nth_split3A : forall (T : Type) (l : list T) (k : nat) (c : T), nth_error l k = Some c ->
  l = firstn k l ++ c :: skipn (S k) l.
Proof.
  intros T l. induction l as [|x l IH]; intros [|k] c H; cbn in H; try discriminate.
  - inversion H; subst. reflexivity.
  - change (x :: l = x :: (firstn k l ++ c :: skipn (S k) l)). f_equal. apply IH. exact H.
Qed.

Lemma fkloc_nthA : forall k v, nth_error A_FKLOC_SHPAT k = Some v ->
  (k < 56)%nat /\ fkloc_shcells = firstn k fkloc_shcells ++ C1 (Z_to_bv 8 v) :: skipn (S k) fkloc_shcells.
Proof.
  intros k v NTH.
  pose proof (proj1 (nth_error_Some A_FKLOC_SHPAT k) ltac:(rewrite NTH; discriminate)) as K.
  change (length A_FKLOC_SHPAT) with 56%nat in K.
  split; [exact K|]. apply nth_split3A. unfold fkloc_shcells. rewrite nth_error_map, NTH. reflexivity.
Qed.

Section AInlLwL.
  Context {rc : runConstT}.
  #[local] Abbreviation RKapp := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.

  Lemma rw_cells_atA : forall (m : mem) A A' cs, rw_cells psegs m A cs -> A = A' -> rw_cells psegs m A' cs.
  Proof. intros m A A' cs H E. rewrite <- E. exact H. Qed.

  (** the arms' locals but one, and the locals' shadow cells but that local's byte *)
  Definition loc_restA (FB : Z) (o n k : nat) (m : mem) : Prop :=
    (exists ja : list byte, rw_cells psegs m (FB + A_FK_LOC) [CB o ja])
    /\ (exists jb : list byte, rw_cells psegs m (FB + A_FK_LOC + Z.of_nat (o + n)) [CB (A_FK_LOCSZ - o - n) jb])
    /\ rw_cells psegs m (shadow_of FB + 4) (firstn k fkloc_shcells)
    /\ rw_cells psegs m (shadow_of FB + 4 + Z.of_nat (S k)) (skipn (S k) fkloc_shcells).

  (** afkA, split at one local and its shadow byte *)
  Lemma afk_splitA : forall (F : actxA) (m : mem) (o n k : nat) (v : Z),
    (o + n <= A_FK_LOCSZ)%nat -> nth_error A_FKLOC_SHPAT k = Some v -> afkA F m ->
    loc_restA (ac_fr F) o n k m
    /\ (exists j : list byte, rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat o) [CB n j])
    /\ rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat k) [C1 (Z_to_bv 8 v)].
  Proof.
    intros F m o n k v ON NTH ((bs & LOC) & SH).
    destruct (fkloc_nthA k v NTH) as [K SPL].
    pose proof (fkloc_firstn_sizeA k ltac:(lia)) as CSK.
    assert (HS : sum_nat [o; n; (A_FK_LOCSZ - o - n)%nat] = A_FK_LOCSZ) by (cbn [sum_nat]; lia).
    pose proof (rw_cells_split_CB psegs m (ac_fr F + A_FK_LOC) [] A_FK_LOCSZ bs [] _ LOC HS) as L3.
    cbn [mk_CB_cells app] in L3.
    assert (SH' : rw_cells psegs m (shadow_of (ac_fr F) + 4)
                    (firstn k fkloc_shcells ++ C1 (Z_to_bv 8 v) :: skipn (S k) fkloc_shcells))
      by (rewrite <- SPL; exact SH).
    pose proof (proj1 (RKapp psegs m _ (firstn k fkloc_shcells) (C1 (Z_to_bv 8 v) :: skipn (S k) fkloc_shcells)) SH')
      as [SA SR].
    pose proof (proj1 (RKapp psegs m _ [C1 (Z_to_bv 8 v)] (skipn (S k) fkloc_shcells)) SR) as [S20 SB].
    lazymatch type of L3 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: nil) =>
      pose proof (proj1 (RKapp psegs m (ac_fr F + A_FK_LOC) [c1] [c2; c3]) L3) as [RA RB];
      pose proof (proj1 (RKapp psegs m _ [c2] [c3]) RB) as [RC RD]
    end.
    split; [split; [eexists; exact RA|]; split; [|split; [exact SA|]]|split].
    - eexists. refine (rw_cells_atA m _ _ _ RD _). cbn [cells_size csize]. lia.
    - refine (rw_cells_atA m _ _ _ SB _). rewrite CSK. cbn [cells_size csize]. lia.
    - eexists. refine (rw_cells_atA m _ _ _ RC _). cbn [cells_size csize]. lia.
    - refine (rw_cells_atA m _ _ _ S20 _). rewrite CSK. reflexivity.
  Qed.

  (** and joined again: the local's bytes (any cells of its size) and its shadow byte back at the pattern's value *)
  Lemma afk_joinA : forall (F : actxA) (m : mem) (o n k : nat) (v : Z) (cs : list cell),
    (o + n <= A_FK_LOCSZ)%nat -> nth_error A_FKLOC_SHPAT k = Some v -> cells_size cs = n ->
    loc_restA (ac_fr F) o n k m -> rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat o) cs ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat k) [C1 (Z_to_bv 8 v)] -> afkA F m.
  Proof.
    intros F m o n k v cs ON NTH CSn ((ja & RA) & (jb & RB) & SA & SB) DL S20.
    destruct (fkloc_nthA k v NTH) as [K SPL].
    pose proof (fkloc_firstn_sizeA k ltac:(lia)) as CSK.
    unfold afkA. split.
    - assert (H3 : rw_cells psegs m (ac_fr F + A_FK_LOC) ([CB o ja] ++ cs ++ [CB (A_FK_LOCSZ - o - n) jb])).
      { refine (proj2 (RKapp psegs m _ [CB o ja] (cs ++ [CB (A_FK_LOCSZ - o - n) jb])) (conj RA _)).
        refine (proj2 (RKapp psegs m _ cs [CB (A_FK_LOCSZ - o - n) jb]) (conj _ _)).
        + refine (rw_cells_atA m _ _ _ DL _). cbn [cells_size csize]. lia.
        + refine (rw_cells_atA m _ _ _ RB _). cbn [cells_size csize]. lia. }
      assert (ESZ : cells_size ([CB o ja] ++ cs ++ [CB (A_FK_LOCSZ - o - n) jb]) = A_FK_LOCSZ).
      { rewrite !cells_size_app. cbn [cells_size csize]. lia. }
      assert (H3' : rw_cells psegs m (ac_fr F + A_FK_LOC)
                      ([] ++ ([CB o ja] ++ cs ++ [CB (A_FK_LOCSZ - o - n) jb]) ++ []))
        by (rewrite app_nil_r; exact H3).
      pose proof (rw_cells_merge psegs m _ [] _ [] H3') as X0.
      rewrite ESZ in X0. cbn [app] in X0. eexists. exact X0.
    - assert (S3 : rw_cells psegs m (shadow_of (ac_fr F) + 4)
                     (firstn k fkloc_shcells ++ C1 (Z_to_bv 8 v) :: skipn (S k) fkloc_shcells)).
      { refine (proj2 (RKapp psegs m _ (firstn k fkloc_shcells) (C1 (Z_to_bv 8 v) :: skipn (S k) fkloc_shcells))
                  (conj SA _)).
        refine (proj2 (RKapp psegs m _ [C1 (Z_to_bv 8 v)] (skipn (S k) fkloc_shcells)) (conj _ _)).
        + refine (rw_cells_atA m _ _ _ S20 _). rewrite CSK. reflexivity.
        + refine (rw_cells_atA m _ _ _ SB _). rewrite CSK. cbn [cells_size csize]. lia. }
      rewrite <- SPL in S3. exact S3.
  Qed.

  (** the rest rides any step that leaves its four runs alone *)
  Lemma loc_rest_agreeA : forall FB (o n k : nat) (m m' : mem), (o + n <= A_FK_LOCSZ)%nat -> (k < 56)%nat ->
    loc_restA FB o n k m ->
    (forall a, (FB + A_FK_LOC <= a < FB + A_FK_LOC + Z.of_nat o
                \/ FB + A_FK_LOC + Z.of_nat (o + n) <= a < FB + A_FK_LOC + Z.of_nat A_FK_LOCSZ
                \/ shadow_of FB + 4 <= a < shadow_of FB + 4 + Z.of_nat k
                \/ shadow_of FB + 4 + Z.of_nat (S k) <= a < shadow_of FB + 60) ->
       m' (Mem.wa a) = m (Mem.wa a)) ->
    loc_restA FB o n k m'.
  Proof.
    intros FB o n k m m' ON K ((ja & RA) & (jb & RB) & SA & SB) EQ.
    pose proof (fkloc_firstn_sizeA k ltac:(lia)) as C1s. pose proof (fkloc_skipn_sizeA (S k) ltac:(lia)) as C2s.
    split.
    { exists ja. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact RA|]. intros a Ha.
      cbn [cells_size csize] in Ha. apply EQ. lia. }
    split.
    { exists jb. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact RB|]. intros a Ha.
      cbn [cells_size csize] in Ha. apply EQ. lia. }
    split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact SA|]. intros a Ha.
      rewrite C1s in Ha. apply EQ. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact SB|]. intros a Ha.
      rewrite C2s in Ha. apply EQ. lia.
  Qed.

  (** the arms' locals and their shadow, point by point, across a site at V's window (the pointwise form of
      ASpKitS.afk_keepVA; [lw_keepVA] above is its cells form) *)
  Lemma loc_keepVA : forall AI (F : actxA) (ma mb : mem) (a : Z),
    actx_siteA F -> presFA AI F (winVA F) ma mb ->
    (ac_fr F + A_FK_LOC <= a < V_A F
     \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
    mb (Mem.wa a) = ma (Mem.wa a).
  Proof.
    intros AI F ma mb a AOK PR H.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI in H.
    destruct H as [H|H].
    - refine (proj1 (PR a _ _)); [lia|]. right. right. left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
      split; [lia|]. unfold winVA. lia.
    - refine (proj1 (PR a _ _)).
      + rewrite SHF0 in *. unfold SHB in *. clear - H FKF AH VSZ. Z.div_mod_to_equations. lia.
      + right. right. right. right.
        exists (ac_fr F + 8 * (a - shadow_of (ac_fr F))).
        assert (EQS : shadow_of (ac_fr F + 8 * (a - shadow_of (ac_fr F))) = a).
        { rewrite (shadow_of_div (ac_fr F + 8 * (a - shadow_of (ac_fr F)))).
          clear - H FR32 SHF0. Z.div_mod_to_equations. lia. }
        split; [right; eexists; split; [exact INF|]|].
        * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
          clear - H VSZ. lia.
        * split; [unfold winVA; rewrite VE; clear - H; lia| symmetry; exact EQS].
  Qed.

  (** the rest across a site at V's window *)
  Lemma loc_rest_keepVA : forall AI (F : actxA) (o n k : nat) (ma mb : mem),
    actx_siteA F -> (o + n <= A_FK_LOCSZ)%nat -> (k < 56)%nat -> presFA AI F (winVA F) ma mb ->
    loc_restA (ac_fr F) o n k ma -> loc_restA (ac_fr F) o n k mb.
  Proof.
    intros AI F o n k ma mb AOK ON K PR R. apply (loc_rest_agreeA (ac_fr F) o n k ma mb ON K R).
    intros a Ha. apply (loc_keepVA AI F ma mb a AOK PR).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LSZ : Z.of_nat A_FK_LOCSZ = 448) by reflexivity.
    unfold A_FK_LOC in Ha. unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI. lia.
  Qed.

  (** the rest across a step of the arm that writes only inside the local, its shadow byte, or V *)
  Lemma loc_rest_lwA : forall (F : actxA) (o n k : nat) (m m' : mem) (W : list (Z * Z)),
    actx_siteA F -> (o + n <= A_FK_LOCSZ)%nat -> (k < 56)%nat -> munch W m m' ->
    Forall (fun iv : Z * Z =>
              (ac_fr F + A_FK_LOC + Z.of_nat o <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (o + n))
              \/ (shadow_of (ac_fr F) + 4 + Z.of_nat k <= fst iv
                  /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S k))
              \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W ->
    loc_restA (ac_fr F) o n k m -> loc_restA (ac_fr F) o n k m'.
  Proof.
    intros F o n k m m' W AOK ON K MU LP R. apply (loc_rest_agreeA (ac_fr F) o n k m m' ON K R).
    intros a Ha.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LSZ : Z.of_nat A_FK_LOCSZ = 448) by reflexivity.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    apply MU. rewrite Mem.wa_unsigned.
    2: { rewrite SHF0 in Ha. unfold SHB, A_FK_LOC in *. clear - Ha FKF AH AL VSZ LSZ K ON. Z.div_mod_to_equations. lia. }
    clear MU R. induction LP as [|[lo hi] W' Hiv LP' IH]; cbn [outside]; [exact I|].
    split; [| exact IH]. cbn [fst snd] in Hiv.
    rewrite SHF0 in Ha, Hiv. unfold SHB, A_FK_LOC, A_V_SIZE in *.
    clear - Ha Hiv FKF AH AL VSZ LSZ K ON VE. Z.div_mod_to_equations. lia.
  Qed.
End AInlLwL.

(* ===================================================================== *)
(** * r3 (ADDED; r2          stands word for word above): TWO LOCALS OUT OF afkA AT ONCE                             *)
(* ===================================================================== *)
(**       's ask for arm 4 (pend and bits are both in scope across deflatePending): the r2 part for ONE local, for
    two locals (o1, n1, k1) and (o2, n2, k2) with local 1 before local 2 in the locals (o1 + n1 <= o2) and in the
    shadow (k1 < k2). [afk_split2A] / [afk_join2A] stand on r2's one-local pair (local 1 first, then local 2 out of
    the rest's second run). The keeps are r2's three, with the same proofs. *)
Lemma nth_error_skipnA : forall (T : Type) (l : list T) (n i : nat), nth_error (skipn n l) i = nth_error l (n + i).
Proof.
  intros T l n. revert l. induction n as [|n IH]; intros l i; [reflexivity|].
  destruct l as [|x l]; [destruct i; reflexivity|]. exact (IH l i).
Qed.

Lemma skipn_skipnA : forall (T : Type) (l : list T) (a b : nat), skipn a (skipn b l) = skipn (b + a) l.
Proof.
  intros T l a b. revert l. induction b as [|b IH]; intros l; [reflexivity|].
  destruct l as [|x l]; [destruct a; reflexivity|]. exact (IH l).
Qed.

Lemma fkloc_mid_sizeA : forall a j, (a + j <= 56)%nat -> cells_size (firstn j (skipn a fkloc_shcells)) = j.
Proof.
  intros a j H. unfold fkloc_shcells. rewrite skipn_map, firstn_map, c1_cells_sizeA, firstn_length, skipn_length.
  change (length A_FKLOC_SHPAT) with 56%nat. lia.
Qed.

Lemma fkloc_nth_cellA : forall k v, nth_error A_FKLOC_SHPAT k = Some v ->
  nth_error fkloc_shcells k = Some (C1 (Z_to_bv 8 v)).
Proof. intros k v NTH. unfold fkloc_shcells. rewrite nth_error_map, NTH. reflexivity. Qed.

Section AInlLwL2.
  Context {rc : runConstT}.
  #[local] Abbreviation RKapp2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
  #[local] Abbreviation RAgr2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA.

  (** the arms' locals but two, and the locals' shadow cells but those two locals' bytes *)
  Definition loc_rest2A (FB : Z) (o1 n1 k1 o2 n2 k2 : nat) (m : mem) : Prop :=
    (exists ja : list byte, rw_cells psegs m (FB + A_FK_LOC) [CB o1 ja])
    /\ (exists jb : list byte, rw_cells psegs m (FB + A_FK_LOC + Z.of_nat (o1 + n1)) [CB (o2 - o1 - n1) jb])
    /\ (exists jc : list byte, rw_cells psegs m (FB + A_FK_LOC + Z.of_nat (o2 + n2)) [CB (A_FK_LOCSZ - o2 - n2) jc])
    /\ rw_cells psegs m (shadow_of FB + 4) (firstn k1 fkloc_shcells)
    /\ rw_cells psegs m (shadow_of FB + 4 + Z.of_nat (S k1)) (firstn (k2 - S k1) (skipn (S k1) fkloc_shcells))
    /\ rw_cells psegs m (shadow_of FB + 4 + Z.of_nat (S k2)) (skipn (S k2) fkloc_shcells).

  (** afkA, split at two locals and their shadow bytes *)
  Lemma afk_split2A : forall (F : actxA) (m : mem) (o1 n1 k1 o2 n2 k2 : nat) (v1 v2 : Z),
    (o1 + n1 <= o2)%nat -> (o2 + n2 <= A_FK_LOCSZ)%nat -> (k1 < k2)%nat ->
    nth_error A_FKLOC_SHPAT k1 = Some v1 -> nth_error A_FKLOC_SHPAT k2 = Some v2 -> afkA F m ->
    loc_rest2A (ac_fr F) o1 n1 k1 o2 n2 k2 m
    /\ (exists j1 : list byte, rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat o1) [CB n1 j1])
    /\ (exists j2 : list byte, rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat o2) [CB n2 j2])
    /\ rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat k1) [C1 (Z_to_bv 8 v1)]
    /\ rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat k2) [C1 (Z_to_bv 8 v2)].
  Proof.
    intros F m o1 n1 k1 o2 n2 k2 v1 v2 O12 O2 K12 NTH1 NTH2 AFK.
    destruct (fkloc_nthA k2 v2 NTH2) as [K2 _].
    destruct (afk_splitA F m o1 n1 k1 v1 ltac:(lia) NTH1 AFK) as (((ja & RA) & (jb & RB) & SA & SB) & L1 & SH1).
    (* the bytes after local 1, split at local 2 *)
    assert (HS : sum_nat [(o2 - o1 - n1)%nat; n2; (A_FK_LOCSZ - o2 - n2)%nat] = (A_FK_LOCSZ - o1 - n1)%nat)
      by (cbn [sum_nat]; lia).
    pose proof (rw_cells_split_CB psegs m (ac_fr F + A_FK_LOC + Z.of_nat (o1 + n1)) [] _ jb [] _ RB HS) as L3.
    cbn [mk_CB_cells app] in L3.
    lazymatch type of L3 with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: nil) =>
      pose proof (proj1 (RKapp2 psegs m _ [c1] [c2; c3]) L3) as [RM RB2];
      pose proof (proj1 (RKapp2 psegs m _ [c2] [c3]) RB2) as [RC RD]
    end.
    (* the shadow cells after local 1's byte, split at local 2's byte *)
    set (j := (k2 - S k1)%nat).
    assert (NTHj : nth_error (skipn (S k1) fkloc_shcells) j = Some (C1 (Z_to_bv 8 v2))).
    { rewrite nth_error_skipnA. replace (S k1 + j)%nat with k2 by (unfold j; lia). exact (fkloc_nth_cellA k2 v2 NTH2). }
    pose proof (nth_split3A _ _ _ _ NTHj) as SPL.
    rewrite skipn_skipnA in SPL. replace (S k1 + S j)%nat with (S k2) in SPL by (unfold j; lia).
    assert (SB' : rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat (S k1))
                    (firstn j (skipn (S k1) fkloc_shcells) ++ C1 (Z_to_bv 8 v2) :: skipn (S k2) fkloc_shcells))
      by (rewrite <- SPL; exact SB).
    pose proof (proj1 (RKapp2 psegs m _ (firstn j (skipn (S k1) fkloc_shcells))
                         (C1 (Z_to_bv 8 v2) :: skipn (S k2) fkloc_shcells)) SB') as [SM SR].
    pose proof (proj1 (RKapp2 psegs m _ [C1 (Z_to_bv 8 v2)] (skipn (S k2) fkloc_shcells)) SR) as [S2 SE].
    pose proof (fkloc_mid_sizeA (S k1) j ltac:(unfold j; lia)) as CSJ.
    split.
    { split; [eexists; exact RA|]. split; [eexists; exact RM|].
      split; [eexists; refine (rw_cells_atA m _ _ _ RD _); cbn [cells_size csize]; lia|].
      split; [exact SA|]. split; [exact SM|].
      refine (rw_cells_atA m _ _ _ SE _). rewrite CSJ. cbn [cells_size csize]. unfold j. lia. }
    split; [exact L1|].
    split; [eexists; refine (rw_cells_atA m _ _ _ RC _); cbn [cells_size csize]; lia|].
    split; [exact SH1|].
    refine (rw_cells_atA m _ _ _ S2 _). rewrite CSJ. unfold j. lia.
  Qed.

  (** and joined again: each local's bytes as any cells of its size, the two shadow bytes at the pattern's values *)
  Lemma afk_join2A : forall (F : actxA) (m : mem) (o1 n1 k1 o2 n2 k2 : nat) (v1 v2 : Z) (cs1 cs2 : list cell),
    (o1 + n1 <= o2)%nat -> (o2 + n2 <= A_FK_LOCSZ)%nat -> (k1 < k2)%nat ->
    nth_error A_FKLOC_SHPAT k1 = Some v1 -> nth_error A_FKLOC_SHPAT k2 = Some v2 ->
    cells_size cs1 = n1 -> cells_size cs2 = n2 ->
    loc_rest2A (ac_fr F) o1 n1 k1 o2 n2 k2 m ->
    rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat o1) cs1 ->
    rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat o2) cs2 ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat k1) [C1 (Z_to_bv 8 v1)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat k2) [C1 (Z_to_bv 8 v2)] -> afkA F m.
  Proof.
    intros F m o1 n1 k1 o2 n2 k2 v1 v2 cs1 cs2 O12 O2 K12 NTH1 NTH2 CS1 CS2
           ((ja & RA) & (jb & RM) & (jc & RD) & SA & SM & SE) L1 L2 SH1 SH2.
    destruct (fkloc_nthA k2 v2 NTH2) as [K2 _].
    set (j := (k2 - S k1)%nat) in *.
    pose proof (fkloc_mid_sizeA (S k1) j ltac:(unfold j; lia)) as CSJ.
    assert (NTHj : nth_error (skipn (S k1) fkloc_shcells) j = Some (C1 (Z_to_bv 8 v2))).
    { rewrite nth_error_skipnA. replace (S k1 + j)%nat with k2 by (unfold j; lia). exact (fkloc_nth_cellA k2 v2 NTH2). }
    pose proof (nth_split3A _ _ _ _ NTHj) as SPL.
    rewrite skipn_skipnA in SPL. replace (S k1 + S j)%nat with (S k2) in SPL by (unfold j; lia).
    apply (afk_joinA F m o1 n1 k1 v1 cs1 ltac:(lia) NTH1 CS1); [| exact L1| exact SH1].
    split; [exists ja; exact RA|].
    split.
    - (* the bytes after local 1, merged over local 2 *)
      assert (H3 : rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat (o1 + n1))
                     ([CB (o2 - o1 - n1) jb] ++ cs2 ++ [CB (A_FK_LOCSZ - o2 - n2) jc])).
      { refine (proj2 (RKapp2 psegs m _ [CB (o2 - o1 - n1) jb] (cs2 ++ [CB (A_FK_LOCSZ - o2 - n2) jc])) (conj RM _)).
        refine (proj2 (RKapp2 psegs m _ cs2 [CB (A_FK_LOCSZ - o2 - n2) jc]) (conj _ _)).
        + refine (rw_cells_atA m _ _ _ L2 _). cbn [cells_size csize]. lia.
        + refine (rw_cells_atA m _ _ _ RD _). cbn [cells_size csize]. lia. }
      assert (ESZ : cells_size ([CB (o2 - o1 - n1) jb] ++ cs2 ++ [CB (A_FK_LOCSZ - o2 - n2) jc])
                    = (A_FK_LOCSZ - o1 - n1)%nat).
      { rewrite !cells_size_app. cbn [cells_size csize]. lia. }
      assert (H3' : rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat (o1 + n1))
                      ([] ++ ([CB (o2 - o1 - n1) jb] ++ cs2 ++ [CB (A_FK_LOCSZ - o2 - n2) jc]) ++ []))
        by (rewrite app_nil_r; exact H3).
      pose proof (rw_cells_merge psegs m _ [] _ [] H3') as X0.
      rewrite ESZ in X0. cbn [app] in X0. eexists. exact X0.
    - split; [exact SA|].
      rewrite SPL.
      refine (proj2 (RKapp2 psegs m _ (firstn j (skipn (S k1) fkloc_shcells))
                       (C1 (Z_to_bv 8 v2) :: skipn (S k2) fkloc_shcells)) (conj SM _)).
      refine (proj2 (RKapp2 psegs m _ [C1 (Z_to_bv 8 v2)] (skipn (S k2) fkloc_shcells)) (conj _ _)).
      + refine (rw_cells_atA m _ _ _ SH2 _). rewrite CSJ. unfold j. lia.
      + refine (rw_cells_atA m _ _ _ SE _). rewrite CSJ. cbn [cells_size csize]. unfold j. lia.
  Qed.

  (** the rest rides any step that leaves its six runs alone *)
  Lemma loc_rest2_agreeA : forall FB (o1 n1 k1 o2 n2 k2 : nat) (m m' : mem),
    (o1 + n1 <= o2)%nat -> (o2 + n2 <= A_FK_LOCSZ)%nat -> (k1 < k2)%nat -> (k2 < 56)%nat ->
    loc_rest2A FB o1 n1 k1 o2 n2 k2 m ->
    (forall a, (FB + A_FK_LOC <= a < FB + A_FK_LOC + Z.of_nat o1
                \/ FB + A_FK_LOC + Z.of_nat (o1 + n1) <= a < FB + A_FK_LOC + Z.of_nat o2
                \/ FB + A_FK_LOC + Z.of_nat (o2 + n2) <= a < FB + A_FK_LOC + Z.of_nat A_FK_LOCSZ
                \/ shadow_of FB + 4 <= a < shadow_of FB + 4 + Z.of_nat k1
                \/ shadow_of FB + 4 + Z.of_nat (S k1) <= a < shadow_of FB + 4 + Z.of_nat k2
                \/ shadow_of FB + 4 + Z.of_nat (S k2) <= a < shadow_of FB + 60) ->
       m' (Mem.wa a) = m (Mem.wa a)) ->
    loc_rest2A FB o1 n1 k1 o2 n2 k2 m'.
  Proof.
    intros FB o1 n1 k1 o2 n2 k2 m m' O12 O2 K12 K2 ((ja & RA) & (jb & RM) & (jc & RD) & SA & SM & SE) EQ.
    pose proof (fkloc_firstn_sizeA k1 ltac:(lia)) as C1s.
    pose proof (fkloc_mid_sizeA (S k1) (k2 - S k1) ltac:(lia)) as C2s.
    pose proof (fkloc_skipn_sizeA (S k2) ltac:(lia)) as C3s.
    split; [exists ja; eapply RAgr2; [exact RA|]; intros a Ha; cbn [cells_size csize] in Ha; apply EQ; lia|].
    split; [exists jb; eapply RAgr2; [exact RM|]; intros a Ha; cbn [cells_size csize] in Ha; apply EQ; lia|].
    split; [exists jc; eapply RAgr2; [exact RD|]; intros a Ha; cbn [cells_size csize] in Ha; apply EQ; lia|].
    split; [eapply RAgr2; [exact SA|]; intros a Ha; rewrite C1s in Ha; apply EQ; lia|].
    split; [eapply RAgr2; [exact SM|]; intros a Ha; rewrite C2s in Ha; apply EQ; lia|].
    eapply RAgr2; [exact SE|]. intros a Ha. rewrite C3s in Ha. apply EQ. lia.
  Qed.

  (** the rest across a site at V's window *)
  Lemma loc_rest2_keepVA : forall AI (F : actxA) (o1 n1 k1 o2 n2 k2 : nat) (ma mb : mem),
    actx_siteA F -> (o1 + n1 <= o2)%nat -> (o2 + n2 <= A_FK_LOCSZ)%nat -> (k1 < k2)%nat -> (k2 < 56)%nat ->
    presFA AI F (winVA F) ma mb ->
    loc_rest2A (ac_fr F) o1 n1 k1 o2 n2 k2 ma -> loc_rest2A (ac_fr F) o1 n1 k1 o2 n2 k2 mb.
  Proof.
    intros AI F o1 n1 k1 o2 n2 k2 ma mb AOK O12 O2 K12 K2 PR R.
    apply (loc_rest2_agreeA (ac_fr F) o1 n1 k1 o2 n2 k2 ma mb O12 O2 K12 K2 R).
    intros a Ha. apply (loc_keepVA AI F ma mb a AOK PR).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LSZ : Z.of_nat A_FK_LOCSZ = 448) by reflexivity.
    unfold A_FK_LOC in Ha. unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI. lia.
  Qed.

  (** the rest across a step of the arm that writes only inside the two locals, their two shadow bytes, or V *)
  Lemma loc_rest2_lwA : forall (F : actxA) (o1 n1 k1 o2 n2 k2 : nat) (m m' : mem) (W : list (Z * Z)),
    actx_siteA F -> (o1 + n1 <= o2)%nat -> (o2 + n2 <= A_FK_LOCSZ)%nat -> (k1 < k2)%nat -> (k2 < 56)%nat ->
    munch W m m' ->
    Forall (fun iv : Z * Z =>
              (ac_fr F + A_FK_LOC + Z.of_nat o1 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (o1 + n1))
              \/ (ac_fr F + A_FK_LOC + Z.of_nat o2 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (o2 + n2))
              \/ (shadow_of (ac_fr F) + 4 + Z.of_nat k1 <= fst iv
                  /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S k1))
              \/ (shadow_of (ac_fr F) + 4 + Z.of_nat k2 <= fst iv
                  /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S k2))
              \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W ->
    loc_rest2A (ac_fr F) o1 n1 k1 o2 n2 k2 m -> loc_rest2A (ac_fr F) o1 n1 k1 o2 n2 k2 m'.
  Proof.
    intros F o1 n1 k1 o2 n2 k2 m m' W AOK O12 O2 K12 K2 MU LP R.
    apply (loc_rest2_agreeA (ac_fr F) o1 n1 k1 o2 n2 k2 m m' O12 O2 K12 K2 R).
    intros a Ha.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (LSZ : Z.of_nat A_FK_LOCSZ = 448) by reflexivity.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    apply MU. rewrite Mem.wa_unsigned.
    2: { rewrite SHF0 in Ha. unfold SHB, A_FK_LOC in *. clear - Ha FKF AH AL VSZ LSZ K12 K2 O12 O2.
         Z.div_mod_to_equations. lia. }
    clear MU R. induction LP as [|[lo hi] W' Hiv LP' IH]; cbn [outside]; [exact I|].
    split; [| exact IH]. cbn [fst snd] in Hiv.
    rewrite SHF0 in Ha, Hiv. unfold SHB, A_FK_LOC, A_V_SIZE in *.
    clear - Ha Hiv FKF AH AL VSZ LSZ K12 K2 O12 O2 VE. Z.div_mod_to_equations. lia.
  Qed.
End AInlLwL2.

(* ===================================================================== *)
(** r4 (ADDED,                  ; nothing above this line changed): where the frames lie, the ride of a local across
    a write set inside V, the frame header's shadow, a heap block's slice (out of arm 1's top and tail, where they
    stood as local lemmas; arm-free)                                       *)
(* ===================================================================== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.

Section AInlLwG.
  Context {rc : runConstT}.

  (** WHERE target_run's FAKE FRAME, ITS LOCALS' SHADOW AND ITS REAL FRAME LIE, from the contract's context and the
      frame equation (the facts an inlined arm's top derives first): the fake frame is app memory; its whole
      [.. , V's end) lies apart from the locals' shadow bytes; the shadow's range; the frame's range; s1's range *)
  Lemma fk_geomA : forall F, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    amem_rng (ac_fr F) 512
    /\ (ac_fr F + 1128 <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= ac_fr F + 32)
    /\ ((AddrA.img_hi / 8 + 2147450880) <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 64 <= 17594333495296
        /\ shadow_of (ac_fr F) + 64 <= ac_lo F)
    /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP)
    /\ (ac_lo F + 130368 <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F).
  Proof.
    intros F AOK ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FWIN AL; lia).
    assert (S1R : ac_lo F + 130368 <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A in ALS; clear - ALO ALS AAB AB47 ESPn AL; lia).
    split; [unfold amem_rng, SHB, HIGHMEM_LO; clear - FWIN AL AH; lia|].
    split; [rewrite SHE; clear - FWIN AH; Z.div_mod_to_equations; lia|].
    split; [rewrite SHE; clear - FBL AL AH ALO; Z.div_mod_to_equations; lia|].
    split; [exact FBL| exact S1R].
  Qed.

  (** a range apart from V is apart from a write set that lies in V *)
  Lemma v_pieces_apartA : forall (F : actxA) (W : list (Z * Z)) a n,
    Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) W ->
    (a + n <= V_A F \/ V_A F + A_V_SIZE <= a) -> disjoint_from W a n.
  Proof.
    intros F W a n LP H. induction LP as [|[lo hi] W' Hiv LP' IH]; cbn [disjoint_from]; [exact I|].
    split; [cbn [fst snd] in Hiv; lia| exact IH].
  Qed.

  (** A LOCAL (o, n, k) ACROSS A STEP THAT WRITES INSIDE V ONLY (an inlined reader): the locals' rest, the local's
      own cells and its shadow byte ride *)
  Lemma loc_rideVA : forall (F : actxA) (o n k : nat) (W : list (Z * Z)) (m m' : mem) (cs : list cell) (b : byte),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (o + n <= A_FK_LOCSZ)%nat -> (k < 56)%nat ->
    Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) W ->
    munch W m m' -> wmono psegs m m' ->
    loc_restA (ac_fr F) o n k m -> rw_cells psegs m (ac_fr F + A_FK_LOC + Z.of_nat o) cs -> cells_size cs = n ->
    rw_cells psegs m (shadow_of (ac_fr F) + 4 + Z.of_nat k) [C1 b] ->
    loc_restA (ac_fr F) o n k m' /\ rw_cells psegs m' (ac_fr F + A_FK_LOC + Z.of_nat o) cs
    /\ rw_cells psegs m' (shadow_of (ac_fr F) + 4 + Z.of_nat k) [C1 b].
  Proof.
    intros F o n k W m m' cs b AOK ESP ON K LP MU WM REST DL CSn SH.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (fk_geomA F AOK ESP) as (_ & FSH2 & _).
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (VS : A_V_SIZE = 648) by reflexivity.
    split; [| split].
    - refine (loc_rest_lwA F o n k m m' W AOKs ON K MU _ REST).
      eapply Forall_impl; [| exact LP]. intros iv H. right. right. exact H.
    - eapply rw_cells_transport; [exact DL| exact MU| exact WM|]. rewrite CSn.
      apply (v_pieces_apartA F W _ _ LP). left. rewrite VE. unfold A_FK_LOC. unfold A_FK_LOCSZ in ON. clear - ON. lia.
    - eapply rw_cells_transport; [exact SH| exact MU| exact WM|].
      apply (v_pieces_apartA F W _ _ LP). change (Z.of_nat (cells_size [C1 b])) with 1. rewrite VE, VS.
      clear - FSH2 K. lia.
  Qed.

  (** bytes apart from V (a scratch block's payload, the staged input) across a write set inside V *)
  Lemma blk_bytes_rideVA : forall (F : actxA) (W : list (Z * Z)) (m m' : mem) (P : Z) (bs : list byte),
    Forall (fun iv : Z * Z => V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) W -> munch W m m' ->
    (P + Z.of_nat (length bs) <= V_A F \/ V_A F + A_V_SIZE <= P) ->
    bytes_at psegs m P bs -> bytes_at psegs m' P bs.
  Proof.
    intros F W m m' P bs LP MU H BY. eapply bytes_at_transport; [exact BY| exact MU|].
    exact (v_pieces_apartA F W _ _ LP H).
  Qed.

  (** THE FOUR SHADOW BYTES OF THE FAKE FRAME's HEADER STAY MAPPED ACROSS AN INLINED ARM: they are the shadow of a
      callers' frame outside the contract's window (the frame's first 32 bytes), so presFA over winArmA keeps them.
      (Arm 1's one premise beyond the contract, [wr_at psegs m (shadow_of (ac_fr F)) 4], rides to its call by this) *)
  Lemma hdr_wr_keepA : forall AI (F : actxA) (ma mb : mem), actx_siteA F -> presFA AI F (winArmA F) ma mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs ma (shadow_of (ac_fr F)) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at psegs mb (shadow_of (ac_fr F)) 4.
  Proof.
    intros AI F ma mb AOK PR HWa. destruct HWa as (W0 & W1 & W).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    split; [exact W0|]. split; [exact W1|]. intros i Hi.
    refine (proj2 (PR (shadow_of (ac_fr F) + i) _ _) (W i Hi)).
    - rewrite SHF0 in *. unfold SHB in *. clear - Hi FKF AH VSZ. Z.div_mod_to_equations. lia.
    - right. right. right. right.
      exists (ac_fr F + 8 * i).
      assert (EQS : shadow_of (ac_fr F + 8 * i) = shadow_of (ac_fr F) + i).
      { rewrite (shadow_of_div (ac_fr F + 8 * i)), SHF0. clear - Hi FR32. Z.div_mod_to_equations. lia. }
      split; [right; eexists; split; [exact INF|]|].
      + cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        clear - Hi VSZ. lia.
      + split; [unfold winArmA, A_FK_LOC; clear - Hi; lia| symmetry; exact EQS].
  Qed.

  (** A SLICE OF A LIVE HEAP BLOCK, any length (the empty one included), from a granule-aligned start: its shadow
      facts and footprint as dsl_report takes them (      's A7_getdictA.slice_any7, word for word, general over the
      allocator interface) *)
  Lemma slice_anyA : forall AI L RNG st LB (m : mem) p A k P n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A k) LB ->
    A <= P -> P mod 8 = 0 -> 0 <= n -> P + n <= A + k -> P + 8 <= A + k ->
    shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
  Proof.
    intros AI L RNG st LB m p A k P n HP IN H1 H8 H2 H3 H4.
    assert (P0 : 0 <= P).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
      cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P 8 HP IN H1 H4 ltac:(lia)) as (SZ8 & _ & R8 & W8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in W8. rewrite !SHD in W8.
    destruct (Z.eq_dec n 0) as [->|NZ].
    - destruct SZ8 as (r & SL & U).
      assert (N8 : nshz P 8 = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 8 - 1) / 8) with (P / 8) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
      assert (N0 : nshz P 0 = 0%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 0 - 1) / 8) with (P / 8 - 1) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - 1 - P / 8 + 1) with 0 by lia. reflexivity. }
      unfold shz_bytes in U. rewrite N8 in U. cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0).
      { unfold shz_last_ok in SL. destruct SL as [SL|SL]; [exact SL| clear - SL H8 P0; Z.div_mod_to_equations; lia]. }
      subst r. split; [| split].
      + exists 0. split; [left; reflexivity|]. unfold shz_bytes. rewrite N0. cbn [Nat.pred repeat app]. exact U.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R8| lia| lia].
      + rewrite N0. cbn [Z.of_nat]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact W8| |];
          rewrite shadow_of_div; clear - H8 P0; Z.div_mod_to_equations; lia.
    - destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P n HP IN H1 H3 ltac:(lia)) as (SZn & _ & Rn & Wn).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in Wn. rewrite !SHD in Wn.
      split; [exact SZn|]. split; [exact Rn|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact Wn| |].
      + rewrite shadow_of_div. clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - H8 P0 H2 NZ; Z.div_mod_to_equations; lia).
        clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
  Qed.
End AInlLwG.
