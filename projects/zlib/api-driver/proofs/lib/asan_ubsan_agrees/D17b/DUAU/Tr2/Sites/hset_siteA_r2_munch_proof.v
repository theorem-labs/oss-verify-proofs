(*                      (                                           ;                      , the               ): PROOF of          's
   AU site                                        (96ddf55e): hset_siteA_r2_stmtm librep hp AI glob_shzA (and so the placed ed.1
   hset_siteA_r2_stmt by its hset_siteA_r2_stmtm_to_stmt). Tree path D17b/DUAU/Tr2/Sites/hset_siteA_r2_munch_proof.v.
   Route: the UBSan twin's site proof                                  (            's                        cites it) carried to
   the AU vocabulary, over the PLACED AU contract                               (dsl_hset's call: its 16-byte frame, V's 16 handle
   slots, the VAT at H_hset.hset_vmc); the invariant closed by an     copy of the placed                              
   (minv_file_closeR: the same proof, its old MemInvAo over ANY library relation, since the proof never reads the old library:
   the site's input MemInvAcR is MemInvAc whose library is already at the re-filed d').
       copies (AU spellings, VmRepA in place of VmRep): hset_upd_atA, hs_rel_setA, vm_rel_hsetA, hset_c_pwsA, pws_nthA
   (D17b/DU/Tr2/Sp/A_hset.v l.37-82); vmc_wf_ofA (D17b/DUAU/Tr2/Sp/ArmReadA.rd_pre_ofA's first steps, without its program-length
   premise, which only its payload facts use).
   Section hypotheses: LR_FRAME (A_minvA's LR_FRAME text: the library's frame law), LAWS (Sites/AsanLawsA_r2.asan_lawsA_r2: its
   gs_frame / aci_file / aci_buf fields are A_hsiteA's GS_FRAME / ACI_FILE / ACI_BUF). Symbol + offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA StackA ShadowWrA LayoutA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hset.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA A_hsiteA ArmTopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_hset_specA_r2 dsl_hset_specA_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflate_push_siteA_r2 hset_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import hset_siteA_r2_munch.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the site's re-filed cell record (hset_siteA_r2_munch's local notation hset_c, as a definition here) *)
Definition hset_cA (c : vmc) (i : N) (k p n : Z) : vmc := VmCells.set_h c (KitFacts.set_nth (N.to_nat i) (mv_h c) (k, p, n)).

(**      D17b/DU/Tr2/Sp/A_hset.hset_upd_at (the scan hits slot i) *)
Lemma hset_upd_atA : forall (hs : list (Z * Z * Z)) (i : nat) (k p n : Z),
  (i < length hs)%nat -> (let '(k0, p0, _) := nth i hs (0, 0, 0) in k0 = k /\ p0 = p) ->
  (forall j, (j < i)%nat -> let '(kj, pj, _) := nth j hs (0, 0, 0) in ~ (kj = k /\ pj = p)) ->
  hset_upd hs k p p n = Some (KitFacts.set_nth i hs (k, p, n)).
Proof.
  induction hs as [|[[k0 p0] n0] hs IH]; intros i k p n Hi Hat Hb; cbn in Hi; [lia|].
  destruct i as [|i].
  - cbn in Hat. destruct Hat as [-> ->]. cbn [hset_upd]. rewrite !Z.eqb_refl. reflexivity.
  - cbn [hset_upd]. pose proof (Hb 0%nat ltac:(lia)) as H0. cbn in H0.
    destruct (Z.eqb_spec k0 k); destruct (Z.eqb_spec p0 p); try (exfalso; tauto); cbn [andb];
    (rewrite (IH i k p n ltac:(lia) Hat (fun j Hj => Hb (S j) ltac:(lia))); reflexivity).
Qed.

(**      D17b/DU/Tr2/Sp/A_hset.pws_nth / hset_c_pws *)
Lemma pws_nthA : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
Proof.
  intros c j. unfold pws. change 0 with ((fun x : Z * Z * Z => snd (fst x)) (0, 0, 0)) at 1. rewrite map_nth. reflexivity.
Qed.

Lemma hset_c_pwsA : forall c i k p n, (N.to_nat i < length (mv_h c))%nat -> nthN i (pws c) 0 = p -> pws (hset_cA c i k p n) = pws c.
Proof.
  intros c i k p n Hi E. unfold hset_cA, pws in *.
  replace (mv_h (VmCells.set_h c (KitFacts.set_nth (N.to_nat i) (mv_h c) (k, p, n)))) with (KitFacts.set_nth (N.to_nat i) (mv_h c) (k, p, n)) by reflexivity.
  rewrite nthN_nth in E. remember (mv_h c) as hs eqn:EHS. clear EHS. remember (N.to_nat i) as j eqn:EJ. clear EJ.
  revert j Hi E. induction hs as [|[[k0 p0] n0] hs IH]; intros j Hj E; cbn in Hj; [lia|].
  destruct j as [|j]; cbn in E |- *; [rewrite E; reflexivity| f_equal; apply IH; [lia| exact E]].
Qed.

Section HsRelA.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      D17b/DU/Tr2/Sp/A_hset.hs_rel_set / vm_rel_hset at VmRepA *)
  Lemma hs_rel_setA : forall (hs : list (handle DslZlib.zobj)) cs i e' c',
    VmRepA.hs_rel hp hs cs -> VmRepA.h_rel hp e' c' -> VmRepA.hs_rel hp (KitFacts.set_nth i hs e') (KitFacts.set_nth i cs c').
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e' c' R Hc; cbn in R |- *; try contradiction; try exact I.
    - destruct R as [_ R']. split; [exact Hc| exact R'].
    - destruct R as [R1 R']. split; [exact R1| apply IH; assumption].
  Qed.

  Lemma vm_rel_hsetA : forall PAY CFG (d : DS) c i e' k p n,
    VmRepA.vm_rel hp PAY CFG d c -> VmRepA.h_rel hp e' (k, p, n) ->
    VmRepA.vm_rel hp PAY CFG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e')) (hset_cA c i k p n).
  Proof.
    intros PAY CFG d c i e' k p n R Hc. unfold hset_cA. rewrite set_nthN_set_nth.
    pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
    unfold VmRepA.vm_rel. destruct d; destruct c; cbn in *.
    repeat (split; [assumption|]). split; [| split; assumption].
    apply hs_rel_setA; assumption.
  Qed.
End HsRelA.

Section HsetMunchProof.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the library's frame law (A_minvA's LR_FRAME text) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.

  (**     copy of                              , its old invariant over ANY library relation [lr0] (the proof reads every
      conjunct of the old MemInvAo but the library; the library at the new D-state comes from LR') *)
  Lemma minv_file_closeR : forall (lr0 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
      F RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    A_minvA.MemInvAo lr0 hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> A_minvA.warmA F W [] ->
    Mem.mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> StdioFilesA.stdout_file m' (psa_so s) ->
    StackA.stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> VmRepA.vm_wf d' ->
    librep m d' (pws c') LA LBL ->
    mv_arena c' = mv_arena c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s m' c'.
  Proof.
    intros lr0 F RNG d d' s m m' W c c' LA LBL errv MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' WF' LR' EAR EA EP EC ES EN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_FRAME.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 &UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    apply MemInvAc_iff. exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EA, EAR. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { eapply librep_frame_armA; try eassumption. unfold arena_blocks_ofA. rewrite EA.
             eapply arena_chain_blocks_ofA. exact CH. }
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
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** THE SITE *)
  Theorem hset_siteA_r2_munch_proof : hset_siteA_r2_stmtm librep hp AI glob_shzA.
  Proof.
    unfold hset_siteA_r2_stmtm.
    intros F RNG d s m c slot e' pv x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AS FP MCR SLT PWS KIND FIRST HPE PVR NR KR X1E FRM.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_FRAME.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    set (d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e')) in *.
    set (k := h_kind e') in *. set (n' := h_n e') in *.
    unfold deflate_push_siteA_r2.MemInvAcR in MCR.
    destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG d s m c) MCR) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    cbv beta in LR. fold (LBa F LA LBL) in HP.
    pose proof AS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof RTC as (SHB0 & _ & _ & _ & _).
    unfold ARM_STACK_A in ALS.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (VT : V_A F + A_V_SIZE <= ATOP) by (unfold V_A, A_V_OFF, A_V_SIZE; lia).
    (* ---- vmc_wf c (ArmReadA.rd_pre_ofA's steps, without its program-length premise) ---- *)
    assert (WFC : vmc_wf c).
    { destruct (ac_buf F) as [[p A] n] eqn:EB.
      unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity|]. apply in_or_app. left. exact INB. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP INH) as (NB & ABR & _ & _ & ASH & _).
      destruct ABR as (ABK & N0 & ATP & A16).
      pose proof ABK as ABK'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK'.
      pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
      pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
      assert (AR : 0 <= mv_arena c < 2^64).
      { clear - CH HP AH. revert CH. generalize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d) as ar. intros ar CH.
        destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
        destruct CH as (_ & _ & -> & A0P & _ & _).
        assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                         (map to_ablock (ac_lb F ++ ((b', A0, sz) :: LA') ++ LBL) ++ ac_fk F)).
        { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
      assert (SL : length (mv_scratch c) = 64%nat) by exact (proj1 (ArmReadA.VAT_lengthsA librep glob_shzA m (V_A F) c V)).
      eapply (ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia); try exact AR; exact SL. }
    (* ---- the hit: dsl_hset's scan finds slot [slot] (A_hset.hset_siteA's relation step) ---- *)
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (VmRepA.hs_rel_length hp _ _ HSR) as HL. rewrite (vw_h_len _ WF) in HL.
    assert (UPD : hset_upd (mv_h c) k pv pv n' = Some (KitFacts.set_nth (N.to_nat slot) (mv_h c) (k, pv, n'))).
    { apply hset_upd_atA; [lia| |].
      - pose proof (VmRepA.hs_rel_nth hp _ _ (N.to_nat slot) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth (N.to_nat slot) (mv_h c) (0, 0, 0)) as [[ki pi] ni] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        split; [rewrite R1, <- nthN_nth; exact KIND|]. rewrite nthN_nth, pws_nthA, EC in PWS. exact PWS.
      - intros j Hj. pose proof (VmRepA.hs_rel_nth hp _ _ j h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth j (mv_h c) (0, 0, 0)) as [[kj pj] nj] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        intros [Ek' Ep']. apply (FIRST (N.of_nat j) ltac:(lia)).
        + rewrite nthN_nth, Nat2N.id. rewrite <- R1. exact Ek'.
        + rewrite nthN_nth, Nat2N.id, pws_nthA, EC. exact Ep'. }
    set (c' := hset_cA c slot k pv n') in *.
    assert (EH : hset_vmc c k pv pv n' = c') by (unfold hset_vmc, c', hset_cA; rewrite UPD; reflexivity).
    assert (VREL : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d' c').
    { apply vm_rel_hsetA; [exact REL| cbn; repeat split; try reflexivity; try exact HPE; lia]. }
    assert (PWSc : pws c' = pws c) by (apply hset_c_pwsA; [lia| exact PWS]).
    (* the new slot entry's bounds: its kind is the old slot's (vw_h) *)
    assert (KB : 0 <= k <= 64).
    { pose proof (vw_h _ WF) as VWH. rewrite Forall_forall in VWH.
      assert (IN : In (nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)).
      { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). lia. }
      destruct (VWH _ IN) as (VK & _). rewrite KIND in VK. exact VK. }
    assert (WF' : VmRepA.vm_wf d').
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.vm_wf_set_hA; [exact WF| rewrite length_set_nthN; exact (vw_h_len _ WF)|].
      rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.Forall_set_nthA; [exact (vw_h _ WF)| unfold k, n' in *; lia]. }
    (* ==== the call: dsl_hset(V, k, pv, pv, n') (the placed AU contract's proof) ==== *)
    replace (wz hset_siteA_r2.A_DSL_HSET_r2) with (Z_to_bv 64 dsl_hset_specA_r2.A_DSL_HSETF) by (apply bv_eq; vm_compute; reflexivity).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (dsl_hset_specA_r2_proof.dsl_hset_specA_r2_proof RNG (ac_sp F) (V_A F) c k pv pv n' (ac_lo F) m FR fc
                x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [ exact V | exact WFC | unfold V_A, A_V_OFF in *; clear - FR32; Z.div_mod_to_equations; lia
        | lia | unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia
        | lia | lia | unfold zu64; lia | unfold zu64; lia | exact MI | exact STK | lia | lia
        | right; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia
        | exact SHB0 | exact SHZV | exact RV | exact VIM
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS ]. }
    cbv beta. intros ms' PO.
    destruct PO as (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m' & -> & MU & WM & MI' & V' & ST' & SHB' & SZV').
    rewrite EH in V'.
    set (W := [(V_A F + 192, V_A F + 576); (ac_sp F - 16, ac_sp F)]) in *.
    assert (HW : Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw F) W).
    { unfold W, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VSw. unfold A_V_SIZE, VSIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (IMG : forall A n, A + n <= AddrAU.img_hi -> disjoint_from W A n).
    { intros A n H. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.dj_VS F); [exact HW| left| left];
        unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
    assert (SO' : StdioFilesA.stdout_file m' (psa_so s)).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| apply IMG| apply IMG];
        apply Z.leb_le; vm_compute; reflexivity. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA W m m' d d' LA); [exact SCR| reflexivity| exact MU| exact WM| | | | |].
      1-4: apply IMG; apply Z.leb_le; vm_compute; reflexivity.
      intros [[p A0] k0] Hb.
      assert (HbL : In (p, A0, k0) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (BK & BS & BT).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (A_minvA.In_LBa_l _ _ _ _ HbL) (A_minvA.In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.dj_VS F); [exact HW| left; lia| unfold V_A, A_V_OFF, A_V_SIZE in *; lia]. }
    assert (SZ' : StackA.stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { assert (DSH : disjoint_from W (shadow_of (ac_sp F - ARM_STACK_A)) (Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A))).
      { assert (SHI : shadow_of (ac_sp F - ARM_STACK_A) + Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) <= 17594333495296
                      /\ 2147450880 <= shadow_of (ac_sp F - ARM_STACK_A)).
        { rewrite A_minvA.nshz_val by (unfold ARM_STACK_A in *; lia). rewrite A_minvA.shadow_of_div. unfold SHB, ARM_STACK_A in *.
          clear - ALS AAB AB47 ALO AL. Z.div_mod_to_equations. lia. }
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.dj_VS F); [exact HW| left; unfold ARM_STACK_A in *; lia|].
        destruct FK as [[K1 K2]|[K1 K2]]; [right| left]; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
      unfold StackA.stk_shz0, shz0, u8ro in *.
      eapply Frame.bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length. exact DSH. }
    assert (PR : presFA AI F (winVA F) m m').
    { apply (A_minvA.presF_armA AI F RNG s LA LBL m m' W [] HP AS MU WM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VS_warm F W HW)).
      intros iv []. }
    (* ---- the post ---- *)
    unfold hset_postA_r2m. cbv zeta. fold d'.
    exists y1, y5, y6, y7, y10, y11, y15, y16, y17, y28, y29, m'.
    split; [reflexivity|].
    split.
    { eapply (minv_file_closeR (fun m0 _ ps LA0 LBL0 => librep m0 d' ps LA0 LBL0) F RNG d d' s m m' W c c' LA LBL errv MO AS MU WM
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.VS_warm F W HW) MI' ST' SO' SZ' SCR' V' VREL WF');
        [ rewrite PWSc; exact LR | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    split; [exact PWSc|]. split; [exact PR|]. split; [exact MU| exact WM].
  Qed.

  (** the placed ed.1 statement, by hset_siteA_r2_munch's weakening lemma (for the PS_AU_A15 / A13 hset stubs) *)
  Theorem hset_siteA_r2_proof_ed1 : hset_siteA_r2.hset_siteA_r2_stmt librep hp AI glob_shzA.
  Proof. apply hset_siteA_r2_stmtm_to_stmt. exact hset_siteA_r2_munch_proof. Qed.
End HsetMunchProof.
