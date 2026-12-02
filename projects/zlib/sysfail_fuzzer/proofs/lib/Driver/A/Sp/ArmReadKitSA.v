(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Arr RunConst Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA ShadowA StackA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA DsFrameSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_hsiteS A_hsiteSA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0win.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Local Ltac img_below :=
  match goal with
  | VIM : AddrAS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

Lemma u8_stateA : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  snd (A_hsiteS.u8DA d) = sd_pc d (U_u8.u8_pc c).
Proof.
  intros d c PC FE. unfold A_hsiteS.u8DA, U_u8.u8_pc. rewrite PC, FE.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d));
    try lia; cbn [snd]; destruct d; reflexivity.
Qed.

 
Lemma choice_stateA : forall (n : N) (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  snd (A_hsiteSA.choiceDA n d) = sd_pc d (U_u8.u8_pc c).
Proof.
  intros n d c PC FE. unfold A_hsiteSA.choiceDA. rewrite <- (u8_stateA d c PC FE).
  destruct (A_hsiteS.u8DA d); reflexivity.
Qed.

Lemma choice_pcA : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d -> vm_wf d ->
  d_op_off d <= U_u8.u8_pc c <= d_fe d /\ d_pc d <= U_u8.u8_pc c.
Proof.
  intros d c PC FE WF. pose proof (vw_cur _ WF). unfold U_u8.u8_pc. rewrite PC, FE.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia.
Qed.

Lemma vm_rel_sd_pcA : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c ->
  vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x REL. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.

Lemma vm_wf_sd_pcA : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x WF XR. destruct d. destruct WF. constructor; cbn in *; try assumption; lia. Qed.

Lemma dinv_sd_pcA : forall (d : DS) x, ArmSpecSA.dinv d ->
  d_op_off d <= x <= d_fe d -> ArmSpecSA.dinv (sd_pc d x).
Proof.
  intros d x [WF L A H B I] XR. constructor.
  - exact (vm_wf_sd_pcA d x WF XR).
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.

Section ArmReadKitSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma v_belowA : forall F, actx_siteA F -> V_A F + SA_V_SIZE <= ac_lo F.
  Proof using Type.
    intros F AOK.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia.
  Qed.

   
  Lemma prog_belowA : forall F (RNG : footprint) (d : DS) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> mv_prog c + mv_prog_len c <= ac_lo F.
  Proof using Type.
    intros F RNG d s m c AOK MIc.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb /\ Ab + nb <= ATOP).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl ATP)). }
    destruct BUFF as (Ab & nb & EAb & Enb & ATP).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold Prelim.zlength in IB2, IB3, E2.
    assert (LATOP : ATOP <= ac_lo F) by lia.
    rewrite E1, E2. lia.
  Qed.

   
  Lemma prog_rngA : forall F (RNG : footprint) (d : DS) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
  Proof using Type.
    intros F RNG d s m c AOK MIc PLP.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG Ab nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG BSRNG)))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in IB2, IB3, E2, PLP.
    split.
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia].
    - rewrite E1, E2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma dfk_presA : forall (F : actxA) (FB : Z) (RNG : footprint) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (m0 m m' : word -> option byte),
    actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st
                    (LB ++ ac_fk (arm_ctxA F FB)) m0 ->
    presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' -> dfkA FB m -> dfkA FB m'.
  Proof using Type.
    intros F FB RNG st LB m0 m m' AOK HA H (HD & (bs & HL) & HS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_apartSA AI F FB RNG st LB m0 HA AOK) as (ST & DJ).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DsFrameSA.ds_fk_fsizeSA as FS.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (cf & INc & VS) & _).
    assert (INB : In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (unfold arm_ctxA, push_fkA; cbn [ac_fk]; left; reflexivity).
    assert (NV : forall a, FB <= a < FB + 1024 -> ~ winVA (arm_ctxA F FB) a).
    { intros a Ha WV. change (winVA F a) in WV. unfold winVA, V_A, SA_V_OFF in WV. unfold SA_V_OFF in VS.
      destruct (DJ _ INc) as [D|D];
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
          in D; lia. }
    assert (CL : forall a, FB <= a < FB + 1024 -> aclientA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) a).
    { intros a Ha. unfold aclientA. right; right; left. exists (ds_fkblkA FB). split; [exact INB|].
      unfold ds_fkblkA.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size].
      split; [lia| exact (NV a Ha)]. }
    split; [|split].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HD|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 24) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. lia.
    - exists bs. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HL|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 832) by reflexivity; rewrite SZ in Ha; clear SZ end.
      apply CL. unfold SA_DS_LOC in Ha. lia.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_presFA AI); [exact H| exact HS|].
      intros a Ha. match type of Ha with _ <= _ < _ + ?n => assert (SZ : n = 108) by reflexivity; rewrite SZ in Ha; clear SZ end.
      unfold shadow_of in Ha. rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      assert (RA : FB <= 8 * (a - SHB) + FB mod 8 < FB + 1024) by (Z.div_mod_to_equations; lia).
      unfold aclientA. right; right; right; right. exists (8 * (a - SHB) + FB mod 8). split; [|split].
      + right. exists (ds_fkblkA FB). split; [exact INB|]. unfold ds_fkblkA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]. lia.
      + exact (NV _ RA).
      + unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

   
  #[local] Abbreviation reader_W va sp k :=
    ([(va + 16, va + 24); (va + 576, va + 584); (sp - k, (sp)%Z)] : list (Z * Z)).

  Local Lemma reader_W_vs : forall F sp k, sp <= ac_sp F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F (sp - k) (reader_W (V_A F) sp k).
  Proof using Type.
    intros F sp k SPT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
    apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil.
  Qed.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Local Lemma minv_window_stepA : forall F (RNG : footprint) (d d' : DS) s m m' (c c' : vmc) sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch (reader_W (V_A F) sp k) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) sp -> VAT psegsAS m' (V_A F) c' ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvAc librep hp AI F RNG d' s m' c'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F RNG d d' s m m' c c' sp k AOK MIc K0 LK SPT MU WM MI' STL' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (v_belowA F AOK) as VLO.
    destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as (STL & STH).
    pose proof (reader_W_vs F sp k SPT) as HW.
    assert (WA : warmA F (reader_W (V_A F) sp k) [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| exact LK]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem (reader_W (V_A F) sp k)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from (reader_W (V_A F) sp k) A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; lia]. }
    assert (STH' : stk psegsAS m' sp (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STH| exact MU| exact WM|].
      cbn [disjoint_from]; unfold SA_V_SIZE in VLO; lia. }
    assert (STK' : stk psegsAS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact STL'| exact STH'| lia]).
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| exact ET| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m b HP HbL2) as (_ & _ & BR).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs; [exact HW| lia| left; unfold ARM_STACK_A in *; lia]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d'))).
    { rewrite ET. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. lia. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI. lia. }
    assert (GZ' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
    { intros i0 g0 Hi Hg. rewrite EST. rewrite EH in Hg. exact (GZB i0 g0 Hi Hg). }
    exact (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' s s m m'
             (reader_W (V_A F) sp k) [] c c' LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V' REL' WF'
             EAR EHV EA EH ET EB EP EC ES EN SYS' SB' GZ').
  Qed.

  Lemma minv_callstepA : forall F (RNG : footprint) (d d' : DS) s m m' (c c' : vmc) sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch (reader_W (V_A F) sp k) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) sp -> VAT psegsAS m' (V_A F) c' ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvAc librep hp AI F RNG d' s m' c'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F RNG d d' s m m' c c' sp k SITE MC _.
    exact (minv_window_stepA F RNG d d' s m m' c c' sp k SITE MC).
  Qed.

  Lemma minv_u8_stepA : forall F (RNG : footprint) (d : DS) s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c (U_u8.u8_pc c)) ->
    MemInvAc librep hp AI F RNG (sd_pc d (U_u8.u8_pc c)) s m' (set_pc c (U_u8.u8_pc c)).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F RNG d s m m' c AOK MIc PLP MU WM MI' V'.
    pose proof MIc as MI0. apply MemInvAc_iff in MI0.
    destruct MI0 as (LA & LBL & errv & _ & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK & _).
    pose proof REL as (_ & _ & PC & _ & FE & _).
    destruct (choice_pcA d c PC FE WF) as [XR _].
    set (x := U_u8.u8_pc c) in *.
    pose proof (v_belowA F AOK) as VLO. pose proof AOK as (_ & _ & SZ & _).
    apply (minv_callstepA F RNG d (sd_pc d x) s m m' c (set_pc c x) (ac_sp F) 0
             AOK MIc PLP ltac:(lia) ltac:(unfold ARM_STACK_A in SZ; lia) ltac:(lia));
      try exact WM; try exact MI'; try exact V'; try reflexivity.
    - eapply munch_weaken; [|exact MU]. intros a. cbn [outside]. tauto.
    - eapply (stk_transport_disjoint psegsAS); [exact STK|exact MU|exact WM|].
      cbn [disjoint_from]. unfold SA_V_SIZE in VLO. lia.
    - exact (vm_rel_sd_pcA hp (ac_pay F) (ac_cfg F) d c x REL).
    - exact (vm_wf_sd_pcA d x WF XR).
  Qed.

  Lemma presF_vsA : forall F (RNG : footprint) (d : DS) s m m' c W LOW,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    ASpKitSA.win_vs F LOW W -> ac_lo F + 4096 <= LOW ->
    munch W m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof using Type.
    intros F RNG d s m m' c W LOW AOK MIc HW HL MU WM.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (WA : warmA F W []) by (eapply ASpCloseSA.warmA_of_vsSA; [exact HW| exact HL]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    exact (presF_armA AI F RNG s LA LBL m m' W [] HP AOK MU WM WA SI).
  Qed.

  Lemma presF_callA : forall F (RNG : footprint) (d : DS) s m m' c sp k,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch (reader_W (V_A F) sp k) m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof using Type.
    intros F RNG d s m m' c sp k AOK MIc K0 LK SPT MU WM.
    exact (presF_vsA F RNG d s m m' c _ (sp - k) AOK MIc (reader_W_vs F sp k SPT) LK MU WM).
  Qed.

  Lemma presF_u8A : forall F (RNG : footprint) (d : DS) s m m' c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof using Type.
    intros F RNG d s m m' c AOK MIc MU WM.
    pose proof AOK as (_ & _ & SZ & _).
    eapply (presF_vsA F RNG d s m m' c _ (ac_sp F) AOK MIc); [| unfold ARM_STACK_A in SZ; lia| exact MU| exact WM].
    unfold ASpKitSA.win_vs. apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia| apply Forall_nil].
  Qed.

  

  Lemma arm_minv_advanceSA : forall (F : actxA) (FB : Z) (RNG : footprint)
      (d d' : DS) (s : PStateA) (m m' : mem) (c : vmc) (pc' : Z)
      (lo mid : list byte) (sv : list word) (stack : list ivl),
    actx_okA F -> ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) ->
    ac_sp F = ac_s1 F + SA_DS_FRAME -> length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    Forall (fun iv => ac_lo F + 4096 <= fst iv /\ snd iv <= ac_s1 F) stack ->
    munch ((V_A F + 16, V_A F + 24) :: stack) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    (match stack with [] => True | _ :: _ => stk psegsAS m' (ac_lo F) (ac_s1 F) end) ->
    VAT psegsAS m' (V_A F) (set_pc c pc') -> vm_rel hp (ac_pay F) (ac_cfg F) d' (set_pc c pc') -> vm_wf d' ->
    A_hsiteSA.dkeepA d d' -> ArmKit25SA.prstep d d' ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' (set_pc c pc') /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s m m' c pc' lo mid sv stack OK BL SP LSV FP MC FR FK BOUNDS MU WM MI STLO VAT' REL' WF' KEEP STEP.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & STK & _ & _ & SZ0
                      & _ & _ & _ & _ & _ & _ & _ & _ & GZ & _).
    pose proof OK as (_ & AL & ROOM & TOP & AB47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & VIM & _).
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BL)) as SITE.
    pose proof (v_belowA F (actx_okA_site F OK)) as VL.
    pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
    unfold SA_DS_FRAME in SP. unfold ARM_STACK_A in ROOM.
    destruct KEEP as (EP & EC & _ & EH & ET & EA & EB & ES & EN & _).
    assert (EST : d_steps d' = d_steps d) by (destruct STEP as (p & r & -> & _); destruct d; reflexivity).
    set (W := (V_A F + 16, V_A F + 24) :: stack) in *.
    assert (HW : ASpKitSA.win_vs F (ac_lo F + 4096) W).
    { constructor; [left; cbn; unfold SA_V_SIZE; lia|].
      eapply Forall_impl; [|exact BOUNDS]. intros [l h] [L H]; right; cbn in *; lia. }
    assert (AM : ASpKitSA.win_amem W).
    { eapply ASpKitSA.win_vs_amem; [exact HW|exact RV|unfold HIGHMEM_LO; lia|lia]. }
    assert (DJI : forall a n, a + n <= V_A F -> disjoint_from W a n).
    { intros a n B. eapply ASpKitSA.disjoint_from_vs; [exact HW|left; exact B|left; unfold SA_V_SIZE in VL; lia]. }
    assert (DFR : disjoint_from W (ac_s1 F) 224).
    { unfold W. cbn [disjoint_from]. split; [right; unfold SA_V_SIZE in VL; lia|].
      clear - BOUNDS. induction BOUNDS as [|[l h] tl [L H] B IH]; cbn in *; [exact I|split; [right; lia|exact IH]]. }
    assert (ST : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { change (stk psegsAS m (ac_lo F) (ac_sp F)) in STK.
      destruct stack as [|iv tl].
      - eapply (stk_transport_disjoint psegsAS); [exact STK|exact MU|exact WM|].
        unfold W. cbn [disjoint_from]. unfold SA_V_SIZE in VL. lia.
      - destruct (stk_split psegsAS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as [_ HI].
        eapply stk_merge; [exact STLO| |lia].
        eapply (stk_transport_disjoint psegsAS); [exact HI|exact MU|exact WM|].
        replace (ac_sp F - ac_s1 F) with 224 by lia. exact DFR. }
    destruct (ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv OK MO) as [_ AP].
    assert (FBND : 0 <= FB /\ FB + 1024 <= ATOP).
    { change (ABase.ablk FB (FB + 1024)) in BL.
      unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BL; lia. }
    assert (DFB : disjoint_from W FB 864).
    { eapply ASpKitSA.disjoint_from_vs; [exact HW|lia|left; lia]. }
    assert (DSH : disjoint_from W (shadow_of FB) 108).
    { apply ASpKitSA.disjoint_from_band; [exact AM| |];
        rewrite ShzArithA.shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply ASpPresSA.stdout_file_munchA; [exact SO|exact MU|apply DJI|apply DJI]; img_below. }
    assert (SZ' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0. eapply ASpKitSA.shz0_munch_band; [exact SZ0|exact MU|exact AM| | |]; unfold ARM_STACK_A; lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { eapply ASpKitSA.scratch_okA_munchD; [exact SCR|exact ET|exact MU|apply DJI; img_below ..|].
      intros b HB. assert (INB : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; exact HB).
      pose proof (V_apart_blk AI (arm_ctxA F FB) 0 RNG s LA LBL m HP SITE b INB) as VB.
      change (ab3_addr b + ab3_size b <= V_A F \/ V_A F + SA_V_SIZE <= ab3_addr b) in VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) (arm_ctxA F FB) LA LBL m b HP INB) as (_ & _ & BR).
      eapply ASpKitSA.disjoint_from_vs; [exact HW|lia|left; lia]. }
    eapply (ArmFrameKitSA.arm_close_warm_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F FB RNG d d' s s m m' W [] c (set_pc c pc') LA LBL errv lo mid sv);
      try eassumption; try reflexivity.
    - apply (ASpCloseSA.warmA_of_vsSA (arm_ctxA F FB) (ac_lo F + 4096)); [exact HW|apply Z.le_refl].
    - intros iv [].
    - intros a HA. eapply (disjoint_outside W 0 ABase.AIMG_HI); [apply DJI; unfold ABase.AIMG_HI; lia|lia].
    - intros i g Hi Hg. rewrite EST. rewrite EH in Hg. exact (GZ i g Hi Hg).
  Qed.

  Corollary ADV50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d d' : DS)
      (s : PStateA) (m m' : mem) (c : vmc) (pc' : Z) (lo mid : list byte) (sv : list word),
    actx_okA F -> ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) -> length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c pc') -> vm_rel hp (ac_pay F) (ac_cfg F) d' (set_pc c pc') -> vm_wf d' ->
    A_hsiteSA.dkeepA d d' -> ArmKit25SA.prstep d d' -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' (set_pc c pc') /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s m m' c pc' lo mid sv OK BL LEN FP MC FR FK MU WM MI VAT' REL WF KEEP STEP ESP.
    exact (arm_minv_advanceSA F FB RNG d d' s m m' c pc' lo mid sv [] OK BL ESP LEN FP MC FR FK
             (Forall_nil _) MU WM MI I VAT' REL WF KEEP STEP).
  Qed.

  Corollary ADVS50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d d' : DS)
      (s : PStateA) (m m' : mem) (c : vmc) (pc' : Z) (lo mid : list byte) (sv : list word),
    actx_okA F -> ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) -> length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24); (ac_s1 F - 16, ac_s1 F)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c pc') -> stk psegsAS m' (ac_lo F) (ac_s1 F) ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' (set_pc c pc') -> vm_wf d' ->
    A_hsiteSA.dkeepA d d' -> ArmKit25SA.prstep d d' -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' (set_pc c pc') /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d d' s m m' c pc' lo mid sv OK BL LEN FP MC FR FK MU WM MI VAT' ST REL WF KEEP STEP ESP.
    refine (arm_minv_advanceSA F FB RNG d d' s m m' c pc' lo mid sv [(ac_s1 F - 16, ac_s1 F)]
              OK BL ESP LEN FP MC FR FK _ MU WM MI ST VAT' REL WF KEEP STEP).
    constructor; [|constructor]. pose proof OK as (_ & _ & ROOM & _).
    cbn [fst snd]. unfold ARM_STACK_A in ROOM. unfold SA_DS_FRAME in ESP. lia.
  Qed.

  

  Lemma KEEPH50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS)
      (s : PStateA) (m m' : mem) (c : vmc) (sA : Z),
    actx_okA F -> ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24); (sA, sA + 8); (ac_s1 F - 16, ac_s1 F)] m m' ->
    wmono psegsAS m m' ->
    presFA AI (arm_ctxA F FB) (fun a => winVA (arm_ctxA F FB) a \/ sA <= a < sA + 8) m m' ->
    ac_sp F = ac_s1 F + SA_DS_FRAME -> ac_s1 F <= sA -> sA + 8 <= ac_sp F ->
    dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof using Type.
    intros F FB RNG d s m m' c sA OK BL MC FK MU WM _ ESP OUTLO OUTHI.
    pose proof OK as (_ & _ & ROOM & _).
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BL)) as SITE.
    set (W := [(V_A F + 16, V_A F + 24); (sA, sA + 8); (ac_s1 F - 16, ac_s1 F)]) in *.
    assert (HW : ASpKitSA.win_vs F (ac_lo F + 4096) W).
    { unfold W, ASpKitSA.win_vs. unfold SA_DS_FRAME in ESP. unfold ARM_STACK_A in ROOM.
      constructor; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
      constructor; [right; cbn [fst snd]; lia|].
      constructor; [right; cbn [fst snd]; lia|constructor]. }
    pose proof (presF_vsA (arm_ctxA F FB) RNG d s m m' c W (ac_lo F + 4096)
                  SITE MC HW (Z.le_refl _) MU WM) as PV.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & _ & _ & _ & _ & _ & HP & _).
    split.
    - exact (dfk_presA F FB RNG _ _ m m m' OK HP PV FK).
    - eapply ArmFrameKitSA.presFA_weakenSA; [|exact PV].
      intros a VA. right. exact VA.
  Qed.

  

  Lemma KEEPO50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS)
      (s : PStateA) (m m1 : mem) (c : vmc),
    actx_okA F -> ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    ac_sp F = ac_s1 F + SA_DS_FRAME ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m1 c /\
    dfkA FB m1 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m1 c OK BL _ MC FK MU WM MI ESP.
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BL)) as SITE.
    pose proof (v_belowA F (actx_okA_site F OK)) as VL.
    pose proof OK as (_ & _ & ROOM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
    unfold ARM_STACK_A in ROOM. unfold SA_DS_FRAME in ESP.
    pose proof MC as MC0. apply MemInvAc_iff in MC0.
    destruct MC0 as (LA & LBL & errv & V & REL & WF & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _).
    assert (ST1 : stk psegsAS m1 (ac_lo F) (ac_sp F)).
    { eapply SA_s0win.stk_wmono_hiS; [exact ST|exact WM|unfold SA_V_SIZE in VL; lia]. }
    assert (V1 : VAT psegsAS m1 (V_A F) c).
    { unfold VAT. eapply ASpPresSA.rw_cells_munchD; [exact V|exact MU|].
      rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE, SA_V_SIZE in *; lia. }
    assert (MU1 : munch (reader_W (V_A F) (ac_sp F) SA_DS_FRAME) m m1).
    { eapply munch_weaken; [|exact MU]. intros a. cbn [outside]. unfold SA_DS_FRAME; lia. }
    assert (LOW : ac_lo F + 4096 <= ac_sp F - SA_DS_FRAME) by (unfold SA_DS_FRAME; lia).
    assert (K : 0 <= SA_DS_FRAME) by (unfold SA_DS_FRAME; lia).
    split.
    - exact (minv_window_stepA (arm_ctxA F FB) RNG d d s m m1 c c (ac_sp F) SA_DS_FRAME SITE MC
               K LOW (Z.le_refl _) MU1 WM MI ST1 V1 REL WF
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    - pose proof (presF_callA (arm_ctxA F FB) RNG d s m m1 c (ac_sp F) SA_DS_FRAME SITE MC
                    K LOW (Z.le_refl _) MU1 WM) as PV.
      split; [exact (dfk_presA F FB RNG _ _ m m m1 OK HP PV FK)|].
      eapply ArmFrameKitSA.presFA_weakenSA; [|exact PV]. intros a VA. right. exact VA.
  Qed.

  Lemma arm_minv_stackSA : forall (F : actxA) (FB : Z) (RNG : footprint)
      (d : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (lo mid : list byte) (sv : list word) (k : Z),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) -> length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    0 <= k -> ac_lo F + 4096 <= ac_s1 F - k ->
    munch [(ac_s1 F - k, ac_s1 F)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) (ac_s1 F) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m' c lo mid sv k OK SP BL LSV _ MC FR FK K LOW MU WM MI STLO.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & STK
                      & _ & _ & SZ0 & _ & _ & _ & _ & _ & _ & _ & _ & GZ & _).
    pose proof OK as (_ & AL & ROOM & TOP & AB47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & VIM & _).
    pose proof (v_belowA F (actx_okA_site F OK)) as VL.
    pose proof (@ATOP_lo rc) as ATL. pose proof (@ATOP_hi rc) as ATH.
    unfold SA_DS_FRAME in SP. unfold ARM_STACK_A in ROOM.
    set (W := [(ac_s1 F - k, ac_s1 F)]) in *.
    assert (HW : ASpKitSA.win_vs F (ac_lo F + 4096) W).
    { constructor; [right; cbn [fst snd]; lia|constructor]. }
    assert (AM : ASpKitSA.win_amem W).
    { eapply ASpKitSA.win_vs_amem; [exact HW|exact RV|unfold HIGHMEM_LO; lia|lia]. }
    assert (BELOW : forall a n, a + n <= ac_s1 F - k -> disjoint_from W a n).
    { intros a n B. unfold W. cbn [disjoint_from]. split; [left; exact B|exact I]. }
    assert (DJI : forall a n, a + n <= V_A F -> disjoint_from W a n).
    { intros a n B. apply BELOW. unfold SA_V_SIZE in VL; lia. }
    assert (DFR : disjoint_from W (ac_s1 F) 224).
    { unfold W. cbn [disjoint_from]. split; [right; lia|exact I]. }
    assert (ST : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { change (stk psegsAS m (ac_lo F) (ac_sp F)) in STK.
      destruct (stk_split psegsAS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as [_ HI].
      eapply stk_merge; [exact STLO| |lia].
      eapply (stk_transport_disjoint psegsAS); [exact HI|exact MU|exact WM|].
      replace (ac_sp F - ac_s1 F) with 224 by lia. exact DFR. }
    assert (FBND : 0 <= FB /\ FB + 1024 <= ATOP).
    { change (ABase.ablk FB (FB + 1024)) in BL.
      unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BL; lia. }
    assert (DFB : disjoint_from W FB 864) by (apply BELOW; lia).
    assert (DSH : disjoint_from W (shadow_of FB) 108).
    { apply ASpKitSA.disjoint_from_band; [exact AM| |];
        rewrite ShzArithA.shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply ASpPresSA.stdout_file_munchA; [exact SO|exact MU|apply DJI|apply DJI]; img_below. }
    assert (SZ' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0. eapply ASpKitSA.shz0_munch_band; [exact SZ0|exact MU|exact AM| | |]; unfold ARM_STACK_A; lia. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply ASpKitSA.scratch_okA_munchD; [exact SCR|reflexivity|exact MU|apply DJI; img_below ..|].
      intros b HB. assert (INB : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; exact HB).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) (arm_ctxA F FB) LA LBL m b HP INB) as (_ & _ & BR).
      apply BELOW; lia. }
    assert (V' : VAT psegsAS m' (V_A F) c).
    { unfold VAT. eapply ASpPresSA.rw_cells_munchD; [exact V|exact MU|].
      rewrite vcells_size. apply BELOW. unfold VSIZE, SA_V_SIZE in *; lia. }
    eapply (ArmFrameKitSA.arm_close_warm_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F FB RNG d d s s m m' W [] c c LA LBL errv lo mid sv);
      try eassumption; try reflexivity.
    - apply (ASpCloseSA.warmA_of_vsSA (arm_ctxA F FB) (ac_lo F + 4096)); [exact HW|apply Z.le_refl].
    - intros iv [].
    - intros a HA. eapply (disjoint_outside W 0 ABase.AIMG_HI); [apply DJI; unfold ABase.AIMG_HI; lia|lia].
  Qed.

End ArmReadKitSA.
