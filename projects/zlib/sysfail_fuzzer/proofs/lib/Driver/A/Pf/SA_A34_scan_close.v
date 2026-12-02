(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame DASImg ShadowA ShadowWrA LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ASpPresSA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA A_zallocA ASpKitTDSA LawsGlueA LibLawsFdSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmIcptVuKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_S08_TD_bodies.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A34_forget SA_A34_forget_clear SA_A34_row_memory SA_A34_scan_env SA_A34_fd SA_A34_icpt.
Import -(notations) DslBytes DslState DslZlibS.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Section Close.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.
Hypothesis LR_KINDS : LawsGlueA.LR_KINDS_lawA librep hp.
Hypothesis LR_HP_NONE : LawsGlueA.LR_HP_NONE_lawA hp.
Hypothesis LR_FD34 : LibLawsFdSlotA.LR_FD_SLOT_lawA librep.
Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
  (forall a, 0 <= a < 2^64 ->
    ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/
     (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ A_DSLC_LO <= a < A_DSLC_HI \/
     (exists x, ((exists b, In b LBL /\ ab3_addr b <= x < ab3_addr b + ab3_size b) \/
                 (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= x < ab3_addr b + ab3_size b)) /\ a = shadow_of x)) ->
    m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
  arena_blocks_ofA d LA -> librep m' d ps LA LBL.
Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
  d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
  (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
     m' (wa (shadow_of a)) = m (wa (shadow_of a)) /\
     (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) -> glob_shzSA m'.
Hypothesis ACI_FILE : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT /\ RSTDOUT+232 <= snd iv.
Hypothesis ACI_BUF : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF+1024 <= snd iv.
Hypothesis LR_FD_DROP : ArmIcptVuKitSA.LR_FD_DROP_lawA librep.

Lemma sa34_scan_close F FB RNG (d : DS) s m c LA LBL errv lo mid sv fd (Q : machine_state -> Prop) FR fc
    (ra gp tp t0 t1 t2 s0 s2 s3 s5 s7 s8 s9 s10 t3 t4 t5 t6 a0 a1 a2 a3 a4 a5 a6 a7 : word) :
  actx_okA F -> fpA F RNG -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ABase.ablk FB (FB+AFake_iface.fk_fsize SA_DS_FKC) ->
  MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
  length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
  0 <= fd+1 < 2^64 -> rw_cells psegsAS m (ac_s1 F+112) [C8 (wz fd)] ->
  (forall m' c' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
    MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_h d (forget_fd fd (d_h d))) s m' c' ->
    dframeA F FB lo mid sv m' -> dfkA FB m' -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' ->
    rw_cells psegsAS m' (ac_s1 F+112) [C8 (wz fd)] ->
    evtF psegsAS RNG Q (MS (mkR ra' (wz (ac_s1 F)) gp tp t0' t1' t2' s0 (wz (ac_s1 F)) a0' a1' a2' a3' a4' a5' a6' a7'
      s2 s3 (wz (V_A F)) s5 (wz (fd+1)) s7 s8 s9 s10 (wz SHB) t3' t4' t5' t6') FR (wz forget34_exit) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (mkR ra (wz (ac_s1 F)) gp tp t0 t1 t2 s0 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 (wz (V_A F)) s5 (wz (fd+1)) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6) FR (wz forget34_start) fc None m (seg_rom psegsAS)).
Proof.
  intros AOK FP ESP FBK MO LSV DF FK PR FD K.
  pose proof (actx_okA_site F AOK) as (SA & LO & ROOM & SP & TOP & FA & INB & ALTOP & FKR & FKA & (cf & INF & FIT) & U2 & U1 & VR & VIM & VHIGH & ATR).
  destruct FP as (FST & _ & FI & _ & _ & FV & FVS & _).
  pose proof (sa34_scan_wf librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv INB MO) as WFC.
  pose proof MO as (VT & REL & WF & _ & _ & _ & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & STK & _ & RT & SSK & _ & SZ & _ & VHU & _ & _ & _ & _ & GZ & _).
  change (VAT psegsAS m (V_A F) c) in VT. change (shz0 psegsAS m (V_A F) VSIZE) in SZ.
  assert (HR : hs_rel hp (d_h d) (mv_h c)) by (unfold vm_rel in REL; tauto).
  pose proof (vw_h_len _ WF) as DL. pose proof (wf_h_len _ WFC) as HL. unfold NHANDLES in HL.
  assert (V8 : V_A F mod 8 = 0) by (unfold V_A, SA_V_OFF; Z.div_mod_to_equations; lia).
  eapply sa34_forget_walk with (v:=c); [exact VT|exact WFC|exact VR|exact V8|exact PR|exact SZ|exact FV|exact FVS| |].
  - intros NOM b0 b1 b3 b6 b7.
    assert (ID : forget_fd fd (d_h d) = d_h d).
    { unfold forget_fd. apply S_A34_proof.forget_first_none. intros j J.
      destruct (S_A34_proof.ff_match K_FD (same_fd fd) (nth j (d_h d) h_empty)) eqn:M; [|reflexivity].
      destruct (proj1 (sa34_fd_match librep hp LR_KINDS LR_FD34 m d c LA LBL fd j LR HR DL ltac:(lia)) M) as [n X].
      exfalso. apply (NOM (Z.of_nat j) n ltac:(lia)). now rewrite Nat2Z.id. }
    assert (DI : sd_h d (forget_fd fd (d_h d)) = d) by (rewrite ID; destruct d; reflexivity).
    eapply K with (c':=c); [rewrite DI; exists LA, LBL, errv; exact MO|exact DF|exact FK|apply presFA_refl|exact FD].
  - intros i n IR PRE NTH.
    set (V := V_A F). set (h := ac_s1 F). set (B := V+24*i+192).
    assert (VB : V+VSIZE <= ATOP).
    { pose proof (FKA _ INF) as AB. cbn [ABase.ab_addr ABase.ab_size] in AB. pose proof (ABase.ablk_lin _ _ AB).
      unfold V, V_A, VSIZE, SA_V_SIZE in *; lia. }
    assert (VL : 0 <= V /\ V+VSIZE <= 2^47) by (unfold V, VSIZE, amem_rng, SA_V_SIZE, SHB, HIGHMEM_LO in *; lia).
    assert (GEO : ac_lo F <= h-4096 /\ 0 <= h-4096 /\ HIGHMEM_LO <= h-4096 /\ h <= ac_sp F-32 /\ h+120 <= 2^47).
    { pose proof (@ATOP_lo rc). unfold h, ARM_STACK_A, SA_DS_FRAME, HIGHMEM_LO in *; lia. }
    assert (HU : bv_unsigned (wz h) = h) by (apply wa_unsigned; lia).
    assert (BND : V <= B /\ B+24 <= V+VSIZE) by (unfold B, VSIZE; lia).
    assert (SD : SHB <= shadow_of (h-4096) /\ shadow_of (h-4096) + Z.of_nat (nshz (h-4096) 4096) <= HIGHMEM_LO)
      by (apply sa34_scan_shadow; lia).
    assert (VD : SHB <= shadow_of V /\ shadow_of V + Z.of_nat (nshz V VSIZE) <= HIGHMEM_LO)
      by (apply sa34_scan_shadow; unfold VSIZE in *; lia).
    assert (ALT : V+VSIZE <= SHB \/ HIGHMEM_LO <= V) by (unfold amem_rng in VR; change SA_V_SIZE with VSIZE in VR; unfold V; tauto).
    assert (OUT : forall x, V <= x < V+VSIZE -> ~ MemRel.in_franges (stk_out h 4096) x).
    { intros x X. cbn [stk_out MemRel.in_franges]. intuition lia. }
    pose proof (sa34_forget_cell m V c i (fd+1) n VT WFC ltac:(lia) NTH) as CELL.
    eapply sa34_forget_store with (n:=n); [exact IR|exact V8|exact VR|exact CELL|exact MI|exact SZ|exact FV|exact FVS|].
    intros mk STORE WM MIK VE. fold V B h in STORE, VE |- *.
    assert (SZK : shz0 psegsAS mk V VSIZE).
    { eapply shz0_munchA; [exact SZ|exact STORE|]. cbn [disjoint_from]. intuition lia. }
    assert (VHUK : A_hclearA.vhull_ok RNG mk V).
    { destruct VHU as [W R]. split; [unfold shw in *; eapply wr_at_transport; [exact W|exact WM]|exact R]. }
    assert (RTK : RtCellsA.rt_cellsA mk).
    { eapply A_hclearA.rt_cellsA_munch; [exact RT|exact STORE|exact WM|]. intros x X. pose proof (sa34_scan_static _ X).
      cbn [outside]. unfold B, V in *. intuition lia. }
    assert (SSH : stk_shz0 psegsAS mk h 4096).
    { unfold stk_shz0. eapply shz0_munchA; [|exact STORE|cbn [disjoint_from]; intuition lia].
      unfold stk_shz0 in SSK. eapply shz0_sub; [| | | | |exact SSK];
        change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in *; unfold ARM_STACK_A, SA_DS_FRAME, h in *; pose proof (@ATOP_lo rc); lia. }
    assert (MAP : MemRel.mapped mk (h-4096) 4096).
    { assert (MM : MemRel.mapped m (h-4096) 4096).
      { eapply A_hclearA.stk_mapped; [exact STK| | |]; change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in *;
        change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in *; unfold V in *; lia. }
      intros x X. rewrite (STORE x); [exact (MM x X)|cbn [outside]; intuition lia]. }
    assert (FS : rng RNG (h-4096) 4096) by (eapply rng_sub; [exact FST|lia|lia]).
    eapply sa34_forget_memset with (n:=n); [exact IR|exact V8|exact VR|exact VIM|exact VE|exact SZK|exact VHUK|exact RTK|exact MIK| | | | | |exact FI| |exact FV|];
      try (rewrite HU; change Callee6a.AM_STK with 4096; first [exact SSH|exact MAP|exact FS|left; unfold B in *; lia|lia]).
    intros ms POST. replace (V+24*i+200) with (B+8) in POST by (unfold B; ring).
    eapply (sa34_forget_return forget34_exit); [exact VE|apply ret_pc_even; vm_compute; repeat split; congruence| |exact POST|].
    + intros x X. rewrite HU. apply OUT. lia.
    + intros u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' ZERO FIL RAW SH GROW MI'.
      rewrite HU in RAW, SH. change Callee6a.AM_STK with 4096 in RAW, SH.
      destruct (sa34_row_effects B (fd+1) n (stk_out h 4096) m mk m' ltac:(unfold B, V; lia) STORE VE RAW GROW) as [AG GR].
      set (c' := VmCells.set_h c (A_hclearA.hclear_list (mv_h c) (Z.to_nat i))).
      set (d' := sd_h d (forget_fd fd (d_h d))).
      assert (VF : VAT psegsAS m' V c').
      { eapply sa34_forget_vat; [exact VT|exact WFC|exact IR|exact NTH|exact ZERO|exact (A_zallocA.agree_out_munch _ _ _ AG)|].
        intros x VX NX. specialize (OUT x VX). cbn [stk_out MemRel.in_franges] in OUT.
        cbn [A_zallocA.fr_ivs stk_out outside]. unfold B in *. intuition lia. }
      assert (IL : (Z.to_nat i < length (mv_h c))%nat) by lia.
      pose proof (sa34_forget_model librep hp LR_KINDS LR_FD34 m d c LA LBL fd i n LR HR DL IR PRE NTH) as FORGET.
      assert (DH : d' = ArmSpecSA.hclr (Z.to_N i) d).
      { unfold d', ArmSpecSA.hclr. rewrite FORGET. unfold forget_slot. replace (N.of_nat (Z.to_nat i)) with (Z.to_N i) by lia. reflexivity. }
      assert (RM : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
      { rewrite DH. unfold c'. eapply ASpKitTDSA.vm_rel_hclrA; [exact LR_HP_NONE|exact REL|lia|exact IL]. }
      assert (WF' : vm_wf d') by (rewrite DH; apply ASpKitTDSA.vm_wf_hclrA; exact WF).
      assert (PAY : h_p (nth (Z.to_nat i) (d_h d) h_empty) = Some (ZO_fd fd)).
      { pose proof (proj2 (sa34_fd_match librep hp LR_KINDS LR_FD34 m d c LA LBL fd (Z.to_nat i) LR HR DL ltac:(lia))
                         (ex_intro _ n NTH)) as MATCH.
        unfold S_A34_proof.ff_match in MATCH. apply Bool.andb_true_iff in MATCH as [_ MATCH].
        destruct (h_p (nth (Z.to_nat i) (d_h d) h_empty)) as [o|]; [|discriminate].
        destruct o; cbn [same_fd] in MATCH; try discriminate. apply Z.eqb_eq in MATCH; now subst. }
      pose proof (ArmIcptVuKitSA.arm_close_icpt_VuSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF LR_FD_DROP
         F FB RNG d d' s m m' c c' LA LBL errv lo mid sv B 24 (Z.to_nat i) fd
         AOK ESP FBK MO LSV DF FK AG SH GR MI' (proj1 BND) (proj2 BND) ltac:(lia) VF RM WF' eq_refl IL eq_refl FORGET PAY
         eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
         ltac:(rewrite DH; apply SA_S08_TD_bodies.gz_bound_hclrSA; assumption)) as (MC & DF' & FK' & PRES).
      eapply K with (c':=c'); [exact MC|exact DF'|exact FK'|exact PRES|].
      eapply rw_cells_agree; [exact FD|exact AG|]. intros x X.
      change (h+112 <= x < h+112+8) in X. cbn [MemRel.in_franges stk_out]. intuition lia.
Qed.
End Close.
