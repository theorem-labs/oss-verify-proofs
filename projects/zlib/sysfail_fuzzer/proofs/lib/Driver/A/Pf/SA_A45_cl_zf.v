(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA DsFrameSA ShzArithA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemFlagFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation ctx45 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ctx45.
#[local] Abbreviation st45c := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c.
#[local] Abbreviation flag_lo45 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_frame.flag_lo45.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbg45z" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

Local Ltac img_below :=
  match goal with
  | VIM : AddrAS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

Section Arm45ClZf.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Variable IO45 : actxA -> footprint -> mem -> list Z -> Prop.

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

  Lemma cell_vs45 : forall (G : actxA) (lo8 : Z), lo8 + 8 <= ac_sp G ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs G (lo8 - 8) [(lo8, lo8 + 8)].
  Proof using Type.
    intros G lo8 SPT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
    apply Forall_cons; [| apply Forall_nil].
    first [ (right; cbn [fst snd]; lia) ].
  Qed.

  Lemma keep_cell45 : forall (G : actxA) (RNG : footprint) (d : DS) s m m' (c : vmc) (lo8 hi8 : Z) (w : word),
    actx_siteA G -> MemInvAc librep hp AI G RNG d s m c -> hi8 = lo8 + 8 ->
    ac_lo G + 4096 <= lo8 - 8 -> hi8 <= ac_sp G ->
    munch [(lo8, hi8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    rw_cells psegsAS m' lo8 [C8 w] ->
    MemInvAc librep hp AI G RNG d s m' c.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros G RNG d s m m' c lo8 hi8 w AOK MIc EH8 LK SPT MU WM MI' C. subst hi8.
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (VLO : V_A G + SA_V_SIZE <= ac_lo G)
      by first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.v_belowA G AOK)
               | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.v_belowA; exact AOK) ].
    pose proof (cell_vs45 G lo8 SPT) as HW.
    assert (WA : warmA G [(lo8, lo8 + 8)] [])
      by first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| exact LK]) ].
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(lo8, lo8 + 8)]).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
                 [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
                 | unfold ARM_STACK_A in *; lia]) ]. }
    assert (DJI : forall A n, A + n <= V_A G -> disjoint_from [(lo8, lo8 + 8)] A n).
    { intros A n H1.
      first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
                 [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; lia]) ]. }

    destruct (stk_split psegsAS m (ac_lo G) lo8 (ac_sp G) STK ltac:(lia)) as (STL & STM).
    destruct (stk_split psegsAS m lo8 (lo8 + 8) (ac_sp G) STM ltac:(lia)) as (_ & STH).
    assert (STL' : stk psegsAS m' (ac_lo G) lo8).
    { eapply (stk_transport_disjoint psegsAS); [exact STL| exact MU| exact WM|].
      first [ (cbn [disjoint_from]; lia) | (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I) ]. }
    assert (STC' : stk psegsAS m' lo8 (lo8 + 8))
      by first [ exact (stk_of_rw_cells psegsAS m' lo8 [C8 w] C) ].
    assert (STH' : stk psegsAS m' (lo8 + 8) (ac_sp G)).
    { eapply (stk_transport_disjoint psegsAS); [exact STH| exact MU| exact WM|].
      first [ (cbn [disjoint_from]; lia) | (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I) ]. }
    assert (STK' : stk psegsAS m' (ac_lo G) (ac_sp G)).
    { eapply stk_merge; [exact STL'| eapply stk_merge; [exact STC'| exact STH'| lia]| lia]. }
    assert (SO' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below ]. }
    assert (SZ0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 psegsAS m' (ac_sp G) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0 in *.
      first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
               unfold ARM_STACK_A in *; lia) ]. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| reflexivity| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below ]..|].
      intros b Hb. assert (HbL2 : In b (ac_lb G ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (V_apart_blk AI G 0 RNG s LA LBL m HP AOK b HbL2) as VB.
      pose proof (blkA_range AI (ac_L G) RNG (psa_m s) G LA LBL m b HP HbL2) as (_ & _ & BR).
      first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
                 [exact HW| lia| left; unfold ARM_STACK_A in *; lia]) ]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d))).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. first [ lia ]. }
    assert (SB' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. apply DJI.
      first [ lia ]. }

    assert (V' : VAT psegsAS m' (V_A G) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      first [ (rewrite vcells_size; unfold VSIZE; cbn [disjoint_from]; unfold SA_V_SIZE in VLO; lia)
            | (rewrite vcells_size; unfold VSIZE; cbn [disjoint_from fst snd]; unfold SA_V_SIZE in VLO;
               repeat (split; [lia|]); exact I) ]. }
    first [ exact (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF G RNG d d s s m m'
                     [(lo8, lo8 + 8)] [] c c LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V' REL WF
                     eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl SYS' SB' GZB) ].
  Qed.

  Lemma presF_cell45 : forall (G : actxA) (RNG : footprint) (d : DS) s m m' (c : vmc) (lo8 hi8 : Z),
    actx_siteA G -> MemInvAc librep hp AI G RNG d s m c -> hi8 = lo8 + 8 ->
    ac_lo G + 4096 <= lo8 - 8 -> hi8 <= ac_sp G ->
    munch [(lo8, hi8)] m m' -> wmono psegsAS m m' -> presFA AI G (winVA G) m m'.
  Proof using Type.
    intros G RNG d s m m' c lo8 hi8 AOK MIc EH8 LK SPT MU WM. subst hi8.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (WA : warmA G [(lo8, lo8 + 8)] [])
      by first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact (cell_vs45 G lo8 SPT)| exact LK]) ].
    assert (SI : scr_ivsA LA []) by (intros iv []).
    first [ exact (presF_armA AI G RNG s LA LBL m m' [(lo8, lo8 + 8)] [] HP AOK MU WM WA SI) ].
  Qed.

  Hypothesis IOKZ45 : forall (F : actxA) (FB : Z) (RNG : footprint) (m m1 : mem) (sv : list word) (bs : list Z),
    ctx45 RESV F FB sv -> IO45 F RNG m bs ->
    munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> IO45 F RNG m1 bs.

  Theorem ZF45_cl2 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc)
      (sv : list word) (zw zw' : word) (bs : list Z),
    ctx45 RESV F FB sv -> st45c librep hp AI F FB RNG d s m c sv zw -> IO45 F RNG m bs ->
    munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    rw_cells psegsAS m1 (ac_s1 F + 80) [C8 zw'] ->
    st45c librep hp AI F FB RNG d s m1 c sv zw' /\ IO45 F RNG m1 bs /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF IOKZ45.
    intros F FB RNG d s m m1 c sv zw zw' bs CTX ST IO MU WM MI1 C1.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45 in ST.
    destruct ST as (FP & MC & ((lo & mid & DFR) & ZC) & DFK & MI0 & GLB).
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    pose proof AOK as (_ & _ & ALS & _).
    assert (LK : ac_lo (arm_ctxA F FB) + 4096 <= (ac_s1 F + 80) - 8)
      by first [ (change (ac_lo (arm_ctxA F FB)) with (ac_lo F); unfold ARM_STACK_A, SA_DS_FRAME in *; lia) ].
    assert (SPT : ac_s1 F + 88 <= ac_sp (arm_ctxA F FB))
      by first [ (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold SA_DS_FRAME in *; lia) ].
    assert (EH8 : ac_s1 F + 88 = ac_s1 F + 80 + 8) by lia.
    assert (MC1 : MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m1 c)
      by first [ exact (keep_cell45 (arm_ctxA F FB) RNG d s m m1 c (ac_s1 F + 80) (ac_s1 F + 88) zw'
                          ASITE MC EH8 LK SPT MU WM MI1 C1) ].
    assert (PV : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m1)
      by first [ exact (presF_cell45 (arm_ctxA F FB) RNG d s m m1 c (ac_s1 F + 80) (ac_s1 F + 88)
                          ASITE MC EH8 LK SPT MU WM) ].
    assert (PARM : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_weaken; [exact PV|].
      intros a Ha. right. exact Ha. }
    assert (DK1 : dfkA FB m1).
    { pose proof MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & REST0).
      first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.dfk_presA; [exact AOK| exact HP| exact PV| exact DFK]) ]. }
    assert (DF1 : dframeA F FB (flag_lo45 lo zw') mid sv m1).
    { first [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_frame.flag_frame45 F FB lo mid sv m m1 _ zw' LSV DFR MU WM) ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; lia)
              | (cbn [disjoint_from fst snd]; dbg45z "ZF2_FRAME_L") ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; lia)
              | (cbn [disjoint_from fst snd]; dbg45z "ZF2_FRAME_M") ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; lia)
              | (cbn [disjoint_from fst snd]; dbg45z "ZF2_FRAME_R") ].
      - exact C1. }
    pose proof MC1 as MC3.
    destruct MC3 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                     & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45.
      split; [exact FP|]. split; [exact MC1|].
      split; [split; [exists (flag_lo45 lo zw'), mid; exact DF1| exact C1]|].
      split; [exact DK1|]. split; [exact MI1| first [ exact GLOB' ]]. }
    split; [exact (IOKZ45 F FB RNG m m1 sv bs CTX IO MU)| exact PARM].
  Qed.
End Arm45ClZf.
