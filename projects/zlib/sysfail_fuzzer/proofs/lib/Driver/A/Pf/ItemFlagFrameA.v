(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA ArmKitSimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbg39" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

Definition read_window (va sp : Z) : list ivl := [(va + 16, va + 24); (va + 576, va + 584); (sp - 16, sp)].
Lemma read_window_sub2 : forall va sp, sub_fp [(va + 16, va + 24); (va + 576, va + 584); (sp - 8, sp)] (read_window va sp).
Proof.
  intros va sp x O. unfold read_window in O.
  first [ (cbn in *; intuition lia)
        | (unfold outside in *; cbn in *; intuition lia)
        | (idtac; match goal with |- ?G => idtac G end; match type of O with ?T => idtac T end; fail 1) ].
Qed.

Local Ltac img_below :=
  match goal with
  | VIM : AddrAS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

Section Pre39.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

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

  Lemma read_window_vs : forall F sp, sp <= ac_sp F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs F (sp - 16) (read_window (V_A F) sp).
  Proof using Type.
    intros F sp SPT. unfold read_window, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
    apply Forall_cons; [left; cbn [fst snd]; unfold SA_V_SIZE; lia|].
    apply Forall_cons; [right; cbn [fst snd]; lia|]. apply Forall_nil.
  Qed.

  Lemma minv_reads : forall F (RNG : footprint) (d d' : DS) s m m' (c c' : vmc) sp,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> 0 < zlength (d_prog d) ->
    ac_lo F + 4096 <= sp - 16 -> sp <= ac_sp F ->
    munch (read_window (V_A F) sp) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) sp -> VAT psegsAS m' (V_A F) c' ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvAc librep hp AI F RNG d' s m' c'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F RNG d d' s m m' c c' sp AOK MIc PLP LK SPT MU WM MI' STL' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MIc PLP)
      as (WFC & PRE & RO & SHB0 & SZV0 & SZP0 & RV & RP & VIM & PLP').
    pose proof MIc as MIc0. apply MemInvAc_iff in MIc0. destruct MIc0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & ASTR).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (ArmReadKitSA.v_belowA F AOK) as VLO.
    destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as (STL & STH).
    pose proof (read_window_vs F sp SPT) as HW.
    assert (WA : warmA F (read_window (V_A F) sp) [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact HW| exact LK]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem (read_window (V_A F) sp)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | unfold ARM_STACK_A in *; lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from (read_window (V_A F) sp) A n).
    { intros A n H1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.disjoint_from_vs;
        [exact HW| left; exact H1| left; unfold SA_V_SIZE in VLO; lia]. }
    assert (STH' : stk psegsAS m' sp (ac_sp F)).
    { eapply (stk_transport_disjoint psegsAS); [exact STH| exact MU| exact WM|].
      first [ (unfold read_window; cbn [disjoint_from]; unfold SA_V_SIZE in VLO; lia) ]. }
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
             (read_window (V_A F) sp) [] c c' LA LBL errv MO AOK MU WM WA SI MI' STK' SO' eq_refl SZ0' SCR' V' REL' WF'
             EAR EHV EA EH ET EB EP EC ES EN SYS' SB' GZ').
  Qed.

  Lemma presF_reads : forall F (RNG : footprint) (d : DS) s m m' c sp,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c -> ac_lo F + 4096 <= sp - 16 -> sp <= ac_sp F ->
    munch (read_window (V_A F) sp) m m' -> wmono psegsAS m m' -> presFA AI F (winVA F) m m'.
  Proof using Type.
    intros F RNG d s m m' c sp AOK MIc LK SPT MU WM.
    apply MemInvAc_iff in MIc. destruct MIc as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    assert (WA : warmA F (read_window (V_A F) sp) [])
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA; [exact (read_window_vs F sp SPT)| exact LK]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    exact (presF_armA AI F RNG s LA LBL m m' (read_window (V_A F) sp) [] HP AOK MU WM WA SI).
  Qed.

  Lemma flag_okay : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d -> flag_ok c.
  Proof using Type.
    intros PAY CFG d c R W.
    pose proof (vw_bits _ W) as RB. pose proof (vw_nbits _ W) as RNB.
    assert (EB : mv_bits c = d_bits d /\ mv_nbits c = d_nbits d).
    { clear - R. unfold vm_rel in R.
      repeat match type of R with _ /\ _ => let H := fresh "RH" in destruct R as [H R] end.
      split; first [ assumption | (symmetry; assumption) ]. }
    unfold flag_ok. destruct EB as [EB1 EB2]. rewrite EB1, EB2.
    first [ lia ].
  Qed.
End Pre39.
