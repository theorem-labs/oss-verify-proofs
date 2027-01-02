(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA StdioFilesA ShadowA StackA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase ABytes AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA ShzArithA A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).

Section Entry.
Context {rc : runConstT}.

Lemma sa34_entry_old F (m : mem) : actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
  stk psegsAS m (ac_lo F) (ac_sp F) -> exists old, rw_cells psegsAS m (ac_s1 F+112) [C8 old].
Proof.
  intros (_ & _ & ROOM & _) SP ST. unfold SA_DS_FRAME, ARM_STACK_A in *.
  destruct (FreeFrameBand.stack_bytes psegsAS m _ _ (ac_s1 F+112) 8 ST ltac:(lia) ltac:(lia)) as [bs C].
  destruct (ABytes.c8_of_CB _ _ _ C) as (old & H & _). now exists old.
Qed.

Definition sa34_hwin F := [(V_A F+16,V_A F+24);(ac_s1 F+112,ac_s1 F+112+8);(ac_s1 F-16,ac_s1 F)].

Local Lemma sa34_vtop F : actx_okA F -> V_A F + SA_V_SIZE <= ATOP.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & FK & (cf & IN & VS) & _).
  specialize (FK _ IN). cbn [ABase.ab_addr ABase.ab_size] in FK.
  pose proof (ABase.ablk_lin _ _ FK) as (_ & _ & H & _). unfold V_A. lia.
Qed.

Variable librep : mem -> DS -> list Z -> list (AsanCtrl.aptr * Z * Z) -> list (AsanCtrl.aptr * Z * Z) -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.

Lemma sa34_hget_frames F FB RNG d s m c lo mid sv m' :
  actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ABase.ablk FB (FB+AFake_iface.fk_fsize SA_DS_FKC) ->
  MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
  munch (sa34_hwin F) m m' -> wmono psegsAS m m' ->
  (exists mid', dframeA F FB lo mid' sv m') /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
Proof.
  intros OK SP FBK MC LEN DF DK MU WM. apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  pose proof (sa34_vtop F OK) as VT. pose proof (arm_fb_apartSA librep hp AI F FB RNG d s m c LA LBL errv OK MO) as [_ AP].
  pose proof OK as (_ & LO & ROOM & SPAB & AB & _ & _ & _ & _ & _ & _ & _ & _ & _ & VR & _).
  pose proof (@ATOP_lo rc) as AL. pose proof (ABase.ablk_lin _ _ FBK) as (_ & FB0 & FBT & FB47).
  change (FB+1024<=ATOP) in FBT. change (FB+1024+8 <= 2^47) in FB47.
  unfold SA_DS_FRAME in SP. unfold ARM_STACK_A in ROOM.
  pose proof MO as (_ & _ & _ & _ & _ & HP & _).
  assert (ST : stk psegsAS m (ac_lo F) (ac_sp F)) by (unfold MemInvAo in MO; tauto).
  assert (ST' : stk psegsAS m' (ac_lo F) (ac_sp F)) by (eapply A_dkitF.stk_wmonoA; [exact ST|change (AddrAS.img_hi <= ac_lo F); lia|exact WM]).
  assert (AM : win_amem (sa34_hwin F)).
  { apply (win_vs_amem F (ac_s1 F-16)); [|exact VR|unfold HIGHMEM_LO; lia|lia].
    unfold win_vs, sa34_hwin, SA_V_SIZE.
    constructor; [left; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia|].
    constructor; [right; cbn [fst snd]; lia|constructor]. }
  split.
  - eapply (FreeFrameBand.preserve psegsAS (ac_s1 F) [CB 88 lo; C8 (wz FB); C8 (wz FB)]); [reflexivity|exact LEN|exact DF|exact MU|exact WM| | |].
    + cbn [sa34_hwin disjoint_from]. unfold SA_V_SIZE in VT. repeat split; lia.
    + cbn [sa34_hwin disjoint_from]. unfold SA_V_SIZE in VT. repeat split; lia.
    + eapply FreeFrameBand.stack_bytes; [exact ST'|lia|change (ac_s1 F+104+16<=ac_sp F); lia].
  - split.
    + eapply dfkA_keepSA; [exact DK|exact MU|exact WM| |].
      * cbn [sa34_hwin disjoint_from]. unfold SA_V_SIZE in AP. repeat split; lia.
      * eapply disjoint_from_band; [exact AM| |]; rewrite shadow_of_div; pose proof (div8_bounds FB); unfold SHB, HIGHMEM_LO; lia.
    + destruct (arm_site_ofSA F FB OK FBK) as (SITE & _).
      eapply presFA_weakenSA; [intros a H; right; exact H|].
      eapply (presF_armA AI (arm_ctxA F FB) RNG s LA LBL m m' (sa34_hwin F) [] HP SITE MU WM).
      * unfold sa34_hwin. apply warmA_cons_V; [change (V_A F <= V_A F+16); lia|change (V_A F+24 <= V_A F+SA_V_SIZE); unfold SA_V_SIZE; lia|].
        apply warmA_cons_stk; [change (ac_lo F+4096 <= ac_s1 F+112); lia|change (ac_s1 F+112+8 <= ac_sp F); lia|].
        apply warmA_cons_stk; [change (ac_lo F+4096 <= ac_s1 F-16); lia|change (ac_s1 F <= ac_sp F); lia|apply warmA_nil].
      * intros iv [].
Qed.

Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
  (forall a, 0<=a<2^64 -> ((exists b, In b LBL /\ ab3_addr b<=a<ab3_addr b+ab3_size b) \/
   (exists b, In b (lib_arenaA LA) /\ ab3_addr b<=a<ab3_addr b+ab3_size b) \/ A_DSLC_LO<=a<A_DSLC_HI \/
   (exists x, ((exists b, In b LBL /\ ab3_addr b<=x<ab3_addr b+ab3_size b) \/
    (exists b, In b (lib_arenaA LA) /\ ab3_addr b<=x<ab3_addr b+ab3_size b)) /\ a=shadow_of x)) ->
   m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a)<>None -> wview psegsAS m' (Mem.wa a)<>None)) ->
  arena_blocks_ofA d LA -> librep m' d ps LA LBL.
Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d'=d_h d -> d_t d'=d_t d ->
  d_blocks d'=d_blocks d -> d_arena d'=d_arena d -> librep m d' ps LA LBL.
Hypothesis GS_FRAME : forall m m', glob_shzSA m -> (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
  m' (Mem.wa (shadow_of a))=m (Mem.wa (shadow_of a)) /\ (wview psegsAS m (Mem.wa (shadow_of a))<>None ->
  wview psegsAS m' (Mem.wa (shadow_of a))<>None)) -> glob_shzSA m'.
Hypothesis ACI_FILE : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv<=RSTDOUT /\ RSTDOUT+232<=snd iv.
Hypothesis ACI_BUF : exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv<=RSTDOUT_BUF /\ RSTDOUT_BUF+1024<=snd iv.

Lemma sa34_entry_close F FB RNG d s m c lo mid sv m' :
  actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ABase.ablk FB (FB+AFake_iface.fk_fsize SA_DS_FKC) ->
  MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
  munch [(ac_s1 F+112,ac_s1 F+120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\ (exists mid', dframeA F FB lo mid' sv m') /\
  dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
Proof.
  intros OK SP FBK MC LEN DF DK MU WM MI. split.
  2:{ apply (sa34_hget_frames F FB RNG d s m c lo mid sv m' OK SP FBK MC LEN DF DK); [|exact WM].
      eapply munch_weaken; [|exact MU]. intros x. cbn [sa34_hwin outside]. intuition lia. }
  destruct (arm_site_ofSA F FB OK FBK) as (SITE & _). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  pose proof (sa34_vtop F OK) as VT. pose proof OK as (_ & LO & ROOM & SPAB & AB & _).
  pose proof (@ATOP_lo rc) as AL. unfold SA_DS_FRAME in SP. unfold ARM_STACK_A in ROOM.
  pose proof MO as (V & REL & WF & _ & SCR & HP & _ & _ & SO & _).
  assert (ST : stk psegsAS m (ac_lo F) (ac_sp F)) by (unfold MemInvAo in MO; tauto).
  assert (SH : stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A) by (unfold MemInvAo in MO; tauto).
  assert (SYS : TrampSysStmtSA.sys_cells m (zt_sys (d_t d))) by (unfold MemInvAo in MO; tauto).
  assert (SB : sbufs_cellsA m) by (unfold MemInvAo in MO; tauto).
  assert (OUT : forall x, 0<=x<ABase.AIMG_HI -> outside [(ac_s1 F+112,ac_s1 F+120)] x).
  { intros x X. cbn [outside]. unfold ABase.AIMG_HI in X. split; [lia|exact I]. }
  destruct (statics_keepSA m m' _ _ MU WM OUT SYS SB) as [SYS' SB'].
  eapply (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
    (arm_ctxA F FB) RNG d d s s m m' _ [] c c LA LBL errv MO SITE MU WM);
    try reflexivity; try assumption.
  - apply warmA_cons_stk; [change (ac_lo F+4096 <= ac_s1 F+112); lia|change (ac_s1 F+120 <= ac_sp F); lia|apply warmA_nil].
  - intros iv [].
  - apply A_dkitF.stk_wmonoA with (m:=m); [exact ST|change (AddrAS.img_hi <= ac_lo F); lia|exact WM].
  - eapply ASpPresSA.stdout_file_munchA; [exact SO|exact MU| |]; cbn [disjoint_from]; (split; [left; lia|exact I]).
  - unfold stk_shz0 in *. eapply shz0_munch_band; [exact SH|exact MU| | | |].
    + constructor; [|constructor]. unfold amem_rng, HIGHMEM_LO; cbn [fst snd]; lia.
    + change (0<=ac_sp F-ARM_STACK_A). unfold ARM_STACK_A. lia.
    + unfold ARM_STACK_A; lia.
    + change (ac_sp F-ARM_STACK_A+ARM_STACK_A<=2^47). lia.
  - eapply scratch_okA_munchD; [exact SCR|reflexivity|exact MU| | | | |].
    1-4: cbn [disjoint_from]; split; [left; lia|exact I].
    intros b IN. assert (IN' : In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; auto).
    pose proof (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HP IN') as (_ & _ & B). cbn [disjoint_from]; split; [left; lia|exact I].
  - unfold VAT in *. eapply rw_cells_transport; [exact V|exact MU|exact WM|]. rewrite vcells_size. change (disjoint_from [(ac_s1 F+112,ac_s1 F+120)] (V_A F) SA_V_SIZE). cbn [disjoint_from]; split; [left; lia|exact I].
  - unfold MemInvAo in MO; tauto.
Qed.
End Entry.
