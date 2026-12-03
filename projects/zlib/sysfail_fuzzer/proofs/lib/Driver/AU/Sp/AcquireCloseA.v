(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StdoutGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ArmStmtSAUx.
Local Open Scope Z_scope.
#[local] Abbreviation blk := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := (mem -> DS -> list Z -> list blk -> list blk -> Prop).

Ltac off_hook inside :=
  let H := fresh "hook" in let test := fresh "apart" in intro H; unfold A_hookStmt.hook_XA in H; destruct H as [H|H];
  match type of inside with ?low <= _ < ?high => match type of H with ?base <= _ < ?top =>
    assert (test : (top <=? low) || (high <=? base) = true) by (vm_compute; reflexivity);
    apply Bool.orb_true_iff in test; rewrite !Z.leb_le in test; lia end end.

Lemma isolate F LA LBL NL a : In a (LBa F LA (NL ++ LBL)) -> In a (LBa F LA LBL) \/ In a (map to_ablock NL).
Proof.
  unfold LBa. rewrite !map_app. intro H; repeat rewrite in_app_iff in H; repeat rewrite in_app_iff; tauto.
Qed.

Lemma client {rc : runConstT} F LA LBL NL CI sp x :
  AMalloc_iface.aclient_addr CI (LBa F LA (NL ++ LBL)) sp x ->
  AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp x \/ in_ablk3 NL x.
Proof.
  intros [H|[H|[(b & Hb & R)|(a & [H|[H|(k & A & n & H & R)]] & ->)]]].
  - left; now left.
  - left; right; now left.
  - destruct (isolate _ _ _ _ _ Hb) as [old|new].
    + left; right; right; left; now exists b.
    + apply in_map_iff in new as ([[p A] n] & <- & H); right; now exists (p,A,n).
  - left; right; right; right; exists a; split; [now left|reflexivity].
  - left; right; right; right; exists a; split; [right; now left|reflexivity].
  - destruct (isolate _ _ _ _ _ H) as [old|new].
    + left; right; right; right; exists a; split; [right; right; now exists k,A,n|reflexivity].
    + apply in_map_iff in new as ([[p A'] n'] & E & _); discriminate.
Qed.

Section Grant.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := AInstanceFSAU.AI_SA.
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).
  Lemma close_native (rep : LR) : ZdKillCloseAS.minvc_close_killA_stmt rep hpA AI.
  Proof.
    apply ZdKillCloseAS.minvc_close_killA.
    all: first [CoreCallsAU.operation_frame |CoreCallsAU.operation_cell
         |exact RelroCellsAS.got_std_lawA_ok |exact RelroCellsAS.stdc_lawA_ok
         |rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity].
  Qed.

  Lemma close (rep rep' : LR) F rng rng' d d' s s' m m' c LA LBL NL er sp X :
    actx_siteA F -> MemInvAo rep hpA AI F rng d s m c LA LBL er ->
    ac_lo F <= sp -> sp <= ac_sp F -> AFpZone.fpk (ac_L F) rng rng' ->
    (forall a, 0 <= a < 2^64 -> AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    (forall a, X a -> (exists b, In b (lib_arenaA LA) /\ ab3_addr b + 16 <= a < ab3_addr b + ab3_size b) \/ A_hookStmt.hook_XA a) ->
    AMalloc_iface.AHEAP AI (ac_L F) rng' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
    aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegsAUS m' -> RtCellsA.rt_cellsA m' -> stk psegsAUS m' (ac_lo F) sp ->
    vm_rel hpA (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_h d' = d_h d -> d_steps d' = d_steps d -> rep' m' d' (pws c) LA (NL ++ LBL) ->
    MemInvAo rep' hpA AI F rng' d' s' m' c LA (NL ++ LBL) er.
  Proof.
    intros ctx inv lo hi fp keep loc heap' so ef mi rt stk' rel wf ar et prog cfg handles steps rep_after.
    pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sys & buf & gz).
    assert (guard : forall a, ABase.in_ranges CI a -> ~ A_hookStmt.hook_XA a -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros a (iv & inside & bounds) off. pose proof (AMalloc_iface.AI_aci_lo AI iv inside) as Low.
      pose proof (AMalloc_iface.AI_aci_img AI iv inside) as High.
      refine (proj1 (keep a _ _ _)); [unfold ABase.AIMG_HI in *; lia|right; left; now exists iv|].
      intro H. destruct (loc _ H) as [(b & Hb & R)|Hh]; [|contradiction].
      assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hb)).
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock b) heap (In_LBa_l F LA LBL b Hb')) as [LB _].
      destruct b as [[p A] n]. change (ABase.AIMG_HI <= A) in LB. change (A + 16 <= a < A + n) in R. lia. }
    eapply (close_native rep rep' F rng rng' d d' s s' m m' c LA LBL (NL ++ LBL) er sp (fun a => X a \/ in_ablk3 NL a));
      try eassumption.
    - intros a Hx HC off. apply keep; [exact Hx| |tauto]. destruct (client F LA LBL NL CI sp a HC); tauto.
    - intros a [w | (b & Hb & R)]. destruct (loc _ w) as [Q|Q]; [left|right;left]; exact Q.
      right; right; exists b; split; [apply in_or_app; now left|exact R].
    - rewrite et. apply (KillKeepSA.sys_cells_agreeSA m m' _ sys).
      intros a inside. apply guard; [rewrite AInstanceFSAU.AI_SA_aci; eapply GlobalShadowAU.covb_in_ranges; [exact inside|vm_compute;reflexivity]|].
      off_hook inside.
    - apply (KillKeepSA.sbufs_cellsA_agree m m' buf). intros a [inside|[inside|[inside|inside]]]; apply guard.
      all: first [solve [rewrite AInstanceFSAU.AI_SA_aci; eapply GlobalShadowAU.covb_in_ranges; [exact inside|vm_compute;reflexivity]] | off_hook inside].
    - intros j g Hj Hg. rewrite steps. apply (gz _ _ Hj). now rewrite <- handles.
    - exact (StdoutGrantAU.keep F rng (psa_m s) LA LBL m m' sp X heap keep loc).
  Qed.
End Grant.
