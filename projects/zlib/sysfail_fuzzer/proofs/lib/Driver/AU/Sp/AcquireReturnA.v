(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepAP AcquireCloseA AcquireHeadA AcquireMemoryA PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU DAUSImg.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation CI := (AMalloc_iface.aci AI).
#[local] Abbreviation fixed := LibRepFullA.librepFullAH.

Section NativeReturn.
  Context {rc : runConstT}.
  Variables (F : actxA) (p : AsanCtrl.aptr) (A : Z) (HA : Z -> option Z).
  Variables (R R' : ExecF.footprint) (s s' : PStateA) (m m' : mem) (d0 d d' : DS) (c : vmc).
  Variables (LA LBL NL : list (AsanCtrl.aptr * Z * Z)) (er : word) (sp : Z).
  #[local] Abbreviation head := ((p,A,128) :: LA).
  #[local] Abbreviation ptr := (A + 16).
  #[local] Abbreviation postrep := (fun rep => MemInvAo rep hpA AI F R' d' s' m' c head (NL ++ LBL) er).
  #[local] Abbreviation write := (fun a : Z => fp_strmA ptr a \/ A_hookStmt.hook_XA a).
  Hypothesis entry : actx_siteA F.
  Hypothesis initial : MemInvAo (fixed HA) hpA AI F R d s m c head LBL er.
  Hypothesis origin : fixed HA m d0 (pws c) LA LBL.
  Hypothesis arena : d_arena d = (p,128) :: d_arena d0.
  Hypothesis old_h : d_h d = d_h d0.
  Hypothesis old_t : d_t d = d_t d0.
  Hypothesis old_b : d_blocks d = d_blocks d0.
  Hypothesis length : (4 <= List.length LA)%nat.
  Hypothesis scan : ac_lo F <= sp <= ac_sp F.
  Hypothesis fp : AFpZone.fpk (ac_L F) R R'.
  Hypothesis keep : forall a, 0 <= a < 2^64 -> AMalloc_iface.aclient_addr CI (LBa F head LBL) sp a -> ~ write a ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None).
  Hypothesis heap : AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F head (NL ++ LBL)) m'.
  Hypothesis so : psa_so s' = psa_so s.
  Hypothesis ef : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d'.
  Hypothesis mi : mem_inv psegsAUS m'.
  Hypothesis rt : RtCellsA.rt_cellsA m'.
  Hypothesis stack : stk psegsAUS m' (ac_lo F) sp.
  Hypothesis rel : vm_rel hpA (ac_pay F) (ac_cfg F) d' c.
  Hypothesis wf : vm_wf d'.
  Hypothesis model : d_arena d' = d_arena d /\ d_t d' = d_t d /\ d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_h d' = d_h d /\ d_steps d' = d_steps d.

  Lemma head_in : In (p,A,128) (A_hsiteS.pay_arenaA head).
  Proof.
    unfold A_hsiteS.pay_arenaA. cbn [List.length]. replace (S (List.length LA) - 4)%nat with (S (List.length LA - 4)) by lia. now left.
  Qed.

  Lemma old_slots : fixed HA m' (sd_blocks d' (d_blocks d)) (pws c) head LBL.
  Proof.
    pose proof initial as (_ & _ & _ & chain & _ & hp & _).
    pose proof (arena_chain_blocks_ofA m (mv_arena c) d head chain) as blocks.
    unfold arena_blocks_ofA in blocks. rewrite arena in blocks. cbn [map fst] in blocks. injection blocks as rest.
    destruct model as (ar & ts & pg & cf & hh & ss).
    eapply (AcquireMemoryA.call_agreeSA AI (fixed HA) hpA F R R' s s' m m' d0 _ (pws c) LA LBL NL p A 128 sp write).
    - apply LibRepFullA.lib_lawsAH_full.
    - CoreCallsAU.operation_cell.
    - exact origin.
    - exact rest.
    - cbn. now rewrite ar, arena.
    - cbn. congruence.
    - cbn. congruence.
    - exact old_b.
    - exact hp.
    - exact heap.
    - intros a [H|H]; [left;unfold fp_strmA in H;lia|right;now left].
    - exact keep.
  Qed.

  Lemma close_if rep : rep m' d' (pws c) head (NL ++ LBL) -> postrep rep.
  Proof.
    intro r. destruct model as (ar & ts & pg & cf & hh & ss), scan as (sl & sh).
    eapply (AcquireCloseA.close (fixed HA) rep F R R' d d' s s' m m' c head LBL NL er sp write); try eassumption.
    intros a [H|H]; [left|now right]. exists (p,A,128). split; [exact (LibRepAP.pay_arenaA_sub _ _ head_in)|]. unfold fp_strmA in H; cbn [ab3_addr ab3_size fst snd]; lia.
  Qed.

  Lemma failed : NL = [] -> d_blocks d' = d_blocks d -> postrep (fixed HA).
  Proof.
    intros E B. apply close_if. rewrite E. cbn [app]. eapply (ll_vmA _ _ (LibRepFullA.lib_lawsAH_full HA) m' (sd_blocks d' (d_blocks d)) d');
      [apply old_slots|reflexivity|reflexivity|exact B|reflexivity].
  Qed.

  Lemma succeeded o n nb : lbl_relA nb NL -> d_blocks d' = nb ++ d_blocks d ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    (forall id x, In id (map fst nb) -> In x (d_blocks d) -> fst x <> id) ->
    PendingStreamA.srep_ofA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA ptr o ->
    zt_slot_okA (d_t d') (A_hsiteS.hput_eA (kind_ofA (Some o)) o n) ->
    postrep (PendingStreamA.librepPendA o ptr n nb).
  Proof.
    intros maps blocks payload permutation unique stream zt_ok. apply close_if.
    pose proof initial as (_ & _ & _ & _ & _ & hp & _).
    pose proof (AcquireHeadA.fresh AI F R (psa_m s) m (p,A,128) LA LBL m d0 (pws c) HA hp origin length ltac:(reflexivity)) as [tables slots].
    destruct model as (_ & ts & _ & _ & hh & _).
    assert (gt : 0 < ptr < 2^64).
    { assert (H : In (p,A,128) (ac_lb F ++ head ++ LBL)) by (apply in_or_app;right;now left).
      pose proof (blkA_range AI _ _ _ F head LBL m (p,A,128) hp H) as (ok & _ & top).
      apply ABase.ablk_lin in ok. cbn [ab3_addr ab3_size fst snd] in ok, top. pose proof (@ATOP_hi rc). lia. }
    exists NL, LBL, (d_blocks d), HA. split; [reflexivity|]. split; [exact maps|]. split; [exact blocks|].
    split; [apply old_slots|]. split; [exact payload|]. split; [exact permutation|]. split; [exact unique|].
    split; [exists (p,A,128);split;[exact head_in|split;reflexivity]|]. split; [exact gt|]. split; [exact stream|].
    split; [rewrite ts, old_t;exact tables|]. split; [rewrite hh, old_h;exact slots|exact zt_ok].
  Qed.
End NativeReturn.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamInsertionA RuntimeInsertionA
  DriverCloseSiteA DriverCloseDepthA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
Theorem insertion {rc : runConstT} resv (native : DriverCloseSiteA.close_spec resv) o pv n nb :
  0 < pv < 2^64 -> RuntimeInsertionA.pend_lawsA DriverRuntimeKitA.kit
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hpA AI
    DriverCloseDepthA.depth resv (PendingStreamA.librepPendA o pv n nb) (kind_ofA (Some o)) o pv n.
Proof. apply StreamInsertionA.laws. exact (DriverCloseSiteA.fixed resv native). Qed.
