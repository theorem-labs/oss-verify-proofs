(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzOpenSAU GzRepsCAU GzStateAU GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadStepAU GzVprintfStepAU PublicWriteModelAU PublicWriteFrameAU
  GzipPrintfHeadFrameAU GzipPrintfAdvanceAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module E := GzipPrintfHeadFrameAU.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation table d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation window d bs p g := (GzStateBlkA.gzfpA (table d bs) p g).
Local Notation error_window d bs p g := (GzOpenSAU.gz_error_xA (table d bs) p g).
Local Notation clear g := (gz_error_m g 0 None None).
Local Notation ticks := GzVprintfSAU.GZVPRINTF_TICKS_A.
Local Notation error_depth := GzStackDepthsSA.GZERROR_STACK_SA.
Section Clear.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation arguments := (GzVprintfSAU.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI)).
Local Notation call_post := (GzOpenSAU.cpostA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
  C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma arguments_outside m map p g bs sp tp slots args x :
  arguments m map p g bs sp tp slots args -> GzipPrintfHeadStepAU.gzv_args_regA slots args x -> ~ GzStateBlkA.gzfpA map p g x.
Proof.
  revert slots. induction args as [|a args IH]; intros slots valid region; destruct slots as [|w slots]; try contradiction.
  destruct valid as [value rest]. destruct a; cbn [GzipPrintfHeadStepAU.gzv_args_regA] in region; try exact (IH slots rest region).
  destruct region as [range|range]; [|exact (IH slots rest range)].
  destruct value as (pad & _ & _ & cover & _ & _ & _ & apart & _). apply apart.
  unfold GzipPrintfHeadStepAU.gzv_s_regA in range. lia.
Qed.

Lemma footprint L R st m (d dx : DS) LB bs bx FK p g :
  GzStateBlkA.gz_in_heapA (table d bs) g bs ->
  LibBlkMapA.lbl_relA (DState.d_blocks d) bs -> LibBlkMapA.lbl_relA (DState.d_blocks dx) bx ->
  GzOpenSAU.gz_error_lookup_keepA g d dx -> GzCallAU.gz_lkeepA d dx bs bx ->
  heap L R st (blocks LB bx FK) m -> forall x, window dx bx p (clear g) x -> window d bs p g x.
Proof.
  intros [nodup [member _]] old_table new_table retained listed allocated x [handle|(b & k & live & different & mapped & inside)].
  - now left.
  - apply GzVprintfStepAU.gzv_nodup_listA in nodup.
    destruct (PublicWriteModelAU.cleared_blocks g b nodup live) as [old no_free].
    destruct (member b old) as (orig & lookup & _).
    destruct (proj1 (GzVprintfStepAU.gzv_bmap_lookupA _ _ b old_table) orig lookup) as (n & physical & _).
    destruct (proj1 (GzVprintfStepAU.gzv_bmap_lookupA _ _ b new_table) k mapped) as (n' & physical' & _).
    pose proof (retained b _ physical no_free) as kept.
    pose proof (listed b _ orig physical kept lookup) as present.
    assert (eq:k=orig).
    { eapply (C.gzc_aheap_id_eqA AI L R st (blocks LB bx FK) m k orig allocated).
      - apply in_or_app;left;apply in_map;apply in_or_app;right;exact (LibBlkMapA.bmapA_In _ _ _ _ mapped).
      - apply in_or_app;left;apply in_map;apply in_or_app;right;exact present.
      - rewrite physical' in kept. now injection kept. }
    subst k. right. exists b,orig. exact (conj old (conj different (conj lookup inside))).
Qed.

Theorem restored resv FOK ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2
    fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary mx my sy dy bys fy Ry :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary ->
  E.state resv (fun _=>True) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
    fmt slots args r ticks mx st d bs g fc R ->
  call_post error_depth (wz (bv_unsigned sp-128)) tp L R LB bs FK (error_window d bs p g) lo mx sy dy my bys fy B Ry ->
  GzCallAU.gz_bkeepA d dy bs (error_window d bs p g) -> GzCallAU.gz_lkeepA d dy bs bys ->
  GzOpenSAU.gz_error_lookup_keepA g d dy ->
  GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA my (table dy bys) p (clear g) ->
  GzStateBlkA.gz_in_heapA (table dy bys) (clear g) bys ->
  DState.d_sched32 dy = DState.d_sched32 d -> DState.d_cfg dy = DState.d_cfg d ->
  DState.d_alloc_n d <= DState.d_alloc_n dy <= DState.d_alloc_n d+1 -> GzVprintfStepAU.gzv_oldkeepA d dy ->
  E.state resv (fun _=>True) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
    fmt slots args r (ticks-1) my sy dy bys (clear g) fy Ry.
Proof.
  intros input state returned keep listed lookup rep owned sched cfg budget history.
  pose proof state as (_ & _ & write & _ & _ & _ & _ & _ & _ & before & _ & _ & _ & strings & _ & position & _).
  pose proof before as [(_ & old_table & nodup & _) (thread & _)].
  pose proof returned as [(_ & inv & _ & _ & allocated & new_table & _) _].
  pose proof (footprint L Ry (ModelA.psa_m sy) my d dy LB bs bys FK p g (proj2 (proj2 (proj2 (proj2 write))))
    old_table new_table lookup listed allocated) as included.
  assert (subwindow : forall x, error_window d bs p g x -> window d bs p g x).
  { intros x touch. apply PublicWriteFrameAU.w0_errx_fpA; [|exact touch].
    exact (proj1 (proj2 (proj2 (proj2 (proj2 write))))). }
  eapply (GzipPrintfAdvanceAU.advance resv FOK (fun _=>True) (fun _=>True) ra sp (wz 0) tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary ticks mx st d bs g fc R
    [] [] mx my my error_depth 1 (ticks-1) (error_window d bs p g) sy dy bys fy Ry (clear g)).
  all: first [exact input|exact state|exact returned|exact subwindow|exact listed|exact history|exact sched|exact cfg|exact budget
    |exact inv|exact position|exact I|apply munch_refl|apply wmono_refl|solve [constructor]|solve [intros;exact I]
    |solve [apply Z.leb_le;reflexivity]|solve [apply Z.ltb_lt;reflexivity]|reflexivity|idtac].
  - intros x e old. destruct (keep x e old) as [existing|touched]; [now left|right].
    intros k member pointer a inside. exact (subwindow a (touched k member pointer a inside)).
  - eapply GzVprintfStepAU.gzv_whandle_after_errorA with (msg:=None) (err:=0) (Dk:=error_depth).
    all: first [exact write|exists None;reflexivity|exact returned|exact listed|exact lookup|exact rep|exact owned|exact thread
      |exact nodup|exact old_table|apply C.gzc_apres_clientA|apply C.gzc_aclient_heapA|apply C.gzc_aheap_id_eqA|apply C.gzc_aheap_off_xsysA].
  - intros x owned'. left;exact (included x owned').
  - intros x region touch. exact (arguments_outside _ _ _ _ _ _ _ _ _ x strings region (included x touch)).
Qed.
End Clear.
