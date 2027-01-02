(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzZeroLiftF GzWriteRun GzRunS
  GzRunFacts GzWrite_m GzErrorS StrError GzCompRunPf GzCompRunBDr ZHooksS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipReplayIds.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzSetparamsSAU GzRepsCAU GzCallInstSAU
  PinnedWriteAU ArmStmtSAU ZliftTblA ZliftDexitA GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharEffectsAU PublicWriteModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzCallInstSAU.
Module S := GzSetparamsSAU.
Module W := PinnedWriteAU.
Module E := CharEffectsAU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

 
Definition history (d dx:DS) (g gx:gzst) :=
  DState.d_alloc_n d<=DState.d_alloc_n dx /\ gz_self gx=gz_self g /\ GzZeroLiftF.gz_oldkeepF d dx /\
  (forall id, In id (gz_blks gx) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id).

Lemma history_trans d d1 d2 g g1 g2 :
  history d d1 g g1 -> history d1 d2 g1 g2 -> history d d2 g g2.
Proof.
  intros (tick1 & self1 & old1 & new1) (tick2 & self2 & old2 & new2).
  split;[lia|]. split;[congruence|]. split.
  - intros id e bound found. apply (old1 id e bound). apply (old2 id e); [lia|exact found].
  - intros id owned. destruct (new2 id owned) as [prior|fresh]; [exact (new1 id prior)|right;lia].
Qed.

Section Compose.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation pre := (S.cpreA (G.gzc_AHEAPA AI) G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA
  G.gzc_errno_preA G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA
  (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)).
#[local] Abbreviation shared f := (f (G.gzc_AHEAPA AI) (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
  G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA).
#[local] Abbreviation post := (shared S.gzsetparams_postA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
#[local] Abbreviation window d bs p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) bs) p g).

Lemma clear_prefix depth sp tp L R Rx LB bs FK p g (d dx:DS) lo m sx mx bsx fx B :
  GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) bs) g bs ->
  shared S.cpostA depth sp tp L R LB bs FK (window d bs p g) lo m sx dx mx bsx fx B Rx ->
  GzCallAU.gz_bkeepA d dx bs (window d bs p g) -> GzCallAU.gz_lkeepA d dx bs bsx ->
  DState.d_alloc_n dx=DState.d_alloc_n d ->
  E.effects depth sp tp L R LB bs FK p g d lo m sx dx mx bsx fx B Rx (gz_error_m g 0 None None).
Proof.
  intros (nd & _) call bk lk tick. split;[exact call|]. split;[exact bk|]. split;[exact lk|].
  split;[lia|]. split;[reflexivity|]. intros b owned. left.
  apply (proj1 (PublicWriteModelAU.cleared_blocks g b (proj1 (NoDup_ListNoDup _) nd) owned)).
Qed.

Lemma combine depth ticks ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L
  R R1 Rx LB bs bs1 FK p g g1 gx d d1 dx m m1 st st1 sx fc fc1 lo B r msx :
  pre depth ticks L R m st d LB bs FK ra sp tp fc lo B -> 0<depth ->
  E.effects depth sp tp L R LB bs FK p g d lo m st1 d1 m1 bs1 fc1 B R1 g1 ->
  DState.d_alloc_n d1 <= DState.d_alloc_n dx -> GzZeroLiftF.gz_oldkeepF d1 dx ->
  post depth ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R1 LB bs1 FK p g1 lo m1 B d1 ((r,gx),dx) sx Rx msx ->
  post depth ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB bs FK p g lo m B d ((r,gx),dx) sx Rx msx.
Proof.
  intros entry dep prior ticks2 old
    (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fx & mx & bsx & regs & call & bk & lk & handle).
  destruct (E.compose resv depth ticks sp tp L R R1 Rx LB bs bs1 bsx FK p g g1 g1 lo B
    m m1 mx st st1 sx d d1 dx ra fc fc1 fx entry dep prior call bk lk ticks2 eq_refl old (fun id h => or_introl h))
    as (all_calls & all_blocks & all_listed & _).
  exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fx,mx,bsx.
  exact (conj regs (conj all_calls (conj all_blocks (conj all_listed handle)))).
Qed.

Local Lemma replay {X} (file:X->gzst) model (d:DS) g value ghost events st R Q ms :
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (value,ghost) ->
  ZHooksS.gs_log ghost=rev events -> GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] events ->
  ZHooksS.gs_tick ghost=GzRunFacts.gz_tick_end (DState.d_alloc_n d) events ->
  Permutation (gz_blks (file value)) (GzRunS.gz_kept (gz_blks g) events) -> gz_self (file value)=gz_self g ->
  List.NoDup (map fst (DState.d_blocks d)) -> 0<=DState.d_alloc_n d ->
  DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick events)<2^32 ->
  impl R (lift model d) st Q ms ->
  impl R (lift model d) st (fun rv sx Rx mx => Q rv sx Rx mx /\ history d (snd rv) g (file (fst rv))) ms.
Proof.
  intros run log good tick perm self nd lower upper ready.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD
    R X ZHooksD.G0 model d value ghost st Q ms run ready) as returned.
  eapply Laws.implMDA_mono.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_tblA (ModelA.amallocD resv) ModelA.afreeD
      R X ZHooksD.G0 model d value ghost st _ ms run returned).
  - intros [v dx] sx Rx mx ((done & eqv & _ & _ & clock) & table).
    cbn [fst snd] in *. subst v. split;[exact done|]. unfold history.
    split;[rewrite clock,tick;unfold GzRunFacts.gz_tick_end;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia;lia|].
    split;[exact self|]. exact (GzipReplayIds.history d dx _ events g _ lower upper nd log table good perm).
Qed.

Theorem zero_history g d R st Q ms :
  GzWriteRun.gz_wokw g -> 0<gz_skip g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup (map fst (DState.d_blocks d)) -> 0<=DState.d_alloc_n d -> DState.d_alloc_n d+8<2^32 ->
  impl R (W.gz_zero_zAU resv g d) st Q ms ->
  impl R (W.gz_zero_zAU resv g d) st (fun rv sx Rx mx => Q rv sx Rx mx /\ history d (snd rv) g (snd (fst rv))) ms.
Proof.
  intros writer pending sys nd nonneg room called.
  destruct (GzCompRunPf.gz_zero_run_fine g writer pending (ZHooksS.gs0 d) sys)
    as ([r gx] & ghost & es & run & log & _ & _ & good & tick & count & _ & _ & _ & _ & perm & self & _).
  rewrite app_nil_r in log.
  eapply (replay (@snd Z gzst) _ d g (r,gx) ghost es);first [eassumption|idtac].
  cbn [snd] in count. destruct (gz_size gx =? 0); lia.
Qed.

Theorem compress_history g d R st Q ms :
  GzWriteRun.gz_wokw g -> gz_size g<>0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup (map fst (DState.d_blocks d)) -> 0<=DState.d_alloc_n d -> DState.d_alloc_n d+1<2^32 ->
  impl R (W.gz_comp_zAU resv g [] 5 d) st Q ms ->
  impl R (W.gz_comp_zAU resv g [] 5 d) st
    (fun rv sx Rx mx => Q rv sx Rx mx /\ history d (snd rv) g (snd (fst (fst rv)))) ms.
Proof.
  intros writer size sys nd nonneg room called.
  destruct (GzCompRunBDr.gz_comp_blk_drain g writer size (ZHooksS.gs0 d) sys)
    as ([r gx] & ghost & es & projected & log & _ & _ & good & tick & count & _ & _ & _ & (_ & perm & self & _) & _).
  rewrite app_nil_r in log.
  set (rx:=GzWrite_m.gz_comp_x (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
      StrError.strerror_m g [] ZIface.Z_BLOCK (ZHooksS.gs0 d)).
  assert (run:exists unused, rx=Prog.MRet ((r,gx,unused),ghost)).
  { cbv [GzWrite_m.gz_comp_m ZIface.sbind] in projected. fold rx in projected.
    destruct rx as [[[[rc' gx'] unused] ghost']| | |];try discriminate. inversion projected;subst. now exists unused. }
  destruct run as (unused & run). unfold rx in run.
  eapply (replay (fun v:Z*gzst*list Z=>snd (fst v)) _ d g (r,gx,unused) ghost es);
    first [eassumption|lia].
Qed.
End Compose.
