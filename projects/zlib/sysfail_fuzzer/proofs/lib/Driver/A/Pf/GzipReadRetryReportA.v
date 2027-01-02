(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallInstSA GzCallA
  GzWriteSA GzRepsCA GzDpostSeqA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrPfA WriterHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Heap := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzOpenSA GzKeepTransA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require KillKeepSA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcRetryComposeA PublicWriteFrameA.
Local Notation tab d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA LocPin0InstSA PinnedSequenceA GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetryErrorA GzipReadRetryInputA GzipReadRetryFrameA GzipReadRetryFactsA
 GzipReadRetryTraceA GzipRuntimePinA GzipPrintShadowA GzVprintfTopLawsA CharErrorStateA GzipReadRetrySequenceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadRunPf GzReadM StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Cells Mem Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAS.d_sc_io n a).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation pin m := (GzipRuntimePinA.pin psegsAS loc m thread).
Local Notation pc z := (wz (AddrAS.f_gzread+z)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation dp := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzOpenS.
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Section Nested.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>Heap.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (Heap.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Lemma next_budget D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n site :
  bv_unsigned site mod 2=0 ->
  0<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (X d lib p g n) lo m sx dx now libx fcx B Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx -> DState.d_alloc_n dx+Tnew<2^31 ->
  pre D Tnew L Rx now sx dx lb libx fk site sp thread fcx lo B /\ pin now.
Proof.
  intros even deep width entry pinned hand after sch cfg count budget.
  assert (off:forall a,GzipRuntimePinA.region loc thread a -> ~ X d lib p g n a).
  { intros x fixed [use|buf].
    - eapply (GzipErrorDeniedA.heap_off_pin resv D T L R m st d lb lib fk ra sp thread fc lo B (fp d lib p g) entry);[|exact fixed|exact use].
      intros a hit. destruct (WriterHandleA.hnd_fp_blkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA _ p g lib m a (proj1 (proj1 hand)) (proj2 hand) hit)
        as (k & member & range);exists k;split;[apply in_or_app;now right|exact range].
    - destruct fixed as [[tls|locale]|prefix];unfold GzReadP.in_buf in buf.
      + assert (io+32768<=bv_unsigned thread-48) by num;lia.
      + assert (loc+48<=io \/ io+32768<=loc+40) by (first [left;num|right;num]);lia.
      + pose proof (GzipPrintShadowA.prefix_bounds x prefix) as (_ & above & _). assert (io+32768<=ABase.AIMG_HI) by num;lia. }
  assert (carry:GzipRuntimePinA.call_law psegsAS (C.gzc_apresA AI) C.gzc_RATPA loc).
  { apply GzipRuntimePinA.across_call;[|exact GzipPrintShadowA.prefix_client].
    eapply LocPin0InstSA.gzc_locpin0_apresA;first
      [solve [split;apply Z.leb_le;reflexivity]|solve [rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]|
       solve [split;rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]]. }
  exact (PinnedSequenceA.gz_call_pre_nextA psegsAS AddrAS.img_lo AddrAS.img_hi (Heap.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
      C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA (fun l=>Heap.aresv_ok l resv) loc
      C.gzc_sys_pre_lawA C.gzc_sys_nextA C.gzc_errno_nextA carry (GzipRuntimePinA.outside_controls loc GzVprintfTopLawsA.gzv_top_locpin_xsysA)
      C.gzc_errno_zapartA ltac:(num) ltac:(num) D T D Tnew L R Rx m st d lb lib fk ra site sp thread fc lo B
      (X d lib p g n) sx dx now libx fcx entry pinned after off ltac:(lia) even sch cfg count budget).
Qed.
Lemma next_at D L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n site :
  bv_unsigned site mod 2=0 ->
  0<D -> 0<=n<=32768 -> pre D tc L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (X d lib p g n) lo m sx dx now libx fcx B Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+8 ->
  pre D GzOpenS.GZERROR_TICKS L Rx now sx dx lb libx fk site sp thread fcx lo B /\ pin now.
Proof.
  intros even deep width entry pinned hand after sch cfg count.
  pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & ticks & _)].
  eapply (next_budget D tc GzOpenS.GZERROR_TICKS L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n site);
    first [eassumption|unfold tc,GzOpenS.GZERROR_TICKS in *;lia].
Qed.
Definition next D L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n :=
  next_at D L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n (pc 364) eq_refl.
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem report D L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g h n
    gp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr (Q:_ -> _ -> _ -> _ -> Prop) :
  dp<=D -> 0<=n<=32768 -> 0<p<2^64 -> pre D tc L R m st d lb lib fk ra sp thread fc lo B ->
  pin m -> handle m d lib p g -> post D sp thread L R lb lib fk (X d lib p g n) lo m sx dx now libx fcx B Rx ->
  GzCallA.gz_lkeepA d dx lib libx -> GzCallA.gz_bkeepA d dx lib (fp d lib p g) -> handle now dx libx p h ->
  gz_mode h=GZ_READ -> GzipReadRetryTraceA.after g d h dx -> GzipReadRetrySequenceA.report [] h=true ->
  (exists junk,rw_cells psegsAS now io [CB (Z.to_nat n) junk]) ->
  (forall v dy sy Ry i0 i1 i2 y0 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib',
    post D sp thread L R lb lib fk (X d lib p g n) lo m sy dy final lib' fc' B Ry ->
    GzCallA.gz_lkeepA d dy lib lib' -> GzCallA.gz_bkeepA d dy lib (fp d lib p g) -> GzipReadRetryFactsA.fresh d dy ->
    GzStateBlkA.gz_in_heapA (tab dy lib') v lib' -> GzReadSAW2.rd_hpostW2A GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p ([]:list Z,v) final (tab dy lib') ->
    (exists junk,rw_cells psegsAS final io [CB (Z.to_nat n) junk]) ->
    Q ((-1,[]:list Z,v),dy) sy Ry (MS (mkR (pc 364) sp gp thread i0 i1 i2 (wz (-1)) (wz (p+120)) y0 y1 y2 y3 y4 y5 y6 y7
        (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 i3 i4 i5 i6)
        fr' (pc 364) fc' None final (seg_rom psegsAS))) ->
  impl Rx (lift (GzipReadRetrySequenceA.finish ([],h)) dx) sx Q
    (MS (mkR (pc 260) sp gp thread t0 t1 t2 s0 (wz (p+120)) (wz 0) a1 a2 a3 a4 a5 a6 a7
       (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (pc 260) fcx None now (seg_rom psegsAS)).
Proof.
  intros fit width pos entry pinned hand inner keep blocks updated mode (fresh & self & wb & owned & sch & cfg & count & wf & erange) route (junk & cells) done.
  assert (deep:0<D) by (unfold dp in fit;lia).
  assert (status:(gz_err h=0 \/ gz_err h=(-5)) /\ gz_again h<>0).
  { cbn [GzipReadRetrySequenceA.report] in route. apply Bool.andb_true_iff in route as [e a]. apply Bool.negb_true_iff in e,a.
    apply Z.eqb_neq in a. unfold GzReadM.gz_serious in e. apply Bool.negb_false_iff in e. apply Bool.orb_true_iff in e.
    destruct e as [e|e];apply Z.eqb_eq in e;auto. }
  destruct (next D L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g n deep width entry pinned hand inner sch cfg count) as [full pin'].
  pose proof full as [(heap & _ & unique & _) (_ & al & _ & _ & _ & _ & _ & low & budget & _)].
  eapply GzipReadRetrySequenceA.diagnostic;[exact route|].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  { eapply GzipReadRetryFactsA.outcome with (m:=now)(lib:=libx)(p:=p);first [exact updated|exact mode|exact wf|exact low|exact budget|
        exact unique|intros txt same;injection same as <-;apply GzReadRunPf.strerror_short|idtac].
    eapply GzipReadRetryErrorA.report;first [exact pin'|exact updated|exact pos|exact mode|exact erange|exact (proj1 status)|exact (proj2 status)|idtac].
    exact (GzipReadRetryInputA.restrict resv D GzOpenS.GZERROR_TICKS dp GzOpenS.GZERROR_TICKS L Rx now sx dx lb libx fk (pc 364) (pc 364) sp thread fcx lo B ltac:(split;[num|exact fit]) ltac:(lia) eq_refl full). }
  intros [v dy] sy Ry mx [last [new [b shape]]]. cbn [fst snd] in new,shape |- *.
  destruct last as (fr' & fc' & _ & i0 & i1 & i2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 &
    final & lib' & -> & post' & b2 & k2 & rep & live & lk).
  replace (ret_pc (pc 364)) with (pc 364) by (apply bv_eq;vm_compute;reflexivity).
  assert (align:(bv_unsigned sp-dp) mod 8=0) by (unfold dp;Z.div_mod_to_equations;lia).
  assert (extended:post D sp thread L Rx lb libx fk (GzOpenSA.gz_error_xA (tab dx libx) p h) lo now sy dy final lib' fc' B Ry).
  { eapply CharErrorStateA.extend with (D:=D)(T:=GzOpenS.GZERROR_TICKS)(inner:=dp);first [exact full|exact post'|exact align|split;[num|exact fit]|idtac].
    intros a touched. eapply PublicWriteFrameA.w0_errx_blkA;[exact (proj1 (proj1 updated))|apply GzWriteIdlePfA.gzwi_in_heap_app;exact (proj2 updated)|exact touched]. }
  destruct (GzipReadRetryFrameA.diagnostic resv D tc L R Rx Ry m st d lb lib fk ra sp thread fc lo B p g n sx dx now libx fcx h sy dy final lib' fc'
    deep width entry inner blocks keep updated self owned (proj1 count) extended b2 k2 new) as (combined & all_blocks & all_keep).
  eapply done with (lib':=lib');try eassumption.
  - intros x e listed. destruct (new _ _ listed) as [prev|high];[exact (fresh _ _ prev)|right;lia].
  - split;[split;[exact rep|]|]. 
    + rewrite shape;apply GzReadFacts.rhinv_error_m;[exact (proj1 ((proj1 (proj2 (proj1 updated))) mode))|cbn;tauto].
    + pose proof ((proj1 (proj2 (proj1 updated))) mode) as (rh & wq & ui & _ & copy).
      rewrite shape;unfold gz_error_m;destruct b;exact (conj wq (conj ui copy)).
  - exists junk. eapply GzStateKeepA.rw_cells_agree_wkA;[exact cells| |].
    all: intros a band; pose proof (GzipReadRetryInputA.scratch_kept D L Rx now _ dx lb libx fk p h sp thread lo sy dy final lib' fc' B Ry
      heap updated eq_refl ltac:(eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact extended|
          intros x hit;eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 updated))|exact hit]]) a) as same.
    all: assert (static:GzipReadRetryInputA.scratch a) by (left;cbn [cells_size csize] in band;rewrite Nat.add_0_r,Z2Nat.id in band by lia;lia).
    all: first [exact (proj1 (same static))|exact (proj2 (same static))].
Qed.
End Nested.
