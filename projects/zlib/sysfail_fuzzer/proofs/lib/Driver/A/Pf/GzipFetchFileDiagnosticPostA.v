(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadSmallCopyModel GzipReadSmallCopyError StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzOpenSA GzStateA
  GzStackDepthsSA GzDpostSeqA GzDpostMonoA GzStateKeepA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileObjectA GzipReadFileStartFrameA
  GzipReadFileFrameA GzipReadFileReportedPostA GzipReadFileReportKeepA GzipReadRetryReportA GzipReadRetryOwnedA
  GzipReadFrameA GzRdOpsNrLeafPfA GzipRuntimePinA PublicWriteFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Keep := GzipReadFileReportKeepA.
Module F := GzipReadFrameA.
Module N := GzRdOpsNrLeafPfA.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (gzfpA (lm d lib) p g).
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Local Notation changes d lib p g := (GzOpenSA.gz_error_xA (lm d lib) p g).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation state := GzipReadFileFrameA.state.
Local Notation stored g bo oo bytes err := (GzipReadSmallCopyModel.stored bo oo bytes (GzipReadSmallCopyError.flagged g err)).
Local Notation diagnosed g err alloc := (gz_error_m g (-1) (Some (StrError.strerror_m err)) alloc).

Section Diagnostic.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma frames D T resv L R st d lb lib fk m sx dx mx libx fcx Rx p g h ra sp fc lo B outer inner :
  let SP:=bv_unsigned sp in let top:=SP + -272 in let q:=top + -208 in
  depth<=D-480 -> pre resv D T L R m st d lb lib fk ra sp thread fc lo B ->
  handle m d lib p g -> handle mx dx libx p h -> gz_mode h=GZ_READ ->
  F.grd_st_preA p m R SP lo outer -> cells_size outer=272%nat ->
  rw_cells psegsAS m q inner -> cells_size inner=208%nat -> N.nrl_fpA R 208 top ->
  post depth (wz q) thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fcx B Rx ->
  F.grd_st_preA p mx Rx SP lo outer /\ rw_cells psegsAS mx q inner /\ N.nrl_fpA Rx 208 top /\
  stk psegsAS mx lo q /\ stk psegsAS mx lo SP.
Proof.
  intros SP top q deep entry old hand mode outer0 osize inner0 isize (image & area) report.
  pose proof entry as [(heap & _ & _ & _ & _ & sys & _ & _ & above & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & bottom).
  change (ATOP+4096<=lo) in above;fold SP in bottom.
  pose proof outer0 as (_ & (_ & _ & _ & (_ & _ & ceiling & high & _) & _) & _).
  assert (bound:ATOP<=q) by (unfold q,top,depth in *;lia).
  assert (word:bv_unsigned (wz q)=q) by (apply wa_unsigned;unfold q,top,HIGHMEM_LO in *;lia).
  pose proof report as [(pk & _ & short & _) _];rewrite word in short.
  assert (saved:rw_cells psegsAS mx q inner).
  { eapply Keep.saved_cells;[exact heap|exact old|exact report|now rewrite word|exact bound|rewrite isize;unfold q,top;lia|exact inner0]. }
  pose proof (stk_release psegsAS mx lo q _ short saved ltac:(unfold q,top,depth in *;lia)) as free.
  replace (q+Z.of_nat (cells_size inner)) with top in free by (rewrite isize;unfold q;lia).
  pose proof (Keep.frame_at depth L R m (ModelA.psa_m st) d lb lib fk p g SP (wz q) lo sx dx mx libx fcx B Rx h outer
    heap old outer0 ltac:(unfold q,top in bound;lia) osize ltac:(rewrite word;unfold q,top;lia) free report hand mode) as outer'.
  pose proof outer' as (_ & (saved_o & _ & _) & _).
  pose proof (stk_release psegsAS mx lo top _ free saved_o ltac:(unfold q,top,depth in *;lia)) as full.
  replace (top+Z.of_nat (cells_size outer)) with SP in full by (rewrite osize;unfold top;lia).
  assert (fp':N.nrl_fpA Rx 208 top).
  { split.
    - eapply AFpZone.rng_fpk;[exact pk|exact image|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
    - eapply AFpZone.rng_fpk;[exact pk|exact area|apply AFpZone.zapart_atop;unfold q in bound;lia]. }
  exact (conj outer' (conj saved (conj fp' (conj short full)))).
Qed.

Lemma compose resv delta D T L R m st d lb lib fk p g n ra sp fc lo B bo oo bytes sy err mf
    sx dx mx libx fcx Rx h :
  let di:=state d sy err in let gf:=stored g bo oo bytes err in
  0<delta -> delta mod 16=0 -> depth<=D-delta -> gz_out g=Some (bo,oo) ->
  post D sp thread L R lb lib fk (X d lib p g n) lo m st di mf lib fc B R ->
  pre resv D T L R mf st di lb lib fk ra sp thread fc lo B -> handle mf di lib p gf ->
  post depth (wz (bv_unsigned sp-delta)) thread L R lb lib fk (changes di lib p gf) lo mf sx dx mx libx fcx B Rx ->
  handle mx dx libx p h -> stk psegsAS mx lo (bv_unsigned sp) ->
  GzCallA.gz_bkeepA di dx lib (changes di lib p gf) ->
  post D sp thread L R lb lib fk (X d lib p g n) lo m sx dx mx libx fcx B Rx /\
  GzCallA.gz_bkeepA d dx lib (fp d lib p g).
Proof.
  intros di gf size aligned deep output first entry hand report final_hand full blocks.
  pose proof report as [(_ & valid & _) _].
  pose proof (GzipReadFileReportedPostA.restore_at resv delta D T L R mf st di lb lib fk ra sp thread fc lo B p gf n
    sx dx mx libx fcx Rx h mx size aligned deep entry hand report final_hand (munch_refl _ _) (wmono_refl _ _) valid full) as last.
  assert (gblocks:gz_blks gf=gz_blks g) by (apply GzipReadRetryOwnedA.stored_blocks;exact output).
  assert (self:gz_self gf=gz_self g)
    by (unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN);reflexivity).
  assert (same:forall a,fp di lib p gf a <-> fp d lib p g a)
    by (intros a;unfold gzfpA;rewrite gblocks,self;reflexivity).
  assert (whole:post D sp thread L R lb lib fk (X d lib p g n) lo m sx dx mx libx fcx B Rx).
  { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    - eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact last].
    - intros a [hit|[inside|buf]];[exact hit|left;apply same;exact inside|right;exact buf]. }
  assert (kept:GzCallA.gz_bkeepA d dx lib (fp d lib p g)).
  { intros id e old. destruct (blocks id e old) as [known|touched];[now left|right].
    intros k in_lib ptr a hit;apply same;eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact (touched k in_lib ptr a hit)]. }
  exact (conj whole kept).
Qed.

Lemma fetch_frame D T resv L R st d lb lib fk m sx dx mx libx fcx Rx p g ra sp tp fc lo B inner :
  let top:=bv_unsigned sp in let q:=top + -208 in
  depth<=D-208 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  rw_cells psegsAS m q inner -> cells_size inner=208%nat ->
  post depth (wz q) tp L R lb lib fk (changes d lib p g) lo m sx dx mx libx fcx B Rx ->
  rw_cells psegsAS mx q inner /\ N.nrl_fpA Rx 208 top /\ stk psegsAS mx lo q /\ stk psegsAS mx lo top.
Proof.
  intros top q deep entry hand geo (image & area) cells size report.
  pose proof entry as [(heap & _ & _ & _ & _ & sys & _ & _ & above & _) (thread_eq & _)];subst tp.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & bottom).
  pose proof geo as (_ & _ & ceiling & high & _). change (ATOP+4096<=lo) in above;fold top in bottom.
  assert (bound:ATOP<=q) by (unfold q,depth in *;lia).
  assert (word:bv_unsigned (wz q)=q) by (apply wa_unsigned;unfold q,HIGHMEM_LO in *;lia).
  pose proof report as [(pk & _ & short & _) _];rewrite word in short.
  assert (saved:rw_cells psegsAS mx q inner).
  { eapply Keep.saved_cells;[exact heap|exact hand|exact report|now rewrite word|exact bound|rewrite size;unfold q;lia|exact cells]. }
  pose proof (stk_release psegsAS mx lo q _ short saved ltac:(unfold q,depth in *;lia)) as full.
  replace (q+Z.of_nat (cells_size inner)) with top in full by (rewrite size;unfold q;lia).
  split;[exact saved|]. split;[split|exact (conj short full)].
  - eapply AFpZone.rng_fpk;[exact pk|exact image|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
  - eapply AFpZone.rng_fpk;[exact pk|exact area|apply AFpZone.zapart_atop;unfold q in bound;lia].
Qed.

Theorem restore resv D T L R m st d lb lib fk p g n ra sp tp fc lo B bo oo bytes sy err mf outer inner
    sx dx mx libx fcx Rx h :
  let SP:=bv_unsigned sp in let top:=SP + -272 in let q:=top + -208 in let di:=state d sy err in
  let gf:=stored g bo oo bytes err in
  depth<=D-480 -> 0<=n<=32768 -> gz_mode g=GZ_READ -> gz_out g=Some (bo,oo) ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st di mf lib fc B R ->
  pre resv D T L R mf st di lb lib fk ra sp tp fc lo B -> handle mf di lib p gf ->
  F.grd_st_preA p mf R SP lo outer -> cells_size outer=272%nat ->
  rw_cells psegsAS mf q inner -> cells_size inner=208%nat -> N.nrl_fpA R 208 top ->
  (forall a cs,io<=a -> a+Z.of_nat (cells_size cs)<=io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs) ->
  (exists alloc,h=diagnosed gf err alloc) ->
  DState.d_sched32 dx=DState.d_sched32 di -> DState.d_cfg dx=DState.d_cfg di ->
  DState.d_alloc_n di<=DState.d_alloc_n dx<=DState.d_alloc_n di+1 ->
  post depth (wz q) tp L R lb lib fk (changes di lib p gf) lo mf sx dx mx libx fcx B Rx ->
  GzCallA.gz_bkeepA di dx lib (changes di lib p gf) -> GzCallA.gz_lkeepA di dx lib libx ->
  rep mx (lm dx libx) p h -> gz_in_heapA (lm dx libx) h libx ->
  pre resv D (T-1) L Rx mx sx dx lb libx fk ra sp tp fcx lo B /\ pin mx tp /\ handle mx dx libx p h /\
  F.grd_st_preA p mx Rx SP lo outer /\ rw_cells psegsAS mx q inner /\ N.nrl_fpA Rx 208 top /\ stk psegsAS mx lo q /\
  post D sp tp L R lb lib fk (X d lib p g n) lo m sx dx mx libx fcx B Rx /\
  GzCallA.gz_bkeepA d dx lib (fp d lib p g) /\ GzCallA.gz_lkeepA d dx lib libx /\
  (forall a cs,io<=a -> a+Z.of_nat (cells_size cs)<=io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mx a cs).
Proof.
  intros SP top q di gf deep width mode output before pinned original first entry hand outer0 osize inner0 isize fp0
    public0 (alloc & shape) sch cfg clocks report blocks listed repr owned.
  pose proof before as [_ (thread_eq & _ & even & _ & _ & _ & _ & _ & ticks & _)];subst tp.
  pose proof entry as [(heap & _) _].
  assert (fmode:gz_mode gf=GZ_READ)
    by (unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;destruct (err=?SysState.EAGAIN);exact mode).
  assert (hmode:gz_mode h=GZ_READ) by (rewrite shape;destruct alloc;exact fmode).
  pose proof (Keep.returned_handle mf di lib p gf mx dx libx err alloc h hand fmode shape repr owned) as final_hand.
  destruct (frames D T resv L R st di lb lib fk mf sx dx mx libx fcx Rx p gf h ra sp fc lo B outer inner
    deep entry hand final_hand hmode outer0 osize inner0 isize fp0 report) as (outer' & inner' & fp' & free & full).
  replace (wz q) with (wz (SP-480)) in report by (f_equal;unfold q,top;ring).
  destruct (compose resv 480 D T L R m st d lb lib fk p g n ra sp fc lo B bo oo bytes sy err mf
    sx dx mx libx fcx Rx h ltac:(lia) eq_refl deep output first entry hand report final_hand full blocks) as (whole & kept).
  change (DState.d_sched32 dx=DState.d_sched32 d) in sch. change (DState.d_cfg dx=DState.d_cfg d) in cfg.
  change (DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+1) in clocks.
  destruct (GzipReadRetryReportA.next_budget resv D T (T-1) L R Rx m mx st sx d dx lb lib libx fk ra sp fc fcx lo B p g n ra
    even ltac:(unfold depth in deep;lia) width before pinned original whole sch cfg (proj1 clocks) ltac:(lia)) as (next & pin').
  assert (public:forall a cs,io<=a -> a+Z.of_nat (cells_size cs)<=io+32768 -> rw_cells psegsAS m a cs -> rw_cells psegsAS mx a cs).
  { intros a cs low high old. replace a with (io+(a-io)) by ring.
    eapply Keep.destination;[exact heap|exact hand|exact report|lia|lia|replace (io+(a-io)) with a by ring;apply public0;assumption]. }
  exact (conj next (conj pin' (conj final_hand (conj outer' (conj inner' (conj fp' (conj free
      (conj whole (conj kept (conj listed public)))))))))).
Qed.



Lemma output D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx bo oo obj :
  let cap:=2*gz_size g in let out:=ab3_addr obj in
  0<cap -> gz_mode g=GZ_READ -> gz_out g=Some (bo,oo) -> lm d lib bo=Some obj ->
  H.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  forall a cs,out<=a -> a+Z.of_nat (cells_size cs)<=out+cap -> rw_cells psegsAS m a cs -> rw_cells psegsAS mx a cs.
Proof.
  intros cap out size mode opened found heap hand report.
  destruct (GzipFetchFileObjectA.inputs L R st d lb lib fk m p g mode size hand heap)
    as (self & ob & b & oo' & buf & ptr & alloc & opened' & mapped & _ & _ & _ & upper & _ & apart & _).
  rewrite opened in opened';injection opened' as <- <-. rewrite found in mapped;injection mapped as <-.
  pose proof alloc as (_ & _ & _ & in_lib & extent & _ & above & separate).
  fold cap out in extent,above,separate,apart,upper.
  assert (member:In (GzCallA.to_ablockS obj) (GzCallA.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof report as [(_ & _ & _ & _ & _ & _ & frame & _) _].
  assert (same:forall a,out<=a<out+cap ->
      mx (wa a)=m (wa a) /\ (wview psegsAS m (wa a)<>None -> wview psegsAS mx (wa a)<>None)).
  { intros a band. pose proof (@ATOP_hi rc).
    apply (frame a ltac:(unfold ABase.AIMG_HI in *;lia)
       (C.gzc_aclient_heapA AI _ _ a obj member ltac:(fold out;lia))).
    intros [[cell|[msg|(i & released & id & other & [eq|[]] & lookup & inside)]]|sys];[lia|lia| |].
    - subst id. unfold gz_msg_freed in released. destruct (gz_msg g) as [|old text] eqn:previous;[discriminate|].
      destruct (gz_err g=?Z_MEM_ERROR);[discriminate|]. injection released as <-.
      pose proof (apart old other a (GzStateP.in_owned_msg (gz_set_out None g) old text previous) lookup inside);lia.
    - exact (C.gzc_aheap_off_xsysA AI _ _ _ _ _ (GzCallA.to_ablockS obj) a heap member
        ltac:(change (out<=a<out+ab3_size obj);lia) sys). }
  intros a cs start stop cells. eapply GzStateKeepA.rw_cells_agree_wkA;[exact cells| |];intros addr band;
    first [exact (proj2 (same addr ltac:(lia)))|exact (proj1 (same addr ltac:(lia)))].
Qed.
End Diagnostic.
