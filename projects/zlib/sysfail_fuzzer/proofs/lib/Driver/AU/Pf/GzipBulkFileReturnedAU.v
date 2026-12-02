(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS DslZlibS GzReadFacts StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzDpostSeqAU GzOpenSAU GzReadSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileEffectAU GzipBulkFileServiceAU GzipBulkFileTraceAU GzipBulkFileLoadStopAU
  GzipBulkFileErrorReturnAU GzipBulkFileReadyAU GzipBulkFilePathAU GzipBulkFileEntryAU GzipBulkReadFrameAU GzipBulkProgressAU GzipRuntimePinAU
  GzipReadRetryReportAU PublicWriteFrameAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Ready:=GzipBulkFileReadyAU. Module Trace:=GzipBulkFileTraceAU.
Module E:=GzipBulkFileEffectAU. Module S:=GzipBulkFileServiceAU. Module Rtn:=GzipBulkFileErrorReturnAU. Module P:=GzipBulkProgressAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation io:=AddrAUS.d_sc_io.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU). Local Notation file d:=(DslZlibS.zt_sys (d_t d)).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g). Local Notation window d lib p g n:=(fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).

Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem prepare D T L R m st d lb lib fk lo B p g n acc parent sp gp tp temp fr fc junk saved code bytes h dx sx Rx last :
  let top:=bv_unsigned sp in let q:=top-240 in let got:=len acc in let remain:=n-got in let k:=len bytes in let out:=acc++bytes in
  4512<=D -> 0<remain -> n<=32768 -> gz_have g=0 -> gz_mode g=GZ_READ -> cells_size saved=104%nat ->
  F.pre resv D T L R m st d lb lib fk parent sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  rw_cells img m q (P.frame p junk remain saved) -> GzReadSAU.buf_bytesA io acc m ->
  S.result resv D T L R m st d lb lib fk lo B p g got remain got remain parent sp gp tp temp fr fc ((code,bytes,h),dx) sx Rx last ->
  Trace.observed d g remain (code,bytes,h) dx ->
  exists libx fcx fx t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    let mf:=ms_mem last in
    last=MS (GzipBulkReadFrameAU.registers GzipBulkFileEntryAU.link (wz q) gp tp t0 t1 t2 p got remain (wz code) a1 a2 a3 a4 a5 a6 a7
       temp (wz (io+got)) t3 t4 t5 t6) fx (wz (AddrAUS.f_gz_read+544)) fcx None mf (seg_rom img) /\
    F.pre resv D (T+d_alloc_n d-d_alloc_n dx) L Rx mf sx dx lb libx fk parent sp tp fcx lo B /\ pin mf tp /\ hand mf dx libx p h /\
    F.post D sp tp L R lb lib fk (window d lib p g n) lo m sx dx mf libx fcx B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ GzCallAU.gz_bkeepA d dx lib (fp d lib p g) /\
    rw_cells img mf q (P.frame p junk k saved) /\ GzReadSAU.buf_bytesA io out mf /\
    (exists suffix,rw_cells img mf (io+len out) [CB (Z.to_nat (n-len out)) suffix]) /\
    (code=0 \/ code= -1) /\ gz_mode h=GZ_READ /\ GzBoundS.gz_sum h=GzBoundS.gz_sum g /\ k<=remain /\
    (code=0 -> exists r sy er,GzLoadKitP.load_run (S (Z.to_nat remain)) (gz_fd g) remain [] (file d) 0=(r,bytes,sy,er) /\
      GzipBulkFileLoadStopAU.reported r er bytes=false /\ h=Ready.flagged g r er /\ dx=F.state d sy er).
Proof.
  intros top q got remain k out deep width max empty mode wordcount pre pinned held slots prefix (r & sy & er & plan & returned) observation.
  set (mid:=F.state d sy er). set (flag:=Ready.flagged g r er).
  assert (count_out:len out=got+k) by (unfold out,got,k;rewrite length_app,Nat2Z.inj_add;reflexivity).
  pose proof pre as [(_ & _ & _ & _ & _ & sys & _ & _ & floor0 & _) (thread & _ & even & _ & _ & _ & _ & _ & budget & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor);change (lo<=top-D) in floor. change (ATOP+4096<=lo) in floor0.
  pose proof (@ATOP_lo rc). destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk parent sp tp fc lo B p g ltac:(lia) pre held)
    as (low & upper & _).
  assert (static:io+32768<=AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
      errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi) by (repeat split;apply Z.leb_le;reflexivity).
  assert (stage:forall at_call,Ready.loaded resv D T L R m st d lb lib fk lo B p g got remain got remain parent sp gp tp temp fr fc r bytes sy er at_call ->
    let mx:=ms_mem at_call in F.post D sp tp L R lb lib fk (window d lib p g n) lo m st mid mx lib fc B R /\
      rw_cells img mx q (P.frame p junk k saved) /\ GzReadSAU.buf_bytesA io out mx /\
      (exists suffix,rw_cells img mx (io+len out) [CB (Z.to_nat (n-len out)) suffix])).
  { intros at_call body mx.
    destruct (E.loaded resv D T L R m st d lb lib fk lo B p g got remain got remain parent sp gp tp temp fr fc r bytes sy er at_call n acc
      deep ltac:(unfold got;lia) eq_refl eq_refl max ltac:(lia) pre pinned held prefix body) as (physical & output & tail).
    split;[exact physical|]. split;[|exact (conj output tail)].
    destruct body as (_ & _ & _ & _ & count & _ & _ & _ & _ & _ & writes & mono). unfold P.frame.
    eapply (E.frame top p tp m mx got remain);first [exact slots|exact count|exact writes|exact mono|rewrite thread;unfold q in *;lia|unfold q,got,remain in *;lia]. }
  destruct (GzipBulkFileLoadStopAU.reported r er bytes) eqn:reported.
  - destruct returned as [-> (before & body & (fx & fcx & libx & route & physical & preserve & blocks & lists & rep & owned & _) & agrees)].
    destruct (stage before body) as (first & stage_slots & data & spare).
    destruct body as (_ & staged & strong & hand1 & _ & _ & _ & used & _).
    fold flag mid in hand1,staged,physical,blocks,lists. set (mx:=ms_mem last) in *.
    destruct (Trace.diagnostic_shape d g remain r bytes sy er h dx plan reported observation) as (allocation & shape);fold flag in shape.
    assert (mode1:gz_mode flag=GZ_READ) by exact mode.
    assert (final_handle:hand mx dx libx p h).
    { rewrite shape in rep,owned |- *. destruct ((proj1 (proj2 (proj1 hand1))) mode1) as (rh & wq & ui & wb & copy).
      split;[|exact owned]. split;[exact rep|]. split.
      - intros _. split;[apply GzReadFacts.rhinv_error_m;[exact rh|right;right;left;reflexivity]|].
        destruct allocation;exact (conj wq (conj ui (conj wb copy))).
      - intros write;destruct allocation;change (gz_mode flag=GZ_WRITE) in write;rewrite mode1 in write;discriminate. }
    assert (error_window:forall a,GzOpenSAU.gz_error_xA (tab mid lib) p flag a -> fp d lib p g a).
    { intros a touch. exact (PublicWriteFrameAU.w0_errx_fpA (tab mid lib) p flag a (proj1 (proj2 hand1)) touch). }
    assert (effect:F.post D sp tp L R lb lib fk (window d lib p g n) lo m sx dx mx libx fcx B Rx).
    { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
      - eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact physical].
      - intros a [earlier|diagnosis];[exact earlier|left;now apply error_window]. }
    pose proof observation as (fresh & sched & cfg & clocks & _).
    assert (restored:F.pre resv D (T+d_alloc_n d-d_alloc_n dx) L Rx mx sx dx lb libx fk parent sp tp fcx lo B /\ pin mx tp).
    { subst tp;eapply (GzipReadRetryReportAU.next_budget resv D T _ L R Rx m mx st sx d dx lb lib libx fk parent sp fc fcx lo B p g n parent);
        first [exact even|exact pre|exact pinned|exact held|exact effect|exact sched|exact cfg|unfold got,remain in *;lia]. }
    destruct restored as [parent1 pin1].
    assert (saved1:rw_cells img mx q (P.frame p junk k saved)).
    { eapply preserve;[unfold q,top;lia| |exact stage_slots]. change (q+Z.of_nat (136+cells_size saved)<=top)%Z.
      rewrite wordcount;unfold q;lia. }
    assert (kept:forall a cs,io<=a -> a+Z.of_nat (cells_size cs)<=io+32769 -> rw_cells img (ms_mem before) a cs ->rw_cells img mx a cs).
    { intros a cs lower cap given. eapply (DrvAgree.rw_cells_magree img GzipReadRetryInputAU.scratch);
        [intros z _ inside;exact (agrees z inside)|exact given|intros z hit;left;lia]. }
    destruct spare as [raw tail]. assert (outbytes:GzReadSAU.buf_bytesA io out mx).
    { apply kept;[lia|cbn [cells_size csize];rewrite Nat.add_0_r;unfold remain in *;lia|exact data]. }
    assert (outtail:rw_cells img mx (io+len out) [CB (Z.to_nat (n-len out)) raw]).
    { apply kept;[lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by (unfold remain in *;lia);lia|exact tail]. }
    destruct route as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & state).
    exists libx,fcx,fx,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6;cbv zeta;fold mx q out k got.
    split;[exact state|]. split;[exact parent1|]. split;[exact pin1|]. split;[exact final_handle|]. split;[exact effect|]. split;[exact lists|].
    split;[|split;[exact saved1|]]. 
    + intros id val at0. destruct (blocks id val at0) as [unchanged|changed];[now left|right].
      intros obj present tid a inside;apply error_window;eapply changed;eassumption.
    + split;[exact outbytes|]. split;[exists raw;exact outtail|]. split;[now right|]. split.
      * rewrite shape;destruct allocation;exact mode.
      * split;[rewrite shape;destruct allocation;reflexivity|].
        split;[exact used|discriminate].
  - destruct returned as (-> & -> & -> & -> & -> & body).
    destruct (stage last body) as (effect & saved1 & output & tail).
    destruct body as (route & after & strong & held1 & _ & _ & _ & used & _). rewrite reported in route.
    destruct route as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & state).
    exists lib,fc,fr,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6;cbv zeta;fold q got k out.
    split;[exact state|]. change (d_alloc_n (F.state d sy er)) with (d_alloc_n d).
    replace (T+d_alloc_n d-d_alloc_n d) with T by ring. split;[exact after|]. split;[exact strong|]. split;[exact held1|].
    split;[exact effect|]. split;[intros id e obj _ _ hit;eapply bmapA_In;exact hit|]. split;[intros id e hit;now left|].
    split;[exact saved1|]. split;[exact output|]. split;[exact tail|]. split;[now left|]. split;[exact mode|]. split;[reflexivity|].
    split;[exact used|intros _;exists r,sy,er;auto].
Qed.
End Caller.
