(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Walk MState Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzPathS SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzCallAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailErrorFrameAU GzipAvailRestoredAU
  GzLookWalkPfAU GzipErrorResultAU LookMemoryErrorAU LookCleanupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzDpostSeqAU GzCallInstSAU GzReadSAUW2 GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitErrorModelAU GzipLookInitErrorReturnAU GzipLookAvailReturnAU
  GzipGetsNativeFetchAU GzipReadRetryFactsAU GzipReadRetryInputAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLookWalkPfAU.
Module F:=GzipAvailFrameAU.
Module Y:=GzipAvailRestoredAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation frame:=112. Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation site:=(wz (AddrAUS.f_gz_look+676+100)).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzCallAU.gz_locale_pinA img AciLocaleSAU.LOCP_SAU).
Local Notation label d lib:=(bmapA (DState.d_blocks d) lib).
Module C:=GzCallInstSAU. Module S:=GzReadSAUW2. Module K:=GzipReadRetryFactsAU.
Local Notation window d lib p g:=(fun a=>gzfpA (label d lib) p g a \/ GzReadP.no_buf a).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(F.pre resv).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Theorem run {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D T L R0 R m0 m st0 st d0 d lb lib fk caller ra sp gp tp fr fc0 fc lo B p g0 g (pad:list byte)
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  let top:=bv_unsigned sp in let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  LazyCallRegion.local_to img GzipGetsNativeFetchAU.destination resource ->
  frame+depth<=D -> Z.of_nat (cells_size saved)=frame -> (frame=96 -> v11=s11) -> GzOpenS.GZERROR_TICKS<=T ->
  pre D GzReadP.GZLOOK_TICKS_S L R0 m0 st0 d0 lb lib fk ra sp tp fc0 lo B -> hand m0 d0 lib p g0 -> resource m0 ghost ->
  F.post D sp tp L R0 lb lib fk (window d0 lib p g0) lo m0 st d m lib fc B R ->
  DState.d_blocks d=DState.d_blocks d0 -> gz_blks g=gz_blks g0 -> gz_self g=gz_self g0 ->
  pre D T L R m st d lb lib fk caller sp tp fc lo B -> pin m tp -> W.glk_st_preAU p m R top lo saved ->
  rep m (label d lib) p g -> gz_in_heapA (label d lib) g lib -> GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g ->
  GzReadRun.gz_rdW g -> gz_how g<>COPY -> S.rd_f2sA g d ->
  impl R (lift (LookCleanupAU.report g) d) st
    (fun r sx Rx last=>let '(ok,h):=fst r in let dx:=snd r in ok=false /\
      GzipLookAvailReturnAU.returned resource ghost D L R0 m0 d0 lb lib fk ra sp gp tp lo B p g0
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (-1) h dx sx Rx last /\ S.rd_f2sA h dx /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h)
    (W.glk_msAU AddrAUS.f_gz_error p v2 v3 v4 v5 v7 v8 v9 v10 v11 site gp tp t0 t1 t2
       (wz p) (wz (-4)) (wz AddrAUS.d_gzread____str__5) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top saved local deep width kept11 ticks initial original held prefix blocks names self entry locale raw represented owned rh msg [wb [wq ui]] nc [file [wf errno]].
  pose proof entry as [(_ & relation & uniq & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _ & _ & ids & _)].
  set (native:=GzipLookInitErrorReturnAU.run resv D T L R m st d lb lib fk caller ra sp gp tp fr fc lo B p g pad
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      deep width kept11 ticks entry locale raw represented owned (GzReadM.gz_rhinv_path g rh) msg wf).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply GzipLookInitErrorModelAU.returned;[exact low|unfold GzOpenS.GZERROR_TICKS in ticks;lia|exact uniq|exact native]. }
  intros [[ok h] dx] sx Rx last [(_ & fr' & fc' & libx & back & report & bk & lk & repx & living & lookup) [shape [fresh [sy er]]]].
  cbn [fst snd] in shape,report,lk,repx,living. injection shape as -> ->.
  set (mx:=ms_mem last) in *. set (h:=gz_set_errmsg (-4) GzNoMsg g) in *.
  assert (parent:F.post D sp tp L R0 lb lib fk (window d0 lib p g0) lo m0 sx dx mx libx fc' B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    - eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact prefix|exact report].
    - intros a [old|changed];[exact old|left]. pose proof (PublicWriteFrameAU.w0_errx_fpA (label d lib) p g a (proj1 owned) changed) as fp.
      unfold gzfpA in fp |- *;now rewrite blocks,names,self in fp. }
  pose proof (proj1 report) as (_ & _ & _ & _ & hp & relationx & _).
  pose proof (K.map L Rx sx mx d dx lb lib libx fk g h hp relation relationx (proj2 (proj2 (proj2 prefix))) owned living lk fresh) as mapped.
  assert (read:GzReadM.gz_rhinv h).
  { change (GzReadM.gz_rhinv (gz_error_m g (-4) (Some GzReadM.msg_oom) None)).
    apply GzReadFacts.rhinv_error_m;[exact rh|do 5 right;now left]. }
  assert (res:resource mx ghost).
  { eapply (local m0 mx ghost);[|exact held]. intros x inside.
    eapply (GzipReadRetryInputAU.scratch_kept D L R0 m0 _ d0 lb lib fk p g0 sp tp lo sx dx mx libx fc' B Rx);
      [exact (proj1 (proj1 initial))|exact original|exact (proj1 (proj2 initial))| |now left].
    eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact parent|intros a [fp|no];[exact fp|contradiction]]. }
  split;[reflexivity|]. split.
  - destruct back as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & returned).
    exists u0,u1,u2,c1,c2,c3,c4,c5,c6,c7,u3,u4,u5,u6,fr',fc',mx,libx;split;[exact returned|]. split;[exact parent|]. split.
    + unfold GzCallAU.gz_lkeepA in lk |- *;now rewrite blocks in lk.
    + split;[destruct living as (distinct & members & separate);split;[exact distinct|];split;[|exact separate];
       intros id present;destruct (members id present) as (k & hit & member);exists k;split;[exact hit|apply in_or_app;now right]|].
      split;[exact (conj (conj repx read) (conj wq (conj ui (fun eq=>False_rect _ (nc eq)))))|]. split;[|exact res].
      unfold S.blk_mkeepA in mapped |- *;now rewrite names,blocks in mapped.
  - split;[|split;[intros _;reflexivity|exact wb]].
    unfold S.rd_f2sA,S.rd_f2A in *;cbn [snd];rewrite sy,er;exact (conj file (conj wf errno)).
Qed.
End Exit.
