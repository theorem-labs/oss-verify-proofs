(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame InitMem Walk MState Cells ZBridge.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitFailedHandleAU GzipLookInitCellsAU GzipLookInitErrorPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCleanedAU GzipLookInitCleanupBytesAU GzipLookInitCleanupFootprintAU
  GzipLookInitMissingTableAU GzipLookInitMissingGrowthAU GzipDecompLiveAU LookBufferReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU GzEntryKitAU.
Module G:=GzipLookInitMissingGrowthAU. Module Free:=LookBufferReleaseAU. Module Bytes:=GzipLookInitCleanupBytesAU.
Local Notation name r:=(option_map fst r).
Local Notation alloc:=GzMallocCalleeSAU.malloc_resA.
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(F.pre resv).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Theorem run {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D T L R0 Ri R m0 mi m st0 si st d0 d1 d2 di d lb lib lib1 libi fk caller ra sp gp tp fr fc0 fci fc lo B p g
    ri ro i o ni no m1 m2 chosen raw_next (pad:list byte)
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  let top:=bv_unsigned sp in let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let clean:=gz_set_next_in chosen g in
  LazyCallRegion.local_to img GzipGetsNativeFetchAU.destination resource ->
  frame+depth<=D -> Z.of_nat (cells_size saved)=frame -> (frame=96 -> v11=s11) -> GzOpenS.GZERROR_TICKS<=T ->
  pre D GzReadP.GZLOOK_TICKS_S L R0 m0 st0 d0 lb lib fk ra sp tp fc0 lo B -> hand m0 d0 lib p g -> resource m0 ghost ->
  alloc ni d0 lib ri i d1 lib1 m1 -> alloc no d1 lib1 ro o d2 libi m2 ->
  List.NoDup (map fst (DState.d_blocks d1)) -> DState.d_blocks di=DState.d_blocks d2 ->
  F.post D sp tp L R0 lb lib fk (fun a=>p<=a<p+248) lo m0 si di mi libi fci B Ri ->
  pre D T L Ri mi si di lb libi fk caller sp tp fci lo B ->
  F.post D sp tp L Ri lb libi fk (fun a=>p<=a<p+248 \/ Free.window (name ri) i ni a \/ Free.window (name ro) o no a) lo mi st d m lib fc B R ->
  DState.d_blocks d=DState.d_blocks d0 ->
  pre D T L R m st d lb lib fk caller sp tp fc lo B -> pin m tp -> W.glk_st_preAU p m R top lo saved ->
  DrvAgree.magree img (GzipLookInitCellsAU.kept p) m0 mi ->
  (forall id k,In id (gz_ownedA g) -> label d0 lib id=Some k ->
       DrvAgree.magree img (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k) m0 mi) ->
  (forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> a+Z.of_nat (cells_size cs)<=p+40 \/ p+44<=a ->
       rw_cells img mi a cs -> rw_cells img m a cs) ->
  rw_cells img m (p+40) [C4 (wz 0)] -> rw_cells img mi (p+48) [C8 (wz i)] -> rw_cells img mi (p+56) [C8 (wz o)] ->
  rw_cells img mi (p+136) [C8 (wz raw_next)] -> rw_cells img mi (p+144) [C4 (wz 0)] ->
  gz_size g=0 -> GzReadM.gz_rinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g<>COPY -> S.rd_f2sA g d ->
  impl R (lift (LookCleanupAU.report clean) d) st
    (fun r sx Rx last=>let '(ok,h):=fst r in let dx:=snd r in ok=false /\
      GzipLookAvailReturnAU.returned resource ghost D L R0 m0 d0 lb lib fk ra sp gp tp lo B p g
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (-1) h dx sx Rx last /\ S.rd_f2sA h dx /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h)
    (W.glk_msAU AddrAUS.f_gz_error p v2 v3 v4 v5 v7 v8 v9 v10 v11 site gp tp t0 t1 t2
       (wz p) (wz (-4)) (wz AddrAUS.d_gzread____str__5) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top saved clean local deep width kept11 tick initial original held first second unique1 blki via middle cleanup dback
    entry locale raw oldfields oldowned stored cs ci co cn ca zero read msg rd nc file.
  pose proof initial as [(_ & relation0 & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _ & ids & _)].
  change (DState.d_alloc_n d0+4<2^31) in budget.
  pose proof (proj2 (proj2 via)) as [uniquei _].
  assert (unique2:List.NoDup (map fst (DState.d_blocks d2))) by now rewrite <-blki.
  assert (grow:forall id k,label d0 lib id=Some k -> label di libi id=Some k).
  { intros id k hit;rewrite blki;eapply Free.earlier;[eapply Free.earlier;[exact hit|exact first|exact unique1]|exact second|exact unique2]. }
  destruct (GzipLookInitMissingTableAU.buffers ni no d0 d1 d2 di lib lib1 libi ri ro i o m1 m2 first second unique2 blki) as (ip & op & _).
  pose proof (proj1 read) as rh;pose proof rh as (_ & _ & [[_ [ei eo]]|[pos _]] & _);[|lia].
  destruct (G.grown d0 d1 d2 di lib lib1 libi ri ro i o ni no m1 m2 g ei eo low ltac:(lia) first second blki uniquei)
     as (growth & incl_ & fresh).
  assert (parent:F.post D sp tp L R0 lb lib fk (window d0 lib p g) lo m0 st d m lib fc B R).
  { eapply GzipLookInitCleanupFootprintAU.joined;[change (frame+32768<=D) in deep;lia|exact initial| |exact ei|exact eo|exact via|
       exact growth|exact incl_|exact fresh|exact grow|exact ip|exact op|exact dback|exact cleanup].
    eapply GzEntryKitAU.gz_in_heap_appA;exact (proj2 original). }
  pose proof (proj1 (proj1 original)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      self & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  assert (selfi:blk_isA (label di libi) (gz_self g) p 248).
  { destruct self as (k & hit & addr & cap);exists k;exact (conj (grow _ _ hit) (conj addr cap)). }
  destruct (GzipDecompLiveAU.bytes L Ri (ModelA.psa_m si) (DState.d_blocks di) lb libi fk mi
       (proj1 (proj1 middle)) _ _ _ selfi ltac:(lia)) as (wi & _ & image_low).
  assert (self1:blk_isA (label d lib) (gz_self g) p 248) by now rewrite dback.
  destruct (GzipDecompLiveAU.bytes L R (ModelA.psa_m st) (DState.d_blocks d) lb lib fk m
      (proj1 (proj1 entry)) _ _ _ self1 ltac:(lia)) as (wfull & _).
  assert (objects:forall id k,In id (gz_ownedA g) -> label d0 lib id=Some k ->
      DrvAgree.magree img (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k) m0 m).
  { intros id k belongs hit;eapply DrvAgree.magree_trans;[exact (oldowned _ _ belongs hit)|].
    pose proof (GzipLookInitCleanupFootprintAU.id_older d0 lib id k ids relation0 hit) as older.
    assert (other:forall {A:Type} (r:option (N*A)),(forall b,In b (G.ids r) -> DState.d_alloc_n d0<=Z.of_N b) -> name r<>Some id).
    { intros A r ranks;destruct r as [[b x]|];[|discriminate];intros eq;injection eq as ->;pose proof (ranks _ (or_introl eq_refl));lia. }
    eapply (Bytes.released D L Ri mi (ModelA.psa_m si) di lb libi fk sp tp lo st d m lib fc B R p (name ri) i ni (name ro) o no id k);[exact (proj1 (proj1 middle))|exact (proj1 (proj2 (proj1 middle)))|exact uniquei|
      exact (proj1 (proj2 middle))|exact (grow _ _ hit)|apply other;intros;apply fresh;now left|apply other;intros;apply fresh;now right|
      exact ip|exact op|exact (apart id k belongs hit)|exact cleanup]. }
  eapply (GzipLookInitCleanedAU.run resv resource ghost D T L R0 R m0 m st0 st d0 d lb lib fk caller ra sp gp tp fr fc0 fc lo B p g
      chosen raw_next i o pad s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6);
    try assumption.
  - eapply DrvAgree.magree_trans;[exact oldfields|exact (Bytes.header p mi m image_low wi stored)].
  - exact (stored (p+48) [C8 (wz i)] ltac:(lia) ltac:(cbn;lia) ltac:(right;lia) ci).
  - exact (stored (p+56) [C8 (wz o)] ltac:(lia) ltac:(cbn;lia) ltac:(right;lia) co).
  - exact (stored (p+136) [C8 (wz raw_next)] ltac:(lia) ltac:(cbn;lia) ltac:(right;lia) cn).
  - exact (stored (p+144) [C4 (wz 0)] ltac:(lia) ltac:(cbn;lia) ltac:(right;lia) ca).
  - eapply wr_at_sub;[exact wfull|lia|lia].
Qed.
End Exit.
