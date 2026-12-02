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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitFailedHandleAU GzipLookInitCellsAU GzipLookInitErrorPostAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCleanedAU GzipLookInitCleanupBytesAU GzipLookInitCleanupFootprintAU
  GzipLookInitMissingTableAU GzipLookInitMissingGrowthAU GzipDecompLiveAU LookBufferReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU GzEntryKitAU.
Module G:=GzipLookInitMissingGrowthAU. Module Free:=LookBufferReleaseAU. Module Bytes:=GzipLookInitCleanupBytesAU.
Local Notation name r:=(option_map fst r).
Local Notation alloc:=GzMallocCalleeSAU.malloc_resA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitCleanupJoinAU GzipLookInitMissingFieldsAU LookBufferFlowAU LookCleanupAU.
Module Flow:=LookBufferFlowAU. Module Fields:=GzipLookInitMissingFieldsAU.
Module AB:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitUnwindAU GzipLookInitFreedAU.
Lemma rejected_handle g bi fi bo fo :
  gz_size g=0 -> gz_in g=None -> gz_out g=None -> gz_avail_in g=0 ->
  gz_set_size 0 (gz_set_out None (gz_set_in None (GzLookAllocU.la_g1 g bi fi bo fo)))=gz_set_next_in (GpAt 0) g.
Proof. destruct g;cbn;intros -> -> -> ->;reflexivity. Qed.
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(F.pre resv).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Theorem run {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D L R Ri st si d d1 d2 di lb lib lib1 lib2 fk ra sp gp tp fr fc fci lo B p g
    bi fi bo fo i o m m1 m2 mi (pad:list byte) kept s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  let top:=bv_unsigned sp in let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  LazyCallRegion.local_to img GzipGetsNativeFetchAU.destination resource ->
  frame+depth<=D -> frame+AB.AFREE_STACK<=D -> Z.of_nat (cells_size saved)=frame -> (frame=96 -> kept=s11) ->
  pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> resource m ghost ->
  alloc (gz_want g) d lib (Some (bi,fi)) i d1 lib1 m1 -> alloc (2*gz_want g) d1 lib1 (Some (bo,fo)) o d2 lib2 m2 ->
  List.NoDup (map fst (DState.d_blocks d1)) -> DState.d_blocks di=DState.d_blocks d2 ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m si di mi lib2 fci B Ri ->
  pre D GzReadP.GZAVAIL_TICKS_S L Ri mi si di lb lib2 fk ra sp tp fci lo B -> pin mi tp -> W.glk_st_preAU p mi Ri top lo saved ->
  rw_cells img mi (p+40) [C4 (wz (gz_want g))] -> rw_cells img mi (p+48) [C8 (wz i)] -> rw_cells img mi (p+56) [C8 (wz o)] ->
  rw_cells img mi (p+136) [C8 (wz 0)] -> rw_cells img mi (p+144) [C4 (wz 0)] ->
  DrvAgree.magree img (GzipLookInitCellsAU.kept p) m mi ->
  (forall id obj,In id (gz_ownedA g) -> label d lib id=Some obj ->
      DrvAgree.magree img (fun a=>ab3_addr obj<=a<ab3_addr obj+ab3_size obj) m mi) ->
  gz_size g=0 -> GzReadM.gz_rinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g<>COPY -> S.rd_f2sA g di ->
  impl Ri (lift (fun hk=>LookCleanupAU.cleanup (gz_set_size 0 (gz_set_out None (gz_set_in None (GzLookAllocU.la_g1 g bi fi bo fo)))) (Some bi) (Some bo) hk) di) si
    (fun r sx Rx last=>let '(ok,h):=fst r in let dx:=snd r in ok=false /\
      GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (-1) h dx sx Rx last /\ S.rd_f2sA h dx /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h)
    (W.glk_msAU AddrAUS.f___interceptor_trampoline_free p (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44))
        kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) (wz (AddrAUS.f_gz_look+676+20)) gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fci mi top).
Proof.
  intros top saved local deep free_depth width kept11 initial original held first second unique1 blki prefix middle locale frame_i
    size_i ci co cn ca header objects zero read msg rd nc file.
  pose proof (proj1 read) as rh;pose proof rh as (_ & _ & [[_ [ei eo]]|[pos _]] & _ & _ & available & _);[|lia].
  assert (avail:gz_avail_in g=0) by lia. rewrite (rejected_handle g bi fi bo fo zero ei eo avail).
  pose proof initial as [(_ & relation & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _ & ids & _)].
  change (DState.d_alloc_n d+4<2^31) in budget.
  pose proof (proj1 (proj2 (proj2 prefix))) as uniquei.
  pose proof (proj1 (proj1 original)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
     (self & hit & addr & cap) & _).
  assert (mapped:label di lib2 (gz_self g)=Some self).
  { rewrite blki;eapply Free.earlier;[eapply Free.earlier;[exact hit|exact first|exact unique1]|exact second|now rewrite <-blki]. }
  destruct (GzipLookInitFreedAU.table d d1 d2 di lib lib1 lib2 m1 m2 bi fi bo fo i o _ _ low ltac:(lia) first second blki)
    as (different & ip & op & back & labels).
  destruct (G.grown d d1 d2 di lib lib1 lib2 (Some (bi,fi)) (Some (bo,fo)) i o _ _ m1 m2 g ei eo low ltac:(lia) first second blki uniquei) as (_ & _ & new).
  pose proof (GzipLookInitCleanupFootprintAU.id_older d lib (gz_self g) self ids relation hit) as old.
  pose proof (new bi (or_introl (or_introl eq_refl))) as ni. pose proof (new bo (or_intror (or_introl eq_refl))) as no.
  assert (disi:bi<>gz_self g) by (intros ->;lia). assert (diso:bo<>gz_self g) by (intros ->;lia).
  eapply (GzipLookInitUnwindAU.run resv D GzReadP.GZAVAIL_TICKS_S L Ri mi si di lb lib2 fk ra sp gp tp fci lo B p self (gz_self g)
     (gz_set_next_in (GpAt 0) g) bi bo i o _ _ _ pad s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 kept fr t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6);
    [exact free_depth|exact width|exact middle|exact locale|exact mapped|exact addr|exact cap|exact disi|exact diso|exact different|
     exact ip|exact op|exact frame_i|exact ci|exact size_i|exact msg|exact (proj1 (proj2 file))|].
  intros sx Rx mx u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 released ready pinx selfx raw sz stored.
  rewrite labels in released,ready,selfx. set (dx:=Free.after (Some bi) (Free.after (Some bo) di)) in *.
  assert (broad:F.post D sp tp L Ri lb lib2 fk (fun a=>p<=a<p+248 \/ Free.window (Some bi) i (gz_want g) a \/ Free.window (Some bo) o (2*gz_want g) a) lo mi sx dx mx lib fci B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact released|intros a [inward|[outward|selfstore]];cbn [Free.window];tauto]. }
  eapply (GzipLookInitCleanupJoinAU.run resv resource ghost D GzReadP.GZAVAIL_TICKS_S L R Ri Rx m mi mx st si sx d d1 d2 di dx lb lib lib1 lib2 fk
       ra ra sp gp tp fr fc fci fci lo B p g (Some (bi,fi)) (Some (bo,fo)) i o (gz_want g) (2*gz_want g) m1 m2 (GpAt 0) 0 pad s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6);
    first [eassumption|solve [intros eq;first [exact (kept11 eq)|discriminate eq]]|apply Z.leb_le;reflexivity|exact file].
Qed.
End Exit.
