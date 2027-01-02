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
Lemma same_handle g : gz_in g=None -> gz_out g=None -> gz_set_out None (gz_set_in None g)=g.
Proof. destruct g;cbn;intros -> ->;reflexivity. Qed.
Lemma same_next g : gz_set_next_in (gz_next_in g) g=g.
Proof. destruct g;reflexivity. Qed.
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(F.pre resv).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Theorem run {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D L R R1 R2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk ra caller sp gp tp fr fc lo B p g
    ri ro i o m m1 mint m2 m3 before (pad:list byte) kept s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let top:=bv_unsigned sp in let q:=wz (top-frame) in
  let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  LazyCallRegion.local_to img GzipGetsNativeFetchAU.destination resource ->
  frame+depth<=D -> frame+AB.AFREE_STACK<=D -> Z.of_nat (cells_size saved)=frame -> (frame=96 -> kept=s11) ->
  pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> resource m ghost ->
  alloc (gz_want g) d lib ri i d1 lib1 m1 -> alloc (2*gz_want g) d1 lib1 ro o d2 lib2 m2 ->
  F.post D sp tp L R lb lib fk (fun _=>False) lo m st1 d1 m1 lib1 fc B R1 -> munch [(p+48,p+56)] m1 mint -> wmono img m1 mint ->
  F.post AB.AMALLOC_STACK q tp L R1 lb lib1 fk (fun _=>False) lo mint st2 d2 m2 lib2 fc B R2 ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m st2 d2 m3 lib2 fc B R2 ->
  pre D 2 L R2 m3 st2 d2 lb lib2 fk caller sp tp fc lo B -> pin m3 tp -> W.glk_st_preAU p m3 R2 top lo saved ->
  Flow.destination false p g i o sp gp tp kept fr fc m2 before m3 ->
  ri=None \/ ro=None -> gz_size g=0 -> GzReadM.gz_rinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g<>COPY -> S.rd_f2sA g d ->
  impl R2 (lift (GzLookAllocU.la_cases g ri ro) d2) st2
    (fun r sx Rx last=>let '(ok,h):=fst r in let dx:=snd r in ok=false /\
      GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (-1) h dx sx Rx last /\ S.rd_f2sA h dx /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h) before.
Proof.
  intros top q saved local deep free_depth width kept11 initial original held first second cp1 in_store in_mono cp2 prefix middle locale frame_i
    (v0 & v1 & v2 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & -> & out_store & out_mono & co & ci) missing zero read msg rd nc [file [wf err]].
  pose proof (proj1 read) as rh;pose proof rh as (_ & _ & [[_ [ei eo]]|[pos _]] & _ & _ & bounds & _);[|lia].
  assert (avail:gz_avail_in g=0) by lia.
  pose proof (proj1 (proj1 original)) as rep0.
  pose proof rep0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
     (self & lookup & addr & cap) & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  pose proof initial as [(_ & relation & _) (thread & _ & _ & _ & _ & _ & _ & low & budget & _ & ids & _)].
  change (DState.d_alloc_n d+4<2^31) in budget.
  pose proof (proj1 (proj2 (proj2 cp1))) as unique1.
  pose proof (proj1 (proj2 (proj2 cp2))) as unique2.
  assert (grow1:forall b k,label d lib b=Some k -> label d1 lib1 b=Some k)
    by (intros b k hit;eapply Free.earlier;[exact hit|exact first|exact unique1]).
  assert (grow2:forall b k,label d lib b=Some k -> label d2 lib2 b=Some k)
    by (intros b k hit;eapply Free.earlier;[now apply grow1|exact second|exact unique2]).
  destruct (GzipLookInitMissingTableAU.buffers _ _ d d1 d2 d2 lib lib1 lib2 ri ro i o m1 m2 first second unique2 eq_refl)
    as (ip & op & back & labels).
  destruct (G.grown d d1 d2 d2 lib lib1 lib2 ri ro i o _ _ m1 m2 g ei eo low ltac:(lia) first second eq_refl unique2) as (_ & _ & new).
  pose proof (GzipLookInitCleanupFootprintAU.id_older d lib (gz_self g) self ids relation lookup) as oldself.
  assert (other:forall {A:Type} (r:option (N*A)),(forall b,In b (G.ids r) -> DState.d_alloc_n d<=Z.of_N b) -> name r<>Some (gz_self g)).
  { intros A r bound;destruct r as [[b bytes]|];[|discriminate];intros eq;injection eq as ->.
    pose proof (bound _ (or_introl eq_refl));lia. }
  assert (physical:forall b k,label d lib b=Some k -> DrvAgree.magree img
     (fun a=>ab3_addr k<=a<ab3_addr k+ab3_size k /\ ~(p+48<=a<p+64)) m m3).
  { intros b k hit;exact (Fields.prefix D L R R1 R2 m m1 mint m2 m3 (ModelA.psa_m st) st1 st2 d d1 d2 lb lib lib1 lib2 fk sp q tp fc lo B p b k
      (proj1 (proj1 initial)) thread hit (grow1 _ _ hit) cp1 in_store in_mono cp2 out_store out_mono). }
  pose proof (physical _ _ lookup) as header;rewrite addr in header.
  destruct (Fields.raw m (label d lib) p g rep0 zero avail) as (raw_next & sz0 & cn0 & ca0).
  assert (sz:rw_cells img m3 (p+40) [C4 (wz 0)]) by (eapply DrvAgree.rw_cells_magree;[exact header|exact sz0|intros a band;cbv beta;cbn [cells_size csize] in band;split;lia]).
  assert (cn:rw_cells img m3 (p+136) [C8 (wz raw_next)]) by (eapply DrvAgree.rw_cells_magree;[exact header|exact cn0|intros a band;cbv beta;cbn [cells_size csize] in band;split;lia]).
  assert (ca:rw_cells img m3 (p+144) [C4 (wz 0)]) by (eapply DrvAgree.rw_cells_magree;[exact header|exact ca0|intros a band;cbv beta;cbn [cells_size csize] in band;split;lia]).
  assert (condition:GzLookAllocU.la_cases g ri ro=(fun hk=>LookCleanupAU.cleanup g (name ri) (name ro) hk)).
  { destruct ri as [[bi fi]|],ro as [[bo fo]|];[destruct missing;discriminate| | |].
    all:unfold GzLookAllocU.la_cases,LookCleanupAU.cleanup,LookCleanupAU.report;rewrite (same_handle g ei eo);reflexivity. }
  rewrite condition.
  destruct (GzipLookInitMissingTableAU.system _ _ _ _ _ _ _ _ first) as [sy1 er1].
  destruct (GzipLookInitMissingTableAU.system _ _ _ _ _ _ _ _ second) as [sy2 er2].
  assert (file2:S.rd_f2sA g d2).
  { unfold S.rd_f2sA,S.rd_f2A in *;rewrite sy2,sy1;split;[exact file|]. split;[exact wf|].
    destruct er2 as [-> | ->];[destruct er1 as [-> | ->]|];first [exact err|unfold DslZlibS.ENOMEM;lia]. }
  eapply (LookCleanupAU.run resv D 2 L R2 st2 d2 lb lib2 fk caller sp gp tp fc lo B p self (gz_self g) g (name ri) (name ro) i o
       (gz_want g) (2*gz_want g) m3 saved);
    [exact free_depth|exact width|exact middle|exact locale|apply grow2;exact lookup|exact addr|exact cap|apply other;intros;apply new;now left|
     apply other;intros;apply new;now right|destruct missing as [-> | ->];[now left|now right]|exact ip|exact op|exact frame_i|exact ci|
     exact msg|exact (proj1 (proj2 file2))|].
  intros sx Rx mx t0 t1 t2 b3 b4 b5 b6 b7 t3 t4 t5 t6 dx1 lx1 dx lx released ready pinx mapped raw stored.
  change (lx=lib) in labels;rewrite labels in released,ready,mapped.
  assert (broad:F.post D sp tp L R2 lb lib2 fk (fun a=>p<=a<p+248 \/ Free.window (name ri) i (gz_want g) a \/ Free.window (name ro) o (2*gz_want g) a) lo m3 sx dx mx lib fc B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact released|intros a [outward|inward];tauto]. }
  rewrite <-(same_next g) at 1.
  eapply (GzipLookInitCleanupJoinAU.run resv resource ghost D 2 L R R2 Rx m m3 mx st st2 sx d d1 d2 d2 dx lb lib lib1 lib2 fk caller ra sp gp tp fr fc fc fc lo B p g
       ri ro i o (gz_want g) (2*gz_want g) m1 m2 (gz_next_in g) raw_next pad s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) t0 t1 t2 b3 b4 b5 b6 b7 t3 t4 t5 t6);
     first [exact local|exact deep|exact width|solve [intros eq;first [exact (kept11 eq)|discriminate eq]]|exact initial|exact original|exact held|
       exact first|exact second|exact unique1|reflexivity|exact prefix|exact middle|exact broad|exact back|exact ready|exact pinx|exact raw|
       exact ci|exact co|exact cn|exact ca|exact zero|exact read|exact msg|exact rd|exact nc|idtac].
  - intros a num in_fields;apply header;[exact num|unfold GzipLookInitCellsAU.kept in in_fields;split;lia].
  - intros id k own hit a number range;apply (physical _ _ hit);[exact number|].
    split;[exact range|pose proof (apart id k own hit);lia].
  - intros a cs below high _ cells;exact (stored a cs below high cells).
  - exact (stored (p+40) [C4 (wz 0)] ltac:(lia) ltac:(cbn;lia) sz).
  - unfold S.rd_f2sA,S.rd_f2A in file2 |- *;unfold dx,dx1;destruct ri as [[bi bi']|],ro as [[bo bo']|];exact file2.
Qed.
End Exit.
