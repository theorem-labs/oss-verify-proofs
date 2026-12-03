(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZliftBremsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallInstSAU GzRepsCAU GzWriteSAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipAvailFrameAU GzipGetsNativeFetchAU
  GzipReadRetryInputAU GzipInitialCompressedAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module M:=GzMallocCalleeSAU.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation img:=psegsAUS. Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation tab d lib:=(bmapA (d_blocks d) lib).

Theorem next {rc:runConstT} {Context:Type} (resource:(word->option byte)->Context->Prop) ghost
    resv D L R Rf st sf d d1 d2 done lb lib lib1 lib2 libf fk lo B ra sp tp fc fc' first last p g i o mi mo bi fi bo fo :
  let m:=ms_mem first in let mf:=ms_mem last in
  LazyCallRegion.local_to img GzipGetsNativeFetchAU.destination resource ->
  0<D -> F.pre resv D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g -> resource m ghost ->
  M.malloc_resA (gz_want g) d lib (Some (bi,fi)) i d1 lib1 mi -> M.malloc_resA (2*gz_want g) d1 lib1 (Some (bo,fo)) o d2 lib2 mo ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m sf done mf libf fc' B Rf ->
  d_alloc_n d2<=d_alloc_n done<=d_alloc_n d2+1 -> d_sched32 done=d_sched32 d2 -> d_cfg done=d_cfg d2 ->
  F.pre resv D GzReadP.GZAVAIL_TICKS_S L Rf mf sf done lb libf fk ra sp tp fc' lo B /\ pin mf tp /\ resource mf ghost.
Proof.
  intros m mf local positive pre pinned original held grant1 grant2 result ticks schedule cfg.
  pose proof pre as [(heap & _) (thread & _ & _ & _ & _ & _ & _ & nonneg & budget & _)].
  change (d_alloc_n d+4<2^31) in budget.
  destruct grant1 as (_ & _ & _ & _ & inblock & _ & _ & _ & _ & eq1 & _).
  destruct grant2 as (_ & _ & _ & _ & outblock & _ & _ & _ & _ & eq2 & _).
  assert (first_tick:d_alloc_n d1=d_alloc_n d+1).
  { rewrite eq1;cbn [d_alloc_n sd_alloc_n]. apply ZliftBremsS.m32_small;lia. }
  assert (clock:d_alloc_n d2=d_alloc_n d+2).
  { rewrite eq2;cbn [d_alloc_n sd_alloc_n]. rewrite first_tick,ZliftBremsS.m32_small by lia;lia. }
  pose proof (proj1 (proj1 original)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    (self & mapped & begin & extent) & _).
  assert (known:forall a,p<=a<p+248 -> exists b,In b (lb++lib) /\ ab3_addr b<=a<ab3_addr b+ab3_size b).
  { intros a inside;exists self;split;[apply in_or_app;right;eapply bmapA_In;exact mapped|lia]. }
  destruct (GzipInitialCompressedAU.refresh resv D GzReadP.GZLOOK_TICKS_S GzReadP.GZAVAIL_TICKS_S L R Rf m mf st sf d done lb lib libf fk
      ra sp tp fc fc' lo B _ pre pinned result known ltac:(rewrite schedule,eq2,eq1;reflexivity) ltac:(rewrite cfg,eq2,eq1;reflexivity)
      ltac:(unfold GzReadP.GZLOOK_TICKS_S,GzReadP.GZAVAIL_TICKS_S;lia) positive) as (ready & locale).
  split;[exact ready|]. split;[exact locale|].
  eapply (LazyCallRegion.spatial_frame img GzipGetsNativeFetchAU.destination resource
    (fun ms=>F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m sf done (ms_mem ms) libf fc' B Rf) first ghost local) with (ms':=last).
  - intros ms effect a inside. apply (GzipReadRetryInputAU.scratch_kept D L R m (ModelA.psa_m st) d lb lib fk p g sp tp lo sf done (ms_mem ms) libf fc' B Rf heap original thread);
      [eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact effect|intros x window;now left]|left;exact inside].
  - exact result.
  - exact held.
Qed.
