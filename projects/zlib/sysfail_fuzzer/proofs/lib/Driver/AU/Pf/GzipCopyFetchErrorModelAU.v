(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadFacts GzErrorS StrError SysState ZHooksS
   GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzDpostSeqAU
   GzOpenSAU GzLeafStateAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCopyFiledAU GzipCopyOwnedAU GzipReadFileLiftAU GzipGetcRefillModelAU
   GzipAvailFrameAU GzipLookResetRestartAU PublicWriteFrameAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Copy:=GzipReadSmallCopyModel.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation window d lib p g:=(fun a=>gzfpA (table d lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation stored g bo oo bytes er:=(Copy.stored bo oo bytes (GzipReadSmallCopyError.flagged g er)).
Local Notation reported g er alloc:=(gz_error_m g (-1) (Some (StrError.strerror_m er)) alloc).
Lemma filed g bo oo bytes er : GzipCopyFiledAU.filed g bo oo bytes (if er=?11 then 1 else 0) (gz_eof g)=stored g bo oo bytes er.
Proof.
  unfold GzipCopyFiledAU.filed,Copy.stored,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged.
  change SysState.EAGAIN with 11;destruct (er=?11);destruct g;reflexivity.
Qed.
Lemma handle_after m d lib p g mx dx libx er alloc h :
  handle m d lib p g -> gz_mode g=GZ_READ -> h=reported g er alloc ->
  rep mx (table dx libx) p h -> gz_in_heapA (table dx libx) h libx -> handle mx dx libx p h.
Proof.
  intros hand mode -> physical owned. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  split;[|exact owned]. split;[exact physical|]. split.
  - intros _. split;[apply GzReadFacts.rhinv_error_m;[exact rh|right;right;left;reflexivity]|].
    destruct alloc;exact (conj wq (conj ui (conj wb copy))).
  - intros write;destruct alloc;change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate.
Qed.
Lemma transport {rc:runConstT} {A:Type} resv R (before:ZHooksS.gzhooks ZHooksS.zgS->ZIface.SM ZHooksS.zgS A) d st Q ms
    g next err (value:gzst->A) :
  before (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=
    ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g (-1) (Some (StrError.strerror_m err)))
      (fun h=>ZIface.sret (value h)) (ZHooksS.gs0 (F.state d next err)) ->
  impl R (GzOpenSAU.gz_error_zA resv g (-1) (Some (StrError.strerror_m err)) (F.state d next err)) st
    (fun v=>Q (value (fst v),snd v)) ms -> impl R (lift resv before d) st Q ms.
Proof.
  intros equation native.
  set (report:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m err))).
  eapply GzipReadFileLiftAU.transport with (after:=fun hk=>ZIface.sbind (report hk) (fun h=>ZIface.sret (value h)))
     (sy:=next)(err:=err);[exact equation|].
  apply (GzipGetcRefillModelAU.map_result resv R _ _ value (fun h=>ZIface.sret (value h)));[reflexivity|exact native].
Qed.
Section Result.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma error_pre D L R m mf st d lb lib fk ra sp tp fc lo B p g sy er :
  0<D -> F.pre resv D GzReadPW2.GZFETCH_TICKS_W L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.post D sp tp L R lb lib fk (window d lib p g) lo m st (F.state d sy er) mf lib fc B R ->
  F.pre resv D GzOpenS.GZERROR_TICKS L R mf st (F.state d sy er) lb lib fk ra sp tp fc lo B.
Proof.
  intros depth entry held hand after.
  assert (short:F.pre resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk ra sp tp fc lo B).
  { destruct entry as [base (thread & align & even & frm & top & locale & sched & low & budget & rest)].
    change (DState.d_alloc_n d+9<2^31) in budget. split;[exact base|].
    do 8 (split;[assumption|]);split;[change (DState.d_alloc_n d+1<2^31);lia|exact rest]. }
  eapply (GzipLookResetRestartAU.after resv D GzOpenS.GZERROR_TICKS L R R m mf st st d (F.state d sy er) lb lib lib fk
      ra sp tp fc fc lo B p g);first [eassumption|exact (proj1 (proj1 hand))|reflexivity|idtac].
  eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact after|].
  intros x [hit|empty];[now left|unfold GzReadP.in_buf in empty;lia].
Qed.
Lemma compose D L R m mf st d lb lib fk sp tp fc lo B p g bo oo bytes sy er sx dx mx libx fcx Rx :
  let old:=F.state d sy er in let gf:=stored g bo oo bytes er in let changed:=GzOpenSAU.gz_error_xA (table old lib) p gf in
  gz_out g=Some (bo,oo) -> handle mf old lib p gf ->
  F.post D sp tp L R lb lib fk (window d lib p g) lo m st old mf lib fc B R ->
  F.post D sp tp L R lb lib fk changed lo mf sx dx mx libx fcx B Rx -> GzCallAU.gz_bkeepA old dx lib changed ->
  F.post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fcx B Rx /\
  GzCallAU.gz_bkeepA d dx lib (gzfpA (table d lib) p g).
Proof.
  intros old gf changed output hand first last blocks.
  pose proof (GzipCopyOwnedAU.stored_blocks g bo oo bytes er output) as names;fold gf in names.
  assert (self:gz_self gf=gz_self g) by
    (unfold gf,GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged;destruct (er=?SysState.EAGAIN);reflexivity).
  assert (touch:forall a,changed a -> gzfpA (table d lib) p g a).
  { intros a hit;pose proof (PublicWriteFrameAU.w0_errx_fpA (table old lib) p gf a (proj1 (proj2 hand)) hit) as within.
    unfold gzfpA in *;rewrite names,self in within;exact within. }
  split.
  - eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    + eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact last].
    + intros a [hit|change];[exact hit|left;apply touch;exact change].
  - intros id data found. destruct (blocks id data found) as [same|change];[now left|right].
    intros k member ptr a inside;apply touch;eapply change;eassumption.
Qed.
End Result.
