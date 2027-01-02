(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Module F:=GzipAvailFrameAU.
Lemma after {rc:runConstT} resv D T L R Rx m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> rep m (table d lib) p g ->
  F.post D sp tp L R lb lib fk (fun a=>gzfpA (table d lib) p g a \/ GzReadP.no_buf a) lo m sx dx mx libx fcx B Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n dx=DState.d_alloc_n d ->
  F.pre resv D T L Rx mx sx dx lb libx fk ra sp tp fcx lo B.
Proof.
  intros depth before pinned represented effect sched cfg alloc.
  destruct represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    (obj & self & addr & cap) & _).
  assert (listed:forall id k,table d lib id=Some k -> In k (lb++lib)) by
    (intros id k found;apply in_or_app;right;eapply bmapA_In;exact found).
  set (X:=fun a=>gzfpA (table d lib) p g a \/ GzReadP.no_buf a) in *.
  assert (known:forall a,X a -> exists k,In k (lb++lib) /\ ab3_addr k<=a<ab3_addr k+ab3_size k).
  { intros a [[within|(id & k & own & ne & found & range)]|void].
    - exists obj;split;[exact (listed _ _ self)|lia].
    - exists k;exact (conj (listed _ _ found) range).
    - contradiction. }
  exact (proj1 (GzipErrorDeniedAU.after_effect resv D T L R Rx m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B X
    before pinned effect (GzipErrorDeniedAU.heap_off_pin resv D T L R m st d lb lib fk ra sp tp fc lo B X before known) sched cfg alloc depth)).
Qed.
