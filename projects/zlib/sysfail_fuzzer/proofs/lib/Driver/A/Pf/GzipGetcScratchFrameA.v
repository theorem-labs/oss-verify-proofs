(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzFkwrInstSA stage_siteSA_io_proof GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtSkipBufferFrameA GzipReadBufferEditA GzipReadBufferLoopFrameA
  GzipGetcBufferedFrameA GzipUngetcCallA GzPrintfFkA CharNativePostA CharNativeMemoryA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadAtSkipBufferFrameA.
Local Notation fake f := (ABase.mkABlock (ABase.ABFake 0) f 64).
Local Notation blocks := GzCallA.gz_blocksA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation footprint d lib p g fb := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf (fb+32) 1 a).

Lemma copied {rc:runConstT} resv D T L R m final st d lb lib fk ra sp tp fc lo B p g fb :
  let top:=bv_unsigned sp in let dest:=fb+32 in
  4368<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  In (fake fb) (blocks lb lib fk) -> handle m d lib p g ->
  munch [(dest,dest+1);(top-4368,top);(p,p+248)] m final -> wmono psegsAS m final ->
  mem_inv psegsAS final -> stk psegsAS final lo top ->
  F.post D sp tp L R lb lib fk (footprint d lib p g fb) lo m st d final lib fc B R.
Proof.
  intros top dest depth pre listed hand changes wm valid stack.
  pose proof pre as [(heap & _ & _ & _ & cap & _ & _ & _ & floor & mi & _) (_ & _ & _ & _ & bound & _)].
  change (ATOP+4096<=lo) in floor.
  pose proof heap as native. rewrite AInstanceFSA.AI_SA_E in native. destruct native as (_ & _ & _ & live).
  destruct (AFake_iface.afake_lb L _ m 0 fb 64 live listed) as (_ & _ & _ & _ & lower & upper & _).
  set (mid:=GzipReadBufferEditA.copied_at dest 1 m final).
  destruct (GzipReadBufferEditA.split_writes_at dest 1 m final _ changes wm) as (stored & rest & first_wm & last_wm).
  fold mid in stored,rest,first_wm,last_wm.
  assert (valid_mid:mem_inv psegsAS mid) by (apply stage_siteSA_io_proof.split_mem_invA;assumption).
  assert (inside:GzPrintfFkA.gz_fkl_okA (blocks lb lib fk) lo top [(dest,dest+1)]).
  { constructor;[right;exists 0,fb,64;split;[exact listed|left;unfold dest;cbn;lia]|constructor]. }
  pose proof (GzFkwrInstSA.gzv_aheap_fkwr_SA L R _ _ m mid lo top _ heap floor ltac:(unfold top;lia) stored first_wm inside) as heap_mid.
  assert (zone:munch (CharNativeMemoryA.completed (ABase.al_fake L) lo top) m mid).
  { eapply munch_weaken;[|exact stored]. intros a outside_all.
    unfold CharNativeMemoryA.completed in outside_all;cbn [outside fst snd] in *;unfold dest;intuition lia. }
  pose proof (CharNativePostA.keep_pre resv D T L R m mid st d lb lib fk ra sp tp fc lo B pre heap_mid valid_mid first_wm zone) as pre_mid.
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (k & member & addr & size).
  assert (known:In (GzCallA.to_ablockS k) (blocks lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (GzipReadBufferLoopFrameA.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth pre hand)
    as (_ & _ & _ & room & _).
  assert (second:F.post D sp tp L R lb lib fk (footprint d lib p g fb) lo mid st d final lib fc B R).
  { eapply (GzipUngetcCallA.call_post resv D L R mid final st d lb lib fk ra sp tp fc lo B T)
      with (W:=[(top-4368,top);(p,p+248)]);try eassumption.
    - constructor;[left;cbn;lia|]. constructor;[right;exists k;split;[exact known|cbn;lia]|constructor].
    - constructor;[left;cbn;lia|]. constructor;[right;cbn;intros a at_handle;left;now left|constructor]. }
  destruct second as [(fp & final_mi & free & aux & hp & map & preserved & suffix) ext].
  split;[|exact ext]. do 6 (split;[assumption|]). split;[|exact suffix].
  intros a range client outside_. destruct (preserved a range client outside_) as [same allowed].
  split;[rewrite same;apply stored;rewrite wa_unsigned by lia;cbn [outside];split;[|exact I]|exact (wm (wa a))].
  intro hit. apply outside_. left;right;exact hit.
Qed.
