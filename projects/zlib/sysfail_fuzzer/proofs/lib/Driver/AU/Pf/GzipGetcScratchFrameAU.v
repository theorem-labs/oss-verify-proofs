(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzFkwrInstSAU stage_siteSA_io_proof GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU GzipReadBufferEditAU GzipReadBufferLoopFrameAU
  GzipGetcBufferedFrameAU GzipUngetcBufferPostAU GzPrintfFkAU CharNativePostAU CharNativeMemoryAU.
Import ListNotations. Local Open Scope Z_scope.

Local Notation fake f := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) f 64).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation footprint d lib p g fb := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf (fb+32) 1 a).

Lemma copied {rc:runConstT} resv D T L R m final st d lb lib fk ra sp tp fc lo B p g fb :
  let top:=bv_unsigned sp in let dest:=fb+32 in
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  In (fake fb) (blocks lb lib fk) -> handle m d lib p g ->
  munch [(dest,dest+1);(top-4368,top);(p,p+248)] m final -> wmono psegsAUS m final ->
  mem_inv psegsAUS final -> stk psegsAUS final lo top ->
  GzipGetcIdleAU.native_post D sp tp L R lb lib fk (footprint d lib p g fb) lo m st d final lib fc B R.
Proof.
  intros top dest depth pre listed hand changes wm valid stack.
  pose proof pre as [(heap & _ & _ & _ & cap & _ & _ & _ & floor & mi & _) (_ & _ & _ & _ & bound & _)].
  change (ATOP+4096<=lo) in floor.
  pose proof heap as native. rewrite AInstanceFSAU.AI_SA_E in native. destruct native as (_ & _ & _ & live).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_lb L _ m 0 fb 64 live listed) as (_ & _ & _ & _ & lower & upper & _).
  set (mid:=GzipReadBufferEditAU.copied_at dest 1 m final).
  destruct (GzipReadBufferEditAU.split_writes_at dest 1 m final _ changes wm) as (stored & rest & first_wm & last_wm).
  fold mid in stored,rest,first_wm,last_wm.
  assert (valid_mid:mem_inv psegsAUS mid) by (apply stage_siteSA_io_proof.split_mem_invA;assumption).
  assert (inside:GzPrintfFkAU.gz_fkl_okA (blocks lb lib fk) lo top [(dest,dest+1)]).
  { constructor;[right;exists 0,fb,64;split;[exact listed|left;unfold dest;cbn;lia]|constructor]. }
  pose proof (GzFkwrInstSAU.gzv_aheap_fkwr_SA L R _ _ m mid lo top _ heap floor ltac:(unfold top;lia) stored first_wm inside) as heap_mid.
  assert (zone:munch (CharNativeMemoryAU.completed (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) lo top) m mid).
  { eapply munch_weaken;[|exact stored]. intros a outside_all.
    unfold CharNativeMemoryAU.completed in outside_all;cbn [outside fst snd] in *;unfold dest;intuition lia. }
  pose proof (CharNativePostAU.keep_pre resv D T L R m mid st d lb lib fk ra sp tp fc lo B pre heap_mid valid_mid first_wm zone) as pre_mid.
  destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (k & member & addr & size).
  assert (known:In (GzCallAU.to_ablockS k) (blocks lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth pre hand)
    as (_ & _ & _ & room & _).
  assert (second:GzipGetcIdleAU.native_post D sp tp L R lb lib fk (footprint d lib p g fb) lo mid st d final lib fc B R).
  { eapply (GzipUngetcBufferPostAU.call_post resv D L R mid final st d lb lib fk ra sp tp fc lo B T)
      with (W:=[(top-4368,top);(p,p+248)]);try eassumption.
    - constructor;[left;cbn;lia|]. constructor;[right;exists k;split;[exact known|cbn;lia]|constructor].
    - constructor;[left;cbn;lia|]. constructor;[right;cbn;intros a at_handle;left;now left|constructor]. }
  destruct second as [(fp & final_mi & free & aux & hp & map & preserved & suffix) ext].
  split;[|exact ext]. do 6 (split;[assumption|]). split;[|exact suffix].
  intros a range client outside_. destruct (preserved a range client outside_) as [same allowed].
  split;[rewrite same;apply stored;rewrite wa_unsigned by lia;cbn [outside];split;[|exact I]|exact (wm (wa a))].
  intro hit. apply outside_. left;right;exact hit.
Qed.
