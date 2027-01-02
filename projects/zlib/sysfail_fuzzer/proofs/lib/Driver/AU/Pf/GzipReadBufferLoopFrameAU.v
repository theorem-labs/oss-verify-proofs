(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzStateAU GzWriteSAU GzRepsCAU GzReadSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapWriteAU GzipReadBufferPostAU GzipGetcCallerAU
  GzipReadRetryReportAU GzipRuntimePinAU GzipGetcBufferedFrameAU GzipReadFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module F := GzipReadFrameAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation io := AddrAUS.d_sc_io.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation X d lib p g n := (fun a=>gzfpA (lm d lib) p g a \/ GzReadP.in_buf io n a).
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Section Frame.
Context {rc:runConstT}.
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g :
  4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  AddrAUS.img_hi<=p /\ p+248<=ATOP /\ ATOP<=lo /\ lo<=bv_unsigned sp-4368 /\
  (forall id k,In id (gz_ownedA g) -> lm d lib id=Some k ->
     0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
Proof.
  intros depth entry hand.
  pose proof entry as [(heap & _ & _ & _ & _ & sc & _ & _ & floor & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sc) as (_ & _ & room). change (ATOP+4096<=lo) in floor.
  assert (block:forall k,In k lib -> AddrAUS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros k live. assert (member:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;now right).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap member) as (above & _).
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (_ & size & upper).
    exact (conj above (conj size upper)). }
  destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (obj & member & address & size).
  pose proof (block _ member) as (above & nonneg & bound).
  do 4 (split;[lia|]). intros id k owned hit.
  pose proof (GzStateAU.gz_in_heapA_blk (lm d lib) g lib id k (proj2 hand) (or_intror owned) hit) as present.
  specialize (block _ present). assert (0<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity). lia.
Qed.

Lemma caller resv D T L R m final st d lb lib fk ra sp tp fc lo B p g n :
  4368<=D -> 0<=n<=32768 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> munch [(io,io+n);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+248)] m final ->
  wmono psegsAUS m final -> mem_inv psegsAUS final -> stk psegsAUS final lo (bv_unsigned sp) ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st d final lib fc B R.
Proof.
  intros depth width entry hand changes wm valid stack.
  pose proof entry as [(hp & map & ids & aux & cap & sys & errno & sched & floor & mi & runtime & glob & shz & wr & fp & ef)
    (thread & _ & _ & frm & B47 & _ & _ & _ & _ & _ & all_ids & _)]. subst tp.
  eapply (GzipReadBufferPostAU.for_handle D L R m final st d lb lib fk sp fc lo B p g n 4368);try solve [assumption|lia].
  - unfold GzHeapWriteAU.call_pre. repeat first [assumption|split].
Qed.

Lemma reenter resv D T L R m final st d lb lib fk ra sp tp fc lo B p g n :
  0<D -> 0<=n<=32768 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  handle m d lib p g -> post D sp tp L R lb lib fk (X d lib p g n) lo m st d final lib fc B R ->
  pre resv D T L R final st d lb lib fk ra sp tp fc lo B /\ pin final tp.
Proof.
  intros depth width entry pinned hand after.
  pose proof entry as [_ (thread & _ & even & _ & _ & _ & _ & _ & budget & _)]. subst tp.
  eapply (GzipReadRetryReportAU.next_budget resv D T T L R R m final st st d d lb lib lib fk ra sp fc fc lo B p g n ra);
    first [assumption|reflexivity|lia].
Qed.

End Frame.
