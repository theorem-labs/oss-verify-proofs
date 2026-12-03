(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzStateA GzWriteSA GzRepsCA GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzHeapWriteA GzipReadBufferPostA GzipReadFileStartFrameA
  GzipReadRetryReportA GzipRuntimePinA GzipGetcBufferedFrameA GzipReadFileReportedReturnA GzipReadFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module F := GzipReadFrameA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation io := AddrAS.d_sc_io.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation X d lib p g n := (fun a=>gzfpA (lm d lib) p g a \/ GzReadP.in_buf io n a).
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Section Frame.
Context {rc:runConstT}.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g :
  4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  AddrAS.img_hi<=p /\ p+248<=ATOP /\ ATOP<=lo /\ lo<=bv_unsigned sp-4368 /\
  (forall id k,In id (gz_ownedA g) -> lm d lib id=Some k ->
     0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
Proof.
  intros depth entry hand.
  pose proof entry as [(heap & _ & _ & _ & _ & sc & _ & _ & floor & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sc) as (_ & _ & room). change (ATOP+4096<=lo) in floor.
  assert (block:forall k,In k lib -> AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros k live. assert (member:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;now right).
    pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap member) as (above & _).
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (_ & size & upper).
    exact (conj above (conj size upper)). }
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (obj & member & address & size).
  pose proof (block _ member) as (above & nonneg & bound).
  do 4 (split;[lia|]). intros id k owned hit.
  pose proof (GzStateA.gz_in_heapA_blk (lm d lib) g lib id k (proj2 hand) (or_intror owned) hit) as present.
  specialize (block _ present). assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity). lia.
Qed.

Lemma caller resv D T L R m final st d lb lib fk ra sp tp fc lo B p g n :
  4368<=D -> 0<=n<=32768 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> munch [(io,io+n);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+248)] m final ->
  wmono psegsAS m final -> mem_inv psegsAS final -> stk psegsAS final lo (bv_unsigned sp) ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st d final lib fc B R.
Proof.
  intros depth width entry hand changes wm valid stack.
  pose proof entry as [(hp & map & ids & aux & cap & sys & errno & sched & floor & mi & runtime & glob & shz & wr & fp & ef)
    (thread & _ & _ & frm & B47 & _ & _ & _ & _ & _ & all_ids & _)]. subst tp.
  eapply (GzipReadBufferPostA.for_handle D L R m final st d lb lib fk sp fc lo B p g n 4368);try solve [assumption|lia].
  - unfold GzHeapWriteA.call_pre. repeat first [assumption|exact (proj1 runtime)|split].
  - destruct runtime as [_ [_ [pointer _]]];exact pointer.
Qed.

Lemma reenter resv D T L R m final st d lb lib fk ra sp tp fc lo B p g n :
  0<D -> 0<=n<=32768 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  handle m d lib p g -> post D sp tp L R lb lib fk (X d lib p g n) lo m st d final lib fc B R ->
  pre resv D T L R final st d lb lib fk ra sp tp fc lo B /\ pin final tp.
Proof.
  intros depth width entry pinned hand after.
  pose proof entry as [_ (thread & _ & even & _ & _ & _ & _ & _ & budget & _)]. subst tp.
  eapply (GzipReadRetryReportA.next_budget resv D T T L R R m final st st d d lb lib lib fk ra sp fc fc lo B p g n ra);
    first [assumption|reflexivity|lia].
Qed.

Lemma whole_stack p m R top lo saved :
  cells_size saved=272%nat -> F.grd_st_preA p m R top lo saved ->
  mem_inv psegsAS m /\ stk psegsAS m lo top.
Proof.
  intros size (_ & (frame & short & valid & geo & _) & _).
  split;[exact valid|]. pose proof geo as (room & _).
  pose proof (stk_release psegsAS m lo (top + -272) _ short frame ltac:(lia)) as stack.
  rewrite size in stack. change (stk psegsAS m lo (top + -272 + 272)) in stack.
  replace (top + -272 + 272) with top in stack by ring. exact stack.
Qed.

Lemma pack D L R m final st d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc out h :
  post D sp tp L R lb lib fk (X d lib p g n) lo m st d final lib fc B R ->
  handle final d lib p h -> gz_mode h=GZ_READ -> GzReadSA.buf_bytesA io out final ->
  (exists junk,rw_cells psegsAS final io [CB (Z.to_nat n) junk]) -> Z.of_nat (length out)<=n ->
  GzipReadFileReportedReturnA.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 out h d st R
    (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (Z.of_nat (length out))) y1 y2 y3 y4 y5 y6 y7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None final (seg_rom psegsAS)).
Proof.
  intros after hand mode bytes window width.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc,final,lib. split;[reflexivity|].
  split;[exact after|]. split;[intros id e k _ _ hit;eapply bmapA_In;exact hit|].
  split;[exact (proj2 hand)|]. split;[intros id e hit;now left|].
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  split;[exact (conj (conj (proj1 (proj1 hand)) rh) (conj wq (conj ui copy)))|].
  split;[exact bytes|]. split;[intros id _ _;reflexivity|now split].
Qed.
End Frame.
