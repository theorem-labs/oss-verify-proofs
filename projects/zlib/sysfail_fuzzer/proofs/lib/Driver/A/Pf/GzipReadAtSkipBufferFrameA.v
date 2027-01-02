(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzOpenSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcBufferedFrameA GzHeapWriteA GzipReadAtSkipBufferWalkA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module Kit := DriverRuntimeKitA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation writes := GzipReadAtSkipBufferWalkA.writes.
Definition window (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lib p g n a :=
  gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a.
Section Frame.
Context {rc:runConstT}.
Definition pre resv := @GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv).
Definition post := @GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA.

Lemma recover resv D T L R m mid st d lb lib fk ra sp tp fc lo B p g n :
  let SP:=bv_unsigned sp in
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  lo<=SP-272 -> munch (writes SP p) m mid -> wmono psegsAS m mid -> mem_inv psegsAS mid -> stk psegsAS mid lo SP ->
  pre resv D T L R mid st d lb lib fk ra sp tp fc lo B /\
  post D sp tp L R lb lib fk (window d lib p g n) lo m st d mid lib fc B R.
Proof.
  intros SP entry hand room changed wm valid stack.
  destruct entry as [(heap & map & ids & aux & cap & sys & errno & sched & floor & mi & rt & glob & shz & wr & fp & ef)
    (thread & alg & even & frm & B47 & locale & x7 & x8 & ticks & cfg & all_ids & x12 & x13 & x14)].
  subst tp. fold SP in cap |- *.
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (k & member & addr & size).
  assert (known:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;exact member).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap known) as (above & _ & bound).
  change (AddrAS.img_hi<=ab3_addr k) in above. change (ab3_addr k=p) in addr.
  change (248<=ab3_size k) in size.
  assert (in_handle:forall a b, p<=a -> b<=p+248 -> exists obj, In (GzCallA.to_ablockS obj) (GzCallA.gz_blocksA lb lib fk) /\
    ab3_addr obj<=a /\ b<=ab3_addr obj+ab3_size obj).
  { intros a b lower upper;exists k;split;[exact known|lia]. }
  assert (ok:GzCallA.gz_wr_okA (GzCallA.gz_blocksA lb lib fk) lo SP (writes SP p)).
  { constructor;[left;cbn;lia|]. do 3 (constructor;[right;apply in_handle;cbn [fst snd];lia|]). constructor. }
  assert (client:Forall (fun iv:Z*Z => (lo<=fst iv /\ snd iv<=SP) \/ forall a,fst iv<=a<snd iv -> window d lib p g n a) (writes SP p)).
  { constructor;[left;cbn;lia|]. repeat (constructor;[right;cbn [fst snd];intros a inside;left;left;change (p<=a<p+248);lia|]). constructor. }
  assert (orig:GzHeapWriteA.call_pre D L R m st d lb lib fk sp (wz C.gzc_RATPA) lo B).
  { do 10 (split;[assumption|]). split;[exact (proj1 rt)|]. repeat first [assumption|split]. }
  pose proof (GzHeapWriteA.write_post D L R m mid st d lb lib fk sp fc lo B (window d lib p g n) (writes SP p)
    orig B47 frm all_ids changed wm ok client valid stack) as output.
  destruct output as [(pk & mi' & stk' & aux' & hp' & map' & same & sys' & err' & sched' & keys & rt' & glob' & shz' & wr') ext].
  assert (ptr:Kit.pointer mid).
  { destruct rt as [_ [_ [ptr _]]]. eapply rw_cells_transport;[exact ptr|exact changed|exact wm|].
    assert (AddrAS.d__ZN14__interception13real_strerrorE+8<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
    change (ATOP+4096<=lo) in floor. change (ab3_addr k+ab3_size k<=ATOP) in bound.
    unfold writes;cbn [disjoint_from cells_size csize];intuition lia. }
  pose proof (Kit.runtime _ _ _ _ _ ptr hp' rt') as runtime.
  split.
  - split.
    + do 5 (split;[assumption|]).
      split;[eapply C.gzc_sys_nextA;[exact sys|exact sys'|exact stack|exact valid|lia]|].
      split;[eapply C.gzc_errno_nextA;[exact errno|exact err'|lia]|].
      repeat first [exact runtime|assumption|split].
    + do 5 (split;[first [assumption|reflexivity]|]). split.
      * exact (C.gzc_locale_wrA AI L R _ _ m mid lo SP (writes SP p) locale heap floor ltac:(lia) changed wm ok).
      * repeat first [assumption|split].
  - split;[|exact ext]. repeat first [exact runtime|assumption|split].
Qed.

Lemma compose D L R m mid mf st d lb lib fk sp tp fc lo B X :
  post D sp tp L R lb lib fk X lo m st d mid lib fc B R ->
  post D sp tp L R lb lib fk X lo mid st d mf lib fc B R ->
  post D sp tp L R lb lib fk X lo m st d mf lib fc B R.
Proof.
  intros [(_ & _ & _ & _ & _ & _ & first & _) _]
    [(pk & valid & stack & aux & heap & map & second & rest) ext].
  split;[|exact ext]. do 6 (split;[assumption|]). split;[|exact rest].
  intros a range client outside_. destruct (first a range client outside_) as [e1 w1].
  destruct (second a range client outside_) as [e2 w2]. split;[congruence|intro marked;apply w2,w1,marked].
Qed.
End Frame.
