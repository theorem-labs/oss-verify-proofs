(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzReadSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcByteBufferAU GzipGetcScratchFrameAU GzipGetcBufferedFrameAU
  GzipReadBufferLoopFrameAU GzipReadStaticAU GzipGetcCallerAU GzipGetcIdleAU GzipBulkReadComposeAU.
Import ListNotations. Local Open Scope Z_scope.
Module Byte:=GzipGetcByteBufferAU. Module C:=GzCallInstSAU. Module Comp:=GzipBulkReadComposeAU.
Module Fr:=GzipReadBufferLoopFrameAU. Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module A:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation fake fb:=(A.mkABlock (A.ABFake 0) fb 64).
Local Notation blocks:=GzCallAU.gz_blocksA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerAU.pre. Local Notation post:=GzipGetcIdleAU.native_post.
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation window d lib p g base n:=(fun a=>gzfpA (table d lib) p g a \/ GzReadP.in_buf base n a).
Definition placed {rc:runConstT} m fk B base n :=
  base=io \/ exists fb tail, base=fb+32 /\ n=1 /\ fk=fake fb::tail /\ 0<fb /\ fb mod 64=0 /\ A.ablk fb (fb+64) /\ ATOP<=B /\ Byte.marked m fb.
Section Destination.
Context {rc:runConstT} (resv:list (Z*Z)).

Lemma transport D T L R Rx m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g base n :
  placed m fk B base n -> 0<D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  post D sp tp L R lb lib fk (window d lib p g base n) lo m sx dx mx libx fcx B Rx ->
  placed mx fk B base n.
Proof.
  intros [here|(fb & tail & -> & -> & -> & live & align & geo & limit & mark)] deep parent held effect;[now left|right].
  exists fb,tail. do 7 (split;[solve [assumption|reflexivity]|]).
  exact (Byte.preserved resv D T L R Rx m mx st sx d dx lb lib libx tail ra sp tp fc fcx lo B p g fb deep parent held effect live align geo mark).
Qed.

Lemma geometry D T L R m st d lb lib fk ra sp tp fc lo B p g base n :
  placed m fk B base n -> 0<n<=32768 -> 4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  0<base /\ (base+n<=p \/ p+248<=base) /\ base+n<=bv_unsigned sp-4368 /\ Comp.disjoint lib (GzReadP.in_buf base n).
Proof.
  intros place size depth parent held.
  destruct (Fr.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent held) as (above & upper & floor & room & _).
  pose proof (proj1 (proj1 parent)) as heap.
  destruct place as [->|(fb & tail & -> & -> & -> & live & align & geo & limit & mark)].
  - assert (io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
    split;[apply Z.ltb_lt;reflexivity|]. split;[left;lia|]. split;[lia|]. eapply Comp.static;[exact heap|lia].
  - assert (active:In (fake fb) (blocks lb lib (fake fb::tail))) by (apply in_or_app;right;now left).
    destruct (GzipGetcBufferedFrameAU.block m d lib p g held) as (k & listed & address & extent).
    assert (mapped:In (GzCallAU.to_ablockS k) (blocks lb lib (fake fb::tail))) by (apply in_or_app;left;apply in_map,in_or_app;now right).
    pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap active mapped ltac:(destruct k as [[id a] s];discriminate)) as separated.
    change (fb+64<=ab3_addr k \/ ab3_addr k+ab3_size k<=fb) in separated. change (ab3_addr k=p) in address. change (248<=ab3_size k) in extent.
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap active) as (_ & _ & ceiling).
    change (fb+64<=ATOP) in ceiling.
    split;[lia|]. split;[lia|]. split;[lia|]. eapply Comp.fake;[exact heap|now left].
Qed.

Lemma arguments D T L R m st d lb lib fk ra sp tp fc lo B p g base n got k suffix :
  placed m fk B base n -> 0<=got -> 0<k<=n-got -> n<=32768 -> 4368<=D ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  rw_cells img m (base+got) [CB (Z.to_nat (n-got)) suffix] ->
  GzReadSAU.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p g (base+got) k m (table d lib) tp /\
  (forall x,base+got<=x<base+got+k -> x<bv_unsigned sp-D \/ bv_unsigned sp<=x) /\ rng R (base+got) k /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (base+got) k /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng R (base+got) k.
Proof.
  intros place nonnegative width size depth parent held tail.
  destruct place as [->|(fb & rest & -> & -> & -> & live & align & geo & limit & mark)].
  - pose proof (GzipReadStaticAU.arguments_at resv D T L R m st d lb lib fk ra sp tp fc lo B p g got (Z.to_nat k) (Z.to_nat (n-got)) suffix) as use.
    cbv zeta in use;rewrite Z2Nat.id in use by lia. apply use;first [assumption|lia].
  - replace k with 1 in * by lia. replace got with 0 in * by lia. rewrite Z.add_0_r.
    pose proof parent as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in floor.
    exact (Byte.ready resv D T L R m st d lb lib rest ra sp tp fc lo B p g fb parent held live align geo mark ltac:(lia) limit).
Qed.

Lemma caller D T L R m mf st d lb lib fk ra sp tp fc lo B p g base n :
  placed m fk B base n -> 0<n<=32768 -> 4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  munch [(base,base+n);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+248)] m mf -> wmono img m mf ->
  mem_inv img mf -> stk img mf lo (bv_unsigned sp) ->
  post D sp tp L R lb lib fk (window d lib p g base n) lo m st d mf lib fc B R.
Proof.
  intros [->|(fb & rest & -> & -> & -> & _)] width depth parent held writes mono valid stack.
  - exact (Fr.caller resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g n depth ltac:(lia) parent held writes mono valid stack).
  - exact (GzipGetcScratchFrameAU.copied resv D T L R m mf st d lb lib (fake fb::rest) ra sp tp fc lo B p g fb depth parent
      ltac:(apply in_or_app;right;now left) held writes mono valid stack).
Qed.
End Destination.
