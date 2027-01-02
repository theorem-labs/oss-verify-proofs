(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU LookBufferFlowAU GzipLookInitCellsAU GzipLookInitBuffersAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Flow:=LookBufferFlowAU. Module Bank:=GzipLookInitBuffersAU.
Module Cells:=GzipLookInitCellsAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation sys:=(GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).
Local Notation blocks:=GzCallAU.gz_blocksA.
Definition stores p:=[(p+40,p+44);(p+56,p+64);(p+136,p+148);(p+200,p+224)].
Definition writes p a:=p+40<=a<p+44 \/ p+48<=a<p+64 \/ p+136<=a<p+248.
Local Notation mem:=(word->option byte).
Lemma prepared {rc:runConstT} m2 m3 p g i o sp gp tp v fr fc state :
  ATOP<=bv_unsigned sp-Bank.frame_size-2224 -> Flow.destination true p g i o sp gp tp v fr fc m2 state m3 ->
  LazyCallRegion.agrees image (fun a=>0<=a<ATOP /\ outside (stores p) a) m2 m3.
Proof.
  intros floor (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & changed & mono & _).
  pose proof (@ATOP_hi rc). eapply LazyCallRegion.munch_agrees;[|exact changed|exact mono].
  intros a [inside safe];unfold Bank.frame_size in floor;unfold stores in safe;cbn [outside] in *;intuition lia.
Qed.

Lemma effect {rc:runConstT} D sp tp L R lb lib fk X lo m st d mx libx fc B Rx area :
  F.post D sp tp L R lb lib fk X lo m st d mx libx fc B Rx ->
  (forall a,area a -> 0<=a<2^64 /\ C.gzc_aclientA AI (blocks lb lib fk) (bv_unsigned sp) a /\ ~X a /\ ~sys tp a) ->
  LazyCallRegion.agrees image area m mx.
Proof.
  intros [(_ & _ & _ & _ & _ & _ & frame & _) _] apart a inside.
  destruct (apart _ inside) as (valid & client & kept & library);apply frame;[exact valid|exact client|tauto].
Qed.

Lemma trans area (m0 m1 m2:mem) : LazyCallRegion.agrees image area m0 m1 -> LazyCallRegion.agrees image area m1 m2 ->
  LazyCallRegion.agrees image area m0 m2.
Proof. intros first last a in_region;destruct (first _ in_region) as [e1 w1];destruct (last _ in_region) as [e2 w2];split;[congruence|auto]. Qed.

Theorem through {rc:runConstT} D parent child tp L R R1 R2 lb lib lib1 lib2 fk lo B m m1 mx m2 m3 mf
    st1 st2 stf d1 d2 df f1 f2 ff fresh Rf p g i o gp kept fr fc saved_start area :
  let q:=bv_unsigned parent-Bank.frame_size in child=wz q -> ATOP<=q-2224 ->
  F.post D parent tp L R lb lib fk (fun _=>False) lo m st1 d1 m1 lib1 f1 B R1 ->
  munch [(p+48,p+56)] m1 mx -> wmono image m1 mx ->
  F.post OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK child tp L R1 lb lib1 fk (fun _=>False) lo mx st2 d2 m2 lib2 f2 B R2 ->
  Flow.destination true p g i o parent gp tp kept fr fc m2 saved_start m3 ->
  F.post (D-Bank.frame_size) child tp L R2 lb lib2 fk (fun a=>p+148<=a<p+248) lo m3 stf df mf fresh ff B Rf ->
  (forall a,area a -> 0<=a<ATOP /\ ~writes p a /\ ~sys tp a /\
    C.gzc_aclientA AI (blocks lb lib fk) (bv_unsigned parent) a /\ C.gzc_aclientA AI (blocks lb lib1 fk) (bv_unsigned child) a /\
    C.gzc_aclientA AI (blocks lb lib2 fk) (bv_unsigned child) a) ->
  LazyCallRegion.agrees image area m mf.
Proof.
  intros q eq floor first store mono second dest init safe. pose proof (@ATOP_hi rc).
  eapply trans;[eapply effect;[exact first|intros a include;specialize (safe _ include);intuition lia]|].
  eapply trans;[eapply LazyCallRegion.munch_agrees;[|exact store|exact mono]|].
  { intros a include;specialize (safe _ include);unfold writes in safe;cbn [outside];intuition lia. }
  eapply trans;[eapply effect;[exact second|intros a include;specialize (safe _ include);intuition lia]|].
  eapply trans.
  - intros a include;eapply (prepared m2 m3 p g i o parent gp tp kept fr fc saved_start floor dest).
    specialize (safe _ include);unfold writes in safe;unfold stores;cbn [outside];intuition lia.
  - eapply effect;[exact init|]. intros a include;specialize (safe _ include);unfold writes in safe;intuition lia.
Qed.

Theorem handle {rc:runConstT} resv D T L R R1 R2 Rf st st1 st2 stf d d1 d2 df lb lib lib1 lib2 final fk lo B
  ra sp tp gp v fr fc f1 f2 ff m m1 mx m2 m3 mf state p g i o self :
  let q:=bv_unsigned sp-Bank.frame_size in let child:=wz q in let old:=bmapA (DState.d_blocks d) lib in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> ATOP<=q-2224 ->
  In self lib -> ab3_addr self=p -> 248<=ab3_size self ->
  (forall k,In k lib -> In k lib1 /\ In k lib2) -> GzStateBlkA.gz_apartA old g p ->
  F.post D sp tp L R lb lib fk (fun _=>False) lo m st1 d1 m1 lib1 f1 B R1 ->
  munch [(p+48,p+56)] m1 mx -> wmono image m1 mx ->
  F.post OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK child tp L R1 lb lib1 fk (fun _=>False) lo mx st2 d2 m2 lib2 f2 B R2 ->
  rw_cells image m2 (p+48) [C8 (wz i)] -> Flow.destination true p g i o sp gp tp v fr fc m2 state m3 ->
  F.post (D-Bank.frame_size) child tp L R2 lb lib2 fk (fun a=>p+148<=a<p+248) lo m3 stf df mf final ff B Rf ->
  DrvAgree.magree image (Cells.kept p) m mf /\
  (forall id obj,In id (GzStateBlkA.gz_ownedA g) -> old id=Some obj ->
     DrvAgree.magree image (fun a=>ab3_addr obj<=a<ab3_addr obj+ab3_size obj) m mf) /\
  rw_cells image mf (p+40) [C4 (wz (gz_want g))] /\ rw_cells image mf (p+48) [C8 (wz i)] /\
  rw_cells image mf (p+56) [C8 (wz o)] /\ rw_cells image mf (p+136) [C8 (wz 0)] /\ rw_cells image mf (p+144) [C4 (wz 0)].
Proof.
  intros q child old [(hp & _) (thread & _)] floor live start capacity grows apart first store mono second input dispatch init.
  assert (listed:forall k ls,In k ls -> In (GzCallAU.to_ablockS k) (blocks lb ls fk))
    by (intros k ls member;apply in_or_app;left;apply in_map,in_or_app;now right).
  assert (client:forall k ls a sp',In k ls -> ab3_addr k<=a<ab3_addr k+ab3_size k -> C.gzc_aclientA AI (blocks lb ls fk) sp' a)
    by (intros;eapply (C.gzc_aclient_heapA AI);[eapply listed;eassumption|assumption]).
  assert (safe:forall k a,In k lib -> ab3_addr k<=a<ab3_addr k+ab3_size k ->
     0<=a<ATOP /\ ~sys tp a /\ C.gzc_aclientA AI (blocks lb lib fk) (bv_unsigned sp) a /\
     C.gzc_aclientA AI (blocks lb lib1 fk) (bv_unsigned child) a /\ C.gzc_aclientA AI (blocks lb lib2 fk) (bv_unsigned child) a).
  { intros k a inside span. pose proof (listed k lib inside) as physical. destruct (grows k inside) as [next last].
    destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp physical) as (low & size & upper).
    split;[change (0<=ab3_addr k) in low;change (ab3_addr k+ab3_size k<=ATOP) in upper;lia|].
    split;[rewrite thread;eapply C.gzc_aheap_off_xsysA;[exact hp|exact physical|exact span]|].
    exact (conj (client _ _ _ _ inside span) (conj (client _ _ _ _ next span) (client _ _ _ _ last span))). }
  assert (agree:forall (area:Z->Prop),(forall a,area a -> exists k,In k lib /\ ab3_addr k<=a<ab3_addr k+ab3_size k /\ ~writes p a) ->
    LazyCallRegion.agrees image area m mf).
  { intros area permitted;eapply (through D sp child tp L R R1 R2 lb lib lib1 lib2 fk lo B m m1 mx m2 m3 mf
       st1 st2 stf d1 d2 df f1 f2 ff final Rf p g i o gp v fr fc state area);first [reflexivity|assumption|idtac].
    intros a hit;destruct (permitted _ hit) as (k & present & window & untouched).
    pose proof (safe _ _ present window);tauto. }
  split.
  - intros a bound hit. eapply (agree (Cells.kept p));[|exact hit]. intros x okay;exists self;split;[exact live|];unfold Cells.kept in okay;unfold writes;lia.
  - split.
    + intros id obj own found a bound hit. eapply (agree (fun x=>ab3_addr obj<=x<ab3_addr obj+ab3_size obj));[|exact hit].
      intros x inside;exists obj;split;[eapply bmapA_In;exact found|]. pose proof (apart _ _ own found);unfold writes;lia.
    + pose proof (@ATOP_hi rc).
      pose proof (prepared m2 m3 p g i o sp gp tp v fr fc state floor dispatch) as setup.
      destruct dispatch as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & opos & size & count & next & _).
      assert (prefix:DrvAgree.magree image (fun a=>p<=a<p+148) m3 mf).
      { intros a bound in_prefix. pose proof (safe self a live ltac:(lia)) as (_ & no & _ & _ & owns).
        pose proof init as [(_ & _ & _ & _ & _ & _ & frame & _) _].
        apply frame;[exact bound|exact owns|]. intros [changed|library];[cbv beta in changed,in_prefix;lia|contradiction]. }
      assert (ip:rw_cells image m3 (p+48) [C8 (wz i)]).
      { eapply (DrvAgree.rw_cells_magree image (fun a=>p+48<=a<p+56));[|exact input|].
        - intros a bound in_ ;apply setup. destruct (safe self a live ltac:(cbn [cells_size csize] in in_;lia)) as [num _].
          split;[exact num|unfold stores;cbn [outside];cbn [cells_size csize] in in_;intuition lia].
        - intros a range;cbn [cells_size csize] in range;lia. }
      assert (move:forall x cs,p<=x -> x+Z.of_nat (cells_size cs)<=p+148 -> rw_cells image m3 x cs -> rw_cells image mf x cs).
      { intros x cs low high data;eapply DrvAgree.rw_cells_magree;[exact prefix|exact data|intros a within;cbv beta;lia]. }
      split;[apply move;[lia|cbn;lia|exact size]|]. split;[apply move;[lia|cbn;lia|exact ip]|].
      split;[apply move;[lia|cbn;lia|exact opos]|]. split;[apply move;[lia|cbn;lia|exact next]|apply move;[lia|cbn;lia|exact count]].
Qed.
