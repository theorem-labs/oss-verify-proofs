(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzRepsCAU GzCallAU GzCallInstSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU.
Local Notation wz:=(Z_to_bv 64). Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Lemma output_live g bo oo msg : NoDup (gz_blks g) -> gz_out g=Some (bo,oo) -> gz_msg_freed g=Some msg -> msg<>bo.
Proof.
  intros unique out released ->. apply NoDup_ListNoDup in unique;unfold gz_blks in unique;unfold gz_msg_freed in released.
  destruct (gz_msg g) as [|b txt] eqn:message;[discriminate|]. destruct (gz_err g=?_) eqn:mem_err;[discriminate|].
  injection released as <-. rewrite out in unique. destruct (gz_in g) as [[id values]|];cbn [app] in unique.
  all:repeat rewrite List.NoDup_cons_iff in unique;cbn [In] in unique;tauto.
Qed.
Section Keep.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Theorem output D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fcx Rx :
  let table:=bmapA (DState.d_blocks d) lib in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> rep m table p g -> gz_in_heapA table g lib ->
  F.post D sp tp L R lb lib fk (GzOpenSAU.gz_error_xA table p g) lo m sx dx mx libx fcx B Rx ->
  (forall a,p+160<=a<p+172 -> mx (wa a)=m (wa a)) /\
  (forall bo oo block,gz_out g=Some (bo,oo) -> table bo=Some block ->
     forall a,ab3_addr block<=a<ab3_addr block+ab3_size block -> mx (wa a)=m (wa a)).
Proof.
  intros table [(heap & _) (thread & _)] rep0 (unique & members & ids) [(_ & _ & _ & _ & _ & _ & window & _) _].
  destruct rep0 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & selfhit & base & room) &
     _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  set (blocks:=GzCallAU.gz_blocksA lb lib fk). set (changes:=GzOpenSAU.gz_error_xA table p g).
  assert (listed:forall id k,table id=Some k -> In (GzCallAU.to_ablockS k) blocks).
  { intros id k hit;unfold blocks;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (steady:forall id k a,table id=Some k -> ab3_addr k<=a<ab3_addr k+ab3_size k -> ~changes a -> mx (wa a)=m (wa a)).
  { intros id k a hit inside away. pose proof (listed _ _ hit) as present.
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap present) as (lower & _ & upper).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap present) as image.
    change (ab3_addr k+ab3_size k<=ATOP) in upper;change (0<=ab3_addr k) in lower;change (AddrAUS.img_hi<=ab3_addr k) in image.
    pose proof (@ATOP_hi rc).
    assert (disjoint:~(changes a \/ GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a)).
    { intros [touch|changed];[exact (away touch)|]. subst tp.
      pose proof (C.gzc_xsys_imgA a changed) as limits;change (0<=a<AddrAUS.img_hi) in limits;lia. }
    exact (proj1 (C.gzc_apres_clientA AI blocks _ _ m mx a window ltac:(lia)
       (C.gzc_aclient_heapA AI blocks _ a k present inside) disjoint)). }
  split.
  - intros a band;apply (steady _ self a selfhit);[rewrite base;lia|]. intros [cell|[cell|(b & freed & k0 & obj & [<-|[]] & hit & range)]];try lia.
    destruct (PublicWriteFrameAU.w0_freed_inA _ _ freed unique) as [member nonself]. destruct member as [same|owned];[congruence|].
    pose proof (apart _ obj owned hit);lia.
  - intros bo oo k out hit a band;apply (steady bo k a hit band).
    pose proof (GzStateP.in_owned_out g bo oo out) as owned. pose proof (apart _ k owned hit) as separate.
    intros [cell|[cell|(b & freed & k0 & obj & [<-|[]] & mapped & overlap)]];try lia.
    pose proof (C.gzc_aheap_blk_eqA AI _ _ _ _ _ k obj a heap (listed _ _ hit) (listed _ _ mapped) band overlap) as same.
    subst obj. destruct (PublicWriteFrameAU.w0_freed_inA _ _ freed unique) as [live _].
    apply (output_live _ _ _ _ unique out freed). eapply ids;[exact live|right;exact owned|exact mapped|exact hit|reflexivity].
Qed.
End Keep.
