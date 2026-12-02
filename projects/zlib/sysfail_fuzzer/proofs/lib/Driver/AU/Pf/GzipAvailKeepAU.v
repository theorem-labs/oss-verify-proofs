(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Tac Walk RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafRebuildAU AddrAUS GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailEffectAU GzipAvailCellsAU GzipPrintfOutputFieldsAU WriterDirectAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module X:=GzipAvailEffectAU. Module P:=GzipAvailPrepareAU.
Module K:=GzipAvailFinishAU. Module H:=GzipAvailCellsAU. Module O:=GzipPrintfOutputFieldsAU.
Local Notation wz:=(Z_to_bv 64). Local Notation ablock:=GzCallAU.to_ablockS.
Section Keep.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.

Theorem preserve D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi ii obj self :
  let table:=bmapA (DState.d_blocks d) lib in let top:=bv_unsigned sp in let base:=ab3_addr obj in let cap:=gz_size g in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> P.blocks table lib p g bi obj self ->
  gz_in_heapA table g (lb++lib) -> gz_apartA table g p ->
  gz_in g=Some (bi,ii) -> table bi=Some obj -> cap<=ab3_size obj ->
  munch (X.writes (top-D) top p base cap tp) m mf -> wmono psegsAUS m mf ->
  (forall a,p<=a<p+248 -> H.kept p a -> mf (wa a)=m (wa a)) /\
  (forall bo oo k,gz_out g=Some (bo,oo) -> table bo=Some k ->
       forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a)) /\
  GzLeafRebuildAU.gz_stw_keepA table p (gz_set_in None g) m mf.
Proof.
  intros table top base cap [(heap & _ & _ & _ & _ & sys & _ & _ & floor & _) (thread & _)]
    [memobj above ceiling selfhit memself paddr hsize plo phi sep owned] [unique [_ ids]] apart input mapped fit mu mono.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in floor.
  pose proof (@ATOP_hi rc) as max_heap. pose proof (@ATOP_lo rc) as min_heap. fold top in room.
  assert (fixed:0<AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
    errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  assert (listed:forall id k, table id=Some k -> In (ablock k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros id k hit;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (bounds:forall id k,table id=Some k -> AddrAUS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k hit;pose proof (listed _ _ hit) as member.
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap member) as low.
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap member) as (_ & sz & hi). exact (conj low (conj sz hi)). }
  assert (hold:forall a,AddrAUS.img_hi<=a<top-D -> a<2^64 -> H.kept p a -> ~(base<=a<base+cap) -> mf (wa a)=m (wa a)).
  { set (W:=X.writes (top-D) top p base cap tp).
    set (area:=fun a=>AddrAUS.img_hi<=a<top-D /\ a<2^64 /\ H.kept p a /\ ~(base<=a<base+cap)).
    assert (separated:forall a,area a -> 0<=a<2^64 /\ outside W a).
    { intros a (range & limit & valid & other);split;[lia|].
      unfold W,X.writes,K.stores,F.writes,TrampSysStmt.errno_ivl,H.kept in *;rewrite thread;cbn [outside app fst snd];intuition lia. }
    pose proof (LazyCallRegion.munch_agrees psegsAUS W area m mf separated mu mono) as unchanged.
    intros a range limit valid other;exact (proj1 (unchanged a (conj range (conj limit (conj valid other))))). }
  assert (state:forall a,p<=a<p+248 -> H.kept p a -> mf (wa a)=m (wa a)).
  { intros a range valid;apply hold;[lia|lia|exact valid|unfold base;lia]. }
  assert (shadow:forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a range. pose proof (C.gzc_aheap_off_shadowA AI _ _ _ _ _ self a heap (listed _ _ selfhit) range) as hclear.
    pose proof (C.gzc_aheap_off_shadowA AI _ _ _ _ _ obj a heap (listed _ _ mapped) range) as bclear.
    pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 a range) as band.
    pose proof (GzDpostSeqAU.sh_addrA a range) as width. apply hold;unfold H.kept,base,HIGHMEM_LO in *;intuition lia. }
  assert (other:forall id k,In id (gz_ownedA (gz_set_in None g)) -> table id=Some k ->
    forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a)).
  { intros id k own hit a range. destruct (O.gzv_owned0A g bi ii input unique id own) as (old & diff).
    pose proof (bounds id k hit) as bnd. pose proof (apart id k old hit) as hp.
    apply hold;[lia|lia|unfold H.kept;intuition lia|]. intros overlap.
    assert (eq:=C.gzc_aheap_blk_eqA AI _ _ _ _ _ k obj a heap (listed _ _ hit) (listed _ _ mapped) range ltac:(unfold base in *;lia)).
    subst k. apply diff; eapply (ids id bi obj obj);[right;exact old|right;exact owned|exact hit|exact mapped|reflexivity]. }
  split;[exact state|]. split.
  - intros bo oo k out hit. apply (other bo k);[apply (GzStateP.in_owned_out (gz_set_in None g) bo oo);exact out|exact hit].
  - split;[|split].
    + intros a [inside|(id & k & own & hit & range)] away.
      * apply state;[exact inside|unfold GzStateP.gz_state_w in away;unfold H.kept;intuition lia].
      * exact (other id k own hit a range).
    + intros a [inside|(id & k & own & hit & range)];[apply shadow;lia|pose proof (bounds id k hit);apply shadow;lia].
    + intros id k own hit;pose proof (bounds id k hit);apply shadow;lia.
Qed.
End Keep.
