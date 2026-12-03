(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzDpostSeqAU GzReadSAUW2 GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyAU GzipLookCopyDataAU GzipLookCopyRepresentationAU GzipGetsNativeFetchAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation writes:=GzipLookCopyFrameAU.effects.
Local Notation destination:=GzipGetsNativeFetchAU.destination.

Theorem cover {rc:runConstT} L R m mf st bl lb lib fk initial p g h q top src dst oldptr bytes old :
  let table:=bmapA bl lib in let n:=gz_avail_in h in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m table p h -> GzReadM.gz_rhinv h ->
  GzReadSAUW2.blk_mkeepA g h initial table -> gz_blks h=gz_blks g ->
  GzipLookCopyDataAU.buffers m R p n src dst oldptr bytes old -> q<=top -> ATOP<=q-4096 ->
  munch (writes p dst n q) m mf -> wmono image m mf ->
  GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA lb lib fk) (q-4096) top (gzfpA initial p g) (writes p dst n q) /\
  LazyCallRegion.agrees image destination m mf.
Proof.
  intros table n hp original rh keep names [positive len _ dst_bounds capacity _ _ away _ out_word _ _ _ _ _ _ _] room floor changes mono.
  destruct original as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    (obj0 & self & paddr & fits0) & cells & _ & _ & _ & _ & _ & (_ & _ & _ & _ & bufs & _) & _ & _ & apart & _).
  pose proof rh as (_ & _ & alloc & _ & _ & span & _);fold n in span.
  destruct alloc as [(sz & _)|(sz & bi & ii & bo & oo & in0 & ilen & out0 & olen)];[lia|].
  destruct (bufs ltac:(unfold GzStateP.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia)) as [_ outbuf].
  unfold GzLeafStateAU.buf_okA in outbuf;rewrite out0 in outbuf;destruct outbuf as [(obj & mapped & addr & fits) _].
  assert (listed:forall id k,table id=Some k -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros id k hit;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp (listed _ _ self)) as plo;change (AddrAUS.img_hi<=ab3_addr obj0) in plo;rewrite paddr in plo.
  pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp (listed _ _ mapped)) as (olo & osz & ohi).
  change (0<=ab3_addr obj) in olo;change (0<=ab3_size obj) in osz;change (ab3_addr obj+ab3_size obj<=ATOP) in ohi.
  rewrite addr in olo,ohi;pose proof (@ATOP_hi rc).
  assert (img:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  assert (ident:dst=oa) by (eapply GzipLookCopyRepresentationAU.pointer_unique;[lia|lia|exact out_word|exact (GzqRepCellsP.rw_cells_slice image m p _ 10 1 cells)]).
  assert (output:In bo (gz_ownedA h)) by exact (GzStateP.in_owned_out h bo oo out0).
  assert (member:In bo (gz_blks h)) by (right;exact output).
  assert (prior:initial bo=Some obj) by (rewrite <-(keep bo ltac:(now rewrite <-names) member);exact mapped).
  pose proof (f_equal (hd 0%N) names) as sid;change (gz_self h=gz_self g) in sid.
  assert (distinct:bo<>gz_self g).
  { intros eqid;rewrite <-sid in eqid;subst bo. rewrite self in mapped;injection mapped as <-. pose proof (apart _ _ output self);lia. }
  assert (state:forall a b, p<=a -> b<=p+248 ->
    (exists k,In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk) /\ ab3_addr k<=a /\ b<=ab3_addr k+ab3_size k) /\
    (forall x,a<=x<b -> gzfpA initial p g x)).
  { intros a b low high;split;[exists obj0;split;[exact (listed _ _ self)|lia]|intros x inside;left;lia]. }
  split.
  - unfold GzDpostSeqAU.gz_wfx_okA,writes. repeat match goal with |- Forall _ _=>constructor end;cbn [fst snd].
    + right;apply state;lia.
    + right;split;[exists obj;split;[exact (listed _ _ mapped)|lia]|].
      intros x inside;right;exists bo,obj;split;[now rewrite <-names|]. split;[exact distinct|]. split;[exact prior|lia].
    + left;lia.
    + right;apply state;lia.
    + right;apply state;lia.
    + right;apply state;lia.
  - eapply LazyCallRegion.munch_agrees;[|exact changes|exact mono].
    assert (bounds:0<=AddrAUS.d_sc_io /\ AddrAUS.d_sc_io+32769<=AddrAUS.img_hi /\ AddrAUS.img_hi<=ATOP).
    { repeat split;first [apply Z.leb_le;reflexivity|pose proof ATOP_lo;eapply Z.le_trans with (m:=0x7fff7f800000);[apply Z.leb_le;reflexivity|assumption]]. }
    intros a band;unfold destination in band;unfold writes;cbn [outside];intuition lia.
Qed.
