(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
Local Open Scope Z_scope.

Lemma range {rc:runConstT} gd gi m table p g pa ma ia oa raw blocks :
  GzStateAU.gzrestA gd gi m table p g pa ma ia oa ->
  GzStateBlkA.gz_in_heapA table g blocks ->
  (forall k, In k blocks -> 0<ab3_addr k /\ ab3_addr k+ab3_size k<=ATOP) ->
  GzReadM.gz_rhinv g -> 0<gz_have g ->
  let cursor:=if GzStateP.gz_next_live g then oa+gz_next g else raw in
  0<cursor /\ cursor+gz_have g<2^63.
Proof.
  intros (_ & _ & _ & _ & buffers & _) (_ & members & _) heap (read & _ & storage & _ & bounds & _) count.
  destruct (bounds count) as [start stop].
  destruct storage as [(empty & _)|(size & bi & input & bo & output & _ & _ & result & length)];[lia|].
  assert (buffered:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;apply negb_true_iff,Z.eqb_neq;lia).
  pose proof (proj2 (buffers buffered)) as represented. rewrite result in represented.
  destruct represented as [(k & row & address & capacity) _].
  destruct (members bo (or_intror (GzStateP.in_owned_out g bo output result))) as (k' & row' & listed).
  rewrite row in row';injection row' as <-. destruct (heap k listed) as [above below].
  unfold GzStateP.gz_next_live,GzStateP.gz_rd;rewrite read,Z.eqb_refl,(proj2 (Z.ltb_lt _ _) count).
  pose proof (@ATOP_hi rc). lia.
Qed.
