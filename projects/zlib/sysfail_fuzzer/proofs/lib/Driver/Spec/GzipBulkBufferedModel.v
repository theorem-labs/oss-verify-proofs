(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzGrowS_proof SysState GzipBufferedRead ZHooksS.
Import ListNotations. Local Open Scope Z_scope.
Module Buf:=GzipBufferedRead.
Definition count left g:=Z.min left (gz_have g).
Definition done left k g:=((left-k=?0) || negb (gz_err g=?0))%bool.

Lemma select left g : 0<left<=32768 -> 0<gz_have g ->
  0<count left g<=gz_have g /\ count left g<=left.
Proof. unfold count;intros;lia. Qed.

Lemma position g k : GzReadM.gz_rhinv g -> GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP ->
  0<k<=gz_have g -> -2^63<=gz_pos g /\ gz_pos g+k<2^63.
Proof.
  intros (_ & _ & _ & have & room & _ & _ & _ & _ & _ & _ & _ & _ & _ & size & _) [skip lower] upper used.
  destruct (room ltac:(lia)). unfold GzBoundS.gz_sum,GzBoundS.GZ_BND,GzBoundS.GZ_STEP in upper;lia.
Qed.

Lemma shift g k : -2^63<=gz_pos g -> gz_pos g+k<2^63 -> 0<k<=gz_have g ->
  gz_pos (Buf.consumed g k)=gz_pos g+k /\
  GzBoundS.gz_sum (Buf.consumed g k)=GzBoundS.gz_sum g /\
  (GzBoundS.gz_lowU g -> GzBoundS.gz_lowU (Buf.consumed g k)).
Proof.
  intros lower upper positive.
  assert (pos:SysState.s64 (gz_pos g+k)=gz_pos g+k) by (apply GzGrowS_proof.s64_id;lia).
  split;[exact pos|]. split.
  - change (SysState.s64 (gz_pos g+k)+gz_skip g+(gz_have g-k)=gz_pos g+gz_skip g+gz_have g). rewrite pos;lia.
  - intros [skip nonnegative];split;[exact skip|]. change (0<=SysState.s64 (gz_pos g+k)+(gz_have g-k)). rewrite pos;lia.
Qed.

Lemma turn message fail look decomp {G} (hk:ZHooksS.gzhooks G) fuel f left acc g :
  0<left<=32768 -> 0<gz_have g ->
  let k:=count left g in let h:=Buf.consumed g k in let bytes:=acc++Buf.bytes g k in
  GzReadM.gz_read_loop message fail look decomp hk (S fuel) f left acc g =
    if done left k g then ZIface.sret (bytes,h) else GzReadM.gz_read_loop message fail look decomp hk fuel f (left-k) bytes h.
Proof.
  intros size have k h bytes. cbn [GzReadM.gz_read_loop].
  rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)). rewrite (Z.min_l left 4294967295) by lia. reflexivity.
Qed.
