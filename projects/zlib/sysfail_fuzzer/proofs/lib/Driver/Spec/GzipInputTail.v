(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC GzWrite_m.
Local Open Scope Z_scope.

Lemma avail_signed g : GzWokC.gz_wokc g ->
  (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g -> gz_avail_in g < 2^31) ->
  gz_avail_in g < 2^31.
Proof.
  intros (_ & _ & cap & _ & _ & _ & _ & _ & zero & ready) external.
  destruct (Z.eq_dec (gz_size g) 0) as [size|size].
  - pose proof (proj2 (proj2 (proj2 (zero size)))); lia.
  - destruct (ready size) as (_ & _ & [(a & ptr)|[[empty _]|(q & _ & offset & positive & bound)]] & _); try lia.
    destruct (Z_lt_ge_dec 0 (gz_avail_in g)); [now apply (external a)|lia].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.

Lemma suffix_bytes seg m a n count ext : 0 <= count <= n -> n <= Z.of_nat (length ext) ->
  Mem.bytes_at seg m a (GzStateP.zbytes (GzWrite_m.zfirst n ext)) ->
  Mem.bytes_at seg m (a+count) (GzStateP.zbytes (GzWrite_m.zfirst (n-count) (GzWrite_m.zskip count ext))).
Proof.
  intros consumed enough bytes. unfold GzWrite_m.zfirst,GzWrite_m.zskip,GzStateP.zbytes in *.
  set (k := Z.to_nat count) in *. set (size := Z.to_nat n) in *.
  set (prefix := firstn size ext) in *.
  assert (L : length (firstn k prefix) = k).
  { unfold prefix,k,size. rewrite !length_firstn; lia. }
  rewrite <- (firstn_skipn k prefix), map_app, Mem.bytes_at_app in bytes.
  destruct bytes as [_ tail]. rewrite length_map,L in tail.
  unfold prefix in tail. rewrite skipn_firstn_comm in tail.
  unfold size,k in tail. replace (Z.of_nat (Z.to_nat count)) with count in tail by lia.
  replace (Z.to_nat (n-count)) with ((Z.to_nat n)-(Z.to_nat count))%nat by lia. exact tail.
Qed.
