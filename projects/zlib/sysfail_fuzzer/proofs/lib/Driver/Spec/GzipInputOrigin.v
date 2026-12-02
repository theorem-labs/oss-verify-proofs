(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPrintf_m ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Local Open Scope Z_scope.

Definition permitted (first last a n : Z) :=
  n < 8 \/ a+n <= first \/ last <= a.

Lemma direct_window first last g a n offset size :
  GzWrite_m.gz_wok g -> gz_size g <> 0 -> gz_size g <= n -> permitted first last a n ->
  0 <= offset -> offset+size <= n ->
  a+offset+size <= first \/ last <= a+offset.
Proof.
  intros (_ & minimum & _ & _ & _ & _ & _ & _ & _ & init) ready large source offset0 cap.
  pose proof (proj1 (init ready)) as capacity. unfold permitted in source. lia.
Qed.

Lemma one_byte first last a : permitted first last a 1.
Proof. left. lia. Qed.

Lemma pending_internal g : GzWrite_m.gz_wok g ->
  gz_avail_in g = 0 \/ exists q, gz_next_in g = GpBuf q.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & init & ready).
  destruct (Z.eq_dec (gz_size g) 0) as [zero | nonzero].
  - left. exact (proj2 (proj2 (proj2 (init zero)))).
  - destruct (ready nonzero) as (_ & _ & [[empty _]|(q & ptr & _)] & _); [now left|right; now exists q].
Qed.

Lemma advance first last a n count :
  (a+n <= first \/ last <= a) -> 0<=count<=n ->
  a+count+(n-count) <= first \/ last <= a+count.
Proof. intros; lia. Qed.

Lemma printf_vacate_external {G} (hk : ZHooksS.gzhooks G) g a :
  gz_next_in g = GpAt a -> GzPrintf_m.vacate_x hk g = ZIface.sret (0,g).
Proof. intro ptr. unfold GzPrintf_m.vacate_x. now rewrite ptr. Qed.

Definition handle first last g :=
  forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
    a+gz_avail_in g <= first \/ last <= a.

Lemma writer_handle first last g : GzWrite_m.gz_wok g -> handle first last g.
Proof.
  intros normal a ptr positive. destruct (pending_internal g normal) as [zero|(q & internal)]; [lia|congruence].
Qed.

Lemma begin_direct first last g a n :
  GzWrite_m.gz_wok g -> gz_size g <> 0 -> gz_size g <= n -> permitted first last a n ->
  handle first last (gz_set_avail_in n (gz_set_next_in (GpAt a) g)).
Proof.
  intros normal initialized large source x ptr positive. injection ptr as <-.
  change (a+n <= first \/ last <= a).
  replace a with (a+0) at 1 2 by lia.
  eapply direct_window; [exact normal|exact initialized|exact large|exact source|lia|lia].
Qed.

Lemma after_deflate first last g z ds output count :
  handle first last g -> 0 <= count <= gz_avail_in g ->
  handle first last (GzDeflBridgeP.gz_dupd g z ds output count).
Proof.
  intros origin consumed a.
  change (GzWrite_m.ptr_add (gz_next_in g) count = GpAt a ->
    0 < gz_avail_in g-count -> a+(gz_avail_in g-count) <= first \/ last <= a).
  destruct (gz_next_in g) as [q|x] eqn:ptr; [discriminate|].
  intros same positive. injection same as <-.
  exact (advance first last x (gz_avail_in g) count (origin x ptr ltac:(lia)) consumed).
Qed.
