(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gzf7_in_not_msgA : forall (g : gzst) (b bm : N) (s sm : list Z),
  stdpp.base.NoDup (gz_blks g) -> gz_in g = Some (b, s) -> gz_msg g = GzMsg bm sm -> b <> bm.
Proof.
  intros g b bm s sm ND Hi Hm E. subst bm.
  apply (proj1 (stdpp.base.NoDup_ListNoDup _)) in ND.
  unfold gz_blks in ND. rewrite Hi, Hm in ND. cbn [app] in ND.
  inversion ND as [|x1 l1 _ ND1]; subst.
  inversion ND1 as [|x2 l2 _ ND2]; subst.
  inversion ND2 as [|x3 l3 NI _]; subst.
  apply NI. apply in_or_app. right. left. reflexivity.
Qed.

 
Lemma gzf7_in_blks_errA : forall (g : gzst) (b : N) (s : list Z) (err : Z) (msg : option (list Z)) (alloc : option N),
  gz_in g = Some (b, s) -> In b (gz_blks (gz_error_m g err msg alloc)).
Proof.
  intros g b s err msg alloc Hi.
  destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & mg & E & _ & _).
  assert (Ei : gz_in (gz_error_m g err msg alloc) = gz_in g) by (rewrite E; reflexivity).
  unfold gz_blks. rewrite Ei, Hi. cbn [app]. right. right. left. reflexivity.
Qed.
