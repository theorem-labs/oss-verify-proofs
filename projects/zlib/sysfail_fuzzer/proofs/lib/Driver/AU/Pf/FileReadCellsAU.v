(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
Import ListNotations.
Open Scope Z_scope.
Local Notation P := AddrAUS.d_sc_file.
Local Notation segs := DAUSImg.psegsAUS.

Lemma split_file30SA : forall m len buf n, (n <= len)%nat ->
  rw_cells segs m P [CB len buf] -> exists head tail,
  rw_cells segs m P [CB n head] /\ rw_cells segs m (P + Z.of_nat n) [CB (len - n)%nat tail].
Proof.
  intros m len buf n N H.
  pose proof (rw_cells_split_CB segs m P [] len buf [] [n; (len - n)%nat] H
    ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, Nat.add_comm; apply Nat.sub_add; exact N)) as S.
  cbn [mk_CB_cells app] in S.
  pose proof (proj1 (Startup_kit.rw_cells_app segs _ _ [_] _) S) as [L R].
  cbn [cells_size csize] in R. rewrite Nat.add_0_r in R.
  do 2 eexists. exact (conj L R).
Qed.

Lemma merge_file30SA : forall m len n head tail, (n <= len)%nat ->
  rw_cells segs m P [CB n head] -> rw_cells segs m (P + Z.of_nat n) [CB (len - n)%nat tail] ->
  exists buf, rw_cells segs m P [CB len buf].
Proof.
  intros m len n head tail N L R.
  assert (H : rw_cells segs m P ([CB n head] ++ [CB (len - n)%nat tail])).
  { apply (proj2 (Startup_kit.rw_cells_app segs _ _ _ _)). split; [exact L|].
    cbn [cells_size csize]. rewrite Nat.add_0_r. exact R. }
  pose proof (rw_cells_merge segs m P [] _ [] ltac:(rewrite app_nil_r; exact H)) as K.
  cbn [app cells_size csize] in K. rewrite !Nat.add_0_r in K.
  replace (n + (len - n))%nat with len in K by lia. eexists. exact K.
Qed.
