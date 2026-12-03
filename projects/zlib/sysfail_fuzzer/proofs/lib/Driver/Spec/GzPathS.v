(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Open Scope Z_scope.

Definition GZ_PATH_MAX : Z := 65535.

Definition gz_path_ok (g : gzst) : Prop := Z.of_nat (length (gz_path g)) <= GZ_PATH_MAX.

 
Lemma gz_path_ok_opened (self pblk : N) (path : list Z) (gm : gzmode) (fd start : Z) :
  Z.of_nat (length path) <= GZ_PATH_MAX -> gz_path_ok (gz_opened self pblk path gm fd start).
Proof. intros H. exact H. Qed.

 
Lemma gz_path_ok_eq (g g' : gzst) : gz_path g' = gz_path g -> gz_path_ok g -> gz_path_ok g'.
Proof. unfold gz_path_ok. intros E H. rewrite E. exact H. Qed.
