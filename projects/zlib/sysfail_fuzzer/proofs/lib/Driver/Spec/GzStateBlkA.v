(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
Import ListNotations.
Open Scope Z_scope.

 
Definition blk_isA (L : N -> option ablk3) (b : N) (a n : Z) : Prop :=
  exists k, L b = Some k /\ ab3_addr k = a /\ n <= ab3_size k.

 
Definition gz_ownedA (g : gzst) : list N := tl (gz_blks g).
Definition gz_apartA (L : N -> option ablk3) (g : gzst) (p : Z) : Prop :=
  forall b k, In b (gz_ownedA g) -> L b = Some k -> ab3_addr k + ab3_size k <= p \/ p + 248 <= ab3_addr k.

 
Definition gzfpA (L : N -> option ablk3) (p : Z) (g : gzst) (a : Z) : Prop :=
  (p <= a < p + 248)
  \/ (exists b k, In b (gz_blks g) /\ b <> gz_self g /\ L b = Some k /\ ab3_addr k <= a < ab3_addr k + ab3_size k).



Definition gz_in_heapA (L : N -> option ablk3) (g : gzst) (LB : list ablk3) : Prop :=
  stdpp.base.NoDup (gz_blks g)
  /\ (forall b, In b (gz_blks g) -> exists k, L b = Some k /\ In k LB)
  /\ (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> L b1 = Some k1 -> L b2 = Some k2 ->
        fst (fst k1) = fst (fst k2) -> b1 = b2).

 
Definition gz_wr_apartA (L : N -> option ablk3) (blks : list N) (a n : Z) : Prop :=
  forall b k, In b blks -> L b = Some k -> a + n <= ab3_addr k \/ ab3_addr k + ab3_size k <= a.

 
Definition gz_blks_fpA (L : N -> option ablk3) (blks : list N) (a : Z) : Prop :=
  exists b k, In b blks /\ L b = Some k /\ ab3_addr k <= a < ab3_addr k + ab3_size k.
