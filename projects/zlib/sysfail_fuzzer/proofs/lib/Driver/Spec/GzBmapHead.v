(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
Import ListNotations.

Definition GZ_BMAP_HEAD (bmapS : list (N * (bptr * Z)) -> list block -> N -> option block) : Prop :=
  forall (b : N) (e : bptr * Z) (bl : list (N * (bptr * Z))) (k : block) (LBL : list block),
    bmapS ((b, e) :: bl) (k :: LBL) b = Some k.

Lemma gz_bmap_head_bmap : GZ_BMAP_HEAD LibBlkMap.bmap.
Proof using.
  intros b e bl k LBL. cbn. rewrite N.eqb_refl. reflexivity.
Qed.
