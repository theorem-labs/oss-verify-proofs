(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Import ListNotations. Open Scope Z_scope.
Local Notation map d lib := (bmapA (DState.d_blocks d) lib).
Lemma gzv_md_fpblkA (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lb lib fk p g x :
  blk_isA (map d lib) (gz_self g) p 248 -> gz_in_heapA (map d lib) g lib -> gzfpA (map d lib) p g x ->
  exists k, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk) /\ ab3_addr k<=x<ab3_addr k+ab3_size k.
Proof.
  intros (key & lookup & addr & cap) owns [state|(id & key' & member & neq & mapped & range)].
  - destruct (proj1 (proj2 owns) _ ltac:(left;reflexivity)) as (k & eq & inside).
    rewrite lookup in eq;injection eq as <-. exists key;split;[|lia].
    unfold GzCallAU.gz_blocksA;apply in_or_app;left;apply in_map;apply in_or_app;right;exact inside.
  - exists key';split;[|exact range]. unfold GzCallAU.gz_blocksA;apply in_or_app;left;apply in_map;apply in_or_app;right.
    eapply bmapA_In;exact mapped.
Qed.
