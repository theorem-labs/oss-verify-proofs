(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Deflate DeflateGz DeflateInvHash DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflPendFw DeflPendFwPost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdLvKeepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdDeflInvG3U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdHzNewU ZdPhFwU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdPhCoreU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma PK_of_HZ14 : forall s1 s2, ds_level s1 <> 0 -> HZ14 s1 s2 -> PK s1.
Proof.
  intros s1 s2 L H. destruct (HZ14_nz_inv s1 s2 L H) as (P & M & Q).
  split; [exact P | split; [exact Q | exact M]].
Qed.

Lemma HZ14_of_PK : forall s1 s2, ds_level s1 <> 0 -> PK s1 -> HZ14 s1 s2.
Proof. intros s1 s2 L (P & Q & M). exact (HZ14_nz s1 s2 L P M Q). Qed.

 
Lemma HZ14_step_nz : forall s1 X t1 Y, ds_level s1 <> 0 -> ds_level t1 = ds_level s1 -> HZ14 s1 X ->
  (PK s1 -> PK t1) -> HZ14 t1 Y.
Proof.
  intros s1 X t1 Y L E H K. apply HZ14_of_PK; [rewrite E; exact L |]. exact (K (PK_of_HZ14 s1 X L H)).
Qed.

 
Theorem hz14_core0 : forall ws hs PBL ILEN OCAP tot0 flush s X Y, 512 <= PBL -> 0 <= flush < 16 ->
  DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> ds_level s <> 0 -> HZ14 s X ->
  HZ14 (fst (deflate_core s flush)) Y.
Proof.
  intros ws hs PBL ILEN OCAP tot0 flush s X Y HP HF D L H.
  apply (HZ14_step_nz s X _ Y L (ZdLvKeepU.level_deflate_core s flush) H).
  exact (core_k0 ws hs PBL ILEN OCAP tot0 HP flush s HF D L).
Qed.

 
Theorem hz14_coreG : forall ws hs PBL ILEN OCAP tot0 flush gzh s X Y, 512 <= PBL ->
  ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
  ds_level s <> 0 -> ds_level (fst (deflate_core_g gzh s flush)) = ds_level s -> HZ14 s X ->
  HZ14 (fst (deflate_core_g gzh s flush)) Y.
Proof.
  intros ws hs PBL ILEN OCAP tot0 flush gzh s X Y HP BY Hs G W L EL H.
  apply (HZ14_step_nz s X _ Y L EL H).
  exact (core_kG ws hs PBL ILEN OCAP tot0 HP flush gzh s BY Hs G W L).
Qed.
