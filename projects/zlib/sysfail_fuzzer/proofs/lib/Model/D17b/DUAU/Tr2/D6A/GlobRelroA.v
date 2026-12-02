(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require DeflPremA.
Import ListNotations.
Local Open Scope Z_scope.

 
Lemma bytes_at_windowA : forall segs m a bs k n, bytes_at segs m a bs -> (k + n <= length bs)%nat ->
  bytes_at segs m (a + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros segs m a bs k n B H.
  rewrite <- (firstn_skipn k bs) in B. apply bytes_at_app in B as [_ B].
  rewrite length_firstn, Nat.min_l in B by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in B. apply bytes_at_app in B as [B _]. exact B.
Qed.

 
Lemma relro_sh_cellsA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  rw_cells s6a_segs m (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) [CB 1024 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_SH_BYTES].
Proof.
  intros m AC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells in AC.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AImg.asegs with s6a_segs in AC.
  repeat match type of AC with _ /\ _ => let H := fresh "C" in destruct AC as [H AC] end.
  exact AC.
Qed.

Lemma relro_sh_wrA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  wr_at s6a_segs m (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) 1024.
Proof. intros m AC. exact (proj2 (relro_sh_cellsA m AC)). Qed.

Lemma relro_sh_bytesA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  bytes_at s6a_segs m (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_SH_BYTES.
Proof.
  intros m AC. destruct (relro_sh_cellsA m AC) as [[_ BA] _]. cbn [cells_bytes cbytes] in BA.
  rewrite app_nil_r in BA. exact BA.
Qed.

 
Ltac sh_window AC k n :=
  let BA := fresh "BA" in
  pose proof (bytes_at_windowA s6a_segs _ _ _ k n (relro_sh_bytesA _ AC) ltac:(vm_compute; lia)) as BA;
  unfold shz0, u8ro;
  lazymatch goal with |- bytes_at _ _ ?s (repeat _ ?c) =>
    replace s with ((addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) + Z.of_nat k) by (vm_compute; reflexivity);
    replace c with n by (vm_compute; reflexivity)
  end;
  exact BA.



Lemma cfg_shz_artA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  shz0 s6a_segs m DeflPremA.CFG_TBL_A 160.
Proof. intros m AC. sh_window AC 432%nat 20%nat. Qed.



 
Lemma zerrmsg_shz_artA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  shz0 s6a_segs m AddrAU.d_z_errmsg 80.
Proof. intros m AC. sh_window AC 480%nat 10%nat. Qed.

 
Lemma relro_desc_shz_artA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  shz0 s6a_segs m AddrAU.d_static_l_desc 32 /\ shz0 s6a_segs m AddrAU.d_static_d_desc 32 /\ shz0 s6a_segs m AddrAU.d_static_bl_desc 32.
Proof.
  intros m AC. split; [| split].
  - sh_window AC 456%nat 4%nat.
  - sh_window AC 464%nat 4%nat.
  - sh_window AC 472%nat 4%nat.
Qed.

 
Lemma stdout_sho_artA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  u8ro s6a_segs m (shadow_of AddrAU.d_stdout) [Z_to_bv 8 0].
Proof.
  intros m AC. unfold u8ro.
  pose proof (bytes_at_windowA s6a_segs _ _ _ 514 1 (relro_sh_bytesA _ AC) ltac:(vm_compute; lia)) as BA.
  replace (shadow_of AddrAU.d_stdout) with ((addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) + Z.of_nat 514) by (vm_compute; reflexivity).
  exact BA.
Qed.
