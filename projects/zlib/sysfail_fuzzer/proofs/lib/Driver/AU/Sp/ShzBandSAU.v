(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU ASpPresSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma shz_munch_bandSAU : forall W m m' P len, shz psegsAUS m P len -> munch W m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.win_amem W ->
  0 <= P -> 0 < len -> P + len <= 2^47 -> shz psegsAUS m' P len.
Proof.
  intros W m m' P len (r & LAST & U) MU HW P0 L0 PH. exists r. split; [exact LAST|].
  unfold u8ro in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.bytes_at_munchD; [exact U| exact MU|].
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  pose proof (nshz_pos P len P0 L0) as NP.
  replace (Z.of_nat (Nat.pred (nshz P len) + 1)) with (Z.of_nat (nshz P len)) by lia.
  pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.disjoint_from_band; [exact HW| |];
    rewrite ?nshz_val, ?shadow_of_div by lia; unfold SHB, HIGHMEM_LO; lia.
Qed.
