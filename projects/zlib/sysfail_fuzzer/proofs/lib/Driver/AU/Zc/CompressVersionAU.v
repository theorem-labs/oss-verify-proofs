(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Arr Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.

Import ListNotations.
Local Open Scope Z_scope.

Ltac in_globs1_tac :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A; cbn [In];
  repeat (first [left; reflexivity | right]).

Local Definition version := AddrAUS.d_compress____str.
Section A1Vers.
  Context {rc : runConstT}.

  

  Lemma vers_rowA : forall m P, mem_inv psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m ->
    In (P, 4) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A -> AddrAUS.img_lo <= P < (AddrAUS.seg1_lo + 0x1000) -> P mod 8 = 0 ->
    exists vk, u8ro psegsAUS m (shadow_of P) [Z_to_bv 8 vk] /\ addr_ok P vk /\ 0 <= vk < 256.
  Proof.
    intros m P MI G I HP H8.
    assert (S : shz psegsAUS m P 4).
    { refine (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_okA m P 4 G I _)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA. lia. }
    destruct S as (r & Hr & Hu).
    assert (NS : nshz P 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : (P + 4 - 1) / 8 = P / 8) by (Z.div_mod_to_equations; lia).
      rewrite E. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
    unfold shz_bytes in Hu. rewrite NS in Hu. cbn [Nat.pred repeat app] in Hu.
    exists r. split; [exact Hu|]. unfold shz_last_ok in Hr. unfold addr_ok.
    assert (E5 : (P + 4 - 1) mod 8 = 3) by (Z.div_mod_to_equations; lia).
    destruct Hr as [-> | (R1 & R2)]; [split; [left; reflexivity| lia]|].
    split; [right; split; [exact R1| lia]| lia].
  Qed.

  Lemma versc_globA : forall m, mem_inv psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA m ->
    bytes_at psegsAUS m version [Z_to_bv 8 49]
    /\ exists vk, u8ro psegsAUS m (shadow_of version) [Z_to_bv 8 vk] /\ addr_ok version vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. unfold version. split.
    - apply ro_bytes_at; [exact MI| lia| cbn [length]; lia|].
      apply ro_bytes_b_sound. vm_compute. reflexivity.
    - apply (vers_rowA m AddrAUS.d_compress____str MI G); [in_globs1_tac| lia| reflexivity].
  Qed.

End A1Vers.
