(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aProofF.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.



Lemma wsr_shzB : forall RNG P n, 0 <= P -> 0 < n -> win_shad_rng RNG P n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n HP Hn H.
  assert (D : rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1)).
  { unfold win_shad_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in H.
    rewrite ?Z.shiftr_div_pow2 in H by lia. change (2 ^ 3) with 8 in *.
    eapply rng_sub; [exact H | |]; Z.div_mod_to_equations; lia. }
  unfold shadow_of, nshz, SHB. rewrite ?Z.shiftr_div_pow2 by lia.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). exact D.
Qed.

Lemma crc32_run6aF_of : Ck6aStmtF.crc32_run6aF -> CkStmtF6a.crc32_run6aF.
Proof.
  intros H. unfold CkStmtF6a.crc32_run6aF.
  intros RNG mem regs crc P d usp ra Hrd Hc HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB TB SZ0 SZB Hret H1 H2 H10 H11 H12
         FI FK FB FBs (_ & _ & _ & FIS).
  apply (H RNG mem regs crc P d usp ra Hrd Hc HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB TB SZ0 SZB Hret H1 H2 H10 H11 H12).
  - eapply rng_sub; [exact FI | ..]; vm_compute; intro Hx; discriminate Hx.
  - eapply rng_sub; [exact FIS | ..]; vm_compute; intro Hx; discriminate Hx.
  - exact FK.
  - exact FB.
  - intros Hl. apply wsr_shzB; [lia | lia | exact (FBs Hl)].
Qed.

Lemma adler32_run6aF_of : Ck6aStmtF.adler32_run6aF -> CkStmtF6a.adler32_run6aF.
Proof.
  intros H. unfold CkStmtF6a.adler32_run6aF.
  intros RNG mem regs adler P d usp ra Hrd Ha Hcan HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB SZ0 SZB Hret H1 H2 H10 H11 H12
         FI FK FB FBs.
  apply (H RNG mem regs adler P d usp ra Hrd Ha Hcan HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB SZ0 SZB Hret H1 H2 H10 H11 H12).
  - eapply rng_sub; [exact FI | ..]; vm_compute; intro Hx; discriminate Hx.
  - exact FK.
  - exact FB.
  - intros Hl. apply wsr_shzB; [lia | lia | exact (FBs Hl)].
Qed.

 
Theorem crc32_run6aF_okD : CkStmtF6a.crc32_run6aF.
Proof. exact (crc32_run6aF_of Ck6aProofF.crc32_run6aF_ok). Qed.

Theorem adler32_run6aF_okD : CkStmtF6a.adler32_run6aF.
Proof. exact (adler32_run6aF_of Ck6aProofF.adler32_run6aF_ok). Qed.

End FXG.
