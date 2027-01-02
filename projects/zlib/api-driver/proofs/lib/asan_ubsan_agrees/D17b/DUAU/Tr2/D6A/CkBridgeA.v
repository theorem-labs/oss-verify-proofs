(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* pc-inflate            (ASan deflate(), census row C's CRCF;           item 2): the D6A forms of the two checksum
   contracts (D6A/CkStmtF6a: Section hypotheses of deflate_stored's DStA6a_* files and of the header stages DGzA_7 / B /
   S / T / U / 8, DnmA6a_4 / 5 / B) from        's proved AUB21 forms (AUB21/Ck6aProofF). The forms differ only in
   premises: the image (the same range), the buffer's shadow (64-byte windows here, shz0's form there) and, for crc32,
   the tables' shadow (CkStmtF6a r2's ck_tabs_rngF carries the image's shadow, the range Ck6aStmtF asks). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkStmtF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aProofF.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the 64-byte windows' shadow holds the buffer's shadow in shz0's form (DeflKitF6a.wsr_divK / wsr_shzK's text, here so
   that file's global Zify flag stays out of this closure) *)
Lemma wsr_shzB : forall RNG P n, 0 <= P -> 0 < n -> win_shad_rng RNG P n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n HP Hn H.
  assert (D : rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1)).
  { unfold win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in H.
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

(** * The two D6A contracts, proved *)
Theorem crc32_run6aF_okD : CkStmtF6a.crc32_run6aF.
Proof. exact (crc32_run6aF_of Ck6aProofF.crc32_run6aF_ok). Qed.

Theorem adler32_run6aF_okD : CkStmtF6a.adler32_run6aF.
Proof. exact (adler32_run6aF_of Ck6aProofF.adler32_run6aF_ok). Qed.

End FXG.
