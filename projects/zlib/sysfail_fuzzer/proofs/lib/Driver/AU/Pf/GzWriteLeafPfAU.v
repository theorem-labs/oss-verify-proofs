(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma gzw_word_of_unsigned : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Lemma gzw_word_range : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Lemma gzw_munch_frame_post : forall (m m' : word -> option byte) (l h : Z), munch [(l, h)] m m' ->
  forall a, 0 <= a < 2 ^ 64 -> ~ (l <= a < h) -> m' (wa a) = m (wa a).
Proof. intros m m' l h MU a Ha Hn. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I]. Qed.

Theorem gzwrite_null_walkAU : GzWriteSAU.gzwrite_null_stmtAU.
Proof.
  unfold GzWriteSAU.gzwrite_null_stmtAU.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m RNG lo H0 MI ST LO SP16 SPH SPL IL RIMG RSTK.
  pose proof (gzw_word_of_unsigned a0 0 H0) as A0. subst a0.
  pose proof (gzw_word_range sp _ eq_refl) as SPR. pose proof (gzw_word_of_unsigned sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  unfold HIGHMEM_LO in SPL.
  pose proof (munch_refl [(spz - 32, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. brF_t K0. clear K0.
  
  zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST spz. zstep.
  apply evtF_done. unfold GzWriteSAU.gzwrite_null_postAU.
  do 15 eexists. split; [reflexivity|].
  rewrite <- Espz.
  split; [intros a Hx Hn; apply (gzw_munch_frame_post _ _ _ _ MU a Hx); lia|]. split; [exact MI| exact ST].
Qed.
