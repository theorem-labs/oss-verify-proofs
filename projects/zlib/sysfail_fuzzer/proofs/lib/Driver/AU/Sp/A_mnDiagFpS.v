(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanFwrite6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import AFprintfStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnDiagA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma afdiag_str_fprA : forall RNG (m : word -> option byte) p s lo sp,
  A_mnDiagA.afdiag_str RNG m p s lo sp -> fpr_str_okA RNG m sp p s.
Proof.
  intros RNG m p s lo sp (BY & FC & LN & SHZ & RS & WSR & AW & SL & SPP & IH & HB).
  destruct SL as (slack & SLL & SLB & SLR & SLH).
  assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
  assert (P0 : 0 <= p) by lia.
  destruct (AsanFwrite6a.rclean_of_shz_win m p (zlength s + 1) P0 ltac:(lia) SHZ AW) as (RC & P47).
  exists slack.
  split.
  { change (zb s ++ Z_to_bv 8 0 :: slack) with (zb s ++ [Z_to_bv 8 0] ++ slack). rewrite app_assoc.
    apply bytes_at_app. split; [exact BY|].
    rewrite length_app, zb_length. cbn [length]. unfold zlength in SLB. replace (p + Z.of_nat (length s + 1))
      with (p + Z.of_nat (length s) + 1) by lia. exact SLB. }
  split; [exact FC|]. split; [exact LN|].
  split; [unfold zlength in *; lia|]. split; [exact SPP|].
  split; [unfold zlength in *; lia|].
  split.
  { replace (zlength s + 1 + zlength slack) with (p + zlength s + 1 - p + (- (p + zlength s + 1)) mod 8)
      by (unfold zlength in *; lia). exact SLR. }
  exists (mkRegion p (p + (zlength s + 1)) (64 * (p / 64)) (64 * ((p + (zlength s + 1) + 63) / 64))).
  split; [exact RC|]. split; [unfold inreg; cbn [r_lo r_hi]; lia|].
  unfold rrng. cbn [r_rlo r_rhi]. exact WSR.
Qed.

 
Lemma afdiag_str_argA : forall RNG (m : word -> option byte) (a2 : word) s lo sp,
  A_mnDiagA.afdiag_str RNG m (bv_unsigned a2) s lo sp -> fpr_arg_okA RNG m sp a2 (PA_s s).
Proof. intros RNG m a2 s lo sp H. exact (afdiag_str_fprA RNG m (bv_unsigned a2) s lo sp H). Qed.
