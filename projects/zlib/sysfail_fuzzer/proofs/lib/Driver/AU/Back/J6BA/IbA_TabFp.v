(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section TabFp.
  Variable v : ibcv.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Lemma fp_order : rng RNG AddrAUS.d_inflateBack__order 38.
  Proof using FP. apply (rng_sub RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)); [exact (fp_img v RNG FP) | lia | lia]. Qed.
  Lemma fp_shorder : rng RNG (AddrAUS.d_inflateBack__order / 2 ^ 3 + 2147450880) 5.
  Proof using FP.
    pose proof (sh_rng_div RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) (fp_shimg v RNG FP)) as H. unfold shlo, shln in H.
    apply (rng_sub RNG _ _ _ _ H); vm_compute; intro Hc; discriminate Hc.
  Qed.
End TabFp.
End FXG.
Ltac fp_ctx v C RNG FP :=
  pose proof (fp_frame472 v RNG FP C) as FpF; pose proof (fp_S v RNG FP) as FpS;
  pose proof (fp_shS v RNG FP C) as FpSs; pose proof (fp_ZP v RNG FP) as FpZ; pose proof (fp_shZP v RNG FP C) as FpZs;
  pose proof (fp_CP v RNG FP) as FpC; pose proof (fp_shCP v RNG FP C) as FpCs;
  pose proof (fp_nfslot v RNG FP) as FpN; pose proof (fp_shNF v RNG FP C) as FpNs;
  pose proof (fp_order v RNG FP) as FpO; pose proof (fp_shorder v RNG FP) as FpOs.
Ltac fp_rng :=
  lazymatch goal with
  | |- rng ?R ?a ?b =>
      first [ eassumption
            | match goal with H : rng R ?lo ?len |- _ => apply (rng_sub R lo len a b H); lia end ]
  end.
Ltac fp_feed W :=
  lazymatch type of W with
  | forall _ : footprint, _ => match goal with R_ : footprint |- _ => specialize (W R_) end
  | _ => idtac
  end;
  repeat match type of W with
  | ?P -> _ => lazymatch P with
               | rng _ _ _ => let H := fresh "Hfp" in assert (H : P) by fp_rng; specialize (W H); clear H
               end
  end.
