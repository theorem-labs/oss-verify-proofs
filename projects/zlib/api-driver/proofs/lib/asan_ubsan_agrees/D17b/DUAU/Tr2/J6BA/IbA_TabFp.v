(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* reloc14 02e3738ca6c2f1cbe95ebd27d436e379 *)
(* ZIB_A, arm group TABLE (       ,           ): the footprint facts TABLE's walks take (the rng premises of the
   footprint-form walks IbA_Tab1a .. IbA_Cl6d,           option A), drawn from IbFp6a.IBFP, and the tactics that put
   them in a relational proof's context and feed them to a walk. The walks name them FpF (frame), FpS / FpSs (state
   block and its shadow), FpZ / FpZs (z_stream), FpC / FpCs (ctx), FpN / FpNs (next's slot), FpO / FpOs (order[] in
   the image), FpP / FpPs (the input buffer a PULL reads). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section TabFp.
  Variable v : ibcv.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.

  (** order[] (IbCtx6a.IB_ORDER =       , 19 u16) in the image, and its shadow bytes *)
  Lemma fp_order : rng RNG AddrAU.d_inflateBack__order 38.
  Proof using FP. apply (rng_sub RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)); [exact (fp_img v RNG FP) | lia | lia]. Qed.

  Lemma fp_shorder : rng RNG (AddrAU.d_inflateBack__order / 2 ^ 3 + 2147450880) 5.
  Proof using FP.
    pose proof (sh_rng_div RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) (fp_shimg v RNG FP)) as H. unfold shlo, shln in H.
    apply (rng_sub RNG _ _ _ _ H); vm_compute; intro Hc; discriminate Hc.
  Qed.
End TabFp.
End FXG.

(* the facts, named as the walks name them *)
Ltac fp_ctx v C RNG FP :=
  pose proof (fp_frame472 v RNG FP C) as FpF; pose proof (fp_S v RNG FP) as FpS;
  pose proof (fp_shS v RNG FP C) as FpSs; pose proof (fp_ZP v RNG FP) as FpZ; pose proof (fp_shZP v RNG FP C) as FpZs;
  pose proof (fp_CP v RNG FP) as FpC; pose proof (fp_shCP v RNG FP C) as FpCs;
  pose proof (fp_nfslot v RNG FP) as FpN; pose proof (fp_shNF v RNG FP C) as FpNs;
  pose proof (fp_order v RNG FP) as FpO; pose proof (fp_shorder v RNG FP) as FpOs.

(* an rng goal: a fact in the context, or a sub-range of one *)
Ltac fp_rng :=
  lazymatch goal with
  | |- rng ?R ?a ?b =>
      first [ eassumption
            | match goal with H : rng R ?lo ?len |- _ => apply (rng_sub R lo len a b H); lia end ]
  end.

(* a walk's footprint binder (the context's footprint) and its leading rng premises *)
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
