(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma keep_reflA : forall W LB (m : word -> option byte), FrameA.fk_keep_out W LB m m.
Proof. intros W LB m a _ _ _. reflexivity. Qed.

Lemma keep_of_agreeA : forall W LB (m m' : word -> option byte), agree_out W m m' -> FrameA.fk_keep_out W LB m m'.
Proof.
  intros W LB m m' H a Ha HW _. apply H.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_small by lia. exact HW.
Qed.

Lemma keep_transA : forall W LB (m1 m2 m3 : word -> option byte),
  FrameA.fk_keep_out W LB m1 m2 -> FrameA.fk_keep_out W LB m2 m3 -> FrameA.fk_keep_out W LB m1 m3.
Proof. intros W LB m1 m2 m3 H1 H2 a Ha HW HL. rewrite (H2 a Ha HW HL). exact (H1 a Ha HW HL). Qed.

Lemma keep_widenA : forall W W' LB (m m' : word -> option byte), FrameA.fk_keep_out W LB m m' ->
  (forall x, in_franges W x -> in_franges W' x) -> FrameA.fk_keep_out W' LB m m'.
Proof. intros W W' LB m m' H HW a Ha HW' HL. apply (H a Ha); [intros X; exact (HW' (HW a X)) | exact HL]. Qed.

End FXG.
