(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require InputByteModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Module U:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Local Open Scope Z_scope.
Lemma bind hp pay cfg (d:DS) c (s:PStateA) {B} (k:N -> DS -> Monad.M PStateA (B*DS)) :
 vm_rel hp pay cfg d c -> vm_wf d ->
 DslMonad.bindD (DslPrimD.dsl_choice 256) k d s =
 k (Z.to_N (U.u8_val c (to_bytes(d_prog d)))) (sd_pc d (U.u8_pc c)) s.
Proof.
 intros rel wf. unfold DslMonad.bindD,mbind.
 rewrite (InputByteModel.choice_model hp 256 d c pay cfg s rel wf ltac:(discriminate)).
 rewrite N.mod_small by (pose proof (U.u8_val_range c (to_bytes(d_prog d)));lia).
 reflexivity.
Qed.
