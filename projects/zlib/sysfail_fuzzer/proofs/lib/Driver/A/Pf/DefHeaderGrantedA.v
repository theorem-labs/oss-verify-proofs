(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderFirstA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition flag_return : Z := addr! (AddrAS.f_dsl_step+0x53bc).
Section Branch.
Context {rc:runConstT}.
Variables (R:footprint)(Q:machine_state->Prop)(sp hb:Z)(m:mem)(fr:bvmap 5 word)(fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word).
Lemma select : 0<=hb<2^64 -> (hb=0 -> evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz hb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
 (hb<>0 -> evtFA psegsAS R Q (MS (mkR (wz flag_return) x2 x3 x4 x5 x6 x7 x8 (wz sp) x20 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAS.f_dsl_flag) fc None m (seg_rom psegsAS))) -> evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz hb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz DefHeaderFirstA.returned) fc None m (seg_rom psegsAS)).
Proof.
 intros bound null live. unfold DefHeaderFirstA.returned,flag_return,SA_DEPI in *.
 zstep. destruct (Z.eq_dec hb 0) as [empty|filled].
 - subst hb. brF_t0 B0. exact (null eq_refl).
 - brF_f B0. try clear B0. specialize (live filled). zrun_toA live.
Qed.
End Branch.
