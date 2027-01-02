(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderFirstA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition flag_return : Z := addr! (AddrAUS.f_dsl_step+0x215c).
Section Branch.
Context {rc:runConstT}.
Variables (R:footprint)(Q:machine_state->Prop)(sp hb:Z)(m:mem)(fr:bvmap 5 word)(fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word).
Lemma select (old:word) : 0<=hb<2^64 -> 0<=sp -> sp+96<=2^64 -> sp mod 8=0 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m (sp+88) [C8 old] -> rng R (sp+88) 8 ->
 (hb=0 -> evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz hb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
 (hb<>0 -> forall mx, munch [(sp+88,sp+96)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
  rw_cells psegsAUS mx (sp+88) [C8 x27] -> evtFA psegsAUS R Q (MS (mkR (wz flag_return) x2 x3 x4 x5 x6 x7 x8 (wz sp) x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_flag) fc None mx (seg_rom psegsAUS))) -> evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz hb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz DefHeaderFirstA.returned) fc None m (seg_rom psegsAUS)).
Proof.
 intros bound low high align mi old_cell zone null live. unfold DefHeaderFirstA.returned,flag_return,SAU_DEPI in *.
 zstep. destruct (Z.eq_dec hb 0) as [empty|filled].
 - subst hb. brF_f B0. zstep. exact (null eq_refl).
 - brF_t B0. try clear B0.
   pose proof (munch_refl [(sp+88,sp+96)] m) as written. pose proof (wmono_refl psegsAUS m) as mono.
   do 4 zstep. eapply live;first [exact filled|eassumption].
Qed.
End Branch.
