(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section Locale.
Context {rc : runConstT}.

Lemma no_catalogue RNG (Q : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 ptr a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) :
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall m', munch [(bv_unsigned sp - 16,bv_unsigned sp)]%Z m m' -> wmono asegs m m' -> mem_inv asegs m' ->
    stk asegs m' lo (bv_unsigned sp) ->
    evtF asegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 ptr (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 ptr (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrAUS.f___lctrans_impl) fc None m (seg_rom asegs)).
Proof.
  intros MI ST LO HIGH IMG RANGE K.
  pose proof (munch_refl [(bv_unsigned sp - 16,bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  unfold KHIGH in HIGH. carve_frame 16%nat ST.
  do 5 zstep. if_true. zstep. zstep. if_false. zstep.
  do 5 zstep. release_frame FR ST (bv_unsigned sp).
  eapply K; eassumption.
Qed.
End Locale.
