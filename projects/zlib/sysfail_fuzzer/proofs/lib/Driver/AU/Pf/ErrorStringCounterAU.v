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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.

Section Counter.
Context {rc : runConstT}.
#[local] Abbreviation CNT := (ABase.ATP + 16)%Z.
#[local] Abbreviation TP := (Z_to_bv 64 ABase.ATP).
#[local] Abbreviation OFFSET := AddrAUS.a__ZN6__lsan19DisableInThisThreadEv_1.

Lemma increment RNG (Q : machine_state -> Prop)
    (ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) :
  mem_inv asegs m -> rw_cells asegs m OFFSET [C8 (Z_to_bv 64 16)] ->
  rw_cells asegs m CNT [C4 (Z_to_bv 64 0)] -> rng_aimg RNG -> rng RNG CNT 4 ->
  (forall m', munch [(CNT,CNT+4)]%Z m m' -> wmono asegs m m' -> mem_inv asegs m' ->
   rw_cells asegs m' CNT [C4 (Z_to_bv 64 1)] ->
   evtF asegs RNG Q (MS (mkR ra sp gp TP t0 t1 t2 s0 s1 (Z_to_bv 64 CNT) (Z_to_bv 64 1) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG Q (MS (mkR ra sp gp TP t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrAUS.f__ZN6__lsan19DisableInThisThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros MI OFF CT IMG RC K.
  pose proof (munch_refl [(CNT,CNT+4)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  do 3 zstep. replace (16 + ABase.ATP)%Z with CNT by lia. do 4 zstep. apply K; assumption.
Qed.

Lemma decrement RNG (Q : machine_state -> Prop)
    (ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) :
  mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rw_cells asegs m OFFSET [C8 (Z_to_bv 64 16)] ->
  rw_cells asegs m CNT [C4 (Z_to_bv 64 1)] -> rng_aimg RNG -> rng RNG CNT 4 -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall m', munch [(bv_unsigned sp-16,bv_unsigned sp);(CNT,CNT+4)]%Z m m' ->
    wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
    rw_cells asegs m' CNT [C4 (Z_to_bv 64 0)] ->
    evtF asegs RNG Q (MS (mkR ra sp gp TP t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG Q (MS (mkR ra sp gp TP t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrAUS.f__ZN6__lsan18EnableInThisThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros MI ST LO HIGH OFF CT IMG RC RANGE K.
  pose proof (munch_refl [(bv_unsigned sp-16,bv_unsigned sp);(CNT,CNT+4)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  assert (SEP : (CNT + 4 <= lo)%Z) by (transitivity KHIGH; [apply Z.leb_le; reflexivity | exact HIGH]).
  unfold KHIGH in HIGH. carve_frame 16%nat ST.
  do 6 zstep. replace (16 + ABase.ATP)%Z with CNT by lia. do 2 zstep. if_false. do 6 zstep. release_frame FR ST (bv_unsigned sp).
  apply K; assumption.
Qed.
End Counter.
