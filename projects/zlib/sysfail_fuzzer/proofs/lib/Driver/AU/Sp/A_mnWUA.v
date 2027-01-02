(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnDiagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_MN_FPR_RA : Z := A_mnPcA.AMAIN + 0x1b4.    
Definition A_MN_EPI : Z := A_mnPcA.AMAIN + 0x1fc.       
Definition A_GOT_STDERR : Z := AddrAUS.a_main_1.            
Definition A_STDERR_CONST : Z := AddrAUS.d_stderr.           

 
Lemma A_mn_usage_call : forall (RNG : footprint) (Q : machine_state -> Prop) (usp p0 : Z)
    (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  rw_cells psegsAUS m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] -> rw_cells psegsAUS m A_STDERR_CONST [C8 (wz RSTDERR)] ->
  rw_cells psegsAUS m (usp + 8) [C8 (wz p0)] -> 0 <= usp -> usp + 16 <= 2 ^ 47 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (usp + 8) 8 ->
  evtF psegsAUS RNG Q (MS (mkR (wz A_MN_FPR_RA) (wz (usp + -128)) gp tp t0 t1 t2 s0 s1 (wz RSTDERR) (wz A_FMT_USAGE) (wz p0)
                            a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz AddrAUS.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 s0 s1 a0 (wz (usp + 8)) a2
                            a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_MN_USAGE) fc None m (seg_rom psegsAUS)).
Proof.
  intros until m. intros GOT SC AV U0 U1 RIMG RAV K.
  unfold A_MN_USAGE, A_MN_FPR_RA, A_GOT_STDERR, A_STDERR_CONST, A_FMT_USAGE, A_mnPcA.AMAIN in *.
  do 7 zstep.
  exact K.
Qed.

 
Lemma A_mn_epi : forall (RNG : footprint) (Q : machine_state -> Prop) (usp lo : Z) (j8 : list byte)
    (v0 v1 v2 v3 v4 v5 v6 v7 : word)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  rw_cells psegsAUS m (usp + -128) [CB 8 j8; C8 v7; C8 v6; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 (wz A_mnPcA.ARA)] ->
  stk psegsAUS m lo (usp + -128) -> lo <= usp - 128 -> AddrAUS.img_hi <= lo -> usp <= 2 ^ 47 ->
  rng RNG lo (usp + -48 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (stk psegsAUS m lo (usp + -48) ->
   evtF psegsAUS RNG Q (MS (mkR (wz (A_mnPcA.ARA + 4)) (wz (usp + -48)) gp tp t0 t1 t2 v0 v1 s0 a1 a2
                             a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz AddrAUS.f_exit) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 s0 s1 a0 a1 a2
                            a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_MN_EPI) fc None m (seg_rom psegsAUS)).
Proof.
  intros until m. intros FR ST LO LOI SPB RSTK RIMG K.
  unfold A_MN_EPI, A_mnPcA.AMAIN, A_mnPcA.ARA in *.
  do 10 zstep.
  zstep. release_frame FR ST (usp + -48).
  zstep. zstep.
  exact (K ST).
Qed.
