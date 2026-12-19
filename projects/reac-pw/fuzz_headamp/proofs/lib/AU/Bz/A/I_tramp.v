From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib Require A.Bz.BvWfKernel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib Require Import A.Bz.Lib.Tac AU.Bz.Lib.ImageA A.Bz.Lib.SysStep.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib Require Import A.Bz.Lib.StoreFast.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib Require Import A.Bz.P.Str_tac A.Bz.P.Startup_glue.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* Each exported wrapper symbol is a one-instruction trampoline, a jump to the interceptor body. *)

Definition tramp_step (from to : Z) : Prop :=
  forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte),
  evt asegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 to) fc None m (seg_rom asegs)) ->
  evt asegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 from) fc None m (seg_rom asegs)).

Ltac tramp_proof := unfold tramp_step; intros; lstep; assumption.

Lemma tramp_strlen : tramp_step 0x41c18 0x41cac. Proof. tramp_proof. Qed.
Lemma tramp_strnlen : tramp_step 0x41c1c 0x41f40. Proof. tramp_proof. Qed.
Lemma tramp_memchr : tramp_step 0x41c30 0x43918. Proof. tramp_proof. Qed.
Lemma tramp_memcpy : tramp_step 0x51d88 0x52758. Proof. tramp_proof. Qed.
Lemma tramp_strncmp : tramp_step 0x41c24 0x4270c. Proof. tramp_proof. Qed.
Lemma tramp_memcmp : tramp_step 0x41c2c 0x4385c. Proof. tramp_proof. Qed.
Lemma tramp_memset : tramp_step 0x51d84 0x52468. Proof. tramp_proof. Qed.
Lemma tramp_strtol : tramp_step 0x41ca8 0x47ad8. Proof. tramp_proof. Qed.
