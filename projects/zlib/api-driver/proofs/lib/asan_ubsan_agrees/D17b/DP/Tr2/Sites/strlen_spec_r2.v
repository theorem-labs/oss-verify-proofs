(*                           SITE strlen_spec_r2 (RULING R3), from 11-15 D17b/DP/Pf/F_strlen.v l.122 (strlen_spec; its post
   strlen_post), carried to r2. r2 plain pin: musl strlen at AddrP.f_strlen of the r2 table (w2 AddrP md5         ); the w2 text
   of F_strlen.v (md5             , symbol + offset only) compiles as the r2 walk on          over the r2 image (       round l1a).
   Statement unchanged; only the post is renamed strlen_post -> strlen_post_r2 so this file needs no unbuilt module.
   Use as a Section Hypothesis named strlen_spec_r2 : strlen_spec_r2_stmt. Proof: sites/strlen_spec_r2_proof.v (      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
Import ListNotations.
Open Scope bv_scope.

(** strlen returns: a0 = the length, the other callee-saved / argument registers as given, memory unchanged in content
    (munch [] = no cell outside the empty footprint changes), the string and its slack still in place. *)
Definition strlen_post_r2 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (str slack : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length str))) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ bytes_at psegs m' (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack).

(** strlen(a0): the bytes at a0 are str, a NUL, then slack up to the next multiple of 8 (musl reads whole aligned words). *)
Definition strlen_spec_r2_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str slack : list byte),
  bytes_at psegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  mem_inv psegs m ->
  evt psegs (strlen_post_r2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 str slack m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_strlen) fc None m (seg_rom psegs)).
