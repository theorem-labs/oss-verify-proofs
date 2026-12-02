(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnW0A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnDiagA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_mnWUA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_MN_STAGE : Z := AddrAUS.d_read_stage.    
Definition A_MN_OPEN_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x40).
Definition A_MN_OPEN : Z := Eval vm_compute in (AddrAUS.f_open).
Definition A_MN_M1_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x54).
Definition A_MN_READ : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0xcc).
Definition A_MN_RD_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0xe8).
Definition A_MN_READ_TR : Z := AddrAUS.f___interceptor_trampoline_read.
Definition A_MN_COPY : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x70).
Definition A_MN_MC1_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x80).
Definition A_MN_GROW : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x94).
Definition A_MN_M2_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0xa8).
Definition A_MN_MC2_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0xc4).
Definition A_MN_MEMCPY_TR : Z := AddrAUS.f___interceptor_trampoline_memcpy.
Definition A_MN_DONE : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0xf4).
Definition A_MN_CLOSE : Z := Eval vm_compute in (AddrAUS.f_close).
Definition A_MN_CL_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0xfc).
Definition A_MN_EOPEN : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x290).
Definition A_MN_EREAD : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x22c).
Definition A_MN_EBIG : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x248).
Definition A_MN_ETAIL : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x264).
Definition A_MN_EXIT_RA : Z := Eval vm_compute in (A_mnPcA.AMAIN + 0x290).

 
Definition mn_want (cap len : Z) : Z := if 65536 <? cap - len then 65536 else cap - len.

 
Ltac brz :=
  try lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      first [ if_true | if_false
            | let KC := fresh "KC" in
              destruct c eqn:KC; cbv iota;
              first [ (zify_cond KC; rewrite ?unsigned_lit in KC by lia; try (exfalso; lia)) | idtac ] ]
  end.

Section Segs.
  Variables (RNG : footprint) (Q : machine_state -> Prop) (usp : Z) (gp tp : word) (F : bvmap 5 word) (fc : bv 32).
  Hypothesis USP : HIGHMEM_LO <= usp - 128 /\ usp + 192 <= 2 ^ 47.
  Local Notation SP := (wz (usp + -128)).

   
  Lemma A_mn_r0 : forall (P1 : Z) (ra t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    rw_cells psegsAUS m (usp + 16) [C8 (wz P1)] -> rng RNG (usp + 16) 8 ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_OPEN_RA) SP gp tp t0 t1 t2 s0 s1 (wz P1) (wz 0) a2 a3 a4 a5 a6 a7
                              (wz P1) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_OPEN) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 (wz (usp + 8)) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_ARGV) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros AV RAV K. destruct USP as [U0 U1]. unfold HIGHMEM_LO in U0.
    unfold A_MN_ARGV, A_MN_OPEN_RA, A_MN_OPEN, A_mnPcA.AMAIN in *.
    do 4 zstep. exact K.
  Qed.

   
  Lemma A_mn_r1e : forall (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_EOPEN) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_OPEN_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros K. unfold A_MN_OPEN_RA, A_MN_EOPEN in *.
    zstep. brz. exact K.
  Qed.

   
  Lemma A_mn_r1m : forall (fd : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    3 <= fd <= 4096 ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_M1_RA) SP gp tp t0 t1 t2 s0 s1 (wz 65536) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 (wz fd) (wz 65536) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_SYM) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_OPEN_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros FD K.
    unfold A_MN_OPEN_RA, A_MN_M1_RA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_SYM in *.
    zstep. brz. do 4 zstep. exact K.
  Qed.

   
  Lemma A_mn_r2 : forall (A : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 < A < 2 ^ 47 ->
    (forall a0' : word,
       evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0' a1 a2 a3 a4 a5 a6 a7
                                 s2 (wz 0) s4 (wz 65536) (wz A_MN_STAGE) (wz A) s8 s9 s10 s11 t3 t4 t5 t6)
                            F (wz A_MN_READ) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 (wz 65536) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_M1_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros HA K. unfold A_MN_M1_RA, A_MN_READ, A_MN_STAGE in *.
    zstep. brz. do 4 zstep. zstep. brz. do 2 zstep. apply K.
  Qed.

   
  Lemma A_mn_r3 : forall (A len fd cap : Z) (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 <= len < cap -> cap <= 2 ^ 27 ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_RD_RA) SP gp tp t0 t1 t2 s0 (wz A) (wz fd) (wz A_MN_STAGE) (wz (mn_want cap len))
                              a3 a4 a5 a6 a7 s2 (wz len) (wz fd) (wz cap) (wz A_MN_STAGE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_READ_TR) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz len) (wz fd) (wz cap) (wz A_MN_STAGE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_READ) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros HL HC K. unfold A_MN_READ, A_MN_RD_RA, A_MN_READ_TR in *.
    zstep. zstep. zstep. brz.
    -  
      assert (E : mn_want cap len = cap - len) by (unfold mn_want; destruct (Z.ltb_spec 65536 (cap - len)); lia).
      rewrite E in K. do 3 zstep. apply K.
    -  
      assert (E : mn_want cap len = 65536) by (unfold mn_want; destruct (Z.ltb_spec 65536 (cap - len)); lia).
      rewrite E in K. zstep. do 3 zstep. apply K.
  Qed.

   
  Lemma A_mn_r4e : forall (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_EREAD) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_RD_RA) fc None m (seg_rom psegsAUS)).
  Proof. intros until m. intros K. unfold A_MN_RD_RA, A_MN_EREAD in *. zstep. brz. exact K. Qed.

   
  Lemma A_mn_r4d : forall (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 (wz 0) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_DONE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_RD_RA) fc None m (seg_rom psegsAUS)).
  Proof. intros until m. intros K. unfold A_MN_RD_RA, A_MN_DONE in *. zstep. brz. zstep. zstep. brz. exact K. Qed.

   
  Lemma A_mn_r4c : forall (n : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    1 <= n <= 65536 ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 (wz n) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_COPY) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_RD_RA) fc None m (seg_rom psegsAUS)).
  Proof. intros until m. intros HN K. unfold A_MN_RD_RA, A_MN_COPY in *. zstep. brz. zstep. zstep. brz. exact K. Qed.

   
  Lemma A_mn_r5 : forall (A len n : Z) (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 <= A -> 0 <= len -> A + len < 2 ^ 47 -> 0 <= n <= 65536 ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_MC1_RA) SP gp tp t0 t1 t2 s0 (wz A) (wz (A + len)) (wz A_MN_STAGE) (wz n)
                              a3 a4 a5 a6 a7 s2 (wz len) s4 s5 (wz A_MN_STAGE) (wz n) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_MEMCPY_TR) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz len) s4 s5 (wz A_MN_STAGE) (wz n) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_COPY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros HA HL HAL HN K. unfold A_MN_COPY, A_MN_MC1_RA, A_MN_MEMCPY_TR in *.
    do 4 zstep. exact K.
  Qed.

   
  Lemma A_mn_r6g : forall (A len n cap : Z) (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 <= len -> 0 <= n -> len + n = cap -> cap <= 2 ^ 27 ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz cap) s4 (wz cap) s6 (wz A) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_GROW) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz len) s4 (wz cap) s6 (wz n) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_MC1_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros HL HN HC HC2 K. unfold A_MN_MC1_RA, A_MN_GROW in *.
    zstep. replace (n + len) with cap by lia. zstep. zstep. brz. exact K.
  Qed.

   
  Lemma A_mn_r6r : forall (A len n cap : Z) (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 <= len -> 0 <= n -> len + n < cap -> cap <= 2 ^ 27 ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz (len + n)) s4 (wz cap) s6 (wz A) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_READ) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 (wz A) a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz len) s4 (wz cap) s6 (wz n) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_MC1_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros HL HN HC HC2 K. unfold A_MN_MC1_RA, A_MN_READ in *.
    zstep. replace (n + len) with (len + n) by lia. zstep. zstep. brz. zstep. zstep. exact K.
  Qed.

   
  Lemma A_mn_r7t : forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    (forall a0' : word,
       evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7
                                 s2 (wz (2 ^ 26)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                            F (wz A_MN_EBIG) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz (2 ^ 26)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_GROW) fc None m (seg_rom psegsAUS)).
  Proof. intros until m. intros K. unfold A_MN_GROW, A_MN_EBIG in *. zstep. zstep. brz. apply K. Qed.

   
  Lemma A_mn_r7m : forall (cap : Z) (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    1 <= cap < 2 ^ 26 ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_M2_RA) SP gp tp t0 t1 t2 s0 s1 (wz (2 * cap)) a1 a2 a3 a4 a5 a6 a7
                              s2 (wz cap) s4 (wz (2 * cap)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_SYM) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 (wz cap) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_GROW) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros HC K.
    unfold A_MN_GROW, A_MN_M2_RA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_SYM in *.
    zstep. zstep.
    replace (Z.shiftr cap 26) with 0 by (rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia).
    brz. do 3 zstep. exact K.
  Qed.

   
  Lemma A_mn_r8 : forall (A A' cap : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    0 < A' < 2 ^ 47 -> 1 <= cap < 2 ^ 26 ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_MC2_RA) SP gp tp t0 t1 t2 s0 (wz A') (wz A') (wz A) (wz cap) a3 a4 a5 a6 a7
                              s2 (wz cap) s4 s5 s6 (wz A) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_MEMCPY_TR) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 (wz A') a1 a2 a3 a4 a5 a6 a7
                              s2 (wz cap) s4 s5 s6 (wz A) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_M2_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros HA HC K. unfold A_MN_M2_RA, A_MN_MC2_RA, A_MN_MEMCPY_TR in *.
    zstep. brz. zstep. zstep. brz. do 4 zstep. exact K.
  Qed.

   
  Lemma A_mn_r9 : forall (A : Z) (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_READ) SP gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 (wz A) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 (wz A) s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_MC2_RA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros K.
    unfold A_MN_MC2_RA, A_MN_READ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_SYM in *.
    do 2 zstep. exact K.
  Qed.

   
  Lemma A_mn_r10 : forall (fd : Z) (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_CL_RA) SP gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 (wz fd) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_CLOSE) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 (wz fd) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_DONE) fc None m (seg_rom psegsAUS)).
  Proof. intros until m. intros K. unfold A_MN_DONE, A_MN_CL_RA, A_MN_CLOSE in *. do 2 zstep. exact K. Qed.

   
  Lemma A_mn_eopen : forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    rw_cells psegsAUS m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] -> rw_cells psegsAUS m A_STDERR_CONST [C8 (wz RSTDERR)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_ETAIL) SP gp tp t0 t1 t2 s0 s1 (wz RSTDERR) (wz A_FMT_OPEN) s2
                              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz AddrAUS.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_EOPEN) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros GOT SC RIMG K.
    unfold A_MN_EOPEN, A_MN_ETAIL, A_GOT_STDERR, A_STDERR_CONST, A_FMT_OPEN in *.
    do 9 zstep. exact K.
  Qed.

  Lemma A_mn_eread : forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    rw_cells psegsAUS m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] -> rw_cells psegsAUS m A_STDERR_CONST [C8 (wz RSTDERR)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_ETAIL) SP gp tp t0 t1 t2 s0 s1 (wz RSTDERR) (wz A_FMT_READ) s2
                              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz AddrAUS.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_EREAD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros GOT SC RIMG K.
    unfold A_MN_EREAD, A_MN_ETAIL, A_GOT_STDERR, A_STDERR_CONST, A_FMT_READ in *.
    do 8 zstep. exact K.
  Qed.

  Lemma A_mn_ebig : forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    rw_cells psegsAUS m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] -> rw_cells psegsAUS m A_STDERR_CONST [C8 (wz RSTDERR)] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_ETAIL) SP gp tp t0 t1 t2 s0 s1 (wz RSTDERR) (wz A_FMT_BIG) (wz 67108864)
                              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz AddrAUS.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_EBIG) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until m. intros GOT SC RIMG K.
    unfold A_MN_EBIG, A_MN_ETAIL, A_GOT_STDERR, A_STDERR_CONST, A_FMT_BIG in *.
    do 7 zstep. exact K.
  Qed.

   
  Lemma A_mn_etail : forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (m : word -> option byte),
    evtF psegsAUS RNG Q (MS (mkR (wz A_MN_EXIT_RA) SP gp tp t0 t1 t2 s0 s1 (wz 2) a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz AddrAUS.f_exit) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR ra SP gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz A_MN_ETAIL) fc None m (seg_rom psegsAUS)).
  Proof. intros until m. intros K. unfold A_MN_ETAIL, A_MN_EXIT_RA in *. do 3 zstep. exact K. Qed.
End Segs.
