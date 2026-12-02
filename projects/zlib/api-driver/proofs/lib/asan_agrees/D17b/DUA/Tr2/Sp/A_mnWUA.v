(*                           (             ,                   /       ,            1.c /    ): the r2 ASan
   (               ) edition of tree T's                       (                       , replay 0), by                 the
       rename map (D17b.AsanW -> D17b.DUA.Tr2.AsanW; D17b.D6A -> D17b.DUA.Tr2.D6A; D17b.DslSpec.{PenvA, ArmStmtA,
   SpineStmtA} -> D17b.DUA.Tr2; the image layer's D17b.DUA modules at their r2 D17b.DUA.Tr2 homes; tree T's D17b.DUA.Sp
   texts at D17b.DUA.Tr2.Sp; main's code constants from my r2 Sp/A_mnPcA). Statements and proofs otherwise word for word;
   image values by symbol plus offset (any change is named below). "Word for word" is a SOURCE fact only, not a compiled statement-SAME claim: tree T's
   world does not load beside r2's (            /        rule). The tree T header follows. *)
(* reloc14 5cb3a5a908fc19b3f7089749d40d05c7 *)
(*        (J2-W, main() on ASan, machine segments r0,           ): two pieces of cli.c's main on the set-16 dsl ASan
   image in the footprint form (evtF over RNG):
   - A_mn_usage_call (        .. the fprintf trampoline): a0 = stderr through its GOT slot and the stderr const,
     a2 = argv[0], a1 = the usage format, jal fprintf (ra        );
   - A_mn_epi (        .. exit's entry): a0 = s0, the nine restores, sp += 80, ret to A_mnPcA.ARA, whose one
     instruction is __libc_start_main's `jal exit`. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_mnW0A A_mnDiagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: StepF's zstep and the evtF branch tactics *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_MN_FPR_RA : Z := A_mnPcA.AMAIN + 0x1b4.   (*        :         *)
Definition A_MN_EPI : Z := A_mnPcA.AMAIN + 0x1fc.      (*        : mv a0,s0; the restores; ret *)
Definition A_GOT_STDERR : Z := AddrA.a_main_1.           (* .got: &stderr *)
Definition A_STDERR_CONST : Z := AddrA.d_stderr.          (* stderr = &__stderr_FILE *)

(** the usage diagnostic's call: fprintf(stderr, "usage: %s INPUT\n", argv[0]) *)
Lemma A_mn_usage_call : forall (RNG : footprint) (Q : machine_state -> Prop) (usp p0 : Z)
    (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  rw_cells psegs m A_GOT_STDERR [C8 (wz A_STDERR_CONST)] -> rw_cells psegs m A_STDERR_CONST [C8 (wz RSTDERR)] ->
  rw_cells psegs m (usp + 8) [C8 (wz p0)] -> 0 <= usp -> usp + 16 <= 2 ^ 47 ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (usp + 8) 8 ->
  evtF psegs RNG Q (MS (mkR (wz A_MN_FPR_RA) (wz (usp + -128)) gp tp t0 t1 t2 s0 s1 (wz RSTDERR) (wz A_FMT_USAGE) (wz p0)
                            a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz AddrA.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegs)) ->
  evtF psegs RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 s0 s1 a0 (wz (usp + 8)) a2
                            a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_MN_USAGE) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros GOT SC AV U0 U1 RIMG RAV K.
  unfold A_MN_USAGE, A_MN_FPR_RA, A_GOT_STDERR, A_STDERR_CONST, A_FMT_USAGE, A_mnPcA.AMAIN in *.
  do 7 zstep.
  exact K.
Qed.

(** main's epilogue from         and ARA's `jal exit`: a0 = s0, the saved registers back, sp = usp - 48 *)
Lemma A_mn_epi : forall (RNG : footprint) (Q : machine_state -> Prop) (usp lo : Z) (j8 : list byte)
    (v0 v1 v2 v3 v4 v5 v6 v7 : word)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  rw_cells psegs m (usp + -128) [CB 8 j8; C8 v7; C8 v6; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 (wz A_mnPcA.ARA)] ->
  stk psegs m lo (usp + -128) -> lo <= usp - 128 -> AddrA.img_hi <= lo -> usp <= 2 ^ 47 ->
  rng RNG lo (usp + -48 - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
  (stk psegs m lo (usp + -48) ->
   evtF psegs RNG Q (MS (mkR (wz (A_mnPcA.ARA + 4)) (wz (usp + -48)) gp tp t0 t1 t2 v0 v1 s0 a1 a2
                             a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz AddrA.f_exit) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 s0 s1 a0 a1 a2
                            a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_MN_EPI) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR ST LO LOI SPB RSTK RIMG K.
  unfold A_MN_EPI, A_mnPcA.AMAIN, A_mnPcA.ARA in *.
  do 10 zstep.
  zstep. release_frame FR ST (usp + -48).
  zstep. zstep.
  exact (K ST).
Qed.
