(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_iprwStmt.v (b5 (                ), seat of             ,           ), handed in in
                      NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*         (ASan arm 19 [inf_prime], r0           ,          ): the whole-call statement of inflatePrime as arm 19
   (OP_INF_PRIME) makes it on the S17 dsl ASan image, the ASan twin of ZiStmtDU.inflatePrime_stmtU, in        's
   A_irwStmt PURE-call form (evtF over the caller's RNG; zi_preA / zi_apartA / zi_fpA / zi_retA, word for word as
   inflateReset_stmtA uses them), over pc-inflate's ZiRepA.srep_infA.
   THE MODEL: InflateApi2.inflatePrime_m ist bits value = (ist', rc). inflatePrime writes the state's hold / bits only
   (pc-inflate's machine piece A_primeStmt.aprA: hold at S + 96, bits at S + 104), never the z_stream, so the post keeps
   the stream [z] and changes only memory in the stream's intervals and the stack below sp. Its frame is 16 bytes and it
   calls nothing (aprA's munch [(sp - 16, sp)]).
   Statement only. Its proof composes aprA (A_primeF) with srep_infA's state cells; arm 19's proof takes it as a Section
   hypothesis, as arm 15 takes inflateReset_stmtA. *)
(* Modified by Theorem Labs, 2026-12. Share the stream return conditions. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Result.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_primeStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the stack inflatePrime uses below its sp: its own 16-byte frame (aprA) *)
Definition IPR_STACK_A : Z := 16.

Section IprwStmt.
  Context {rc : runConstT}.

  (** inflatePrime(strm = pv, bits, value), OP_INF_PRIME: THE MODEL InflateApi2.inflatePrime_m ist bits value =
      (ist', rc); bits / value as dsl.c passes them (sign-extended ints) *)
  Definition inflatePrime_stmtA : Prop :=
    forall (RNG : footprint) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv bits value : Z) (z : zstrm) (ist : inflate_state),
      ZiRepA.srep_infA m L HA pv z ist -> A_irwStmt.zi_preA m lo sp ra fc IPR_STACK_A ->
      A_irwStmt.zi_apartA L pv ist lo sp -> A_irwStmt.zi_fpA RNG m L pv ist sp IPR_STACK_A ->
      -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      evtF psegs RNG
        (Result.update (InflateApi2.inflatePrime_m ist bits value)
           (A_irwStmt.zi_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (A_irwStmt.strm_ivlsIA L pv ist) IPR_STACK_A m)
           (fun n => ZiRepA.srep_infA n L HA pv z))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz bits) (wz value) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz A_primeStmt.A_IPR) fc None m (seg_rom psegs)).
End IprwStmt.
