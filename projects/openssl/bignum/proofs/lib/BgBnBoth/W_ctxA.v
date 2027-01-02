(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.openssl.bignum.lib.BgLib Require Import ImageBgA.

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.openssl.bignum.lib.Lib Require Import Tac ZBridge RzCPS. 
From OSSVerify.Proofs.openssl.bignum.lib.Malloc Require Import MallocRep MallocBlocks Malloc_iface.
From OSSVerify.Proofs.openssl.bignum.lib.Spec Require Import Malloc Prog BnBase BnModel BnTree BnInv BnSpecs BnMInv.
From OSSVerify.Proofs.openssl.bignum.lib.A Require Import Shadow.
From OSSVerify.Proofs.openssl.bignum.lib.BgB Require Import Layout R_unwind_chain RT_iface RT_client_kit D_defs I_lkit.
From OSSVerify.Proofs.openssl.bignum.lib.BnW Require Import BnTac BnMem.
From OSSVerify.Proofs.openssl.bignum.lib.BnP Require Import BnKit BnKit2 BnArr.
From OSSVerify.Proofs.openssl.bignum.lib.BgBnP Require W_ctx.
From OSSVerify.Proofs.openssl.bignum.lib.BnBoth Require Import UbKit.
From OSSVerify.Proofs.openssl.bignum.lib Require Import BnAsan.AsKit BnBoth.AsLoop.
From OSSVerify.Proofs.openssl.bignum.lib.BgBnBoth Require Import LibKitA ARun BnHeapA BnRepDefs BnRepA BnRepX ImplA BnIfaceA UnwindA EdgesA AsStruct RtCallA W_cryptoA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Definition ub_kind (pc : Z) : Z :=
  match pc with
  | 2258576 => 2
  | 2258580 => 1
  | 2258584 => 2
  | 2258660 => 2
  | 2258912 => 1
  | 2258916 => 1
  | 2258920 => 2
  | 2259040 => 2
  | 2259044 => 1
  | 2259048 => 1
  | 2259052 => 1
  | 2259056 => 2
  | 2259060 => 2
  | 2259064 => 1
  | 2259068 => 2
  | 2259156 => 2
  | 2259460 => 1
  | 2259464 => 2
  | 2259512 => 2
  | 2259600 => 2
  | 2259604 => 1
  | 2259608 => 1
  | 2259612 => 1
  | 2259616 => 2
  | 2259620 => 2
  | 2259624 => 1
  | 2259628 => 2
  | 2259764 => 2
  | 2259768 => 1
  | 2259772 => 2
  | _ => 0
  end%Z.
Ltac ub := repeat (ub1 ub_kind).
Local Ltac ub_unfold ::= unfold BnHeapA.ACEIL in *.
Open Scope Z_scope.

Definition BN_CTX_START : Z := 0x227654.
Definition BN_CTX_START_STACK : Z := 112 + CRYPTO_MALLOC_ARRAY_STACK.

Section WithRT.
Context {AR : ARun} {UK : UnwindKit} {BE : BnEdges}.
Local Notation RT := (@ar_RT AR).
Local Notation AF := (@ar_AF AR).
Local Notation PMc := (@ar_PMc AR).
Local Notation ACEIL := (@BnHeapA.ACEIL AR).
Local Notation AHEAP := (@BnHeapA.AHEAP AR).
Local Notation E_cs_marr := (E_BN_CTX_start_2275d0 : uk_call BN_CTX_START 0x2277b8 CRYPTO_MALLOC_ARRAY).
Local Notation E_cs_free := (E_BN_CTX_start_227630 : uk_call BN_CTX_START 0x227818 CRYPTO_FREE).

Definition BN_CTX_END : Z := 0x2279f0.
Definition BN_CTX_END_STACK : Z := 16.

End WithRT.
