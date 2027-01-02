(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
From OSSVerify.Proofs.openssl.ct.lib.CtLib Require Import ImageCt.
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Fpu Sem.
From OSSVerify.Proofs.openssl.ct.lib.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Frame Cells Step Mem.
From OSSVerify.Proofs.openssl.ct.lib.Malloc Require Import MallocRep MallocBlocks Malloc_iface.
From OSSVerify.Proofs.openssl.ct.lib.CtMallocP Require Import RMallocRep RMallocTree RMalloc_iface RAligned_iface.
From OSSVerify.Proofs.openssl.ct.lib.Spec Require Import Prelim STree Malloc Monad Prog LibProg ProgG CtSizes CtWire CtTime.
From OSSVerify.Proofs.openssl.ct.lib.CtP Require Import Layout Lib_iface Lib_kit Printf_lib F_vsnprintf.
From OSSVerify.Proofs.openssl.ct.lib Require Import CtBnU.BnKit CtBnP.BnHeap CtBnP.BnRep CtBnP.W_crypto.
From OSSVerify.Proofs.openssl.ct.lib.CtHXP Require Import HxpFacts.
From OSSVerify.Proofs.openssl.ct.lib Require Import CtRepU.ApCells CtRepP.ApRepDefs CtRepP.ApWalkTac CtRepP.W_bio_push CtRepP.W_bio_write CtRepP.W_bio_printf CtRepP.W_asn1_string CtRepP.W_crypto_realloc.
From OSSVerify.Proofs.openssl.ct.lib.CtPrnP Require Import PrnTimeIface.
From OSSVerify.Proofs.openssl.ct.lib.CtTimeP Require Import W_time_from_tm W_gentime_adj W_crypto_realloc3 W_asn1_string_copy W_time_to_tm_A
     W_gentime_set_string W_time_print.
From OSSVerify.Proofs.openssl.ct.lib.Lib Require Import Ceiling.
From OSSVerify.Proofs.openssl.ct.lib.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition TIME_STACK : Z := 8464.

Lemma TIME_STACK_adj : TIME_STACK = GENTIME_ADJ_STACK. Proof. reflexivity. Qed.
Lemma TIME_STACK_setstr : GENTIME_SETSTR_STACK <= TIME_STACK. Proof. cbv. discriminate. Qed.
Lemma TIME_STACK_print : GENTIME_PRINT_STACK <= TIME_STACK. Proof. cbv. discriminate. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem time_adj_ok : rmalloc_stmt -> gentime_adj_ok_stmt TIME_STACK.
Proof. intros HM. rewrite TIME_STACK_adj. exact (gentime_adj_ok HM). Qed.

Theorem time_adj_fail : gentime_adj_fail_stmt TIME_STACK.
Proof. rewrite TIME_STACK_adj. exact gentime_adj_fail. Qed.

Theorem time_setstr_ok : gentime_setstr_ok_stmt TIME_STACK.
Proof.
  pose proof TIME_STACK_setstr as LE. unfold gentime_setstr_ok_stmt. intros. eapply gentime_setstr_ok; try eassumption. lia.
Qed.

Theorem time_setstr_fail : gentime_setstr_fail_stmt TIME_STACK.
Proof.
  pose proof TIME_STACK_setstr as LE. unfold gentime_setstr_fail_stmt. intros. eapply gentime_setstr_fail; try eassumption. lia.
Qed.

Theorem time_print : gentime_print_stmt TIME_STACK.
Proof.
  pose proof TIME_STACK_print as LE. unfold gentime_print_stmt. intros. eapply gentime_print; try eassumption. lia.
Qed.

End WithCeiling0.
