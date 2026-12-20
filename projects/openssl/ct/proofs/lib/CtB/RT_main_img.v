(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.openssl.ct.lib.CtLib Require Import ImageCtA.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.openssl.ct.lib.Lib Require Import Mem. 
From OSSVerify.Proofs.openssl.ct.lib Require Import A.SegRw.
From OSSVerify.Proofs.openssl.ct.lib.CtB Require Import R_intalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma seg_rw_IAP1 : seg_rw_ok ctbsegs (IAP + 8) 0x40000 = true. Proof. vm_compute. reflexivity. Qed.
Lemma seg_rw_IAP2 : seg_rw_ok ctbsegs (IAP + 0x40040) 0xd80 = true. Proof. vm_compute. reflexivity. Qed.
Lemma seg_rw_IAP3 : seg_rw_ok ctbsegs (IAP + 0x40dc0) 0x40248 = true. Proof. vm_compute. reflexivity. Qed.
