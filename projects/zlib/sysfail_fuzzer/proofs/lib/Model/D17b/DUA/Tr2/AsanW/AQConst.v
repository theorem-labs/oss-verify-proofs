(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AQConst to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AQConst.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Definition AQUAR_Q : Z := (AddrA.d__ZN6__asanL8instanceE + 0x2d8).                
Definition AQ_MAX : Z := (AddrA.d__ZN6__asanL8instanceE + 0x318).                 
                 
                
Definition AQ_MUTEX : Z := (AddrA.d__ZN6__asanL8instanceE + 0x370).               
Definition AQ_GCACHE : Z := (AddrA.d__ZN6__asanL8instanceE + 0x378).              
Definition aq_tcache (L : alayout) : Z := al_t L + 80.    

 
Definition AIA_BASE : Z := AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE.               
Definition AIA_SIZE : Z := 0x81030.    
Definition AIA_MAP1 : Z := (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x8).               
Definition AIA_MAP1_LEN : Z := 0x40000.    
Definition AIA_FLAG : Z := AddrA.d__ZN11__sanitizerL30internal_allocator_initializedE.               
Definition AFHOOK : Z := (AddrA.d__ZN11__sanitizerL7MFHooksE + 0x8).                 
End CANSEC1.

 
Definition qsz (lst : Z) : Z := if lst =? 0 then 8 else 8192.
Arguments qsz : simpl never.
Lemma qsz_0 : qsz 0 = 8.
Proof. reflexivity. Qed.
Lemma qsz_eq0 : forall lst, lst = 0 -> qsz lst = 8.
Proof. intros lst ->. reflexivity. Qed.
Lemma qsz_nz : forall lst, lst <> 0 -> qsz lst = 8192.
Proof. intros lst H. unfold qsz. destruct (Z.eqb_spec lst 0); [contradiction| reflexivity]. Qed.
Lemma qsz_pos : forall lst, 0 < lst -> qsz lst = 8192.
Proof. intros lst H. apply qsz_nz. lia. Qed.
Lemma qsz_bound : forall lst, 8 <= qsz lst <= 8192.
Proof. intros lst. unfold qsz. destruct (lst =? 0); lia. Qed.
 
Lemma qsz_int : forall lst, 0 <= lst -> lst < 18446744073709551616 ->
  exists z, 0 <= z <= 1 /\ qsz lst = 8 + 8184 * z /\ z <= lst /\ lst <= 18446744073709551616 * z.
Proof.
  intros lst H0 H1. unfold qsz. destruct (Z.eqb_spec lst 0) as [E|NE]; [exists 0| exists 1]; lia.
Qed.
