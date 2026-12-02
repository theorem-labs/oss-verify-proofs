(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AsanNodesIface to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AS/AsanNodesIface.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import PropExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import ShapeAlgU2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import SpinAlgU2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AgentLib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AsanAcct. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AsanAcctShape. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanSound.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Section Iface.
Variable SEGS : list Segment. Variable VT : list Segment.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable SINV : env -> (word -> option byte) -> Prop.
Variable argH : env -> word -> bool.
Variable FS0 : APS.LaunchFs.

 
Definition OBL_mmap2 : Prop := mm2_stmt SEGS VT A nx0 LIMIT SINV argH FS0 (node_mmap2 A nx0 LIMIT).
Definition OBL_mmapin : Prop := forall hole : bool, mm3_stmt SEGS VT A nx0 LIMIT SINV argH FS0 (node_mmapin A LIMIT hole).    
Definition OBL_mprotect2 : Prop := mm2_stmt SEGS VT A nx0 LIMIT SINV argH FS0 (node_mprotect2 A LIMIT).
Definition OBL_brk2 : Prop := brk2_stmt SEGS VT A nx0 LIMIT SINV argH FS0.
Definition OBL_sys : Prop := forall y : snode, sys_stmt SEGS VT A nx0 LIMIT SINV argH FS0 y.
Definition OBL_exit : Prop := exit_stmt SEGS VT A LIMIT SINV argH FS0.

 
Definition OBL_all : Prop := OBL_mmap2 /\ OBL_mmapin /\ OBL_mprotect2 /\ OBL_brk2 /\ OBL_sys /\ OBL_exit.

 
 
Lemma OBL_mmap2_unfold :
  OBL_mmap2 <->
  forall cs csa csb E R FULL model TB,
    cs_ok SEGS A LIMIT SINV argH FS0 E cs R FULL model ->
    is_ecall_at SEGS cs = true ->
    node_mmap2 A nx0 LIMIT cs = Some (csa, csb) ->
    (forall E' R' FULL' model',
        env_agree nx0 E E' /\ env_agree (nxt cs) E E' ->
        cs_ok SEGS A LIMIT SINV argH FS0 E' csb R' FULL' model' -> m_fs model' = m_fs model ->
        srealizes (SEGS ++ VT) (cfg_of (SEGS ++ VT) R' (pc csb) FULL' model') TB) ->
    srealizes (SEGS ++ VT) (cfg_of (SEGS ++ VT) R (pc cs) FULL model) TB.
Proof. unfold OBL_mmap2, mm2_stmt. tauto. Qed.
End Iface.
