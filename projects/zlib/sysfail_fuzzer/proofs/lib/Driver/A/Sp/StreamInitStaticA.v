(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst Mem Image Walk Arr Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation ver := A_i2wStmt.A_ZLIB_VERSION_A.
Lemma version_row : In (ver,4) GlobShzA.ASAN_GLOBALS_A.
Proof.
  assert (check : existsb (fun g => (fst g =? ver) && (snd g =? 4)) GlobShzA.ASAN_GLOBALS_A = true) by (vm_compute;reflexivity).
  apply existsb_exists in check as ([a n] & inside & same). apply Bool.andb_true_iff in same as (a' & n').
  apply Z.eqb_eq in a',n';cbn in a',n'; now subst.
Qed.
Lemma version m : mem_inv psegsAS m -> glob_shzSA m ->
  bytes_at psegsAS m ver [Z_to_bv 8 49] /\ exists vk, u8ro psegsAS m (shadow_of ver) [Z_to_bv 8 vk] /\ addr_ok ver vk /\ 0 <= vk < 256.
Proof.
  intros inv (global & _). split.
  - unfold A_i2wStmt.A_ZLIB_VERSION_A. apply Mem.ro_bytes_at;[exact inv|lia|vm_compute;discriminate|apply ro_bytes_b_sound;vm_compute;reflexivity].
  - destruct (GlobShzA.glob_okA m ver 4 global version_row ltac:(unfold GlobShzA.relro_globA,A_i2wStmt.A_ZLIB_VERSION_A;lia)) as ((v & last & read) & _).
    exists v. split; [exact read|]. change (v = 0 \/ (1 <= v <= 7 /\ 3 < v)) in last.
    change ((v = 0 \/ (1 <= v <= 7 /\ 0 < v)) /\ 0 <= v < 256). lia.
Qed.
Lemma hook_clients {rc : runConstT} : A_hookStmtS.hook_ciA (AMalloc_iface.aci AInstanceFSA.AI_SA).
Proof. unfold A_hookStmtS.hook_ciA. repeat split;rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity. Qed.
Lemma traces {rc : runConstT} L : atraces_okA L ->
  In [ABase.AMALLOC_PC; A_hookStmtS.A_HOOK_MRA] (ABase.al_U L) /\
  Forall (fun r => In [ABase.AFREE_PC;r] (ABase.al_U L)) A_d2wStmt.D2W_FREE_RAS.
Proof.
  intros allowed. split.
  - apply atraces_inA;[exact allowed|left;reflexivity].
  - repeat first [apply Forall_nil|apply Forall_cons;[apply atraces_inA;[exact allowed|repeat first [left;reflexivity|right]]|]].
Qed.
