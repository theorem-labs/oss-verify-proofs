(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobRelroA DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.

Import ListNotations.
Open Scope Z_scope.

Section Tabs.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.



Lemma glob_tabsSA : forall L RNG st LB (m : word -> option byte),
  AMalloc_iface.AHEAP AI L RNG st LB m -> ArmStmtSA.glob_shzSA m ->
  TreesApiF6a.trees_tab_shz m /\ DeflPremA.dcfg_okA m /\ Ck6aStmt.ck_tabs_shz0 m.
Proof.
  intros L RNG st LB m H GS.
  pose proof (AMalloc_iface.AI_rtcells AI L RNG st LB m H) as AC.
  pose proof (GlobShzTopSA.gs_tabTopSA m GS) as G.
  split; [exact (GlobShzA.trees_tab_shz_bodyA m G AC)|].
  split.
  - split; [exact (AMalloc_iface.AI_relro AI L RNG st LB m H)| exact (GlobRelroA.cfg_shz_artA m AC)].
  - unfold Ck6aStmt.ck_tabs_shz0. repeat match goal with |- _ /\ _ => split end;
      (apply GlobShzA.glob_shz0A; [exact G| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity]).
Qed.
End Tabs.



Definition gz_ver_nSA : Z :=
  match find (fun g : Z * Z => fst g =? AddrAS.d_gzwrite____str__5) GlobShzA.ASAN_GLOBALS_A with
  | Some g => snd g
  | None => 0
  end.

Lemma gz_ver_rowSA : In (AddrAS.d_gzwrite____str__5, gz_ver_nSA) GlobShzA.ASAN_GLOBALS_A.
Proof. GlobShzA.row_in. Qed.

Lemma glob_ver_rngSA : AddrAS.img_lo <= AddrAS.d_gzwrite____str__5 /\ AddrAS.d_gzwrite____str__5 < AddrAS.img_hi.
Proof. split; first [lia | (vm_compute; first [discriminate | reflexivity])]. Qed.

Lemma glob_ver_byteSA : forall (m : word -> option byte), Mem.mem_inv psegsAS m ->
  bytes_at psegsAS m AddrAS.d_gzwrite____str__5 (Stdio.to_bytes [49]).
Proof.
  intros m MI. apply Mem.ro_bytes_at; [exact MI| | | apply ro_bytes_b_sound; vm_compute; reflexivity];
    first [lia | (vm_compute; discriminate)].
Qed.

Lemma glob_verSA : forall (m : word -> option byte),
  ArmStmtSA.glob_shzSA m -> shz psegsAS m AddrAS.d_gzwrite____str__5 1.
Proof.
  intros m GS. pose proof (GlobShzTopSA.gs_tabTopSA m GS) as G.
  destruct (GlobShzA.glob_okA m _ _ G gz_ver_rowSA ltac:(unfold GlobShzA.relro_globA; lia)) as ((r & OK & U) & _).
  unfold shz_bytes in U.
  replace (nshz AddrAS.d_gzwrite____str__5 gz_ver_nSA) with 1%nat in U by (vm_compute; reflexivity).
  exists r. split.
  - destruct OK as [Z0|(R1 & R2)]; [left; exact Z0| right; split; [exact R1|]].
    replace ((AddrAS.d_gzwrite____str__5 + 1 - 1) mod 8) with 0 by (vm_compute; reflexivity). lia.
  - unfold shz_bytes. replace (nshz AddrAS.d_gzwrite____str__5 1) with 1%nat by (vm_compute; reflexivity). exact U.
Qed.
