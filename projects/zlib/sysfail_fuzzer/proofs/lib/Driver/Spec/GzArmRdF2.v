(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk GzReadM.
Open Scope Z_scope.

Definition rd_f2_of_guard_stmt : Prop :=
  forall (s : SysState.sysS) (fd : Z),
    SysState.sysm_file_size s <= SysState.FILE_MAX ->
    SysAbsentOk.sys_absent_ok s ->
    SysState.desc_of s fd <> None ->
    SysState.s_size s <= GzReadM.GZ_RD_FILE_MAX.

Lemma rd_f2_of_guard : rd_f2_of_guard_stmt.
Proof.
  intros s fd FS (OPEN & _) D.
  pose proof (OPEN fd D) as A.
  unfold SysState.sysm_file_size in FS. rewrite A in FS.
  unfold GzReadM.GZ_RD_FILE_MAX. unfold SysState.FILE_MAX in FS.
  exact FS.
Qed.
