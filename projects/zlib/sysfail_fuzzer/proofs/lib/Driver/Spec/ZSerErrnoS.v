(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZSerDI ZSerS.
Open Scope Z_scope.

Lemma zser_defS_errno : forall t e n z ds,
  ZSerDI.zser_defS (DslZlibS.zt_set_errno t e) n z ds = ZSerDI.zser_defS t n z ds.
Proof. intros t e n z ds. reflexivity. Qed.

Lemma zser_infS_errno : forall t e n z st,
  ZSerDI.zser_infS (DslZlibS.zt_set_errno t e) n z st = ZSerDI.zser_infS t n z st.
Proof. intros t e n z st. reflexivity. Qed.

Lemma ser_gzS_errno : forall t e n g,
  ZSerS.ser_gzS (DslZlibS.zt_set_errno t e) n g = ZSerS.ser_gzS t n g.
Proof. intros t e n g. reflexivity. Qed.

Lemma ser_fdS_errno : forall t e n,
  ZSerS.ser_fdS (DslZlibS.zt_set_errno t e) n = ZSerS.ser_fdS t n.
Proof. intros t e n. reflexivity. Qed.
