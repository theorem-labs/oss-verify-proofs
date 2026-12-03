(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require FileCapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
Import ListNotations.
Open Scope Z_scope.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

 
Definition fmt_static_file_capSA_stmt : Prop :=
  A_nsiteS.fmt_staticA SASpFrame.SA_FMT_FILECAP FileCapS.FMT_file_capS = true.

 
Definition fp_calls_file_capSA_stmt : Prop := forall (sz : Z) (op : N),
  PL.fp_calls (length FileCapS.FMT_file_capS) FileCapS.FMT_file_capS
    [PL.PA_lu sz; PL.PA_s (DslZlibDS.op_nameS op); PL.PA_u SysState.FILE_MAX] = [].

 
Definition file_cap_line_okSA_stmt : Prop := forall (sz : Z) (op : N),
  1 <= zlength (FileCapS.file_cap_lineS sz op) <= 239 /\ Forall (fun ch => 0 <= ch < 256) (FileCapS.file_cap_lineS sz op).

 
Definition file_max_argSA_stmt : Prop :=
  A_nsiteS.arg_staticA (Z_to_bv 64 SysState.FILE_MAX) (PL.PA_u SysState.FILE_MAX).

 

 
Lemma fmt_static_file_capSA : fmt_static_file_capSA_stmt.
Proof. unfold fmt_static_file_capSA_stmt. vm_compute. reflexivity. Qed.

Lemma fp_calls_file_capSA : fp_calls_file_capSA_stmt.
Proof. unfold fp_calls_file_capSA_stmt. intros. vm_compute. reflexivity. Qed.

Lemma file_cap_line_okSA : file_cap_line_okSA_stmt.
Proof.
  unfold file_cap_line_okSA_stmt. intros sz op.
  split; [apply FileCapS.file_cap_line_lenS| apply FileCapS.file_cap_line_bytesS].
Qed.

Lemma file_max_argSA : file_max_argSA_stmt.
Proof.
  unfold file_max_argSA_stmt, A_nsiteS.arg_staticA.
  split; [unfold SysState.FILE_MAX; lia| vm_compute; reflexivity].
Qed.
