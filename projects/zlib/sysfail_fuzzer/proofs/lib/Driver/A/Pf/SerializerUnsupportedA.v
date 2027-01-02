(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerInvokeA SerializerDispatchA SerializerContractA SA_ser_callS.
Open Scope Z_scope.
Unset Lia Cache.
Section Unsupported.
Context {rc:runConstT}.
Theorem bad : SA_ser_callS.ser_bad_stmtSA LR HP AI.
Proof.
 unfold SA_ser_callS.ser_bad_stmtSA. intros until m. intros CTX FP MC HK BAD SP GP TP RA ARG FC.
 subst sp gp tp a0. apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
 eapply SerializerInvokeA.invoke;[exact CTX|exact FP|exact MO|].
 intros until y31. intros PF SH. eapply SerializerDispatchA.unsupported;[exact HK|lia|].
 eapply SerializerContractA.bad;[exact CTX|exact FP|exact MO|exact PF|exact FC].
Qed.
End Unsupported.
