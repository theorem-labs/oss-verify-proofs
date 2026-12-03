(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AImg AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCtxA GzipOutputMemA GzipOutputEntryMemoryA GzipOutputCallFA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_infwEntry A_infwX1 A_infwX4 A_infwX5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZIBA Require UncompressShadowA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).

 
Lemma ictxA_lb v LB : GzipOutputCtxA.ictxA v -> GzipOutputCtxA.ictxA (A_infwK.icv_lbA v LB).
Proof. intros old;destruct v,old;constructor;assumption. Qed.

Lemma iafpA_lb : forall v LB RNG, GzipOutputCtxA.IAFP v RNG -> GzipOutputCtxA.IAFP (A_infwK.icv_lbA v LB) RNG.
Proof. intros [] LB RNG []. constructor; assumption. Qed.

Lemma cmemA_lb : forall v LB s c M, GzipOutputEntryMemoryA.CMEMA v s c M -> GzipOutputEntryMemoryA.CMEMA (A_infwK.icv_lbA v LB) s c M.
Proof. intros [] LB s c M []. constructor; assumption. Qed.

Lemma lmemA_lb : forall v LB w M, GzipOutputCtxA.LMEMA (A_infwK.icv_lbA v LB) w M -> GzipOutputCtxA.LMEMA v w M.
Proof. intros [] LB w M []. constructor; assumption. Qed.

Lemma lmemAN_lb : forall v LB w M, GzipOutputCtxA.LMEMAN (A_infwK.icv_lbA v LB) w M -> GzipOutputCtxA.LMEMAN v w M.
Proof. intros v LB w M (n0 & H). exists n0. exact (lmemA_lb v LB _ M H). Qed.

 
Lemma lmemANS_lb : forall v LB w M, GzipOutputCtxA.LMEMANS (A_infwK.icv_lbA v LB) w M -> GzipOutputCtxA.LMEMANS v w M.
Proof. intros v LB w M (n0 & rt & H). exists n0, rt. exact (lmemA_lb v LB _ M H). Qed.
