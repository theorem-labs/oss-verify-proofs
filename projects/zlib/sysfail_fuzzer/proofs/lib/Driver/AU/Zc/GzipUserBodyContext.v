(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputEntryMemoryAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputCallFAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).

 
Lemma ictxA_lb v LB : GzipOutputCtxAU.ictxA v -> GzipOutputCtxAU.ictxA (A_infwK.icv_lbA v LB).
Proof. intros old;destruct v,old;constructor;assumption. Qed.

Lemma iafpA_lb : forall v LB RNG, GzipOutputCtxAU.IAFP v RNG -> GzipOutputCtxAU.IAFP (A_infwK.icv_lbA v LB) RNG.
Proof. intros [] LB RNG []. constructor; assumption. Qed.

Lemma cmemA_lb : forall v LB s c M, GzipOutputEntryMemoryAU.CMEMA v s c M -> GzipOutputEntryMemoryAU.CMEMA (A_infwK.icv_lbA v LB) s c M.
Proof. intros [] LB s c M []. constructor; assumption. Qed.

Lemma lmemA_lb : forall v LB w M, GzipOutputCtxAU.LMEMA (A_infwK.icv_lbA v LB) w M -> GzipOutputCtxAU.LMEMA v w M.
Proof. intros [] LB w M []. constructor; assumption. Qed.

Lemma lmemAN_lb : forall v LB w M, GzipOutputCtxAU.LMEMAN (A_infwK.icv_lbA v LB) w M -> GzipOutputCtxAU.LMEMAN v w M.
Proof. intros v LB w M (n0 & H). exists n0. exact (lmemA_lb v LB _ M H). Qed.

 
Lemma lmemANS_lb : forall v LB w M, GzipOutputCtxAU.LMEMANS (A_infwK.icv_lbA v LB) w M -> GzipOutputCtxAU.LMEMANS v w M.
Proof. intros v LB w M (n0 & rt & H). exists n0, rt. exact (lmemA_lb v LB _ M H). Qed.
