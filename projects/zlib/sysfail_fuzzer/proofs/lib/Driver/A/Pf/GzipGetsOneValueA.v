(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzRdSFuel GzReadFuel GzErrorS StrError ZHooksS GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
Module Op := SA_A43_proof.
Import ListNotations. Local Open Scope Z_scope.
Lemma immediate {rc:runConstT} (resv:list (Z*Z)) len g d s result :
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0)
    (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d)=Prog.MRet (result,ZHooksS.gs0 d) ->
  Op.mGG43 resv len g d s=retD result d s.
Proof.
  intro value. unfold Op.mGG43,ZHooksS.zliftS. cbn [bindD getD mbind mret ITree.ebind ITree.bind fst snd].
  rewrite value. cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD bindD modifyD retD mbind mret ITree.ebind ITree.bind fst snd].
  change (mret (result,ZliftSKitP.zexit (ZHooksS.gs0 d) d) s=mret (result,d) s). now rewrite ZliftSKitP.zexit_gs0.
Qed.

Lemma model {rc:runConstT} (resv:list (Z*Z)) g d s : GzipBufferedGets.accepted g -> Op.mGG43 resv 1 g d s=retD (Some [0],g) d s.
Proof.
  intros (mode & again & skip & normal). apply immediate. apply GzipBufferedGets.one;
    first [assumption|unfold ZIface.Z_OK,ZIface.Z_BUF_ERROR;intuition lia].
Qed.
