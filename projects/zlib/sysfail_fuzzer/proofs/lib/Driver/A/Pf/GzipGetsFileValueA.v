(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzRdSFuel GzReadFuel GzErrorS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation ghost := ZHooksS.mkGS.
Local Notation updated := GzipReadFileFrameA.state.

Lemma unlogged {rc:runConstT} resv len g d s result sy errno :
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) (ZHooksS.hooksS ZHooksD.G0)
    (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL len g (ZHooksS.gs0 d)=
    Prog.MRet (result,ghost (d_alloc_n d) (d_sched32 d) (d_cfg d) sy errno []) ->
  SA_A43_proof.mGG43 resv len g d s=retD result (updated d sy errno) s.
Proof.
  intro value. unfold SA_A43_proof.mGG43,ZHooksS.zliftS. cbn [bindD getD mbind mret ITree.ebind ITree.bind fst snd].
  rewrite value. cbn [ZHooksS.gs_log rev ZHooksD.replayD bindD modifyD retD mbind mret ITree.ebind ITree.bind fst snd].
  destruct d;reflexivity.
Qed.
