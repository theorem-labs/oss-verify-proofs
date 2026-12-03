(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzErrorS StrError ZHooksS GzipReadFileModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkProgressAU GzipBulkProgressJoinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Progress:=GzipBulkProgressAU. Local Notation img:=psegsAUS.
Local Notation impl:=AU.D6A.ImplA.implMDA. Local Notation step:=GzipReadFileModel.advance.
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run f fuel acc (bytes:list Z) D T L R m st d lb lib fk lo B p g dest got remain code
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc Q ms :
  let n:=Z.of_nat (length bytes) in
  let returned:=Progress.outcome resv D T L R m st d lb lib fk lo B p g dest got remain n code
     ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc in
  evtF img R returned ms ->
  (Progress.stopped remain n code=true -> forall last,returned last -> Q (acc++bytes,step g n,d) st R last) ->
  (Progress.stopped remain n code=false -> forall last,returned last ->
    impl R (lift (loop f fuel (remain-n) (acc++bytes) (step g n)) d) st Q last) ->
  impl R (lift (GzReadLoopInvP.PROG f fuel remain acc n bytes (code=? -1) g) d) st Q ms.
Proof.
  intros n returned native done resume.
  exact (GzipBulkProgressJoinAU.bind resv f fuel remain acc bytes code g d R st Q ms returned native done resume).
Qed.
End Call.
