(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Results.
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzRdSFuel GzRdOpsM GzErrorS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRefillModelAU.
Local Open Scope Z_scope.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Definition items := GzipFread.Results.items.
Definition inner g n := GzipRead.Spec.model (GzipRead.Spec.read g n) fuel (GzRdSFuel.GZ_RD_SFUEL g).
Lemma model size count g hk :
  gz_mode g=GZ_READ -> gz_again g=0 -> (GzReadM.gz_serious g=false \/ 0<gz_have g) ->
  0<size*count<2^64 ->
  GzipFreadModel.fread size count g hk=ZIface.sbind (inner g (size*count) hk)
     (fun r=>@ZIface.sret ZHooksS.zgS _ (items size r)).
Proof. exact (GzipFread.Results.ordinary g size count fuel (GzRdSFuel.GZ_RD_SFUEL g) hk). Qed.
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem result R size count g d s ms Q :
  gz_mode g=GZ_READ -> gz_again g=0 -> (GzReadM.gz_serious g=false \/ 0<gz_have g) ->
  0<size*count<2^64 ->
  impl R (lift (inner g (size*count)) d) s (fun r=>Q (items size (fst r),snd r)) ms ->
  impl R (GzipFreadModel.read resv size count g d) s Q ms.
Proof.
  intros read again status bound native. set (finish:=fun r:list Z*gzst=>@ZIface.sret ZHooksS.zgS _ (items size r)).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (inner g (size*count) hk) finish).
  - now rewrite model by assumption.
  - eapply (GzipGetcRefillModelAU.map_result resv R _ _ (items size) finish);[intros;reflexivity|exact native].
Qed.
End Read.
