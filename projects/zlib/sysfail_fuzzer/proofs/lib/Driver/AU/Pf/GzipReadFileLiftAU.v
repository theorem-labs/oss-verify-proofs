(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU.
Import ListNotations.

 
Lemma lift {rc:runConstT} resv R {A} (model:ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    d st (value:A) sy err Q ms :
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (value,
    ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) sy err []) ->
  ExecF.evtF DAUSImg.psegsAUS R (Q (value,GzipAvailFrameAU.state d sy err) st R) ms ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 model d) st Q ms.
Proof.
  intros result machine. apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R A
    ZHooksD.G0 model d value _ st Q ms result)).
  cbn [ZHooksS.gs_log rev ZHooksD.replayD].
  apply ZliftSKitF.implMF_modify_l.
  replace (ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) sy err []) d)
      with (GzipAvailFrameAU.state d sy err) by (destruct d;reflexivity). exact machine.
Qed.

 
Lemma transport {rc:runConstT} resv R {A:Type}
    (before after:ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) d sy err st Q ms :
  before (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) =
    after (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 (GzipAvailFrameAU.state d sy err)) ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 after
    (GzipAvailFrameAU.state d sy err)) st Q ms ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 before d) st Q ms.
Proof.
  intros equal native. unfold ZHooksS.zliftS in native |- *.
  apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in native. cbv beta in native |- *.
  rewrite equal. set (updated:=GzipAvailFrameAU.state d sy err) in *.
  destruct (after (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 updated)) as [[a gs]|bs k|code|k];try exact native.
  eapply ZliftSKitF.replayD_zexitF with (g1:=ZHooksS.gs0 updated).
  replace (ZliftSKitP.zexit (ZHooksS.gs0 updated) d) with updated by (unfold updated;destruct d;reflexivity).
  exact native.
Qed.
