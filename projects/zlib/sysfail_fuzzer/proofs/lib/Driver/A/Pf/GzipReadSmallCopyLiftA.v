(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzErrorS StrError SysState ZHooksS
  GzipReadFileErrorModel GzipReadFileRetryModel GzipReadSmallCopyError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLoopLiftA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Lift := GzipReadFileLoopLiftA.
Module Error := GzipReadSmallCopyError.
Module Retry := GzipReadFileRetryModel.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation impl := ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).

Theorem reported_filed {rc:runConstT} resv R fuel ff n prior g bo oo d st Q ms r bytes next err :
  let len:=n-count prior in let value:=Error.drain len prior bytes in
  0<len<2*gz_size g -> len<=4294967295 -> gz_have g=0 -> gz_eof g=0 -> gz_how g=COPY ->
  gz_out g=Some (bo,oo) -> 2*gz_size g<=count oo -> (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  SysState.sys_wf (sy d) -> r<0 -> GzipReadFileErrorModel.report err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,err) ->
  impl R (GzOpenSA.gz_error_zA resv (Error.Small.stored bo oo bytes (Error.flagged g err)) (-1) (Some (StrError.strerror_m err))
         (GzipReadFileFrameA.state d next err)) st
    (fun v sx Rx mx=>Q (value (fst v),snd v) sx Rx mx /\ gz_eof (fst v)=0) ms ->
  impl R (lift resv (Lift.program (S (S fuel)) (S ff) n prior g) d) st Q ms.
Proof.
  intros len value small width empty eof copy allocated capacity allowed wf negative reports trace native.
  set (result:=fun h=>Retry.returned n (fst (value h)) (snd (value h))).
  eapply Lift.diagnostic with (g:=Error.Small.stored bo oo bytes (Error.flagged g err))(next:=next)(err:=err)(value:=result).
  - unfold Lift.program,Lift.loop,ZIface.sbind at 1. fold len.
    rewrite (Error.turn ff fuel len prior g bo oo (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
      _ _ [] r bytes next err small width empty eof copy allocated capacity allowed wf negative reports trace).
    unfold ZIface.sbind. rewrite ZIface.mbind_assoc'. exact (f_equal (fun m=>m (ZHooksS.gs0 (GzipReadFileFrameA.state d next err)))
      (Error.filed_bind (ZHooksS.hooksS ZHooksD.G0) bo oo bytes (Error.flagged g err) err (fun h=>ZIface.sret (result h)))).
  - eapply ImplAKit.implMDA_mono;[exact native|]. intros [h dx] sx Rx mx [answer last].
    unfold result,Retry.returned. cbn [fst snd] in *. unfold value. rewrite Error.drain_eof,last,Z.eqb_refl,Bool.andb_false_r.
    unfold value in answer. destruct (Error.drain len prior bytes h);exact answer.
Qed.
