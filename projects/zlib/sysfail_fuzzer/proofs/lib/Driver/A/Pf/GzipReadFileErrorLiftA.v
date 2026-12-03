(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuel GzReadLfrS
  GzErrorS GzipReadFileErrorModel GzipReadFileModel ZHooksS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileFrameA GzipReadFileLiftA GzipGetcRefillModelA.
Import ListNotations. Local Open Scope Z_scope.
Module M := GzipReadFileErrorModel.
Local Notation hz := (ZHooksS.gzhooks ZHooksS.zgS).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl := ImplA.implMDA.
Local Notation count bytes := (Z.of_nat (length bytes)).
Local Notation state := GzipReadFileFrameA.state.

Theorem read {rc:runConstT} resv R look decomp fuel sf ff n g r bytes sy err d st Q ms :
  let h:=M.flagged g err in let text:=Some (StrError.strerror_m err) in
  let report:=fun hk:hz=>GzErrorS.gz_error_h hk h ZIface.Z_ERRNO text in
  let returned:=fun v=>(bytes,M.after_error v n (count bytes)) in
  0<n<=32768 -> GzipReadFileModel.direct g n -> gz_again g=0 -> r<0 -> M.report err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  evtF DASImg.psegsAS R (fun at_call=>impl R (lift resv report (state d sy err)) st (fun result=>Q (returned (fst result),snd result)) at_call) ms ->
  impl R (lift resv (fun hk=>GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) look decomp hk (S fuel) sf ff n g) d) st Q ms.
Proof.
  intros h text report returned width direct again negative reports trace machine.
  eapply GzipReadFileLiftA.transport with
      (after:=fun hk=>ZIface.sbind (report hk) (fun v=>ZIface.sret (returned v))) (sy:=sy)(err:=err).
  - exact (M.read StrError.strerror_m (@GzErrorS.gz_error_h) look decomp ZHooksD.G0 fuel sf ff n g
      (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) _ _ [] r bytes sy err width direct again negative reports trace).
  - eapply (GzipGetcRefillModelA.map_result resv R _ _ returned (fun v=>ZIface.sret (returned v)));[reflexivity|].
    apply A_zallocA.implMDA_prefix;exact machine.
Qed.
