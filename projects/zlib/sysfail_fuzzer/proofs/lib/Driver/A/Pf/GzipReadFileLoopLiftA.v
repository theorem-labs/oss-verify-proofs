(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzErrorS GzReadM GzReadFuel GzReadLfrS StrError ZHooksS SysState
  GzipReadFileModel GzipReadFileRetryModel GzipReadFileReloadModel GzipReadFileErrorModel GzipReadFileLoopModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg GzOpenSA ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcReadTraceA GzipGetcRefillModelA GzipReadFileLiftA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module File := GzipReadFileModel.
Module Retry := GzipReadFileRetryModel.
Module Reload := GzipReadFileReloadModel.
Module Model := GzipReadFileLoopModel.
Local Notation impl := ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation state := GzipReadFileFrameA.state.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation hooks := (ZHooksS.gzhooks ZHooksS.zgS).

Definition loop fuel ff n prior g (hk:hooks) :=
  GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m ff) hk fuel ff (n-count prior) prior g.
Definition program fuel ff n prior g (hk:hooks) := ZIface.sbind (loop fuel ff n prior g hk) (Retry.finish n).

Lemma entry {rc:runConstT} resv R f sf n g d st Q ms : 0<n -> gz_skip g=0 ->
  impl R (lift resv (program f f n [] g) d) st Q ms ->
  impl R (lift resv (GzipGetcReadTraceA.read_n n g f sf) d) st Q ms.
Proof.
  intros positive clear run. unfold ZHooksS.zliftS in run |- *.
  apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in run.
  cbv beta in run |- *. unfold GzipGetcReadTraceA.read_n,GzReadM.gz_read_m.
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),clear,Z.eqb_refl.
  cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold program,loop,ZIface.sbind in run |- *. rewrite Z.sub_0_r in run. exact run.
Qed.

Lemma retry {rc:runConstT} resv R f ff n prior g d st Q ms r bytes next :
  let len:=n-count prior in
  0<len<=32768 -> File.direct g len -> SysState.sys_wf (sy d) -> r<0 -> bytes<>[] ->
  Reload.load g len (sy d)=(r,bytes,next,SysState.EAGAIN) ->
  impl R (lift resv (program f ff n (prior++bytes) (Retry.resumed g bytes)) (state d next SysState.EAGAIN)) st Q ms ->
  impl R (lift resv (program (S f) ff n prior g) d) st Q ms.
Proof.
  intros len width direct wf negative data trace native.
  eapply GzipReadFileLiftA.transport;[|exact native].
  unfold program,loop,ZIface.sbind. fold len.
  rewrite (Retry.turn StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m ff) ZHooksD.G0 f ff len prior g
    (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) _ _ [] r bytes next width direct wf negative data trace).
  rewrite length_app,Nat2Z.inj_add. replace (n-(count prior+count bytes)) with (len-count bytes) by (unfold len;ring).
  reflexivity.
Qed.

Lemma finished {rc:runConstT} resv R f ff n prior g d st Q ms r bytes next err :
  let len:=n-count prior in
  0<len<=32768 -> File.direct g len -> SysState.sys_wf (sy d) -> 0<=r -> (r=0 -> gz_avail_in g=0) ->
  Reload.load g len (sy d)=(r,bytes,next,err) ->
  evtF DASImg.psegsAS R (Q ((prior++bytes,Reload.returned g r bytes),state d next err) st R) ms ->
  impl R (lift resv (program (S f) ff n prior g) d) st Q ms.
Proof.
  intros len width direct wf nonnegative avail trace native.
  eapply GzipReadFileLiftA.lift;[|exact native].
  pose proof (Reload.last_size g len _ r bytes next err (proj1 width) wf nonnegative trace) as size.
  unfold program,loop,ZIface.sbind. fold len.
  rewrite (Reload.last_turn StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m ff) ZHooksD.G0 f ff len prior g
    (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) _ _ [] r bytes next err width direct avail nonnegative size trace).
  cbn [Prog.mbind fst snd Retry.finish]. unfold Retry.returned,Reload.returned.
  rewrite length_app,Nat2Z.inj_add. destruct (Z.eqb_spec r 0) as [->|nonzero].
  - rewrite (proj2 (Z.eqb_neq (n-(count prior+count bytes)) 0) ltac:(unfold len in size;lia)). reflexivity.
  - rewrite (proj2 (Z.eqb_eq (n-(count prior+count bytes)) 0) ltac:(unfold len in size;lia)). reflexivity.
Qed.

 
Lemma diagnostic {rc:runConstT} {A:Type} resv R (before:hooks->ZIface.SM ZHooksS.zgS A) d st Q ms
    g next err (value:gzst->A) :
  before (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) =
    ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g (-1) (Some (StrError.strerror_m err)))
      (fun h=>ZIface.sret (value h)) (ZHooksS.gs0 (state d next err)) ->
  impl R (GzOpenSA.gz_error_zA resv g (-1) (Some (StrError.strerror_m err)) (state d next err)) st
    (fun v=>Q (value (fst v),snd v)) ms ->
  impl R (lift resv before d) st Q ms.
Proof.
  intros equation native.
  set (report:=fun hk:hooks=>GzErrorS.gz_error_h hk g (-1) (Some (StrError.strerror_m err))).
  eapply GzipReadFileLiftA.transport with (after:=fun hk=>ZIface.sbind (report hk) (fun h=>ZIface.sret (value h)))
    (sy:=next)(err:=err);[exact equation|].
  apply (GzipGetcRefillModelA.map_result resv R _ _ value (fun h=>ZIface.sret (value h)));[reflexivity|exact native].
Qed.

Lemma reported {rc:runConstT} resv R f ff n prior g d st Q ms r bytes next err :
  let len:=n-count prior in let gf:=GzipReadFileErrorModel.flagged (gz_set_again 0 g) err in
  0<len<=32768 -> File.direct g len -> r<0 -> GzipReadFileErrorModel.report err bytes ->
  Reload.load g len (sy d)=(r,bytes,next,err) ->
  impl R (GzOpenSA.gz_error_zA resv gf (-1) (Some (StrError.strerror_m err)) (state d next err)) st
    (fun v sx Rx mx=>Q ((prior++bytes,File.advance (fst v) (count bytes)),snd v) sx Rx mx /\ gz_eof (fst v)=0) ms ->
  impl R (lift resv (program (S f) ff n prior g) d) st Q ms.
Proof.
  intros len gf width direct negative reports trace native.
  set (value:=fun h=>Retry.returned n (prior++bytes) (File.advance h (count bytes))).
  eapply diagnostic with (g:=gf)(next:=next)(err:=err)(value:=value).
  - unfold program,loop,ZIface.sbind at 1. fold len.
    rewrite (Model.report_turn StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m ff) ZHooksD.G0 ff
      f len prior g (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
      _ _ [] r bytes next err width direct negative reports trace).
    cbn [Model.result]. unfold ZIface.sbind. rewrite ZIface.mbind_assoc'. reflexivity.
  - eapply ImplAKit.implMDA_mono;[exact native|]. intros [h dx] sx Rx mx [ret eof].
    unfold value,Retry.returned. cbn [fst snd]. change (gz_eof (File.advance h (count bytes))) with (gz_eof h).
    rewrite eof,Z.eqb_refl,Bool.andb_false_r. exact ret.
Qed.
