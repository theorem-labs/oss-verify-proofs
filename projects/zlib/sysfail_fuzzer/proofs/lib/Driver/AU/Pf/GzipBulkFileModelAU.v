(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzErrorS StrError SysState DslZlibS GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipBulkFileReadyAU GzipBulkFileLoadStopAU.
Import ListNotations. Local Open Scope Z_scope.
Module Stop:=GzipBulkFileLoadStopAU. Module Ready:=GzipBulkFileReadyAU. Module F:=GzipAvailFrameAU.
Definition model g n:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g n.
Local Notation file d:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation err d:=(DslZlibS.zt_errno (DState.d_t d)).
Local Notation hk:=(ZHooksS.hooksS ZHooksD.G0).
Lemma ordinary (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) g n r got sy er :
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (file d) 0=(r,got,sy,er) ->
  Stop.reported r er got=false ->
  model g n hk (ZHooksS.gs0 d)=Prog.MRet ((0,got,Ready.flagged g r er),ZHooksS.gs0 (F.state d sy er)).
Proof.
  intros trace normal. unfold Stop.reported in normal. unfold model,Ready.flagged,Stop.retry,GzipBulkFileHandleAU.flags.
  destruct (Z.ltb_spec r 0) as [failed|positive].
  - cbn [andb] in normal. destruct (Z.eqb_spec er 11) as [->|different];[|discriminate].
    destruct got as [|b bs];[discriminate|]. rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia));cbn [andb].
    rewrite (GzLoadKitP.gz_load_m_run_again StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g n
      (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) (file d) (err d) [] r (b::bs) sy 11 trace failed eq_refl ltac:(discriminate)).
    destruct g;reflexivity.
  - cbn [andb]. destruct (Z.eqb_spec r 0) as [->|nonzero].
    + exact (GzLoadKitP.gz_load_m_run_eof StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g n
        (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) (file d) (err d) [] 0 got sy er trace eq_refl).
    + pose proof (GzLoadKitP.gz_load_m_run_ok StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g n
        (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) (file d) (err d) [] r got sy er trace ltac:(lia)) as done_.
      replace (gz_set_eof (gz_eof g) (gz_set_again 0 g)) with (gz_set_again 0 g) by (destruct g;reflexivity);exact done_.
Qed.
Lemma reported (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) g n r got sy er :
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (file d) 0=(r,got,sy,er) ->
  Stop.reported r er got=true ->
  model g n hk (ZHooksS.gs0 d)=ZIface.sbind (GzErrorS.gz_error_h hk (Ready.flagged g r er) (-1) (Some (StrError.strerror_m er)))
       (fun h=>ZIface.sret (-1,got,h)) (ZHooksS.gs0 (F.state d sy er)).
Proof.
  intros trace fault. unfold Stop.reported in fault. apply Bool.andb_true_iff in fault as [negative reported]. apply Z.ltb_lt in negative.
  assert (case_:GzipReadFileErrorModel.report er got).
  { unfold GzipReadFileErrorModel.report. change SysState.EAGAIN with 11. destruct (Z.eq_dec er 11) as [->|other];[|auto].
    destruct got;[auto|discriminate]. }
  assert (status:Ready.flagged g r er=GzipReadFileErrorModel.flagged (gz_set_again 0 g) er).
  { unfold Ready.flagged,Stop.retry,GzipBulkFileHandleAU.flags,GzipReadFileErrorModel.flagged. change SysState.EAGAIN with 11.
    rewrite (proj2 (Z.ltb_lt _ _) negative),(proj2 (Z.eqb_neq r 0) ltac:(lia));destruct (er=?11),g;reflexivity. }
  rewrite status. exact (GzipReadFileErrorModel.reported_load StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 g n
    (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) (file d) (err d) [] r got sy er negative case_ trace).
Qed.
