(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzErrorRun GzErrorS GzReadM GzReadRunPf GzRunFacts ZHooksS SysState
  GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Local Open Scope Z_scope.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Lemma stored_blocks g bo oo bytes err : gz_out g=Some (bo,oo) ->
  gz_blks (GzipReadSmallCopyModel.stored bo oo bytes (GzipReadSmallCopyError.flagged g err))=gz_blks g.
Proof.
  intros allocated. unfold GzipReadSmallCopyError.flagged,GzipReadFileErrorModel.flagged.
  destruct (err=?SysState.EAGAIN);unfold gz_blks;rewrite allocated;reflexivity.
Qed.

Theorem outcome {rc:runConstT} resv R g d m lib p s ms Q err msg :
  handle m d lib p g -> gz_mode g=GZ_READ -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+1<2^31 -> (forall txt,msg=Some txt -> (length txt<=40)%nat) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g err msg d) s Q ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g err msg d) s
    (fun r sx Rx mx=>Q r sx Rx mx /\ forall b,In b (gz_blks (fst r)) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b) ms.
Proof.
  intros hand mode wf low fit short native.
  set (act:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk g err msg).
  pose proof (GzReadM.gz_rhinv_path g (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as path.
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand)
    (Permutation_refl _) ltac:(intros txt eq b;eapply GzReadRunPf.req_ok_msg;[exact path|exact (short txt eq)]) (ZHooksS.gs0 d) wf)
    as (val & gh & es & run & _ & _ & _ & events & _ & ticks & _ & _ & _ & owned & _).
  set (call:=ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 act). fold act in run.
  eapply (GzipGetcReadTraceAU.observe R call d s ms Q
    (fun h dx=>forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b));[|exact native].
  eapply ZcLift.mleaves_mono;[exact (GzLiftSeqP.gzl_lift_leaves (amallocD resv) afreeD _ ZHooksD.G0 act d val gh run)|].
  intros h dx [-> _] b member.
  destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (Permutation_in b owned member)) as [old|grant];[now left|right].
  eapply GzLiftSeqP.gzl_granted_ge;[exact events|exact low|lia|exact grant].
Qed.
