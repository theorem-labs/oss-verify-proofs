(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzReadRun GzReadRunPf GzErrorRun GzErrorS GzZeroModelL GzRunS GzPathS ZHooksS SysState DslZlibS StrError.
Import ListNotations. Local Open Scope bool_scope. Local Open Scope Z_scope.
Definition report g:=(gz_how g=?GZIP) && (gz_err g=?0).
Definition diagnostic g (hk:ZHooksS.gzhooks ZHooksS.zgS):=GzErrorS.gz_error_h hk g (-5) (Some GzReadM.msg_unexpected_eof).
Lemma turn fuel f left acc g hk :
  gz_have g=0 -> gz_eof g<>0 -> gz_avail_in g=0 ->
  GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) hk (S fuel) f left acc g =
    if report g then ZIface.sbind (diagnostic g hk) (fun h=>ZIface.sret (acc,h)) else ZIface.sret (acc,g).
Proof.
  intros zero ends no_input;cbn [GzReadM.gz_read_loop];rewrite zero,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) ends),no_input,Z.eqb_refl.
  unfold report. change ZIface.Z_OK with 0. destruct ((gz_how g=?GZIP) && (gz_err g=?0));reflexivity.
Qed.
Lemma ids {ptr} (d:dstate ptr DslZlibS.zt DslZlibS.zobj) g h gh :
  0<=d_alloc_n d -> d_alloc_n d+1<2^31 -> GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d)) ->
  diagnostic g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (h,gh) ->
  forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b.
Proof.
  intros nonnegative fit read msg file native. pose proof (GzReadM.gz_rhinv_path g read) as path.
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g (-5) (Some GzReadM.msg_unexpected_eof) (gz_blks g) msg (Permutation_refl _)
    ltac:(intros s eq b;injection eq as <-;apply GzReadRunPf.req_ok_le;
      unfold gz_msg_size,GzPathS.gz_path_ok,GzPathS.GZ_PATH_MAX in *;change (Z.of_nat (length GzReadM.msg_unexpected_eof)) with 22;lia)
    (ZHooksS.gs0 d) file) as (v & last & es & executed & _ & _ & _ & events & _ & cost & _ & _ & _ & owned & _).
  change (diagnostic g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (v,last)) in executed.
  rewrite native in executed;injection executed as <- <-. intros b member. apply (GzZeroModelL.kept_fresh es (d_alloc_n d) (gz_blks g) b);
    [exact nonnegative|lia|exact events|exact (Permutation_in b owned member)].
Qed.
