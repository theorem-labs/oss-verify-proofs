(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslRunD ZHooksD.
Import -(notations) DslMonad DslRunD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDSA.
Import -(notations) DslZlibS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS ZHooksS SysState GzqS GzStateS ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import ListNotations.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Lemma capped_step {rc:runConstT} resv sc (op:N) (d:DS) s :
  (28<=op)%N -> SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  dtD_step (zlib_targetSA resv (ZArmsModelSA.ZSTEPSA resv sc) (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv)
              (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS) op d s
  = ZArmsModelSA.ZSTEPSA resv sc op d s.
Proof.
  intros R CAP. unfold zlib_targetSA.
  cbn [dtD_step DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e]. unfold DslZlibDS.z_stepS.
  rewrite (proj2 (N.eqb_neq op 27) ltac:(lia)), (proj2 (N.leb_le 28 op) R).
  cbv beta iota zeta delta [bindD DslPrimD.tget pureD mret mbind ITree.ebind ITree.bind fst snd].
  rewrite (proj2 (Z.ltb_ge _ _) CAP). reflexivity.
Qed.

Lemma mf_set_target k (d0 d:DS) t :
  ArmKitPA.mfSA k d0 d -> ArmKitPA.mfSA k d0 (sd_t d t).
Proof. destruct d. intros H. destruct H;constructor;assumption. Qed.

Lemma dinv_set_target (d:DS) t : ArmSpecSA.dinv d -> ArmSpecSA.dinv (sd_t d t).
Proof.
  destruct d. intros H. destruct H as [WF L A H0 B I]. constructor;try assumption.
  destruct WF;constructor;assumption.
Qed.

Lemma offset_run {rc:runConstT} resv (d:DS) (g:GzStateS.gzst) s :
  ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0
    (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1) (fun o=>ZIface.sret (GzqS.gzoffset_m g o))) d s =
  (let '(r,en,st) := SysState.sys_lseek (zt_sys (d_t d)) (zt_errno (d_t d)) (GzStateS.gz_fd g) 0 1 in
   mret (GzqS.gzoffset_m g r,sd_t d (zt_set_errno (zt_set_sys (d_t d) st) en)) s).
Proof.
  unfold ZHooksS.zliftS. cbn [bindD getD mbind mret ITree.ebind ITree.bind fst snd].
  unfold ZIface.sbind,ZIface.sret. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step. cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs0].
  destruct (SysState.sys_lseek (zt_sys (d_t d)) (zt_errno (d_t d)) (GzStateS.gz_fd g) 0 1) as [[r e] st].
  cbn [Prog.mbind ZHooksS.gs_with ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log ZHooksS.gs_tick ZHooksS.gs0
       rev ZHooksD.replayD bindD modifyD retD mbind mret ITree.ebind ITree.bind fst snd].
  destruct d;reflexivity.
Qed.
