(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit NoExitDrv SpineNoExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Arms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis HM : forall n, noexitM (dmalloc n).
  Hypothesis HF : forall p, noexitM (dfree p).
  Hint Resolve HM HF : nx.
  Ltac nxA := nxD; try apply HM; try apply HF.

   
  Lemma nx_replayD : forall l, noexitD (T:=DslZlibS.zt) (H:=DslZlibS.zobj) (ZHooksD.replayD dmalloc dfree l).
  Proof.
    induction l as [|e l IH]; cbn [ZHooksD.replayD]; [nxA|].
    destruct e; cbv zeta; nxA; try exact IH.
  Qed.
  Hint Resolve nx_replayD : nx.
  Lemma nx_zliftD : forall A req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A),
    noexitD (T:=DslZlibS.zt) (H:=DslZlibS.zobj) (ZHooksD.zliftD dmalloc dfree req garb m).
  Proof. intros. unfold ZHooksD.zliftD. cbv zeta. nxA; try apply nx_replayD. Qed.
  Lemma nx_zliftZC : forall A req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A),
    noexitD (ZHooksS.zliftZC dmalloc dfree req garb m).
  Proof. intros. unfold ZHooksS.zliftZC. cbv zeta. nxA; try apply nx_replayD. Qed.
  Lemma nx_zliftS : forall A garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
    noexitD (ZHooksS.zliftS dmalloc dfree garb m).
  Proof. intros. unfold ZHooksS.zliftS. cbv zeta. nxA; try apply nx_replayD. Qed.
  Hint Resolve nx_zliftD nx_zliftZC nx_zliftS : nx.

   
  Lemma nx_zkillD_def : forall z ds, noexitD (ZArmsD.zkillD_def dmalloc dfree z ds).
  Proof. intros. unfold ZArmsD.zkillD_def. cbv zeta. nxA. Qed.
  Lemma nx_zkillD_inf : forall z st, noexitD (ZArmsD.zkillD_inf dmalloc dfree z st).
  Proof. intros. unfold ZArmsD.zkillD_inf. cbv zeta. nxA. Qed.
  Lemma nx_zkillD_gz : forall g, noexitD (ZArmsD.zkillD_gz dmalloc dfree g).
  Proof. intros. unfold ZArmsD.zkillD_gz. cbv zeta. nxA. Qed.
  Hint Resolve nx_zkillD_def nx_zkillD_inf nx_zkillD_gz : nx.
  #[local] Abbreviation KILL := (DslZlibDS.z_killS (ZArmsD.zkillD_def dmalloc dfree) (ZArmsD.zkillD_inf dmalloc dfree)
                                   (ZArmsD.zkillD_gz dmalloc dfree)).
  Lemma nx_KILL : forall k p n, noexitD (KILL k p n).
  Proof. intros k p n. unfold DslZlibDS.z_killS. destruct p as [[]|]; first [apply nx_zkillD_def | apply nx_zkillD_inf | apply nx_zkillD_gz | apply noexitD_ret]. Qed.
  Hint Resolve nx_KILL : nx.
  Lemma nx_dsl_hput_K : forall L k p n, noexitD (dsl_hput L KILL k p n).
  Proof. intros. unfold dsl_hput. nxA; try (apply nx_dsl_hclear; exact nx_KILL). Qed.
  Lemma nx_dsl_hdrop_K : forall L k, noexitD (dsl_hdrop L KILL k).
  Proof. intros. unfold dsl_hdrop. nxA; try (apply nx_dsl_hclear; exact nx_KILL). Qed.
  Hint Resolve nx_dsl_hput_K nx_dsl_hdrop_K : nx.

   
  Lemma nx_stageD : forall c k, noexitD (St:=St) (ptr:=ptr) (ZArmsD.stageD c k).
  Proof. intros. unfold ZArmsD.stageD. cbv zeta. nxA. Qed.
  Lemma nx_keepD : forall k p, noexitD (ZArmsD.keepD dmalloc dfree k p).
  Proof. intros. unfold ZArmsD.keepD. cbv zeta. nxA. Qed.
  Lemma nx_want_def : noexitD (ZArmsGen.want_def dmalloc dfree get_so set_so).
  Proof. unfold ZArmsGen.want_def. cbv zeta. nxA. Qed.
  Lemma nx_want_inf : noexitD (ZArmsGen.want_inf dmalloc dfree get_so set_so).
  Proof. unfold ZArmsGen.want_inf. cbv zeta. nxA. Qed.
  Lemma nx_note_msg : forall z, noexitD (ptr:=ptr) (ZArmsGen.note_msg get_so set_so z).
  Proof. intros. unfold ZArmsGen.note_msg. cbv zeta. nxA. Qed.
  Lemma nx_report_ihdr : forall w, noexitD (ptr:=ptr) (ZArmsGen.report_ihdr get_so set_so w).
  Proof. intros. unfold ZArmsGen.report_ihdr. cbv zeta. nxA. Qed.
  Lemma nx_hd_put_sync : forall i h, noexitD (St:=St) (ptr:=ptr) (ZArmsGen.hd_put_sync i h).
  Proof. intros. unfold ZArmsGen.hd_put_sync. cbv zeta. nxA. Qed.
  Lemma nx_dsl_cstr : forall L c, noexitD (T:=DslZlibS.zt) (H:=DslZlibS.zobj) (dsl_cstr dmalloc L c).
  Proof. intros. unfold dsl_cstr. cbv zeta. nxA. Qed.
  Hint Resolve nx_stageD nx_keepD nx_want_def nx_want_inf nx_note_msg nx_report_ihdr nx_hd_put_sync nx_dsl_cstr : nx.

End Arms.

 
Hint Resolve nx_raw_malloc nx_raw_free nx_zliftD nx_zliftZC nx_zliftS nx_stageD nx_keepD nx_want_def nx_want_inf
  nx_note_msg nx_report_ihdr nx_hd_put_sync nx_dsl_cstr nx_KILL nx_dsl_hput_K nx_dsl_hdrop_K nx_replayD : nx.
Ltac nxI := nxD; try apply nx_raw_malloc; try apply nx_raw_free.
Lemma nx_op_info_r2P : noexitD (ZArmsGen.op_info_r2 (ptr:=bptr) ps_so set_so_ps).
Proof. unfold ZArmsGen.op_info_r2. cbv zeta. nxI. Qed.
Lemma nx_op_compressP : noexitD (ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_compress. cbv zeta. nxI. Qed.
Lemma nx_op_uncompressP : noexitD (ZArmsGen.op_uncompress raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_uncompress. cbv zeta. nxI. Qed.
Lemma nx_op_def_newP : noexitD (ZArmsGen.op_def_new raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_new. cbv zeta. nxI. Qed.
Lemma nx_op_def_params_r2P : noexitD (ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_params_r2. cbv zeta. nxI. Qed.
Lemma nx_op_def_tuneP : noexitD (ZArmsGen.op_def_tune raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_tune. cbv zeta. nxI. Qed.
Lemma nx_op_def_setdictP : noexitD (ZArmsGen.op_def_setdict raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_setdict. cbv zeta. nxI. Qed.
Lemma nx_op_def_getdict_r2P : noexitD (ZArmsGen.op_def_getdict_r2 raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_getdict_r2. cbv zeta. nxI. Qed.
Lemma nx_op_def_headerP : noexitD (ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_header. cbv zeta. nxI. Qed.
Lemma nx_op_def_primeP : noexitD (ZArmsGen.op_def_prime raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_prime. cbv zeta. nxI. Qed.
Lemma nx_op_def_push_r2P : noexitD (ZArmsGen.op_def_push_r2 raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_push_r2. cbv zeta. nxI. Qed.
Lemma nx_op_def_queryP : noexitD (ZArmsGen.op_def_query raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_query. cbv zeta. nxI. Qed.
Lemma nx_op_def_copyP : noexitD (ZArmsGen.op_def_copy raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_copy. cbv zeta. nxI. Qed.
Lemma nx_op_def_reset_r2P : noexitD (ZArmsGen.op_def_reset_r2 raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_def_reset_r2. cbv zeta. nxI. Qed.
Lemma nx_op_inf_newP : noexitD (ZArmsGen.op_inf_new raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_new. cbv zeta. nxI. Qed.
Lemma nx_op_inf_reset_r2P : noexitD (ZArmsGen.op_inf_reset_r2 raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_reset_r2. cbv zeta. nxI. Qed.
Lemma nx_op_inf_setdictP : noexitD (ZArmsGen.op_inf_setdict raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_setdict. cbv zeta. nxI. Qed.
Lemma nx_op_inf_getdictP : noexitD (ZArmsGen.op_inf_getdict raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_getdict. cbv zeta. nxI. Qed.
Lemma nx_op_inf_headerP : noexitD (ZArmsGen.op_inf_header raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_header. cbv zeta. nxI. Qed.
Lemma nx_op_inf_primeP : noexitD (ZArmsGen.op_inf_prime raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_prime. cbv zeta. nxI. Qed.
Lemma nx_op_inf_pushP : noexitD (ZArmsGen.op_inf_push raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_push. cbv zeta. nxI. Qed.
Lemma nx_op_inf_query_r2P : noexitD (ZArmsGen.op_inf_query_r2 raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_query_r2. cbv zeta. nxI. Qed.
Lemma nx_op_inf_sync_r2P : noexitD (ZArmsGen.op_inf_sync_r2 raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_sync_r2. cbv zeta. nxI. Qed.
Lemma nx_op_inf_copyP : noexitD (ZArmsGen.op_inf_copy raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_copy. cbv zeta. nxI. Qed.
Lemma nx_op_inf_backP : noexitD (ZArmsGen.op_inf_back raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_inf_back. cbv zeta. nxI. Qed.
Lemma nx_op_endP : noexitD (ZArmsGen.op_end raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_end. cbv zeta. nxI. Qed.
Lemma nx_op_checksumP : noexitD (ZArmsGen.op_checksum (ptr:=bptr) ps_so set_so_ps).
Proof. unfold ZArmsGen.op_checksum. cbv zeta. nxI. Qed.
Lemma nx_op_mutateP : noexitD (ZArmsGen.op_mutate raw_malloc raw_free ps_so set_so_ps).
Proof. unfold ZArmsGen.op_mutate. cbv zeta. nxI. Qed.
Lemma nx_z_stepD_allP : forall op, noexitD (ZArmsGen.z_stepD_allP op).
Proof.
  intros op. unfold ZArmsGen.z_stepD_allP, ZArmsGen.z_stepD_all.
  repeat (lazymatch goal with |- noexitD (match ?x with _ => _ end) => destruct x end; cbv beta iota).
  all: lazymatch goal with
    | |- noexitD (ZArmsGen.op_info_r2 _ _) => exact nx_op_info_r2P
    | |- noexitD (ZArmsGen.op_compress _ _ _ _) => exact nx_op_compressP
    | |- noexitD (ZArmsGen.op_uncompress _ _ _ _) => exact nx_op_uncompressP
    | |- noexitD (ZArmsGen.op_def_new _ _ _ _) => exact nx_op_def_newP
    | |- noexitD (ZArmsGen.op_def_params_r2 _ _ _ _) => exact nx_op_def_params_r2P
    | |- noexitD (ZArmsGen.op_def_tune _ _ _ _) => exact nx_op_def_tuneP
    | |- noexitD (ZArmsGen.op_def_setdict _ _ _ _) => exact nx_op_def_setdictP
    | |- noexitD (ZArmsGen.op_def_getdict_r2 _ _ _ _) => exact nx_op_def_getdict_r2P
    | |- noexitD (ZArmsGen.op_def_header _ _ _ _) => exact nx_op_def_headerP
    | |- noexitD (ZArmsGen.op_def_prime _ _ _ _) => exact nx_op_def_primeP
    | |- noexitD (ZArmsGen.op_def_push_r2 _ _ _ _) => exact nx_op_def_push_r2P
    | |- noexitD (ZArmsGen.op_def_query _ _ _ _) => exact nx_op_def_queryP
    | |- noexitD (ZArmsGen.op_def_copy _ _ _ _) => exact nx_op_def_copyP
    | |- noexitD (ZArmsGen.op_def_reset_r2 _ _ _ _) => exact nx_op_def_reset_r2P
    | |- noexitD (ZArmsGen.op_inf_new _ _ _ _) => exact nx_op_inf_newP
    | |- noexitD (ZArmsGen.op_inf_reset_r2 _ _ _ _) => exact nx_op_inf_reset_r2P
    | |- noexitD (ZArmsGen.op_inf_setdict _ _ _ _) => exact nx_op_inf_setdictP
    | |- noexitD (ZArmsGen.op_inf_getdict _ _ _ _) => exact nx_op_inf_getdictP
    | |- noexitD (ZArmsGen.op_inf_header _ _ _ _) => exact nx_op_inf_headerP
    | |- noexitD (ZArmsGen.op_inf_prime _ _ _ _) => exact nx_op_inf_primeP
    | |- noexitD (ZArmsGen.op_inf_push _ _ _ _) => exact nx_op_inf_pushP
    | |- noexitD (ZArmsGen.op_inf_query_r2 _ _ _ _) => exact nx_op_inf_query_r2P
    | |- noexitD (ZArmsGen.op_inf_sync_r2 _ _ _ _) => exact nx_op_inf_sync_r2P
    | |- noexitD (ZArmsGen.op_inf_copy _ _ _ _) => exact nx_op_inf_copyP
    | |- noexitD (ZArmsGen.op_inf_back _ _ _ _) => exact nx_op_inf_backP
    | |- noexitD (ZArmsGen.op_end _ _ _ _) => exact nx_op_endP
    | |- noexitD (ZArmsGen.op_checksum _ _) => exact nx_op_checksumP
    | |- noexitD (ZArmsGen.op_mutate _ _ _ _) => exact nx_op_mutateP
  end.
Qed.
