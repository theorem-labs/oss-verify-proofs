(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWrite_m GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZKillGzR ZLiftSRT.
Import ListNotations.
Open Scope Z_scope.

Local Ltac kif := match goal with |- context [if ?c then _ else _] => destruct c end.

 
Lemma kgz_nn_wbuf_loop : forall fuel g src len put,
  ZKillGzR.kgz_nn (fun hk => GzWrite_m.wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put).
Proof.
  induction fuel as [|f IH]; intros g src len put; cbn [GzWrite_m.wbuf_loop]; [apply ZKillGzR.kgz_nn_ret|]. cbv zeta.
  kif; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_comp_m| intros [r g2]].
  kif; [apply ZKillGzR.kgz_nn_ret| apply IH].
Qed.

 
Lemma kgz_nn_wdir_loop : forall fuel g src len put,
  ZKillGzR.kgz_nn (fun hk => GzWrite_m.wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put).
Proof.
  induction fuel as [|f IH]; intros g src len put; cbn [GzWrite_m.wdir_loop]; [apply ZKillGzR.kgz_nn_ret|]. cbv zeta.
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_comp_x| intros [[r g2] src2]].
  kif; [apply ZKillGzR.kgz_nn_ret|].
  kif; [apply ZKillGzR.kgz_nn_ret| apply IH].
Qed.

 
Lemma kgz_nn_write_m : forall g a src len,
  ZKillGzR.kgz_nn (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof.
  intros g a src len. unfold GzWrite_m.gz_write_m.
  kif; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [kif; [apply ZKillGzR.kgz_nn_init| apply ZKillGzR.kgz_nn_ret]| intros [r0 g1]].
  kif; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [kif; [apply ZKillGzR.kgz_nn_ret| apply ZKillGzR.kgz_nn_zero]| intros [r1 g2]].
  kif; [apply ZKillGzR.kgz_nn_ret|].
  kif; [apply kgz_nn_wbuf_loop|].
  apply ZKillGzR.kgz_nn_bind; [kif; [apply ZKillGzR.kgz_nn_ret| apply ZKillGzR.kgz_nn_comp_m]| intros [r2 g3]].
  kif; [apply ZKillGzR.kgz_nn_ret| apply kgz_nn_wdir_loop].
Qed.

 
Lemma kgz_nn_gzwrite : forall g a src len,
  ZKillGzR.kgz_nn (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof.
  intros g a src len. unfold GzWrite_m.gzwrite_m.
  kif; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g1].
  kif; [| apply kgz_nn_write_m].
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g2; apply ZKillGzR.kgz_nn_ret].
Qed.

 
Lemma kgz_nn_gzfwrite : forall g a src size nitems,
  ZKillGzR.kgz_nn (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
Proof.
  intros g a src size nitems. unfold GzPut_m.gzfwrite_m.
  kif; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g1].
  kif.
  - apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g2; apply ZKillGzR.kgz_nn_ret].
  - cbv zeta. kif; [apply ZKillGzR.kgz_nn_ret|].
    apply ZKillGzR.kgz_nn_bind; [apply kgz_nn_write_m| intros [put g2]; apply ZKillGzR.kgz_nn_ret].
Qed.

 
Lemma kgz_nn_gzputs : forall g a str, ZKillGzR.kgz_nn (fun hk => GzPut_m.gzputs_m hk g a str).
Proof.
  intros g a str. unfold GzPut_m.gzputs_m.
  kif; [apply ZKillGzR.kgz_nn_ret|].
  apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g1]. cbv zeta.
  kif.
  - apply ZKillGzR.kgz_nn_bind; [apply ZKillGzR.kgz_nn_gzerr| intros g2; apply ZKillGzR.kgz_nn_ret].
  - apply ZKillGzR.kgz_nn_bind; [apply kgz_nn_write_m| intros [put g2]; apply ZKillGzR.kgz_nn_ret].
Qed.

 
Lemma reqs0S_of_kgz : forall {A} (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
  ZKillGzR.kgz_nn m -> forall garb, ZLiftSRT.gz_reqs0S garb m.
Proof.
  intros A m H garb gh a gh' L0 E. destruct (H garb gh a gh' E) as (es & L & F).
  rewrite L, L0, app_nil_r. exact F.
Qed.

 
Theorem gzwrite_reqs0S : forall g a src len,
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof. intros g a src len. exact (reqs0S_of_kgz _ (kgz_nn_gzwrite g a src len) ZHooksD.G0). Qed.

Theorem gzfwrite_reqs0S : forall g a src size nitems,
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
Proof. intros g a src size nitems. exact (reqs0S_of_kgz _ (kgz_nn_gzfwrite g a src size nitems) ZHooksD.G0). Qed.

Theorem gzputs_reqs0S : forall g a str, ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzPut_m.gzputs_m hk g a str).
Proof. intros g a str. exact (reqs0S_of_kgz _ (kgz_nn_gzputs g a str) ZHooksD.G0). Qed.
