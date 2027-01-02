(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzBytesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzOpenM GzErrorS.
Import ListNotations.
Open Scope Z_scope.

 
 
 
Section Post.
  Context {St : Type}.

  Definition sm_post {A} (P : A -> Prop) (m : ZIface.SM St A) : Prop :=
    forall s a s', m s = Prog.MRet (a, s') -> P a.

  Lemma sm_post_ret : forall {A} (P : A -> Prop) (a : A), P a -> sm_post P (ZIface.sret a).
  Proof. intros A P a H s a' s' E. unfold ZIface.sret in E. injection E. intros _ <-. exact H. Qed.

  Lemma sm_post_bind : forall {A B} (P : A -> Prop) (m : ZIface.SM St B) (f : B -> ZIface.SM St A),
    (forall b, sm_post P (f b)) -> sm_post P (ZIface.sbind m f).
  Proof.
    intros A B P m f Hf s a s' E. unfold ZIface.sbind in E.
    destruct (m s) as [p| bs k| c| k]; cbn in E; try discriminate.
    exact (Hf (fst p) (snd p) a s' E).
  Qed.
End Post.

 
 
 
Definition opt_bytes_ok (r : option gzst) : Prop := match r with Some g => gz_bytes_ok g | None => True end.

Lemma gz_open_tail_bytes : forall {G} (hk : ZHooksS.gzhooks G) self pblk path gm fd,
  Forall (fun c => 0 < c < 256) path ->
  sm_post opt_bytes_ok (GzOpenM.gz_open_tail hk self pblk path gm fd).
Proof.
  intros G hk self pblk path gm fd HP. unfold GzOpenM.gz_open_tail.
  destruct (gm_mode gm =? GZ_APPEND).
  - apply sm_post_bind. intros _. apply sm_post_ret. exact (gz_bytes_ok_opened _ _ _ _ _ _ HP).
  - destruct (gm_mode gm =? GZ_READ).
    + apply sm_post_bind. intros st. apply sm_post_ret. exact (gz_bytes_ok_opened _ _ _ _ _ _ HP).
    + apply sm_post_ret. exact (gz_bytes_ok_opened _ _ _ _ _ _ HP).
Qed.

Lemma gz_open_m_bytes : forall {G} (hk : ZHooksS.gzhooks G) path fd mode,
  Forall (fun c => 0 < c < 256) path ->
  sm_post opt_bytes_ok (GzOpenM.gz_open_m hk path fd mode).
Proof.
  intros G hk path fd mode HP. unfold GzOpenM.gz_open_m.
  apply sm_post_bind. intros r. destruct r as [[self i0]|]; [|apply sm_post_ret; exact I].
  destruct (gz_mode_of mode) as [gm|].
  - apply sm_post_bind. intros r2. destruct r2 as [[pblk i1]|].
    + destruct (fd =? -1).
      * apply sm_post_bind. intros fd'. destruct (fd' =? -1).
        -- apply sm_post_bind. intros _. apply sm_post_bind. intros _. apply sm_post_ret. exact I.
        -- exact (gz_open_tail_bytes hk self pblk path gm fd' HP).
      * apply sm_post_bind. intros _. exact (gz_open_tail_bytes hk self pblk path gm fd HP).
    + apply sm_post_bind. intros _. apply sm_post_ret. exact I.
  - apply sm_post_bind. intros _. apply sm_post_ret. exact I.
Qed.

 
 
 
Lemma gz_error_h_bytes : forall {G} (hk : ZHooksS.gzhooks G) g err msg, gz_bytes_ok g ->
  (forall s, msg = Some s -> Forall (fun c => 0 < c < 256) s) ->
  sm_post gz_bytes_ok (GzErrorS.gz_error_h hk g err msg).
Proof.
  intros G hk g err msg H HS. unfold GzErrorS.gz_error_h.
  apply sm_post_bind. intros _.
  destruct msg as [s|].
  - destruct (err =? Z_MEM_ERROR).
    + apply sm_post_ret. exact (gz_bytes_ok_error_m g err (Some s) None H HS).
    + apply sm_post_bind. intros r. apply sm_post_ret. exact (gz_bytes_ok_error_m g err (Some s) _ H HS).
  - apply sm_post_ret. exact (gz_bytes_ok_error_m g err None None H HS).
Qed.

 
 
 
Lemma udigits_aux_bytes : forall fuel v, Forall (fun c => 0 < c < 256) (DslBytes.udigits_aux v fuel).
Proof.
  induction fuel as [|f IH]; intros v; cbn; [constructor|].
  destruct (v =? 0); [constructor|].
  apply Forall_app. split; [apply IH|]. constructor; [|constructor].
  pose proof (Z.mod_pos_bound v 10 ltac:(lia)). lia.
Qed.

Lemma sdecZ_bytes : forall v, Forall (fun c => 0 < c < 256) (DslBytes.sdecZ v).
Proof.
  intros v. unfold DslBytes.sdecZ, DslBytes.udecZ.
  destruct (v <? 0).
  - constructor; [lia|]. destruct (- v =? 0); [constructor; [lia| constructor]| apply udigits_aux_bytes].
  - destruct (v =? 0); [constructor; [lia| constructor]| apply udigits_aux_bytes].
Qed.

Lemma gzdopen_path_bytes : forall fd,
  Forall (fun c => 0 < c < 256) (DslBytes.s "<fd:"%string ++ DslBytes.sdecZ fd ++ DslBytes.s ">"%string).
Proof.
  intros fd. apply Forall_app. split.
  - vm_compute. repeat constructor; lia.
  - apply Forall_app. split; [apply sdecZ_bytes|]. vm_compute. repeat constructor; lia.
Qed.
