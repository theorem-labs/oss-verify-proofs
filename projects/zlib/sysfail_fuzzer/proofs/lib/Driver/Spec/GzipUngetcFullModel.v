(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzGrowS_proof GzReadSzPf
  GzUngetcRunS GzRdOpsM GzErrorS ZHooksS GzipUngetcTail.
Local Open Scope Z_scope.

Lemma cleared g h : GzReadSzPf.SZ0 g -> gz_again g<>0 -> h=gz_error_m g 0 None None ->
  GzReadM.gz_rhinv h -> ~GzipUngetcTail.space h ->
  0<gz_size h /\ gz_have h=2*gz_size h /\ gz_err h=0.
Proof.
  intros stationary retry changed read no_room.
  assert (nonzero:gz_size h<>0).
  { intro zero. subst h;change (gz_size g=0) in zero;destruct (stationary zero);lia. }
  pose proof read as (mode & _ & buffers & _).
  assert (size:0<gz_size h) by (destruct buffers as [[zero _]|[size _]];lia).
  destruct (GzGrowS_proof.rhinv_parts h read) as (have & range & _).
  assert (full:gz_have h=2*gz_size h).
  { destruct (Z_lt_dec (gz_have h) (2*gz_size h)) as [fits|large].
    - exfalso. apply no_room;exact (conj mode (conj size (conj have fits))).
    - destruct (range ltac:(lia));lia. }
  split;[exact size|]. split;[exact full|subst h;reflexivity].
Qed.

Lemma after_clear sf f ch h (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  gz_skip h=0 -> 0<=ch -> 0<gz_size h -> gz_have h=2*gz_size h -> gz_err h=0 ->
  GzUngetcRunS.ug_after_ac sf f ch h hk gh=
  ZIface.sbind (GzErrorS.gz_error_h hk h ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room)) (fun hx=>ZIface.sret (-1,hx)) gh.
Proof.
  intros zero positive size full old. unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp.
  rewrite zero,Z.eqb_refl. lazymatch goal with |- _ = ?rhs => change (GzUngetcRunS.ug_tail ch (0,h) hk gh=rhs) end.
  unfold GzUngetcRunS.ug_tail;cbn [fst snd].
  rewrite (proj2 (Z.ltb_ge ch 0) positive),(proj2 (Z.eqb_neq (gz_have h) 0) ltac:(lia)),full,Z.eqb_refl.
  unfold GzReadM.gz_serious;rewrite old;reflexivity.
Qed.
