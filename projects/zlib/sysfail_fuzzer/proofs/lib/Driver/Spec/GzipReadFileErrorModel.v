(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzReadM ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import ListNotations. Local Open Scope Z_scope.

Definition report (err:Z) (bytes:list Z) := err<>SysState.EAGAIN \/ bytes=[].
Definition flagged g err := if err=?SysState.EAGAIN then gz_set_again 1 g else g.
Definition after_error g n got :=
  let h:=GzipReadFileModel.advance g got in
  if (negb (n-got=?0) && negb (gz_eof h=?0))%bool then gz_set_past 1 h else h.

Lemma reported_load message fail garb g n t sc cfg sy e log r bytes next err :
  r<0 -> report err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0=(r,bytes,next,err) ->
  GzReadM.gz_load_m message fail (ZHooksS.hooksS garb) g n (ZHooksS.mkGS t sc cfg sy e log) =
    ZIface.sbind (fail _ (ZHooksS.hooksS garb) (flagged (gz_set_again 0 g) err) ZIface.Z_ERRNO (Some (message err)))
      (fun h=>ZIface.sret (-1,bytes,h)) (ZHooksS.mkGS t sc cfg next err log).
Proof.
  intros negative reports run. unfold flagged. destruct (Z.eqb_spec err SysState.EAGAIN) as [retry|other].
  - destruct reports as [neq|none];[contradiction|].
    exact (GzLoadKitP.gz_load_m_run_again_err message fail garb g n t sc cfg sy e log r bytes next err run negative retry none).
  - exact (GzLoadKitP.gz_load_m_run_err message fail garb g n t sc cfg sy e log r bytes next err run negative other).
Qed.

Theorem read message fail look decomp garb fuel sf ff n g t sc cfg sy e log r bytes next err :
  0<n<=32768 -> GzipReadFileModel.direct g n -> gz_again g=0 -> r<0 -> report err bytes ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] sy 0=(r,bytes,next,err) ->
  GzReadM.gz_read_m message fail look decomp (ZHooksS.hooksS garb) (S fuel) sf ff n g (ZHooksS.mkGS t sc cfg sy e log) =
  ZIface.sbind (fail _ (ZHooksS.hooksS garb) (flagged g err) ZIface.Z_ERRNO (Some (message err)))
    (fun h=>ZIface.sret (bytes,after_error h n (Z.of_nat (length bytes)))) (ZHooksS.mkGS t sc cfg next err log).
Proof.
  intros width (skip & empty & pending & how & large) again negative reports run.
  assert (unchanged:gz_set_again 0 g=g) by (rewrite <-again;destruct g;reflexivity).
  pose proof (reported_load message fail garb g n t sc cfg sy e log r bytes next err negative reports run) as load.
  rewrite unchanged in load.
  assert (readable:((negb (gz_eof g=?0)) && (gz_avail_in g=?0))%bool=false).
  { destruct pending as [eof|avail];[now rewrite eof,Z.eqb_refl|rewrite (proj2 (Z.eqb_neq _ _) avail);apply Bool.andb_false_r]. }
  unfold GzReadM.gz_read_m. rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),skip,Z.eqb_refl.
  cbn [ZIface.sret ZIface.sbind Prog.mbind fst snd]. change (0 =? -1) with false.
  unfold ZIface.sbind at 1. cbn [GzReadM.gz_read_loop].
  rewrite empty,Z.eqb_refl,readable,how,(Z.min_l n 4294967295 ltac:(lia)).
  change (COPY =? LOOK) with false. rewrite (proj2 (Z.ltb_ge _ _) large),Z.eqb_refl.
  cbn [negb orb andb ZIface.sbind ZIface.sret Prog.mbind fst snd].
  unfold ZIface.sbind. rewrite load. unfold ZIface.sbind. rewrite !ZIface.mbind_assoc'.
  f_equal. extensionality result. destruct result as [h gs].
  cbn [ZIface.sret Prog.mbind fst snd app]. rewrite Bool.orb_true_r. reflexivity.
Qed.
