(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS DslZlibS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gs0_zexit : forall {ptr : Type} (g : ZHooksS.zgS) (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj),
  ZHooksS.gs_sched32 g = DState.d_sched32 d -> ZHooksS.gs_cfg g = DState.d_cfg d -> ZHooksS.gs_log g = [] ->
  ZHooksS.gs0 (ZliftSKitP.zexit g d) = g.
Proof.
  intros ptr g d E1 E2 E3. destruct g as [t sc cf sy er lg].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in E1, E2, E3. subst sc cf lg.
  destruct d. destruct d_t. reflexivity.
Qed.

Lemma gz_error_h_set_in : forall (garb : Z -> Z -> Z) (X : option (N * list Z)) (g : gzst) (err : Z)
    (msg : option (list Z)) (gh : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) (gz_set_in X g) err msg gh
  = Prog.mbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh)
      (fun r => Prog.MRet (gz_set_in X (fst r), snd r)).
Proof.
  intros garb X g err msg gh.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, ZIface.sbind, ZIface.sret.
  change (gz_msg_freed (gz_set_in X g)) with (gz_msg_freed g).
  change (gz_msg_size (gz_set_in X g)) with (gz_msg_size g).
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|];
    cbn [ZHooksS.hooksS ZHooksS.gh_free ZHooksS.gh_malloc ZHooksS.tramp_free ZHooksS.tramp_alloc Prog.mbind fst snd];
    unfold gz_error_m, ZHooksS.tramp_alloc;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [Prog.mbind fst snd option_map]; reflexivity.
Qed.

 
Lemma gz_error_h_in : forall (garb : Z -> Z -> Z) (g g2 : gzst) (err : Z) (msg : option (list Z)) (gh gh2 : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (g2, gh2) -> gz_in g2 = gz_in g.
Proof.
  intros garb g g2 err msg gh gh2 H.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, ZIface.sbind, ZIface.sret in H.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|];
    cbn [ZHooksS.hooksS ZHooksS.gh_free ZHooksS.gh_malloc ZHooksS.tramp_free ZHooksS.tramp_alloc Prog.mbind fst snd] in H;
    unfold ZHooksS.tramp_alloc in H; repeat match type of H with context [if ?c then _ else _] => destruct c end;
    cbn [Prog.mbind fst snd option_map] in H; injection H as <- _; unfold gz_error_m;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
    reflexivity.
Qed.

 
Lemma gz_set_in_set_in : forall X Y g, gz_set_in X (gz_set_in Y g) = gz_set_in X g.
Proof. reflexivity. Qed.
Lemma gz_set_in_self : forall g, gz_set_in (gz_in g) g = g.
Proof. intros g. destruct g. reflexivity. Qed.

 
Lemma gz_blks_set_in : forall g b x y, gz_in g = Some (b, x) -> gz_blks (gz_set_in (Some (b, y)) g) = gz_blks g.
Proof. intros g b x y H. destruct g. cbn in H. subst. reflexivity. Qed.
Lemma gz_blks_set_again : forall n g, gz_blks (gz_set_again n g) = gz_blks g.
Proof. intros n g. destruct g. reflexivity. Qed.
Lemma gz_in_set_again : forall n g, gz_in (gz_set_again n g) = gz_in g.
Proof. intros n g. destruct g. reflexivity. Qed.
Lemma gz_in_set_in : forall X g, gz_in (gz_set_in X g) = X.
Proof. intros X g. destruct g. reflexivity. Qed.
Lemma gz_path_ok_set_in : forall X g, GzPathS.gz_path_ok g -> GzPathS.gz_path_ok (gz_set_in X g).
Proof. intros X g H. destruct g. exact H. Qed.
Lemma gz_path_ok_set_again : forall n g, GzPathS.gz_path_ok g -> GzPathS.gz_path_ok (gz_set_again n g).
Proof. intros n g H. destruct g. exact H. Qed.

 
Lemma gz_msg_freed_set_in : forall X g, gz_msg_freed (gz_set_in X g) = gz_msg_freed g.
Proof. intros X g. destruct g. reflexivity. Qed.
Lemma gz_msg_freed_set_again : forall n g, gz_msg_freed (gz_set_again n g) = gz_msg_freed g.
Proof. intros n g. destruct g. reflexivity. Qed.
Lemma msg_freed_in : forall g b, gz_msg_freed g = Some b -> exists s, gz_msg g = GzMsg b s.
Proof.
  intros g b H. unfold gz_msg_freed in H. destruct (gz_msg g) eqn:E.
  all: try discriminate H.
  all: match type of H with context [if ?c then _ else _] => destruct c end; [discriminate H|].
  all: injection H as <-; eexists; reflexivity.
Qed.
