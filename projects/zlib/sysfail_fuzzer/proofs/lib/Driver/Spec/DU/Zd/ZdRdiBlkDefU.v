(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Local Open Scope Z_scope.

 
Definition r_lf2 (ds : deflate_state) : Prop :=
  ds_last_flush ds = -2 -> ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0.
 
Definition r_symlo (ds : deflate_state) : Prop :=
  ds_level ds <> 0 -> ds_sym_next ds <> 0 -> ds_block_start ds < ds_strstart ds.

 
Definition dsk_blk (ds : deflate_state) : Prop := r_lf2 ds /\ r_symlo ds.

 
Theorem lf2_d2_false : forall ds level strategy, r_lf2 ds -> ZArmsD.dslp_params_d2 ds level strategy = false.
Proof.
  intros ds level strategy LF. unfold ZArmsD.dslp_params_d2. cbv zeta.
  match goal with |- (if ?c then _ else _) = _ => destruct c eqn:G end; [reflexivity|].
  apply Bool.orb_false_iff in G. destruct G as [_ G]. apply Bool.negb_false_iff in G. apply Z.eqb_eq in G.
  destruct (LF G) as [E1 E2].
  match goal with |- (if ?c then _ else _) = _ => destruct c end; [reflexivity|].
  rewrite E1, E2, Z.eqb_refl. reflexivity.
Qed.

 
Theorem symlo_c1_false : forall ds level strategy, r_symlo ds -> ZArmsD.dslp_params_c1 ds level strategy = false.
Proof.
  intros ds level strategy SL. unfold ZArmsD.dslp_params_c1. cbv zeta.
  match goal with |- (if ?c then _ else _) = _ => destruct c end; [reflexivity|].
  destruct (Z.eqb_spec (ds_level ds) 0) as [L0|L1]; cbn [negb];
    [rewrite Bool.andb_false_r; reflexivity|].
  destruct (Z.eqb_spec (ds_sym_next ds) 0) as [S0|S1]; cbn [negb];
    [rewrite Bool.andb_false_r; reflexivity|].
  assert (E : (ds_strstart ds =? ds_block_start ds) = false).
  { apply Z.eqb_neq. pose proof (SL L1 S1) as H. intros X. rewrite X in H. exact (Z.lt_irrefl _ H). }
  rewrite E, Bool.andb_false_r. reflexivity.
Qed.

 
Corollary blk_d2_false : forall ds level strategy, dsk_blk ds -> ZArmsD.dslp_params_d2 ds level strategy = false.
Proof. intros ds level strategy [LF _]. exact (lf2_d2_false ds level strategy LF). Qed.
Corollary blk_c1_false : forall ds level strategy, dsk_blk ds -> ZArmsD.dslp_params_c1 ds level strategy = false.
Proof. intros ds level strategy [_ SL]. exact (symlo_c1_false ds level strategy SL). Qed.
