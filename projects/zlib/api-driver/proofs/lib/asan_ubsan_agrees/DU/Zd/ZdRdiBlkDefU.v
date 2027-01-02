(*        (          ; "U-MODEL rows 18 / 19",             's order of        and        (a): ONE new predicate BESIDE
   ZdRdiDefU.dsk_rdi, never inside its 6-tuple): [dsk_blk ds], the two block-boundary facts of a represented deflate
   stream that zlib 1.4's own code gives and that the driver's patches 18 (D2) and 19 (C1) used to stand in for.
   STATEMENT ONLY, plus the two feed lemmas. Model level, image free.
   - [r_lf2] (row 18): while no deflate() has run since the last reset (last_flush = -2) the window is at a block
     boundary with nothing looked ahead. It is the RDI text's own LF2 of its first revision, retired at 1.3.1 because
     1.3.1's deflateResetKeep kept strstart / block_start / lookahead; 1.4's stores block_start := strstart and
     lookahead := 0 (Api14.deflateResetKeep14; listing                           l.7205 .. 7213). Its per-call rows are
     s5's (DU/Zd/ZdRdiLf2U, to come).
   - [r_symlo] (row 19): pending symbols cover at least one window byte. At 1.3.1 a raw deflateSetDictionary in
     mid-block broke it; 1.4 refuses that call (Api14.deflateSetDictionary14_m; listing l.6631 .. 6633). Its keeping
     across deflate() is s2's. If s2's hunt kills it, [dsk_blk] loses this conjunct and [symlo_c1_false], and nothing
     else here changes.
   FEEDS: [lf2_d2_false] gives deflateParams_stmt's premise `dslp_params_d2 .. = false`, [symlo_c1_false] its premise
   `dslp_params_c1 .. = false` (DU/Zd/ZdStmt2DU l.231, l.233), for every level and strategy. No Admitted, no Axiom. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
Local Open Scope Z_scope.

(** row 18: no deflate() since the last reset -> a block boundary, nothing looked ahead *)
Definition r_lf2 (ds : deflate_state) : Prop :=
  ds_last_flush ds = -2 -> ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0.
(** row 19: pending symbols cover at least one window byte *)
Definition r_symlo (ds : deflate_state) : Prop :=
  ds_level ds <> 0 -> ds_sym_next ds <> 0 -> ds_block_start ds < ds_strstart ds.

(** THE PREDICATE that rides beside dsk_rdi *)
Definition dsk_blk (ds : deflate_state) : Prop := r_lf2 ds /\ r_symlo ds.

(** patch 18 (D2) never says yes *)
Theorem lf2_d2_false : forall ds level strategy, r_lf2 ds -> ZArmsD.dslp_params_d2 ds level strategy = false.
Proof.
  intros ds level strategy LF. unfold ZArmsD.dslp_params_d2. cbv zeta.
  match goal with |- (if ?c then _ else _) = _ => destruct c eqn:G end; [reflexivity|].
  apply Bool.orb_false_iff in G. destruct G as [_ G]. apply Bool.negb_false_iff in G. apply Z.eqb_eq in G.
  destruct (LF G) as [E1 E2].
  match goal with |- (if ?c then _ else _) = _ => destruct c end; [reflexivity|].
  rewrite E1, E2, Z.eqb_refl. reflexivity.
Qed.

(** patch 19 (C1) never says yes *)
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

(** both feeds from the one predicate *)
Corollary blk_d2_false : forall ds level strategy, dsk_blk ds -> ZArmsD.dslp_params_d2 ds level strategy = false.
Proof. intros ds level strategy [LF _]. exact (lf2_d2_false ds level strategy LF). Qed.
Corollary blk_c1_false : forall ds level strategy, dsk_blk ds -> ZArmsD.dslp_params_c1 ds level strategy = false.
Proof. intros ds level strategy [_ SL]. exact (symlo_c1_false ds level strategy SL). Qed.
