(* [comment removed for export]





 *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DeflKeepSt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dleg (s : deflate_state) : Prop := deflateStateCheck s = false.

(** legality is a function of [sk] *)
Definition legalb (st : Z) : bool :=
  (st =? INIT_STATE) || (st =? GZIP_STATE) || (st =? EXTRA_STATE) || (st =? NAME_STATE)
  || (st =? COMMENT_STATE) || (st =? HCRC_STATE) || (st =? BUSY_STATE) || (st =? FINISH_STATE).
Lemma dleg_sk : forall s, dleg s <-> legalb (sk s) = true.
Proof. intros s. unfold dleg, deflateStateCheck, legalb, sk. cbv zeta. rewrite Bool.negb_false_iff. tauto. Qed.
Lemma dleg_of_sk : forall s s', sk s' = sk s -> dleg s -> dleg s'.
Proof. intros s s' E D. apply dleg_sk. rewrite E. apply dleg_sk. exact D. Qed.
Lemma legal_BUSY : legalb BUSY_STATE = true.   Proof. reflexivity. Qed.
Lemma legal_FINISH : legalb FINISH_STATE = true. Proof. reflexivity. Qed.
Lemma dleg_status : forall s v, legalb v = true -> dleg (set_status s v).
Proof. intros s v Hv. apply dleg_sk. unfold sk. destruct s; cbn. exact Hv. Qed.

(** the header emitters store BUSY_STATE *)
Lemma dleg_zlib_header : forall s, dleg (fst (deflate_zlib_header s)).
Proof. intros s. apply dleg_sk. unfold sk. rewrite (proj2 (deflate_zlib_header_facts s)). reflexivity. Qed.
Lemma dleg_gzip_header : forall s, dleg (fst (deflate_gzip_header s)).
Proof. intros s. apply dleg_sk. unfold sk. rewrite (proj2 (deflate_gzip_header_facts s)). reflexivity. Qed.

(** [deflate_blocks]: the block functions keep status, FINISH_STATE may be stored *)
Lemma dleg_deflate_blocks : forall s flush, dleg s -> dleg (fst (deflate_blocks s flush)).
Proof.
  intros s flush D. unfold deflate_blocks.
  destruct (_ || _ || _); [| exact D].
  destruct (run_compress_func s flush) as [s1 bstate] eqn:RC.
  assert (D1 : dleg s1) by (eapply dleg_of_sk; [| exact D]; pose proof (sk_run_compress_func s flush) as E; rewrite RC in E; exact E).
  set (s2 := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s1 FINISH_STATE else s1).
  assert (D2 : dleg s2) by (subst s2; destruct (_ || _); [apply dleg_status, legal_FINISH| exact D1]). clearbody s2.
  destruct (block_state_eqb bstate need_more || block_state_eqb bstate finish_started).
  { destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst]; [| exact D2]. eapply dleg_of_sk; [| exact D2]. reflexivity. }
  destruct (block_state_eqb bstate block_done); [| exact D2].
  lazymatch goal with |- context [flush_pending ?B] =>
    assert (E3 : sk B = sk s2); [| generalize E3; generalize B; intros s3 E3'] end.
  { destruct (Z.eqb flush Z_PARTIAL_FLUSH); [apply sk_tr_align|].
    destruct (negb (Z.eqb flush Z_BLOCK)); [| reflexivity].
    destruct (Z.eqb flush Z_FULL_FLUSH); [| apply sk_tr_stored_block].
    assert (EX : sk (clear_hash (tr_stored_block s2 None 0 0)) = sk s2) by (rewrite sk_clear_hash; apply sk_tr_stored_block).
    revert EX. generalize (clear_hash (tr_stored_block s2 None 0 0)). intros X EX.   (* never [change] under a concrete state term *)
    destruct (Z.eqb (ds_lookahead X) 0); [change (sk (set_insert (set_block_start (set_strstart X 0) 0) 0)) with (sk X)|]; exact EX. }
  destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending s3))) 0); cbn [fst]; (eapply dleg_of_sk; [| exact D2]);
    [change (sk (set_last_flush (flush_pending s3) (-1))) with (sk (flush_pending s3))|]; rewrite sk_flush_pending; exact E3'.
Qed.

(** THE STATEMENT: deflate() keeps a legal status legal *)
Theorem dleg_deflate_core : forall s flush, dleg s -> dleg (fst (deflate_core s flush)).
Proof.
  intros s flush D. unfold deflate_core.
  destruct (deflateStateCheck s || _ || _); [exact D|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && _); [eapply dleg_of_sk; [apply sk_err_return| exact D]|].
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [eapply dleg_of_sk; [apply sk_err_return| exact D]|].
  cbv zeta.
  match goal with |- dleg (fst (let '(s0, r) := ?P in _)) => set (PR := P) end.
  assert (HP : dleg (fst PR)).
  { subst PR. destruct (negb (Z.eqb (ds_pending (set_last_flush s flush)) 0)).
    - destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0); cbn [fst]; (eapply dleg_of_sk; [| exact D]);
        [change (sk (set_last_flush (flush_pending (set_last_flush s flush)) (-1))) with (sk (flush_pending (set_last_flush s flush)))|];
        rewrite sk_flush_pending; reflexivity.
    - destruct (_ && _ && _); [unfold err_return; cbn [fst]| cbn [fst]]; (eapply dleg_of_sk; [| exact D]); reflexivity. }
  clearbody PR. destruct PR as [s1 [rc1|]]; [exact HP|]. cbn [fst] in HP.
  destruct (Z.eqb (ds_status s1) FINISH_STATE && _); [eapply dleg_of_sk; [apply sk_err_return| exact HP]|].
  set (s2 := if Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0 then set_status s1 BUSY_STATE else s1).
  assert (H2 : dleg s2) by (subst s2; destruct (_ && _); [apply dleg_status, legal_BUSY| exact HP]). clearbody s2.
  set (ZR := if Z.eqb (ds_status s2) INIT_STATE then deflate_zlib_header s2 else (s2, None)).
  assert (H3 : dleg (fst ZR)) by (subst ZR; destruct (Z.eqb (ds_status s2) INIT_STATE); [apply dleg_zlib_header| exact H2]).
  clearbody ZR. destruct ZR as [s3 [rc3|]]; [exact H3|]. cbn [fst] in H3.
  set (GR := if Z.eqb (ds_status s3) GZIP_STATE then deflate_gzip_header s3 else (s3, None)).
  assert (H4 : dleg (fst GR)) by (subst GR; destruct (Z.eqb (ds_status s3) GZIP_STATE); [apply dleg_gzip_header| exact H3]).
  clearbody GR. destruct GR as [s4 [rc4|]]; [exact H4|]. cbn [fst] in H4.
  pose proof (dleg_deflate_blocks s4 flush H4) as H5.
  destruct (deflate_blocks s4 flush) as [s5 [rc5|]]; [exact H5|]. cbn [fst] in H5.
  destruct (negb (Z.eqb flush Z_FINISH)); [exact H5|].
  destruct (Z.leb (ds_wrap s5) 0); [exact H5|].
  pose proof (sk_deflate_trailer s5) as E. destruct (deflate_trailer s5) as [s6 rc6]. cbn [fst] in E |- *.
  eapply dleg_of_sk; [exact E| exact H5].
Qed.

Theorem dleg_deflate_m : forall s zc flush, dleg s -> dleg (fst (deflate_m s zc flush)).
Proof.
  intros s zc flush D. unfold deflate_m.
  pose proof (dleg_deflate_core (set_strm s (cstrm_of_call zc)) flush ltac:(eapply dleg_of_sk; [apply sk_set_strm| exact D])) as H.
  destruct (deflate_core _ flush) as [s1 rc]. exact H.
Qed.
