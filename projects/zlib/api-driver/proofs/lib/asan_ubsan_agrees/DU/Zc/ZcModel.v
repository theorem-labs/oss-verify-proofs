(** * DU/Zc/ZcModel: model facts for ZC (unit-d). compress2's model calls [deflate_m]; the deflate contract states
    [deflate_gm] with the header record the state's gzhead names. On a stream with no gz header (gzhead 0, a status
    outside the four header states), the record is never read and the two agree ([deflate_gm_null]). compress2's
    streams are such: deflateInit2_ leaves gzhead 0 (ZdStmtDU r7), deflate never sets it, and srep_def's dsk_legal
    excludes the header states. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DslModelEq GzHeader DeflateGz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma gzhead_bi_flush : forall s, ds_gzhead (bi_flush s) = ds_gzhead s.
Proof. intros s. unfold bi_flush. destruct (_ =? 16); [|destruct (_ <=? _)]; reflexivity. Qed.

Lemma gzhead_flush_pending : forall s, ds_gzhead (flush_pending s) = ds_gzhead s.
Proof.
  intros s. unfold flush_pending, tr_flush_bits. cbv zeta.
  rewrite <- (gzhead_bi_flush s). generalize (bi_flush s). intros x.
  destruct (_ <? _); destruct (_ =? 0); try reflexivity; destruct (_ =? 0); reflexivity.
Qed.

Lemma gzhead_putShortMSB : forall s b, ds_gzhead (putShortMSB s b) = ds_gzhead s.
Proof. intros s b. unfold putShortMSB, put_byte. cbv zeta. rewrite !gzhead_set_pending, !gzhead_set_pending_buf. reflexivity. Qed.

Lemma gzhead_zlib_header : forall s, ds_gzhead (fst (deflate_zlib_header s)) = ds_gzhead s.
Proof.
  intros s. unfold deflate_zlib_header. cbv zeta.
  lazymatch goal with |- context [flush_pending ?x] => pose proof (gzhead_flush_pending x) as E;
    destruct (negb (ds_pending (flush_pending x) =? 0)) end;
  cbn [fst]; rewrite ?gzhead_set_last_flush, E, gzhead_set_status, gzhead_set_strm;
  lazymatch goal with |- ds_gzhead (if ?c then _ else _) = _ => destruct c end;
  rewrite ?gzhead_putShortMSB; reflexivity.
Qed.

(** outside its state, each gz header step does nothing *)
Lemma extra_none : forall gzh s, ds_status s <> EXTRA_STATE -> deflate_extra_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_extra_state. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.
Lemma name_none : forall gzh s, ds_status s <> NAME_STATE -> deflate_name_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_name_state. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.
Lemma comment_none : forall gzh s, ds_status s <> COMMENT_STATE -> deflate_comment_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_comment_state. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.
Lemma hcrc_none : forall gzh s, ds_status s <> HCRC_STATE -> deflate_hcrc_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_hcrc_state. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

(** with gzhead 0 and no header state, [deflate_core_g] is [deflate_core] *)
Lemma core_g_null : forall gzh s f, ds_gzhead s = 0 ->
  ds_status s <> EXTRA_STATE -> ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE ->
  deflate_core_g gzh s f = deflate_core s f.
Proof.
  intros gzh s f G0 N1 N2 N3 N4. unfold deflate_core_g, deflate_core.
  destruct (deflateStateCheck s || Z.ltb Z_BLOCK f || Z.ltb f 0); [reflexivity|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb f Z_FINISH)); [reflexivity|].
  destruct (Z.eqb (cs_avail_out (ds_strm s)) 0); [reflexivity|].
  cbv zeta.
  match goal with |- (let '(_, _) := ?P in _) = _ => destruct P as [s1 r1] eqn:E1 end.
  assert (S1 : ds_status s1 = ds_status s /\ ds_gzhead s1 = 0).
  { destruct (negb (ds_pending (set_last_flush s f) =? 0)).
    - destruct (Z.eqb (cs_avail_out (ds_strm (flush_pending (set_last_flush s f)))) 0); injection E1 as <- _;
        rewrite ?status_set_last_flush, ?gzhead_set_last_flush, status_flush_pending, gzhead_flush_pending,
          status_set_last_flush, gzhead_set_last_flush; (split; [reflexivity| exact G0]).
    - destruct (Z.eqb (cs_avail_in (ds_strm (set_last_flush s f))) 0 && Z.leb (RANK f) (RANK (ds_last_flush s))
                && negb (Z.eqb f Z_FINISH)); cbn in E1; injection E1 as <- _;
        unfold err_return; rewrite ?status_set_strm, ?gzhead_set_strm, status_set_last_flush, gzhead_set_last_flush;
        (split; [reflexivity| exact G0]). }
  destruct S1 as [S1 G1]. clear E1.
  destruct r1 as [rc|]; [reflexivity|].
  destruct (Z.eqb (ds_status s1) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s1)) 0)); [reflexivity|].
  set (s2 := if Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0 then set_status s1 BUSY_STATE else s1).
  assert (S2 : (ds_status s2 = ds_status s \/ ds_status s2 = BUSY_STATE) /\ ds_gzhead s2 = 0).
  { subst s2. destruct (Z.eqb (ds_status s1) INIT_STATE && Z.eqb (ds_wrap s1) 0);
      rewrite ?status_set_status, ?gzhead_set_status; split; auto. }
  clearbody s2. destruct S2 as [S2 G2].
  match goal with |- (let '(_, _) := ?P in _) = _ => destruct P as [s3 r3] eqn:E3 end.
  assert (S3 : (ds_status s3 = ds_status s \/ ds_status s3 = BUSY_STATE) /\ ds_gzhead s3 = 0).
  { destruct (Z.eqb (ds_status s2) INIT_STATE).
    - pose proof (proj2 (deflate_zlib_header_facts s2)) as Z1. pose proof (gzhead_zlib_header s2) as Z2.
      rewrite E3 in Z1, Z2. cbn [fst] in Z1, Z2. split; [right; exact Z1| rewrite Z2; exact G2].
    - injection E3 as <- _. split; [exact S2| exact G2]. }
  destruct S3 as [S3 G3]. clear E3.
  destruct r3 as [rc|]; [reflexivity|].
  destruct (Z.eqb (ds_status s3) GZIP_STATE) eqn:GZ.
  - rewrite (deflate_gzip_header_g_null gzh s3 G3).
    destruct (deflate_gzip_header s3) as [s4 r4] eqn:E4.
    pose proof (proj2 (deflate_gzip_header_facts s3)) as Z1. rewrite E4 in Z1. cbn [fst] in Z1.
    destruct r4 as [rc|]; [reflexivity|].
    assert (NS : ds_status s4 <> EXTRA_STATE /\ ds_status s4 <> NAME_STATE /\ ds_status s4 <> COMMENT_STATE
                 /\ ds_status s4 <> HCRC_STATE)
      by (rewrite Z1; unfold BUSY_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia).
    destruct NS as (X1 & X2 & X3 & X4).
    rewrite (extra_none gzh s4 X1); cbv beta iota. rewrite (name_none gzh s4 X2); cbv beta iota.
    rewrite (comment_none gzh s4 X3); cbv beta iota. rewrite (hcrc_none gzh s4 X4); cbv beta iota. reflexivity.
  - assert (NS : ds_status s3 <> EXTRA_STATE /\ ds_status s3 <> NAME_STATE /\ ds_status s3 <> COMMENT_STATE
                 /\ ds_status s3 <> HCRC_STATE).
    { destruct S3 as [S3|S3]; rewrite S3; [tauto|]. unfold BUSY_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia. }
    destruct NS as (X1 & X2 & X3 & X4). cbv beta iota.
    rewrite (extra_none gzh s3 X1); cbv beta iota. rewrite (name_none gzh s3 X2); cbv beta iota.
    rewrite (comment_none gzh s3 X3); cbv beta iota. rewrite (hcrc_none gzh s3 X4); cbv beta iota. reflexivity.
Qed.

Lemma deflate_gm_null : forall gzh s zc f, ds_gzhead s = 0 ->
  ds_status s <> EXTRA_STATE -> ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE ->
  deflate_gm gzh s zc f = deflate_m s zc f.
Proof.
  intros gzh s zc f G0 N1 N2 N3 N4. unfold deflate_gm, deflate_m.
  rewrite (core_g_null gzh (set_strm s (cstrm_of_call zc)) f); rewrite ?gzhead_set_strm, ?status_set_strm; try assumption.
  reflexivity.
Qed.
