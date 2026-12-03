(*         (Part D, unit E, E15 W3,           ): the model facts W3's top files share (D6U/Defl6x_T, D6P/Defl6x_Tp):
   - [hstx] / [hpre]: what the header walks ask of the state after the front (X3): the pending buffer's facts
     (Defl6x_2.SI) and the record progress (gzindex) by status, like spec/zmodel DeflateHdrpDef.HDRP;
   - [SI_gzx_st]: GZIP_STATE's record bytes keep SI (the state EXTRA_STATE's walk starts from);
   - X3's status and gzhead, NAME / COMMENT's next status, [hcase] (the header case) and [core_g_nohdr] (outside it
     the model is deflate_core). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1 Defl6x_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ===================================================================== *)
(** ** Model facts: the front's state X3, the header states' statuses, GZIP_STATE's record bytes *)
(* ===================================================================== *)

Lemma status_X3 : forall ds f, ds_status (X3 ds f) = ds_status ds.
Proof.
  intros ds f. unfold X3, X2, X1. destruct (ds_pending ds =? 0);
    [| rewrite DslModelEq.status_flush_pending]; apply DeflateSetters.status_set_last_flush.
Qed.

Lemma gzhead_bi_flush_x : forall s, ds_gzhead (bi_flush s) = ds_gzhead s.
Proof. intros s. unfold bi_flush. destruct (_ =? 16); [|destruct (_ <=? _)]; reflexivity. Qed.

Lemma gzhead_flush_pending_x : forall s, ds_gzhead (flush_pending s) = ds_gzhead s.
Proof.
  intros s. unfold flush_pending, tr_flush_bits. cbv zeta.
  rewrite <- (gzhead_bi_flush_x s). generalize (bi_flush s). intros x.
  destruct (_ <? _); destruct (_ =? 0); try reflexivity; destruct (_ =? 0); reflexivity.
Qed.

Lemma gzhead_X3 : forall ds f, ds_gzhead (X3 ds f) = ds_gzhead ds.
Proof.
  intros ds f. unfold X3, X2, X1. destruct (ds_pending ds =? 0);
    [| rewrite gzhead_flush_pending_x]; apply DeflateSetters.gzhead_set_last_flush.
Qed.

(* with no pending output, X3 is X1 (only last_flush changes) *)
Lemma X3_pend0 : forall ds f, ds_pending ds = 0 ->
  ds_pending (X3 ds f) = 0 /\ ds_level (X3 ds f) = ds_level ds /\ ds_strategy (X3 ds f) = ds_strategy ds.
Proof.
  intros ds f H. unfold X3. rewrite H. cbn [Z.eqb]. unfold X1.
  rewrite DeflateSetters.pending_set_last_flush, DeflateSetters.level_set_last_flush,
          DeflateSetters.strategy_set_last_flush.
  split; [exact H | split; reflexivity].
Qed.

Lemma status_set_status_x : forall Y v, ds_status (set_status Y v) = v.
Proof. intros Y v. destruct Y. reflexivity. Qed.

(* NAME_STATE / COMMENT_STATE hand on to the next state when they do not return *)
Lemma gzx_name_st : forall h X, snd (Defl6x_2.gzx_name h X) = false ->
  ds_status (fst (Defl6x_2.gzx_name h X)) = COMMENT_STATE.
Proof.
  intros h X Hb. unfold Defl6x_2.gzx_name in *.
  destruct (gzh_name h) as [l|]; [|apply status_set_status_x].
  lazymatch goal with |- context [Defl6x_2.str_loopm ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_2.str_loopm n a b c d) as [[s1 beg1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

Lemma gzx_comment_st : forall h X, snd (Defl6x_2.gzx_comment h X) = false ->
  ds_status (fst (Defl6x_2.gzx_comment h X)) = HCRC_STATE.
Proof.
  intros h X Hb. unfold Defl6x_2.gzx_comment in *.
  destruct (gzh_comment h) as [l|]; [|apply status_set_status_x].
  lazymatch goal with |- context [Defl6x_2.str_loopm ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_2.str_loopm n a b c d) as [[s1 beg1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

(* the record progress a header state may start with (DeflateHdrpDef.HDRP's clauses, with W1's nul_len) *)
Definition hstr_okx (o : option (list Z)) (g : Z) : Prop :=
  match o with Some l => 0 <= g <= Z.of_nat (Defl6x_1.nul_len l) | None => g = 0 end.
Definition hext_okx (gzh : gz_header) (g : Z) : Prop :=
  match gzh_extra gzh with Some _ => 0 <= g <= Z.land (gzh_extra_len gzh) 65535 | None => g = 0 end.

(* what the header walks ask of the state X after the front: room for GZIP_STATE's record bytes, the pending buffer's
   facts (Defl6x_2.SI with every pending byte already counted), and the record progress by status *)
Definition hstx (gzh : gz_header) (ds X : deflate_state) : Prop :=
  12 <= ds_lit_bufsize ds * 4
  /\ Defl6x_2.SI ds X (ds_pending X)
  /\ (ds_status X = EXTRA_STATE -> hext_okx gzh (ds_gzindex X))
  /\ (ds_status X = NAME_STATE -> hstr_okx (gzh_name gzh) (ds_gzindex X))
  /\ (ds_status X = COMMENT_STATE -> hstr_okx (gzh_comment gzh) (ds_gzindex X)).

(* deflate()'s header precondition: hstx at X3 when the front goes on to the header states *)
Definition hpre (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop := G3 ds f -> hstx gzh ds (X3 ds f).

(* ===== SI through GZIP_STATE's record bytes (Defl6x_1.gzx_st) ===== *)

Lemma set_gzindex_same : forall Y, set_gzindex Y (ds_gzindex Y) = Y.
Proof. intros Y. destruct Y. reflexivity. Qed.

Lemma SI_putk : forall ds Y v k, Defl6x_2.SI ds Y 0 /\ ds_pending Y = k - 1 -> k - 1 < ds_lit_bufsize ds * 4 ->
  Defl6x_2.SI ds (put_byte Y v) 0 /\ ds_pending (put_byte Y v) = k.
Proof.
  intros ds Y v k [H Hp] Hlt. split; [| rewrite DeflateSetters.pending_put_byte; lia].
  pose proof (Defl6x_2.SI_copy ds Y 0 (ds_gzindex Y) v H ltac:(lia)) as H'.
  rewrite set_gzindex_same in H'. exact H'.
Qed.

Lemma and_eq_le : forall (P : Prop) a b c, P /\ a = b -> b <= c -> P /\ a <= c.
Proof. intros P a b c [H E] L. split; [exact H | lia]. Qed.

Lemma SI_gzx_st : forall ds h X, Defl6x_2.SI ds X 0 -> ds_pending X = 0 -> 12 <= ds_lit_bufsize ds * 4 ->
  Defl6x_2.SI ds (Defl6x_1.gzx_st h X) (ds_pending (Defl6x_1.gzx_st h X)).
Proof.
  intros ds h X HSI Hp0 HPL.
  assert (H1 : Defl6x_2.SI ds (Defl6x_1.gzx1_st h X) 0 /\ ds_pending (Defl6x_1.gzx1_st h X) = 8).
  { unfold Defl6x_1.gzx1_st. do 8 (apply SI_putk; [| lia]).
    split; [apply Defl6x_2.SI_adler; [exact HSI | unfold crc32_init; lia]
           | rewrite DeflateSetters.pending_set_strm; lia]. }
  destruct H1 as [H1 E1].
  assert (H2 : Defl6x_2.SI ds (Defl6x_1.gzx2_st h (Defl6x_1.gzx1_st h X)) 0
               /\ ds_pending (Defl6x_1.gzx2_st h (Defl6x_1.gzx1_st h X)) <= 12).
  { unfold Defl6x_1.gzx2_st. cbv zeta. destruct (gzh_extra h).
    - apply (and_eq_le _ _ 12); [| lia]. do 4 (apply SI_putk; [| lia]). split; [exact H1 | lia].
    - apply (and_eq_le _ _ 10); [| lia]. do 2 (apply SI_putk; [| lia]). split; [exact H1 | lia]. }
  destruct H2 as [H2 E2].
  unfold Defl6x_1.gzx_st, Defl6x_1.gzx3_st. rewrite <- Defl6x_1.status_gzindex_comm.
  apply (Defl6x_2.SI_sg ds _ 0).
  destruct (negb (gzh_hcrc h =? 0)); [| exact H2].
  unfold crc_pending. apply Defl6x_2.SI_adler; [exact H2|].
  pose proof H2 as (_ & Hb & _ & _ & _ & Hby & _).
  match goal with |- 0 <= crc32_upd ?c ?l < _ =>
    assert (R : 0 <= crc32_upd c l < 2 ^ 32) end; [| lia].
  apply crc32_upd_range. intros b Hb'. unfold arr_slice in Hb'.
  eapply arr_slice_nat_In; [| exact Hb']. intros i Hi. rewrite Z2Nat.id in Hi by lia. apply Hby. lia.
Qed.

Lemma gzhead_gzx_st : forall h X, ds_gzhead (Defl6x_1.gzx_st h X) = ds_gzhead X.
Proof.
  intros h X. unfold Defl6x_1.gzx_st, Defl6x_1.gzx3_st, Defl6x_1.gzx2_st, Defl6x_1.gzx1_st. cbv zeta.
  rewrite DeflateSetters.gzhead_set_gzindex, DeflateSetters.gzhead_set_status.
  destruct (negb (gzh_hcrc h =? 0)); [unfold crc_pending; rewrite DeflateSetters.gzhead_set_strm|];
    destruct (gzh_extra h); rewrite ?DeflateSetters.gzhead_put_byte, DeflateSetters.gzhead_set_strm; reflexivity.
Qed.

Lemma gzindex_gzx_st : forall h X, ds_gzindex (Defl6x_1.gzx_st h X) = 0.
Proof. intros h X. unfold Defl6x_1.gzx_st, Defl6x_1.gzx3_st. apply DeflateSetters.gzindex_set_gzindex. Qed.

(* a range apart from a region list is apart from any sub-list (the record's apartness from deflate()'s regions) *)
Lemma disj_franges_weaken : forall F F' a n,
  disj_franges F a n -> (forall x, in_franges F' x -> in_franges F x) -> disj_franges F' a n.
Proof. intros F F' a n H Hs x Hx Hin. exact (H x Hx (Hs x Hin)). Qed.

(* the header case: GZIP_STATE with a record, or a header state (which always has one: dsafe6x asks it) *)
Definition hcase (ds : deflate_state) : Prop := hstat (ds_status ds) /\ (ds_status ds = GZIP_STATE -> ds_gzhead ds <> 0).

Lemma hcase_dec : forall ds, hcase ds \/ ~ hcase ds.
Proof.
  intros ds. unfold hcase, hstat.
  destruct (Z.eq_dec (ds_status ds) GZIP_STATE) as [E|N1].
  - destruct (Z.eq_dec (ds_gzhead ds) 0) as [g0|g0];
      [right; intros [_ H]; exact (H E g0) | left; split; [left; exact E | intros _; exact g0]].
  - assert (K : forall st, ds_status ds = st -> st <> GZIP_STATE -> ds_status ds = GZIP_STATE -> ds_gzhead ds <> 0)
      by (intros st Est Nst E'; exfalso; apply Nst; rewrite <- Est; exact E').
    destruct (Z.eq_dec (ds_status ds) EXTRA_STATE) as [E|N2];
      [left; split; [right; left; exact E | apply (K _ E); unfold EXTRA_STATE, GZIP_STATE; lia]|].
    destruct (Z.eq_dec (ds_status ds) NAME_STATE) as [E|N3];
      [left; split; [right; right; left; exact E | apply (K _ E); unfold NAME_STATE, GZIP_STATE; lia]|].
    destruct (Z.eq_dec (ds_status ds) COMMENT_STATE) as [E|N4];
      [left; split; [right; right; right; left; exact E | apply (K _ E); unfold COMMENT_STATE, GZIP_STATE; lia]|].
    destruct (Z.eq_dec (ds_status ds) HCRC_STATE) as [E|N5];
      [left; split; [right; right; right; right; exact E | apply (K _ E); unfold HCRC_STATE, GZIP_STATE; lia]|].
    right. intros [[H|[H|[H|[H|H]]]] _]; contradiction.
Qed.

(* deflate_core_g is deflate_core with no record outside the header states:             's
   DU/Zd/ZdDeflGzU.deflate_core_g_null proves it (D6U loads no DU/Zd file, so the top theorems take it as a premise) *)
Definition CORE_NULL : Prop := forall gzh s f, ds_gzhead s = 0 ->
  ds_status s <> EXTRA_STATE -> ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE ->
  deflate_core_g gzh s f = deflate_core s f.

(* outside the header case the model is deflate_core: GZIP_STATE without a record (CORE_NULL), or a status that is
   not a header one (Defl6x_G.deflate_core_g_nohdr) *)
Lemma core_g_nohdr : CORE_NULL -> forall gzh ds f, ~ hcase ds -> deflate_core_g gzh ds f = deflate_core ds f.
Proof.
  intros NULLG gzh ds f Hn.
  assert (K : forall st, ds_status ds = st -> st <> GZIP_STATE -> ds_status ds = GZIP_STATE -> ds_gzhead ds <> 0)
    by (intros st Est Nst E'; exfalso; apply Nst; rewrite <- Est; exact E').
  destruct (Z.eq_dec (ds_status ds) GZIP_STATE) as [E|N1].
  - assert (g0 : ds_gzhead ds = 0).
    { destruct (Z.eq_dec (ds_gzhead ds) 0) as [g|g]; [exact g|].
      exfalso. apply Hn. split; [unfold hstat; tauto | intros _; exact g]. }
    apply (NULLG gzh ds f g0); rewrite E;
      unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia.
  - apply deflate_core_g_nohdr; [exact N1 | ..]; intros E; apply Hn; (split; [unfold hstat; tauto | apply (K _ E)]);
      unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia.
Qed.

End FXG.
