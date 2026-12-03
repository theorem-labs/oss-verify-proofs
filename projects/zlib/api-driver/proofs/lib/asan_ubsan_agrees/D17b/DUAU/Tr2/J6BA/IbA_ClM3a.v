(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbA_ClM3p.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* E24b, IbA_ClM3 (       ): back_tables_am's four ends (model only): "missing end-of-block", LENS refused, DISTS
   refused, or both tables built and mode LEN. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

Definition gobadw (m : Z) (w : iw) : iw :=
  wset_s (wset_c w (icset_msg (w_c w) m)) (iset_mode (w_s w) BAD).

(** inflate_table(LENS, lens, nlen, &next = 0, &lenbits = 9, work) and the state it leaves *)
Definition lt_itr (w : iw) : Z * arr * Z * Z * arr :=
  inflate_table LENS (is_lens (w_s w)) 0 (is_nlen (w_s w)) (is_codes (w_s w)) 0 9 (is_work (w_s w)).
Definition lt_itw (w : iw) (r : Z * arr * Z * Z * arr) : iw :=
  let '(ret, tbl, next, lenbits, work) := r in
  wset_r (wset_s w (iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes (w_s w) tbl) (CDyn 0)) next) lenbits)
                              work))
         (irset_ret (w_r w) ret).
(** inflate_table(DISTS, lens + nlen, ndist, &next, &distbits = 6, work) *)
Definition dt_itr (w : iw) : Z * arr * Z * Z * arr :=
  inflate_table DISTS (is_lens (w_s w)) (is_nlen (w_s w)) (is_ndist (w_s w)) (is_codes (w_s w)) (is_next (w_s w)) 6
    (is_work (w_s w)).
Definition dt_itw (w : iw) (r : Z * arr * Z * Z * arr) : iw :=
  let '(ret, tbl, next, distbits, work) := r in
  wset_r (wset_s w (iset_work (iset_distbits (iset_next (iset_distcode (iset_codes (w_s w) tbl) (CDyn (is_next (w_s w))))
                                               next) distbits) work))
         (irset_ret (w_r w) ret).
Definition it_ret5 (r : Z * arr * Z * Z * arr) : Z := let '(ret, _, _, _, _) := r in ret.

Section ClM3.
Local Open Scope am_scope.

Lemma tables_noeob : forall w, is_mode (w_s w) <> BAD -> arr_get (is_lens (w_s w)) 256 = 0 ->
  back_tables_am w = ARun tt (gobadw MSG_invalid_code_missing_end_of_block w).
Proof.
  intros w Hm H. unfold back_tables_am. cbv beta iota delta [abind gs].
  rewrite (proj2 (Z.eqb_neq _ _) Hm). rewrite H. reflexivity.
Qed.

Lemma tables_lbad : forall w, is_mode (w_s w) <> BAD -> arr_get (is_lens (w_s w)) 256 <> 0 ->
  it_ret5 (lt_itr w) <> 0 ->
  back_tables_am w = ARun tt (gobadw MSG_invalid_literal_lengths_set (lt_itw w (lt_itr w))).
Proof.
  intros w Hm H Hr. unfold back_tables_am. cbv beta iota delta [abind gs].
  rewrite (proj2 (Z.eqb_neq _ _) Hm). rewrite (proj2 (Z.eqb_neq _ _) H).
  unfold lt_itr, lt_itw, it_ret5 in *.
  destruct (inflate_table LENS (is_lens (w_s w)) 0 (is_nlen (w_s w)) (is_codes (w_s w)) 0 9 (is_work (w_s w)))
    as [[[[ret tbl] next] lb] wk].
  cbv beta iota delta [us ur abind aret go_bad set_msg set_mode uc negb].
  rewrite (proj2 (Z.eqb_neq _ _) Hr). reflexivity.
Qed.

Lemma tables_dbad : forall w, is_mode (w_s w) <> BAD -> arr_get (is_lens (w_s w)) 256 <> 0 ->
  it_ret5 (lt_itr w) = 0 -> it_ret5 (dt_itr (lt_itw w (lt_itr w))) <> 0 ->
  back_tables_am w
  = ARun tt (gobadw MSG_invalid_distances_set (dt_itw (lt_itw w (lt_itr w)) (dt_itr (lt_itw w (lt_itr w))))).
Proof.
  intros w Hm H Hr Hr2. unfold back_tables_am. cbv beta iota delta [abind gs].
  rewrite (proj2 (Z.eqb_neq _ _) Hm). rewrite (proj2 (Z.eqb_neq _ _) H).
  unfold lt_itr, lt_itw, dt_itr, dt_itw, it_ret5 in *.
  destruct (inflate_table LENS (is_lens (w_s w)) 0 (is_nlen (w_s w)) (is_codes (w_s w)) 0 9 (is_work (w_s w)))
    as [[[[ret tbl] next] lb] wk].
  subst ret. rewrite Z.eqb_refl. cbv beta iota delta [us ur abind aret go_bad set_msg set_mode uc negb gs].
  cbn [w_s wset_s wset_r is_lens is_nlen is_ndist is_codes is_next is_work iset_work iset_lenbits iset_next
       iset_lencode iset_codes] in Hr2 |- *.
  destruct (inflate_table DISTS _ _ _ _ _ 6 _) as [[[[ret2 tbl2] next2] db] wk2].
  rewrite (proj2 (Z.eqb_neq _ _) Hr2). reflexivity.
Qed.

Lemma tables_ok : forall w, is_mode (w_s w) <> BAD -> arr_get (is_lens (w_s w)) 256 <> 0 ->
  it_ret5 (lt_itr w) = 0 -> it_ret5 (dt_itr (lt_itw w (lt_itr w))) = 0 ->
  back_tables_am w
  = ARun tt (let w2 := dt_itw (lt_itw w (lt_itr w)) (dt_itr (lt_itw w (lt_itr w))) in
             wset_s w2 (iset_mode (w_s w2) LEN)).
Proof.
  intros w Hm H Hr Hr2. unfold back_tables_am. cbv beta iota delta [abind gs].
  rewrite (proj2 (Z.eqb_neq _ _) Hm). rewrite (proj2 (Z.eqb_neq _ _) H).
  unfold lt_itr, lt_itw, dt_itr, dt_itw, it_ret5 in *.
  destruct (inflate_table LENS (is_lens (w_s w)) 0 (is_nlen (w_s w)) (is_codes (w_s w)) 0 9 (is_work (w_s w)))
    as [[[[ret tbl] next] lb] wk].
  subst ret. rewrite Z.eqb_refl. cbv beta iota delta [us ur abind aret go_bad set_msg set_mode uc negb gs].
  cbn [w_s wset_s wset_r is_lens is_nlen is_ndist is_codes is_next is_work iset_work iset_lenbits iset_next
       iset_lencode iset_codes] in Hr2 |- *.
  destruct (inflate_table DISTS _ _ _ _ _ 6 _) as [[[[ret2 tbl2] next2] db] wk2].
  subst ret2. reflexivity.
Qed.
End ClM3.
