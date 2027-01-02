(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ZIB_A TABLE,           ): J6BP/IbA_TabMp.v ported to J6BA by                       (module names only; the content is image-free model). *)
(* E24b, IbA_TabM (       ): the model side of inflateBack's TABLE arm. back_table_am split at its NEEDBITS(14); the
   counts as one state function (tab_hw); the check; the order loop (lenlens_while1) and the zero fill
   (lenlens_while2) one trip at a time under their continuation; and the CODES table's tail.
   Every proof reduces both sides the same way before comparing them: a conversion left to choose its own unfolding
   walks into lenlens_while1's 19 levels and inflate_table (an earlier draft's tab_am_split ran past 400 s). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* The kernel's conversion at Qed picks its own unfolding order: on a goal with a match on inflate_table's result
   it unfolded inflate_table before gs / abind (tab_it_ok's tactics took 0 s, its Qed over 60 s). Unfold it last. *)
Local Strategy opaque [inflate_table].

Section TabM.
Local Open Scope am_scope.

(** the counts: nlen = BITS(5) + 257, ndist = BITS(5) + 1, ncode = BITS(4) + 4, 14 bits dropped *)
Definition tab_hw (w : iw) : iw :=
  let s := w_s w in let r := w_r w in
  let h0 := ir_hold r in let b0 := ir_bits r in
  let h1 := Z.shiftr h0 5 in let b1 := wrap32 (b0 - 5) in
  let h2 := Z.shiftr h1 5 in let b2 := wrap32 (b1 - 5) in
  let s1 := iset_nlen s (BITSv h0 5 + 257) in
  let s2 := iset_ndist s1 (BITSv h1 5 + 1) in
  let s3 := iset_ncode s2 (BITSv h2 4 + 4) in
  mkW s3 (w_c w) (irset_bits (irset_hold r (Z.shiftr h2 4)) (wrap32 (b2 - 4))).

(** back_table_am after the counts: the check, the order loop, the zero fill, the CODES table *)
Definition tab_it : AM bool :=
  do s <- gs (fun s => s) ;
  let '(ret, tbl, next, lenbits, work) :=
    inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) in
  us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl) (CDyn 0)) next) lenbits) work) ;;
  ur (fun r => irset_ret r ret) ;;
  if negb (ret =? 0) then go_bad MSG_invalid_code_lengths_set ;; aret false
  else us (fun s => iset_have s 0) ;; aret true.
Definition tab_z : AM bool := lenlens_while2 19%nat ;; tab_it.
Definition tab_chk : AM bool :=
  do s <- gs (fun s => s) ;
  if (286 <? is_nlen s) || (30 <? is_ndist s) then go_bad MSG_too_many_length_or_distance_symbols ;; aret false
  else
    us (fun s => iset_have s 0) ;;
    lenlens_while1 19%nat ;;
    tab_z.

Lemma tab_am_split : forall w, back_table_am w =
  match NEEDBITS 14 w with ARun _ w1 => tab_chk (tab_hw w1) | ALeave w' => ALeave w' | ARet rc w' => ARet rc w' end.
Proof.
  intros w. unfold back_table_am. unfold abind at 1.
  destruct (NEEDBITS 14 w) as [[] w1 | w1 | rc w1]; [|reflexivity|reflexivity].
  unfold tab_chk, tab_z, tab_it, tab_hw.
  cbv beta iota zeta delta [abind BITS gr us ur DROPBITS wset_s wset_r w_s w_r w_c].
  reflexivity.
Qed.

(** the check *)
Definition tab_badw (w : iw) : iw :=
  wset_s (wset_c w (icset_msg (w_c w) MSG_too_many_length_or_distance_symbols)) (iset_mode (w_s w) BAD).
Lemma tab_chk_bad : forall w, (286 <? is_nlen (w_s w)) || (30 <? is_ndist (w_s w)) = true ->
  tab_chk w = ARun false (tab_badw w).
Proof.
  intros w H. unfold tab_chk. cbv beta iota delta [abind gs]. rewrite H.
  cbv beta iota delta [go_bad set_msg set_mode uc us aret]. reflexivity.
Qed.
Definition tab_h0 (w : iw) : iw := wset_s w (iset_have (w_s w) 0).
Lemma tab_chk_ok : forall w, (286 <? is_nlen (w_s w)) || (30 <? is_ndist (w_s w)) = false ->
  tab_chk w = abind (lenlens_while1 19%nat) (fun _ => tab_z) (tab_h0 w).
Proof.
  intros w H. unfold tab_chk. cbv beta iota delta [abind gs]. rewrite H.
  cbv beta iota delta [us]. unfold tab_h0. reflexivity.
Qed.

(** the order loop, one trip: lens[order[have]] = BITS(3), have + 1, 3 bits dropped *)
Definition ll1_w (w : iw) : iw :=
  let s := w_s w in let r := w_r w in
  mkW (iset_have (iset_lens s (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 (BITSv (ir_hold r) 3))))
                 (wrap32 (is_have s + 1)))
      (w_c w) (irset_bits (irset_hold r (Z.shiftr (ir_hold r) 3)) (wrap32 (ir_bits r - 3))).

Lemma ll1_trip : forall (k : nat) (K : unit -> AM bool) (w w' : iw),
  (is_have (w_s w) <? is_ncode (w_s w)) = true -> NEEDBITS 3 w = ARun tt w' ->
  abind (lenlens_while1 (S k)) K w = abind (lenlens_while1 k) K (ll1_w w').
Proof.
  intros k K w w' Hh HN. cbn [lenlens_while1]. cbv beta iota delta [abind gs]. rewrite Hh, HN.
  cbv beta iota zeta delta [BITS gr set_lens us ur DROPBITS wset_s wset_r w_s w_r w_c ll1_w].
  reflexivity.
Qed.
Lemma ll1_leave : forall (k : nat) (K : unit -> AM bool) (w w' : iw),
  (is_have (w_s w) <? is_ncode (w_s w)) = true -> NEEDBITS 3 w = ALeave w' ->
  abind (lenlens_while1 (S k)) K w = ALeave w'.
Proof.
  intros k K w w' Hh HN. cbn [lenlens_while1]. cbv beta iota delta [abind gs]. rewrite Hh, HN. reflexivity.
Qed.
Lemma ll1_exit : forall (k : nat) (K : unit -> AM bool) (w : iw),
  (is_have (w_s w) <? is_ncode (w_s w)) = false -> abind (lenlens_while1 (S k)) K w = K tt w.
Proof.
  intros k K w Hh. cbn [lenlens_while1]. cbv beta iota delta [abind gs]. rewrite Hh. reflexivity.
Qed.

(** the zero fill, one trip: lens[order[have]] = 0, have + 1 *)
Definition ll2_w (w : iw) : iw :=
  let s := w_s w in
  mkW (iset_have (iset_lens s (arr_set (is_lens s) (arr_get order_a (is_have s)) (wrap16 0))) (wrap32 (is_have s + 1)))
      (w_c w) (w_r w).
Lemma ll2_trip : forall (k : nat) (K : unit -> AM bool) (w : iw),
  (is_have (w_s w) <? 19) = true -> abind (lenlens_while2 (S k)) K w = abind (lenlens_while2 k) K (ll2_w w).
Proof.
  intros k K w Hh. cbn [lenlens_while2]. cbv beta iota delta [abind gs]. rewrite Hh.
  cbv beta iota zeta delta [set_lens us wset_s w_s w_r w_c ll2_w].
  reflexivity.
Qed.
Lemma ll2_exit : forall (k : nat) (K : unit -> AM bool) (w : iw),
  (is_have (w_s w) <? 19) = false -> abind (lenlens_while2 (S k)) K w = K tt w.
Proof.
  intros k K w Hh. cbn [lenlens_while2]. cbv beta iota delta [abind gs]. rewrite Hh. reflexivity.
Qed.
Lemma tab_z_eq : forall w, tab_z w = abind (lenlens_while2 19%nat) (fun _ => tab_it) w.
Proof. reflexivity. Qed.

(** the CODES table *)
Definition tab_itr (w : iw) : Z * arr * Z * Z * arr :=
  inflate_table CODES (is_lens (w_s w)) 0 19 (is_codes (w_s w)) 0 7 (is_work (w_s w)).
Definition tab_itw (w : iw) (r : Z * arr * Z * Z * arr) : iw :=
  let '(ret, tbl, next, lenbits, work) := r in
  wset_r (wset_s w (iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes (w_s w) tbl) (CDyn 0)) next) lenbits) work))
         (irset_ret (w_r w) ret).
Lemma tab_it_ok : forall w, fst (fst (fst (fst (tab_itr w)))) = 0 ->
  tab_it w = ARun true (wset_s (tab_itw w (tab_itr w)) (iset_have (w_s (tab_itw w (tab_itr w))) 0)).
Proof.
  intros w H. unfold tab_it, tab_itr in *. cbv beta iota delta [abind gs].
  destruct (inflate_table CODES (is_lens (w_s w)) 0 19 (is_codes (w_s w)) 0 7 (is_work (w_s w))) as [[[[ret tbl] next] lb] wk]. cbn [fst] in H. subst ret.
  cbv beta iota zeta delta [us ur aret negb Z.eqb tab_itw]. reflexivity.
Qed.
Lemma tab_it_bad : forall w, fst (fst (fst (fst (tab_itr w)))) <> 0 ->
  tab_it w = ARun false (wset_s (wset_c (tab_itw w (tab_itr w)) (icset_msg (w_c w) MSG_invalid_code_lengths_set))
                                (iset_mode (w_s (tab_itw w (tab_itr w))) BAD)).
Proof.
  intros w H. unfold tab_it, tab_itr in *. cbv beta iota delta [abind gs].
  destruct (inflate_table CODES (is_lens (w_s w)) 0 19 (is_codes (w_s w)) 0 7 (is_work (w_s w))) as [[[[ret tbl] next] lb] wk]. cbn [fst] in H.
  rewrite (proj2 (Z.eqb_neq _ _) H).
  cbv beta iota zeta delta [us ur go_bad set_msg set_mode uc aret negb tab_itw]. reflexivity.
Qed.
End TabM.
