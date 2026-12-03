(** * J6B/IbFfokBk — FFOK_BK: inflateBack's LEN fast call is safe and stays in the window's free room (g-residue,
              ;           's        piece, the inflateBack twin of                     )

    - [trip_ok_ob]: InffastSafe's trip check never reads the output buffer's bytes;
    - [loop_rel]: IfBkRun's back-mode loop check [loop_ok_bk] is InffastSafe's [loop_ok] on the same call with any
      window ([xwin]) and any output bytes (InfBackFast's [fast_trip_rel]);
    - [loop_okN2]: InffastFfOk's [loop_okN] with the output limit [x_end <= NO - 257] (the window can be larger
      than [wsize]) and the measure [x_end - o];
    - [ffok_bk]:           's statement, with two premises more (both are [bk_finv] conjuncts): the input bytes are
      bytes, and [wnext <= wsize].  The second conjunct is InfBackFuelFastB's [back_fast_mu]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateInv
  InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvDec InflateInvTab InflateInvFastA InflateInvFastB
  InflateInvFastC InflateGarbBase InflateGarbFast InfBackFast InfBackFuelFastB.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InffastSafe InffastFfOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require InffastCtx.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IfBkRun. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IbFastShift. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbA_LenFast1. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IfBkNowin.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (G06):         's step 1 *)
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* ------------------------------------------------------------------------ *)
(** ** the trip check never reads the output bytes *)
(* ------------------------------------------------------------------------ *)

Lemma pull2_ok_ob : forall IN f ob, pull2_ok IN (fset_ob f ob) = pull2_ok IN f. Proof. reflexivity. Qed.
Lemma window_ok_ob : forall x ON WN f ob, window_ok x ON WN (fset_ob f ob) = window_ok x ON WN f.
Proof. reflexivity. Qed.
Lemma fpull_ob1 : forall x f ob, fpull x (fset_ob f ob) = fset_ob (fpull x f) ob. Proof. intros x [] ob; reflexivity. Qed.
Lemma fpull2_if_ob1 : forall x f ob, fpull2_if x (fset_ob f ob) = fset_ob (fpull2_if x f) ob.
Proof. intros x [] ob. unfold fpull2_if. cbn. destruct (_ <? 15); reflexivity. Qed.
Lemma if_ob : forall (c : bool) A B ob, (if c then fset_ob A ob else fset_ob B ob) = fset_ob (if c then A else B) ob.
Proof. intros [] A B ob; reflexivity. Qed.

Ltac ob_rw := repeat first [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InfBackFast.fdrop_ob | rewrite fset_len_ob | rewrite fset_dist_ob | rewrite fset_op_ob
  | rewrite fpull_ob1 | rewrite fpull2_if_ob1 | rewrite if_ob | rewrite f_in_ob | rewrite f_out_ob | rewrite f_hold_ob
  | rewrite f_bits_ob | rewrite f_len_ob | rewrite f_dist_ob | rewrite f_op_ob | rewrite window_ok_ob
  | rewrite pull2_ok_ob ].
(*     (G06): the same rewrites, each pass rewriting every instance of each lemma once (fewer failed matches over the
   unfolded term than [repeat first [rewrite ..]]) *)
Ltac ob_rw2 := repeat progress (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InfBackFast.fdrop_ob, ?fset_len_ob,
  ?fset_dist_ob, ?fset_op_ob, ?fpull_ob1, ?fpull2_if_ob1, ?if_ob, ?f_in_ob, ?f_out_ob, ?f_hold_ob, ?f_bits_ob, ?f_len_ob,
  ?f_dist_ob, ?f_op_ob, ?window_ok_ob, ?pull2_ok_ob).

Lemma dodist_ok_ob : forall k x s IN ON WN here f ob,
  dodist_ok x s IN ON WN k here (fset_ob f ob) = dodist_ok x s IN ON WN k here f.
Proof.
  induction k as [|k IH]; intros x s IN ON WN here f ob; [reflexivity|].
  cbn [dodist_ok].
  (*      (G06,       ): the rewrite chain in three sentences (it was one at 2.55 s u): the lemmas that move [fset_ob]
     outward, then the field projections, then a closing pass with the full chain as fallback *)
  repeat progress (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InfBackFast.fdrop_ob, ?fset_len_ob, ?fset_dist_ob,
    ?fset_op_ob, ?fpull_ob1, ?fpull2_if_ob1, ?if_ob).
  repeat progress (rewrite ?f_in_ob, ?f_out_ob, ?f_hold_ob, ?f_bits_ob, ?f_len_ob, ?f_dist_ob, ?f_op_ob, ?window_ok_ob,
    ?pull2_ok_ob).
  first [ solve [ rewrite ?IH; reflexivity ] | solve [ ob_rw2; rewrite ?IH; reflexivity ] | ob_rw; rewrite ?IH; reflexivity ].
Qed.

Lemma dolen_ok_ob : forall k x s IN ON WN here f ob,
  dolen_ok x s IN ON WN k here (fset_ob f ob) = dolen_ok x s IN ON WN k here f.
Proof.
  induction k as [|k IH]; intros x s IN ON WN here f ob; [reflexivity|].
  cbn [dolen_ok]. ob_rw. rewrite ?IH, ?dodist_ok_ob. reflexivity.
Qed.

Lemma trip_ok_ob : forall x s IN ON WN f ob, trip_ok x s IN ON WN (fset_ob f ob) = trip_ok x s IN ON WN f.
Proof. intros. rewrite !trip_ok_eq. cbv zeta. ob_rw. rewrite dolen_ok_ob. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(** ** the back-mode loop check is inflate's on the same call, any window, any output bytes *)
(* ------------------------------------------------------------------------ *)

Lemma fE_fields2 : forall a b, fE a = fE b -> f_in a = f_in b /\ f_out a = f_out b /\ f_bits a = f_bits b.
Proof.
  intros a b E. split; [| split].
  - change (f_in (fE a) = f_in (fE b)). rewrite E. reflexivity.
  - change (f_out (fE a) = f_out (fE b)). rewrite E. reflexivity.
  - change (f_bits (fE a) = f_bits (fE b)). rewrite E. reflexivity.
Qed.

Lemma loop_rel : forall fuel x z s IN ON f g, fE f = fE g ->
  loop_ok_bk x s IN ON fuel f = loop_ok (xwin x z) s IN ON ON fuel g.
Proof.
  intros fuel x z s IN ON f g E. unfold loop_ok_bk, loop_ok. rewrite !iterZ_nat.
  generalize (Z.to_nat fuel) as n. intros n. revert f g E.
  induction n as [|n IH]; intros f g E; cbn [iterK_nat]; [reflexivity|].
  cbv beta.
  rewrite (trip_ok_agree x (xwin x z) s s IN ON ON g).
  2:{ unfold xagree. repeat split; reflexivity. }
  2:{ unfold sagree. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  rewrite (fE_eq_ob f g E), trip_ok_ob.
  destruct (trip_ok x s IN ON ON f); [| reflexivity].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InfBackFast.fast_trip_rel x z s f (fset_ob f (f_ob g)) (eq_sym (fE_ob f (f_ob g)))) as SRx.
  destruct (fast_trip_bk x s f) as [f1|f1 m1 g1]; destruct (fast_trip (xwin x z) s (fset_ob f (f_ob g))) as [f2|f2 m2 g2];
    cbn [SR] in SRx; try contradiction.
  - destruct (fE_fields2 f1 f2 SRx) as (Ei & Eo & Eb). cbn [x_last x_end xwin]. rewrite Ei, Eo.
    destruct ((f_in f2 <? x_last x) && (f_out f2 <? x_end x)); [exact (IH f1 f2 SRx) |].
    unfold exit_ok. rewrite Ei, Eb. reflexivity.
  - destruct SRx as (SRf & _ & _). destruct (fE_fields2 f1 f2 SRf) as (Ei & Eo & Eb).
    unfold exit_ok. rewrite Ei, Eb. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** InffastFfOk's loop_okN with the output limit below the buffer's end *)
(* ------------------------------------------------------------------------ *)

Lemma loop_okN2 : forall (x : ffx) (s : inflate_state) (NI NO WN : Z)
  (NO32 : 0 <= NO < 2 ^ 32) (Xinb : forall i, 0 <= i < NI -> 0 <= arr_get (x_input x) i < 256)
  (Xwinb : forall i, 0 <= i < arr_len (x_window x) -> 0 <= arr_get (x_window x) i < 256)
  (Xbeg : x_beg x = 0) (Xsane : x_sane x <> 0) (Xwh : 0 <= x_whave x <= x_wsize x)
  (Xwn : 0 <= x_wnext x <= x_wsize x) (Xwlen : x_wsize x <> 0 -> arr_len (x_window x) = x_wsize x)
  (XWN : x_wsize x <> 0 -> x_wsize x <= WN) (Xws32 : x_wsize x < 2 ^ 32)
  (Xlmask : x_lmask x = Z.ones (is_lenbits s)) (Xdmask : x_dmask x = Z.ones (is_distbits s)) (extL extD : Z)
  (TL : tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true)
  (TD : tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true)
  (HextL : extL <= InffastCtx.ctab_len (is_lencode s)) (HextD : extD <= InffastCtx.ctab_len (is_distcode s))
  (Xlast : x_last x = NI - 5) (Xend : x_end x <= NO - 257),
  forall n i o h b l d op fr ob,
  0 <= b < 64 -> 0 <= h < 2 ^ b -> obytes NO ob -> 0 <= i -> i + 6 <= NI -> 0 <= o -> o < x_end x ->
  (forall h1, 0 <= h1 -> h1 mod 2 ^ b = h -> 1 <= lcons s h1 -> 8 * i - b + lcons s h1 >= -7) ->
  x_end x - o < Z.of_nat n ->
  eres (iterK_nat n (estep x s NI NO WN) (mkF i o h b l d op fr ob)) = true.
Proof.
  intros x s NI NO WN NO32 Xinb Xwinb Xbeg Xsane Xwh Xwn Xwlen XWN Xws32 Xlmask Xdmask extL extD TL TD HextL HextD
    Xlast Xend.
  induction n as [|n IH]; intros i o h b l d op fr ob Bb Hh OB Hi0 Hi6 Ho0 HoE HD M; [exfalso; cbn in M; lia|].
  assert (Ho258 : o + 258 <= NO) by lia.
  cbn [iterK_nat]. unfold estep at 1.
  rewrite (trip_ok_spec x s NI NO WN NO32 Xinb Xbeg Xsane Xwh Xwn XWN Xlmask Xdmask extL extD TL TD HextL HextD
             i o h b l d op fr ob Bb Hh Hi0 Hi6 Ho0 Ho258).
  destruct (trip_spec x s NI NO NO32 Xinb Xwinb Xbeg Xsane Xwh Xwn Xwlen Xws32 Xlmask Xdmask extL extD TL TD
              i o h b l d op fr ob Bb Hh OB Hi0 Hi6 Ho0 Ho258) as (h1 & H1 & M1 & L1 & _ & P).
  specialize (HD h1 H1 M1 L1).
  destruct (fast_trip x s (mkF i o h b l d op fr ob)) as [f'|f' md msg].
  - unfold TPOST in P. cbn [fsf] in P. destruct P as (B' & OB' & O' & I' & C' & CO). unfold FB in B'.
    rewrite Xlast.
    destruct (Z.ltb_spec (f_in f') (NI - 5)) as [CI|CI]; destruct (Z.ltb_spec (f_out f') (x_end x)) as [CO'|CO'];
      cbn [andb eres].
    + destruct f' as [i' o' h' b' l' d' op' fr' ob']. cbn [f_in f_out f_hold f_bits f_ob] in *.
      apply IH; [lia | lia | exact OB' | lia | lia | lia | lia | intros; lia |
                 replace (Z.of_nat (S n)) with (Z.of_nat n + 1) in M by lia; lia].
    + apply exit_ok_of; lia.
    + apply exit_ok_of; lia.
    + apply exit_ok_of; lia.
  - cbn [eres]. unfold TPOST in P. cbn [fsf] in P. destruct P as (B' & OB' & O' & I' & C' & _). unfold FB in B'.
    apply exit_ok_of; lia.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** FFOK_BK *)
(* ------------------------------------------------------------------------ *)

(**           's        statement with two premises more (both [bk_finv] conjuncts): the input bytes are bytes, and
    [wnext <= wsize] (in place of [wnext < 2 ^ 31]); and [sane <> 0] in place of [sane = 1] (                 ) *)
Definition ffok_bk_stmt2 : Prop := forall (w : iw) (WN : Z),
  (exists extL, tab_ok LENS (fun i => cat (is_codes (w_s w)) (is_lencode (w_s w)) i) (is_lenbits (w_s w)) extL = true
                /\ extL <= cext (is_lencode (w_s w))) ->
  (exists extD, tab_ok DISTS (fun i => cat (is_codes (w_s w)) (is_distcode (w_s w)) i) (is_distbits (w_s w)) extD = true
                /\ extD <= cext (is_distcode (w_s w))) ->
  0 <= ir_bits (w_r w) < 8 -> 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) ->
  arr_len (ic_input (w_c w)) = ir_next (w_r w) + ir_have (w_r w) -> 0 <= ir_next (w_r w) ->
  (forall j, 0 <= j < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) j < 256) ->
  6 <= ir_have (w_r w) < 2 ^ 31 -> 258 <= ir_left (w_r w) ->
  arr_len (is_window (w_s w)) = WN -> WN < 2 ^ 31 ->
  0 <= ir_put (w_r w) -> ir_put (w_r w) + ir_left (w_r w) = is_wsize (w_s w) -> is_wsize (w_s w) <= WN ->
  0 <= is_whave (w_s w) <= is_wsize (w_s w) -> 0 <= is_wnext (w_s w) <= is_wsize (w_s w) -> is_sane (w_s w) <> 0 ->
  ff_ok_bk (lf_s w) (ib_normc (lf_c w)) (lf_r w) = true /\ ir_put (w_r (back_fast w)) <= is_wsize (w_s w).

Theorem ffok_bk : ffok_bk_stmt2.
Proof.
  intros [s c r] WN (extL & TL & HL) (extD & TD & HD) Hbt Hhd Hlen Hnx Hin Hhv Hlf Hwl HWN Hpt Hpl Hws Hwh Hwn Hsn.
  cbn [w_s w_c w_r] in *.
  destruct (tab_ok_root _ _ _ _ TL) as (RL & _). destruct (tab_ok_root _ _ _ _ TD) as (RD & _).
  assert (TL' : tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true)
    by (apply (tab_ok_ext LENS (cat (is_codes s) (is_lencode s))); [intros i _; apply code_at_cat | exact TL]).
  assert (TD' : tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true)
    by (apply (tab_ok_ext DISTS (cat (is_codes s) (is_distcode s))); [intros i _; apply code_at_cat | exact TD]).
  assert (P3132 : 2 ^ 31 < 2 ^ 32) by (apply Z.pow_lt_mono_r; lia).
  split.
  2:{ pose proof (back_fast_mu s c r ltac:(lia) Hlf Hnx Hpt Hpl ltac:(lia) Hwh Hwn ltac:(lia) Hbt Hhd Hin
                    ltac:(lia) ltac:(lia) (ex_intro _ extL TL') (ex_intro _ extD TD')) as BF.
      cbv zeta in BF. destruct BF as (_ & _ & _ & _ & _ & _ & M7 & M8 & M9 & _). lia. }
  (* the call's records *)
  set (S1 := lf_s (mkW s c r)). set (C1 := ib_normc (lf_c (mkW s c r))). set (R1 := lf_r (mkW s c r)).
  assert (TL1 : tab_ok LENS (fun i => code_at S1 (is_lencode S1) i) (is_lenbits S1) extL = true)
    by (unfold S1, lf_s; cbn [w_s w_r]; exact TL').   (*                    lf_s has no whave test at 1.4 *)
  assert (TD1 : tab_ok DISTS (fun i => code_at S1 (is_distcode S1) i) (is_distbits S1) extD = true)
    by (unfold S1, lf_s; cbn [w_s w_r]; exact TD').
  assert (ES : is_wsize S1 = is_wsize s /\ is_wnext S1 = is_wnext s /\ is_sane S1 = is_sane s
               /\ is_lenbits S1 = is_lenbits s /\ is_distbits S1 = is_distbits s /\ is_lencode S1 = is_lencode s
               /\ is_distcode S1 = is_distcode s /\ is_window S1 = is_window s /\ is_hold S1 = ir_hold r
               /\ is_bits S1 = ir_bits r /\ 0 <= is_whave S1 <= is_wsize s).
  { unfold S1, lf_s. cbn [w_s w_r].
    cbn [is_wsize is_wnext is_sane is_lenbits is_distbits is_lencode is_distcode is_window is_hold is_bits is_whave
           iset_whave iset_bits iset_hold] in *; repeat split; try reflexivity; lia. }
  destruct ES as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  assert (EC : ic_next_in C1 = 0 /\ ic_avail_in C1 = ir_have r /\ ic_next_out C1 = ir_put r
               /\ ic_avail_out C1 = ir_left r /\ arr_len (ic_input C1) = ir_have r /\ ic_outbuf C1 = is_window S1
               /\ (forall j, arr_get (ic_input C1) j = arr_get (ic_input c) (j + ir_next r))).
  { unfold C1, ib_normc, lf_c. cbn [w_s w_c w_r ic_next_in ic_avail_in ic_next_out ic_avail_out ic_input ic_outbuf
                                     icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in
                                     ir_next ir_have ir_put ir_left].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite arr_len_init; lia|]. split; [reflexivity|]. intros j. rewrite arr_get_init. reflexivity. }
  destruct EC as (C1a & C1b & C1c & C1d & C1e & C1f & C1g).
  assert (ER : ir_out R1 = is_wsize s) by (unfold R1, lf_r; cbn [irset_out ir_out]; exact E1).
  clearbody S1 C1 R1.
  unfold ff_ok_bk.
  rewrite (loop_rel _ _ (arr_make (is_wsize s) 0) _ _ _ _ (fset_ob (InffastCtx.ff0_of S1 C1) (arr_make WN 0))
             (eq_sym (fE_ob _ _))).
  rewrite loop_ok_eq.
  rewrite C1f, E8, Hwl, C1e.
  change (fset_ob (InffastCtx.ff0_of S1 C1) (arr_make WN 0))
    with (mkF (ic_next_in C1) (ic_next_out C1) (is_hold S1) (is_bits S1) 0 0 0 (FOut 0) (arr_make WN 0)).
  rewrite C1a, C1b, C1c, C1d, E9, E10.
  set (X := xwin (InffastCtx.ffx_of S1 C1 R1) (arr_make (is_wsize s) 0)).
  assert (EX : x_input X = ic_input C1 /\ x_last X = 0 + wrap32 (ir_have r - 5)
               /\ x_beg X = ir_put r - wrap32 (is_wsize s - ir_left r) /\ x_end X = ir_put r + wrap32 (ir_left r - 257)
               /\ x_wsize X = is_wsize s /\ x_whave X = is_whave S1 /\ x_wnext X = is_wnext s
               /\ x_window X = arr_make (is_wsize s) 0 /\ x_lmask X = zmask (is_lenbits s)
               /\ x_dmask X = zmask (is_distbits s) /\ x_sane X = is_sane s).
  { unfold X, xwin, InffastCtx.ffx_of. cbn [x_input x_last x_beg x_end x_wsize x_whave x_wnext x_window x_lmask x_dmask x_sane].
    rewrite C1a, C1b, C1c, C1d, ER, E1, E2, E3, E4, E5. repeat split; reflexivity. }
  destruct EX as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11).
  rewrite (wrap32_id (ir_have r - 5)) in X2 by lia. rewrite (wrap32_id (ir_left r - 257)) in X4 by lia.
  replace (is_wsize s - ir_left r) with (ir_put r) in X3 by lia. rewrite (wrap32_id (ir_put r)) in X3 by lia.
  clearbody X.
  apply (loop_okN2 X S1 (ir_have r) WN WN ltac:(lia)
           ltac:(intros i Hi; rewrite X1, C1g; apply Hin; lia)
           ltac:(intros i _; rewrite X8, arr_get_make; lia)
           ltac:(rewrite X3; lia) ltac:(rewrite X11; lia) ltac:(rewrite X6, X5; lia) ltac:(rewrite X7, X5; lia)
           ltac:(intros _; rewrite X8, X5; apply arr_len_make) ltac:(intros _; rewrite X5; lia) ltac:(rewrite X5; lia)
           ltac:(rewrite X9, E4, zmask_ones by lia; f_equal; lia) ltac:(rewrite X10, E5, zmask_ones by lia; f_equal; lia)
           extL extD TL1 TD1
           ltac:(rewrite ctab_len_cext, E6; exact HL) ltac:(rewrite ctab_len_cext, E7; exact HD)
           ltac:(rewrite X2; lia) ltac:(rewrite X4; lia)).
  - lia.
  - exact Hhd.
  - split; [apply arr_len_make | intros i _; rewrite arr_get_make; lia].
  - lia.
  - lia.
  - exact Hpt.
  - rewrite X4. lia.
  - intros h1 _ _ L1. lia.
  - rewrite Z2Nat.id by lia. rewrite X4. lia.
Qed.
