(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InffastFrame () := KReplay.lz_vm "##fnI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!t%l<!t%&State=i!s3%_state00!uw,7Numbers7BinNums1Z!tRn!uU2s00C!t%[3J6S<InffastFrame5!s+$2FR!sys3FRsC!uxw6dodistK!z;@1!uEs6FRs_if!{:<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4landC!zox7code_opK!zg?2!sD=8positive!sKI3!t6@1!#36;4bool!|?z5fstep00!wb=ltb!wDl6ZIface6wrap32!tB=sub!|'x5f_out!t%zdrop!t%x9fset_dis!u0y6f_bits!|qy9!|q$!t-}8!t-$val!}7G1!xhzpull!{3=add!w~{!y&~_hol!u-y5zmask!t%yx_beg!#9|<and!#3_x7x_whave!wSyx_saneK!#8N}2!v4yfset_!#5lm!~Y03BAD!#@u;6option!~Qn!#:Z%QMSG_invalid!}6$ance_too_far_back!wn~!#4py9copy_tail!t,x;!t,$while3!}4|nex!#5ax4f_!#=n~_from!yIx7fromptr!yKz7x_wsiz!#5Ix5f_len!u-y!zL$!xAz8!xA$len!x@~tr!#7Uy8!v8$do3!#7Vx!#N+$at!t+y;is_distcode!#8BrI!#8B7!t8`!#SN9:FR_!#;{b!t%:8FR_!#Kj`!t#:<!u&'!#Ed_!t':5FR_if!v&xpull!v&w!#<;d!t':>!t''!#<9a!x6Cfrom!{?w!#6wb!t%:;!u-'!#9$^!t&>!#5l&!#_9@2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Strategy 100 [dodist dolen fast_trip inflate_fast].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma iterZ_ind2 : forall {A B} (P : A -> Prop) (Q : B -> Prop) (step : A -> A + B) (dflt : A -> B),
  (forall a, P a -> match step a with inl a' => P a' | inr b => Q b end) ->
  (forall a, P a -> Q (dflt a)) ->
  forall n a, P a -> Q (iterZ n step dflt a).
Proof.
  intros A B P Q step dflt Hs Hd n a Ha. rewrite iterZ_nat.
  revert a Ha. generalize (Z.to_nat n) as k. induction k as [|k IH]; intros a Ha; cbn [iterK_nat].
  - exact (Hd a Ha).
  - pose proof (Hs a Ha) as H. destruct (step a) as [a'|b]; [exact (IH a' H) | exact H].
Qed.

Lemma loopZ_ind : forall {A} (P : A -> Prop) (step : A -> bool * A),
  (forall a, P a -> P (snd (step a))) ->
  forall n a, P a -> P (loopZ n step a).
Proof.
  intros A P step Hs n a Ha. unfold loopZ.
  apply (iterZ_ind2 P P); [|intros a0 H0; exact H0|exact Ha].
  intros a0 H0. pose proof (Hs a0 H0) as H1. destruct (step a0) as [c a1]. cbn [snd] in H1. destruct c; exact H1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Frame.
  Variables (o0 : Z) (ob0 : arr).

  Definition FR (f : ffs) : Prop :=
    o0 <= f_out f /\ arr_len (f_ob f) = arr_len ob0 /\
    (forall i, (i < o0 \/ f_out f <= i) -> arr_get (f_ob f) i = arr_get ob0 i).

  Definition FRs (st : fstep) : Prop :=
    match st with FCont f => FR f | FBreak f _ _ => FR f end.

  Lemma FR_scal : forall f g, f_out g = f_out f -> f_ob g = f_ob f -> FR f -> FR g.
  Proof. intros f g E1 E2 H. unfold FR in *. rewrite E1, E2. exact H. Qed.

  Lemma FR_if : forall (c : bool) a b, FR a -> FR b -> FR (if c then a else b).
  Proof. intros [] a b Ha Hb; assumption. Qed.
  Lemma FRs_if : forall (c : bool) a b, FRs a -> FRs b -> FRs (if c then a else b).
  Proof. intros [] a b Ha Hb; assumption. Qed.

  Lemma FR_cp1 : forall x f, FR f -> FR (cp1 x f).
  Proof.
    intros x f (H1 & H2 & H3). unfold cp1. destruct f as [fi fo fh fb fl fd fop ff fob]. unfold FR.
    cbn [f_out f_ob f_from fset_ob fset_out fset_from]. cbn [f_out f_ob] in H1, H2, H3.
    split; [lia|]. split; [rewrite arr_len_set; exact H2|].
    intros i Hi. rewrite arr_get_set_other by lia. apply H3. lia.
  Qed.

  Lemma FR_fpull : forall x f, FR f -> FR (fpull x f).
  Proof. intros x f H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fpull2_if : forall x f, FR f -> FR (fpull2_if x f).
  Proof. intros x f H. unfold fpull2_if. apply FR_if; [apply FR_fpull, FR_fpull, H|exact H]. Qed.
  Lemma FR_fdrop : forall f op, FR f -> FR (fdrop f op).
  Proof. intros f op H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_in : forall f v, FR f -> FR (fset_in f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_hold : forall f v, FR f -> FR (fset_hold f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_bits : forall f v, FR f -> FR (fset_bits f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_len : forall f v, FR f -> FR (fset_len f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_dist : forall f v, FR f -> FR (fset_dist f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_op : forall f v, FR f -> FR (fset_op f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_from : forall f v, FR f -> FR (fset_from f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.

  Lemma FR_copy_op : forall x f, FR f -> FR (copy_op x f).
  Proof.
    intros x f H. unfold copy_op. apply loopZ_ind; [|exact H].
    intros a Ha. cbn [snd]. apply FR_fset_op, FR_cp1, Ha.
  Qed.

  Lemma FR_copy_while3 : forall x f, FR f -> FR (copy_while3 x f).
  Proof.
    intros x f H. unfold copy_while3. apply loopZ_ind; [|exact H].
    intros a Ha. destruct (2 <? f_len a); cbn [snd]; [|exact Ha].
    apply FR_fset_len. apply FR_cp1, FR_cp1, FR_cp1, Ha.
  Qed.

  Lemma FR_copy_do3 : forall x f, FR f -> FR (copy_do3 x f).
  Proof.
    intros x f H. unfold copy_do3. apply loopZ_ind; [|exact H].
    intros a Ha. cbn [snd]. apply FR_fset_len. apply FR_cp1, FR_cp1, FR_cp1, Ha.
  Qed.

  Lemma FR_copy_tail : forall x f, FR f -> FR (copy_tail x f).
  Proof.
    intros x f H. unfold copy_tail.
    apply FR_if; [|exact H]. apply FR_if; [apply FR_cp1|]; apply FR_cp1, H.
  Qed.

  (* [comment removed for export] *)
  (*           G07     speed (FR_dodist's `frgo; try exact H` 2.35 s u cold, G04a       ): simple apply (first-order
     unification; every branch is keyed on the goal's syntactic head by the lazymatch) *)
  Ltac frgo :=
    lazymatch goal with
    | |- FRs (if _ then _ else _) => simple apply FRs_if; frgo
    | |- FR (if _ then _ else _) => simple apply FR_if; frgo
    | |- FRs (FCont _) => cbn [FRs]; frgo
    | |- FRs (FBreak _ _ _) => cbn [FRs]; frgo
    | |- FR (fpull _ _) => simple apply FR_fpull; frgo
    | |- FR (fpull2_if _ _) => simple apply FR_fpull2_if; frgo
    | |- FR (fdrop _ _) => simple apply FR_fdrop; frgo
    | |- FR (fset_in _ _) => simple apply FR_fset_in; frgo
    | |- FR (fset_hold _ _) => simple apply FR_fset_hold; frgo
    | |- FR (fset_bits _ _) => simple apply FR_fset_bits; frgo
    | |- FR (fset_len _ _) => simple apply FR_fset_len; frgo
    | |- FR (fset_dist _ _) => simple apply FR_fset_dist; frgo
    | |- FR (fset_op _ _) => simple apply FR_fset_op; frgo
    | |- FR (fset_from _ _) => simple apply FR_fset_from; frgo
    | |- FR (cp1 _ _) => simple apply FR_cp1; frgo
    | |- FR (copy_op _ _) => simple apply FR_copy_op; frgo
    | |- FR (copy_while3 _ _) => simple apply FR_copy_while3; frgo
    | |- FR (copy_do3 _ _) => simple apply FR_copy_do3; frgo
    | |- FR (copy_tail _ _) => simple apply FR_copy_tail; frgo
    | |- _ => idtac
    end.

  Lemma FR_dodist : forall k x s here f, FR f -> FRs (dodist k x s here f).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InffastFrame ()) [] "##F@p%1p%2p'2g0000S10g000OQ!s-$10S11g002KS12g0041S13g004OS14g005jS15f0O1g007=S16g008QS17f5f4f3f2f1O5O1pB1000i201fpB1120i214here!s4$1i221s!s1$2i231x!s1$3S18i241kpB0124Q11Q12Q13Q14Q!tB%f0Q16Q17g009m!t=/ei251H!s^$5!s+$0!s+$1!s+$2!s+$3Q10Q18!s|6g00:LS19g00;cS1:g00<AS1;g00<^S1<g00=<S1=f2!sR$>ZS1>g00?8S1?Q!s%'g00?]S1@O1!s$%S1AO1O2g00@BS1BO2O1S1Cg00@`S1Dg00A@S1Eg00B]S1Fg00C:S1Gg00DQS1Hg00DnS1Ig00FIS1Jg00GdS1KQ1D!u-$Fg00ICS1LQ1KQ1Jf1g00J_S1Mf2O1O2S1Ng00L?S1O!s7'PO1Q1<Q!u<%Q!u7$M^S1QQ!s%&!u/+O2S1RO2S1S!t;+Q1Lg00NCS1Tf4Q1PO2S1UO1Q!sN%VQ!s=%UO2S1WQ1Un010!s#$2!yu%XQ1P!s:-100S1YQ!uc$O^S1Zg00P;S1[Q1Y!ts&Gg00QWS1\!s9$!w<$S3S1]Q1RO1O2!vk%^O2S1_!tS&`O1S1ag00TNf4!sJ$1S1bQ1[Q!sA%cO2S1d!uH$Eg00Ui!vb%VGf4O1Q1GQ1HQ1cQ1b!s`%eO2Q1:Q!xr$Wd!sJ%!x2$O2S1fg00Y@S1gg00Z]S1hQ1`Q1eO2S1ig00\:S1jg00]TS1kQ!|K$^6O2O3S1lg00_hS1mg00aES1nf4g00bdf4!w2';g00dES1o!tB+S1p!xd/ebS1qg00g<S1rQ!t?$h[S1sQ!yK$j:S1t!sa%qQ1iO1S1u!uH%vO2S1wO1S1xg00kWS1yQ!s6%zO2S1{Q1rg00m2S1|!tc$nOS1}Q1w!v:'zQ1x!sp%~O2S20O2S21g00omS22!sH$IQ21O1Q1[!s-$!sR$23O2S24Q1w!xn01S25!ys-!ub&uO2S26!s>-qQ1hQ!u[$Q!uV$Q1ZQ!uT'!sZ$O2Q!uU&27O2S28!t{'qQ28!sL-O1S29O2S2:O1S2;Q1yQ!s1%<O2S2=!tY5y!tE$|f4Q1}Q2:!s}&2<Q2;!st%>O2S2?O2S2@!tj$B!y0$2!~Q$S2B!se/1hQ2A!tY+S2C!ts'yQ2C!wo%2C!tt'DO2S2EO2S2FQ!vu,F!vu&F!sM'GO2S2HQ2A!vu3IQ2:!s:3J!vq1!vn/!w@,O1S2KO2S2LO1S2M!tl$!s1$NO2S2O!v-0L!v-'NQ2M!sa%PO2S2QO2S2R!u--R!u-&R!u-'SO2S2TQ2L!tr3U!s73V!s73WO2S2X!sm%Y!sC3ZQ1mQ!|\%11Lf4!t}$`!tX'aQ1c!s_%[O2S2\O2S2]!s7%^!sp3_!#3%$Q1;!#6+/!#85&A!#5z&!}Q%2`Q17f6f4f3g012j!s,$4Hf3O1!zk$O!se%<Q1\Q1NO1Q1]!sz&!#4u%3S2aQ1NO5S2bQ1gQ1NQ1jQ!#3=%15j!sI%c!#6P12dQ19Q1dQ2ZQ2^!s2$fQ1lQ2Yg017TS2e!#4@$g018oS2fQ1_Q1Rg01:HS2gQ1YQ1^g01;eS2hQ1SQ1XQ1PQ2hQ1VQ1WQ1Ug01=;S2if4Q1UQ!s-%PQ2!tn%!uK%2ff1Q!#9f$f0O3S2jO3S2kO3S2lO3Q2lO5Q2kO5O3O3S2mO3S2nQ16Q1lO!tg$>TS2of4Q2Xg01@1f4Q2W!tQ$pQ25Q2V!s2${Q24Q1wg01APS2pQ21Q23g01BmS2qf4Q20g01DHS2rQ1wQ1~Q2p!{D$vQ2nO3S2sO3O3O3Q2sO5Q2hQ26Q2JQ2U!s2$=Q!|=$!s2$BQ!|]$Q2pQ2FQ2GQ!t,%EQ2rQ2CQ2DQ2e!}},!sM$!~W+!sR&?!sR$:Q2>!sR$8Q29!t]&27!t]$O3S2t!t_%S2u!s/%O3Q2uO5Q2t!to&OQ!|-$!t0$RQ2S!t'&Q!t'$LQ2P!sz'K!uY&v!sm'vO5!s$$3O3Q16Q2YO1eO5Q!w'%]g01Edf4Q2\!sg$`Q2[Q2m!sb&16Q2^!sU%19Q2`Q2bQ2c!#CW$Q!z_$Q2jO5Q2j!sQ$c!sQ$O5!x=$!|<%CQ2_Q2d!|\1O1e!#C5&1G@f6O1!#C9/!#C4@i262I!#CX$6!#D>$f0O4!s0%o").
Qed.

  (* [comment removed for export] *)
  Lemma FR_literal : forall f v, FR f -> FR (fset_out (fset_ob f (arr_set (f_ob f) (f_out f) v)) (f_out (fset_ob f (arr_set (f_ob f) (f_out f) v)) + 1)).
  Proof.
    intros f v (H1 & H2 & H3). destruct f as [fi fo fh fb fl fd fop ff fob]. unfold FR.
    cbn [f_out f_ob fset_ob fset_out]. cbn [f_out f_ob] in H1, H2, H3.
    split; [lia|]. split; [rewrite arr_len_set; exact H2|].
    intros i Hi. rewrite arr_get_set_other by lia. apply H3. lia.
  Qed.

  Lemma FR_dolen : forall k x s here f, FR f -> FRs (dolen k x s here f).
  Proof.
    induction k as [|k IH]; intros x s here f H.
    - cbn [dolen FRs]. exact H.
    - cbn [dolen]. cbv zeta. frgo; try exact H.
      + apply FR_literal. frgo. exact H.
      + apply FR_dodist. frgo; exact H.
      + apply IH. frgo. exact H.
  Qed.

  Lemma FR_fast_trip : forall x s f, FR f -> FRs (fast_trip x s f).
  Proof. intros x s f H. unfold fast_trip. apply FR_dolen. apply FR_fpull2_if. exact H. Qed.
End Frame.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Theorem fframe : forall s c r,
  let w1 := inflate_fast (mkW s c r) in
  ic_next_out c <= ic_next_out (w_c w1)
  /\ arr_len (ic_outbuf (w_c w1)) = arr_len (ic_outbuf c)
  /\ (forall i, (i < ic_next_out c \/ ic_next_out (w_c w1) <= i) -> arr_get (ic_outbuf (w_c w1)) i = arr_get (ic_outbuf c) i).
Proof.
  intros s c r. cbv zeta. unfold inflate_fast. cbn [w_s w_c w_r]. cbv zeta.
  set (o0 := ic_next_out c). set (ob0 := ic_outbuf c).
  lazymatch goal with |- context [iterZ ?n ?st ?d ?a] =>
    assert (HL : FR o0 ob0 (fst (iterZ n st d a)));
    [ apply (iterZ_ind2 (FR o0 ob0) (fun p => FR o0 ob0 (fst p)));
      [ intros f Hf; pose proof (FR_fast_trip o0 ob0 (mkFX (ic_input c) (ic_next_in c + wrap32 (ic_avail_in c - 5))
          (o0 - wrap32 (ir_out r - ic_avail_out c)) (o0 + wrap32 (ic_avail_out c - 257)) (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
          (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s)) s f Hf) as T;
        lazymatch goal with |- context [fast_trip ?x ?s ?f] => destruct (fast_trip x s f) as [f'|f' md mg] end;
        cbn [FRs] in T; [destruct (_ && _); cbn [fst]; exact T | cbn [fst]; exact T]
      | intros f Hf; cbn [fst]; exact Hf
      | split; [cbn [f_out]; lia|]; split; [reflexivity|]; intros i _; reflexivity ]
    | generalize dependent (iterZ n st d a); intros [f mm] HL ]
  end.
  cbn [fst] in HL.
  assert (HL2 : forall g, f_out g = f_out f -> f_ob g = f_ob f ->
    forall c', ic_next_out c' = f_out g -> ic_outbuf c' = f_ob g ->
    o0 <= ic_next_out c' /\ arr_len (ic_outbuf c') = arr_len ob0 /\
    (forall i, i < o0 \/ ic_next_out c' <= i -> arr_get (ic_outbuf c') i = arr_get ob0 i)).
  { intros g E1 E2 c' E3 E4. rewrite E3, E4, E1, E2. exact HL. }
  destruct mm as [[md [mg|]]|]; cbn [w_c];
    lazymatch goal with |- context [icset_outbuf c (f_ob ?G)] =>
      apply (HL2 G); [destruct f; reflexivity | destruct f; reflexivity | destruct c; reflexivity | destruct c; reflexivity] end.
Qed.
