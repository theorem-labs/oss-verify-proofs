(** * spec/zmodel/InfBackArrs2 — inflateBack's model does not read the state's lens / work / codes before it writes
      them, II: LEN, the arm that reads the tables (g-residue,           ;        's ARRAYS_FREE)

    In LEN the decoders read [codes] only inside a table [inflate_table] returned with [ret = 0] (InflateIeq's [TV]);
    the fixed tables are ROM.  [LV s1 s2]: both tables of [s1] are valid and, when one is dynamic, [s2]'s codes agree
    with [s1]'s below [is_next s1].  Under it, from [wa s1 L W C]:
    - the decodes of LEN's symbol and of the distance give the same answers ([back_lsym_am_wa], [back_dist_am_wa]);
    - the fast path gives the same record with the arrays put back ([back_fast_wa]), by InflateIeqFast's [okn]
      reading discipline for [dolen_bk] / [dodist_bk]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvKit
  InfBack InflateIeq InflateIeqKit InflateIeqArms1 InflateIeqArms2 InflateIeqFast InfBackArrs1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InfBackArrs2 () := KReplay.lz_vm "##_bI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!ti,7Numbers7BinNums1Z00!tG{s00C!t%k>!t%&Ieq!t+$okn!t&l<InfBackArrs12wa!u'{7followD!u/plateState;is_distcode!zI25Logic2eq!xZz5fstep!x\n7!wX&9dodist_bkK!|k@1K!ug;1!s_A2!}L<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4land!xSy7code_opK!~/?2!sD=8positive!sKI3!t6@1!#5H;4bool00!v]=ltb!v?l6ZIface6wrap32!tB=su!tBm!{d1_out!t%zdrop!t%x9fset_dis!u0y6f_bits!{ly9!{l$!t-}8!t-$val!|2G1!xhzpull!{3=add!w~{!y&~_hol!u-y5zmask!t%yx_beg!#8w<and!#3_x7x_whave!wSyx_saneK!z{ystep02!v4yfset_!#5lm!~Y03BAD!#>q;6option!~Qn!#:Z%QMSG_invalid!}6$ance_too_far_back!wn~!uEn!#C>&<copy_tail_bk!t+t>!t+$while3!t-o!}23nex!#5_x4f_!#=l~_from!yGx7fromptr!#;;y7x_wsiz!#5Gx5f_len!zKt:!zK$op!zG{8!x@$len!x?~tr!#7Rm!v7';!v7$do!}Yp!#L{5at!#74rI!#747codeK!#L_@1!sFB2!#TF73and00C4!#Cq%4Bool!s'$>negb_false_iff!#D;;6eqb_eqK!t'<1C!sA78eq_ind_rI!wd}ptr!#Umm!#ZG-2;wa!#X>'".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition dyn (s : inflate_state) : Prop :=
  match is_lencode s, is_distcode s with
  | CDyn _, _ | _, CDyn _ => True
  | _, _ => False
  end.
Definition CAG (s1 s2 : inflate_state) : Prop :=
  forall i, 0 <= i < is_next s1 -> arr_get (is_codes s2) i = arr_get (is_codes s1) i.
Definition LV (s1 s2 : inflate_state) : Prop := TVL s1 /\ TVD s1 /\ (dyn s1 -> CAG s1 s2).

Lemma wa_codes : forall s L W C, is_codes (wa s L W C) = C.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_lencode : forall s L W C, is_lencode (wa s L W C) = is_lencode s.
Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_distcode : forall s L W C, is_distcode (wa s L W C) = is_distcode s.
Proof. intros s L W C. destruct s; reflexivity. Qed.

Lemma iterZ_ext : forall {A B} n (st1 st2 : A -> A + B) (d : A -> B) a,
  (forall a, st1 a = st2 a) -> iterZ n st1 d a = iterZ n st2 d a.
Proof.
  intros A B n st1 st2 d a H.
  destruct (Z.le_gt_cases n 0) as [Hn|Hn]; [rewrite !iterZ_le0 by lia; reflexivity|].
  rewrite <- (Z2Nat.id n) by lia. clear Hn. revert a.
  induction (Z.to_nat n) as [|k IH]; intros a; [rewrite !iterZ_le0 by lia; reflexivity|].
  rewrite !iterZ_step by lia. rewrite H. destruct (st2 a) as [a'|b]; [| reflexivity].
  replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. apply IH.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** reads of a valid table agree *)
(* ------------------------------------------------------------------------ *)

Section Reads.
Variables (s1 : inflate_state) (L W C : arr).
Local Notation s2 := (wa s1 L W C).

Lemma CAG_wa : CAG s1 s2 -> forall i, 0 <= i < is_next s1 -> arr_get (is_codes s2) i = arr_get (is_codes s1) i.
Proof. intros H. exact H. Qed.

(** a pointer of [s1] that is dynamic makes [s1] dynamic *)
Lemma dyn_len : forall o, is_lencode s1 = CDyn o -> dyn s1.
Proof. intros o E. unfold dyn. rewrite E. exact I. Qed.
Lemma dyn_dist : forall o, is_distcode s1 = CDyn o -> dyn s1.
Proof. intros o E. unfold dyn. rewrite E. destruct (is_lencode s1); exact I. Qed.

Lemma root_rd : forall ty p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  forall h, code_at s2 p (BITSv h rb) = code_at s1 p (BITSv h rb).
Proof.
  intros ty [o| |] rb Hp T D h; [| reflexivity | reflexivity].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  rewrite !code_at_cat. exact (TV_read1 ty (is_codes s1) (is_codes s2) (is_next s1) (CDyn o) rb T CO h).
Qed.

Lemma sub_rd : forall ty p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  forall hq, let last := code_at s1 p (BITSv hq rb) in
  Z.land (code_op last) 240 = 0 -> (ty = DISTS \/ code_op last <> 0) ->
  forall h, code_at s2 p (code_val last + Z.shiftr (BITSv h (code_bits last + code_op last)) (code_bits last))
          = code_at s1 p (code_val last + Z.shiftr (BITSv h (code_bits last + code_op last)) (code_bits last)).
Proof.
  intros ty [o| |] rb Hp T D hq last L240 NZ h; [| reflexivity | reflexivity].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  subst last. rewrite !code_at_cat in *.
  exact (TV_read2 ty (is_codes s1) (is_codes s2) (is_next s1) (CDyn o) rb T CO hq L240 NZ h).
Qed.

(** the [okn] reading discipline at a root, for a dynamic or a fixed pointer *)
Lemma okn_root_any : forall ty fol p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  (forall mb e, term_ok ty mb e = true -> ~ fol e) ->
  forall n h, okn s1 s2 fol p n (code_at s1 p (Z.land h (zmask rb))).
Proof.
  intros ty fol [o| |] rb Hp T D NF n h; [| apply okn_fixed; exact I | apply okn_fixed; exact I].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  exact (okn_root s1 s2 CO ty fol (CDyn o) rb T NF n h).
Qed.

Lemma read_root_any : forall ty p rb, (p = is_lencode s1 \/ p = is_distcode s1) ->
  TV ty (is_codes s1) (is_next s1) p rb -> (dyn s1 -> CAG s1 s2) ->
  forall h, code_at s2 p (Z.land h (zmask rb)) = code_at s1 p (Z.land h (zmask rb)).
Proof.
  intros ty [o| |] rb Hp T D h; [| reflexivity | reflexivity].
  assert (CO : CAG s1 s2) by (apply D; destruct Hp as [E|E]; [exact (dyn_len o (eq_sym E)) | exact (dyn_dist o (eq_sym E))]).
  exact (read_root s1 s2 CO ty (CDyn o) rb T h).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** the fast path *)
(* ------------------------------------------------------------------------ *)

Lemma dodist_bk_eq : forall k x here f, okn s1 s2 followD (is_distcode s1) k here ->
  dodist_bk k x s2 here f = dodist_bk k x s1 here f.
Proof.
  ltac2:(KReplay.run1z (kr_t_InfBackArrs2 ()) [] "##f@p%1p%2p%3p'2g0000S10g000OQ!s-$10S11g002KS12g002iS13g004DS14p,2s1g005`!s0$p,1Lp,1Wp,1CO4S15g0079S16g008YS17!sL$O1f3f1O6g00:;S18g00:US19g00<2S1:f4f3Q15f2f1O5Q!s6%!s_$!s8%O3pB1000i201fpB1120i214here!s4$1i221x!s1$2S1;i231kpB0123Q11Q12Q13Q!u0&Q15Q16Q!tf+g00=MS1<!tl&=lS1=Q19Q1:Q1<!tS12i242OK!t#$4!s+$0!s+$1!s+$2Q10Q1;!t?G>FS1>f4O1!tC&>eS1?g00?CS1@g00?`S1Ag00@>S1Bf2!sZ$A\S1Cg00B:S1DQ!s%'g00B_S1EO1!s$%S1FO1S1GO2g00CDS1HO!se%CbS1IQ1=Q1If0O2S1JQ18Q1IQ1?Q1@Q1AQ1Bf3O1Q1GO2Q!s]%f0O3!sI$!sO45!sO78!vU$IQ19f1!s-%g00DBS1Kg00D_S1Lg00F6S1Mg00FSS1Ng00GnS1Og00IIS1P!s\$3Q!sW$JhS1QQ1PQ1Of5g00LDS1Rf6O1O2S1Sg00MdS1T!s7'UO1!ti&6O1Q!vG$OCS1VQ!s%&!v?-WO2S1XO2!t;+Q1Qg00OhS1Yf7Q1UO2S1ZO1Q!sK%!s:$ZO2Q1Zn010!s#$20000Q1U!s7-100S1[Q!uZ$QCS1\g00Q`S1]Q1[!tj&Lg00S<S1^!s9$!w\$TXS1_Q1XO1O2O2O1O2!tD$S1`O1S1ag00V3S1bf7!sG$1S1cQ1]Q!sD%d!u9&9g00WNS1e!vV%WlS1ff7O1Q1LQ1MQ1dQ1c!sc%gO2!x4%g00YIS1h!sM%!x1$!yG$ZeS1ig00\BS1jQ1`Q1gO2S1kg00]_S1lg00_9S1mQ!~t$_[O2S1nO3g00aMS1og00bjS1pf7g00dHS1qf7!w+'@g00ehS1r!tB+!x[/gES1sg00h_S1tQ!t?$j>S1uQ!yB$k]S1v!s^%sQ1kO1S1w!u&%S1xO1S1yg00m:S1zQ!s6%{O2Q1tg00nUS1|f7g0101S1}Q1x!v4'{Q1y!sj%O2S1~g011OS20!sB$NQ1~O1!w0$~!w?%O2Q1x!x\01!yU-!uJ&w!yj0sQ1jQ!uC$Q!u>$Q1\Q!u<'!sW$O2Q!u=+2!wt+sQ21!sI-!sD%2O1S23Q1zQ!s1%4!t80!tM&z!t<$|f7Q1}Q22!sw&24Q23!u_'!tX$H!sz%5!tP%!sY,1jQ25!tG+S26!ta'zQ2!|c$s!s-$!vS+27Q!vN+2!tP$]!s-$!vN&25!vN222!v_<s!vG1!vn,!tX%8O1S29!tW$!s1$:!u/128!ub':Q29!tn,;!tn-;!tn&;!tn,8!t]1!s4?!}S%!u53oQ!{Q%12nS2<f7!tb$`!tC'aQ1d!tZ'!sd5S2=!}s%!#6R+!#4g$!#8$&F!#4]%2>!#6d%S2?Q1:f9f7Q15g014KS2@Q15Q17Q15O1S2A!yy$T!so%AQ1^Q1SO1Q1_!t+&!v6'BO3Q1SO5Q1iQ1SQ1lQ!~0&15iO2S2CO3S2D!#5C0!x%69f1Q!u<+!tk+!#;9$2@!#;A%!#;;&Q!tD,!t%AO3i253E16pB1125f1!#9t54O!#9t/S2Eg017SS2FO3Q!#=T%!vz%K!{&'NQ1OQ!#9W,Q!#9R'4Q1Rf!{s&T!s/%S2G!va&!#;0%WO2S2!#4a-!se$Yf6Q2GO2S2IO1Q!sF%!s:$IO2Q2I!#8|12G!#8|12J!tk$\!zV$J!t?&LQ1^!s4$!x#%2HO!#8h+2!xt$KO1S2LQ1b!#;A$O1S2M!si$!s?$N!#8c&Q1e!tv$f!x}%!|-%NQ2M!sY%O!#8Y&Q1h!sH%!#8T%!y'$jQ2KQ2OO2S2P!y6$nO3!{V&6Q1qf6!#7|'Q1r!se+!~/32P!~/'vf!#3G&PO1S2Q!~7'RO1S2S!~7$!s1$T!~7+6!~7$R!u/'TQ2S!~7,U!~7-U!~7&U!~7,R!#7O=6O1Q2Q!#7O7!t},\!u$+!sW$O2Q!u%,V!#7O,V!sI-!sD%WO1S2X!uG$!s1$Y!#7O1!s{$z!uZ0W!uZ'YQ2XO!#7O5ZO1!v511jQ2Z!tG+S2[!#7O,[!w-&[O!#7O,\!vN-\!vN&\!vN,Z!#7O2W!#7O@!vG,!vn,!tX%]O1S2^!tW$!s1$_!x>2]!ub'_Q2^!tn,`!tn-`!tn&`!tn,]!#7Og6Q2<f6!u6$K!t>&2LQ2NO!#7J;O2pB0125!#40%2Eg0183S2aO3!#G00!#7J'!vH$!#H#&2?!#Gf1!sY'8!sY/!#Ga6:f<f:Q15Q!#8/$!#8#'9O!#8#'Of8Q1Rf9!w>%bO!#85&9!#85+cO3Q2b!#85$2bQ1lQ!#8$$d!#4G1!tE1!#7f;!su+!sg3O3i263E64pB1126!#7X+!uf'7!uf/S2eQ!#7N$Ig018SS2f!#80'f0O1Q!v}%8Q1If1!sP$!#O`$S2g!s<&0!sf&!s['1!s[&S2h!sQ%Q2h!sQ&2!sg-g018nf0O1f1n20!u8'1!u9$000i271b!x^$7!x'$g!uD$7f0!u>,!wE$!#9m&S2if4O2!xZ'i!tc&2Q12Q!uI,@f1f0O2!u$,2f2f1!uJ,j!s;&!#MX+!s[$2f1!s[&S2k!uK'k!sR&3f2!uJ-9P!t1%!uL;81m!uL$8i291n!s1$9S2l!tx'j!u]$8!s+$9S2mf0!uc&;!uc&S2nQ1Hf1!u6'Q!s6$O3Q2lQ!sU-=!xR&S2oQ1Hf5!sU,o!sU$f<g01:0!s;&!sZ%>!vn-3!s@4!yH'3f2f0O4!{\&=Q1Rf>!~z%S2pO!w3+2!|;&!zp,!|B%!t3$AQ2p!|/&>!|/,qO3!{O7qO3S2rO!#Tn;fAQ2rO6!tIE?!}e/>Q1Rf?!u/%!tY&?!tY,s!tY9sO3S2t!tY>BQ2tO6!tT$9Q1:fCfA!#3>5@!tW/?Q1Rf@!#3>$u!tZ+@!tZ,vO3Q2u!#Y|$CfA!~o<!sN'O3f0!u~@A!tM/@Q1RfA!u~0A!tJ,w!u~9wO3!u{>E!sY6!tH%B!tH/AQ1RfB!tH0B!tH'O3O6g01:KS2xg01:iS2y!tO/y!w%,GfE!w%+f0!t7&D!t7/CQ1RfD!w$%z!t:+D!u\,{O3Q2z!w$%GfE!w$<!sN'S2|O3i2:1c!}v$:Q2x!w4%!ul9C!t[/BQ1RfC!t[%}!t[+C!t[,~O3S30!}2$!uY1f0!ts%!tK%;1z!tK$;fEfDQ30Q2}!}M$!xa32~O3f1O6Q2Ag01<I!s>$!#aZ0O6!#_$$i2<2EQ!s2$<!#4s$!#4q'1012!#4z%pB2124!s+$6i2=1H!s1$=!s+$5!s270126!#7=&e!#9E%!#J2$iQ1Of7Q1Rf8O1O2!#;Y&!#=~%6n0112701!#Hn$f0O1!tD%!s+$7!#>J$!sJ01!sJ+!tK%7!va+Q1>f5O1!#cZ0!s;+!v2$!#c_&e!#b,:i2>2IH!s2$>!s+$3f0O!sN%3o").
Qed.

Lemma dolen_bk_eq : forall k x here f,
  (forall h, code_at s2 (is_distcode s1) (Z.land h (x_dmask x)) = code_at s1 (is_distcode s1) (Z.land h (x_dmask x))) ->
  (forall h, okn s1 s2 followD (is_distcode s1) 4 (code_at s1 (is_distcode s1) (Z.land h (x_dmask x)))) ->
  okn s1 s2 followL (is_lencode s1) k here ->
  dolen_bk k x s2 here f = dolen_bk k x s1 here f.
Proof.
  induction k as [|k IH]; intros x here f DR DO OK; [reflexivity|]. cbn [dolen_bk].
  destruct (code_op here =? 0) eqn:E0; [reflexivity|].
  destruct (negb (Z.land (code_op here) 16 =? 0)) eqn:E16.
  - cbv zeta. rewrite wa_distcode, DR. apply dodist_bk_eq. apply DO.
  - destruct (Z.land (code_op here) 64 =? 0) eqn:E64; [| reflexivity].
    apply Z.eqb_neq in E0. apply Bool.negb_false_iff in E16. apply Z.eqb_eq in E16. apply Z.eqb_eq in E64.
    cbn [okn] in OK. specialize (OK (conj E0 (conj E16 E64)) (f_hold (fdrop f (code_bits here)))). destruct OK as [EQ OK].
    rewrite wa_lencode, EQ. apply IH; assumption.
Qed.

Lemma fast_trip_bk_eq : forall x f, LV s1 s2 ->
  x_lmask x = zmask (is_lenbits s1) -> x_dmask x = zmask (is_distbits s1) ->
  fast_trip_bk x s2 f = fast_trip_bk x s1 f.
Proof.
  intros x f (TL & TD & D) Xl Xd. unfold fast_trip_bk.
  rewrite wa_lencode, Xl.
  rewrite (read_root_any LENS (is_lencode s1) (is_lenbits s1) (or_introl eq_refl) TL D).
  apply dolen_bk_eq.
  - intros h. rewrite Xd. exact (read_root_any DISTS (is_distcode s1) (is_distbits s1) (or_intror eq_refl) TD D h).
  - intros h. rewrite Xd. exact (okn_root_any DISTS followD (is_distcode s1) (is_distbits s1) (or_intror eq_refl) TD D
                                    term_DISTS_nofollow 4 h).
  - exact (okn_root_any LENS followL (is_lencode s1) (is_lenbits s1) (or_introl eq_refl) TL D term_LENS_nofollow 4 _).
Qed.
End Reads.

Lemma inflate_fast_bk_wa : forall s L W C c r, LV s (wa s L W C) ->
  inflate_fast_bk (mkW (wa s L W C) c r) = wwa (inflate_fast_bk (mkW s c r)) L W C.
Proof.
  intros s L W C c r HV. unfold inflate_fast_bk. cbn [w_s w_c w_r].
  replace (is_wsize (wa s L W C)) with (is_wsize s) by (destruct s; reflexivity).
  replace (is_whave (wa s L W C)) with (is_whave s) by (destruct s; reflexivity).
  replace (is_wnext (wa s L W C)) with (is_wnext s) by (destruct s; reflexivity).
  replace (is_window (wa s L W C)) with (is_window s) by (destruct s; reflexivity).
  replace (is_lenbits (wa s L W C)) with (is_lenbits s) by (destruct s; reflexivity).
  replace (is_distbits (wa s L W C)) with (is_distbits s) by (destruct s; reflexivity).
  replace (is_sane (wa s L W C)) with (is_sane s) by (destruct s; reflexivity).
  replace (is_hold (wa s L W C)) with (is_hold s) by (destruct s; reflexivity).
  replace (is_bits (wa s L W C)) with (is_bits s) by (destruct s; reflexivity).
  cbv zeta.
  lazymatch goal with |- context [iterZ ?n ?st2 ?d ?a] =>
    lazymatch st2 with context [wa] =>
      erewrite (iterZ_ext n st2 _ d a)
        by (intros f; cbv beta; rewrite (fast_trip_bk_eq s L W C _ f HV); reflexivity)
    end
  end.
  destruct (iterZ _ _ _ _) as [f mm]. unfold wwa, wa. cbn [w_s w_c w_r].
  destruct mm as [[mode [msg|]]|]; destruct s; reflexivity.
Qed.

Lemma back_fast_wa : forall w L W C, LV (w_s w) (wa (w_s w) L W C) ->
  back_fast (wwa w L W C) = wwa (back_fast w) L W C.
Proof.
  intros [s c r] L W C HV. cbn [w_s] in HV. unfold back_fast. cbn [wwa w_s w_c w_r].
  set (s' := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  assert (E1 : iset_bits (iset_hold (wa s L W C) (ir_hold r)) (ir_bits r) = wa s' L W C) by (subst s'; destruct s; reflexivity).
  rewrite E1.
  assert (HV' : LV s' (wa s' L W C)).
  { subst s'. destruct s. exact HV. }
  (* zlib 1.4 (            ,           ): back_fast no longer updates whave, so the state goes to inflate_fast_bk as
     it is (1.3.1's proof stepped through that update here) *)
  replace (is_window (wa s' L W C)) with (is_window s') by (destruct s'; reflexivity).
  replace (is_wsize (wa s' L W C)) with (is_wsize s') by (destruct s'; reflexivity).
  rewrite inflate_fast_bk_wa by exact HV'.
  destruct (inflate_fast_bk _) as [s3 c3 r3]. unfold wwa. cbn [w_s w_c w_r].
  destruct s3; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** LEN's symbol and the distance, one decode at a time *)
(* ------------------------------------------------------------------------ *)

(** a decode in lock step: the left run's state [s2], the right run's [s1], given the reads agree *)
Ltac dc2 hc :=
  lazymatch goal with |- ?A = ?B =>
    match A with context [DECODE_k ?k ?p ?ix ?nd (mkW ?s2 ?c ?r)] =>
    match B with context [DECODE_k k p ix nd (mkW ?s1 c r)] =>
      let HC := fresh "HC" in
      assert (HC : forall h, code_at s2 p (ix h) = code_at s1 p (ix h)); [hc | ];
      let E := fresh "E" in let K := fresh "K" in
      destruct (DECODE_k_par k p ix nd s1 s2 c c r eq_refl HC) as [E K]; rewrite E; clear E HC;
      destruct (DECODE_k k p ix nd (mkW s1 c r)) as [?here ?w|?w|?rc ?w];
      [destruct K as (?hq & ?r' & ?Hhere & -> & _) | destruct K as (?r' & -> & _) | destruct K as (?r' & -> & _)];
      cbn [reput]
    end end
  end.

Ltac closeup := repeat match goal with |- context [if ?b then _ else _] => destruct b; wred end; reflexivity.

Lemma back_lsym_am_wa : forall s c r L W C, TVL s -> (dyn s -> CAG s (wa s L W C)) ->
  back_lsym_am (mkW (wa s L W C) c r) = amap L W C (back_lsym_am (mkW s c r)).
Proof.
  intros s c r L W C TL D. unfold back_lsym_am, amap, wwa. unfold wa at 1. wred.
  dc2 ltac:(exact (root_rd s L W C LENS (is_lencode s) (is_lenbits s) (or_introl eq_refl) TL D)); wred;
    [| unfold wa; wred; reflexivity | unfold wa; wred; reflexivity].
  destruct (negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0)) eqn:EL; wred.
  - apply andb_prop in EL. destruct EL as [NZ L240]. apply Bool.negb_true_iff in NZ. apply Z.eqb_neq in NZ.
    apply Z.eqb_eq in L240. subst here.
    dc2 ltac:(intros h; exact (sub_rd s L W C LENS (is_lencode s) (is_lenbits s) (or_introl eq_refl) TL D hq L240
                                 (or_intror NZ) h)); wred; unfold wa; wred; reflexivity.
  - unfold wa; wred; reflexivity.
Qed.

Lemma back_extra_am_wa : forall (add : inflate_state -> Z -> inflate_state) s c r L W C,
  (forall s0 v, add (wa s0 L W C) v = wa (add s0 v) L W C) ->
  back_extra_am add (mkW (wa s L W C) c r) = amap L W C (back_extra_am add (mkW s c r)).
Proof.
  intros add s c r L W C HA. dst s. unfold back_extra_am, amap, wwa. unfold wa at 1. wred.
  destruct (f_extra =? 0); wred; [reflexivity|].
  nb2; wred; [| reflexivity | reflexivity].
  rewrite <- HA. reflexivity.
Qed.

(** NEEDBITS / an [if], in lock step, until both runs end *)
Ltac drive := repeat (first [ progress nb2 | match goal with |- context [if ?b then _ else _] => destruct b end ]; wred);
              try reflexivity.

Lemma back_dist_am_wa : forall op s c r L W C, TVD s -> (dyn s -> CAG s (wa s L W C)) ->
  back_dist_am op (mkW (wa s L W C) c r) = amap L W C (back_dist_am op (mkW s c r)).
Proof.
  intros op s c r L W C TD D.
  pose proof (root_rd s L W C DISTS (is_distcode s) (is_distbits s) (or_intror eq_refl) TD D) as HR.
  pose proof (fun hq L240 => sub_rd s L W C DISTS (is_distcode s) (is_distbits s) (or_intror eq_refl) TD D hq L240
                               (or_introl eq_refl)) as HS.
  clear TD D. dst s. unfold back_dist_am, back_extra_am, amap, wwa. unfold wa at 1. wred.
  destruct (Z.land op 15 =? 0); wred.
  2:{ nb2; wred; [| reflexivity | reflexivity].
      dc2 ltac:(exact HR); wred; [| reflexivity | reflexivity].
      destruct (Z.land (code_op here) 240 =? 0) eqn:EL; wred.
      - apply Z.eqb_eq in EL. subst here.
        dc2 ltac:(exact (HS hq EL)); wred; [drive | reflexivity | reflexivity].
      - drive. }
  dc2 ltac:(exact HR); wred; [| reflexivity | reflexivity].
  destruct (Z.land (code_op here) 240 =? 0) eqn:EL; wred.
  - apply Z.eqb_eq in EL. subst here.
    dc2 ltac:(exact (HS hq EL)); wred; [drive | reflexivity | reflexivity].
  - drive.
Qed.
