(*                       (E13 (c), the hp <> 0 lift's spec-side fact): InflateHead's loop with the header commutes with
   the input padding of InflateInvC.wpad, the header record included. The J6U call theorems at hp <> 0 run the machine on
   the padded call, so the header record they carry is the padded run's; this says it is the unpadded run's (inflate_hm's).
          's InflatePad.sim2 lifted to the header monad: the values related, the iw part padded, the header equal.
   NAME / COMMENT read the input through scan_store and EXTRA through arr_slice, both at next + 4 on the padded side. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  InflateInvC GzHeader InflateHead InflatePad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePHead.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflateHPad () := KReplay.lz_vm "##vXC;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel;InflateHPad4HPad:psim_EXTRAC:!t,qpsimI47Corelib4Init9Datatypes4unit00!sF25Logic2eq00!t\oead:har!u^y9!v`$bindI!t#e<!t#&State=i!s3%_state!v1t3hgs!syr5h!u~$!xc<bool!u>uAMHC!tA<negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4landC!xBr8is_flagsK!u$+7Numbers7BinNums1Z02!sD=8positive!sKI3!t6@1!xntlift!s{nArms8NEEDBITSI!uA?0!tDr4HOLD!}$tus!ygs;iset_length!t&f6ZIface6wrap32!uvr8head_up!#6$f8GzHeader9gz_h!s0$!xrh!s~+Agzh_set_extra_len!yxr7hcrc_o!s}s4CRC!x#s4hretK!#=b@1!~UsINITBITS!xCo=!xC0!uH<6option02!#:i<list!#3{s8set_mode!#3+r5!#A0v8psim_hgsC!#CL68eq_ind_r!tDr!#BN$!#9^i:!t#&Pad<sim_!#9a&!t%q8sim_!#9Fi!xE02!#9Fg!tx-6sim_us!wyr=!y?%!#8K%!u{s:iset_check!t%ucrc32!u+w8is!u&%K!#3i@!#7qf!#=k%5wrap8!#Fn;6shiftr!t^B1!#3Kw!#9U4!#Oq+1!~Fv!#9Rm!t%3!#7im!#<q-!#Qw&LEN!zIs7is_wrap!s~s6TYPEDO!#NZ<andb!#L3F1!}3wwbits!#4:x!t%x;!#4:%init!t&s5FLAG!#BGo<!#BG&done!#Q:?3!|7nArms4!~6$!z2;3or!#UH<6modulo!#6pl6wrap64!#V~<add!#8-mshl!#NroArms6go_ba!ttnJMSG_incorrect!#Ny%!#=Uk!t3&:Z_DEFLATED!s{mNMSG_unknown_compression_method!w?r8DROP!#:Bi!~K1iv_16!zR=ltb!vRmG!x\%valid_window_size!vKr3aux!vFs9iset_dmax!#8txfla!#eWoArms?set_adl!|`n!u00=i!t'$!#9}y6DICTI!#M<s4TYPE!s{f!#O82!#Dot:sim_!#6ok!#Ep2!#3Wm!t%-7sim_!}5i!s|-C!#Gq&!{3q!#Gx-9harm_HEAD".
Local Open Scope Z_scope.

(** related results: the values by RA, the work record padded, the header the same.
                           , zlib 1.4 (as rt14's InflatePad.ares_R): on the need-dictionary return the padded
    record's total_in may differ (1.4's DICT arm adds in - avail_in before returning, inflate.c l.709-712) *)
Definition hres_P {A} (RA : A -> A -> Prop) (r1 r2 : hres A) : Prop :=
  match r1, r2 with
  | HRun a1 x1, HRun a2 x2 => RA a1 a2 /\ x1 = (wpad (fst x2), snd x2)
  | HLeave x1, HLeave x2 => x1 = (wpad (fst x2), snd x2)
  | HRet rc1 x1, HRet rc2 x2 =>
      rc1 = rc2 /\ (x1 = (wpad (fst x2), snd x2)
                    \/ (rc2 = Z_NEED_DICT /\ x1 = (wpad (tin_set (fst x2) (ic_total_in (w_c (fst x1)))), snd x2)))
  | _, _ => False
  end.
Definition psim {A} (RA : A -> A -> Prop) (m1 m2 : AMH A) : Prop := forall w g, hres_P RA (m1 (wpad w, g)) (m2 (w, g)).

Lemma psim_bind : forall {A B} (RA : A -> A -> Prop) (RB : B -> B -> Prop) (m1 m2 : AMH A) (f1 f2 : A -> AMH B),
  psim RA m1 m2 -> (forall a1 a2, RA a1 a2 -> psim RB (f1 a1) (f2 a2)) -> psim RB (hbind m1 f1) (hbind m2 f2).
Proof.
  intros A B RA RB m1 m2 f1 f2 H Hf w g. unfold hbind. specialize (H w g).
  destruct (m1 (wpad w, g)) as [a1 x1|x1|rc1 x1]; destruct (m2 (w, g)) as [a2 [w2 g2]|[w2 g2]|rc2 [w2 g2]];
    cbn [hres_P fst snd] in H; try contradiction.
  - destruct H as [Ha ->]. exact (Hf _ _ Ha w2 g2).
  - subst x1. reflexivity.
  - exact H.   (* 1.4: a return passes through bind unchanged, its relation with it *)
Qed.
Lemma psim_lift : forall {A} (RA : A -> A -> Prop) (m1 m2 : AM A), sim2 RA m1 m2 -> psim RA (hlift m1) (hlift m2).
Proof.
  intros A RA m1 m2 H w g. unfold hlift. specialize (H w).
  destruct (m1 (wpad w)) as [a1 w1|w1|rc1 w1]; destruct (m2 w) as [a2 w2|w2|rc2 w2]; cbn [ares_R] in H; try contradiction;
    cbn [hres_P fst snd].
  - destruct H as [Ha ->]. split; [exact Ha | reflexivity].
  - subst w1. reflexivity.
  - (* 1.4: ares_R's return clause carries the need-dictionary disjunct *)
    destruct H as [-> [E|[ND E]]]; split; try reflexivity;
      [left; rewrite E; reflexivity | right; split; [exact ND | f_equal; exact E]].
Qed.
Lemma psim_ret : forall {A} (RA : A -> A -> Prop) a1 a2, RA a1 a2 -> psim RA (hret a1) (hret a2).
Proof. intros A RA a1 a2 H w g. split; [exact H | reflexivity]. Qed.
Lemma psim_leave : forall {A} (RA : A -> A -> Prop), psim RA hleave hleave.
Proof. intros A RA w g. reflexivity. Qed.
Lemma psim_hgs : forall {A} (f : inflate_state -> A), psim eq (hgs f) (hgs f).
Proof. intros A f w g. split; reflexivity. Qed.
Lemma psim_hgr_id : psim (fun r1 r2 => r1 = padr r2) (hgr (fun r => r)) (hgr (fun r => r)).
Proof. intros w g. split; reflexivity. Qed.
Lemma psim_hgw : psim (fun w1 w2 => w1 = wpad w2) hgw hgw.
Proof. intros w g. split; reflexivity. Qed.
Lemma psim_hgh : psim eq hgh hgh.
Proof. intros w g. split; reflexivity. Qed.
Lemma psim_head_upd : forall f, psim eq (head_upd f) (head_upd f).
Proof.
  intros f w g. unfold head_upd. change (is_head (w_s (wpad w))) with (is_head (w_s w)).
  destruct (is_head (w_s w) =? 0); split; reflexivity.
Qed.

(** NAME / COMMENT's scan at the padded input *)
Lemma scan_store_pad4 : forall a next have ds len buf max,
  scan_store (arr_pad4 a) (next + 4) have ds len buf max = scan_store a next have ds len buf max.
Proof.
  intros a next have ds len buf max. unfold scan_store. apply loopZ_ext. intros [[[copy x] len0] buf0]. cbv beta iota.
  replace (next + 4 + copy) with (next + copy + 4) by lia. rewrite arr_get_pad4'. reflexivity.
Qed.

Section HPad.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac rnormp := cbn [padr irset_next irset_in ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                      wpad w_s w_c w_r padc icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out
                      ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg fst snd] in *.
  Ltac rec_eqp := intros [rq1 rq2 rq3 rq4 rq5 rq6 rq7 rq8 rq9];
    first [ reflexivity
          | cbv [padr irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret];
            cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]; f_equal; lia ].
  Ltac sim_leafp :=
    first [ exact sim_PULLBYTE | apply sim_NEEDBITS | exact sim_HOLD | apply sim_BITS | apply sim_DROPBITS | exact sim_INITBITS
          | exact sim_BYTEBITS | apply sim_set_mode | apply sim_set_msg | apply sim_go_bad | apply crc_input_sim
          | apply (sim_aux iv) | apply sim_set_adler_check | apply (sim_dispatch iv flush)
          | apply sim_gs | apply sim_us | apply sim_leave | apply sim_return
          | apply sim_ret; reflexivity
          | apply sim_gr; intros [? ? ? ? ? ? ? ? ?]; reflexivity
          | apply sim_ur; rec_eqp ].
  Ltac hyppsim := match goal with H : psim eq ?a _ |- psim eq ?b _ => constr_eq a b; exact H end.
  Ltac psim_leaf :=
    first [ hyppsim | apply psim_hgs | apply psim_hgh | apply psim_head_upd | apply psim_leave | apply psim_ret; reflexivity
          | apply psim_lift; sim_leafp ].
  Ltac psim_t :=
    repeat first
      [ solve [hyppsim]
      | progress rnormp
      | eapply psim_bind; [exact psim_hgr_id | let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
      | eapply psim_bind; [exact psim_hgw | let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
      | eapply (psim_bind eq); [solve [psim_leaf] | let H := fresh in intros ? ? H; subst]
      | eapply (psim_bind eq); [solve [psim_t] | let H := fresh in intros ? ? H; subst]
      | solve [psim_leaf]
      | progress rewrite ?scan_store_pad4, ?arr_slice_pad4
      | match goal with |- psim _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end
      | match goal with |- context [gzh_extra ?h] => destruct (gzh_extra h) end
      | match goal with |- context [scan_store ?a ?b ?c ?d ?e ?f ?g] =>
          destruct (scan_store a b c d e f g) as [[[? ?] ?] ?] end ].

  Lemma psim_HCRC : psim eq harm_HCRC harm_HCRC.
  Proof. unfold harm_HCRC. psim_t. Qed.
  Lemma psim_hname_like : forall flag getb getmax setb,
    psim eq (hname_like flag getb getmax setb) (hname_like flag getb getmax setb).
  Proof. intros flag getb getmax setb. unfold hname_like. psim_t. Qed.
  Lemma psim_COMMENT : psim eq harm_COMMENT harm_COMMENT.
  Proof. pose proof psim_HCRC. pose proof (psim_hname_like 4096 gzh_comment gzh_comm_max gzh_set_comment). unfold harm_COMMENT. psim_t. Qed.
  Lemma psim_NAME : psim eq harm_NAME harm_NAME.
  Proof. pose proof psim_COMMENT. pose proof (psim_hname_like 2048 gzh_name gzh_name_max gzh_set_name). unfold harm_NAME. psim_t. Qed.
  Lemma psim_EXTRA : psim eq harm_EXTRA harm_EXTRA.
  Proof. pose proof psim_NAME. unfold harm_EXTRA. psim_t. Qed.
  Lemma psim_EXLEN : psim eq harm_EXLEN harm_EXLEN.
  Proof. ltac2:(KReplay.run1z (kr_t_InflateHPad ()) [] "##Llp%1p'2g0000g001OS10g002cS11g003CS12Q11O!s3$]S13Q13O4g0057S14g006PS15Q11Q12Q15O!s-%!sV%80Q15Q15f0i201spB0120O2S16Q16Q15g009CS17!sd$1g00:XS18g00;8S19!sl'<KS1:g00<iS1;g00=FS1<g00=dS1=f0!sJ$?=S1>g00?[S1?Q!s%=g00@@O1O1O1S1@O1S1A!s4%!s$'S1BO2g00@eS1CO2O1Q!tm-ACS1D!s1%BXQ1>Q1AO1S1EO1S1FO2S1G!sQ$7g00D0S1H!s4$DQ1Hg00DNS1IO2S1JQ1H!s{/EbS1K!v'%G5S1Lf0g00HQS1Mf1O1O2!vT&1S1N!t+%!s`+IbS1Og00K:S1Pg00LRS1Qf0Q1Mf2O1O2i211h!se$!uO$R!se/Q18Q!w%,N0S1Sf4O!t}%1g00OGS1T!sm%S1Ug00P[!s?%QoS1VO2S1Wn010!s#$20000!ub'1g00ROS1X!u0$000S1YO4!s1%!s-,i224hold!tl$2!s>,Q1OQ!uB$Sg!u~$UAg00UcQ1HO!v',1S1ZO1S1[!tP-1!tP&!uU+!tY&VCS1\g00W[S1]!uD%^!sF$3!ta1S1_O4S1`!w4%S1aQ1ag00Y1!{$'!z{'!s6%!{S%f1f0O3g00ZIS1b!s7$!sB$0!{u'1O1Q1`!w;7Q1:Q1;Q1<Q1=f!y}$BO2Q!z12Q!yg'Q!yb&!yR0Q!y#1Q!xO<Q1Sf6O1Q1UQ!w|5!wc6!w[1S1cO4Q!w35_O4O4i232a1!sW$3Q14!tI'!uq'!s-'!um91!um1S1d!upw5!up\!um6S1eQ1eQ1_!s%$d!t9$8!x_3!tM+f0!uGw7!uGqfQ1fO4f0!x,>G!s%$cQ1cg00ZgS1g!sM0FQ1Fg00\@Q1EO1O5!sm/!|1%S1h!t,$H!s>'H!t,/J!v+_8!v+TS1iQ1iQ1g!tB$!t['IQ1Ig00][O5!s>$!sA&!u6%Q1b!s2$!s=$!x[1!u&W;!u&N!sj-KQ15Q1L!#80$3!#8j-!t:1OQ1PQ!#8X&4!#65+!sN3!tb5D!s>$T!s[%!tnI!vt&!~\?!u-02!u-,S1jO1S1kQ1k!u7>3!u7J:!u7/3!u7KS1lQ1lQ!{80g00_2Q!tk%mQ1mg00`ES1n!s9$!{E,h!ui>!u805!#:X-oO1S1pQ1p!uA><!uA/5!uACS1qQ1qg00aZS1rQ1o!vE&!tqB!t@0>!t@/7!t@8S1sQ1sQ1Y!s%$!sY&!#5UC!sz'9!sz:tQ1t!#4+$!#3Z0T!~7%!s,&n!#AV$c7f0g00dRg00em!#D%%gFS1u!#BB$gfS1vf9O1Q!s8$Q1vg00i6f9Q1>Q1@O1O2!sY$iV!#?7$3O3O2!|T,O5g00j6!tV0VQ1Vg00k!~<%VO2O5i241bn01124!u>'pB2124!w<-!uC1XQ1Xg00khO5i252H!#?3$5i262a6!s2$!s+%3O:!s@'72a5!s2$7!s@382a!}%%8!s@'f2f0O6!sF'92a3!s2$9!s`3:2a!tH%:!s@'Q1rQ1ZO1!uD&1!#8b$!uD4!yZ<^Q!#B+0!s21!u{1\Q1]!s-,g00mC!s0$!|_-f!u%%5!u57!u/1!ui1;2a!x3%;!uO,!zR/g00n^S1wQ1wO4ei2<1H!uZ$<o").
Qed.
  Lemma psim_OS : psim eq harm_OS harm_OS.
  Proof. pose proof psim_EXLEN. unfold harm_OS. psim_t. Qed.
  Lemma psim_TIME : psim eq harm_TIME harm_TIME.
  Proof. pose proof psim_OS. unfold harm_TIME. psim_t. Qed.
  Lemma psim_FLAGS : psim eq harm_FLAGS harm_FLAGS.
  Proof. pose proof psim_TIME. unfold harm_FLAGS. psim_t. Qed.
  Lemma psim_HEAD : psim eq (harm_HEAD iv) (harm_HEAD iv).
  Proof. ltac2:(KReplay.run1z (kr_t_InflateHPad ()) [] "#$2|p%1p%2p%3p'2g0057S10g006PS11g002cS12g003CS13Q11O1Q13Q12O1g0080Q11Q11f0i201spB0120O2S14Q14Q!sf$:XS15g00;8S16!s^'<iS17g0108S18f0!s:$@eS19O2g00ACS1:Q!tD$VCS1;g011PS1<O1O2S1=g009CS1>Q12!s%$!sQ&BXg00?=S1?g00?[S1@Q!s%'g00@@S1AO1O1S1BO1S1CO1S1DO1S1EO1S1FO2S1G!su$>g00D0S1H!t''Hg00DNS1IO2S1JQ1HQ15Q!uB+12gS1Kg00<KS1LQ17g00=FS1MQ18f2O1Q1?!tS$!tK&NO2Q19O!s?$7f0Q1?g013ES1OQ!s%0!u3+!s5+OQ1CO1!s$;S1PO2S1QO2Q!v8,!tu+!te$13jS1R!tb%9O2S1Sg00EbS1T!wp$15CS1U!ta$!tV-A!t,'VO1S1WO2!xR%S1XO1S1Yg00P[!wF%QoS1ZO2S1[n010!s#$20000!vs%!ta'!t:%0c7S1\f0g016^!sz,]O1S1^!sW1!xL&OGS1_f2O1O2!sF8ROS1`O2S1a!s<+Q!yP$8:S1bO1!t3$000S1cO4!s1'd!s1'!s9,eO4!t'+g00Ibg00K:g019P!t}$:i!v2%2i211h!u/$1S1fO1S1g!tg'!yP/1;GS1h!vr$!z1$iO1S1jO2S1k!y`4<[S1lQ17Q!yS%4!yS&!t=$!wy$Q!yw&1=8S1mg01=XS1ng01>iS1og01?FS1pf0Q1iO2S1qg00i6S1rf2!s8$O!zM'OQ1V!xD%s!zM+S1tO!vm+1@VS1ug01AlS1v!}-%w!uR2Q!uM&!|]$xO1S1yO2S1z!uM1!u%%!vY$CQS1{!tR%!we%ug01DfS1|!t/%}!xD41FOQ!t%%~O2S20!w#1z!v_4GgS21p,2ivO1!sO$1!sO$4!s/$!ta-lg01I=S22Q1WQ1of1!vO%23O2Q1K!u%%Q1Rf0!|9'24O1S25Q22!s='23!vn$2!uB/IZS26!uB$27!}<824!{g%Q!|v%o!w^+!#67%1Q!|KA!v4&K<S28!u]$!}o%LOS29f0Q1p!yF'Q1of3!uK&:!t/-2!|L3!~Y&Mif0!u`$!}@&2;O1S2<!tL8ODS2=g01PcS2>!ud%?!w_1!#5z$!s^0Q1;!v#$H!v{'M!#3o%@!s%1D!#5&/2@!z]+g01RAS2Ag01SXS2B!vE1!~u+a!}~&2CO4S2Di224hold!uM$2S2E!~G+2F!s1,G!s1,H!~p,!t001!v_&4S2IQ2I!sB-101S2Ji232b4!sK$3S2K!sw,LO4S2M!sr1S2N!sP'OO4S2P!sE1i242b8!sH$4!t]81!t]&2!t{;S2Q!x7'RQ2Rg00Y1!#=?&!#=:'2S!s9%Q13Q11f1f0O3S2Tg00ZIS2U!s:$!#7S$1OS2V!v}$!#>7$Q2Q!#9R0!#;1'9O2Q1=!xj-G!y07!sa-!|{+!#5H+!#;h-!#:m<Q1R!sU%!tA$Y!|G6!#7p-Q!#7C2!#6{1Q!#6v-6O!#6v4tO2Q1wQ!wq3!wkOS2W!wn3O4i252a!sO%5!vg&1!uL+5Q15Q!w@1!u%,f0!w0_5!w0Q5!w0y7!w0y!{u5XQ2XO4f0g00ZgS2Y!vq0;Q1<!s-,g00mCS2Z!s3$O5Q10!uO'!sV'!s-'GQ1GQ2W!s%$!sx1FQ1Fg00\@Q1E!sk%!sh,!|w'[!t$$H!s>'H!t$/J!x-D6!x-Q6!x-y8!x-qS2\Q2\!vk$H!v3,IQ1Ig00][O5S2]!sA$!sD&!vi'^Q2U!s5$Q1H!|><!v`39!v`1S2_!vcC9!vc&S2`!vf7S2a!vi^;!vi4S2b!vlZ!ul22_Q17f2Q1P!#>>$!tm'2a!tm'!t|%!#HG5Q1_f4!t`%!#GR42c!ucR2b!wH'mQ1nQ1oQ1qQ1rf4!#Et,!#Eg+!upGS2d!us3!sA$125!x^38!x^1Q17f1!v1+!#6hC!y'<:O!|h?!v}F5!v}:!y_[<O!#JT8!w;35!w;\!w83S2eQ2eO4f0!#6'<2a!s%$c!s%$`!w7F!|n7fQ2f!t5$!#6m/g00_2S2gQ1XO1S2hQ2hg00`ES2i!s9$O5g00j6!t90ZQ1Zg00kN!s<$ZO2O5S2ji261bn01126!tC'pB212!sb%2Q!#7Z%!#8\8^!xP<6!xP2S2kQ2k!#9&12gQ1]O1S2lQ2lQ2i!s4$!#90'!tH@!t6'8!#H[$mQ2mQ1dQ1d!#:52!sI$!s,'2iQ11Q!#T3$0dRg00em!#Z$%gFS2n!#XF$gfS2of9O1Q!s8$Q2oQ1rf9!#Jy%p!sU$iVQ1HO1O3O3!#L:-!u3Ia!s%$cQ1c!t|3`Q1`g00khO5S2q!sr,!#=T4b!s--2Z!s-$O5i271H!tZ$7i282a7!s2$!#G}$5O:!s@'92a6!s2$9!s@3:2a5!s2$:!s@3;2a!#3k$;!s@'!uW>gQ1gQ2dQ2dg00aZQ1fO1!v71!#>B8k!~EA=O!~EI6!~ETS2rQ2r!#<t2jQ1jg01TmS2sQ1i!xM%H!y%$!#<mI!u3-@!u34S2t!u662p!u/I!#9^2!sr5p!#Sq%!syL!#9=+!u--?!w;Ep!#VK%Q1rf8!wB<!#5UC!t_5S2uQ2u!#5U4Q1uQ1v!s-,g01VDS2v!s3$!#F>%!yx9zQ1zQ2O!s%$!x[1yQ1yQ2sQ1xO1O5S2w!xYF2N!wL0L!#?Z%!#[7%}Q!#Rc2!w#,L!#<z%!sQ&!v:D!sr5S2xQ2x!v::|!s--2v!s-$!#IM>20!s%$L!s%$!ss1~Q1~g01W]!v7&!}}G!w'%K!s%$!veHJ!ve/!#]dHQ!#]_$2:O2Q1KQ!#]>0:!#]>%!#]%J!#Bk$S2y!#]+OQ!#]#+Q!#\z5!#?S$S2z!#\z1!#YfBS2{O4S2|Q2|!#Cl9!v@-!#CKF!vaCy!va7y!vaO2z!vWo!#7e$S2}!vWRO4S2~Q2~!#C0130Q30!#C0'1!vI'!#r3,!v;$4Q2{!s%$!#[i&2TQ!#[X+!#82?!vf&}O2S31!vi5}!zLR7!#dO1S32!vse!#7>$S33!vs<S34!vv3!u^23!#P_'SO1!uX&2!uXF1SQ!u96S35Q!tA5!#9z-!vv&zO!#hp0!#[s&!tR+1O1!sL$O!#LFG!ts;!t&$3!t&&!wY/33!#gJ'36!{Gg!#Dy%37!{GLS38Q38!#8;826!s--2v!s-$!#8;>35!s%$4Q34Q1S!#3IE!v$-7!~F>S39Q39!tr62gQ36O1S3:Q3:Q2i!s4$O5Q2j!#K>%1!sg%!#K>L!w&F:!#?n&!x%+;O2S3<O2S3=Q3=Q2H!s%$!tx03<Q3<g01Y!t%&3;O2!#IIG2<!s%$G!s%$!us32;O1S3>Q3>Q2i!s4$!szI?!s%$F!s%$!sz1=Q2>!s-,g01ZN!s0$!#=5HJQ1JQ2E!s%$]!#=5FD!#OG3!#o?32Q!#nv,Q2AQ!#nl72CO4!~?,!#OCA!t241!t2CS3?O1S3@O2S3AQ3AQ2C!s%$!xR1@Q3@Q2ZQ3?!vO12q!tg$7i2<3a1!#Lu$<!tz%O:f2f0O6!sG'=3a1!u=%=!sG'!sA'>3a13!s3$>!sA3?3a1!zL%?!sA3@3a1!#:d$@!sA3A3a1!#o#$A!sA'!|E01!|E%!to1B2a!#OB$B!sZ'S3BQ3B!s`-1!s`9C2a!#P>$C!tW1!s+$8!tPK!s+$9!sTP:!t>6;!sh6!u-:D2a!w=%D!sn1i2E2a!v^%E!t^Ki2F2a!wp%F!sZ'!{z1g01\0S3C!#Bf&!s0+O4eo").
Qed.

  Lemma psim_dispatch_h : psim eq (dispatch_h iv flush) (dispatch_h iv flush).
  Proof.
    pose proof psim_HCRC. pose proof psim_COMMENT. pose proof psim_NAME. pose proof psim_EXTRA. pose proof psim_EXLEN.
    pose proof psim_OS. pose proof psim_TIME. pose proof psim_FLAGS. pose proof psim_HEAD.
    unfold dispatch_h. psim_t.
  Qed.
End HPad.

(**                        , zlib 1.4 (as rt14's InflatePad.PRes / inf_loop_pad_gen): the loop with the header,
    related to the unpadded one: the same stop, the same header, and the work record padded, except on the
    need-dictionary return, where the padded record's total_in may differ *)
Definition HPRes (b1 b2 : istop * hw) : Prop :=
  fst b1 = fst b2 /\ snd (snd b1) = snd (snd b2) /\
  (fst (snd b1) = wpad (fst (snd b2))
   \/ (fst b2 = SRet Z_NEED_DICT /\ fst (snd b1) = wpad (tin_set (fst (snd b2)) (ic_total_in (w_c (fst (snd b1))))))).

Definition hpstep (iv : ivariant) (flush : Z) (x : hw) : hw + (istop * hw) :=
  match dispatch_h iv flush x with
  | HRun _ x' => inl x'
  | HLeave x' => inr (SLeave, x')
  | HRet rc x' => inr (SRet rc, x')
  end.

Lemma hpstep_eq : forall iv flush x, hpstep iv flush x =
  match dispatch_h iv flush x with
  | HRun _ x' => inl x'
  | HLeave x' => inr (SLeave, x')
  | HRet rc x' => inr (SRet rc, x')
  end.
Proof. reflexivity. Qed.

Lemma inf_loop_h_hpstep : forall iv flush x,
  inf_loop_h iv flush x =
  match iterK_nat (Z.to_nat (64 * (ic_avail_in (w_c (fst x)) + ic_avail_out (w_c (fst x)) + 64))) (hpstep iv flush) x with
  | inl x' => (SLeave, x')
  | inr b => b
  end.
Proof. intros iv flush x. unfold inf_loop_h, hpstep. rewrite iterZ_nat. reflexivity. Qed.

Lemma iterK_hpad : forall iv flush n a g,
  match iterK_nat n (hpstep iv flush) (wpad a, g), iterK_nat n (hpstep iv flush) (a, g) with
  | inl x1, inl x2 => x1 = (wpad (fst x2), snd x2)
  | inr b1, inr b2 => HPRes b1 b2
  | _, _ => False
  end.
Proof.
  intros iv flush n. induction n as [|n IH]; intros a g; cbn [iterK_nat]; [reflexivity|].
  rewrite (hpstep_eq iv flush (wpad a, g)), (hpstep_eq iv flush (a, g)).
  pose proof (psim_dispatch_h iv flush a g) as D.
  destruct (dispatch_h iv flush (wpad a, g)) as [u1 x1|x1|rc1 x1];
    destruct (dispatch_h iv flush (a, g)) as [u2 [a2 b2]|[a2 b2]|rc2 [a2 b2]];
    cbn [hres_P fst snd] in D; try contradiction.
  - destruct D as [_ ->]. apply IH.
  - subst x1. unfold HPRes. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity| left; reflexivity].
  - destruct x1 as [x1a x1b]. destruct D as [-> D]. unfold HPRes. cbn [fst snd] in D |- *. split; [reflexivity|].
    destruct D as [E|[ND E]]; injection E as E1 E2; subst x1b.
    + split; [reflexivity| left; exact E1].
    + split; [reflexivity| right; split; [rewrite ND; reflexivity| exact E1]].
Qed.

Theorem inf_loop_h_pad_gen : forall (iv : ivariant) (flush : Z) (w : iw) (g : gz_header),
  HPRes (inf_loop_h iv flush (wpad w, g)) (inf_loop_h iv flush (w, g)).
Proof.
  intros iv flush w g. rewrite !inf_loop_h_hpstep. cbn [fst].
  change (ic_avail_in (w_c (wpad w))) with (ic_avail_in (w_c w)). change (ic_avail_out (w_c (wpad w))) with (ic_avail_out (w_c w)).
  pose proof (iterK_hpad iv flush (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w g) as K.
  destruct (iterK_nat _ (hpstep iv flush) (wpad w, g)) as [a1|b1];
    destruct (iterK_nat _ (hpstep iv flush) (w, g)) as [a2|b2]; try contradiction.
  - subst a1. unfold HPRes. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity| left; reflexivity].
  - exact K.
Qed.

(** the loop with the header: the padded run is the unpadded one, its work record padded, its header the same;
    at 1.4 under "the stop is not the need-dictionary return" (the 1.3.1 equation held unconditionally) *)
Theorem inf_loop_h_pad : forall (iv : ivariant) (flush : Z) (w : iw) (g : gz_header),
  fst (inf_loop_h iv flush (w, g)) <> SRet Z_NEED_DICT ->
  inf_loop_h iv flush (wpad w, g)
  = (fst (inf_loop_h iv flush (w, g)), (wpad (fst (snd (inf_loop_h iv flush (w, g)))), snd (snd (inf_loop_h iv flush (w, g))))).
Proof.
  intros iv flush w g H. destruct (inf_loop_h_pad_gen iv flush w g) as (F & Hh & [E|[ND _]]); [|contradiction].
  destruct (inf_loop_h iv flush (wpad w, g)) as [x [y z]]. cbn [fst snd] in F, Hh, E. subst x y z. reflexivity.
Qed.

(** the form the hp <> 0 call theorems use: the head put back on the padded entry (statement unchanged at 1.4: the
    stop and the header are equal on every outcome) *)
Corollary inf_loop_h_pad_hd : forall (iv : ivariant) (flush : Z) (w : iw) (h : Z) (g : gz_header),
  snd (snd (inf_loop_h iv flush (InflatePHead.whd (wpad w) h, g))) = snd (snd (inf_loop_h iv flush (InflatePHead.whd w h, g)))
  /\ fst (inf_loop_h iv flush (InflatePHead.whd (wpad w) h, g)) = fst (inf_loop_h iv flush (InflatePHead.whd w h, g)).
Proof.
  intros iv flush w h g.
  change (InflatePHead.whd (wpad w) h) with (wpad (InflatePHead.whd w h)).
  destruct (inf_loop_h_pad_gen iv flush (InflatePHead.whd w h) g) as (F & Hh & _). split; [exact Hh| exact F].
Qed.
