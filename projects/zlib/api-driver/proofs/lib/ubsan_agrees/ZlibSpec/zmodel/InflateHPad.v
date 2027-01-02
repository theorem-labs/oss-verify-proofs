(*                       (E13 (c), the hp <> 0 lift's spec-side fact): InflateHead's loop with the header commutes with
   the input padding of InflateInvC.wpad, the header record included. The J6U call theorems at hp <> 0 run the machine on
   the padded call, so the header record they carry is the padded run's; this says it is the unpadded run's (inflate_hm's).
          's InflatePad.sim2 lifted to the header monad: the values related, the iw part padded, the header equal.
   NAME / COMMENT read the input through scan_store and EXTRA through arr_slice, both at next + 4 on the padded side. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  InflateInvC GzHeader InflateHead InflatePad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePHead.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateHPad () := KReplay.lz_vm "#$PWC;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel;InflateHPad4HPad9psim_NAMEC:!t,rpsimI47Corelib4Init9Datatypes4unit00!sF25Logic2eq00!t]pead9har!u_y!va%bindI!t$f<!t$&State=i!s3%_state!v3u3hgs!szs5h!v%$!xg<bool!u@vAMHC!tB<negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4landC!xFs8is_flagsK!u%+7Numbers7BinNums1Z02!sD=8positive!sKI3!t6@1!zvt5iregs!znxrI!uA?0!xT=ltb!x6t7ir_have!t#t9is_length!wbg8GzHeader9gz_h!s0$!wbxh!y_t2iw!txxw!xyvs!vy$!#5O;6option!#;:3!#4U,list!uei!x`/h_extra!s}g6ZIface6wrap32!|z=sub!u<p=!u<+_len!t%{max!z%s8head_upd!u&uset!u-%K!z0C1!tKp7buf!uHk!yf&9arr_slic!#6Gt8ic_input!t$t3w_c!#9Gwnext!|i=add!zcs4hretK!#Hx@1!tCoArms7hcrc_on!uCs5hlift!t|s9cr!y^n!#:'0ur!y]t:irset!y`%!t&z!#A,j!v&2s!t~t;iset!#B'%K!#K\@2!sFB!{kt8set_mod!#5Nt4!#RHsead6hle!xesPad8psim_hgsC!#Ud68eq_ind_!|4h:!tE&Pad4padr!uAs;!uA&r_id!vE{h!t#oInvC4wpa!t||w!t|s8arr_pad4!u$s=!u$%!#C7m!v-5!#<W4!#^1+1!{Gr>!#B4'!vMx!#^5$!#<[j!u--=!#<Z'_sim!#5ps2u!#3Pr6sim_urK!#O>@1I4!#CZ%9micromega:ZM!s1';!#Co$!t\$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula04!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr!vT8!sI22!sIE!tbE3Op201!up<8B!u&&C!x}@CZ!sT$Checker_sound!sXA=!sX0C!xU<4find!#<X;transK!}&s!#aF%1C5!#`J'!#`B%6IntDef!#LG%!sE>sub!u'87f_equal!#3-s6ir_!#PFv7ir_lef!t#yhold!t#xbit!#Hit5ir_in!x$xo!x$v6ir_re!s~u2!#Ldh!#:03!s|s<sim_!#Kxn!#?5-:!#?5$e!#Peu:harm_EXTRA!|&vs_wrap!z'uTYPEDO!v&oArms8NEEDBITS!t#s4HOLD!#w$<andb!#tXF1!vgt8is_w!#4mw:iset!t&~t_check!t&t;icrc32_ini!#^gs4CRC2!zstINIT!zsk!#9x0FLAG!s}h!#j>'<!#kc&done!#|f?3!wCt!vB$!}:;3or!$$v<6modulo!t`g!#s'-64!sxn5shl!#s|=6shiftr!vss6go_ba!#oUnJMSG_incorrect!#}#%!~Jm!t4&:Z_DEFLATED!s|nNMSG_unknown_compression_method!~XtDROP!~Xyiv_16!v8nG!xD%valid_window_size!v1s3aux!v+t9iset_d!#{Hi!#:h5fla!$8ypArms?set_adl!|Lo!u20=i!t+$!#;rm!#Cj0DICTID!s~t4TYP!#lkg!#Is2!#Dkn!t&-8sim_HOL!v$u:!#@y%!#fOi!#E/3!z5$!#a/A2!#3km5wrap8!xIw!#BAn!xI3!s~v:sim_!#=0l!v+3!#9mn!t&-7sim_!#7fi!s}-C!#TG&!#5bq!#SK-!$Ln$HEAD".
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
  Proof. ltac2:(KReplay.run1z (kr_t_InflateHPad ()) [] "#%awp%1p%2p%3p%4p'2g0000g001OS10g002dS11g003DS12Q11O!s3$^S13Q13O4g0058S14g006RS15Q11Q12Q15O!s-%!sV%83Q15Q15f0i201spB0120O2S16Q16Q15g009GS17g00:]S18!sl$8g00;=S19Q18!sl$<QS1:g00<oS1;g00=LS1<g00=jS1=f0!sJ$?DS1>g00?bS1?Q!s%=g00@GS1@O1O1S1AO1!s$3S1BO2g00@lS1CO2O1Q!tm$AJS1D!tj%BcQ1DQ1Df0i211r!uK$1O2S1E!s>$7!u;%!s%$9!v#$Q1:Q1;!sc%D7S1Fg00DUS1Gg00E2S1H!u:&FKS1If1O1O2Q!s;%Q!s6%n010!s#$20000Q!tf/GfS1JQ!wp$I?S1KQ1J!s?%JSS1L!s?%KiS1MQ1L!tj'1!tj4g00M=S1Nf3O1!t,&g00NVS1Og00O8S1PQ1FO1!s\'g00OXS1Qf!sh$!ss-Gg00PoS1Rg00RAS1Sg00R^S1Tf!u$$If4O1!t+&T9S1Uf2O1!w5$UTS1VQ1Jg00VmS1Wf0g00XHS1XQ!tJ&g00XjS1Yf1Q1RQ1SQ1T!t}%If5!s{%S1Zg00Z?S1[Q!w'$[TS1\g00\nS1]!t9$1S1^g00^CS1_f4!u3&FQ1GQ1U!st%Rg00_\S1`Q1Z!sD-H!sT%!t:&!s61!we1S1aO!uL$!tr$!s|&ZO2Q1a!sO1O4O3O2O2i221h!y\$!v7%`9S1b!x$%aNS1cO2S1d!sa-100Q1di231xi241ln101123000211124!sE$!sV31!xk7g00anS1ef4!s2$cFS1f!tG%d\S1g!uu03!x--!s61!uL2!sF$d!zq3!tN,g00f6S1hQ1Dg00gJS1ig00hfS1jf0!xI'!{d&!tN-5!t>%6!tN'!s6,!wE3k!wE'`Q1_!sn%kO2O2!}_&!tR&jBS1l!#41$kVS1m!tJ,I!tJ46!t:%7!tJ'!s6,!ur2!tG$!#5<%1pB!s:$4!s-3i251w!sK$5!s;$122O4!wy<5!tX$6!s/'!#5k$!#3X&!ty&!~n&b!#3i$m3S1nO2S1o!s9,SS1pO2S1q!vK3!#4m$0S1s!to'S1t!te&1O4Q!sX0!te$!#50-f0!ym-l!tr$!vg$C!u|'S1uO1S1v!z?1!y{&n3S1wg00oLS1xO1O2S1y!sF$3!vQ1S1zO4S1{g010bS1|!tI$i262okn01126!uE,}!tE$6S1~O4S20!tS&21Q21g0129!#:,&!#:$'22!s9%!#:[$f1f0O3S23g013RS24!s:$!sE$!wW%!#:x$Q2!un%8!|]-!w\-<Q1=!#5F$BO2!#7T+Q1D!sS$!#8uC!z7,!#8Q%3!#8a13!#8a<Q1J!t#$!#8W%Q1L!s5$!#8M@Q1N!|^%!sl&OQ!#8>1Q!#896!#7,+!#8&%!}R$O1Q!#7}&Q1V!tT$Wf0Q!#7n+Q!#7i77!#7i%25Q1[!uw$^Q!#7I;Q1`Q25!vH04O!}Y1!s6,!{X226!#7D325O2Q26!#7D8!#7?&!}W6d!#6x\Q1e!#3L$f!s>$!#6i76!#6i16!#6iSQ1h!z&$iQ!#6ZG8!#6Z18!v[57!#6Z3!s9$!#6Z-!~g0!#6PA9!#6P19!#6PX!#6KE!#5&'S28!#5,7~O4O4i272a1!sO$7Q14!~@'2!~=&!~\&!~P:!sA$!~P,S29!~S`2!~S22!~Sv!|4$!~Sa5!~S^!#37%S2:!~SK:!~S76!~S2!#>R42;!~S5:O2Q2;!~S~!~S8!|i$!~S>5!~S25!~S~!~S$7!~S2!#605<!~S5<!~S^8!~S28!~S~!~S&!~P6S2=Q2=Q1~Q1~Q29!}L'!#@o$!~O'!~G+!#@w%!~&[4!~&24!~&v!vl$!~&a7!~&^8!~&'>!~&K>!~&78!~&2!#9z5?!~&5>O2Q2?!~&~!~&87O!~&A7!~&27!~&~!~&$9!~&2!#<=3S2@!~&5@!~&^:!~&2:!t@5A!~,~!~,/BQ2BO4f0Q14!}_'D!s%$2Q1Df1g0140S2Cf0O1O3i282r!tb%8i292r!#>3$9S2D!~\,EQ1EQ28Q28g015!ss%DQ2Df1f0O2Q2!t6$2C!|g%D!#3B2!~~O6!~~26!~~v!tc$!#@$%E!#3%[9!#3%1S2F!#3+N:!#3+&G!#3+JG!#3+6:!#3+1!z56H!#3+4GO2S2IQ2H!#3/~!#3/69O!#3/@9!#3/19!#3/~Q1If;!#3/1;!v^5J!#3/4J!#3/]<!#3/1<!#>3~!}3J!{9&!}3+!s6,!}3k!|wK!|SA!|;26O!|;>!#6m&Q2IQ2A!xC3K!{R~!{R72@!zxl7O!zx1!s6,!u[3L!zx5L!zxW8O!zx1!s6,!t@3M!z{GS2N!z~3S2O!{%;!sI&9Q14!w&'!#Q4&!#Es0!{A9!s<$!#Jl,!s6,!{A8S2P!#9Q^!wR$!so&Q!#9Q[!#Dp%!#9Q,R!#9QN!#:8%S2S!|<-!xq$5O1Q1>Q1AO1S2TO2!|L;SQ!#AU+!#9++SO2S2UQ2@!xd3V!|[~!|[&!xV$!|[+?!|[`!~x+!{~-A!{~K!|c'!{ICW!#7IG!#5O,!z6W!yzK!yVA!y>0!y;%!xAm!v#HS2XQ1tQ1t!u}$!#Q6'!#\W3!#k/+!}VZ9O!}V,Y!}V\:!}V4Z!}VO;!}V'[!}V37O1Q!}N?[!z=+!}N/[O2Q2L!}K3\!}K~!}K&:O!}K/A!}KaM!}K5M!#:KV!xQ$If=!#8?&!s6,!v@3]!~$I^!~$Q!z_X!zKK!z#A!yg0!yd&!xul!u~H!#Q,'!uu%2Q1JO!}|-K!#D_~!#D_C`!#Db&!|q$!#D1l!#@]4Q2Og016`!tf$J!u~%!#vP$Q24!s2$!s=$!#590!#4uM;O!#4u+_!#4u[<O!#]{\=!#4r&`!w#39!#4rA`Q!}/'!#4r-`O2Q2]!}X1!#4o~!#4o$<O!#4o-MO!#Hqj:!vC%>!#42&!s6,!#422a!#5L4a!#5LV!y$$If!#AO%!s6/!t@3b!#5LHc!{:,!}eH!zE;3O!zE<!#WY%!zE&S2dQ1U!#gG&!zHF!#T`%!zH+e!#5S/9!v?0U!sT%!z@%e!z@35O1Q2e!z@~!vl/!s0&!#vT$!vt%L!s%$2Q1Lf1g0189S2ff!#`+%:2w!tM%:i2;2w!#`+$;S2g!#3?+M!#39F!zA$!#39%h!wr:2!wr42[!}X&O2S2i!#6h?d!~g38!~g&S2j!wP04!wP,d!#>5,S!sB'2dO2Q2M!zv3k!~m~!~m&!|C$!~m+L!~m`!yy,!~8,]!#K'Ka!}[Il!ym'!}M<!xYJ!xJN!xG&!wUl!u;,g019N!{t&2g!#h&,LQ2f!#:n$L!#;{5!{Y<=O!{Y,m!u~:5O!#4M;!#`-%>!#3f&nQ1U!#^a$S2o!#4PG!#Z8%?!sh'p!|13;!#;r6!s\$!|-%pQ!#7U&!|-&7O1Q2pO2Q2b!|-3q!|-~!|-&>O!|-/aO!#;uj<!vF%!#^a%!s6/!u[3r!|c5r!#;uV!y1$If!#Ky%!s6/!t@3s!}@I!#eB,!|g1!z7J!yhA!yP,\Q1]f4O!sk$!yV&!xgkS2uQ2!#_W+;!#_W&1!#_W/1O!|{9!wz$!|{&v!uj:4O!#9V3e!#<n%O2S2w!uy@n!uy%g01:gS2x!v%&3O1O1S2yO1!y&&:!#9l'z!|d0!~+$!|d%n!#6^'!|d&6O1Q2nO2Q2!$Jw1S2{!|dl!xZ-!v>J!v/IQ2y!un+!t|kS2|!~e>!|;$!~e+]!#;m`b!~05b!#;mKr!}SI}Q2}Q24!v^,!|Z-!$WQ$2~!#:w-!sO,!#\s9!~5lf2!wv?0!wv40!#<3:u!}l&4!yt$!#_$C!u286O!}U4p!#9k%!#HaI!#m/%@!#;7%30!w105!#4e&<O!#74-U!s]%!}R$30!xC+!}R&8O1Q30O2Q2r!v81!{Qk31Q31!#W^$!x,&!v;+!s30!vn3!va4f0!v\230!u7&O2S3!v_I!#]C%A!v_'3!v_06!v_'=!v_29!v_,3Q!#:Q&!v_&9O1Q33O2Q2s!v_gS34Q34!vN%!u9&32!z0F!us;3!us,!#Qj%C!us'5!us08!us'?!us2;!us,!$L80?!sv-!s61!#8413!$L80;O1Q35O2Q3!$L8RS37Q37O4f0g01<@!ui:2!ui,!#Uo%B!ui'8!ui07!ui'>!ui2:!ui,8!ui0>!sv-!s61!ui39!ui0:O1Q38O2Q39!uiAg01=^S3:!xW0cQ1cg01?7S3;!s?$cO2O5S3<i2<1bn0112<01!vA%pB212<!#4Z$f0O1Q3<i2=1o!z$%=01!z$+!sP$=Q3<!sg7!#;B&xQ2~O1Q2jQ2kO4g01?QQ!#7s/3O6!#@T-!$W>%3=!#@lHe!yK%!#;3'b!#;37S3>Q3>!#;9Ks!#;94s!#;9J!w~'!#;98S3?Q3?!u,+!}KD!uN+s!uN:@Q3@!{5&@oS3A!sq0gQ2rO1S3BQ3Bg01BI!s6$O5!wy10!wy,!uP$!wA@!vT=!}Z,!vT+!s9$!vT&S3CO1S3DQ3D!v]?!|:/@!|&%D!|:'!s6,!u|3E!w:7S3FQ3FQ!v20g01CfQ!tY%GQ3Gg01E:Q3CQ3C!$<2-!uX%Q!$<1$!u]+!s6&O1Q!t?'!ub%!s>22Q2C!vA:E!vA5!sX$O1O3f0!up$!s%:3;Q1Ff0O2!to$Ff0f0O3!s<&2!s<+2f2!s<'Q1`f4!#H7$3H!sG'Q3HQ3H!s_+6!s_+6f6!s<+8!s<+8f8!s<+:!s<+:f:!s<+<!s<+<f<!tI,RQ1Sf!$Fs0X!x'%\!x;'!s6,!#4~12O1S3I!u$,IQ3IO3!u}%g01FPg01G0S3JO1Q1PQ3J!xD$G\!sE%H:!v0&f1g01HX!#>e$4g01I6!s2$g01ITg01J8S3K!s8'Jc!{V%g01KBS3Lg01Kb!sw%LMS3M!tW$M!s7%M0S3N!t]$@O2S3Og01MSQ1F!w2&PO3Q!sF&?Q1@O1O2S3QO3g01N6Q!sq-Q3OQ3QO3Q3PO3O4Q1cO7g01N]Q!tf&Q3LO2g01O?f0f2!vy$8Q1pO2S3R!v;$8g01P1f0!xo%pO3dg01P]!tJ$Cf1O3O4i2>4__ff!~?$>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x!#cJ$Ai2B4__x!|e%B!zJ'!w\$1`Q1`f0!uj$f!{8'`f0!s2$2TO2O3pB112A!s+$B!#BX%!xz'Z!xj%^!xz'!s6,!~73SfAO2i2C7__arith!tu$C!tS0@!#Z?2HfY!sv%!#Lg%!s6/!t-3T!u1+@Q!s3$!u2%!t/0A!xH&UQ3S!sU+A!s3%!sU1!{]$A!tY0[!tI%_!tY'!s6,!{]7VQ3V!su'fAfAO3S3WQ!s%+!{x&UQ3UO3!s:%g01Q<S3XQ1Dg01QZS3Yg01S3S3ZQ3ZfJ!v;5c!tP%g!t`'!s6,!v;3[O2S3\Q1Rg01SRS3]fIQ3[!tx%^fHfGfFfEQ3ZfD!v@&_fCfBO9Q3YQ!tM'3[!vD&S3`Q!s\/!sR&S3aQ3ag01T1S3b!tt$Di2D6ir_ret!yT$!#7=$FQ1D!s5%f0fCO1i2E1f!zX$E!t>$\!t+3O8S3c!sA$`!sA7dQ3X!s|/Q3cQ3d!s%$b!{Q'!sA&i2F6ir_ou!t^%FS3e!s`1ef0fDO1!t\=O7S3f!tZ7O7S3gQ3XQ3eQ3fQ3g!s%$!tO$3ei2G5ir_in!t6$GS3h!sM$hf0Q3ZfE!z;%!tD;O6S3i!tA4O6S3j!t>$hQ3iQ3j!s%$!t>%hi2H7ir_bits!t@$HS3k!sO$kf0fF!t8:O5S3l!t62O5S3m!t4$kQ3lQ3m!s%$!t4%ki2I7ir_hold!t4$IS3n!sO$nf0fG!t48O4S3o!t20O4S3p!t0$nQ3oQ3p!s%$!t0%ni2J7ir_lef!ww%JS3q!sO$qf0fH!t06O3S3r!t--O3S3s!t+$qQ3rQ3s!s%$!t+%qi2K6ir_p!x|&KS3t!sN$tf0fI!t'4O2S3u!t%+O2S3v!t#$tQ3uQ3v!s%$!t#%ti2L!v7$ave!t$$LS3w!sO$w!#?-$3]fJ!~$0d!}p%h!~$'!s6,!~$3xO2O1!tj1O1S3y!tg%O1S3z!td$wQ3y!s%$z!td'wi2M7ir_nex!uf%MS3{!sO${!zE$Q3ZfK!#3k$!t4%!t2-YQ3;Q3{Q3YO2O6!sx+!v:'`f8O6O6!s@,t!tF$^!s%$;!s8$^O2!sI1qQ3vfHfH!#?e%H!sF3nQ3sfGfG!sF&G!sF3kQ3pfFf!#B-&F!sF3hQ3mfEfE!sF&E!sF3e!|>$_!s%$!tq%_!sI2!~w0gfCfC!sr&C!sO3DQ3dfBfB!sF&B!sF%i2N2H8!vd$Ni2O2H7!s2$Oi2P2H6!s2$Pi2Q2H5!s2$Qi2R2H!#\I$Ri2S2H3!s2$Si2T2H!#=Q$Ti2U2H!w`%Ui2V2H!$~S$Vf0O1pB2!s0v!#Gm%3Y!#GH%3Y!s+'!s5&f8f7f6f5f4f3f2f1f0O9S3|O1S3}!#:R%HQ!s6%~g01TNS40!s6%41g01UfS42!s6&3g01W?S44!s6&5g01XXS46!s6&7g01Z1S48!s6&9g01[HS4:!s6&;g01\`S4<!s6&=O9S4>O1Q1HQ!s-$40!s-&2!s-&4!s-&6!s-%1`Q49!u'%4:!sA&<!s-$O9S4?O1S4@!}o0Q!}_%U!}o'!s6,!}o24A!v#&YQ4@!#KN+4?O1Q4AO2!tk&?!tk&?!tk&?!tk&!s-$8!s-&:!s-&<!s-$O9S4B!se&B!se&B!se&B!se&B!se&B!se&B!se&BO1!#={$!xA1Q1`Q3}!tf$S4C!u,&3}!u,&3~!u$&S4DQ41Q43Q45Q47Q49Q4;Q!w<%E!t`&E!t`&E!t`&E!t`&E!t`&E!t`&E!t`&E!uG%F!#mq%!vB$F!sr&F!sr&F!sr&F!sr&F!sr&FO1S4G!su$F!su&F!su%H!xr&H!sp&H!sp&H!sp&H!sp&H!xr&G!xr,H!sp&HO1O9O3e!{v&!#Pe&!z$&I!xA-IO!xA'!#E:%_!s:-!#Pa+Q3|Q4DO2Q4C!#PE$ei2W3rq9!~0$Wi2X3rq!#3E$Xi2Y3rq!#3F$Yi2Z3rq!#3G$Zi2[3rq!#3H$[i2\3rq!#3I$\i2]3rq!#3J$]i2^3rq!#3K$^i2_3rq!#3L$_!}u7i2`1in0112`01019112M12L12K12J12I12H12G12F12D!sl$1O3O5!#Vs+!#TW2^8S4J!#U|DB!|K%F!|['!s6,!#H04!#Uy&S4KO1S4LQ4Lg01_LS4MQ4KO1O!v1%Vi2a2a!s2%a!s+$7O:!s@'b2a!vJ%b!s@3c2a!vW%c!s@'!$%CE!#srq1\Q1]Q2f!#vv$O1Q2z!#s|lQ2}!#|4-2|!s7$O4ef2f0O!yr%V!s+$!v2%;O:!s@/i2d2a!#9q$d!v@+!#at:!#\y-!#g\$!%MI,8O1Q!%M/%sQ1sQ!%:9'2!$B^$!%:$,!$ne,r!vn'!s4$!#{^$I!$07$!$c|%oQ!%>52!$7s+!sV'1!sV-!$|7C!sw5S4NQ4NO4f0Q3:!s_0nQ1n!#U<&nO2O5!sG3pQ1pQ3RO5S4O!vS&0!#`N-!wL4c!z`1!w@2!$q{U!$ra%O1S4PQ!$_['!s2+!u`1!$gr]!$XDuQ2C!#u6&!#kn,!$^Q/!u_2!sT$S4QQ!$nu'!s2+!xA3R!#7^%2UQ4R!yW3!$1k~!$^x3!u:24!u:%SQ!%#V'!s2+!tu21O!$2IgQ2C!#u\$S4TQ!$tm'!s2+!vW3UO!#d?2!s9$!#k0G!tD27!tD%VQ!$jY'!s2+!#8W<O!$#y9!$CT+!w~&!$q5C2X!$iC%!#5c4!#<}$9O:Q!}n+!#5C18!}@+!$PS,8f!uZ%!#990}!xl-f2Q1{Q!%I\%!%IV0!#4f+!sh7}O4f1!#lT=v!s%$zQ1z!#=+0Q4JQ1uO1S4WQ4WQ4M!s4$!#=[-!sz=yQ!%Ky0!s20!#nw1wQ1x!s-,g01`b!s0$!t8-f<!#5?Jg01b>!t,-O2!wK1!wv4!s`+!#:[0e2a!yL%e!sF'!vx1g01cYS4XQ4XO4ei2f1H!xN$fo").
Qed.
  Lemma psim_EXLEN : psim eq harm_EXLEN harm_EXLEN.
  Proof. pose proof psim_EXTRA. unfold harm_EXLEN. psim_t. Qed.
  Lemma psim_OS : psim eq harm_OS harm_OS.
  Proof. pose proof psim_EXLEN. unfold harm_OS. psim_t. Qed.
  Lemma psim_TIME : psim eq harm_TIME harm_TIME.
  Proof. pose proof psim_OS. unfold harm_TIME. psim_t. Qed.
  Lemma psim_FLAGS : psim eq harm_FLAGS harm_FLAGS.
  Proof. pose proof psim_TIME. unfold harm_FLAGS. psim_t. Qed.
  Lemma psim_HEAD : psim eq (harm_HEAD iv) (harm_HEAD iv).
  Proof. ltac2:(KReplay.run1z (kr_t_InflateHPad ()) [] "#$2|p%1p%2p%3p'2g0058S10g006RS11g002dS12g003DS13Q11O1Q13Q12O1g0083Q11Q11f0i201spB0120O2S14Q14Q!sf$:]S15g00;=S16!s^'<oS17g01e4S18f0!s:$@lS19O2g00cFS1:Q!tD$n3S1;g01fMS1<O1O2S1=g009GS1>Q12!s%$!sQ%1geg00?DS1?g00?bS1@Q!s%'g00@GS1AO1O1S1BO1S1CO1S1DO1S1EO1S1FO2S1G!su$>g00D7S1H!t''Hg01i>S1IO2S1JQ1HQ15Q!uB+1jSS1Kg00<QS1LQ17g00=LS1MQ18f2O1Q1?!tS$!tK&NO2Q19O!s?$7f0Q1?g01k1S1OQ!s%0!u3+!s5+OQ1CO1!s$;S1PO2S1QO2Q!v8,!tu+!te$1kVS1R!tb%9O2S1Sg00jBS1T!wp$1m0S1U!ta$!tV-A!t,'VO1S1WO2!xR%S1XO1S1Yg00`9!wq%aNS1ZO2S1[n010!s#$20000!vs%!ta'!t:&nLS1\f0g01oh!sz,]O1S1^!sW1!xL%21ES1_f2O1O2!sF82ZS1`O2S1a!s<+Q1;g0243S1bO1!t3$000S1cO4!s1'd!s1'!s9,eO4!t'+g00UTg00Gfg025Jf0g026d!v2%2i211h!u/$1S1fO1S1g!tg'!yP/27BS1h!vr$!z1$iO1S1jO2S1k!y`328WS1lQ17Q!yS%4!yS&!t=$!wy$Q!yw&294S1mg029TS1ng00_\S1og02:fS1pf0Q1iO2S1qg02<7S1rf2!s8$O!zM'OQ1V!xD%s!zM+S1tO!vm,<WS1ug02=nS1v!}-%w!uR2Q!uM&!|]$xO1S1yO2S1z!uM1!u%%!vY$?TS1{!tR%!we%ug02@jS1|!t/%}!xD5BTQ!t%%~O2S20!w#1z!v_4CmS21p,2ivO1!sO$1!sO$4!s/$!ta-lg00DUS22Q1WQ1of1!vO%23O2Q1K!u%%Q1Rf0!|9'24O1S25Q22!s='23!vn$2!uB/EDS26!uB$27!}<824!{g%Q!|v%o!w^+!#67%1Q!|KA!v4&FgS28!u]$!|[$2H;S29f0Q1p!yF'Q1of3!uK&:!t/-2!|L3!}E%2IVf0!u`$!}@&2;O1S2<!tL8K2S2=g02LRS2>!ud%?!w_1!#5z$!s^0Q1;!v#$H!v{'M!#3o%@!s%1D!#5&/2@!z]+g02N1S2Ag02OIS2B!vE1!~u+a!}~&2CO4S2Di224hold!uM$2S2E!~G+2F!s1,G!s1,H!~p,!t001!v_&4S2IQ2I!sB-101S2Ji232b4!sK$3S2K!sw,LO4S2M!sr1S2N!sP'OO4S2P!sE1i242b8!sH$4!t]81!t]&2!t{;S2Q!x7'RQ2Rg0129!#=?&!#=:'2S!s9%Q13Q11f1f0O3S2Tg013RS2U!s:$!#=Y$1OS2V!v}$!#>7$Q2Q!#9R0!#;1'9O2Q1=!xj-G!y07!sa-!|{+!#5H+!#;h-!#:m<Q1R!sU%!tA$Y!|G6!#7p-Q!#7C2!#6{1Q!#6v-6O!#6v4tO2Q1wQ!wq3!wkOS2W!wn3O4i252a!sO%5!vg&1!uL+5Q15Q!w@1!u%,f0!w0_5!w0Q5!w0y7!w0y!{u5XQ2XO4f0g01@oS2Y!vq0;Q1<!s-,g01`bS2Z!s3$O5Q10!uO'!sV'!s-'GQ1GQ2W!s%$!sx1FQ1Fg02P_Q1E!sk%!sh,!|w'[!t$$H!s>'H!t$/J!x-D6!x-Q6!x-y8!x-qS2\Q2\!vk$H!v3,IQ1Ig02R;O5S2]!sA$!sD&!vi'^Q2U!s5$Q1H!|><!v`39!v`1S2_!vcC9!vc&S2`!vf7S2a!vi^;!vi4S2b!vlZ!ul22_Q17f2Q1P!#>>$!tm'2a!tm'!t|%!#HG5Q1_f4!t`%!#GR42c!ucR2b!wH'mQ1nQ1oQ1qQ1rf4!#Et,!#Eg+!upGS2d!us3!sA$125!x^38!x^1Q17f1!v1+!#6hC!y'<:O!|h?!v}F5!v}:!y_[<O!#JT8!w;35!w;\!w83S2eQ2eO4f0!#6'<2a!s%$c!s%$`!w7F!|n7fQ2f!t5$!#6m/g01^8S2gQ1XO1S2hQ2hg01_LS2i!s9$O5g01=^!t90ZQ1Zg01?7!s<$ZO2O5S2ji261bn01126!tC'pB2126!uK&!#7Z%!#8\8^!xP<6!xP2S2kQ2k!#9&12gQ1]O1S2lQ2lQ2i!s4$!#90'!tH@!t6'8!#H[$mQ2mQ1dQ1d!#:52!sI$!s,'2iQ11Q!#T3$2SSg02To!#Z$$2VIS2n!#Qt$ViS2of9O1Q!s8$Q2oQ1rf9!#Jy%p!wD$FPQ1HO1O3O3!#L:-!u3Ia!s%$cQ1c!t|3`Q1`g02X:O5S2q!sr,!#=T4b!s--2Z!s-$O5i271H!tZ$7i282a7!s2$!#G}$5O:!s@'92a6!s2$9!s@3:2a5!s2$:!s@3;2a!#3k$;!s@'!uW>gQ1gQ2dQ2dg01<@Q1fO1!v71!#>B8k!~EA=O!~EI6!~ETS2rQ2r!#<t2jQ1jg02YVS2sQ1i!xM%H!y%$!#<mI!u3-@!u34S2t!u662p!u/I!#9^2!sr5p!#Sq%!syL!#9=+!u--?!w;Ep!#VK%Q1rf8!wB<!#5UC!t_5S2uQ2u!#5U4Q1uQ1v!s-,g02ZnS2v!s3$!#F>%!yx9zQ1zQ2O!s%$!x[1yQ1yQ2sQ1xO1O5S2w!xYF2N!wL0L!#?Z%!#[7%}Q!#Rc2!w#,L!#<z%!sQ&!v:D!sr5S2xQ2x!v::|!s--2v!s-$!#IM>20!s%$L!s%$!ss1~Q1~g02\H!v7&!}}G!w'%K!s%$!veHJ!ve/!#]dHQ!#]_$2:O2Q1KQ!#]>0:!#]>%!#]%J!#Bk$S2y!#]+OQ!#]#+Q!#\z5!#?S$S2z!#\z1!#YfBS2{O4S2|Q2|!#Cl9!v@-!#CKF!vaCy!va7y!vaO2z!vWo!#7e$S2}!vWRO4S2~Q2~!#C0130Q30!#C0'1!vI'!#r3,!v;$4Q2{!s%$!#[i&2TQ!#[X+!#82?!vf&}O2S31!vi5}!zLR7!#dO1S32!vse!#7>$S33!vs<S34!vv3!u^23!#P_'SO1!uX&2!uXF1SQ!u96S35Q!tA5!#9z-!vv&zO!#hp0!#[s&!tR+1O1!sL$O!#LFG!ts;!t&$3!t&&!wY/33!#gJ'36!{Gg!#Dy%37!{GLS38Q38!#8;826!s--2v!s-$!#8;>35!s%$4Q34Q1S!#3IE!v$-7!~F>S39Q39!tr62gQ36O1S3:Q3:Q2i!s4$O5Q2j!#K>%1!sg%!#K>L!w&F:!#?n&!x%+;O2S3<O2S3=Q3=Q2H!s%$!tx03<Q3<g02]d!t%%3;O2!#IIG2<!s%$G!s%$!us32;O1S3>Q3>Q2i!s4$!szI?!s%$F!s%$!sz1=Q2>!s-,g02_;!s0$!#=5HJQ1JQ2E!s%$]!#=5FD!#OG3!#o?32Q!#nv,Q2AQ!#nl72CO4!~?,!#OCA!t241!t2CS3?O1S3@O2S3AQ3AQ2C!s%$!xR1@Q3@Q2ZQ3?!vO12q!tg$7i2<3a1!#Lu$<!tz%O:f2f0O6!sG'=3a1!u=%=!sG'!sA'>3a13!s3$>!sA3?3a1!zL%?!sA3@3a1!#:d$@!sA3A3a1!#o#$A!sA'!|E01!|E%!to1B2a!#OB$B!sZ'S3BQ3B!s`-1!s`9C2a!#P>$C!tW1!s+$8!tPK!s+$9!sTP:!t>6;!sh6!u-:D2a!w=%D!sn1i2E2a!v^%E!t^Ki2F2a!wp%F!sZ'!{z1g02`^S3C!#Bf&!s0+O4eo").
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
