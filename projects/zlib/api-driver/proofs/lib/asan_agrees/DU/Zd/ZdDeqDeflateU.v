(*         (E1b(2) S6.4,           ): DEQ_DEFLATE's bridge, part 1: what every path shares.
   - [wproj]: the fields no front step (checks, pending flush, headers) and no trailer writes (window, hash chains,
     match position, sizes), with a frame lemma for each step;
   - the front twin (f1, f2, the zlib header, then S6.1's hdr_g_rel) and the tail twin (core_tail: the trailer);
   - the bad-window path of DEQ_DEFLATE (S6.2's guard_no_blocks).
   Proof style as in ZdDeqEarlyU: conversions of big model terms on the goal (on_hyp), frames over abstract states.
   r16 rider (       ,           , DEQs' 8th conjunct ZdDeqU.deq_gze as in             's env28): the one bridge
   gze_deq_gze (DeflateDeqGz.GZE <-> deq_gze); F3R / FR carry GZE on their return cases (S6.1's hdr_g_rel gives it on
   the header pass, f1 / f2's early returns keep status and gzindex, the rest end off the header states);
   deqs_frame takes the result pair's GZE. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqSend DeflateDeqCore DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqU ZdDeqEarlyU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdDeqDeflateU () := KReplay.lz_vm "##sjI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!sF<6option!sH/7Numbers7BinNums1Z00C!uTe9!uT&Lz=flush_pending!t%f>Ref!t+&Hdr3<zlib_s3_spec!v8=bool!vv4!sF-negbC56Stdlib6ZArith6BinInt1Z3eqbC!xar:ds!v3'K!wT?1K!x\A1!tgs>set_last_!x$$!tk@3!sD=8positive!sK/!zN:!u:g6ZIface4Z_OK!t?D2I!|o72eq!{ch!tY&3arr!stV2DU2Zd=ZdDeq!w^&U5wproj!z|<3fst!z^tset_status!t%s8!t%%rm!t#s;ds_strstart!#4so;putShortMSB!#3+<add!sC=lor!sC<6shiftl!z9m:Z_DEFLATED!t`=su!#5's9ds_w_bits!#3=?2!#3=F2!{U=or!#7R=leb!vgm>Z_HUFFMAN_ONLY!zozategy!uH>t!wot8ds_level!wPG!#9Ys;PRESET_DICT!{{=modulo!x:m6wrap32!}<Br!w1tcs_adle!t#t7!yS%m!uG<4land!#8fscset!uGl!#6a+<!sy$32_ini!#:ktBUSY_STATE!t%V!#=$6:if_eq_r30dK!#?2:1!t:j6wp_psm!u0kwp_if!u0$!sxj7wp!#=eZ!su79!su$!#?_Y!sw78wp!#FJ$!svj=wp!#GG,!s{j;fst!w^^!{e37!s~&C!#Ph&zlib_head!}nh!#NC1H!t46_spec!v;j5wkeep!#S|e8GzH!tl$9gz!tv&!#Iig!#A<3gzhea!x7xgzip!x7m!#=-0set_gzindexC!w3n8gzh_hcrc!s{f!#9$&Gz;crc!#SI&!#UO<list!xQh!yQ/h_extra!wFs8put_byte!vFnLz:crc!#<Fl!xC1tex!s{uname!s{o;gzh_commen!uxvi!t{q6gzh_os!syo=!zo+_len!#3;sEXTRA!#B;o8wk_gzip0!svj6wp_put!stn!#4zX!#Bm:!#6ql!#5t+E!#8~5_g!#^673and!#;Lt;ds_bi_vali!#KKsC!#dk+_buf_size!t2s9ds!#E]%K!vS<!#IX\;!xs$EarlyU@pj!t8&!#Fvb!s|/7pb!v6[!ss5Hpj!w74!#Ij`!t+/J!t+9!v%l5pb_bi!wrl!{<'!uwmB!s|1atus".
Local Open Scope Z_scope.

Local Ltac on_hyp E tac := revert E; tac; intros E.

(* ===================================================================== *)
(** ** The window fields: frames *)
(* ===================================================================== *)

(** the fields no front step and no trailer writes *)
Definition wproj (s : deflate_state) :=
  (ds_window s, ds_prev s, ds_head s, ds_strstart s, ds_lookahead s, ds_block_start s, ds_high_water s,
   ds_matches s, ds_level s, ds_w_size s, ds_hash_size s, ds_insert s).

Lemma wp_put : forall s c, wproj (put_byte s c) = wproj s. Proof. intros [] c; reflexivity. Qed.
Lemma wp_status : forall s v, wproj (set_status s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_gzindex : forall s v, wproj (set_gzindex s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_last_flush : forall s v, wproj (set_last_flush s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_pending : forall s v, wproj (set_pending s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_pending_buf : forall s v, wproj (set_pending_buf s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_strm : forall s v, wproj (set_strm s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_pending_out : forall s v, wproj (set_pending_out s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_bi_buf : forall s v, wproj (set_bi_buf s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_bi_valid : forall s v, wproj (set_bi_valid s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_wrap : forall s v, wproj (set_wrap s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_copy_extra : forall gzh s n, wproj (copy_extra gzh s n) = wproj s. Proof. intros gzh [] n; reflexivity. Qed.
Lemma wp_crc : forall s b, wproj (crc_pending s b) = wproj s. Proof. intros [] b; reflexivity. Qed.

Create HintDb wpdb.
#[local] Hint Rewrite wp_put wp_status wp_gzindex wp_last_flush wp_pending wp_pending_buf wp_strm wp_pending_out
  wp_bi_buf wp_bi_valid wp_wrap wp_copy_extra wp_crc : wpdb.

Lemma wp_hcrc : forall gzh s b, wproj (hcrc_update gzh s b) = wproj s.
Proof. intros gzh s b. unfold hcrc_update. destruct (_ && _); [apply wp_crc | reflexivity]. Qed.
#[local] Hint Rewrite wp_hcrc : wpdb.

Lemma wp_psm : forall s b, wproj (putShortMSB s b) = wproj s.
Proof. intros s b. unfold putShortMSB. cbv zeta. autorewrite with wpdb. reflexivity. Qed.
#[local] Hint Rewrite wp_psm : wpdb.

Lemma wp_bi_flush : forall s, wproj (bi_flush s) = wproj s.
Proof.
  intros s. unfold bi_flush, put_short. destruct (_ =? 16); [|destruct (8 <=? _)]; cbv zeta; autorewrite with wpdb;
    reflexivity.
Qed.
#[local] Hint Rewrite wp_bi_flush : wpdb.

(** split every boolean test in the goal (each branch keeps the window fields) *)
Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.

(*     (        ): split only the tests that choose a STATE (or a state pair); `ifs` also split the byte values
   (header bits, level flags), which no projection here looks at *)
Local Ltac ifs_st :=
  repeat match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        let T := type of x in
        lazymatch T with deflate_state => destruct b | prod deflate_state _ => destruct b end end
  end.

Lemma wp_flush : forall s, wproj (flush_pending s) = wproj s.
Proof. intros s. unfold flush_pending, tr_flush_bits. cbv zeta. ifs; autorewrite with wpdb; reflexivity. Qed.
#[local] Hint Rewrite wp_flush : wpdb.

Lemma wp_puts : forall cs s, wproj (puts s cs) = wproj s.
Proof. induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH. apply wp_put. Qed.
#[local] Hint Rewrite wp_puts : wpdb.

(*     (        ): wk_zlib / wk_gzipg without `ifs` (it split every test, byte values included). wproj is peeled
   setter by setter (syntactic match, fully instantiated rewrite), pushed through the state-level tests, and the tests
   are merged once every branch is `wproj s` *)
Lemma wp_if_r30d : forall (b : bool) (x y : deflate_state), wproj (if b then x else y) = if b then wproj x else wproj y.
Proof. intros [] x y; reflexivity. Qed.
Lemma fst_if_r30d : forall {A B : Type} (b : bool) (p q : A * B), fst (if b then p else q) = if b then fst p else fst q.
Proof. intros A B [] p q; reflexivity. Qed.
Lemma if_eq_r30d : forall {A : Type} (b : bool) (x y z : A), x = z -> y = z -> (if b then x else y) = z.
Proof. intros A [] x y z X Y; assumption. Qed.
Local Ltac wp_peel_r30d :=
  repeat match goal with
  | |- context [wproj (if ?b then ?x else ?y)] => rewrite (wp_if_r30d b x y)
  | |- context [wproj (put_byte ?x ?a)] => rewrite (wp_put x a)
  | |- context [wproj (set_status ?x ?a)] => rewrite (wp_status x a)
  | |- context [wproj (set_gzindex ?x ?a)] => rewrite (wp_gzindex x a)
  | |- context [wproj (set_last_flush ?x ?a)] => rewrite (wp_last_flush x a)
  | |- context [wproj (set_pending ?x ?a)] => rewrite (wp_pending x a)
  | |- context [wproj (set_pending_buf ?x ?a)] => rewrite (wp_pending_buf x a)
  | |- context [wproj (set_strm ?x ?a)] => rewrite (wp_strm x a)
  | |- context [wproj (set_pending_out ?x ?a)] => rewrite (wp_pending_out x a)
  | |- context [wproj (set_bi_buf ?x ?a)] => rewrite (wp_bi_buf x a)
  | |- context [wproj (set_bi_valid ?x ?a)] => rewrite (wp_bi_valid x a)
  | |- context [wproj (set_wrap ?x ?a)] => rewrite (wp_wrap x a)
  | |- context [wproj (copy_extra ?g ?x ?a)] => rewrite (wp_copy_extra g x a)
  | |- context [wproj (crc_pending ?x ?a)] => rewrite (wp_crc x a)
  | |- context [wproj (hcrc_update ?g ?x ?a)] => rewrite (wp_hcrc g x a)
  | |- context [wproj (putShortMSB ?x ?a)] => rewrite (wp_psm x a)
  | |- context [wproj (bi_flush ?x)] => rewrite (wp_bi_flush x)
  | |- context [wproj (flush_pending ?x)] => rewrite (wp_flush x)
  | |- context [wproj (puts ?x ?a)] => rewrite (wp_puts a x)
  end.
Local Ltac wp_fin_r30d :=
  cbv beta iota;
  repeat match goal with |- context [fst (if ?b then ?p else ?q)] => rewrite (@fst_if_r30d _ _ b p q) end;
  cbn [fst]; wp_peel_r30d; repeat apply if_eq_r30d; reflexivity.

(** a step's result keeps the window fields *)
Definition wkeep {A} (s : deflate_state) (r : deflate_state * A) : Prop := wproj (fst r) = wproj s.

Local Ltac wp_fin := cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity.

Lemma wk_zlib : forall s, wkeep s (deflate_zlib_header s).
Proof. ltac2:(KReplay.run1z_chk (kr_t_ZdDeqDeflateU ()) [] "##Hop%1p%2p'2g0000S10g001PS11g001nS12Q!s9$2NS13g0030S14O1O2S15g003NS16g004if0O1O1!sS%6HS17Q!sG$6hS18g007FS19g007cS1:f0O1g009>S1;O2!s2%\S1<Q10Q13Q14!s9$:<S1=f0g00;[S1>g00<9S1?O1O2g00<^Q14g00=@O2S1@O4Q!sf0!s^$>OS1A!s5$O4n010!s#$20000i201spB2120S1B!ty%?1S1CQ12!s%Ag00?KS1DQ1DO2!s'&4!s'MS1Eg00@YS1Fg00AfS1G!u+0O3O1Q1Ff1O1O3i211ppB0121Q11!sN$7!s+$8Q19Q1:Q!wB$BCS1Hg00C^S1I!sH/g00E7S1Jg00FSS1K!v2$GlS1L!sL$4!sn'Jf0O1Q!wQ+HIS1MQ1Mg00HfS1NQ1Lg00IFS1OQ1Ng00J[S1Pg00K8S1Q!x:&LRS1Rg00M0S1SQ!s%&?O1O1S1TO1S1UO1S1VO2Q1RQ!s8%WO2O2Q!s:%N!t`%g00MUS1Xg00N2S1Yg00NOS1Zg00OhS1[!y{$2g00QDS1\g00QaS1]!u5%R!tA/^!t&%;!u_'\Q!sM/g00S:S1_!sU&O1S1`!th&?O1!sZ'9!sZ+!sC$^!sF$!sZ'S1a!yh1!s4?!sh$O2S1bg00S_S1cO2Q1b!sK-101S1dQ1P!t3'!s%+!tp&O1S1eO1S1fg00U;S1gQ1dQ1fO2!t$%hO2S1i!x5+S1jQ1K!s%$ig00U[S1kg00VlS1lg00WLS1mg00XeS1nQ1i!t-%o!vc'U!s6%p!sp%qO2S1rg00Z=S1sQ!sM&_!s%Ce!u/'!s$3S1tO2S1uO2S1vQ1i!u}3wg00Z[S1xQ1nQ1w!yu$\6S1yO2S1zO2S1{g00]PS1|O2S1}O1S1~!up,20Q!|b0!~v1Q1=Q1~Q1>!vx%2S21Q1@O4S22O3!s_A~Q!#3S'S23O3i22!x2$122!u3+24!sY$CQ1EQ1F!yT%!~'+31d!~'$3!~'$E!y~$EQ20Q1FQ21O1S25Q1FQ1~O1S26!t$1!sV$CQ1Ef0!sx+!~x-EQ26!sI+!t#&!#3+,Q1HQ!~z1Q1JQ1Kf1Q!~k51!vj+Q!~f$!}T$LQ!~\$!z`$Q!sI%!}o$!}{6Q1XQ1YQ1ZQ1[!tw$2!}6&!s\$!}P81!|t+!}961!}9/!}+V27Q!}#$27!z$228!uE$fQ1gQ28!|[+O2S29!yf-:!|X&29Q1kQ1lQ1mQ1nQ29!{3$2;Q!|7%O2Q1sQ2;Q1t!uY$29!t=3<Q!{:%2<O1Q1y!v#%|!t3%=!t?->!xR$Q2=O1!xs-001!xh91FQ!{k$2?!xp32>f0f0!sj0!yT3S2@!sm-{O1S2AQ!s:0wO1!s7-!yp%j!s@$vO1S2B!s1$iO1S2C!zq2!sm0rO1S2D!tp5!s/':!uk&9!uk3S2EQ2E!{t3!u;2F!{l'CQ!s2+!}6'!t@>!v;3S2GQ2G!t:@g00^kS2HQ!}q&!v/,!~L'0!u820S2IQ2I!sH'!sa%!sX3!s,&g00`=!u3,O2S2JQ2JO7S2KQ2KO7Q2Cg00`WS2Lf0Q1hO2O6Q2DQ2LQ1iQ1q!s6%B!s6$rQ1u!s6$1F!~Y'jQ!#6q&!uX-!tE$aeS2M!sG+O3O6Q2Ag00c7Q1wQ1z!t#%?g00dFQ1{!zw%6Q26g00eW!z@$O6Q25g00fg!#6a/!tO/20Q21Q1~!tO3Q2M!sB+!tJ$!#6A&Q24!v;+O3e!#7H27Q15!s_$2Q23!s{23g00h!#7i/!sO'O5!t0/!syB!}y-!#B{&!tZ$S2NeQ2Ne!so<B!sU0eg00iOS2O!xU&jn!s>$6g00lY!#D-+Q!sG%O3e!z,$0o").
Qed.

Lemma wk_gzip0 : forall s, wkeep s (deflate_gzip_header s).
Proof. intros s. unfold wkeep, deflate_gzip_header. cbv zeta. ifs; wp_fin. Qed.

Lemma wk_gzipg : forall gzh s, wkeep s (deflate_gzip_header_g gzh s).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflateU ()) [] "##|ip%1p%2p%3p'2g00mfg0000S10g007FS11g00o>f0O1g009>S12O2g006HS13Q13g00lYS14g002NS15g0030S16O1f2!sE%1nS17Q10Q15Q16O1O2f0g010Xf2!sz%\S18!sF-g00BCS19g0127S1:Q13Q!t\$6hS1;Q11g013SS1<f3O1Q12O2O1S1=g014hS1>Q15g016AS1?!su$!sb$16aS1@f3O1g0187S1AQ!s%Cg00C^S1Bf3g00Z[S1Cg00XeS1D!sm&9PS1EO!v+%LRS1Fg00S:S1GQ!s%'g00<9S1HO1!s$%S1IO1S1JO2Q1F!sI+M0S1K!s4$K!s%'!sX$S1LO1S1M!sd'O1S1N!sa&MO1S1OO2S1Pg00GlS1QQ!s%,3Q16Q!vI':hS1Rf4!vI+!sf$H!s5$n010!s#$20000!s^/Q1<!sY-S1S!s\$!th,T!sd4O2S1U!x1$!w='6Q1@!sk%FQ!uA%VQ12i201xi211ln1011!sb$21012100O2!sg1g01<=S1W!sl%OQ12!sZ5S1X!s]6=RS1Y!tK+K!vO$O1S1Z!sj:[!x6&Z=S1\g01>jS1]!sf+!x@+I!wP,^O2S1_O2Q1\g00VlS1`Q!sY'OO2Q!sG%a!sG$Q!sB-Z!sB+b!sB4F!xq-GQ!yN,O1S1c!s^+dO2S1e!wt'1g00QaS1fQ1eO1S1g!u$'L!s^%hO2Q1T!sT%g00MUS1ig00N2S1jg00NOS1kg00OhS1l!si$!u~$QDS1mQ1gQ1TO2O2Q!x%$!x_1!s401!v#&1@?S1n!uD%!t{$o!s?'ARS1p!s?+!uq,p!vQ1O2!}OCBf2Q1CQ1Df!{3$EO2S1qO2S1rQ1JO2S1sQ1NO2S1t!s|$S1uQ!|':Q1R!#3I,!{~D=Q!{]:v!{]5!s}$V!z'8!zl3Q1W!sU%!{F;w!sX5Y!sX%!{4;x!w#+]!sO%!wQ$y!z-/3!w;/S1z!sB4!zf,{!sB4!zJ,|O2S1}!zJ+Q1fQ1}O1S1~Q!z80Q1iQ1jQ1kQ1l!sH$O2Q1mQ1~!ywQQ1n!uG,20O2S21!uw/112101S22!xB$Q2!sx/10!xX%g01BlS23!{N$>OS24!#:4$4!t>23f0g01DHf1O1Q1@!z+%!wM+!s30g00?1S25Q17!s%Ag00?KS26Q26O2!s'%1!s'NS27g00@YS28g00AfS29!#;~,Q!#<4/Q19Q!#<&&Q1SQ1>!y[00f0!|wC!|}'4!|}&!}^$EO2S2:O2S2;!|}%2<!|}%2=!|}%2>!|}?5O!#9}S!sY,S2?!}9:2@!|01f!}4P!t0$!}4:2A!sX5Y!sX%!}4:2B!}4-!sO$!zk$CO!|T-!t@%O!|T&2D!sB4!}4+2E!sB4!}4+2FO2S2G!}402GO1S2H!}4>2G!}4'2H!}4U!uG,I!s:&p!s:-J!t{,p!u[3KO!#8%:P!yE-!#?%1f0!x7?XO2Q!#=Q$Q!#<y$aO2Q!#<F$dO2S2L!v91LO1S2M!v9?L!v9+M!v9PoO2!#456N!#45%N!#455Q23O2Q!#4''O3O1Q28f3O1O3f0!#3`,1PS2OQ27Q28!~/,2?!~/$!}n=!}=/2@Q1VO2Q!{2$2BO2S2PO2S2QQ2CO2S2RQ2DO2S2SQ2!~=$TQ!yp%U!v]1UO1S2V!v]?U!v]+V!v]LS2WO2S2XQ2IO2S2YQ2JO2S2ZQ2KO2S2[!vK$S2\Q2[!vd1S2]!sB&^O1S2_!vA$5Q27f0Q28f5O1O3i221ppB0122S2`Q!vf+2]O1Q!s7+13!s=$?!s@$\O1S2a!s1$[O1S2bi231bn01123!x/+!sr0ZO1S2c!tM+!su&!#4n'6!#4n,d!x3$!x#@!s%,Bf5!#6x%!|X$E!vn%!|q$NO2!|i&!#6i<!tF,!#6iB2d!#6U8!yL%!#6,3!s0$O!#6\IY!sU%!#6&8!#6#,6O!#DG2!s:&!#DG-!s?0Z!s?;!#5v&O2S2e!{%1eO1S2f!{%?e!{%+f!#5sT!u;2p!uL6p!uL5!wj$f0!yy0!{%,!z|'g!z0-YO1S2hQ!s:0XO1S2i!s:1!}h$j!s:1TO1S2k!s:1SO1S2l!s:1RO1S2m!s:1QO1S2n!s:1>O1S2o!s:1=O1S2p!s:1<O1S2q!s:1;O1S2r!s:/f4O1!s6-b!|d32d!~<+!vN-0!vN6s!sj'cQ!s2,h!s2-i!s2-j!s2-k!s2-l!s2-m!s2-n!s2-o!s2-p!s2-q!s2-r!s2-!uZ&sg00^kS2t!s;$?!s>+!s,/g00`=S2u!s^,O2S2vQ2vO7Q2rg00c7S2wf4Q!#Bq$xO6Q2qg01EXS2yQ!#C%'zO6!tj$yQ!#C4'{O6!u1$yQ!#C?'|O6!uP$yQ2>Q!#8p$}O6!uo$yQ!#8{'~O6!v6$yQ!#9-&30O6!vU$yQ!#99&31O6!vt$yQ!#9D&32O6!w;$yQ2UQ2WO2S33O6!wZ$yQ!#8N&34O6!wy$yQ!#8Y&35O6!xx$yQ!#8d&36O6Q2ag01FfS37Q!#8t%O6!w0$!u|%Q!ul+!ua'!uV'!uK'!u@&!u5'!u&'!tw'!tl'!ta'!tV'!tK%8!#<w+!#::&!#8o,!x%$aeS38!sG+O!su$_g01H4S39Q!#:\%!sr&9Q2^Q23O2S3:!sc$dFS3;!s;'O6!{k&28Q!#Ii>3:!#?744O1O3S3<eQ3<e!|'$1f0O1!}<,!#JC+=!#:9<!#SJ-v!#@N$!#QN$xO2S3=O2S3>Q1yO2S3?Q1zO2S3@Q1{O2S3AQ1|O2S3B!#71/3BO1S3C!#71=3B!#71&3C!#?4L3!zP$EQ20O2S3F!#>`$3GQ3F!#>|13H!sB&IO1S3J!v'$!#>|+3!#3Q,3K!vK,3HO1Q!s7+!#>$%=!s@$GO1S3L!s1$FO1S3M!#>r1!sm0EO1S3N!tC+!sp'SQ!#>^>!#GN1!v/$!#G%A3O!w<1OO1S3P!w<?O!w<+P!#G%R!#:i=!vn0Q!v#-!xu$RQ!s:0AO1S3S!s:1@O1S3T!s:1?O1S3U!s:1>O1S3V!s:01uO1S3W!s:1tO1S3X!s:1sO1S3Y!s:1rO1S3Z!s:/f2O1!s6,3M!x35!yY+!#:A4!u~0[!sj'NQ!s2,R!s2-S!s2-T!s2-U!s2-V!s2-W!s2-X!s2-Y!s2-Z!s2,!uB'[Q!#9|$!{/$!s9$!s,2u!sT,O2S3\Q3\O!sq$2wf2Q1qO2S3]O6Q3YQ2yQ!#_o&3^O6Q3X!s9$!#_z%3_O6Q3W!s9$!#`,%3`O6Q3V!s9$uQ!#3Q$aO6Q3UQ2yQ!#3\'bO6Q3T!s9$!#3g&cO6Q3S!s9$!#3r&dO6Q3R!s9$!#3}&eO6Q3N!s9$BQ!~|%fO6!w~$yQ!#3/'gO6Q3LQ37Q!#3:%O6!vI$!uL&!uA'!u6'!u''!tx'!tm'!tb'!tW'!tL'!tA'!t6$!#92'1=Q!#4H&!#92/Q38!sB+O3O6Q3JQ39Q!#4`%!#9$'3I!#9$%hO1Q3;!s6'!#8{Kh!#8{42!#8{$ieQ3iei241o!#I'$401!#R5'pB2124!t2I!#\r/!#M#&2O!#M#'3j!#]-3!#_Q'AQ1AQ21!#Gp%3!#Gp53O!#g_Q1!#Mf%1O!#MfU!u,,!#MfB3j!#Mf:!#gM2!ss$!#]?L!sU$!#N8L!sU$!#N8C2!vx4!s:&!#N86!sy%!s?;!#N8,3k!#9o0kO1S3l!#9o>k!#9o'l!#N8T!u;,!#Y~53m!#;s$3m!#>B0!s<%!#Y~0S3n!{s'1O1O3eQ14!{5'f1Q3nO3e!}f&1!tR%!{v$3!sM/0g01IFf1f0O2O3ei251spB0125i263gzh!s3$6o").
Qed.

(** the state a loop ends with, either way *)
Definition el_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _, _) => t | inr t => t end.
Definition sl_st (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _) => t | inr t => t end.

Lemma wk_extra_loop : forall f gzh s beg lft, wproj (el_st (extra_loop f gzh s beg lft)) = wproj s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity|].
  rewrite extra_loop_S. cbv zeta. ifs; cbv beta iota; cbn [el_st]; rewrite ?IH; unfold ex_fill; cbv zeta;
    autorewrite with wpdb; reflexivity.
Qed.

Lemma wk_str_loop : forall f gzh str s beg, wproj (sl_st (str_loop f gzh str s beg)) = wproj s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity|].
  rewrite str_loop_S. unfold str_room. cbv zeta. ifs; cbv beta iota; cbn [sl_st]; rewrite ?IH;
    autorewrite with wpdb; reflexivity.
Qed.

Lemma wk_extra : forall gzh s, wkeep s (deflate_extra_state gzh s).
Proof.
  intros gzh s. unfold wkeep, deflate_extra_state. destruct (negb (ds_status s =? EXTRA_STATE)); [reflexivity|].
  destruct (gzh_extra gzh); [| cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity].
  cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (wk_extra_loop f gzh s b l) as W; destruct (extra_loop f gzh s b l) as [[[t bb] ll] | t] end;
    cbn [el_st] in W; cbv beta iota; cbn [fst]; autorewrite with wpdb; exact W.
Qed.

Lemma wk_name : forall gzh s, wkeep s (deflate_name_state gzh s).
Proof.
  intros gzh s. unfold wkeep, deflate_name_state. destruct (negb (ds_status s =? NAME_STATE)); [reflexivity|].
  destruct (gzh_name gzh); [| cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity].
  cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (wk_str_loop f gzh str s b) as W; destruct (str_loop f gzh str s b) as [[t bb] | t] end;
    cbn [sl_st] in W; cbv beta iota; cbn [fst]; autorewrite with wpdb; exact W.
Qed.

Lemma wk_comment : forall gzh s, wkeep s (deflate_comment_state gzh s).
Proof.
  intros gzh s. unfold wkeep, deflate_comment_state. destruct (negb (ds_status s =? COMMENT_STATE)); [reflexivity|].
  destruct (gzh_comment gzh); [| cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity].
  cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (wk_str_loop f gzh str s b) as W; destruct (str_loop f gzh str s b) as [[t bb] | t] end;
    cbn [sl_st] in W; cbv beta iota; cbn [fst]; autorewrite with wpdb; exact W.
Qed.

Lemma wk_hcrcst : forall gzh s, wkeep s (deflate_hcrc_state gzh s).
Proof. intros gzh s. unfold wkeep, deflate_hcrc_state, need_room. cbv zeta. ifs; wp_fin. Qed.

(** a chain step: the first step keeps the fields, and so does every continuation *)
Lemma wk_bind : forall s (r : deflate_state * option Z) (K : deflate_state -> deflate_state * option Z),
  wkeep s r -> (forall t, wkeep t (K t)) ->
  wkeep s (match r with (t, Some rc) => (t, Some rc) | (t, None) => K t end).
Proof. intros s [t [rc|]] K W KW; unfold wkeep in *; cbn [fst] in *; [exact W | rewrite KW; exact W]. Qed.

Lemma wk_from_extra : forall gzh s, wkeep s (from_extra gzh s).
Proof.
  intros gzh s. unfold from_extra. apply wk_bind; [apply wk_extra|].
  intros v. unfold from_name. apply wk_bind; [apply wk_name|].
  intros w. unfold from_comment. apply wk_bind; [apply wk_comment|].
  intros x. apply wk_hcrcst.
Qed.

Lemma wk_trans : forall {A} s s0 (r : deflate_state * A), wproj s0 = wproj s -> wkeep s0 r -> wkeep s r.
Proof. intros A s s0 r E W. unfold wkeep in *. rewrite W. exact E. Qed.

Lemma wk_f3g : forall gzh s, wkeep s (f3g_spec gzh s).
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  set (s0 := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s).
  assert (W0 : wproj s0 = wproj s) by (unfold s0; ifs; autorewrite with wpdb; reflexivity).
  clearbody s0. apply (wk_trans s s0 _ W0).
  apply wk_bind; [destruct (ds_status s0 =? INIT_STATE); [apply wk_zlib | reflexivity]|].
  intros t. apply wk_bind; [destruct (ds_status t =? GZIP_STATE); [apply wk_gzipg | reflexivity]|].
  intros u. apply wk_from_extra.
Qed.

(** the state each phase hands on *)
Definition f2_st (o : f2_out) : deflate_state := match o with F2Ret a _ => a | F2Hdr a => a | F2Fin a => a end.
Definition fo_st (o : front_out) : deflate_state :=
  match o with FrontRet a _ => a | FrontBlocks a => a | FrontIdle a => a end.

Lemma wk_f2 : forall s f, wproj (f2_st (f2_spec s f)) = wproj s.
Proof. intros s f. unfold f2_spec, err_return. cbv zeta. ifs; cbv beta iota; cbn [f2_st]; autorewrite with wpdb; reflexivity. Qed.

Lemma fo_boi : forall s f, fo_st (blocks_or_idle s f) = s.
Proof. intros s f. unfold blocks_or_idle. ifs; reflexivity. Qed.

Lemma wk_front : forall gzh s f, wproj (fo_st (front_spec_g gzh s f)) = wproj s.
Proof.
  intros gzh s f. unfold front_spec_g.
  destruct (f1_spec s f) as [[a c]|] eqn:F1.
  - cbn [fo_st]. revert F1. unfold f1_spec, err_return. ifs; intros F1; first [discriminate | injection F1 as <- <-; autorewrite with wpdb;
      reflexivity].
  - pose proof (wk_f2 s f) as W2. destruct (f2_spec s f) as [a c | a | a]; cbn [f2_st] in W2.
    + exact W2.
    + pose proof (wk_f3g gzh a) as W3. unfold wkeep in W3.
      destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in W3; cbn [fo_st]; rewrite ?fo_boi; congruence.
    + rewrite fo_boi. exact W2.
Qed.

Lemma wk_tail : forall s f, wkeep s (core_tail s f).
Proof.
  intros s f. unfold wkeep, core_tail. ifs; [reflexivity | reflexivity |].
  rewrite trailer_puts. cbv zeta. ifs; cbn [fst]; autorewrite with wpdb; reflexivity.
Qed.

(* ===================================================================== *)
(** ** The front twin *)
(* ===================================================================== *)

(** the control fields DRELh makes equal *)
Lemma dr_ctl : forall hb s1 s2, DRELh hb s1 s2 ->
  ds_status s2 = ds_status s1 /\ ds_pending s2 = ds_pending s1 /\ ds_pending_out s2 = ds_pending_out s1
  /\ ds_last_flush s2 = ds_last_flush s1 /\ ds_bi_valid s2 = ds_bi_valid s1 /\ ds_strm s2 = ds_strm s1
  /\ ds_wrap s2 = ds_wrap s1 /\ ds_lookahead s2 = ds_lookahead s1 /\ ds_strstart s2 = ds_strstart s1
  /\ ds_pending_buf_size s2 = ds_pending_buf_size s1 /\ ds_gzhead s2 = ds_gzhead s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE; intros; repeat split; assumption. Qed.

Lemma f1_twin : forall hb s1 s2 f, DRELh hb s1 s2 ->
  match f1_spec s1 f, f1_spec s2 f with
  | Some (a1, c1), Some (a2, c2) => c2 = c1 /\ DRELh hb a1 a2
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros hb s1 s2 f DR. pose proof (dr_ctl _ _ _ DR) as (Es & _ & _ & _ & _ & Em & _).
  unfold f1_spec, err_return. rewrite (deflateStateCheck_rel _ _ _ DR), Es, Em.
  ifs; cbv beta iota; first [exact I | split; [reflexivity | first [exact DR | rewrite <- Em; apply set_strm_relh; exact DR]]].
Qed.

(** the first twin's light facts at the call's entry (srep_def / DEQs / dinv fields; S6.4 names their sources).
    E15 (                   ): a call can enter mid-header (an earlier call returned Z_OK at EXTRA..HCRC), so no
    header state is excluded; bi_valid < 8 in every header state (op_def_prime resets a mid-header stream first) *)
Definition LF (s : deflate_state) : Prop :=
  0 <= ds_pending_out s /\ 0 <= ds_pending s /\ ds_pending_out s + ds_pending s <= ds_pending_buf_size s
  /\ ds_pending_buf_size s = arr_len (ds_pending_buf s) /\ 16 <= ds_pending_buf_size s /\ ds_pending_buf_size s + 4 < 2 ^ 32
  /\ 0 <= ds_bi_valid s <= 16
  /\ (8 * (ds_pending_out s + ds_pending s) + ds_bi_valid s <= 8 * ds_pending_buf_size s
      \/ ds_bi_valid s < 8)
  /\ (ds_pending_out s <> 0 -> ds_bi_valid s < 8)
  /\ (ds_pending s = 0 -> ds_pending_out s = 0)
  /\ 0 <= cs_avail_out (ds_strm s)
  /\ (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE \/ ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE
      \/ ds_status s = COMMENT_STATE \/ ds_status s = HCRC_STATE -> ds_bi_valid s < 8).

Lemma bf_po : forall s, ds_pending_out (bi_flush s) = ds_pending_out s.
Proof. intros s. unfold bi_flush, put_short, put_byte. ifs; reflexivity. Qed.

Lemma bf_len : forall s, arr_len (ds_pending_buf (bi_flush s)) = arr_len (ds_pending_buf s).
Proof. intros s. unfold bi_flush, put_short, put_byte. ifs; cbv zeta; cbn; rewrite ?arr_len_set; reflexivity. Qed.

Lemma fp_len : forall s, arr_len (ds_pending_buf (flush_pending s)) = arr_len (ds_pending_buf s).
Proof.
  intros s. unfold flush_pending, tr_flush_bits. rewrite <- (bf_len s). set (t := bi_flush s). clearbody t. cbv zeta.
  ifs; reflexivity.
Qed.

(** a flush that leaves nothing pending leaves pending_out at 0 *)
Lemma fp_po0 : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending s -> (ds_pending s = 0 -> ds_pending_out s = 0) ->
  ds_pending (flush_pending s) = 0 -> ds_pending_out (flush_pending s) = 0.
Proof.
  intros s Hb Hp P0. pose proof (bi_flush_counts s Hb) as (P1 & _). pose proof (bf_po s) as PO.
  assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
  unfold flush_pending, tr_flush_bits. set (t := bi_flush s) in *. clearbody t. cbv zeta.
  destruct (_ =? 0) eqn:L0.
  - intros Q. rewrite PO. apply P0. lia.
  - match goal with |- context [if ?c =? 0 then _ else _] => destruct (Z.eqb_spec c 0) as [Z0 | Z0] end;
      cbn; intros Q; [reflexivity | exfalso; apply Z0; exact Q].
Qed.

(** the first twin after f2 (the checks and the pending flush), against the call's entry state [s] *)
Definition F2O (s a : deflate_state) : Prop :=
  ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= ds_bi_valid a <= 16
  /\ (ds_bi_valid a < 8 \/ ds_bi_valid a = ds_bi_valid s)
  /\ ds_status a = ds_status s /\ cs_avail_in (ds_strm a) = cs_avail_in (ds_strm s) /\ ds_lookahead a = ds_lookahead s
  /\ ds_gzindex a = ds_gzindex s /\ ds_strstart a = ds_strstart s /\ ds_gzhead a = ds_gzhead s /\ ds_wrap a = ds_wrap s
  /\ ds_pending_buf_size a = ds_pending_buf_size s /\ arr_len (ds_pending_buf a) = arr_len (ds_pending_buf s)
  /\ 0 <= cs_avail_out (ds_strm a).

Definition F2R (hb : Z) (s1 : deflate_state) (o1 o2 : f2_out) : Prop :=
  match o1, o2 with
  | F2Ret a1 c1, F2Ret a2 c2 => c2 = c1 /\ DRELh hb a1 a2 /\ (ds_pending a1 = 0 -> ds_pending_out a1 = 0)
  | F2Fin a1, F2Fin a2 => DRELh hb a1 a2 /\ F2O s1 a1 /\ ds_status a1 = FINISH_STATE
  | F2Hdr a1, F2Hdr a2 => DRELh hb a1 a2 /\ F2O s1 a1 /\ ds_status a1 <> FINISH_STATE
  | _, _ => False
  end.

Lemma slf_proj : forall s v, ds_pending (set_last_flush s v) = ds_pending s /\ ds_pending_out (set_last_flush s v) = ds_pending_out s
  /\ ds_bi_valid (set_last_flush s v) = ds_bi_valid s /\ ds_strm (set_last_flush s v) = ds_strm s
  /\ ds_status (set_last_flush s v) = ds_status s /\ ds_lookahead (set_last_flush s v) = ds_lookahead s
  /\ ds_gzindex (set_last_flush s v) = ds_gzindex s /\ ds_strstart (set_last_flush s v) = ds_strstart s
  /\ ds_gzhead (set_last_flush s v) = ds_gzhead s /\ ds_wrap (set_last_flush s v) = ds_wrap s
  /\ ds_pending_buf_size (set_last_flush s v) = ds_pending_buf_size s
  /\ arr_len (ds_pending_buf (set_last_flush s v)) = arr_len (ds_pending_buf s).
Proof. intros [] v; repeat split; reflexivity. Qed.

Lemma err_proj : forall s e, ds_pending (fst (err_return s e)) = ds_pending s
  /\ ds_pending_out (fst (err_return s e)) = ds_pending_out s.
Proof. intros [] e; split; reflexivity. Qed.

Lemma f2_twin : forall hb s1 s2 f, DRELh hb s1 s2 -> LF s1 -> F2R hb s1 (f2_spec s1 f) (f2_spec s2 f).
Proof.
  intros hb s1 s2 f DR L. destruct L as (Lpo & Lp & Lpp & Lz & Lz16 & Lzw & Lb & Lpop & Lpob & Lpo0 & Lo & _).
  pose proof (dr_ctl _ _ _ DR) as (Es & Ep & Epo & Elf & Eb & Em & _).
  unfold f2_spec. cbv zeta. rewrite Elf.
  pose proof (set_last_flush_relh hb s1 s2 f DR) as DT.
  pose proof (slf_proj s1 f) as (Tp & Tpo & Tb & Tm & Ts & Tl & Tg & Tt & Th & Tw & Tz & Tlen).
  pose proof (dr_ctl _ _ _ DT) as (Es2 & Ep2 & _ & _ & _ & Em2 & _).
  set (t1 := set_last_flush s1 f) in *. set (t2 := set_last_flush s2 f) in *. clearbody t1 t2.
  rewrite Ep2, Em2.
  destruct (Z.eqb_spec (ds_pending t1) 0) as [P0 | P0]; cbn [negb].
  - (* nothing pending *)
    destruct ((cs_avail_in (ds_strm t1) =? 0) && (RANK f <=? RANK (ds_last_flush s1)) && negb (f =? Z_FINISH)) eqn:C5.
    + unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em2; apply set_strm_relh; exact DT|].
      cbn. rewrite Tp, Tpo. intros _. apply Lpo0. lia.
    + cbv beta iota. rewrite ?Es2, ?Em2.
      destruct ((ds_status t1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm t1) =? 0)) eqn:C4.
      * unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em2; apply set_strm_relh; exact DT|].
        cbn. rewrite Tp, Tpo. intros _. apply Lpo0. lia.
      * assert (FO : F2O s1 t1).
        { unfold F2O. rewrite Tp, Tpo, Tb, Tm, Ts, Tl, Tg, Tt, Th, Tw, Tz, Tlen. rewrite Tp in P0.
          repeat split; try lia; try reflexivity; try (right; reflexivity). }
        destruct (Z.eqb_spec (ds_status t1) FINISH_STATE) as [FI | FI]; cbn; (split; [exact DT | split; [exact FO | exact FI]]).
  - (* pending bytes: flush them *)
    rewrite Tp in P0.
    assert (Hb : 0 <= ds_bi_valid t1 <= 16) by (rewrite Tb; exact Lb).
    pose proof (flush_pending_counts t1 Hb ltac:(lia) ltac:(rewrite Tm; exact Lo) ltac:(lia)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    cbv zeta in Q1, Q2. rewrite Tp, Tm, Tb in Q1, Q2. rewrite Tm in Q3. rewrite Ts in Q4. rewrite Tl in Q5.
    pose proof (fp_keep t1) as (Kg & Kz & Kt & Kh & Kw). rewrite Tg in Kg. rewrite Tz in Kz. rewrite Tt in Kt.
    rewrite Th in Kh. rewrite Tw in Kw.
    pose proof (fp_len t1) as Klen. rewrite Tlen in Klen.
    assert (DU : DRELh hb (flush_pending t1) (flush_pending t2)).
    { destruct Lpop as [X | X].
      - apply flush_pending_relG; [exact DT | rewrite Tpo; exact Lpo | lia | exact Hb | rewrite Tpo, Tp, Tlen, <- Lz; lia
                                   | rewrite Tm; exact Lo | unfold POB; rewrite Tpo, Tb; exact Lpob].
      - (*          fewer than 8 bits held, the bit flush writes nothing (S6.1's header-state lemma) *)
        apply flush_pending_relh; [exact DT | rewrite Tpo; exact Lpo | lia | rewrite Tb; lia | rewrite Tm; exact Lo]. }
    pose proof (dr_ctl _ _ _ DU) as (Es3 & Ep3 & _ & _ & _ & Em3 & _).
    pose proof (fp_po0 t1 Hb ltac:(lia) ltac:(rewrite Tp, Tpo; intros; lia)) as PZ.
    set (u1 := flush_pending t1) in *. set (u2 := flush_pending t2) in *. clearbody u1 u2.
    assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s1) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
    rewrite ?Em3, ?Es3.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm u1)) 0) as [O0 | O0]; cbv beta iota; rewrite ?Es3, ?Em3.
    + split; [reflexivity|]. split; [apply set_last_flush_relh; exact DU|].
      pose proof (slf_proj u1 (-1)) as (Up & Upo & _). rewrite Up, Upo. exact PZ.
    + assert (U0 : ds_pending u1 = 0) by lia.
      destruct ((ds_status u1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm u1) =? 0)) eqn:C4.
      * unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em3; apply set_strm_relh; exact DU|].
        cbn. intros _. exact (PZ U0).
      * assert (FO : F2O s1 u1).
        { pose proof (PZ U0). unfold F2O. repeat split; try lia; try congruence. }
        destruct (Z.eqb_spec (ds_status u1) FINISH_STATE) as [FI | FI]; cbn; (split; [exact DU | split; [exact FO | exact FI]]).
Qed.

(* ===================================================================== *)
(** ** The header pass twin *)
(* ===================================================================== *)

Local Ltac sne := unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
  FINISH_STATE in *; lia.

(** the first twin when the front hands deflate_blocks / the tail its state *)
Definition FO (a : deflate_state) : Prop :=
  ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= ds_bi_valid a <= 16
  /\ ds_pending_buf_size a = arr_len (ds_pending_buf a) /\ 16 <= ds_pending_buf_size a /\ 0 <= cs_avail_out (ds_strm a)
  /\ (ds_status a = BUSY_STATE \/ ds_status a = FINISH_STATE).

(** r16 (GZE in DEQs): the one bridge between DeflateDeqGz's GZE and DEQs' conjunct (            's               
    ZdDeqU states its own copy, so that it loads no DeflateDeqGz closure) *)
Lemma gze_deq_gze : forall s1 s2, GZE s1 s2 <-> deq_gze s1 s2.
Proof. intros s1 s2. reflexivity. Qed.
(** a pair whose first state is off the header states has GZE vacuously *)
Lemma gze_of_busy : forall a1 a2, ds_status a1 = BUSY_STATE \/ ds_status a1 = FINISH_STATE -> GZE a1 a2.
Proof. intros a1 a2 S. unfold GZE. intros X. exfalso. destruct S as [S | S]; rewrite S in X; destruct X as [X | [X | X]]; sne. Qed.
(** a step that keeps the status of the first twin and gzindex of both keeps GZE *)
Lemma gze_keep : forall s1 s2 a1 a2, ds_status a1 = ds_status s1 -> ds_gzindex a1 = ds_gzindex s1 ->
  ds_gzindex a2 = ds_gzindex s2 -> GZE s1 s2 -> GZE a1 a2.
Proof. intros s1 s2 a1 a2 S G1 G2 GE. unfold GZE in *. rewrite S, G1, G2. exact GE. Qed.

Definition F3R (hb : Z) (o1 o2 : deflate_state * option Z) : Prop :=
  match o1, o2 with
  | (a1, Some c1), (a2, Some c2) => c2 = c1 /\ DRELh hb a1 a2 /\ (ds_pending a1 = 0 -> ds_pending_out a1 = 0) /\ GZE a1 a2
  | (a1, None), (a2, None) => DRELh hb a1 a2 /\ FO a1
  | _, _ => False
  end.

Lemma zs3_keep : forall s, ds_bi_valid (zlib_s3_spec s) = ds_bi_valid s
  /\ ds_pending_buf_size (zlib_s3_spec s) = ds_pending_buf_size s /\ ds_status (zlib_s3_spec s) = BUSY_STATE.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflateU ()) [] "##P>p%1p%2p'2g0000S10g006hS11g007FS12g00E7S13g0187S14Q14f0g00VlS15g00GlS16g006HS17g0030S18Q11Q12Q13f0O1g009>S19O2!s2$HIS1:Q1:g00HfS1;Q!se$IFS1<Q1;g00J[S1=g00K8S1>!sg&LRS1?g00M0S1@Q!s%$g00<9S1AO1O1S1BO1S1CO1S1DO2Q1?Q!s8%EO2O2Q!s:%;Q17Q18g00MUS1Fg00N2S1Gg00NOS1Hg00OhS1If0O1O2g00QDS1Jg00QaS1Kf0O1!s}$@Q!tA'L!t&%9!s}%Q1JQ!sM/g00S:S1M!sU&O1S1N!th&AO1!sZ'2!sZ+!sC$L!sF$!sZ'S1On010!s#$20000!s4?!sh$O2S1Pg00S_S1QO2Q1P!sK-101S1RQ1=!t3'!s%+!tp&O1S1SO1S1Tg00U;S1UQ1RQ1TO2!t$%V!vg$!v:$Z=S1WQ1V!sq1S!sl'XO1S1Y!s\%ZO1Q!xk%S1[!un$7g01JiS1\g00?1S1]!w\$1KDS1^g00BCS1_g00C^S1`!sW$0f0Q!z8$!s%/f2Q15Q16!vi'!z0'2!t>+Q!y~$!xg$6Q!yt$!us$>!sI%!y&$!y66Q1FQ1GQ1HQ1If2O1O2!xI&!s\$!xc82!x/+!xL62!xL/!x?WaQ!x:%a!x:3b!uE$TQ1UQ1b!wn-c!wn&Q1WQ1cQ!wO'dQ!}g$U[S1e!s1%WLS1fg00XeS1gQ1dO1S1hO1S1i!{Q'C!x>%j!x,%k!t#/k!t#&!wL$WQ!sZ&M!s%:X!yy'!s$,S1lO2S1m!s{/m!t|+nQ1d!ug3og00Z[S1pQ1gQ1o!~x$\6S1q!zT&]PS1rO2S1sO1Q1^!x+$3Q1\Q!yy'L`S1tQ!sE%t!sE'!sB&NDS1u!sB&rO3O2O2f0g001PS1v!x=$^Q1`!zF61!zF91!zFE1!zFL1!zF-1!zF<1!zF?1!zFcw!zF&w!w]3x!zF-x!zF-y!uG$S1zO2S1{!xN$y!xN$S1|O2S1}!vW$e!s+$f!xA$}O1S1~O1S20Q!z3&2!vA%S22O2S23Q1WQ21!sl%24O2S25!z?&20Q!yg$26!sW&7O2S28!sA$6!sW&9O2S2:Q!yW%2:O1Q1qO2S2;O2S2<O1S2=!vO$!yH&f0!y\+S2>!s=+Q1tQ1_!x{$n!sr&1n!sr&O2Q!zA$2?!yz4Q1uQ!s=%rO3S2@O2O2i201zpB0120S2AQ!z#+2:O1S2BQ!s:08O1S2C!s:15O1S2D!s:13O1S2E!s:0!vx$2F!s:1{O1S2G!s:/!y;$!s6,tQ!v3%H!v3/!v1&!v8-I!vO0!uj&S2JQ!uZ%!uU'K!s}-!uU$LQ!s:0!uU$M!s:1!uU$N!s:1!uU$O!s:0!uU%P!s:1!uU$Q!s:/!uU%!s6+r!uM&!u7-!u5&!x$2f0!~q+!uC'Rg01O^S2S!v3,!|o$!s,$!#3{,!tD'!s,%O3S2T!s?'r!xw&UO2g00`=S2V!sp,O2Q2SQ2TQ2UQ!s>&t!s>'!s5%rO2O4O4S2WQ1uQ1_Q2<!z9&XO1g01P9S2Y!s;'O6Q2Qg01QOS2Zf1Q!}J$2[O6Q2PQ2ZQ1{Q!}J$2\O6Q2O!s9$}Q22!s`%NQ2ZQ23Q24!s6%M!s6$5Q27!s6%L!s6$8Q29!s6%Hg01R\S2]Q2:Q2;!s;$1tQ!tg&T:S2^!tg/Gg01UZS2_!tg+`O6Q2FQ2_!tg,aO6Q2E!s9$!tg,DQ2_!tg/C!s6$!tg,B!s6$!tg,=g01VeS2b!tg/^!tg'X;S2c!tg-!|8,`Q1}!~H$~!#37%dO2S2eO1S2f!y['!~~8d!s\$h!~y1g!~y9g!~y+h!z$/i!tV&2FQ!s2,G!s2,!}l'i!|1-!th$j!{E02JQ!s~1k!sr'PQ!s2,Q!s2,!|='!s6+rQ2RQ!z+,e!uD&lO1Q2Y!s6'!z#$Q!yp+!ye$jQ2]!w|$d!xx+!s[$^!s[/GQ!xd+!xY$fQ2b!s[/^!s[&c!s[,i211bn0112101!#:'$pB2121!#4Z-!wP'7Q10Q1[!#=S0Z!#9x3ZO1O1S2m!#9u'n!#@,,2n!#A&02m!#9i%o!sK/o!sK+Z!#;p12p!#9q&p!#8}2q!#3C$0!#3C2Q!s@%t!s@'!yD+qO!#@6+e!ug/g004iS2r!sX$!s{;!sD+!t#5!sA+!t''i221s!yL$2o").
Qed.

Lemma ss_proj : forall s v, ds_pending (set_status s v) = ds_pending s /\ ds_pending_out (set_status s v) = ds_pending_out s
  /\ ds_bi_valid (set_status s v) = ds_bi_valid s /\ ds_pending_buf_size (set_status s v) = ds_pending_buf_size s
  /\ arr_len (ds_pending_buf (set_status s v)) = arr_len (ds_pending_buf s) /\ ds_strm (set_status s v) = ds_strm s
  /\ ds_status (set_status s v) = v.
Proof. intros [] v; repeat split; reflexivity. Qed.

Lemma fp_status : forall s, ds_status (flush_pending s) = ds_status s.
Proof.
  (*     (        ): bi_flush's status first, then only flush_pending's two state-level tests (each branch's status
     is bi_flush's by conversion through the setters) *)
  intros s. unfold flush_pending, tr_flush_bits. cbv zeta.
  assert (B : ds_status (bi_flush s) = ds_status s)
    by (unfold bi_flush, put_short, put_byte; destruct (_ =? 16); [|destruct (8 <=? _)]; reflexivity).
  set (t := bi_flush s) in *. clearbody t.
  destruct (_ =? 0); [exact B|]. destruct (_ =? 0); exact B.
Qed.

(** r16: the status (and gzindex) through the front's early returns and the trailer *)
Lemma st_slf : forall s v, ds_status (set_last_flush s v) = ds_status s. Proof. intros [] v; reflexivity. Qed.
Lemma st_strm : forall s v, ds_status (set_strm s v) = ds_status s. Proof. intros [] v; reflexivity. Qed.
Lemma gz_strm : forall s v, ds_gzindex (set_strm s v) = ds_gzindex s. Proof. intros [] v; reflexivity. Qed.
Lemma st_wrap : forall s v, ds_status (set_wrap s v) = ds_status s. Proof. intros [] v; reflexivity. Qed.
Lemma st_pb : forall s c, ds_status (put_byte s c) = ds_status s. Proof. intros [] c; reflexivity. Qed.
Lemma st_puts : forall cs s, ds_status (puts s cs) = ds_status s.
Proof. induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH. apply st_pb. Qed.

Lemma f1_ret_keep : forall s f a c, f1_spec s f = Some (a, c) -> ds_status a = ds_status s /\ ds_gzindex a = ds_gzindex s.
Proof.
  intros s f a c. unfold f1_spec, err_return. ifs; cbv beta iota; intros E; try discriminate; injection E as <- _;
    split; first [reflexivity | apply st_strm | apply gz_strm].
Qed.
Lemma f2_ret_status : forall s f a c, f2_spec s f = F2Ret a c -> ds_status a = ds_status s.
Proof.
  intros s f a c. unfold f2_spec, err_return. cbv zeta. ifs; cbv beta iota; intros E; try discriminate; injection E; intros _ <-;
    repeat first [rewrite st_slf | rewrite fp_status | rewrite st_strm]; reflexivity.
Qed.

Lemma f3g_busy : forall gzh s, ds_status s = BUSY_STATE -> f3g_spec gzh s = (s, None).
Proof. intros gzh s S. apply f3g_other; rewrite S; sne. Qed.

Lemma f3g_init0 : forall gzh s, ds_status s = INIT_STATE -> ds_wrap s = 0 ->
  f3g_spec gzh s = (set_status s BUSY_STATE, None).
Proof.
  intros gzh s S W. unfold f3g_spec. cbv zeta. rewrite S, W, Z.eqb_refl. cbn [andb Z.eqb]. cbv beta iota.
  rewrite pj_status_status. change (BUSY_STATE =? INIT_STATE) with false. change (BUSY_STATE =? GZIP_STATE) with false.
  cbv beta iota. apply from_extra_busy. reflexivity.
Qed.

Lemma f3g_zlib : forall gzh s, ds_status s = INIT_STATE -> ds_wrap s <> 0 -> f3g_spec gzh s = deflate_zlib_header s.
Proof.
  intros gzh s S W.
  assert (ZS : ds_status (fst (deflate_zlib_header s)) = BUSY_STATE).
  { rewrite deflate_zlib_header_spec. cbv zeta. pose proof (zs3_keep s) as (_ & _ & Zs).
    destruct (negb (ds_pending (flush_pending (zlib_s3_spec s)) =? 0)); cbn [fst];
      rewrite ?pj_status_last_flush, fp_status; exact Zs. }
  unfold f3g_spec. cbv zeta. rewrite S, (proj2 (Z.eqb_neq (ds_wrap s) 0) W), Z.eqb_refl. cbn [andb]. cbv beta iota.
  rewrite S, Z.eqb_refl. cbv beta iota.
  destruct (deflate_zlib_header s) as [t [rc|]]; cbv beta iota; [reflexivity|].
  cbn [fst] in ZS. rewrite ZS. change (BUSY_STATE =? GZIP_STATE) with false. cbv beta iota. apply from_extra_busy. exact ZS.
Qed.

Lemma f3g_gzip : forall gzh s, ds_status s = GZIP_STATE -> f3g_spec gzh s = hdr_g gzh s.
Proof.
  intros gzh s S. unfold f3g_spec, hdr_g, from_extra, from_name, from_comment. cbv zeta.
  assert (I0 : (ds_status s =? INIT_STATE) = false) by (rewrite S; reflexivity).
  assert (G0 : (ds_status s =? GZIP_STATE) = true) by (rewrite S; reflexivity).
  rewrite I0. cbv beta iota delta [andb]. rewrite I0, G0. cbv beta iota. reflexivity.
Qed.

(** past INIT_STATE the header pass is S6.1's hdr_g: from GZIP_STATE, or from the header state an earlier call
    returned in (EXTRA / NAME / COMMENT / HCRC), or a no-op at BUSY_STATE *)
Lemma f3g_hdr : forall gzh s, ds_status s <> INIT_STATE -> f3g_spec gzh s = hdr_g gzh s.
Proof.
  intros gzh s I. destruct (Z.eqb_spec (ds_status s) GZIP_STATE) as [G | G]; [exact (f3g_gzip gzh s G)|].
  unfold f3g_spec, hdr_g, from_extra, from_name, from_comment. cbv zeta.
  assert (I0 : (ds_status s =? INIT_STATE) = false) by (apply Z.eqb_neq; exact I).
  assert (G0 : (ds_status s =? GZIP_STATE) = false) by (apply Z.eqb_neq; exact G).
  rewrite I0. cbv beta iota delta [andb]. rewrite I0, G0. cbv beta iota. reflexivity.
Qed.

Lemma f3g_twin : forall gzh hb a1 a2, DRELh hb a1 a2 -> GZE a1 a2 -> gzp gzh a1 ->
  ds_pending a1 = 0 -> ds_pending_out a1 = 0 -> 0 <= ds_bi_valid a1 <= 16
  -> ds_pending_buf_size a1 = arr_len (ds_pending_buf a1) -> 16 <= ds_pending_buf_size a1
  -> ds_pending_buf_size a1 + 4 < 2 ^ 32 -> 0 <= cs_avail_out (ds_strm a1)
  -> (ds_status a1 <> BUSY_STATE -> ds_bi_valid a1 < 8)
  -> RefDeflateEnd1.dstatus_ok (ds_status a1) -> ds_status a1 <> FINISH_STATE
  -> F3R hb (f3g_spec gzh a1) (f3g_spec gzh a2).
Proof.
  intros gzh hb a1 a2 DR GE GP P0 PO0 Hb Lz Lz16 Lzw Lo Hbi DS NF.
  pose proof (dr_ctl _ _ _ DR) as (Es & Ep & Epo & Elf & Eb & Em & Ew & El & Est & Ez & Eh).
  destruct (Z.eqb_spec (ds_status a1) INIT_STATE) as [S | SI];
    [| destruct (Z.eqb_spec (ds_status a1) BUSY_STATE) as [S | SB0]].
  - (* INIT_STATE *)
    pose proof (Hbi ltac:(rewrite S; sne)) as Hb8.
    destruct (Z.eqb_spec (ds_wrap a1) 0) as [W0 | W0].
    + rewrite (f3g_init0 gzh a1 S W0), (f3g_init0 gzh a2 ltac:(congruence) ltac:(congruence)). cbn [F3R].
      split; [apply set_status_relh; exact DR|]. unfold FO.
      pose proof (ss_proj a1 BUSY_STATE) as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
      rewrite X1, X2, X3, X4, X5, X6, X7. repeat split; try lia; left; reflexivity.
    + rewrite (f3g_zlib gzh a1 S W0), (f3g_zlib gzh a2 ltac:(congruence) ltac:(congruence)).
      rewrite !deflate_zlib_header_spec. cbv zeta.
      destruct (zlib_s3_rel hb a1 a2 DR P0 PO0 ltac:(lia)) as (DZ & Zp & Zpo & Zlen & Zo & _).
      pose proof (zs3_keep a1) as (Zb & Zz & Zs).
      set (z1 := zlib_s3_spec a1) in *. set (z2 := zlib_s3_spec a2) in *. clearbody z1 z2.
      assert (DF : DRELh hb (flush_pending z1) (flush_pending z2)).
      { apply flush_pending_relG; [exact DZ | lia | lia | lia | rewrite Zpo, Zlen, <- Lz; lia | lia
                                   | unfold POB; rewrite Zpo; intros C; contradiction]. }
      pose proof (dr_ctl _ _ _ DF) as (_ & Ep3 & _).
      pose proof (flush_pending_counts z1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
      pose proof (fp_keep z1) as (_ & Kz & _). pose proof (fp_len z1) as Kl. pose proof (fp_status z1) as Ks.
      pose proof (fp_po0 z1 ltac:(lia) ltac:(lia) ltac:(intros; exact Zpo)) as PZ.
      rewrite Ep3.
      destruct (Z.eqb_spec (ds_pending (flush_pending z1)) 0) as [F0 | F0]; cbn [negb]; cbv beta iota; cbn [F3R].
      * split; [exact DF|]. pose proof (PZ F0). unfold FO. cbv zeta in Q2. repeat split; try lia; try (left; congruence).
      * split; [reflexivity|]. split; [apply set_last_flush_relh; exact DF|].
        pose proof (slf_proj (flush_pending z1) (-1)) as (Up & Upo & _). rewrite Up, Upo. split; [exact PZ|].
        apply gze_of_busy. left. rewrite st_slf, Ks. exact Zs.
  - (* BUSY_STATE: no header *)
    rewrite (f3g_busy gzh a1 S), (f3g_busy gzh a2 ltac:(congruence)). cbn [F3R].
    split; [exact DR|]. unfold FO. repeat split; try lia; try (left; exact S).
  - (* GZIP_STATE (S6.1) or a header state an earlier call returned in: the rest of hdr_g *)
    rewrite (f3g_hdr gzh a1 SI), (f3g_hdr gzh a2 ltac:(congruence)).
    assert (GH : GHR a1) by (unfold GHR; specialize (Hbi SB0); repeat split; lia).
    pose proof (hdr_g_rel gzh hb a1 a2 DR GE GH PO0 (fun _ => P0)) as (Er & DRr & GEr & GHr & SFr & POr).
    assert (AC : acc a1) by (unfold acc; repeat split; lia).
    pose proof (f3g_acc gzh a1) as FA. rewrite (f3g_hdr gzh a1 SI) in FA.
    destruct (hdr_g gzh a1) as [b1 [c1|]]; destruct (hdr_g gzh a2) as [b2 [c2|]]; cbn [fst snd F3R] in *;
      try discriminate.
    + injection Er as ->. destruct GHr as (_ & _ & _ & _ & _ & _ & _ & GP0). split; [reflexivity|]. split; [assumption|].
      split; [assumption | exact GEr].
    + destruct (FA b1 AC P0 GP DS NF eq_refl) as (_ & SB & _ & PB).
      destruct GHr as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
      split; [exact DRr|]. unfold FO. repeat split; try lia; try (left; exact SB).
Qed.

(* ===================================================================== *)
(** ** The front twin *)
(* ===================================================================== *)

Definition FR (hb : Z) (o1 o2 : front_out) : Prop :=
  match o1, o2 with
  | FrontRet a1 c1, FrontRet a2 c2 => c2 = c1 /\ DRELh hb a1 a2 /\ (ds_pending a1 = 0 -> ds_pending_out a1 = 0) /\ GZE a1 a2
  | FrontBlocks a1, FrontBlocks a2 => DRELh hb a1 a2 /\ FO a1
  | FrontIdle a1, FrontIdle a2 => DRELh hb a1 a2 /\ FO a1
  | _, _ => False
  end.

Lemma boi_twin : forall hb a1 a2 f, DRELh hb a1 a2 -> FO a1 -> FR hb (blocks_or_idle a1 f) (blocks_or_idle a2 f).
Proof.
  intros hb a1 a2 f DR F. pose proof (dr_ctl _ _ _ DR) as (Es & _ & _ & _ & _ & Em & _ & El & _).
  assert (BC : blocks_cond a2 f = blocks_cond a1 f) by (unfold blocks_cond; rewrite Es, Em, El; reflexivity).
  unfold blocks_or_idle. rewrite BC.
  destruct (blocks_cond a1 f); [cbn [FR]; exact (conj DR F)|].
  destruct (f =? Z_NO_FLUSH); cbn [FR]; [| exact (conj DR F)].
  destruct F as (_ & Fpo & _ & _ & _ & _ & Fs). split; [reflexivity|]. split; [exact DR|].
  split; [intros; exact Fpo | apply gze_of_busy; exact Fs].
Qed.

(** f2 (the last-flush update, the pending flush, its error returns) keeps gzindex, on either twin *)
Lemma f2_gzindex : forall s f, ds_gzindex (f2_st (f2_spec s f)) = ds_gzindex s.
Proof.
  intros s f.
  assert (L : forall t v, ds_gzindex (set_last_flush t v) = ds_gzindex t) by (intros [] v; reflexivity).
  assert (M : forall t c, ds_gzindex (set_strm t c) = ds_gzindex t) by (intros [] c; reflexivity).
  unfold f2_spec, err_return. cbv zeta. ifs; cbv beta iota; cbn [f2_st];
    rewrite ?M, ?L, ?flush_pending_gzindex, ?L; reflexivity.
Qed.

(** the twins agree on gzindex where the header pass reads it, and the first twin's gzindex is in range there ([gzp]):
    from the call's caller, since DRELh does not relate gzindex *)
Theorem front_twin : forall gzh hb s1 s2 f, DRELh hb s1 s2 -> GZE s1 s2 -> gzp gzh s1 -> LF s1 ->
  FR hb (front_spec_g gzh s1 f) (front_spec_g gzh s2 f).
Proof.
  intros gzh hb s1 s2 f DR GE G L. unfold front_spec_g.
  pose proof (f1_twin hb s1 s2 f DR) as T1.
  pose proof L as (Lpo & Lp & Lpp & Lz & Lz16 & Lzw & Lb & Lpop & Lpob & Lpo0 & Lo & Lib).
  destruct (f1_spec s1 f) as [[a1 c1]|] eqn:F1; destruct (f1_spec s2 f) as [[a2 c2]|] eqn:F2; try contradiction.
  - destruct T1 as [-> DA]. cbn [FR]. split; [reflexivity|]. split; [exact DA|].
    pose proof (f1_ret_keep _ _ _ _ F1) as (K1s & K1g). pose proof (f1_ret_keep _ _ _ _ F2) as (_ & K2g).
    split; [| exact (gze_keep s1 s2 a1 a2 K1s K1g K2g GE)].
    revert F1. unfold f1_spec, err_return. ifs; intros F1; first [discriminate | injection F1 as <- <-; cbn; exact Lpo0].
  - assert (CK : deflateStateCheck s1 = false).
    { revert F1. unfold f1_spec. destruct (deflateStateCheck s1); [discriminate | reflexivity]. }
    apply RefDeflateEnd1.deflateStateCheck_ok in CK.
    pose proof (f2_twin hb s1 s2 f DR L) as T2.
    pose proof (f2_gzindex s1 f) as X1. pose proof (f2_gzindex s2 f) as X2. pose proof (f2_ret_status s1 f) as RS.
    destruct (f2_spec s1 f) as [b1 d1 | b1 | b1]; destruct (f2_spec s2 f) as [b2 d2 | b2 | b2]; cbn [F2R f2_st] in T2, X1, X2;
      try contradiction.
    + destruct T2 as (-> & DB & PB). cbn [FR]. split; [reflexivity|]. split; [exact DB|].
      split; [exact PB | exact (gze_keep s1 s2 b1 b2 (RS b1 d1 eq_refl) X1 X2 GE)].
    + destruct T2 as (DB & (Bp & Bpo & Bb & Bb8 & Bs & Bi & Bl & Bg & Bt & Bh & Bw & Bz & Blen & Bo) & NF).
      assert (GB : GZE b1 b2).
      { unfold GZE in *. rewrite Bs, X2, Bg. exact GE. }
      assert (PB : gzp gzh b1) by (unfold gzp in *; rewrite Bs, Bg; exact G).
      (*     (        ): f3g_twin's premises proved one sentence each (the same goals, the same context) *)
      assert (R30Z1 : ds_pending_buf_size b1 = arr_len (ds_pending_buf b1)) by lia.
      assert (R30Z2 : 16 <= ds_pending_buf_size b1) by lia.
      assert (R30Z3 : ds_pending_buf_size b1 + 4 < 2 ^ 32) by lia.
      assert (R30Z4 : ds_status b1 <> BUSY_STATE -> ds_bi_valid b1 < 8)
        by (intros X; destruct Bb8 as [Y | Y]; [exact Y|]; rewrite Y; apply Lib;
            first [ (clear - X Bs CK NF; unfold RefDeflateEnd1.dstatus_ok in CK; sne)   (* sne over the facts it needs *)
                  | (unfold RefDeflateEnd1.dstatus_ok in CK; sne) ]).
      assert (R30Z5 : RefDeflateEnd1.dstatus_ok (ds_status b1)) by (rewrite Bs; exact CK).
      pose proof (f3g_twin gzh hb b1 b2 DB GB PB Bp Bpo Bb R30Z1 R30Z2 R30Z3 Bo R30Z4 R30Z5 NF) as T3.
      clear R30Z1 R30Z2 R30Z3 R30Z4 R30Z5.
      destruct (f3g_spec gzh b1) as [e1 [g1|]]; destruct (f3g_spec gzh b2) as [e2 [g2|]]; cbn [F3R] in T3;
        try contradiction.
      * destruct T3 as (-> & DE & PE & GE3). cbn [FR]. split; [reflexivity|]. split; [exact DE|]. split; [exact PE | exact GE3].
      * destruct T3 as (DE & FE). apply boi_twin; assumption.
    + destruct T2 as (DB & (Bp & Bpo & Bb & Bb8 & Bs & Bi & Bl & Bg & Bt & Bh & Bw & Bz & Blen & Bo) & FI).
      apply boi_twin; [exact DB|]. unfold FO. repeat split; try lia; try (right; exact FI).
Qed.

(* ===================================================================== *)
(** ** The tail twin (core_tail: the trailer) *)
(* ===================================================================== *)

Lemma puts_kp : forall cs s, ds_bi_valid (puts s cs) = ds_bi_valid s /\ ds_wrap (puts s cs) = ds_wrap s
  /\ ds_pending_buf_size (puts s cs) = ds_pending_buf_size s.
Proof.
  induction cs as [|c r IH]; intros s; [repeat split; reflexivity|]. cbn [puts].
  destruct (IH (put_byte s c)) as (A & B & C). rewrite A, B, C, pb_bi, pb_wrap, pb_size. repeat split; reflexivity.
Qed.

Lemma sw_proj : forall s v, ds_pending (set_wrap s v) = ds_pending s /\ ds_pending_out (set_wrap s v) = ds_pending_out s.
Proof. intros [] v; split; reflexivity. Qed.

(** the trailer's bytes, the flush and the wrap negation keep the twins related *)
Lemma trailer_tail : forall hb a1 a2 L, DRELh hb a1 a2 -> ds_pending a1 = 0 -> ds_pending_out a1 = 0 ->
  0 <= ds_bi_valid a1 <= 16 -> ds_pending_buf_size a1 = arr_len (ds_pending_buf a1) -> 16 <= ds_pending_buf_size a1 ->
  0 <= cs_avail_out (ds_strm a1) -> zlength L <= 8 ->
  let x1 := flush_pending (puts a1 L) in let x2 := flush_pending (puts a2 L) in
  let y1 := if 0 <? ds_wrap x1 then set_wrap x1 (- ds_wrap x1) else x1 in
  let y2 := if 0 <? ds_wrap x2 then set_wrap x2 (- ds_wrap x2) else x2 in
  (if negb (ds_pending y2 =? 0) then Z_OK else Z_STREAM_END) = (if negb (ds_pending y1 =? 0) then Z_OK else Z_STREAM_END)
  /\ DRELh hb y1 y2 /\ (ds_pending y1 = 0 -> ds_pending_out y1 = 0).
Proof.
  intros hb a1 a2 L DR P0 PO0 Hb Lz Lz16 Lo LL. cbv zeta.
  pose proof (zlength_nonneg L) as L0.
  assert (POa : PO a1) by (unfold PO; split; [exact PO0 | lia]).
  destruct (puts_rel L hb a1 a2 DR POa ltac:(lia)) as (DP & (Ppo & Pp) & PP & HP).
  pose proof (puts_kp L a1) as (Kb & Kw & Kz).
  unfold HF in HP. injection HP as Hpo Hlen Hstrm Hsf.
  assert (DF : DRELh hb (flush_pending (puts a1 L)) (flush_pending (puts a2 L))).
  { apply flush_pending_relG; [exact DP | lia | lia | lia | rewrite Ppo, PP, Hlen, Kb; lia | rewrite Hstrm; lia
                               | unfold POB; rewrite Ppo; intros C; contradiction]. }
  pose proof (fp_po0 (puts a1 L) ltac:(lia) ltac:(lia) ltac:(intros; exact Ppo)) as PZ.
  pose proof (dr_ctl _ _ _ DF) as (_ & Ep & _ & _ & _ & _ & Ew & _).
  set (x1 := flush_pending (puts a1 L)) in *. set (x2 := flush_pending (puts a2 L)) in *. clearbody x1 x2.
  rewrite Ew. destruct (0 <? ds_wrap x1).
  - pose proof (sw_proj x1 (- ds_wrap x1)) as (S1 & S2). pose proof (sw_proj x2 (- ds_wrap x1)) as (S3 & _).
    rewrite S1, S2, S3, Ep. split; [reflexivity|]. split; [apply set_wrap_relh; exact DF | exact PZ].
  - rewrite Ep. split; [reflexivity|]. split; [exact DF | exact PZ].
Qed.

(** r16: the trailer keeps the status *)
Lemma tail_status : forall s f, ds_status (fst (core_tail s f)) = ds_status s.
Proof.
  intros s f. unfold core_tail. ifs; [reflexivity | reflexivity |]. rewrite trailer_puts. cbv zeta.
  ifs; cbn [fst]; repeat first [rewrite st_wrap | rewrite fp_status | rewrite st_puts]; reflexivity.
Qed.

Lemma tail_twin : forall hb a1 a2 f, DRELh hb a1 a2 -> FO a1 ->
  snd (core_tail a2 f) = snd (core_tail a1 f) /\ DRELh hb (fst (core_tail a1 f)) (fst (core_tail a2 f))
  /\ (ds_pending (fst (core_tail a1 f)) = 0 -> ds_pending_out (fst (core_tail a1 f)) = 0).
Proof.
  intros hb a1 a2 f DR F. destruct F as (P0 & PO0 & Hb & Lz & Lz16 & Lo & _).
  pose proof (dr_ctl _ _ _ DR) as (_ & _ & _ & _ & _ & Em & Ew & _).
  unfold core_tail. rewrite Ew.
  destruct (negb (f =? Z_FINISH)); [cbn; split; [reflexivity|]; split; [exact DR | intros; exact PO0]|].
  destruct (ds_wrap a1 <=? 0); [cbn; split; [reflexivity|]; split; [exact DR | intros; exact PO0]|].
  rewrite !trailer_puts. cbv zeta. rewrite Em, Ew.
  destruct (ds_wrap a1 =? 2); cbn [fst snd];
    match goal with |- context [puts a1 ?L] =>
      pose proof (trailer_tail hb a1 a2 L DR P0 PO0 Hb Lz Lz16 Lo ltac:(cbv; congruence)) as T; cbv zeta in T; exact T
    end.
Qed.

(* ===================================================================== *)
(** ** The bad-window path of DEQ_DEFLATE *)
(* ===================================================================== *)

(** DEQs's other conjuncts carry over a step that keeps the window fields on both twins *)
Lemma deqs_frame : forall s1 s2 t1 t2, DEQs s1 s2 -> DREL t1 t2 -> wproj t1 = wproj s1 -> wproj t2 = wproj s2 ->
  (ds_pending t1 = 0 -> ds_pending_out t1 = 0) -> GZE t1 t2 -> DEQs t1 t2.
Proof.
  intros s1 s2 t1 t2 (DR & HZ0 & PO & BS & LK & DC & HW & _) DT W1 W2 P G.
  unfold wproj in W1, W2.
  injection W1 as Wwin Wprev Whead Wss Wlk Wbs Whw Wma Wlv Wws Whs Wins.
  injection W2 as Vwin Vprev Vhead Vss Vlk Vbs Vhw Vma Vlv Vws Vhs Vins.
  unfold DEQs. split; [exact DT|]. split.
  - (* zlib 1.4 (the HZ restatement): the pair reads fields wproj holds *)
    apply (HZ14_by s1 s2 t1 t2 HZ0); [unfold hz14f; congruence | exact Vprev].
  - split; [exact P|]. rewrite Wbs, Wss, Wlk, Whw. unfold dcells in *. rewrite Wwin, Wprev, Whead, Wws, Whs.
    split; [exact BS|]. split; [exact LK|]. split; [exact DC|]. split; [exact HW | exact (proj1 (gze_deq_gze t1 t2) G)].
Qed.

Lemma wb_strm : forall s st, dslp_window_bad (set_strm s st) = dslp_window_bad s.
Proof. intros [] st; reflexivity. Qed.
Lemma guard_strm : forall gzh s st ai ao f, dslp_deflate_bad gzh (set_strm s st) ai ao f = dslp_deflate_bad gzh s ai ao f.
Proof. intros gzh [] st ai ao f; reflexivity. Qed.
Lemma gzp_strm : forall gzh s st, gzp gzh (set_strm s st) <-> gzp gzh s.
Proof. intros gzh [] st; reflexivity. Qed.
Lemma gze_strm : forall s1 s2 st, GZE (set_strm s1 st) (set_strm s2 st) <-> GZE s1 s2.
Proof. intros [] [] st; reflexivity. Qed.

(** DEQ_DEFLATE when the 14x guard lets a call with a bad window through: the call returns before any compressor,
    so the twins stay related and the window fields stay as they were.  [GZE]: the twins' gzindex agrees in the
    header states that read it (a call can enter mid-header, E15) *)
Theorem deq_deflate_badwin : forall gzh ds1 ds2 zc f,
  DEQs ds1 ds2 -> GZE ds1 ds2 -> LF (set_strm ds1 (cstrm_of_call zc)) -> gzp gzh ds1 -> dslp_window_bad ds1 = true ->
  dslp_deflate_bad gzh ds1 (zlength (zc_input zc)) (zc_avail_out zc) f = false ->
  snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
  /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DQ GZ L G W B.
  unfold deflate_gm. cbv zeta.
  set (st := cstrm_of_call zc) in *.
  assert (DS : DREL (set_strm ds1 st) (set_strm ds2 st)) by (apply set_strm_relh; exact (proj1 DQ)).
  pose proof (wp_strm ds1 st) as WS1. pose proof (wp_strm ds2 st) as WS2.
  set (s1 := set_strm ds1 st) in *. set (s2 := set_strm ds2 st) in *.
  assert (W1 : dslp_window_bad s1 = true) by (unfold s1; rewrite wb_strm; exact W).
  assert (B1 : dslp_deflate_bad gzh s1 (cs_avail_in (ds_strm s1)) (cs_avail_out (ds_strm s1)) f = false)
    by (unfold s1; rewrite guard_strm; exact B).
  assert (G1 : gzp gzh s1) by (unfold s1; apply gzp_strm; exact G).
  assert (GZ1 : GZE s1 s2) by (unfold s1, s2; apply gze_strm; exact GZ).
  assert (A1 : acc s1) by (destruct L as (Lpo & Lp & Lpp & Lz & Lz16 & Lzw & Lb & _ & _ & _ & Lo & _);
                           unfold acc; repeat split; lia).
  clearbody s1 s2.
  rewrite !deflate_core_g_front.
  pose proof (front_twin gzh 0 s1 s2 f DS GZ1 G1 L) as T.
  pose proof (wk_front gzh s1 f) as WF1. pose proof (wk_front gzh s2 f) as WF2.
  pose proof (guard_no_blocks gzh s1 f) as NB.
  destruct (front_spec_g gzh s1 f) as [a1 c1 | a1 | a1] eqn:F1;
    destruct (front_spec_g gzh s2 f) as [a2 c2 | a2 | a2]; cbn [FR fo_st] in T, WF1, WF2; try contradiction.
  - destruct T as (-> & DA & PA & GA). cbn [fst snd].
    pose proof (dr_ctl _ _ _ DA) as (_ & _ & _ & _ & _ & Em & _). rewrite Em. split; [reflexivity|].
    apply (deqs_frame ds1 ds2 a1 a2 DQ DA); [congruence | congruence | exact PA | exact GA].
  - exfalso. exact (NB a1 A1 G1 W1 B1 eq_refl).
  - destruct T as (DA & FA). pose proof (tail_twin 0 a1 a2 f DA FA) as (E & DT & PT).
    pose proof (wk_tail a1 f) as WT1. pose proof (wk_tail a2 f) as WT2. unfold wkeep in WT1, WT2.
    pose proof (tail_status a1 f) as TS1. pose proof FA as (_ & _ & _ & _ & _ & _ & FS).
    destruct (core_tail a1 f) as [b1 r1]; destruct (core_tail a2 f) as [b2 r2]; cbn [fst snd] in *.
    pose proof (dr_ctl _ _ _ DT) as (_ & _ & _ & _ & _ & Em & _). rewrite Em, E. split; [reflexivity|].
    apply (deqs_frame ds1 ds2 b1 b2 DQ DT); [congruence | congruence | exact PT | apply gze_of_busy; rewrite TS1; exact FS].
Qed.

