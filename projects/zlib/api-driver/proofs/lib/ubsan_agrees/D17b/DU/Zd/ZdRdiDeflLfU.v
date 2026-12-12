(*              (the RDI text's deflate() row, LF2',           ): a deflate() result with last_flush = -2 is the
   input up to its stream: only f1's early returns leave last_flush alone. f2 sets it to the call's flush (>= 0), and
   every later write is -1 (the header states, the blocks and the tail return through `s->last_flush = -1`); the
   compress functions keep it (ZdLfKeepU,        's lvk frame with last_flush). So LF2', a fact of the fields
   [lff] guarded by last_flush = -2, carries across deflate() from the input. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdLfKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdRdiDeflLfU () := KReplay.lz_vm "##_OI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t#g<DeflateState=d!s3%_state00C56Stdlib6ZArith6BinInt1Z3eqbC!tLs9ds_gzheadK47Corelib7Numbers7BinNums1Z01I!sD+4Init9Datatypes4bool00!sF25Logic2or!s@;eq!s@/!t@60!uat=ds_last_flushC!uG;3fst!ud<6option!uL4!v--prod00!t,<4neg!x5u:ds_pending!t&g9!t&&Lz=!vK$!t&o!u-1set!{_$us!t&t8put_byte!t$u!u+%rm!v-ucset_adler!t&t7ds!u'l!y7,:crc32_init!#3H?2!sD=8positive01!sKG3!sKG2!xcuds_level!#3@<orb!#7d<le!~Uh6ZIface>Z_HUFFMAN_ONLY!udt;!yC%ategy!uJ>t!#4yt7OS_CODE!|juBUSY_STATEK!#7d@1!tJt>set!#9s,!|8@3K!#9tB1!y_n4Z_OK!t@D!|]u;set_gzindex!t'g!#C3'8gzh_hcrc!#5>nGz;crc!#;M&!#>;<list!#@Ih!#ES-h_extra!}>=add!vbutext!s|uname!s|p;gzh_comment!v@<4lan!vAwime!tB<6shiftr!tDp6gzh_os!szp=!yw+_len!~GuEXTRA!#6v7!#J&+1C;!tEU4D17b2DU2Zd<ZdRdiDeflLfU@lf_!#F5/K!}fA2I4!x1&9micromega:ZM!s1';!xF%!tc$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N1!wDB!sr76VarMap1!wb9!sD,!wT75Tauto8GFormula08I!v1C7!sQ'0C!su;5eKind!#8F<uni!t\?4kind!u`8!t|34K!t|L1!x{>5PExpr!z@F3Op2!spG!x4>!ur$!uRG6!sJF3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!u2=bool01!sxA=!sx0C!zN<4find!{3@3!sD@!#5Zo3LFk!#A7pE!#]>&gzip!#^M%_g".
Local Open Scope Z_scope.

(** the fields LF2' reads, the status, and last_flush *)
Definition lff (s : deflate_state) :=
  (ds_strstart s, ds_block_start s, ds_lookahead s, ds_match_available s, ds_match_length s, ds_prev_length s,
   ds_last_flush s, ds_status s).

(** [LFk s t]: t keeps s's last_flush, or set it to -1 *)
Definition LFk (s t : deflate_state) : Prop := ds_last_flush t = ds_last_flush s \/ ds_last_flush t = -1.

Lemma LFk_trans : forall s t u, LFk s t -> LFk t u -> LFk s u.
Proof. unfold LFk. intros s t u [A|A] [B|B]; [left; congruence | right; exact B | right; congruence | right; exact B]. Qed.

Lemma lf_of : forall s t, lfk t = lfk s -> ds_last_flush t = ds_last_flush s.
Proof. intros s t H. unfold lfk in H. injection H as _ _ _ _ _ _ _ _ E. exact E. Qed.

Lemma lf_flush_pending : forall s, ds_last_flush (flush_pending s) = ds_last_flush s.
Proof. intros s. exact (lf_of _ _ (lfk_flush_pending s)). Qed.
Lemma lf_tr_align : forall s, ds_last_flush (tr_align s) = ds_last_flush s.
Proof. intros s. exact (lf_of _ _ (lfk_tr_align s)). Qed.
Lemma lf_tr_stored_block : forall s buf len last, ds_last_flush (tr_stored_block s buf len last) = ds_last_flush s.
Proof. intros. exact (lf_of _ _ (lfk_tr_stored_block s buf len last)). Qed.
Lemma lf_clear_hash : forall s, ds_last_flush (clear_hash s) = ds_last_flush s.
Proof. intros s. exact (lf_of _ _ (lfk_clear_hash s)). Qed.
Lemma lf_hcrc_update : forall gzh s beg, ds_last_flush (hcrc_update gzh s beg) = ds_last_flush s.
Proof. intros gzh s beg. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.
Lemma lf_puts : forall cs s, ds_last_flush (puts s cs) = ds_last_flush s.
Proof. induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH. reflexivity. Qed.

(** case splits on the STATE-valued ifs and option matches only (a value-valued if, e.g. a header byte, does not
    touch last_flush), then last_flush through the steps by syntactic matches: a failed [rewrite] of an open pattern
    unfolds its way through every subterm (the first cut timed out at 240 s) *)
Local Ltac lfcase := repeat (cbv beta iota; match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct b
        | (_ * _)%type => destruct b
        | f2_out => destruct b
        end end
  | |- context [match ?o with Some _ => ?x | None => _ end] =>
      lazymatch o with Some _ => fail | None => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct o
        | (_ * _)%type => destruct o
        | f2_out => destruct o
        end end
  end).
(** from the innermost step out: generalize each step with its last_flush equation (by its lemma, or by
    conversion when its argument is already a variable), so no check ever unfolds a nested step; then lia. A
    [change] / [rewrite] over the nested terms instead checks conversion through the trailer's 8-byte [puts] chain,
    whose unfolding is exponential (PrLh_lf_tail: the first step did not finish in 120 s) *)
Local Ltac lfgen T E := let H := fresh "L" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac lfg1 := match goal with
  | |- context [flush_pending ?x] => is_var x; lfgen (flush_pending x) (lf_flush_pending x)
  | |- context [puts ?x ?l] => is_var x; lfgen (puts x l) (lf_puts l x)
  | |- context [hcrc_update ?g ?x ?b] => is_var x; lfgen (hcrc_update g x b) (lf_hcrc_update g x b)
  | |- context [tr_align ?x] => is_var x; lfgen (tr_align x) (lf_tr_align x)
  | |- context [tr_stored_block ?x ?a ?b ?c] => is_var x; lfgen (tr_stored_block x a b c) (lf_tr_stored_block x a b c)
  | |- context [clear_hash ?x] => is_var x; lfgen (clear_hash x) (lf_clear_hash x)
  | |- context [set_last_flush ?x ?v] => is_var x;
      lfgen (set_last_flush x v) (eq_refl : ds_last_flush (set_last_flush x v) = v)
  | |- context [copy_extra ?g ?x ?n] => is_var x;
      lfgen (copy_extra g x n) (eq_refl : ds_last_flush (copy_extra g x n) = ds_last_flush x)
  | |- context [?F ?x ?v] => is_var x;
      lazymatch F with
      | set_status => idtac | set_strm => idtac | set_gzindex => idtac | set_pending => idtac
      | set_pending_buf => idtac | set_wrap => idtac | set_strstart => idtac | set_block_start => idtac
      | set_insert => idtac | put_byte => idtac | putShortMSB => idtac | crc_pending => idtac
      end;
      lfgen (F x v) (eq_refl : ds_last_flush (F x v) = ds_last_flush x)
  end.
Local Ltac lfgo := repeat lfg1; cbn [fst snd] in *; lia.

(** the front: f1's returns keep the fields; f2 leaves flush or -1 *)
Lemma f1_lff : forall s f a c, f1_spec s f = Some (a, c) -> lff a = lff s.
Proof.
  intros s f a c F1. revert F1. unfold f1_spec, err_return.
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end);
    intros F1; try discriminate F1; injection F1 as <- <-; reflexivity.
Qed.

Lemma lf_f2 : forall s f, ds_last_flush (ZdHdrpApiU.f2_st' (f2_spec s f)) = f \/
                          ds_last_flush (ZdHdrpApiU.f2_st' (f2_spec s f)) = -1.
Proof. intros s f. unfold f2_spec, err_return. cbv zeta. lfcase; cbn [ZdHdrpApiU.f2_st']; lfgo. Qed.

(** the header states *)
Lemma lf_zlib : forall s, LFk s (fst (deflate_zlib_header s)).
Proof. intros s. unfold deflate_zlib_header. cbv zeta. unfold LFk. lfcase; lfgo. Qed.

Lemma lf_gzg : forall gzh s, LFk s (fst (deflate_gzip_header_g gzh s)).
Proof. ltac2:(KReplay.run1z (kr_t_ZdRdiDeflLfU ()) [] "#&-tp%1p%2p%3p%4p%5p%6p'2g0000g001IS10g002jS11g003Gf0O1g004bS12O2S13g005@S14Q14g005`S15g006:S16g006TS17g0072S18g008QS19Q!sz$8nS1:Q17O1!sa%9PQ10Q!s9&O2S1;f0Q14Q1;g00:0S1<Q!tR$:NS1=g00;jS1>g00=FS1?g00>bS1@Q!s%=g00@<S1Af2g00AVS1Bg00C2S1Cf2!uJ$DKS1DO!uL$Eg00EdS1Fg00FBS1GQ!s%'g00FgS1HO1O1S1IO1S1JO1S1KO1S1LO2Q1F!sO+GLS1M!s4$M!s%'!s^&NO1S1OO1S1PO1!s$%S1Q!sd&!s>$RO2S1SQ12O2!s'7S1T!v:$7!v2%H1S1UQ1TO1S1V!tQ'!t3$WO1S1X!t$&!tO,Y!sd%g00IKS1Zg00IhS1[g00JES1\g00K_S1]!sy$O2g00M<S1^Q1VQ1YO2!su&!t/$_Q12n010!s#$20000!s40!sd&YS1`!s0$O2S1aO2O1S1bO1!uB$!wC$PNS1c!xo-g00PnS1dQ1bg00RNS1e!u3%2g00Rl!u2%SNO2S1fO4Q!sb0!sZ%T^S1g!yc%4!ta-101!sT3?g00U@S1h!v3$0Q!z$'V]S1if3!tu+S1jg00X3S1kQ1:g00YMS1l!sk&0g00YmS1m!sW%@!s%FAf3Q1BQ1C!sY%!z:&nQ!y^%!x}$!xu$og00[DS1pQ!s%,!xj%!tw&[aS1qf4!tw+!wd$H!s5$!wa1S1r!sa/Q1i!s\0Y!sW4O2!vE$!u['7Q1m!sX%_Q12i201xi211ln1011!sW$21012100S1s!sb3g00]7S1t!sg%RQ12!s]7u!s]6^MS1v!s]%!{+%!|1$wO1S1x!sm:yO2!yA$_fS1zg00`DS1{!si+!~-+K!}5,|O2S1}O2Q!sV$aZS1~Q!sY'RO2Q!sG$2!v0$zQ!sB-x!sB+1!sB4F!~Y-G!}3'22O1S23!s2%4!sd+5O2S26!~4+Q1UQ26O1S27Q!}w%!}j&Q1ZQ1[Q1\Q1]!sH$O2Q1^Q27!}Q+!}IE!uZ%b:S28!tw%!tP$9!s?'cNS2:!s?-;!uO+!s='!v/,<O2!{E:SQ!zp:Q1q!|d-!zk=2=!s\'j!zZK3!zZ'!y&62>!sX5t!sX%!zK:2?!sX5v!sX%!z6:2@!wI%zQ1{!sO%!vC$A!y0/3!v_1B!sB4!yh,C!sB3!yF-DO2S2E!yF1EO1S2F!yF?E!yF+F!yFQQ28!uG-GO2S2H!uw/112101S2I!#:C$2I!#6r2!}F%diS2JO2Q!#7A9O3O1S2KQ18f2O1O3Q16Q17Q2KQ!#8N&3O2f!#7I%Q1=Q1>Q1?!#6d?@Q1Af1!#6g%1O!#6g&!#6d22L!#<[<2M!w,1MO1S2N!w,?M!w,+N!w,P`O2Q!#;f%2O!|1+S2P!t3$4Q15!v0&18Q19!#:d/4Q!#Ah$!#:z0d!v@@o!uj>Q!uj1QO1S2R!uj?Q!uj+R!uj\S!xV+2Q!#=o52S!yOATQ1!zd$!yO,T!yO1g00fFS2U!va'!|?$VO2!sU'V!z8+S2WeS2XQ2W!tO$!w;&f0O1Q18f4!sI%YQ!sq,@f1!yj$O1S2Z!sx,ZQ18f1!sU%[eS2\Q2[!sx7!u+$S2]!sx3Q!sx%^!sx,^!sx-_eS2`Q2_Q10Q!sb5R!sb%a!sb,a!sb-beS2cQ2b!sb9!z7&d!sb,d!sb-eeS2fQ2e!sb'!s2S!t:1!y~,!}W%!yz;!tL$!yy$!sP'!y}I0!uB%g!uB,g!uB-heS2iQ2h!tj9`!sb%j!sb,j!sb-keS2lQ2k!sb4?f1!{;+m!sb,m!sb-neS2oQ2n!sb%g00f`S2p!uN%!~B+>!sT$1!s]-q!t:4df1!|E,O1S2r!t?,r!{f,S2seQ2s!z;5!sG'p-0!#BN$h=S2tg00h]S2ug00iIS2vg00j5S2w!sI%j^S2x!s1%kG!ss$!tO'S2yg00khS2z!sF%lQS2{g00m0S2|!sH%}O3Q!sE$Q2|O2S2~O3S30g00mOS3!#IZ$n;S32Q2u!~'%l!s0$g00n[S33Q17f!sL%o9S34!#JO&oWS35g010;S36!s;&10fS37g011ES38Q38g011eS39g012ES3:Q!sQ&Q37Q!sG$Q!sB%iS3;!u6$13TS3<!uY$HO2S3=g0147S3>g014^!uq0O4g015AS3?O7S3@Q1gQ38!tT$5aS3A!t9:6ES3B!sB7f3O6Q3@O7O8g016i!sJ,9O2S3Cg017Kf0f2!xz$4g018=S3D!xk&!s6$]f0f2O2Q3DO3dg019I!u#$2f1O3O4S3Ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__p!s4%6!yU%!yr%f0!ym,Q15f!zN&!zg-3O2pB1000pB1125!s+$6f!zY-2!{\%]!si%!s6$f1O3i277__arith!ta$7!#;Z>!#93-f1Q1fO4O3O1S3FQ18f\O!#8w+3F!th/ei283L12!uO$8i293d!s3&9Q1df2!xa,f0O2!tV$8i2:3L1!v&%:i2;3d!s3&;Q1>!u4$!sQ':i2<3L10!sD$<i2=3d!s3&=Q1?f!#;T$S3G!sW+<i2>2L9!sI$>i2?2d!s2%?Q1@f!#<0$S3H!sU+>i2@2L8!sI$@i2A2d!s2%A!sU&!#6m,2!#6m?2!#6m,2!#6mOS3I!t]+@i2B2L7!tQ$Bi2C2d!s2%C!t]&2O2S3J!sU+Bi2D2L6!sI$Di2E2d!s2%EQ!sK-Di2F2L5!s?$Fi2G2d!s2%G!sK/Fi2H2L4!s?$Hi2I2d!s2%I!sK/Hi2J2L3!s?$Ji2K2d!s2%K!sK/Ji2L2L!xp%Li2M2d!s2%M!u9&RO2S3K!sU+Li2N2L!xl%Ni2O2d!s2%O!sU&QO2S3L!sU+Ni2P2L!xp%Pi2Q2d!s2%Q!sU&LO2S3M!sU+Pi2R1L!sH$Ri2S1d!s1$SQ1n!sI+RQ!#@H'2YQ!#?Z'2]Q!#>l/!#><-!#=d^!#<+-!#;T-!#:|+Q!#:w%!#:\&!#32&!s%I2tQ2uQ2vQ2w!s5$!#90${!s%I|O1O1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO2S3Z!tG03XO2S3[!s:1WO2S3\!s:1VO2S3]!s:1UO2S3^!s:1TO2S3_!s:1SO2S3`!s:1!y|$a!s:1!ya$b!s:1PO2S3c!s:1OO2S3d!s:1NO2S3e!s:'}Q2~O3!s$;S3fQ31O2!wR4x!s+$yQ3ZO3!s:4[!s:6\!s:6]!s:6^!s:6_!s:6`!s:6a!s:6b!s:6c!s:6d!s:6eO3Q30!v:=g!v:%!#@?'!#@A-19hS3hQ17Q!s+03Q17f8O2f4!s2&<O2S3iO4f2!sI0:O2f6!s2&>O2O4S3jO4S3kf1!sw69O2f5!s2&=O2S3lO4S3mf3!sL0;O2S3nf7g01:FS3o!#Mh%O4O4Q!#B,%Q35!#?y6Q!#Ag8Q3;!t+$=Q3>Q!#Ac%MQ1IO1O2S3pO4Q3?O7!#AF&!t&Yp!t&-GQ22!t&%q!t&&S3r!t,aq!t,,23O2S3s!t$+t!t$as!u/0!#l}%!#aA$3u!u<%v!t:+w!t:av!wG0!t,'x!t,+y!t,ax!t,-WO2S3z!t$+{!t$az!t$-OO2S3|!t$+}!t$a|!t$-IO2S3~!t$'40!t$a~!yI-2O2S41!t$+2!t$`41!t$,3uO2S43!t$+4!t$a3!v+-NO2S45!t$+6!t$a5!{M1!#Or$47!t,+8!t,a7!#3a0!t,&9!t,+:!t,,A!x:V=Q3>Q!su-;Q!#NR9@O6O7O8!s$;Q3CQ3EpB212!#Bi$3!s+$!#EO$5i2T4__x!#Dk$Ti2U4__x!#EF$Ui2V4__x!sP%Vi2W4__x!#FT$Wi2X4__x!#G/$Xi2Y4__x!#Gl$Yi2Z4__x!#IY$Zi2[4__x!#J>$[i2\5__x!#J|%\i2]!s5$!#Ed$]i2^!s5$!t]%^i2_!s5$!t^%_i2`!s5$!t_%`!s+$6S4<!#CAP!#Ot%f=!#N$&f>f=O3S4=Q!s%D!#O?&f=f>O3fK!#P@,!s+k!#Q0&T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!#Q~$S4>!#R%3!#Y}'4?Q18f5!#R=$8!s,%;!s,%>!s,%A!s,%D!s,%G!s,%J!s,%M!s,%P!s,%S!s,%V!s,%Z!s,%2O1f1f4f7f:f=f@fCfFfIfLfOfRfUOL!zO$!#S=O!#eI&O3O1S4@Q18fY!#SB,4@!uT/AO2e!yC$:!s+$!#R\4!s=$<!s+$=Q!#RD-!s9$>!s+$?Q!#R--!s9$@!s+$AQ!#Ph-!s9$B!s+$C!#Nn-!s9%D!s+$!#PF0!s9$F!s+$!#P:0!s9$H!s+$!#P-0!s9$J!s+$!#Oz0!s9$!#NF$MQ!#Od-!s9$N!s+$OQ!#ON-!s9$P!s+$QQ!#O8-!s9$R!s+$!#O-0i2a1bn0112a01!#i`$!s?$a!#lxBQ2P!#ly42O!#j}AO!#j}?4BQ!#be&!xh'B!#Y+/!$#<+!{X$!#gi$4C!#nzD!$&n1Q!$&i&f0Q1k!#w$/0!$#h'@!s%FAf4!#rW%!sY$!$&@$4D!#rZ24E!#zI>5O!#zID4F!s\%f!$%|K!s|$!#zH8!sU5t!sU%!#zE94G!sX5v!sX%!#zE94H!#zE,!sO$|O2S4IO!#ye,!t@%O!#ye%4J!sB4!#zE'4K!sB3!#zE+4LO2S4!#v>04MO1S4!#v>>4!#v>'4N!#zET!uG,O!s:&:!s:+O!$$X,!uX0O!$$U:o!y21!$/g%f0!xW;sO2Q!$-D$y!s|%}O2Q20O2Q21O2Q25O2S4P!v/1PO1S4Q!v/?P!v/+Q!v/O29O2!#}<54R!#x8$4R!~E1!s<%!#}70!~Y%SQ!#vX14S!#}%2!$&\%!zF+O1S4T!zV0!~_Q!~W2f0!~I@!s%+Af5!~R&!xN$!~R&U!~R4V!~R?6O!~RFW!wP$!}01f!$,V<4XO!~76!t8$!~7;!t,4Q1v!sX%!~7;Z!~7-6!{Z&S4[O!}W-6!{]/S4\!sB4!~7,]!sB3!~7-^O2S4_!{-1_O1S4`!{-?_!{-+`!~7U!uG,a!s:&:!s:-bO!~:-!u[2cO!~=:!#8I14F!xB70!xB=dO2Q4GO2Q!#6Q%4IO2Q4JO2Q4KO2Q!#5U$e!vD1eO1S4f!vD?e!vD+f!vDO4O!~L7!$'`,!~87gQ!$$^&!~8'g!~83!v$&!#yh'4UO1S4hO!#y\&4hQ!#FP$O3S4ieS4jQ4iQ!$$s57!sI%k!#haH!#|w0!}c=B!}cGl!xG&_O!};6B!};?m!sX5v!sX%!};;nO!#A1%o!vA,o!#Ar'S4peQ4p!u\9!}o$E!{:&!sk%q!sk,q!sk-reS4sQ4r!sn<!}k$H!{n/!sv%t!sv,t!sv-ueS4vQ4u!svAK!#3#-!sv%w!sv,w!sv-xeS4yQ4x!svAN!#3[-!sv%z!sv,z!sv-{eS4|Q4{Q!#n35!t&328fT!vb0}!sz,}!sz-~eS50Q4~!sn<:fW!sn/51!sn+5!$&r,52eS53Q52!ub>2:!#N]$!wR054!sv,4!sv-5eS56Q55!sv4kf!#G~'57!sb,7!sb-8eS59Q58!sb4h!sb-:!sb,:!sb-;eS5<Q5;!sb4?f1Q2J!sb%=!sb,=!sb->eS5?Q5>Q!#r?U!s%+!#mt:!#rQ13YO1S5@O1S5AO1O2S5B!#k|4!sZ%5AO2S5C!sE<@O2S5DO3Q3gO3S5EO3S5FO3!#oS75B!s/'C!s/'DQ3fO3S5GO3S5H!s^'!#lw5Q!#lr5!#kY,@O2f8Q!#kQ'f4Q!#lz&jO4S5If1!sa<AO2f9!sa-5Q3lO4!#la+nf!sP'?O2O4S5J!#lWpPO2S5K!#lRf5K!s}-wO2S5L!s}hL!s}-JO2S5M!#`v&5N!t$aM!t$$!#oG&S5O!suD!#neD!#n,D!#m;D!#lVD!#kvD!#k>C!#j^D!#i~D!#iFD!#hfD!#h%D!#gDD!#fo<C!#fo@!#fuF!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`i2b5__x1!s}%bi2c!s5$!#gC$ci2d!s5$!#gD$!$+J$6!#74Y16!#f;$@!#f;'Af@O3S5PQ!s%M!#fD'@fAO3fQ!#fDu!#fV~!#fV-b!s+$c!s+$d!s+$6f0Q!#fN|Y!s,%\!s,%_!s,%f!s,%!#fc?fXf[f^OR!zC$!#fi,!#f:$eO1O3Q4AO2ei2e3L!#lQ%ei2f3d!s3&f!$9@$2JO2S5Q!#bo'ei2g3L!#m9%gi2h3d!s3&hQ1h!$74&5R!sW+g!sC$!#n[$9Q1k!sI+S!sI+!sC%!#gT'@f!#O,,[O!#Ai/S5T!#gn9!s]'2:fXO!#C8&S5U!#h+9!sU+8fU!sU-V!#hBR!t|-1{fO!#FK0S5W!#h`9!s]1LO!#Gz/S5X!#h~9!s]1I!v:3Y!#iD9!s]+{fF!uc-Z!#iZ9!sU%!#N,<CO!#N,D5[!#N,>!sh$!#N,95\!sX5v!sX%!#N,95]O2!$B#,!#k^|Af6!#\H%6O!#\H'5^!#kt+!sO$1f0!#S2-1nO1S5_!#GZ+_Q!$T\'5`eS5aQ5`!#S26!#SU$5b!#S2p@!x'Gc!x'&2!x'7@!x'?d!x'7@!x'?e!#Ly&f!vA,fQ!#Ju+geQ5g!#S2=!y0$!#Mf'!#W:+5h!sk-ieS5jQ5i!#QB@!|'$!#N^0k!sv,k!sv-leS5mQ5l!svA!}W$!#S2/5n!sv,n!sv-oeS5pQ5o!svAL!#S235!#Ur+5!#Ur,5reS5sQ5r!#S2IR!vb0!#Uv+5!#Uv,5ueS5vQ5!#Uv&!#Pr-!#PB-!#Oj^!#N,'5E!#N>15G!#MoC!$:o,mf3Q5JO4S5w!#LWg!#JN'!#E>B!#Iv~!#Iv~!#Iv~!#Iv~!#Iv~!#Iv&A!#IvB!#Ir~!#Ir2!s+$b!s+$!#IKU6!#IE$>!#IE'?f>O3S5xQ!s%G!#I?'>f?O3fMO2!#I3~!#I3y!#I#~!#I#'^O!#HqFON!y>$!#Hm3]!#Hm+!xW$!#Gc&!#HU,!#GY0!#H=,!#G;0!#H3,!#F};S!#8J'S5y!#F}`M!#F}2z!#F}G!vv$!#F}-{!#F}G!w\$!#F}-|!#F}DD!uc-}!#F}Y!y2$!#AxB~!#Ax>!sh$!#Ax96!$++5v!sX%!#Ax961!#F}~!#F}+4D!#Fg+i2i1o!tZ%i01!#sp'!sC$i!#}~aQ!%4qE!$&r4!w4$!$&YF6!$cG/Q62O1S63!#w3=6!$cL'63!$&YRQ2;O2Q!%-bK2=!u?%2>O2Q2?O2Q!%+>%2AO2Q2BO2Q2CO2Q2DO2S64!u?14O1S65!u??4!u?+5!u?PG!#yLT66Q!%&a166!$891!xT%!$+P_!$+ML!$'t14W!u0%4XO2Q4YO2Q!$%o%4[O2Q4\O2Q4]O2Q4^O2S67!w/17O1S68!w/?7!w/+8!#}UOaO2Q4bO2Q!$$>O!u-$!$#nF69!u?19O1S6:!u??9!u?+:!$#nj!yC7;Q!$#i16;!$#i9!$#@'!$#&c4l!{$&_O2Q4mO2Q!#}M'6!}f$!tW%<Q!#Lp'6=eQ6=!t#&!#|i-!#{}-!#{9-!#zM:!#yi-!#y,-!#xA-!#Mij!#Ml/H!#Ml2F!#MlB5If1Q!#M\j!#r'J!#qKD!#M~~!#M~~!#M~~!#M~~!#M~~!#M~&B!#pvD!#N$~!#N$=c!s+$!#pSX6!#N1$?!#N1'@f?O3S6>Q!s%J!#N4'?f@O3fOO!#pM~B!#pG~!#pG%!#pA~!#pA2cO!#NGFf[OP!y_$!#NI3b!#NI1!#o4$h!#NI-!#oG0!#NI,!#Nb1!#nw:!#na;!#nKT!#n,;!#mg;!#mI;!#m3L5[!#<6,5\O2Q!#kV~!#kV-!#k@9!#jo'!#jYc5c!#Fc,5dO2Q!#h|'6?!#>a+!{2$!#>a%@eQ6@!#=M&!#h@,!#gT-!#fh-!#e|:!#e@/!#>I8Q4<Q4>!|[~8!#v|$!$aFS!|I%Z!|I2!{o+Q!{o;R!{o;!#W=S!#Vw;!#VY;!#V;;!#U}L5~!yD-60O2Q!#TH~!#TH:!#TCj!#T@d!v&$!#T@GA!#K]0AO1S6B!#K]>A!#K]'B!#T@~!#T@%2O!#T@JC!u?1CO1S6D!u??C!u?+D!#T@j!#Mv6EQ!#T;2E!#T;/!$gGR!$eE:Q4C!#Zm72!yS+2H!$''%!%Zi&O!$'s,!%]//!wg;2L!z$1!#`'0!$g^+!#`';!sY&4C!$e@J!ss$!$e@L!sU$R!sUJv!sU%!#`i8!v<+{!sL%!vM/!s:'!vM/!s?0x!s?:!#ew-6F!zo1FO1S6G!zo?F!zo+G!$YuT!u;,S6!%`J66!%`J%6!%`J6!{?8JQ!#<i&!{?'J!{?`4Q1;Q13!s/'!%`sQ0!$+L%0O!%`s:6K!#8r,!s'1S6L!wS1LO1S6M!wS?L!wS+M!wSP!%^/,6N!|?-!$rM26N!$rM@6NQ!%u8JQ!%u30Q1if1!tH+S6O!#3=7!sH$!v{$6!#3=&!{n4!s:'!#3=B6K!#3=>!tZ,!#3=B6O!#3=J!sz$!#3=L!sU$!#3=L!sU$!#3=C1O!#3=41O!#3=9!sy%!s?:!#3=/!$n<06PO1S6!$n<>6!$n<'6Q!#3=T!u;,!#3:6!$nH%6!$nHE!sH1O3S6SO1S6TQ!$63$!#3K+!%f3/eg01:dS6Uf0Q6SO2S6VeQ!s&$Uf0!#3G0g01<4f1f0O2!%Tt%j1spB012ji2k3gzh!s3$ko").
Qed.

Lemma lf_xtrip : forall gzh s beg c, ds_last_flush (DeflateDeqGz.xtrip gzh s beg c) = ds_last_flush s.
Proof. intros. unfold DeflateDeqGz.xtrip. cbv zeta. lfgo. Qed.

Lemma lf_extra_loop : forall f gzh s beg lft, LFk s (ZdHdrpApiU.hel_st (extra_loop f gzh s beg lft)).
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [left; reflexivity |]. rewrite DeflateDeqGz.extra_loop_S.
  destruct (_ <? _); [| left; reflexivity].
  pose proof (lf_xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) as X.
  destruct (negb _); cbn [ZdHdrpApiU.hel_st].
  - right; reflexivity.
  - apply (LFk_trans _ (DeflateDeqGz.xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))));
      [left; exact X | apply IH].
Qed.

Lemma lf_str_pre : forall gzh s beg, LFk s (fst (fst (DeflateDeqGz.str_pre gzh s beg))).
Proof. intros. unfold DeflateDeqGz.str_pre, LFk. lfcase; lfgo. Qed.

Lemma lf_str_loop : forall f gzh str s beg, LFk s (ZdHdrpApiU.hsl_st (str_loop f gzh str s beg)).
Proof.
  induction f as [|f IH]; intros gzh str s beg; [left; reflexivity |]. rewrite DeflateDeqGz.str_loop_S.
  pose proof (lf_str_pre gzh s beg) as P.
  destruct (DeflateDeqGz.str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
  destruct c; [exact P |].
  destruct (_ =? 0); cbn [ZdHdrpApiU.hsl_st].
  - apply (LFk_trans _ a); [exact P | left; reflexivity].
  - apply (LFk_trans _ a); [exact P |].
    apply (LFk_trans _ (put_byte (set_gzindex a (ds_gzindex a + 1)) (buf_get str (ds_gzindex a))));
      [left; reflexivity | apply IH].
Qed.

Lemma lf_extra : forall gzh s, LFk s (fst (deflate_extra_state gzh s)).
Proof.
  intros gzh s. unfold deflate_extra_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_extra gzh); [| left; reflexivity]. cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (lf_extra_loop f gzh s b l) as L; destruct (extra_loop f gzh s b l) as [[[t b1] l1] | t] end;
    cbn [fst ZdHdrpApiU.hel_st] in L |- *.
  - apply (LFk_trans _ t); [exact L | left]. lfgo.
  - exact L.
Qed.

Lemma lf_name : forall gzh s, LFk s (fst (deflate_name_state gzh s)).
Proof.
  intros gzh s. unfold deflate_name_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_name gzh); [| left; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (lf_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *.
  - apply (LFk_trans _ t); [exact L | left]. lfgo.
  - exact L.
Qed.

Lemma lf_comment : forall gzh s, LFk s (fst (deflate_comment_state gzh s)).
Proof.
  intros gzh s. unfold deflate_comment_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_comment gzh); [| left; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (lf_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *.
  - apply (LFk_trans _ t); [exact L | left]. lfgo.
  - exact L.
Qed.

Lemma lf_hcrc : forall gzh s, LFk s (fst (deflate_hcrc_state gzh s)).
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (DeflateDeqGz.hcrc_state_other gzh s E). left; reflexivity. }
  rewrite (DeflateDeqGz.hcrc_state_eq gzh s E).
  unfold DeflateDeqGz.hcrc_ph1, DeflateDeqGz.hcrc_ph2, DeflateDeqGz.hcrc_room, DeflateDeqGz.hcrc_put, need_room, LFk.
  lfcase; lfgo.
Qed.

Lemma lf_fx : forall gzh s, LFk s (fst (from_extra gzh s)).
Proof.
  intros gzh s. unfold from_extra, from_name, from_comment.
  pose proof (lf_extra gzh s) as A. destruct (deflate_extra_state gzh s) as [a [rc|]]; cbn [fst] in A |- *; [exact A |].
  apply (LFk_trans _ a); [exact A |].
  pose proof (lf_name gzh a) as B. destruct (deflate_name_state gzh a) as [b [rc|]]; cbn [fst] in B |- *; [exact B |].
  apply (LFk_trans _ b); [exact B |].
  pose proof (lf_comment gzh b) as C. destruct (deflate_comment_state gzh b) as [c [rc|]]; cbn [fst] in C |- *;
    [exact C |].
  apply (LFk_trans _ c); [exact C | apply lf_hcrc].
Qed.

Lemma lf_f3g : forall gzh s, LFk s (fst (f3g_spec gzh s)).
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    assert (W0 : ds_last_flush (if b then set_status s BUSY_STATE else s) = ds_last_flush s) by (destruct b; reflexivity);
    set (s0 := if b then set_status s BUSY_STATE else s) in *
  end.
  clearbody s0. apply (LFk_trans _ s0); [left; exact W0 |].
  destruct (ds_status s0 =? INIT_STATE); cbv beta iota.
  - pose proof (lf_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *; [exact A |].
    apply (LFk_trans _ a); [exact A |].
    destruct (ds_status a =? GZIP_STATE); cbv beta iota.
    + pose proof (lf_gzg gzh a) as B. destruct (deflate_gzip_header_g gzh a) as [b [rc|]]; cbn [fst] in B |- *;
        [exact B |].
      apply (LFk_trans _ b); [exact B | apply lf_fx].
    + apply lf_fx.
  - destruct (ds_status s0 =? GZIP_STATE); cbv beta iota.
    + pose proof (lf_gzg gzh s0) as B. destruct (deflate_gzip_header_g gzh s0) as [b [rc|]]; cbn [fst] in B |- *;
        [exact B |].
      apply (LFk_trans _ b); [exact B | apply lf_fx].
    + apply lf_fx.
Qed.

(** the blocks and the tail *)
Lemma lf_blocks : forall t f, LFk t (fst (blocks_body t f)).
Proof.
  intros t f. unfold blocks_body.
  pose proof (lf_of _ _ (lfk_run_compress_func t f)) as HA.
  destruct (run_compress_func t f) as [a bs]. cbn [fst] in HA. cbv beta iota zeta.
  apply (LFk_trans _ a); [left; exact HA |]. unfold LFk.
  lfcase; lfgo.
Qed.

Lemma lf_tail : forall t f, ds_last_flush (fst (core_tail t f)) = ds_last_flush t.
Proof.
  intros t f. unfold core_tail.
  destruct (negb (f =? Z_FINISH)); [reflexivity |]. destruct (ds_wrap t <=? 0); [reflexivity |].
  rewrite trailer_puts. cbv zeta. lfcase; lfgo.
Qed.

(** a deflate_core_g result with last_flush = -2 came out of f1: its fields are the input's *)
Theorem lf_deflate_core_g : forall gzh s f, 0 <= f ->
  ds_last_flush (fst (deflate_core_g gzh s f)) = -2 -> lff (fst (deflate_core_g gzh s f)) = lff s.
Proof.
  intros gzh s f F0 LF. rewrite deflate_core_g_front in LF |- *. unfold front_spec_g in LF |- *.
  destruct (f1_spec s f) as [[a c]|] eqn:F1; cbv beta iota in LF |- *.
  - cbn [fst]. exact (f1_lff s f a c F1).
  - exfalso. pose proof (lf_f2 s f) as L2.
    destruct (f2_spec s f) as [a c | a | a]; cbn [ZdHdrpApiU.f2_st'] in L2; cbv beta iota in LF.
    + cbn [fst] in LF. lia.
    + pose proof (lf_f3g gzh a) as L3. destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in L3; cbv beta iota in LF.
      * cbn [fst] in LF. unfold LFk in L3. lia.
      * unfold blocks_or_idle in LF. unfold LFk in L3.
        destruct (blocks_cond b f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in LF.
        -- pose proof (lf_blocks b f) as LB. destruct (blocks_body b f) as [c1 [rc|]]; cbn [fst] in LB, LF;
             unfold LFk in LB; [lia |]. rewrite lf_tail in LF. lia.
        -- cbn [fst] in LF. lia.
        -- rewrite lf_tail in LF. lia.
    + unfold blocks_or_idle in LF.
      destruct (blocks_cond a f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in LF.
      * pose proof (lf_blocks a f) as LB. destruct (blocks_body a f) as [c1 [rc|]]; cbn [fst] in LB, LF;
          unfold LFk in LB; [lia |]. rewrite lf_tail in LF. lia.
      * cbn [fst] in LF. lia.
      * rewrite lf_tail in LF. lia.
Qed.

Corollary lf_deflate_gm : forall gzh ds zc f, 0 <= f ->
  ds_last_flush (fst (deflate_gm gzh ds zc f)) = -2 -> lff (fst (deflate_gm gzh ds zc f)) = lff ds.
Proof.
  intros gzh ds zc f F0 LF. rewrite ZdDeflResGU.gm_fstG in LF |- *.
  rewrite (lf_deflate_core_g gzh _ f F0 LF). destruct ds; reflexivity.
Qed.
