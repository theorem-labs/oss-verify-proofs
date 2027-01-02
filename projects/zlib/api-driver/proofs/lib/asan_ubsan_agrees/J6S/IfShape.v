(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastModel InffastCtx.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IfShape () := KReplay.lz_vm "##e2I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!t%l<!t%&State=i!s3%_state00!uw,7Numbers7BinNums1Z!tRn!uU2s!tG/!vy26option!sH45Logic2eq!tez5fstep00C!t'w6dodistK!u/~2!vN83and!uJn!yb03BAD!t$\3J6S7IfShape3FXG9lf_msg_okK!}J@1C!u]76eq!}E$!sB74True!ye:5False00K!s_=!t?99!s_$_ind!t}A2!#3I;4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4land!xBy7code_opK!~v?2!sD=8positive!sKI3!t6@1!#3';4bool00!v]=ltb!v?l6ZIface6wrap32!tB=sub!#3Cw5f_out!t%zdrop!t%x9fset_dis!u0y6f_bits!{ly9!{l$!t-}8!t-$val!|2G1!xhzpull!{3=add!w~{!y&~_hol!u-y5zmask!t%yx_beg!#8w<and!#3_x7x_whave!wSyx_san!t&y7fset!#:D/!#Ds91!#8SrQMSG_invalid!{/$ance_too_far_back!#Cj~!~iy9copy_tail!t,x;!t,$while3!{,|nex!#3Zx4f_!#;g~_from!yIx7fromptr!yKz7x_wsiz!~>y5f_len!u-y!zL$!xAz8!xA$len!x@~tr02!u3y!v8$do!}[m!#Jx5at!t+y;is_distcode!#8BrI!#8B7!t8$!#P%67f_equal!xrx3ffs!~0z4f_i!}&y6f_from!#7F{b!#Tm73and01!sA82eq!s@;or!#Qp-!#?=9!#Yb82or!#Yam!z;&O!z;/literal_length_!{Sp!#:94hold!#J?;6shiftr!vc<1".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma iterZ_inv : forall {A B} (P : B -> Prop) n (step : A -> A + B) dflt,
  (forall a b, step a = inr b -> P b) -> (forall a, P (dflt a)) -> forall a, P (iterZ n step dflt a).
Proof.
  intros A B P n step dflt Hs Hd.
  assert (G : forall k a, P (match iterK_nat k step a with inl a' => dflt a' | inr b => b end)).
  { induction k as [|k IH]; intros a; cbn [iterK_nat]; [apply Hd|].
    destruct (step a) as [a'|b] eqn:E; [apply IH | exact (Hs _ _ E)]. }
  intros a. rewrite iterZ_nat. apply G.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition lf_loop (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80)
    (fun f => match fast_trip (ffx_of s c r) s f with
              | FCont f' => if (f_in f' <? x_last (ffx_of s c r)) && (f_out f' <? x_end (ffx_of s c r)) then inl f'
                            else inr (f', None)
              | FBreak f' mode msg => inr (f', Some (mode, msg))
              end)
    (fun f => (f, None)) (ff0_of s c).
Definition lf_fin (f : ffs) : ffs :=
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  fset_hold f (Z.land (f_hold f) (zmask (f_bits f))).
Definition lf_post (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (f : ffs) (mm : option (Z * option Z)) : iw :=
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.
Lemma lf_eq : forall s c r, inflate_fast (mkW s c r) = let '(f, mm) := lf_loop s c r in lf_post s c r (ffx_of s c r) (lf_fin f) mm.
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lf_msg_ok (mg : option Z) : Prop :=
  mg = None \/ mg = Some MSG_invalid_literal_length_code \/ mg = Some MSG_invalid_distance_code \/ mg = Some MSG_invalid_distance_too_far_back.

Lemma dodist_break_msg : forall k x s here f f' md mg, dodist k x s here f = FBreak f' md mg -> md = BAD /\ lf_msg_ok mg.
Proof.
  ltac2:(KReplay.run1z (kr_t_IfShape ()) [] "#$_Fp%1p%2p%3p%4p%5p'2g0000S10g000OQ!s-$10S11g002KS12g0041S13g004OS14Q14Q!s4$5jS15Q13O1g006LS16g006fS17g008CS18f7f6f5f4f3O5g009_S19f2f1f0O3S1:O3g00;<S1;Q16Q13f2g00;WS1<!s@$=1S1=f1O1O2pB1000i202mgpB1120i212md!s2$1i222f'!s2$2i231f!s1$3i244here!s4$4i251s!s1$5i261x!s1$6S1>i271kpB0127Q11Q12Q13Q!u]'Q!uX&!to$7Q18g00>DS1?!uO,Q!u?&>cS1@!sK%Q1?!uq'O5!s9$7p-0f0g00??g00?[S1Ai284modei293msgn0112300021012330123128129i2:1e!to$:S1Bg00@8S1CQ19f3f2f1O3f0O6Q1Ag00@TS1DQ!vn+3Q1<O3Q1=f2O1O2f0O2i2;2H0pB212;i2<1H!t#$<!s+$0!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6Q10Q1>!vHIA3f8O1!vI5ARS1Eg00B0S1Fg00BMS1Gg00BkS1Hf5!yg$DIS1Ig00DgS1JQ!s%'g00ELS1KO1O1O1S1LO1S1MO1O2g00F1S1NO2!se$FOS1OQ1O!t]'OQ17f0!s-%g00FoS1Pg00GLS1Qg00HcS1Rg00I@S1Sg00J[S1Tg00L6S1U!s\$4Q!sW$MUS1VQ1UQ1Tf6g00O1S1Wf7O1O2S1Xg00PQS1Y!s7'ZO1Q1GQ1Hf7O1Q!uF$R0S1[Q!s%&!u>+\O1S1]O2S1^O2!t>+Q1Vg00RUS1_f9Q1ZO2S1`O1Q!sK%!s:$`O2Q1`n010!s#$20000Q1Z!s7-100S1aQ!u]$T0S1bg00TMS1cQ1a!tm&Qg00UiS1d!s9$!v^$WES1eQ1^O1O2O!yT$!tD$S1fO1S1gg00X`S1hf9!sG$1S1iQ1cQ!sD%jO2S1k!w2+Z;S1l!v\%ZYS1mf9O1Q1QQ1RQ1jQ1i!sf%nO2Q1EQ!x~$\6S1o!sM%N!tK'9g00]RS1pQ1fQ1nO2S1qQ1<g00^oS1r!#4A$_QO2S1s!y{$aCS1tg00b`S1uf9g00d?S1vf9!v}'Fg00e`S1w!t8+!xW/g=S1xg00hWS1yQ1qg00j6S1zQ!y>$kUS1{!s^%xQ1qO1S1|!tx%S1}O1S1~g00m2S20Q!s6$2!u:$yg00nMS22!t]$ojS23Q1}!v&&21Q1~!sj%O2S24g011HS25!vF$SQ24O1Q1c!s-$!v2'}!xU01!yN-!uJ&|!yc0xQ1pQ!uC$Q!u>$Q1bQ!u<'!sW$O2Q!u=+26!wj'xQ26!sI-!sD%7O1S28Q20Q!s1%9!t80!tM%20Q1yQ22f9Q23Q27!u_'9Q28!u_'!tX$N!sz%:!tP%!sY,1pQ2:!tG+S2;!sh'0Q2;!wB%2;!tb'O2S2<Q!vN,<!vN&<!vN+2:!vN227!v_<x!vG1!vn,!tX%=O1S2>!tW$!s1$?!u/12=!tx'?Q2>!tn,@!tn-@!tn&@!tn,=!t]1!s4?!}L%!u53tQ!{Q%12gS2Af9!u;$f!tC'gQ1j!tZ'!sd7OQ17Q1F!#4`/!#6x&M!#4X%2BO2!|:$S2CQ18f;f9f8g014ES2D!s0$5cS2Ef8O1!yu$Y!sn%GQ1dQ1XO1Q1e!t'&!tV&3Q1XO5Q19Q1XQ1<Q!~%&17EO2S2FO3!#520!u&39!#9R%3O3!#;>+5!#;>'!|;$pB112<f0!#8Z-!xS$!{F%SQ1TQ!#84,Q!#8/'5Q1Wf6!x`%GQ1Y!s2'H!uI&Hf!|#$]O2S2I!#7^0Q1_f8Q2HO2S2JO1Q!sF%!s:$JO2Q2J!#7Y12H!#7Y12K!tn$b!y:$K!t?&QQ1d!s4$!vg%2IO!#7E+2IO2S2LO1S2MQ1hf8!yn%S2N!si$!s?$O!ts&7Q1l!tv$m!wo%!zj%OQ2N!sY%P!#73&Q1o!sH%!#7-+!}L$LQ2PO2S2Q!wy$sO3!z:&8Q1vf8!#6`'Q1w!se+!|k32Q!|k'{!sJ%xQ2QO1S2R!|s'SO1S2T!|s$!s1$U!|s+8!|s$S!u/'UQ2T!|s,V!|s-V!|s&V!|s,S!#63=8O1Q2R!#637!t},b!u$+!sW$O2Q!u%,W!#63,W!sI-!sD%XO1S2Y!uG$!s1$Z!#6318!#63-!uZ%X!uZ'ZQ2YO!#635[O1!v511pQ2[!tG+S2\!#63,\!w-&\O!#63,]!vN-]!vN&]!vN,[!#632X!#63@!vG,!vn,!tX%^O1S2_!tW$!s1$`!x>2^!tx'`Q2_!tn,a!tn-a!tn&a!tn,^!#63g8Q2Af8!t]$L!t>&2MQ2OO!#6-=9f4f3f2O3S2bO3Q!#A%%!#EI7!|~,;!|~+1c!#4#;8Q1W!#;;&cQ1Y!s2'd!#4#'9!#4#'e!#4#4;Q2dO2S2fO1Q!sF%!s:$fO2Q2f!#4#2d!#4#2g!#4#,g!#4#/g!#4#'eO!#4#,eO2S2hO1S2i!#6R+!s7%jQ1hf!#=9+1S2k!#3a-;!#3a,S2l!#3d&hQ2kO2S2m!#3d1;Q1vf;!#3d/;!#3d:m!#3d+!#>i&mO1S2n!t<'oO1S2p!zL$!s1$q!zL+;!zL$o!zL'qQ2p!zL,r!zL-r!zL&r!zL,o!#3d=;O1Q2n!#3d8m!#3d/!u$$!sW$O2Q!u%,s!#3d,s!sI-!sD%tO1S2u!uG$!s1$v!#3d1;!#3d-!uZ%t!uZ'vQ2uO!#3d5wO1!v511pQ2w!tG+S2x!#3d,x!w-&xO!#3d,y!vN-y!vN&y!vN,w!#3d2t!#3dA!vG+!vn,!tX%zO1S2{!tW$!s1$|!x>2z!tx'|Q2{!tn,}!tn-}!tn&}!tn,z!#3dg;Q2Af;!t]$h!#3d&jQ2iO!#3d,S2~!#3g47f6f5O3S30!#@n-7!#@n'!#?w$31!#@q8!#3z&:!#3zF7Q1W!#9&%32Q1Y!s2'3!#3z'8!#3z&34!#3z4:Q33O2S35O1Q!sF%!s:$5O2Q35!#3z133!#3z136!#3z+36!#3z-36!#3z&3!#Lg$!w^%34O2S37O1S38!#3z+!s7%9Q1hf:!zB+1S3:!#3z-:O!#@]337Q3:O2S3;!#3w1:Q1vf:!#3w/:!#3w93;!#3w+!sJ$xQ3;O1S3<!z_&3=O1S3>Q20Q!s1%!#JR+:Q23Q3!#JR&3?Q3!#JR+3!#JR,3!#JR%3!#JR+3=!#3w=:O1Q3<!#3w7!t},b!u$+!sW$O2Q!u%,A!#3w+3A!sI-!sD%BO1S3C!uG$!s1$D!#3w1:!#3w-!uZ%B!uZ'DQ3CO!#3w43EO1!v511pQ3E!tG+S3F!#3w+3F!w-&F!x[+2S3G!vN-G!vN&G!vN,E!vN23B!#3w@!vG,!vn,!tX%HO1S3I!tW$!s1$J!x>2H!ub'JQ3I!tn,K!tn-K!tn&K!tn,H!#3wb9!#bW%3S3LO3Q2l!uH$!#?|3!{_$!~j;:Q1W!#80%3MQ1Y!s2'N!~j+;!~j+O!~j5=Q3NO2S3PO1Q!sF%!s:$PO2S3QQ3P!~m3N!~m3R!~m-R!~m0R!~m+OO1S3S!~p,OO2S3T!#5>+3TO1!~y-!s4$hf=!yA+!uG$U!~O'S3V!~R&=Q1vf=!~R0=!~R;U!~R,=!zJ&UO1S3W!t-'XO1S3Y!y:$!s1$Z!y:+=!y:$!#IU&3ZQ3!#IU'S3[!y:-[!y:&[!y:,!#HP<!tz%3W!~R9U!~R0!u$$!sW$O2Q!u%,\!~R-\!sI-!sD%]O1S3^!uG$!s1$_!~R2=!~R/!uZ%]!uZ'_Q3^!~R7`O1!v511pQ3`!tG+S3a!~R-a!w-&!#Ix'O2S3b!vN-b!vN&b!vN,`!~R3]!~RB!vG+!vn,!tX%cO1S3d!tW$!s1$e!x>2c!ub'eQ3d!tn,f!tn-f!tn&f!tn,c!~RSS3g!~U59f8f7O3S3h!#>j-9!#>j'!#=f%i!#>j2!~h@9Q1W!#6y&jQ1Y!s2'k!~h+:!~h+l!~h5<Q3kO2S3mO1Q!sF%!s:$mO2Q3m!~e3k!~e3n!~e-n!~e0n!~e+l!w&%!vg%lO2S3o!~b-o!~b0!s4$hf!#aH'!uA%p!#>3+!va$f6O3S3qO3g018oS3r!vD$4!#q~$Q14f0g019LS3sg01:gS3t!v\<<Q1W!|o&1Y!{4'u!vY+=!vY+v!vY5?Q3uO2S3wO1Q!sF%!s:$wO2Q3w!vY3u!vY3x!vY-x!vY0x!vY+v!vY/vO2S3yO1!vG$yO1S3z!sU$!s9$V!s-%20!s6&c!sI&{!{U'!s/+zQ1hf?!w#,S3|g01<AS3}!sZ$g01=]S3~!s3$O9f2!#uN,1!#uN0!#uI$Q3VQ3h!#u9$6!v?$!zk5!xO%V!zI%!#:W%O1S40Q!#:<1!v1$40Q1IQ1LO1S4!sO$!sL%!#:8G42!vv,42!vv/42!vv$!#:0&S43!#:3%!tm&43!zG,!s`%!#:'1f9O3Q!z'&3!z''3f!t{%[!#uX'!s2'!s++[Q1\!#es$!s$3f1!#yK<!#yF%44!~^B;Q1W!|?%Q1Y!s/%S45!{$+<!{$'46!{$5>Q45O2S47O1Q!sF%!s:$7O2Q47!w0245!w038!w0-8!w008!{$'46!{$-46O2S49!~[,4!#sn,S!s4&hf>!w:/!~X/:f9f8O3f1!z$&3Q1<!wZ/!#z}&7!s4-f0Q1sf0!w,C!#K,&yQ3|!tC1;f:f9O3f2!tC&!t3's!tH$!s81:!s8&!tg$<!s3&!{v@?!{v%!#JL%S4:!w|&@!w|+;!|,6:Q!{}&!sD%_fB!s'&!y#$?!sx+S4<Q1Y!s2'=O2S4>O2Q4>!xI3=!xI3?!xI-?!xI0?!xI+;!xI'S4@O2!tZ&!|X%@!xD-!se$hfB!|X0>O3Q1@!vZ-!$$'2!{Y@AQ1W!sw%S4AQ1Y!s2'B!{\+B!v^+C!{\5DQ4BO2S4DO1Q!sF%!s:$DO2Q4D!v93B!v93E!v9-E!v90E!v9+C!{\/CO2S4F!{\-F!{\0!s4$hfD!{\7S4GQ19f@f?f0!#pO0@!#>s'!$0M&!$+R'!vaH@Q1WfA!vU%HQ1Y!s2'I!va+A!va+J!va5CQ4IO2S4KO1Q!sF%!s:$KO2Q4K!va3I!va3L!va-L!va0L!va+J!va/JO2S4M!va-M!va0!s4$hfCO!#3?9?f>!s2$!z3&3!sB$3!vFHBQ1W!t#%Q1Y!s/%S4!#M{+C!vC+!#M{5EQ4NO2S4PO1Q!sF%!s:$PO2S4QQ4!#:i24!#:i3!#M{,4!#M{/4!#M{'4OO1S4!#M{+4OO2S4!#M{,4!#M{/!s4%hfE!z+9UQ19fAf0!vL+!z,'1!z,$S4VQ1=Q1sO1S4W!z40!}o'!zo&!sy'!w8&!#5Z?!}b$!w'&O1S4XQ4!#>R6X!#5K'OO2Q!v_IY!v_-Y!v_0Y!v_$!vW'S4Z!vZ&!te&4Z!vR-Y!vR6S4[!tm$!yYFCQ1W!~=%Q1Y!s/%S4\!yY+D!yY+]!yY5FQ4\O2S4^O1Q!sF%!s:$^O2Q4^!uu3\!uu3_!uu-_!uu0_!yV+!#sN$!yS&!tU$`!yS-`!yS0!s4$hfFO!|v:0!xe/;!#;Q'!yR&aQ!yJ22!yJ'UQ19Q4[!sd,g01?7S4bQ!s[$g01?RS4c!st%O2S4dg01?lS4e!#<o0g01@FS4f!s6$!sl$@hS4g!sK1!$$N'ABO2S4hO3S4iQ!sL42FO3S4j!sb3!|5$kO2S4lO2Q4eQ4iQ4l!s/$jQ4kQ4c!sU-O2O3!s$$!$<N$<fAf2f0O7!s4&?!s40=f2f6!s4$000!s+/f0O1!$=e$!s07!sd%!zG'tQ1uf<Q1vf<!ya'FQ1w!#D4$!#Xn6p!#Xn+!sJ$xQ3pO1S4m!{M'nO1S4oQ20Q!s1%pO!#SV&<Q23Q4n!|@'pQ4o!y,&2S4q!#SV+4qO1!yc$q!yJ+4n!zi0!#Xn0<O1Q4mO!#Xn7p!#Xn/!u$$w!#F{%!u%,r!zq'xQ4r!sI-!sD%sO1S4t!uG$!s1$u!t80!tM%!#Xn'!uZ%!#r4&4uQ4t!uZ'!#Xn,4v!{p%!sY,1pQ4v!tG+S4w!sh&20Q4w!w-%4w!|U+2S4x!vN-x!vN&!#q\'Q4v!vN24s!v_<!xF2!vn,!tX%yO1S4z!tW$!s1${!x>2y!ub'{Q4z!tn,|!tn-|!tn&|!tn,y!t]1!s4?!#3t$Q3q!#8j%7Q3gQ1BQ1C!#PT'AQ1DQ3if0O2!{K/i2=1bn0112=01!ss%f1!{n&=!{n6:Q2Af:!v,$7!u5&39Q3!$:8'!tV%L!tV+2~!tV'0!tV/1!tV3!tQI!$6j06O1Q!$6X'Q18f:f8f7Q2Df7Q2E!$6A$b!$4/%!sY$dQ2GO!$6K&6O!$6K+2G!$6K$2GQ1<Q!$6>4Q2bO3Q2C!tP$!#g{38f=f;f:Q2Df:Q2E!#T?$b!$$O%!tG'c!tG+9!tG,S4}Q2c!tJ&c!tJ'S4~!tM230O3Q!#uF48f<f:f9Q2Df9Q2E!t=%b!#tt%!tG&32!tG+8!uh-32O5!wn$f<!u2$!tW$!$N=%0O8!w=19Q32!tk'!xK%!#[e5Q3sQ3tg01C2f:g01DQQ1d!#WC02S50O1Q1SQ!s-%d!s-%40Q20!s9&c!s-&x!s-%3}!s-&~!s-$!#Y1G4~!z'+6Q14!uN$!#Vc-!#UT$3j!uH,q!#R]07!#R]C2F!#R]H3M!t3,h!#RM22F!t8$!s818!#RM-:!#RM+Tf=Q1W!#Tv$!#Re$!#OP+2F!#OP44<!yd+51Q19f>f=!#L^2>!#L^GTf>Q1W!#]t$!uD+19f=f!s2%!#Iw:4H!tP,2!#JP$0!sW+;Q!#Fu$2FO1S53!#Fu7!u-&!sl'!#Fu'4H!#DT/4A!td/0!sU/;Q4aQ!t+2!#AW&52Q52O3Q!#AG$53Q4dQ!#A202FQ!#A,'!#@Z12FQ4hO3S54!s?5!uh%5!s<21sO3S56O2S57!#@s$54Q57g01E1Q55Q56!#@u-2F!#@u3!#@g4!s4,;!#@u^!#6x@!sDA!yC%!w|%!v|%!s+$!$XO5i2>2I!$Y,$>!s+$7f0!uR&7o").
Qed.

Lemma dolen_break_msg : forall k x s here f f' md mg, dolen k x s here f = FBreak f' md mg -> (md = TYPE \/ md = BAD) /\ lf_msg_ok mg.
Proof.
  induction k as [|k IH]; intros x s here f f' md mg H; [discriminate H|].
  cbn [dolen] in H. cbv zeta in H.
  destruct (code_op here =? 0); [discriminate H|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [destruct (dodist_break_msg _ _ _ _ _ _ _ _ H) as [-> M]; split; [right; reflexivity | exact M]|].
  destruct (Z.land (code_op here) 64 =? 0); [exact (IH _ _ _ _ _ _ _ H)|].
  destruct (negb (Z.land (code_op here) 32 =? 0)); injection H; intros; subst; (split; [| first [left; reflexivity | right; left; reflexivity]]); [left | right]; reflexivity.
Qed.

Lemma lf_loop_msg : forall s c r, match snd (lf_loop s c r) with Some (md, mg) => (md = TYPE \/ md = BAD) /\ lf_msg_ok mg | None => True end.
Proof.
  intros s c r. unfold lf_loop.
  apply (iterZ_inv (fun p : ffs * option (Z * option Z) => match snd p with Some (md, mg) => (md = TYPE \/ md = BAD) /\ lf_msg_ok mg | None => True end)).
  - intros a b H. destruct (fast_trip (ffx_of s c r) s a) as [f'|f' mode msg] eqn:E.
    + destruct (_ && _); [discriminate H|]. injection H as <-. exact I.
    + injection H as <-. cbn [snd]. unfold fast_trip in E. exact (dolen_break_msg _ _ _ _ _ _ _ _ E).
  - intros a. exact I.
Qed.

(* [comment removed for export] *)
Lemma lf_shape_msg : forall s c r,
  exists fh fb (om : option Z) ob fi fo ai ao (omsg : option Z),
    (om = None \/ om = Some TYPE \/ om = Some BAD) /\ lf_msg_ok omsg
    /\ w_s (inflate_fast (mkW s c r)) = match om with Some md => iset_mode (iset_bits (iset_hold s fh) fb) md | None => iset_bits (iset_hold s fh) fb end
    /\ w_r (inflate_fast (mkW s c r)) = r
    /\ w_c (inflate_fast (mkW s c r)) =
         let c1 := icset_avail_out (icset_avail_in (icset_next_out (icset_next_in (icset_outbuf c ob) fi) fo) ai) ao in
         match omsg with Some mg => icset_msg c1 mg | None => c1 end.
Proof.
  intros s c r. pose proof (lf_loop_msg s c r) as X. rewrite lf_eq. destruct (lf_loop s c r) as [f mm]. cbn [snd] in X.
  unfold lf_post.
  set (ai := wrap32 (if f_in (lf_fin f) <? x_last (ffx_of s c r) then 5 + (x_last (ffx_of s c r) - f_in (lf_fin f)) else 5 - (f_in (lf_fin f) - x_last (ffx_of s c r)))).
  set (ao := wrap32 (if f_out (lf_fin f) <? x_end (ffx_of s c r) then 257 + (x_end (ffx_of s c r) - f_out (lf_fin f)) else 257 - (f_out (lf_fin f) - x_end (ffx_of s c r)))).
  destruct mm as [[md mg]|].
  - destruct X as [Xmd Xmg].
    exists (f_hold (lf_fin f)), (f_bits (lf_fin f)), (Some md), (f_ob (lf_fin f)), (f_in (lf_fin f)), (f_out (lf_fin f)), ai, ao, mg.
    split; [destruct Xmd as [-> | ->]; [right; left | right; right]; reflexivity|]. split; [exact Xmg|].
    destruct mg as [mg|]; cbn [w_s w_r w_c]; (split; [reflexivity|]); (split; [reflexivity|]); destruct c; reflexivity.
  - exists (f_hold (lf_fin f)), (f_bits (lf_fin f)), (@None Z), (f_ob (lf_fin f)), (f_in (lf_fin f)), (f_out (lf_fin f)), ai, ao, (@None Z).
    split; [left; reflexivity|]. split; [left; reflexivity|]. cbn [w_s w_r w_c]. split; [reflexivity|]. split; [reflexivity|]. destruct c; reflexivity.
Qed.
End FXG.
