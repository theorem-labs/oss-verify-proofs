(* [comment removed for export]








 *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_convs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Printf_lines () := KReplay.lz_vm "##h%I47Corelib7Numbers7BinNums1Z00!sD>N!sD/4Init9Datatypes4list!sF?bool!sF45Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!u%?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS<4of_NC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Prelim7zlength!vz82eq00C:!t0U6Common3Dsl8DslBytes1sK4!u@&7Strings6!s-%6s!s,$02!sG45Ascii5ascii01K!y6A2!sFB1!tNC!t/3!u{,1!u{^7PrintfL=!s-%_pieces?!w>&_nonneg'!t/f<!t/&convs>udec_len_boundK!}1A1I!v9'9micromega:ZM!s1';!z8%!te$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#3W<uni!t\?4kind!yG-!t|=5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!|?>!v>$!uvG3!sj<6option02!wk<8B!sl&C!z<@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!}0s8!}0'!#8+F!#9u34Znat3N2Z9is!~z&!tonlines=renders_intro!t+f;!t+&fmts>FMT_expect_obj!#3~A2I!uRmmodel4parg00K!s}x3!s}y6!s}y1C!wB;3app!#=lj5udecZ!stlhex16!tjpN!~>s;!~>$!#=\$!t&s:x16!t%'!#ER;addC!#@768eq_ind_rI!#79B!#H8=prod!#Cz_!zP8Bp!s3%!uQ%_loop!~x<3nat!#:9=!sE$1!#9lC!#D[=!uY$1!uYs;conv!uW&!~/s3dir!uH/!#K753!zIs7ppl_nul!s~xlit!s~s6lit_ok!|E<>pow_po!#<C&!#L^74True!#P[=:pow!sf9!yu,:comparison!sp>7!sL%eK!#@V?!#HF/2!#C~C5Psatz06!sOK!sxL4!#Dz=3P!#Mq/!u>E1!#J^?3!sD@!#FzI!#GlE3!#S?V!z>&5FmtFp7INT_MAX!#Nxs!#3O,_s'!uhI5!uhE4!#9H<sub!#G+sppl!s0$I!#5bv!#:?s9parse_dir!#Al;4negb!vb=eq!vbt?!xx/x16!xRE7!#8r=N02!zi~s_lu!t,s=!t,/u!xas=!#?z/!#P3'5Lists4List6concat!sA79app_nil_r!uksA!tC%_!#D8,!t0rB!t0&!#FFxlinesD!t15_N!vf7:!sO&app".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition renders (F : list Z) (args : list parg) (line : list Z) : Prop :=
  exists ps, printf_pieces F args = Some (ps, zlength line) /\ concat ps = line.

Lemma renders_intro : forall F args line ps r,
  printf_pieces F args = Some (ps, r) -> concat ps = line -> renders F args line.
Proof.
  intros F args line ps r P C. exists ps. pose proof (printf_pieces_length _ _ _ _ P) as L. rewrite C in L. subst r. split; [exact P | exact C].
Qed.

(** what a consumer reads off [renders] *)
Lemma renders_elim : forall F args line, renders F args line ->
  exists ps r, printf_pieces F args = Some (ps, r) /\ concat ps = line /\ r = zlength line.
Proof. intros F args line [ps [P C]]. exists ps, (zlength line). split; [exact P|]. split; [exact C | reflexivity]. Qed.

(* ----------------------------------------------------------------- *)
(** bridges in the shapes the lines use *)
Lemma sdecZ_nonneg : forall x, 0 <= x -> sdecZ x = udecZ x.
Proof. intros x Hx. unfold sdecZ. replace (x <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. Qed.
Lemma concat_pct_d_pieces_N : forall n, Z.of_N n < 2^31 -> concat (pct_d_conv_pieces (Z.of_N n)) = udecN n.
Proof. intros n Hn. unfold udecN. rewrite concat_pct_d_pieces by lia. apply sdecZ_nonneg. lia. Qed.
Lemma concat_udec_pieces_N : forall n, Z.of_N n < 2^64 -> concat (udec_pieces (Z.of_N n)) = udecN n.
Proof. intros n Hn. unfold udecN. apply concat_udec_pieces. lia. Qed.

(* ----------------------------------------------------------------- *)
(** the evaluation tactic: fuel, then literal / directive / NUL steps; then the concat side *)
Ltac pp_fuel := unfold printf_pieces;
  match goal with |- context [printf_pieces_loop (Datatypes.length ?l) ?f ?a ?c] =>
    let n := eval vm_compute in (Datatypes.length l) in let f' := eval vm_compute in f in
    change (printf_pieces_loop (Datatypes.length l) f a c) with (printf_pieces_loop n f' a c) end.
Ltac pp_step := first [ pp_nul | pp_lit
                      | pp_conv conv_pieces_u | pp_conv conv_pieces_lu | pp_conv conv_pieces_d' | pp_conv conv_pieces_ld
                      | pp_conv conv_pieces_x16 | pp_conv conv_pieces_s' ].
Ltac pp_concat :=
  cbn [concat]; repeat (rewrite concat_app; cbn [concat]);
  rewrite ?concat_udec_pieces_N, ?concat_pct_d_pieces_N by lia;
  rewrite ?concat_udec_pieces, ?concat_pct_d_pieces, ?concat_x16_pieces by lia;
  cbn [Datatypes.app]; rewrite ?app_nil_r; try reflexivity.
Ltac pp_bounds :=
  repeat match goal with
  | |- context [PA_u ?u] => lazymatch goal with | _ : 1 <= udec_len u <= 20 |- _ => fail | _ => pose proof (udec_len_bound u ltac:(lia)) end
  | |- context [PA_lu ?u] => lazymatch goal with | _ : 1 <= udec_len u <= 20 |- _ => fail | _ => pose proof (udec_len_bound u ltac:(lia)) end
  | |- context [PA_i ?i] => lazymatch goal with | _ : 1 <= pct_d_conv_len i <= 21 |- _ => fail | _ => pose proof (pct_d_conv_len_bound i) end
  | |- context [PA_li ?i] => lazymatch goal with | _ : 1 <= pct_d_conv_len i <= 21 |- _ => fail | _ => pose proof (pct_d_conv_len_bound i) end
  end.
Ltac pp_line := pp_bounds; eapply renders_intro; [pp_fuel; repeat pp_step; reflexivity | pp_concat].

(* ================================================================= *)
(** ** dsl_vop / vop_check lines (dsl.h VM frames) *)
(* ================================================================= *)
Lemma line_expect_short : renders FMT_expect_short [] (s"expect short sub=- FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_allocs : forall a, 0 <= a < 2^32 ->
  renders FMT_allocs [PA_u a] (s"allocs n=" ++ udecZ a ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_digest_short : renders FMT_expect_digest_short [] (s"expect digest short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_digest : forall want got (ok : bool), 0 <= want < 2^64 -> 0 <= got < 2^64 ->
  renders FMT_expect_digest [PA_lu want; PA_lu got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect digest want=" ++ hex16 want ++ s" got=" ++ hex16 got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_count_short : renders FMT_expect_count_short [] (s"expect count short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_count_unknown : forall sel, 0 <= sel < 2^32 ->
  renders FMT_expect_count_unknown [PA_u sel] (s"expect count sel=" ++ udecZ sel ++ s" unknown FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_count : forall sel want got (ok : bool), 0 <= sel < 2^32 -> 0 <= want < 2^64 -> 0 <= got < 2^64 ->
  renders FMT_expect_count [PA_u sel; PA_lu want; PA_lu got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect count sel=" ++ udecZ sel ++ s" want=" ++ udecZ want ++ s" got=" ++ udecZ got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_last_short : renders FMT_expect_last_short [] (s"expect last short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_last_unknown : forall want, 0 <= want < 2^32 ->
  renders FMT_expect_last_unknown [PA_u want] (s"expect last want=" ++ udecZ want ++ s" unknown FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_last : forall want got (ok : bool), 0 <= want < 2^32 -> -2^31 <= got < 2^31 ->
  renders FMT_expect_last [PA_u want; PA_i got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect last want=" ++ udecZ want ++ s" got=" ++ sdecZ got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_live_short : renders FMT_expect_live_short [] (s"expect live short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_live_range : forall kind, 0 <= kind < 2^32 ->
  renders FMT_expect_live_range [PA_u kind] (s"expect live kind=" ++ udecZ kind ++ s" range FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_live : forall kind want (got : N) (ok : bool), 0 <= kind < 2^32 -> 0 <= want < 2^32 -> Z.of_N got < 2^32 ->
  renders FMT_expect_live [PA_u kind; PA_u want; PA_u (Z.of_N got); PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect live kind=" ++ udecZ kind ++ s" want=" ++ udecZ want ++ s" got=" ++ udecN got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_slot_short : renders FMT_expect_slot_short [] (s"expect slot short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_slot_range : forall slot, 0 <= slot < 2^32 ->
  renders FMT_expect_slot_range [PA_u slot] (s"expect slot slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_slot : forall slot kind hk (ok : bool), 0 <= slot < 2^32 -> 0 <= kind < 2^32 -> -2^31 <= hk < 2^31 ->
  renders FMT_expect_slot [PA_u slot; PA_u kind; PA_i hk; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect slot slot=" ++ udecZ slot ++ s" want=" ++ udecZ kind ++ s" got=" ++ sdecZ hk ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_obj_short : renders FMT_expect_obj_short [] (s"expect obj short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_obj_range : forall slot, 0 <= slot < 2^32 ->
  renders FMT_expect_obj_range [PA_u slot] (s"expect obj slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj_dead : forall slot, 0 <= slot < 2^32 ->
  renders FMT_expect_obj_dead [PA_u slot] (s"expect obj slot=" ++ udecZ slot ++ s" dead FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj_kind : forall slot kind hk, 0 <= slot < 2^32 -> 0 <= kind < 2^32 -> -2^31 <= hk < 2^31 ->
  renders FMT_expect_obj_kind [PA_u slot; PA_u kind; PA_i hk]
          (s"expect obj slot=" ++ udecZ slot ++ s" want kind=" ++ udecZ kind ++ s" got kind=" ++ sdecZ hk ++ s" FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj_unsupported : forall slot kind, 0 <= slot < 2^32 -> 0 <= kind < 2^32 ->
  renders FMT_expect_obj_unsupported [PA_u slot; PA_u kind]
          (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind ++ s" unsupported FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_expect_obj : forall slot kind want_n want_h (n : N) h (sfx : list Z) (ok : bool),
  0 <= slot < 2^32 -> 0 <= kind < 2^32 -> 0 <= want_n < 2^64 -> 0 <= want_h < 2^64 -> Z.of_N n < 2^64 -> 0 <= h < 2^64 -> zlength sfx <= 16 ->
  renders FMT_expect_obj [PA_u slot; PA_u kind; PA_lu want_n; PA_lu want_h; PA_lu (Z.of_N n); PA_lu h; PA_s sfx; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind
           ++ s" want=" ++ udecZ want_n ++ s"/" ++ hex16 want_h
           ++ s" got=" ++ udecN n ++ s"/" ++ hex16 h
           ++ sfx ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof.
  ltac2:(KReplay.run1z (kr_t_Printf_lines ()) [] "#,+_p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10Q!s%'g000N!s-&lS11Q10O1g001LS12g001lS13g002GS14g002cS15f7O2S16g003AS17f7g003]S18g004:S19g004XS1:g005=S1;O1O1S1<Q19Q1:!s%1!sB&=!s,%>O1S1?O1S1@O2S1AO2O2S1BQ1BQ13Q16Q17f7Q18Q!ss,!sT$CO1S1DO2S1E!sY%FQ1FQ17g005bS1Gf7O1Q1EO2!s=$4g006@S1HQ10f7O2!sq$!tI$IO2Q!un$7HS1J!vA$H!s+$2Q!v:&f0g007bS1Kg008lS1Lg009MS1Mg009lS1NQ!s%'g00:LS1OQ!s%&NO8S1PQ1LQ1M!s7%!s%-!sI-Q!sI-O!sF1!sI'R!sI$Rg00:lS1SO2!s$&1S1TQ1K!sg'N!sj1N!sg'!tR:!sF=O!sF9N!t14!sF'!ta0Ui202okn01120000!s'$!w=&=O1S1VO3!y[$;MS1W!w6$VO2S1XQ1Xi211b!s`$101!s`%Q!w`:7Q1TQ1U!t55VO3g00;gQ10f9O2Q14Q15!sf%f9O2O2g00=HS1Yf@p-!{|&>gS1Zg00?GS1[O1!t3$[!|%$@3S1\Q10f1O2S1]g00@QS1^!|H'@oS1_g00ASS1`!s;'B>S1ag00B]S1bQ1bg00C=S1cg00C]S1dQ!sQ&Q1aQ!sG$Q!sB$DAS1e!sB;eS1f!tz%EPS1g!v'$5O2S1hg00F3S1ig00FZS1j!sA$;O2S1kO4g00G=S1lO7S1mg00G]S1n!t27f3O6S1oO7g00HAS1pQ1bO1Q1mO8g00Hc!sZ,cO2S1qg00IEf0f2Q1W!w]$OO2S1r!wt$2g00J7f0f2O!s?$3dg00Jc!u&%f1O3O4S1si224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__p!s4%6S1t!x9%Q13!x^%f0O2S1uf1!xo'!x-%vpB1000pB1125!s+$6S1wf0Q17fAQ1AO2fAf9O3i277__arith!tL$7O2S1x!t+'9Q1;!xW$KBS1yf@O!t4'!s2$!#5N'g00L[S1z!#5P-{O1S1|!s2%}!#4k$~Q1xQ1~Q1Yf@Q1tQ!t^-EO2S20!ta%!tV+21Q1~Q!s+%1YQ1Gf@!t[$M@S22!tO%!{X%G!th'0Q1ZQ!{>/Q1]Q!{&&Q1_!x}7Q1mQ!xr/Q1qQ1s!wq%!we%!w\%!wT%!t1$uQ!v}1f0Q1GfBO1f1O!sZ%7i284cstr!s4$8O2!vo1Q1y!u''1S23!vr%23Q!vG%!v>%22fA!uX/A!uX%!vT,B!vT$fBf:!vQ'!t;,~g00Mcg00OAS24g00P_S25g00Q?S26g00RVS27fFO1Q25Q26Q27fE!s3'g00SmS28fD!sE,8fC!s3-!ue&O1S29!sH,A!sg-UDS2:!wi$!sE&:!#5$-?!#5$6S2;O1S2<Q1ZQ26O1O3S2=O3S2>O3S2?O3S2@O3S2AO3S2BO3S2CO3S2Dg00V[S2E!wa$K!#810!#9]1NO8S2F!#840!#9z-!#8T,PQ1LQ!sR,!#9e4!#9$9!#:q22G!t=4!#9q/O8S2H!t41O!so1!sI$I!#;A0!tW@O!tZ4!sF&!t7&R!#;,9!sR1!t@$!u4,!uQ2!u4+Q1SO2S2JO2S2KO2S2L!#;h'!s$51S2MQ!wp$g00W8S2N!zA%!x&-!v'3!u@9!#=[5!v$:!vk7O!w|7!si02J!u+1P!tr&2N!|5%!u#>!vG2!t_'Q!sR$OQ2K!s~/Q!s~,D!s~2!x~9!w;-O1S2R!vl+XFS2S!}[%!tkD!ua1L!t['T!ss+YTS2UfB!ss+!t6'Q2S!~D%EQ10f@!t94!td&V!sT';Q!#60%9Q1|O1S2WQ1Z!~a$O3S2XO3!s$?S2Y!se$!#3:$!sp-!#9]$z!#H8&z!#9i&2ZO1S2[O1S2\O1S2]!s<%^!sa-:!s[-z!sa/_O1S2`O1S2aO1!s9%b!s^7:Q!sQ%cO1S2d!sQ'e!sQ&!t:0!t-%:Q!t`%fO1S2g!sU%h!t$4zQ!sx%iO1S2j!sL%k!sL'@!s{4!s%$!ue%lO1S2mO1S2n!s]%o!t'0!tA'p!tA1!tg%!sb$qO1S2r!sL%s!tA<!ub,t!u33!tL%u!sD%v!v$'!tU'!u=,!sq$!v}%S2w!xw/xO3S2yO3S2z!x}?{!sp$!x}&!se&!z$$!#OD'ZbS2|!#:t&!yO2!uI1!uh'}!u_1:Q2q!u_'~!vg1!v}%30!s<1!yz%31Q2x!ty-32!tyAQ2|!#<]&!tt@1zQ2i!t^&33!ty4fO1S34!sD%5!sD&30Q2y!tW,6!tWED!tW8!z&/{O1S37!tV'8!x%-39!wZD\>S3:!#>|&!udD\!t4';Q!x{%S3<!u9D!#?u+3=!sS/!tlCQ3:!#@C&!t-?!sD6!s9+f@!s;$!s3%O1S3>!u'%?!ud8!vW-@!tD_Q2;Q!t8'A!s>0X!s>$S3BO3S3C!sH%DO3S3EO3S3FO3S3G!s<%HO3S3I!s2%JO3S3K!s2%LO3S3M!s2%NO3S3O!s2%PO3S3Q!s2%Rg00]YS3SQ!s%P15Q1IO2S3TQ1yfFO1O2S3UQ19!#4z$3VO2S3WQ1yfE!sB%XQ!s:%YQ1yfD!s:%Z!yD$;!s3%[!sw&\!s;$!zf$]O2S3^!#H0%!y+$O2S3_!s\/`!s\&a!#S2%@O2S3bO2S3c!sM/d!#T9%2;O2S3eO2S3f!sF/gg00^6S3hg00^TS3ig00_6S3j!wU$!y%,kQ10O2S3lO1S3mQ3iQ3lQ3mg00_VS3ng00a9S3oQ!s%~!s%~!s%+g00aXS3p!uk%qO1S3rO1S3sO1S3tO1S3u!~;%!s$sS3vO1S3wO1S3xO1S3yO1S3zO1S3!y$$|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S47!#4F0!#;w$=O1S48!tA&49!sI0!#=J%4:!#502!#9W'!#9E'!#98'3!~w'2w!s/&!s{+!sn5!#8L'!#87/!se%k!sn<!#<}'!sw+38!sJ319Q3!uu$!#C3,2gO1S4<!s7-uO1S4=!s}3!s/,!#Ac'!u#+!su'!#>H4!tvY!tn+!tf+!t^G!t1,!#@F'@!sA<2W!sJ'5!#7Q,4>O3S4?O3S4@O3S4AO3S4BO3S4CO3S4DO!#@3-4EO3S4FO3S4!#6f$4HO3S4I!sI/J!sX1KO3S4LO3S4!#6t$4NO3S4O!sK1PO3S4QO3S4R!s?1SO3S4TO3S4UQ2D!#6d&!#4f${O2O2O4Q3jQ3k!vt$mf0g00b7S4VQ3lg00bYS4W!sD&2!#9>,{f1O3f0O4O2i291pi2:2psi2;1rn200112900012112:12;S4XQ1pQ3lO1S4Yi2<1xn10112<00021!sU%Q3mQ1J!tS$Q!tN$Q!tI9!s4/!#@A8G!#;T0!#BMF!#DC1!#AOF!#C$1!#?4F!#B&1!#@JIC!#3C$Z!t<SBO!#@J`A!#?'%!tF0!#@#`!#[',@!#['74[!tC'3B!{0/!s$E!#?RP!#?J$GO1O2Q3VO2!#?X'!s4+E!#_7$!#=f&Q1IO2Q3]!sC$!w\+!sH5!#>q$AO2!sA1!}$$4[!s=1O4O2S4\O3i2=1opB012=Q3hQ!#>D0c9S4]Q3Tg00dUS4^!}x$5g00ekS4_!#ag%NQ4:Q19Q37O1O6S4`Q!#`N$O3S4a!~@1!t&+Q3nQ46Q4SQ!#`s'H!wu%!#`?$G!s3/!#aB,8Q1G!v=$!sE-!#aB,:!#aB-!#`f/B!#nh7!y?$!#``%4bO3S4cO3S4dO3S4eO3S4fO3S4g!#3v$!uA2!#3-<!zY5f4f1O3!#4e&!#4U/0!#4U&hQ4Y!#4H-0!sH$i2>3ps1i2?4cnt'!#582>12?!s^2!#5$1!w9+f0Q4X!sR94\O3!xq0!uR3!#4S$3UO4O2!t$5!t1/!x]LI!x1/!xj<Q1G!ya$!sE-E!x]/D!x]:C!~@9i!x`1jO3S4kO3S4lO3S4mO3S4nO3S4o!x`&!w[:!wLM!w8L!vH05Q4RQ2CQ3SQ3U!}w&32!#;y6!zD>32!#;o+!#;_8p!yPJ!xN=!{jOQ2|fJO1!{oEq!w:8!viV4]Q3WQ!#4>$E!x`%r!z_?4Q4PQ4g!xhi!vd=!}H0!wJ:!u{d!}x5EO1Q3X!}xB!~2S!vQ%o!|;j!v'{!u%03Q4OQ2B!|k$X!|k'6!|kS6!|kCs!y,\!|}mI!|}Gt!v{:!wS~!wS%4]Q3YQ!#?;&Q!#?632c!#?6$u!#={%O3S4v!zK?2Q4MQ4f!}v~!}v1!wx8!xg;!w-~!w-9!~`5DO1Q3Z!~`T!zWF!wM6n!~rj!vm~!vmP!uY01Q4LQ2AQ3SQ3Z!#3J&9O2S4w!#3MP9!#3M9!}T+x!u,9!x-r!#3_RH!#3_Fy!w8:!x@~!x@Y4]Q3[Q4^Q1!$@{4!s%2C!#`t6O1Q1I!#4n-2bQ19Q2[!#4n$z!$,z%O3S4{!|G?0Q4JQ4e!#4n~!#4nA!yA8!zB:S4|Q!xR~!xRi!{?2!#rM%3\!#5[e!vJ8!xLDm!#5mi!~v:!}'~!}'r3nQ3~Q4IQ2@Q3SQ3\!#6E&<!#BiR<!#BiB}!tj9!xm~!xm%!#6TO3:fG!#6TF~!wG:!y#~!y#~!y#-4]Q3^Q4uQ29O3S5!|Z?3}Q4GQ4d!#6$~!#6$S!y#8!z:;!x5~!x5~!x5>!#6g2=Q3_!#6cw!w,8!yADl!#6ui!x=~!x=~!x=U!va0|Q4FQ2?Q3SQ3_Q!#Fa%!#Epx!x^X!#F<Q!#b2'!#6kC51!ve:!xu~!xu~!xu^4]Q3`Q!#FI$AO1O3S52!}+?{Q4DQ4c!#7G~!#7Ge!uV-|Q!x[~!x[~!x[n!#GR4AO1Q3a!#7m~!#7m,!s/5!#8#@!yy%k!#Gv~0Q!~`~!~`~!~`{a!#`<72tQ19Q48O1O6S53Q!$Xl$O3S54!x-?zQ4BQ4b!#3%~!#3%o!z]E!#IfRE!#9yF5!ygQ!#4t~!#4t~!#4t{?Q3c!#4p~!#4p?!yB=!sH,!{q+j!{qi!yH~!yH~!yH~!yHC!wQ0yQ4AQ2=Q3SQ3c!#W9&@!#W9R@!#fUA56!u&9!zb~!zbV!#G~P!$6;>fD!$5q%!#5FD7!{<~!{<~!{<~!{<b4]Q3dQ53Q2<O3S58!#47>xQ4?!$/G&!#4<RS59!ti9!{;~!{;E!{D/!}+;!z2~!z2~!z2~!z2[!#<j2AQ3f!#<j~!#<jH!xz9!zk:!y:~!y:~!y:~!y:s!wS,nQ3wQ4>!#3v&Q3SQ3f!$OG&X!#<aQ2X!#<aB:!u/9!zY~!zYZ!#<szQ4i!#<tB!#pA&5;!|+~!|+~!|+~!|+~!|+-!#6@2>Q3g!#6@~!#6@Z!zn/!|h;!y[~!y[~!y[~!y[~!y[&1WQ!y[6R!y[&S5<O2!#6v5gO4g00fIQ3v!#3='!sC/O6!#DK%2!%%2$XQ4>O3!sI,f!sf$gaS5=Q3w!sF%!sD-Q!%>P,i9S5>!sh&!%>U%Q22fBO!%7u,BO1O2S5?g00jPS5@Q1<Q1@O2S5AQ17!sK$<O2S5B!sY'@O2!s?'AO2!%9u$S5C!s/'D!sN'!s\$Eg00k8S5Fg00kTS5G!t,%f1!vc$000i2@2Ha!vo$@S5HQ5EQ5F!si'!t-+pB1!sF$IQ!to&DO2S5JQ!td,D!td,E!td,K!s/'L!t#&!tO&D!tO,!tI'M!tI1E!tI3Nf1Q1Wg00l8g00l^!uZ'O2Q5BeS5OO1S5PQ5Kf4Q!s3%QQ5Cp-0!s%+Q1!s%425Q1[g00m?S5Rg00mkS5S!%/a$nTS5T!yg$uO2S5UQ!s?$Q!s:&tO2S5V!s:1sO2S5W!s:1rO2S5X!s:1qO2S5YQ!t7'o=!s-&fQ10!#bH&O2!sT'oQ3p!y9%ZO3!s;'pO2S5[!$_;-g010GS5\O2!{;$[O1O3Q1!%IJ&113S5]!tR$!s+$!%IV$!|3$^f2!s5&6O2O4f1!sI05O2f3g011QS5_!|:$O4S5`O4S5a!%B-C!%Il7Q!%Ig8Q1!uu$!%I]%!$wB'5bQ1iQ!%IX%=O2S5cO4Q1lO7S5dQ!%IN98O6S5eO7!%CU+!tom!t_0z!tu+f!td+g!td;9O6S5h!td~!td':!td+i!td+j!td;:O6S5k!td~Q1k!tT+l!tT;;O6S5m!tTF!yR@h!u{-{O2S5n!tH+o!t$a!sz$2ZO2S5pg011oS5q!zj'VO2S5r!t8+s!t8,!t{Dg012VS5t!vK$!s+v1h!ts'IO2S5uO3S5vQ1kO3S5w!sA&3!u6$xO3S5yQ5iO3S5zQ!s6%{Q5fO3S5|Q5bO3S5}Q!si%~!sa']O2S60O3S61Q5cO3S62!sQ%63!sQ%64Q5nO3S65!s>&6Q5pO3S67!vN&O8!s$,!%N/@i2A4__x2!s4$Ai2B4__x!#>H$Bi2C4__x!sP%Ci2D4__x5!s4$Di2E4__x6!s4$E!s+$6i2F4__p!sr%Fi2G4__p!sr%Gi2H4__p!sr%H!#96A!%O3/f3O2S68f6O2S69Q13Q68f8O2S6:!s3&:O2S6;!s3&<O!%TV&!sJ$<Q1JQ10f:Q1VO!%U%%!$o~?!$p52f6!$oz%f7!s/'8!$o~8!%[j$!s>0S6=f:!s</f;O2S6>!#<t,!s+A!%V[&A!s+$B!s+$C!s+$D!s+$E!%Vy$!s+$F!s+$G!s+$Hf0!%VF%NO1Q1}!v3&yfM!s51L!s50Q1GfJO1O1S6?!s=&!%^k2G!%^k8S6@!$rX%HO2S6AQ6?!t,+!tC&!tY$f9f;f<f=f>f?O@!%Tz&I7__sat1!%Sh$Ii2J!s7&5!s7$Ji2K!s7&4!s7$K!s='L!s=&6!s7$L!se%!%TU$!xY'fO2e!#DL&5?Q5AQ5DQ5HQ5IQ5JQ5LQ5MQ5NQ5PQ5KQ!#@kKQ5R!#?d&!#@Q'!#@F'!#@;'!#@0'!#?}%Q5ZQ!#?F$S6BO3S6CO3S6DO3S6EO3Q!#?M0S6F!#?P&Q!#>T[5e!#9BAcQ1i!#4|&}O2S6G!#6q&6HO7S6I!#:`Y5h!tGBfQ1iQ!t<-JO7S6K!t<[k!t<Bi!t<2LO7S6M!t<[m!#9{Ak!t<2N!#<qD!#;#-!#<9U5nQ1iQ5u!tA+O!#;vH!#:o$67Q5bO3!xy-!%Ly0!s%h2`!$W]8!s$ES6PO2S6Q!#:{S!#:s$!#:k$!#:c$!#:[$!#:S-!#:K$!#:C$!#:;If6Q14f!%b,$S6RO2S6SQ13f8Q!s3%TQ13f:!s3&UQ13f<!s3$!#:%%9!#:%&f9!%%i%4Q3SQ6>!#93,6P!#8q~!#8q/!%da'fNO1O2S6V!s=2M!s=%W!s=2L!s=%X!s=/6?O2S6YQ6@Q!#8RE?f@!#8R&!#7`,J!#81-!#7~83gg0139S6ZO2eO8O6Q58g014BS6[Q3dQ2;!#8@+!x<?!#7q'6E!#6{3\!#6{+!#OH,5^f2Q!#Nq+6]f1Q5`O4S6^!#7HZ!#N-;7O6S6_O7S6`!#4WZgQ5eO7S6a!sg[jQ5hO7S6b!sg[lQ5kO7S6c!#5WCo!#IXMQ66!~k4!~i^!~cS3Q68f5O2S6d!s3&7O2S6e!s3&9O2S6f!s3&;O2S6gQ6<!#ERQTf5!#EF&!#EX/!#EO6!#Eg4!tR%h!#UI,6i!#3XE!#3RB!#E?>HO!#Dy$S6j!s8&G!s8+k!s8&F!s8+l!#EH+D!#82$m!s@&n!#Dw%BO2S6oQ6m!s_+!sx&!t9$f3f5f6f7f8O>S6p!#3L,!#D$'d!#D$r!#Bo~!#Bo'n!#>z1q!#VC[5hQ6H!sd]kQ6J!sd]mQ6L!#VwbkQ5qQ!#UZ'!#AV`p!#AV/!#3qIkg015aS6rg016HS6s!xt$Q!#VSrvQ5iO3Q5xO3Q5f!s0+cO3!#Bu$5uO3Q60O3Q5n!s:/S6tQ5p!s8&O3!#AU~!#AUT4!~,&uO2!#AR%!s0&:!s0+<!s0&JQ10f4!#AL':!#AL%7f6g016kS6vQ6P!#67M!#TW/!s/$9!#679:!#674;!s9/O2!#Be~!#Be'6VQ6WQ6XQ6Y!#An=Q6@!#Aqb7Q3eQ6vQ6ZQ3dO2O2e!#qO'!$?Z'dO4g017HS6wQ3xQ4@Q53Q4?Q!%~x+Q3dQ1WQ3iQ3jg018aS6x!#Uw&O2S6yO1S6zQ4VQ6yQ4WQ!sD,!sq%O4O2S6{!xi%6zg01:7S6|Q4@O1Q6{O3d!#rL,1;QS6}g01;oS6~Q2tQ49O2O1!#rV$S70O9!u8&z!#sa%3@Q4AO3!uC$cO4Q5=Q3y!s<%!s:%!t++Q5>!sT&!#sM1!#De@!#DJ,!#C}D!#CCD!#B|D!#B]D!#B>s5!#B>~!#B>A6dQ6eQ6fQ!#An-6h!#@NxQ!#>{8c!#>{/!x|l!#;u96_!#=A_e!#=A_h!#=AH!#>e<!#X,E!#W6J66!z<$Q!#IT~!#ITCf5!#T]%3f7!s0+9!s0+;!s0&4f8!#Tn'6i!#TaH!#H/\!#T#+HO1O2S71!s=2G!s=%2!s=2!%re$7!&:}/6mO2S74Q!#H,E:O>!|,33dQ!#T#,4Q6[Q3a!&;X$!|<B!#Sv+D!#Sv275!#Sv16]f1!#{t%3O2S76O4S77!#Sks6O6S78O7S79!{h[gQ6_O7S7:!sg[j!#TT$7;!sg[l!#TT$7<!#81O4!|s2!|qX!|kP3Q68f4O2S7=Q69Q6:Q6;!#RuKTf4!#CU&!#Rx/!#C^67O2S7!#_6,S7?!sD$!}X@!}R=!#C<9jQ6kQ6lQ6n!|UCO<S7@!#9]6a!#9]~!#9]7!#P^E!#lcD!#koD!#j{E!#jaD!#NnSQ6rQ!#Nd'6t!#M&5!#9>~!#9>6u!#9>'u!#9>'u!#9>'!s0$4f4!#L`'5Q!#L[$6=!#KAG!#9EX71Q72Q73Q74!zw;Q6o!#8Q<7Q3b!#Jd&a!#Jd0{Q4DQ2>Q3aO4Q6wQ3zQ4CQ53Q4B!$qI%Q2=Q3aQ1WQ!#JA=BO4O2S7A!#JA&Q6|Q4CO1Q7AO3dQ!#Ik%52g01<LS7BQ3`fA!|VF!#9\,!#9BD!#8`D!#8AD!#7zD!#7[Q3!#7[~!#7[6!#7Q47?!#6ElQ!#5m8`!#5mH!x=P!#5j978Q6HO7S7C!#<lY6_Q6JO7S7D!#=UZeQ6LO7S7E!sg[hQ6NO7S7F!yaI!#xC%3!#x;+2fO1S7GO2S7H!#xV$!#HQ3!#>\~!#>\%f4!#v2$7IQ6SQ6TQ6UQ!#ur$7?Q7G!#umD!#=XR!#5_E!#=X-J!zi33SQ3`!th&ZO2e!u=$!&]wT!xD91!$#LD6rg01=lS7K!s7$!x<%<O2S7Lg01>OS7M!%UD$!#3<&S7!y>$!#NK+7O!xHCS7P!wd%Q1uQ17f0!&aC$7QO!&^s$vQ17f!&oK$S7!x+$S!wV/S7Tf0fBf:!&_`&S7U!&dJ+AO2Q20O2eO5!#97%!%=='`!#97%{Q4EQ4zQ4D!&]Z'>Q3`!#97=!sS$!#97$V!#97/EO1Q7V!#\M-Q6}Q6~Q4;!#\C1W!#\C'}!#\C&9Q4FO3!ti$_!#\C%|!s<%!s:%!#\C0!sT$!#\CL!#:6~!#:6~!#:6+2!#:6~!#:6I>!#:6~Q15Q3_!#:6u!#9oD!#9PD!#91D!#8jJ6!#8L~!#8L=!#8B17?!#8:oQ!#7b5`!#Wl-0g01>mS7XQ3^!$[E%!tv6!#Wf+C!#Wf3Y!#Wf1!#Wa$2O2S7Zf1Q!#Wf$[!#WfZ!$Qu;5O6S7\O7S7]!#>|ZjQ!#XO$^!sg[l!#XO%_!#38O1!yy0!ywR!yq1!yh6!$Ix/!wL$`!#\6$aQ13Q7`f5O2S7b!s3&7O2S7c!#W1BTf3!#Vw&!#W1-S7d!#Vh-e!$I0$7f!$NG$7g!{,:!{#7!zy0f0!#V^%14Q!&;V$!$Gz%!s2&!#@<-f4f5f6O9S7!&xu%!uB'^O2e!v>6!zm-!zS\7\!#Fw%i!yOZ78!#Fw%j!sgZ6_!#Fw%k!#FwO1Q!#Fd9!zCtf3Q14f2!#{Q$7lO2S7m!#Uo$!s3%n!#Ur$!s3%o!#Fk&g!#FkA!yPG!#FV$!#g10!&B0%!yU@p!yU,3SQ3^!#F\-!$/r+1!&}_b!#:C9N!#Eo/O!&~'H7R!#E#+2!#Y=$2Q!'6O$!vW5!&~J$DO1f1f<O3!#8d03!uR$7!#8O%!sj&!#Er+!%lX'^!#Er%}Q4HQ4uQ4GQ29Q2?Q3^!#En>uQ4G!#En$q!#En/HO1Q7q!#En52v!#En1r!#En&40!#En&<Q4IO3!te$\!#En%~!s<%!s:%!#En0!sT$!#En%!~uc!#9hD!#9ID!#9&P5~!}e~Q7aQ7bQ!#8U'7f!}5[Q!#7'2\!#7'e!#6dD!#6ED!#5~J61!#5s~!#5s$7mQ7nQ!#5K$7g!#5C]Q!#4b/^!#C\,4{Q7BQ3[fC!{Q~!{Q{}!{Q~!{Q4e!{Ql[!{Q~!{Qw!$<1%}!#>Q~!#>Q,!{\/3SQ7e!#>%bQ!#=H2[!#=H-7PQ7Tf0fDf<!#Yv+s!#;u+C!#;u$C!#;12!&8&+[!#;1$40Q4KQ4zQ4J!'8{'@Q3[!#Y}AJ!#;5$t!#;5/KO1Q7tO3dQ!#Y^+42!#Y^,LO3!tJ$Z!#:n$41!s<%!s:%!#Y^3L!#:n~!#:n~iQ5|!~C~!~C4d!~ClZ!~C~!~Cx}!#:n~!#:n5e!~0l[!#:n-vQ7XQ3YfD!tK0!#W<+B!#W<3u!#W<17Zf1!$\n,7v!#W7Z!%$H;4O6S7wO7S7x!x,C!#VN<!#Wx$y!|ZP{!xL-!xJL!xD'!x;0!#V:/1O2S7z!#VA${Q13Q7z!$-A$|Q!#V,5Tf2!#Up&3O2S7}!$}_$7~!#KR6!xv-!xp&!#UI+!#N\/5f6O6S80!}<1Y!}<+!zA'!x\,!xG\7w!#TB$81!x+Z7\!#TB$82!#<oO{!#<o8!x7bf2Q14f!$[z%83O2S84!#so$!s3%5!#<v&~!#<v;!wn;!#Sg%!wn76!}v-SQ3Y!#=$6Ef=!#=$'87!#=$+!%<_$fD!#=$3!&ZP'Y!#=$%2Q4NQ4uQ4M!&ln'AQ3Y!#Q7AMO4O2S88!#=$/NO1Q88O3dQ!#Pp,4!#=$&6Q4OO3!tJ$X!#=$%3!s<%!s:%!#=$0!sT$!#=$/!z\W!#3CD!~|Rz!ykk7{Q!~Y+7}!yEIQ!}q3X!}q`!}RE!}3L{!}$q84Q!|b%7~!|ZLQ!|>0Y!#;6-rg01@LS89Q3WfE!t5'!#|Oj5lQ1oO7S8:!y`Py!vK+!vIF6!u''!#9J/0O2f1O2S8!$@L1T!s<%<!#9'$8=!v_-!vY'6!#8q$!#3w%6O3S8>!yr1W!yr%!vIp1o!#7{%?!#7{Oy!#7{6!vTPf1Q14f!%,2$O2S8@!#6S%8=!#7W5!vB/72!vB0A!yy-SQ3W!$';~!$';CQ!$'6$7LQ7MQ1?!$&~,O7S8B!w%+8B!vLCS8C!yt'!$&{&!'t&$8D!$&{/A!#d;/!s_$Ef0fFf>O2S8F!v;'!#9{&E!#9{$E!s_&!#9{+!&w:'W!#9{%4Q4QQ4`Q4P!'bA'BQ3W!#9{>`Q4P!#9{$G!#9{/QO1Q8G!$&|6:!#d408H!#:B'6!#:B&2Q4RO3!ti$U!#:B%5!s<%!s:%!#:B0!sT$!#:B+!xpY!#3=Qw!{gW!#3#'8<!{N7Q!~Z3U!~Z_!~;Ly!~0]!}w%8=!}o:Q!}_0W!#8Z-aQ89Q3TfF!uP4!#L=%!uU,!wTFv!u3&!u1;!vo'TO2S8If!#=U&8Ie!tMa!$qh'!#5o3!tX?3SQ3TQ7GO2S8J!vY$f!#?7,8J!#4w%8CQ!~5$Gf?O2S8K!sI'!~5'F!~5%F!~547Q!'?D%T!~5&6Q4T!}`$S!'45%!|T$T!~5BS!~5%L!~50TO1Q8LO3dQ!}n,3oQ47!%lc%0Q2{Q4UO3Q2DQ15!}s&7!s<%!s:%!}s0!sT%!$5q&!xzf1h!xzI15O2S8M!xz,M!xzcv!xoMT!xd43T!|+-1JQ3mg01AjQ24Q2DO2Q5<O3eQ3h!wh+!w3$g01CHS8N!w>$|!$`k%8OQ!s8%3PO2O3S8P!s[+1J!sf1Q2{!s/&1!%e:$f0O3S8QO3!sF'!'lo%Q2N!'42$!s3%!'k#,!'m$+!'j=-!'k=+!'h[-!'jS+!'i4&Q2U!'i|,!sR/!'iE'fA!s;'!'hw&4[Q!'h\C8RO3i2M1lpB012M!vX4Q!vS+!'Wc$8S!vS'N!vS%T!vSM!sx3!$eQ$8U!s>&32Q8Q!tg'Q8R!%j8%!tb?!'Y3$8V!tb'L!tb%W!tbU!tS-!sF8O!sF'6!ts-!tyL!&n:$O2S8X!s8'J!ty%Y!ty~6!sF9S!sF'9!uA$S8Z!y+3!uJI=O2S8[!s4'H!uF%\!uF~!uFE!sF8!wH'!yC&]!sU'<!x84!uxS:!+$M$S8^!s8'F!u|%_!u|~!u|Z!um-!sF8!u6$4ZO2S8`Q!y%7!v;S?O2!s1'D!v4%a!v4~!v4z`!sfB!xv'!%uN$8b!yi@O!v^PA!v^,B!v^%c!v^~!v^~!v^?b!s=8!s:6fA!s6'O3O3S8d!t#'@!w9J!s$%!w?;!'~U$!v}~!v}wf0!seB!v|9!vZ/!sF7!s:74[!wE,S8e!#A-+X!s>/f!w/,S8g!s/'hO!wW>!wY=!#Ai$!wYR!v1,!{W~!{W>!#C,%!uj'S8i!s/'j!s/'k!usIE!zNV!#ES/!ux9f0Q!tPKD!tPy!#G30!wN9f0Q!vO'!tzG!+2@$!tz~!tz?!#I=0!yN9f0Q!xx'!uLOA!uL~!uLf!#Kq0!{xA!sn?f0Q!#34&!s$A!vH9f@!vC8!'ob$!+4%&!'pI'!+4D4!+4#'!+3b4!'rD+!+30&!+2k4!'pv+!+2D<2w!wd2!si2!'vMI!x'0!si1!'vHJ!xJ0!sN%8!x<2!t#2!'uH@!xR0!sv4!#QS+0!s~-!sD$8e!#QSC!s$]!|a;;!y@~!y@~!y@~!y@~!y@ZA!s~-!yQ'!y?~!y?,1!#V5+2YO!#68&2;!#4[&O3S8lg01CcS8m!sA%O2O!#6<%f!+4u-8nQ!sH$f@!sG$!#7aM!#7=,!#7a;!#7=,!#7a;!#7=,!#7a;!#7=,!#7a;B!snF!+Fy'!sA3!s:08nO3S8o!st'!#EQF8lO3Q!#E'-!s$GQ2YO3eQ8^g01DAS8pfAQ7U!wN$8XQ8pfCQ7s!s5%Vg01EcS8qfDQ87!s:%SQ8qf!tT+!#m`Q!#tr+!$xoE8rQ10Q8DQ!$xH18sQ!#tI&!ta%OQ8qfFQ8rQ8sQ!#iU&!sA%[g01GFfB!$\Rb!$\0-N!u0CQ10Q7QQ7R!u,/!$[g+!$GY'!s+$8!{hP!#Hm+!#I59!#Hm'!#I59!#d%&!#I5:X!sF'!#Qf9[!sfB^!s=9!{=<8c!zpE!s$,!zz'!#UL$CO2g01HkS8t!s6$A!+#B$!vl~!vl~!vlH8a!vBEO!vF4EO2Q!vA&?Q3D!vA~!vA~!vA48_!u~SG!u~,!'6}%F!v&~!v&o8\!u\MI!u\,=Q3H!uX~!uXO8Y!u2GK!wh/CO1Q3J!u6~!u6/8W!thAM!th+!'lZ&L!thj8T!tB;O!tB/EO1Q3N!tBJ8P!st5Q!st/FO1Q3P!st3!sP&RO2!sa%O7i2N3H1!#:|$Ni2O3H1!#:[$Oi2P3H11!s3$Pi2Q3H1!#y|$Qi2R2H9!s2$Ri2S2H8!s2$Si2T2H!#;;$Ti2U2H!$=6$U!&Zw'!s+G120i2V3sfx!s3$Vi2W1h!s1$Wi2X1n!s1$Xi2Y6want_!sA%Yi2Z!s6%!sF%Zi2[4kind!s4$[i2\4slot!s4$\o").
Qed.

Lemma line_expect_alloc_short : renders FMT_expect_alloc_short [] (s"expect alloc short FAIL" ++ [10]).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Lemma line_expect_alloc : forall want got (ok : bool), 0 <= want < 2^64 -> 0 <= got < 2^64 ->
  renders FMT_expect_alloc [PA_lu want; PA_lu got; PA_s (if ok then s"pass" else s"FAIL")]
          (s"expect alloc want=" ++ udecZ want ++ s" got=" ++ udecZ got ++ s" " ++ (if ok then s"pass" else s"FAIL") ++ [10]).
Proof. intros. assert (zlength (if ok then s"pass" else s"FAIL") = 4) by (destruct ok; reflexivity). pp_line. Qed.

Lemma line_expect_unknown : forall sub, 0 <= sub < 2^32 ->
  renders FMT_expect_unknown [PA_u sub] (s"expect unknown sub=" ++ udecZ sub ++ s" FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

(* ================================================================= *)
(** ** dsl_snap lines *)
(* ================================================================= *)
Lemma line_snap_slot_noser : forall (i : N) kind, Z.of_N i < 2^31 -> -2^31 <= kind < 2^31 ->
  renders FMT_snap_slot_noser [PA_i (Z.of_N i); PA_i kind]
          (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ kind ++ s" ser=-" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_snap_slot : forall (i : N) kind (n : N) h (sfx : list Z),
  Z.of_N i < 2^31 -> -2^31 <= kind < 2^31 -> Z.of_N n < 2^64 -> 0 <= h < 2^64 -> zlength sfx <= 16 ->
  renders FMT_snap_slot [PA_i (Z.of_N i); PA_i kind; PA_lu (Z.of_N n); PA_lu h; PA_s sfx]
          (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ kind ++ s" ser=" ++ udecN n ++ s"/" ++ hex16 h ++ sfx ++ [10]).
Proof. intros. pose proof (zlength_nonneg' sfx). pp_line. Qed.

Lemma line_snap_digest : forall dg st ok err skip last (live : N),
  0 <= dg < 2^64 -> 0 <= st < 2^64 -> 0 <= ok < 2^64 -> 0 <= err < 2^64 -> 0 <= skip < 2^64 -> -2^31 <= last < 2^31 -> Z.of_N live < 2^32 ->
  renders FMT_snap_digest [PA_lu dg; PA_lu st; PA_lu ok; PA_lu err; PA_lu skip; PA_i last; PA_u (Z.of_N live)]
          (s"snap digest=" ++ hex16 dg ++ s" steps=" ++ udecZ st ++ s" ok=" ++ udecZ ok ++ s" err=" ++ udecZ err
           ++ s" skip=" ++ udecZ skip ++ s" last=" ++ sdecZ last ++ s" live=" ++ udecN live ++ [10]).
Proof. intros. pp_line. Qed.

(* ================================================================= *)
(** ** dsl_unreached, the summary line, dsl_report *)
(* ================================================================= *)
Lemma line_expect_unreached : forall n budget, 0 <= n < 2^64 -> 0 <= budget < 2^64 ->
  renders FMT_expect_unreached [PA_lu n; PA_lu budget]
          (s"expect unreached n=" ++ udecZ n ++ s" budget=" ++ udecZ budget ++ s" FAIL" ++ [10]).
Proof. intros. pp_line. Qed.

Lemma line_summary : forall (name : list Z) rep st ok err skip chk fail out dg,
  zlength name <= 64 -> 0 <= rep < 2^32 -> 0 <= st < 2^64 -> 0 <= ok < 2^64 -> 0 <= err < 2^64 -> 0 <= skip < 2^64 ->
  0 <= chk < 2^64 -> 0 <= fail < 2^64 -> 0 <= out < 2^64 -> 0 <= dg < 2^64 ->
  renders FMT_summary [PA_s name; PA_u rep; PA_lu st; PA_lu ok; PA_lu err; PA_lu skip; PA_lu chk; PA_lu fail; PA_lu out; PA_lu dg]
          (name ++ s" rep=" ++ udecZ rep ++ s" steps=" ++ udecZ st
           ++ s" ok=" ++ udecZ ok ++ s" err=" ++ udecZ err
           ++ s" skip=" ++ udecZ skip ++ s" chk=" ++ udecZ chk
           ++ s" fail=" ++ udecZ fail ++ s" out=" ++ udecZ out
           ++ s" digest=" ++ hex16 dg ++ [10]).
Proof. intros. pose proof (zlength_nonneg' name). pp_line. Qed.

Lemma line_report : forall (what : list Z) rc (n : N) h,
  zlength what <= 64 -> -2^31 <= rc < 2^31 -> Z.of_N n < 2^64 -> 0 <= h < 2^64 ->
  renders FMT_report [PA_s what; PA_i rc; PA_lu (Z.of_N n); PA_lu h]
          (what ++ s" rc=" ++ sdecZ rc ++ s" n=" ++ udecN n ++ s" h=" ++ hex16 h ++ [10]).
Proof. intros. pose proof (zlength_nonneg' what). pp_line. Qed.
