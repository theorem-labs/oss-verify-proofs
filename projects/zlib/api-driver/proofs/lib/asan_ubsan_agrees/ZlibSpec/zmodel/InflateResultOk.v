(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (Part D, the inflate DU lift,           ;              ,          ): the model RESULT facts the lift's post
   needs, infl_result_ok, with       's exact text at ivar_16 (proved at any variant). From a CAR state, inflate_p's
   z_stream result has its totals and adler in u64, data_type and rc in i32, byte output, and as msg the call's own code
   or one of inflate's literals 10 .. 27 (             ):
   - a stream error: the call's own z_stream (zcall_ok), zero output;
   - the loop's returns (NEED_DICT / MEM / SYNC): the loop's call record. Its totals, adler, data_type and outbuf bytes
     come from InfcLoop.inf_loop_exit on the padded entry record (InfcCall.entryc; CINV of the padded record holds the
     plain fields), the rc from InfcLoop.inf_loop_rcc (RR), the msg from the msg frame below;
   - the leave: wrap64 totals, UPDATE_CHECK or the call's adler, dtv from bits < 64, rc = ir_ret (RL) or BUF / MEM error.
   (`0 <= zr_consumed` is not claimed: after an inflatePrime the fast path can hand back bytes below next_in.)
   The msg frame: every arm sets msg only to an MSG_ literal in 10 .. 27 (inflate_fast's breaks included), so the msg
   stays the call's code or such a literal; a one-sided invariant over the AM monad in InflateIeqFrame's style. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateInv InflateInvW InflateInvC InflateInvCall
  InflateInvApi InflateInvRun InflateRc HarnessFacts InflateLeave.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateCall InflatePHead InflatePad InflateTin InfcCall InfcLoop
  InflateIeqFrame InflateIeq16.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateResultOk () := KReplay.lz_vm "##cFI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!t%l<!t%&State=i!s3%_state00!uw,7Numbers7BinNums1Z!tRn!uU2s00C;!t%j?!t%&ResultOk3Msg7fmsg_okC!u6w6dodistK!y215Logic4True01K!ym@1!ym<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4landC!yJx7code_opK!yB?2!sD=8positive!sKI3!t6@1!}i<4bool!zrz5fstep00!wb=ltb!wDl6ZIface6wrap32!tB=sub!{Hx5f_out!t%zdrop!t%x9fset_dis!u0y6f_bits!|qy9!|q$!t-}8!t-$val!}7G1!xhzpull!{3=add!w~{!y&~_hol!u-y5zmas!#:`x5x_beg!#9|<and!#3_x7x_whave!wSyx_saneK!#8N}2!v4yfset_!#5lm!~Y03BAD!#?v;6option!~Qn!#:Z%QMSG_invalid!}6$ance_too_far_back!wn~!#4py9copy_tail!t,x;!t,$while3!}4|nex!#5ax4f_!#=n~_from!yIx7fromptr!yKz7x_wsiz!#5Ix5f_len!u-y!zL$!xAz8!xA$len!x@~tr!#7Uy8!v8$do3!#7Vx!#N+$at!t+y;is_distcode!#8BrI!#8B7code!#9v;4list01I4!#DD%9micromega:ZM!s1';!#DY$!tp$!#WX-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#To-!uO81!v6<8B!t\&C!y#@CZ!sT$Checker_sound!#Z,72eq!#Z'=!#V/$!#VO2!s`,0!tTA=!tT0C!yo<4f!xZ5!t3%3and!#VR=2le!#\7@2".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Ltac unfold_msgs := unfold MSG_NULL, MSG_incorrect_header_check, MSG_unknown_compression_method, MSG_invalid_window_size,
  MSG_unknown_header_flags_set, MSG_header_crc_mismatch, MSG_invalid_block_type, MSG_invalid_stored_block_lengths,
  MSG_too_many_length_or_distance_symbols, MSG_invalid_code_lengths_set, MSG_invalid_bit_length_repeat,
  MSG_invalid_code_missing_end_of_block, MSG_invalid_literal_lengths_set, MSG_invalid_distances_set,
  MSG_invalid_literal_length_code, MSG_invalid_distance_code, MSG_invalid_distance_too_far_back, MSG_incorrect_data_check,
  MSG_incorrect_length_check.

(** ** the msg frame: the call's msg stays the input's code m0 or becomes one of inflate's literals 10 .. 27 (              
    a range would allow code 9, which has no table entry) *)
Section Msg.
Variable m0 : Z.
Definition mok (c : icall) : Prop := ic_msg c = m0 \/ 10 <= ic_msg c <= 27.
Definition mkeep {A} (m : AM A) : Prop := forall w, mok (w_c w) -> mok (w_c (InflateIeqFrame.aw (m w))).

Lemma mk_bind : forall {A B} (m : AM A) (f : A -> AM B), mkeep m -> (forall a, mkeep (f a)) -> mkeep (abind m f).
Proof.
  intros A B m f Hm Hf w H. unfold abind. specialize (Hm w H).
  destruct (m w) as [a w'|w'|rc w']; cbn [InflateIeqFrame.aw] in Hm |- *; [exact (Hf a w' Hm) | exact Hm | exact Hm].
Qed.
Lemma mk_ret : forall {A} (a : A), mkeep (aret a).          Proof. intros A a w H. exact H. Qed.
Lemma mk_leave : forall {A}, mkeep (@aleave A).             Proof. intros A w H. exact H. Qed.
Lemma mk_return : forall {A} rc, mkeep (@areturn A rc).     Proof. intros A rc w H. exact H. Qed.
Lemma mk_aget : mkeep aget.                                 Proof. intros w H. exact H. Qed.
Lemma mk_agets : forall {A} (f : iw -> A), mkeep (agets f). Proof. intros A f w H. exact H. Qed.
Lemma mk_gs : forall {A} (f : inflate_state -> A), mkeep (gs f). Proof. intros A f w H. exact H. Qed.
Lemma mk_gc : forall {A} (f : icall -> A), mkeep (gc f).    Proof. intros A f w H. exact H. Qed.
Lemma mk_gr : forall {A} (f : iregs -> A), mkeep (gr f).    Proof. intros A f w H. exact H. Qed.
Lemma mk_us : forall f, mkeep (us f).                       Proof. intros f w H. exact H. Qed.
Lemma mk_ur : forall f, mkeep (ur f).                       Proof. intros f w H. exact H. Qed.
Lemma mk_uc : forall f, (forall c, mok c -> mok (f c)) -> mkeep (uc f).
Proof. intros f Hf w H. exact (Hf (w_c w) H). Qed.
Lemma mk_amodify : forall f, (forall w, mok (w_c w) -> mok (w_c (f w))) -> mkeep (amodify f).
Proof. intros f Hf w H. exact (Hf w H). Qed.
Lemma mk_PULLBYTE : mkeep PULLBYTE.
Proof. intros [s c r] H. unfold PULLBYTE. cbv zeta. cbn [w_r]. destruct (ir_have r =? 0); exact H. Qed.
Lemma mk_crc_input : forall copy, mkeep (crc_input copy).
Proof. intros copy w H. exact H. Qed.
Lemma mk_NEEDBITS_k : forall k n, mkeep (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply mk_ret|].
  apply mk_bind; [apply mk_gr|]. intros b. destruct (b <? n); [| apply mk_ret].
  apply mk_bind; [exact mk_PULLBYTE | intros _; apply IH].
Qed.
Lemma mk_DECODE_k : forall k p index need, mkeep (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k]; unfold HOLD.
  - apply mk_bind; [apply mk_gr | intros h; apply mk_gs].
  - apply mk_bind; [apply mk_gr | intros h]. apply mk_bind; [apply mk_gr | intros b]. apply mk_bind; [apply mk_gs | intros e].
    destruct (need e <=? b); [apply mk_ret|]. apply mk_bind; [exact mk_PULLBYTE | intros _; apply IH].
Qed.

(** inflate_fast: a break sets msg to an MSG_ literal *)
Definition fmsg_ok (st : fstep) : Prop := match st with FBreak _ _ (Some m) => 10 <= m <= 27 | _ => True end.
Lemma dodist_msg : forall k x s here f, fmsg_ok (dodist k x s here f).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateResultOk ()) [] "##qxp%1p%2p%3p'2g0000S10g000OQ!s-$10S11g002KS12g0041S13g004OS14g005jS15g007OS16f4f3f2f1f0O5O1i201fpB1120i214here!s4$1i221s!s1$2i231x!s1$3S17i241kpB0124Q11Q12Q13Q!t5$8kS18Q15Q16g009G!t6/e!sX$0!s+$1!s+$2!s+$3Q10Q17!sp29fS19g00:DS1:g00:aS1;g00;?S1<f1O1g00<]S1=g00=;S1>Q!s%'g00=`S1?O1!s$%S1@O1O2g00>ES1AO2O1S1Bg00>cS1CQ1C!t~$Cg00?CS1Df0!s9$Dg00@`S1Eg00A=S1Fg00BTS1Gg00C1S1Hg00DLS1Ig00EgS1J!s\$4Q!sW$GFS1KQ1JQ1If2g00HbS1Lf3O1O2S1Mg00JBS1N!s7'OO1Q1;Q1<f3O1Q!uH$KaS1PQ!s%&!u@-QO2S1RO2!t;+Q1Kg00LFS1Sf5Q1OO2S1TO1Q!sK%!s:$TO2Q1Tn010!s#$20000Q1O!s7-100S1UQ!uZ$MaS1Vg00N>S1WQ1U!tj&Fg00OZS1X!s9$!wD$Q6S1YQ1RO1O2O2O1O2!tD$S1ZO1S1[g00RQS1\f5!sG$1S1]Q1WQ!sD%^!u9&Dg00SlS1_!vV%TJS1`f5O1Q1FQ1GQ1^Q1]!sc%aO2Q19Q!xz$UgS1b!sM%!x=$O2S1cg00WCS1dg00X`S1eQ1ZQ1aO2S1fg00Z=S1gg00[WS1hQ!|%$\9S1iO2S1jO3g00]kS1kg00_HS1lf5g00`gS1mf5!w2':g00bHS1n!tH+!xa/ceS1og00e?S1pQ!tB$f^S1qQ!yH$h=S1r!s^%oQ1fO1S1s!u0'tO1S1ug00iZS1vQ!s6%wO2Q1pg00k5S1x!t]$lRS1yQ1t!v:'wQ1u!sj%O2S1zg00n0S1{!sB$HQ1zO1!w6$z!wE%O2Q1t!xb01!y[-!uJ&s!yp0oQ1eQ!uC$Q!u>$Q1VQ!u<'!sW$O2Q!u=,|!tf'oQ1|!sI-!sD%}O1S1~Q1vQ!s1$20!t80!tM&v!t<$xf5Q1yQ1}!sw&20Q1~!u_'!tX$A!sz$21!tP%!sY-eQ2!tG,S22!ta'vQ22!wB%22!tb'O2S23Q!vN+2!}2$W!s-$!vN&21!vN3}!v_<o!vG1!vn,!tX%4O1S25!tW$!s1$6!u/124!ub'6Q25!tn,7!tn-7!tn&7!tn,4!t]1!s4?!}Y%!u53kQ!{Q&oOS28f5!tb$Z!tC'[Q1^!tZ'!sd7CQ1DQ1:!#4j/!#7+&@!#4`%29O2!|:&6f7f5f4g010mS2:!s0$2KS2;f4O1!yr$N!sk%;Q1XQ1MO1Q1Y!t$&!tS&3S2<Q1MO5Q1dQ1MQ1gQ!~+&13mS2=O2S2>O3S2?!#5E0!v&21f0!w{$F!|:'IQ!#7f,Q!#7a'1Q1Lf!|J&N!s/%S2@!tq&<f!yi$QO2S2!~j/!se$Sf4Q2@O2S2BO1Q!sF%!s:$BO2Q2B!#7312@!#7312C!tk$V!x_$C!t?&FQ1X!s4$!v7%2AO!#6w+2AO2S2DO1Q1\f4!y8%!sc$D!u4%!#;,+Q!#;$+Q1_!t~$`f6O!#6p'W!v+<3Q1L!t&%S2EQ1N!s2'F!v/+4!v/+G!v/56Q2FO2S2HO1Q!sF%!s:$HO2Q2H!v/3F!v/3I!v/-I!v/0I!v/+G!v//GO2S2JO1S2K!xW,!s7%LQ1\f6!|U'O1S2MO!#9S%Q1b!v'%!#9N%!y~$eQ2JQ2MO2S2N!z1$jO3S2O!|M&6Q1mf6!#8s'Q1n!sh+!~~32N!~~'r!sJ%oQ2NO1S2P!#3-&QO1S2RQ1vQ!s1%S!#3-'6Q1yQ2Q!#3-&SQ2R!#3-+T!#3-,T!xh&T!uW'Q2Q!#8F=6O1Q2PO!#8F6!t},V!u$+!sW$O2Q!u%,U!#8F+2U!sI-!sD%VO1S2W!uG$!s1$X!t80!vI&v!uZ0V!uZ'XQ2W!uZ'!#8F-YO1!v511eQ2Y!tG+S2Z!#8F,Z!w-&Z!x^+2S2[!vN-[!vN&[!vN,Y!vN22V!#8F@!vG,!vn,!tX%\O1S2]!tW$!s1$^!x>2\!ub'^Q2]!tn,_!tn-_!tn&_!tn,\!#8Fg6Q28f6!u6$J!t>&2LQ2K!tU'!s_5!#67$c!#3U5!|4$!#3?:4Q1L!#>m&N!#=2&`!#3<'5!#3<'a!#3<47Q2`O2S2bO1Q!sF%!s:$bO2Q2b!#3<2`!#3<2c!#3<,c!#3</c!#3<'aO!#3<,aO2S2d!#5b+2dO1!#3E,!s4$\f!#<q'!uA%e!~s'!vw&7Q1mf7!~p07!~p;e!~p,7!zh&eO1S2f!t''gO1S2h!yX$!s1$i!yX+7!yX$g!yX'iQ2h!yX,j!yX-j!yX&j!yX,g!~p>7O1Q2f!~p9e!~p0!u$$!sW$O2Q!u%,k!~p-k!sI-!sD%lO1S2m!uG$!s1$n!~p27!~p/!uZ%l!uZ'nQ2mO!~p6oO1!v511eQ2o!tG+S2p!~p-p!w-&pO!~p-q!vN-q!vN&q!vN,o!~p3l!~pB!vG+!vn,!tX%rO1S2s!tW$!s1$t!x>2r!ub'tQ2s!tn,u!tn-u!tn&u!tn,r!~paO1f0g015WS2vg0167S2wO1g016cS2xQ!s3&7CS2yQ13!s3%aS2z!s3'8?S2{g018cS2|!s;'9NS2}g019mS2~Q2~g01:MS30g01:mS31Q!sQ&Q2}Q!sG$Q!sB$;QS32!#CZ$<<S33Q13!#E-&P!s+$!#Rm+34O2S35g01<_S36Q!sS,P!#E^&!#SE&S37O1S38!s2%9O2S3:O4g01=FS3;O7Q!t^9Q!tY$Q3:Q!t,3PQ37!tU'<O2S3=O4Q3;O7O7g01=f!st+30O2S3>g01>Hf0f2g01?:Q1Cg01?TS3?O2g01@4!s8%@Nf0f2O2Q3?O3dg01A:!tB$Af1O3O4S3@i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7g01AYS3Ag01B4S3BQ34Q39O2Q3BQ39Q3<O2O2f0i287__arith!s^$8Q3A!sI$4Q1i!sT%1i!sT&eQ15Q2OO1eQ18i291bn0112901!#6u$!sg$9Q18!s=9:!#Gd,!#J<,!#9I36f8f6f5Q2:f5Q2;!#8u$V!#EN%!#JC%2EO!#JC&4!#JC+Q2E!#J@$2EQ1gQ2>O3!#8x0O1f0f6f5f4Q!#Jn$4Q2v!{L$Q!{T&Q!{O&Q!{J&Q2{!y59!yL@5!yL1>Q!z>'CO2S3D!yG&!skBD!sk$!yt,Q3>Q3@!xm%!xa%!xX%!wx,3C!xN&C!xN+!xC32=!sI%2=!xC0?O1e!w|&!vI%1!w|%!x80!s:&!ws+Q1B!s/'!#MjE0Q1Lf!wq$S3EQ1N!s2'!#Jd+1O!#>N%3!#Jd53Q3FO2S3HO1Q!sF%!s:$HO2Q3!#Jd23!#Jd23!#Jd,3!#Jd/3!#Jd'3!#Jd-3GO2S3JO1S3KQ1\!#`?$O1S3L!si$!s?$M!ts&!#Me,3O!#>s&3MQ3L!sY%NO!#K&,!sH$!#K&03JQ3NO2S3O!#?513Q1mf3!#?5/!se'!#9m23O!#?5+!sJ$oQ3OO1S3!#Eg&3QO1S3RQ1vQ!s1%!#K#+3Q1yQ3!#K#&3SQ3!#K#+3!#K#,3!#K#%3!#K#+3!#K#>3O1Q3!#K#8!t},V!u$+!sW$O2Q!u%,!#K#,3U!sI-!sD%VO1S3W!uG$!s1$!#K#2!s{$v!uZ0!#K#&3XQ3!#K#63!#K#-3!#?5%3Y!tG+S3!#K#,3!#K#%3!#K#-3!#K#,3!#K#%3!#K#+3!#K#23!#K#A!vG,!vn,!tX%\O1S3]!tW$!s1$^!x>2!#K#&3^Q3!#K#+3!#K#,3!#K#%3!#K#+3!#K#h3Q28f3!u6$!#K#&3KQ3M!tU'O!#\BC1!#8r06f5f3f2Q2:f2Q2;!#Yw$V!#3K%!#8a%3!#8a+1!#8a,3!#8a%3!#8a9!#AF2e!#o'&1BPf5O1!#o/Gi2:2IH!s2$:!#p,$f0O4!s0%o").
Qed.
Lemma dolen_msg : forall k x s here f, fmsg_ok (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; cbn [dolen]; [exact I|]. cbv zeta.
  repeat match goal with
         | |- fmsg_ok (if ?b then _ else _) => destruct b
         | |- fmsg_ok (FCont _) => exact I
         | |- fmsg_ok (FBreak _ _ None) => exact I
         | |- fmsg_ok (FBreak _ _ (Some _)) => cbn [fmsg_ok]; unfold_msgs; lia
         | |- fmsg_ok (dodist _ _ _ _ _) => apply dodist_msg
         | |- fmsg_ok (dolen _ _ _ _ _) => apply IH
         end.
Qed.
Lemma fast_trip_msg : forall x s f, fmsg_ok (fast_trip x s f).
Proof. intros x s f. unfold fast_trip. cbv zeta. apply dolen_msg. Qed.

Lemma mk_inflate_fast : forall w, mok (w_c w) -> mok (w_c (inflate_fast w)).
Proof.
  intros w H. rewrite InflatePad.inflate_fast_eq.
  set (x := InflatePad.fx_of w). set (n := 8 * ic_avail_in (w_c w) + ic_avail_out (w_c w) + 80).
  assert (Q : match snd (iterZ n (InflatePad.fstepF x (w_s w)) (fun f => (f, None)) (InflatePad.f0_of w)) with
              | Some (_, Some m) => 10 <= m <= 27 | _ => True end).
  { rewrite iterZ_nat.
    pose proof (InflateIeqFrame.iterK_nat_inv (fun _ => True)
                  (fun b : ffs * option (Z * option Z) => match snd b with Some (_, Some m) => 10 <= m <= 27 | _ => True end)
                  (Z.to_nat n) (InflatePad.fstepF x (w_s w)) (InflatePad.f0_of w)) as G.
    destruct (iterK_nat _ _ _) as [a|b]; [exact I|]. apply G; [| exact I].
    intros a _. unfold InflatePad.fstepF. pose proof (fast_trip_msg x (w_s w) a) as M.
    destruct (fast_trip x (w_s w) a) as [f'|f' mode [msg|]]; cbn [fmsg_ok] in M.
    - destruct (_ && _); exact I.
    - exact M.
    - exact I. }
  destruct (iterZ _ _ _ _) as [f mm]. cbn [snd] in Q. unfold InflatePad.fast_fin. cbv zeta.
  destruct mm as [[mode [msg|]]|]; unfold mok in *; cbn; [right; exact Q | exact H | exact H].
Qed.
Lemma mk_fastmod : mkeep (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply mk_amodify. intros [s c r] H. cbn [LOAD w_c wset_r]. apply mk_inflate_fast. exact H.
Qed.

Ltac mk_hyp := match goal with H : mkeep ?a |- mkeep ?b => constr_eq a b; exact H end.
Ltac mk_leaf :=
  lazymatch goal with
  | |- mkeep (aret _) => apply mk_ret
  | |- mkeep aleave => apply mk_leave
  | |- mkeep (areturn _) => apply mk_return
  | |- mkeep aget => apply mk_aget
  | |- mkeep (agets _) => apply mk_agets
  | |- mkeep (gs _) => apply mk_gs
  | |- mkeep (gc _) => apply mk_gc
  | |- mkeep (gr _) => apply mk_gr
  | |- mkeep (us _) => apply mk_us
  | |- mkeep (ur _) => apply mk_ur
  | |- mkeep (uc _) =>
      let Hm := fresh "Hm" in
      apply mk_uc; intros [? ? ? ? ? ? ? ? ? ? ?] Hm; unfold mok in Hm |- *;
      cbn [ic_msg icset_msg icset_total_out icset_total_in icset_adler icset_outbuf icset_data_type icset_next_in icset_avail_in
           icset_next_out icset_avail_out icset_input] in Hm |- *;
      first [exact Hm | right; unfold_msgs; lia]
  | |- mkeep PULLBYTE => exact mk_PULLBYTE
  | |- mkeep (crc_input _) => apply mk_crc_input
  | |- mkeep (NEEDBITS_k _ _) => apply mk_NEEDBITS_k
  | |- mkeep (DECODE_k _ _ _ _) => apply mk_DECODE_k
  | |- mkeep (amodify _) =>
      first [ let Hm := fresh "Hm" in apply mk_amodify; intros [? [? ? ? ? ? ? ? ? ? ? ?] ?] Hm; exact Hm | mk_hyp ]
  | |- mkeep (fun _ => _) =>
      let Hm := fresh "Hm" in
      intros [?s ?c ?r] Hm; cbv beta;
      repeat match goal with |- context [match ?t with _ => _ end] => destruct t end; exact Hm
  | |- _ => mk_hyp
  end.
Ltac mk_t :=
  repeat first
    [ solve [mk_hyp]
    | match goal with |- mkeep (if ?b then _ else _) => destruct b end
    | match goal with |- mkeep (match ?t with _ => _ end) => destruct t end
    | lazymatch goal with |- mkeep (abind _ _) => apply mk_bind; [| intros ?] end
    | solve [mk_leaf]
    | progress unfold NEEDBITS, BITS, HOLD, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad, set_adler_check,
                      CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat, name_like ].

Section ArmsMk.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma mk_arm_DONE : mkeep arm_DONE.                    Proof. unfold arm_DONE. mk_t. Qed.
  Lemma mk_arm_HCRC : mkeep arm_HCRC.                    Proof. unfold arm_HCRC. mk_t. Qed.
  Lemma mk_arm_COMMENT : mkeep arm_COMMENT.              Proof. pose proof mk_arm_HCRC. unfold arm_COMMENT. mk_t. Qed.
  Lemma mk_arm_NAME : mkeep arm_NAME.                    Proof. pose proof mk_arm_COMMENT. unfold arm_NAME. mk_t. Qed.
  Lemma mk_arm_EXTRA : mkeep arm_EXTRA.                  Proof. pose proof mk_arm_NAME. unfold arm_EXTRA. mk_t. Qed.
  Lemma mk_arm_EXLEN : mkeep arm_EXLEN.                  Proof. pose proof mk_arm_EXTRA. unfold arm_EXLEN. mk_t. Qed.
  Lemma mk_arm_OS : mkeep arm_OS.                        Proof. pose proof mk_arm_EXLEN. unfold arm_OS. mk_t. Qed.
  Lemma mk_arm_TIME : mkeep arm_TIME.                    Proof. pose proof mk_arm_OS. unfold arm_TIME. mk_t. Qed.
  Lemma mk_arm_FLAGS : mkeep arm_FLAGS.                  Proof. pose proof mk_arm_TIME. unfold arm_FLAGS. mk_t. Qed.
  Lemma mk_arm_BAD : mkeep arm_BAD.                      Proof. unfold arm_BAD. mk_t. Qed.
  Lemma mk_arm_MEM : mkeep arm_MEM.                      Proof. unfold arm_MEM. mk_t. Qed.
  Lemma mk_arm_SYNC : mkeep arm_SYNC.                    Proof. unfold arm_SYNC. mk_t. Qed.
  Lemma mk_arm_LENGTH : mkeep arm_LENGTH.                Proof. pose proof mk_arm_DONE. unfold arm_LENGTH. mk_t. Qed.
  Lemma mk_arm_CHECK : mkeep arm_CHECK.                  Proof. pose proof mk_arm_LENGTH. unfold arm_CHECK. mk_t. Qed.
  Lemma mk_arm_COPY : mkeep arm_COPY.                    Proof. unfold arm_COPY. mk_t. Qed.
  Lemma mk_arm_COPY_ : mkeep arm_COPY_.                  Proof. pose proof mk_arm_COPY. unfold arm_COPY_. mk_t. Qed.
  Lemma mk_arm_STORED : mkeep (arm_STORED iv flush).     Proof. pose proof mk_arm_COPY_. unfold arm_STORED. mk_t. Qed.
  Lemma mk_arm_TYPEDO : mkeep (arm_TYPEDO iv flush).     Proof. unfold arm_TYPEDO. mk_t. Qed.
  Lemma mk_arm_TYPE : mkeep (arm_TYPE iv flush).         Proof. pose proof mk_arm_TYPEDO. unfold arm_TYPE. mk_t. Qed.
  Lemma mk_arm_DICT : mkeep (arm_DICT iv flush).         Proof. pose proof mk_arm_TYPE. unfold arm_DICT. mk_t. Qed.
  Lemma mk_arm_DICTID : mkeep (arm_DICTID iv flush).     Proof. pose proof mk_arm_DICT. unfold arm_DICTID. mk_t. Qed.
  Lemma mk_arm_HEAD : mkeep (arm_HEAD iv).               Proof. unfold arm_HEAD. mk_t. Qed.
  Lemma mk_arm_LIT : mkeep arm_LIT.                      Proof. unfold arm_LIT. mk_t. Qed.
  Lemma mk_arm_MATCH : mkeep (arm_MATCH iv).             Proof. unfold arm_MATCH. mk_t. Qed.
  Lemma mk_arm_DISTEXT : mkeep (arm_DISTEXT iv).         Proof. pose proof mk_arm_MATCH. unfold arm_DISTEXT. mk_t. Qed.
  Lemma mk_arm_DIST : mkeep (arm_DIST iv).               Proof. pose proof mk_arm_DISTEXT. unfold arm_DIST. mk_t. Qed.
  Lemma mk_arm_LENEXT : mkeep (arm_LENEXT iv).           Proof. pose proof mk_arm_DIST. unfold arm_LENEXT. mk_t. Qed.
  Lemma mk_lenlens_while1 : forall k, mkeep (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; mk_t. Qed.
  Lemma mk_lenlens_while2 : forall k, mkeep (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; mk_t. Qed.
  Lemma mk_codelens_body : mkeep codelens_body.          Proof. unfold codelens_body. mk_t. Qed.
  Lemma mk_codelens_while : forall k, mkeep (codelens_while k).
  Proof. pose proof mk_codelens_body. induction k as [|k IH]; cbn [codelens_while]; mk_t. Qed.
  Lemma mk_arm_LEN : mkeep (arm_LEN iv).
  Proof. pose proof mk_arm_LENEXT. pose proof mk_fastmod. unfold arm_LEN. mk_t. Qed.
  Lemma mk_arm_LEN_ : mkeep (arm_LEN_ iv).               Proof. pose proof mk_arm_LEN. unfold arm_LEN_. mk_t. Qed.
  Lemma mk_arm_CODELENS : mkeep (arm_CODELENS iv flush).
  Proof. pose proof mk_arm_LEN_. pose proof (mk_codelens_while 321). unfold arm_CODELENS. mk_t. Qed.
  Lemma mk_arm_LENLENS : mkeep (arm_LENLENS iv flush).
  Proof. pose proof mk_arm_CODELENS. pose proof (mk_lenlens_while1 19). pose proof (mk_lenlens_while2 19). unfold arm_LENLENS. mk_t. Qed.
  Lemma mk_arm_TABLE : mkeep (arm_TABLE iv flush).       Proof. pose proof mk_arm_LENLENS. unfold arm_TABLE. mk_t. Qed.

  Lemma mk_dispatch : mkeep (dispatch iv flush).
  Proof.
    pose proof mk_arm_HEAD. pose proof mk_arm_FLAGS. pose proof mk_arm_TIME. pose proof mk_arm_OS. pose proof mk_arm_EXLEN.
    pose proof mk_arm_EXTRA. pose proof mk_arm_NAME. pose proof mk_arm_COMMENT. pose proof mk_arm_HCRC.
    pose proof mk_arm_DICTID. pose proof mk_arm_DICT. pose proof mk_arm_TYPE. pose proof mk_arm_TYPEDO.
    pose proof mk_arm_STORED. pose proof mk_arm_COPY_. pose proof mk_arm_COPY. pose proof mk_arm_TABLE.
    pose proof mk_arm_LENLENS. pose proof mk_arm_CODELENS. pose proof mk_arm_LEN_. pose proof mk_arm_LEN.
    pose proof mk_arm_LENEXT. pose proof mk_arm_DIST. pose proof mk_arm_DISTEXT. pose proof mk_arm_MATCH.
    pose proof mk_arm_LIT. pose proof mk_arm_CHECK. pose proof mk_arm_LENGTH. pose proof mk_arm_DONE.
    pose proof mk_arm_BAD. pose proof mk_arm_MEM. pose proof mk_arm_SYNC.
    unfold dispatch. mk_t.
  Qed.
End ArmsMk.

(** inflate's loop keeps the msg the input's code or an inflate literal *)
Theorem inf_loop_msg : forall (iv : ivariant) (flush : Z) (w : iw), mok (w_c w) -> mok (w_c (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H. unfold inf_loop. rewrite iterZ_nat.
  match goal with |- context [iterK_nat ?n ?f w] =>
    pose proof (InflateIeqFrame.iterK_nat_inv (fun a => mok (w_c a)) (fun b : istop * iw => mok (w_c (snd b))) n f w) as G end.
  destruct (iterK_nat _ _ w) as [x|b]; apply G; try exact H; clear G.
  all: intros a Ha; pose proof (mk_dispatch iv flush a Ha) as K;
       destruct (dispatch iv flush a) as [u w'|w'|rc w']; cbn [InflateIeqFrame.aw snd] in K |- *; exact K.
Qed.
End Msg.

(** ** the leave's z_stream result *)
Lemma leave_tail_facts : forall flush s0 c r,
  let z := snd (leave_tail flush s0 (cRest c r) r) in
  0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64
  /\ (zs_adler (zr_strm z) = ic_adler c
      \/ zs_adler (zr_strm z) = UPDATE_CHECK_bytes (iset_total s0 (wrap64 (is_total s0 + wrap32 (ir_out r - ir_left r))))
                                  (is_check s0) (arr_slice (ic_outbuf c) (ir_put r - wrap32 (ir_out r - ir_left r))
                                                   (wrap32 (ir_out r - ir_left r))))
  /\ zs_data_type (zr_strm z) = dtv s0
  /\ (zr_rc z = ir_ret r \/ zr_rc z = Z_BUF_ERROR)
  /\ zr_output z = arr_slice (ic_outbuf c) 0 (ir_put r)
  /\ zs_msg (zr_strm z) = ic_msg c.
Proof.
  intros flush s0 c r. unfold leave_tail, cRest, zret_of_icall, zstrm_of_icall, dtv. cbv zeta.
  destruct (_ && negb (_ =? 0)); cbn [fst snd]; destruct (_ && (ir_ret r =? Z_OK));
    cbn [zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
         icset_data_type icset_adler icset_total_out icset_total_in icset_avail_in icset_next_in icset_avail_out icset_next_out
         is_bits is_last is_mode iset_check iset_total];
    (split; [apply wrap64_range|]); (split; [apply wrap64_range|]);
    first [ (split; [right; reflexivity|]) | (split; [left; reflexivity|]) ];
    (split; [reflexivity|]); first [ (split; [right; reflexivity|]) | (split; [left; reflexivity|]) ];
    split; reflexivity.
Qed.

Lemma uw_fresh_bits : forall s b g, is_bits (uw_fresh s b g) = is_bits s.     Proof. intros [] b g. reflexivity. Qed.

Lemma leave_p_facts : forall ans flush s c r NO, 0 <= NO < 2 ^ 32 ->
  arr_len (ic_outbuf c) = NO -> (forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf c) i < 256) ->
  0 <= ic_total_in c < 2 ^ 64 -> 0 <= ic_total_out c < 2 ^ 64 -> 0 <= ic_adler c < 2 ^ 64 ->
  - 2 ^ 31 <= ic_data_type c < 2 ^ 31 ->
  0 <= ir_put r -> 0 <= ir_left r -> ir_put r + ir_left r = NO -> ir_left r <= ir_out r <= NO ->
  ir_out r - ir_left r <= ir_put r -> 0 <= ir_bits r < 64 -> RL (ir_ret r) ->
  let z := snd (fst (inf_leave_p ans flush (mkW s c r))) in
  0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64 /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31 /\ - 2 ^ 31 <= zr_rc z < 2 ^ 31
  /\ Forall (fun b => 0 <= b < 256) (zr_output z) /\ zs_msg (zr_strm z) = ic_msg c.
Proof.
  intros ans flush s c r NO HNO ClNO Coutb Cti Cto Cad Cdt Rpt Rlf Rpl Rout Rol Rbits RLr.
  assert (BY1 : Forall (fun b => 0 <= b < 256) (arr_slice (ic_outbuf c) 0 (ir_put r)))
    by (apply (slice_bytes _ NO); [exact Coutb | lia | lia | lia]).
  assert (EO : wrap32 (ir_out r - ir_left r) = ir_out r - ir_left r) by (apply wrap32_id; lia).
  assert (BY2 : Forall (fun b => 0 <= b < 256)
                  (arr_slice (ic_outbuf c) (ir_put r - wrap32 (ir_out r - ir_left r)) (wrap32 (ir_out r - ir_left r))))
    by (rewrite EO; apply (slice_bytes _ NO); [exact Coutb | lia | lia | lia]).
  assert (RLb : - 2 ^ 31 <= ir_ret r < 2 ^ 31)
    by (destruct RLr as [E|[E|E]]; rewrite E; unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR; lia).
  (* the tail on any state with the registers' bits *)
  assert (TAIL : forall s0, is_bits s0 = ir_bits r ->
            let z := snd (leave_tail flush s0 (cRest c r) r) in
            0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64 /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64
            /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31 /\ - 2 ^ 31 <= zr_rc z < 2 ^ 31
            /\ Forall (fun b => 0 <= b < 256) (zr_output z) /\ zs_msg (zr_strm z) = ic_msg c).
  { intros s0 Hb. cbv zeta. destruct (leave_tail_facts flush s0 c r) as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
    rewrite T4, T6, T7. split; [exact T1|]. split; [exact T2|].
    split; [destruct T3 as [-> | ->]; [exact Cad | apply UPDATE_CHECK_range; exact BY2]|].
    split; [apply dtv_range; rewrite Hb; exact Rbits|].
    split; [destruct T5 as [-> | ->]; [exact RLb | unfold Z_BUF_ERROR; lia]|].
    split; [exact BY1 | reflexivity]. }
  (* the MEM path: the call record as restored *)
  assert (MEMP : let z := zret_of_icall (cRest c r) Z_MEM_ERROR in
            0 <= zs_total_in (zr_strm z) < 2 ^ 64 /\ 0 <= zs_total_out (zr_strm z) < 2 ^ 64 /\ 0 <= zs_adler (zr_strm z) < 2 ^ 64
            /\ - 2 ^ 31 <= zs_data_type (zr_strm z) < 2 ^ 31 /\ - 2 ^ 31 <= zr_rc z < 2 ^ 31
            /\ Forall (fun b => 0 <= b < 256) (zr_output z) /\ zs_msg (zr_strm z) = ic_msg c).
  { cbv zeta. unfold zret_of_icall, zstrm_of_icall, cRest.
    cbn [zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
         icset_avail_in icset_next_in icset_avail_out icset_next_out].
    split; [exact Cti|]. split; [exact Cto|]. split; [exact Cad|]. split; [exact Cdt|].
    split; [unfold Z_MEM_ERROR; lia|]. split; [exact BY1 | reflexivity]. }
  unfold inf_leave_p. rewrite RESTORE_eq. cbv zeta. cbn [w_s w_c w_r].
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  assert (HbR : is_bits sR = ir_bits r) by reflexivity.
  destruct (leave_need flush sR (cRest c r) r); [destruct (is_window_blk sR); [| destruct ans as [[b g]|]] |];
    cbn [fst snd].
  - apply TAIL. rewrite (proj1 (InflateIeq16.uw_core_dtv _ _ _ _)). exact HbR.
  - apply TAIL. rewrite (proj1 (InflateIeq16.uw_core_dtv _ _ _ _)), uw_fresh_bits. exact HbR.
  - exact MEMP.
  - apply TAIL. exact HbR.
Qed.

(** ** INFL_RESULT_OK, at any variant *)
Theorem infl_result_ok_gen : forall iv ans s zc fl,
  InflateCarDef.CAR s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (fst (inflate_p iv ans s zc fl)) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Proof.
  intros iv ans s zc fl (U & WC & _ & _) ZC N4. cbv zeta.
  (* the head-erased state: the result's z_stream is the same *)
  pose proof (InflatePHead.inflate_p_head iv ans s zc fl 0) as H.
  replace (snd (fst (inflate_p iv ans s zc fl))) with (snd (fst (inflate_p iv ans (iset_head s 0) zc fl)))
    by (rewrite H; destruct (inflate_p iv ans s zc fl) as [[? ?] ?]; reflexivity).
  set (t := iset_head s 0) in *. assert (UT : UIc t) by exact U. assert (WT : WCL t) by exact WC.
  clearbody t. clear H U WC s.
  pose proof ZC as (Bin & Lin & Bao & Bti & Bto & Bad & Bdt).
  destruct (inflateStateCheck t) eqn:Hc.
  { (* a stream error: the call's own z_stream *)
    unfold inflate_p. rewrite Hc. unfold zret_of_icall, zstrm_of_icall, icall_of_zcall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
    split; [exact Bti|]. split; [exact Bto|]. split; [exact Bad|]. split; [exact Bdt|].
    split; [unfold Z_STREAM_ERROR; lia|]. split; [| left; reflexivity].
    apply (slice_bytes _ 0); [intros i Hi; lia | lia | lia | lia]. }
  rewrite (InflateCall.inflate_p_W1M iv ans t zc fl Hc).
  set (c0 := icall_of_zcall zc).
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc t zc UT ZC N4 WT) as PI. fold c0 in PI.
  assert (HB : RB (wpad (W1M t c0))) by (left; reflexivity).
  pose proof (InfcLoop.inf_loop_exit iv fl _ _ _ _ HNI4 HNO _ PI) as X.
  pose proof (InfcLoop.inf_loop_rcc iv fl _ _ _ _ HNI4 HNO _ PI HB) as RC.
  assert (M0 : mok (zs_msg (zc_strm zc)) (w_c (W1M t c0))) by (left; reflexivity).
  pose proof (inf_loop_msg (zs_msg (zc_strm zc)) iv fl (W1M t c0) M0) as MS. unfold mok in MS.
  (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in): the padded exit record is
     the plain one but for total_in; the leave reads it exactly (Etq), a return's range is
     InflateTin.inf_loop_tin_range's (Ttin) *)
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t c0)) as (tq & EQ0 & Etq).
  pose proof (InflateTin.inf_loop_tin_range iv fl (W1M t c0) Bti) as Ttin.
  rewrite EQ0 in X, RC. cbv zeta in X, RC. cbn [fst snd] in X, RC.
  destruct (inf_loop iv fl (W1M t c0)) as [stop [s' c' r']]. cbn [snd w_c] in X, RC, MS. cbn [fst snd w_c] in Etq.
  cbn [snd] in Ttin.
  rewrite InflatePad.tin_set_eq, InflatePad.wpad_eq in X, RC. cbn [w_s w_c w_r] in X, RC.
  destruct X as (LR & _ & _ & _ & _). apply LRNGq_iff in LR. destruct LR as (_ & CI & RI & _ & _).
  unfold CINV, InflatePad.padc in CI.
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_next_in icset_input icset_total_in] in CI.
  destruct CI as (_ & ClNO & _ & _ & _ & Cno & Cao & Cnao & _ & Coutb & Cti & Cto & Cad & Cdt).
  unfold RINV, InflatePad.padr in RI.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_in irset_next] in RI.
  destruct RI as (_ & _ & _ & Rpt & Rlf & Rpl & _ & Rout & Rol & Rbits & _).
  destruct stop as [|rc].
  - (* the leave *)
    rewrite (Etq ltac:(discriminate)) in Cti.
    unfold retw, InflatePad.padr in RC. cbn [w_r ir_ret irset_in irset_next] in RC.
    destruct (leave_p_facts ans fl s' c' r' (zc_avail_out zc) ltac:(lia) ClNO Coutb Cti Cto Cad Cdt Rpt Rlf Rpl Rout Rol Rbits RC)
      as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|]. split; [exact L5|]. split; [exact L6|].
    rewrite L7. exact MS.
  - (* a return: the loop's call record *)
    unfold zret_of_icall, zstrm_of_icall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg w_c].
    split; [exact Ttin|]. split; [exact Cto|]. split; [exact Cad|]. split; [exact Cdt|].
    split; [destruct RC as [E|[E|E]]; rewrite E; unfold Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR; lia|].
    split; [apply (slice_bytes _ (zc_avail_out zc)); [exact Coutb | lia | lia | lia]|].
    exact MS.
Qed.

(** **       's text (      ): the driver's model (ivar_16) *)
Theorem infl_result_ok : forall ans s zc fl,
  InflateCarDef.CAR s -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Proof. exact (infl_result_ok_gen ivar_16). Qed.
(* LIA_LEAK firewall: the kits loaded above set zify's division flag to false; every loader of this file gets back the
   default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
