(** * DU/Zc/ZcU2DtBlind2U: the header loop, the leave and one inflate call do not read the call's data_type (unit-d,
    the proof of ZcU2DtRunU.U2_DT; part 2 of ZcU2DtBlindU). Machine-free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflatePad InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require Import ZcU2DtBlindU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcU2DtBlind2U () := KReplay.lz_vm "##`ZI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface6zhooks00I47Corelib7Numbers7BinNums1Z00!t@g<InflateState2iw!tB/4Init5Logic2eq00C!uXm2SM!t629Datatypes4prod!uTv=i!s3%_state!t/i!uE&4ZRet!v?i;!u%&Head;inf_leave_h!t&W2DU2Zc<ZcU2DtBlindU3dtw!vxt5icall!wyv5iregs00K!{Pw1!{6n3arrC!{7<andb!sD=negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4landC!v:s7is_wrap!t#t:iset_total!t&t9!t&$bits!t%zhol!w1wr!t#}!v'k!#:3&wrap64!zh=ad!u>u8is!yGm!u?/32!u?=sub!u?t6ir_out!xWxleftK!#>h>2!sD=8positive!sKI3!t6@1!#=j<bool00K!#>2@1!#3yycheck!#=3nArmsBUPDATE_CHECK_bytes!{ex!u3l!{e&9arr_slice!{Kxput!#=Ds!#?F%1!|Lxnex!}Myhav!w%u5ir_in!x}n5sbind!}o<6option00!#@N;3orb!{_xwsize!#7L<lt!tEu7is_mod!w}u3BAD!xzuCHECK!xzn8Z_FINISH!szg7!ty&<updatewindow!t{n4sretK!zvC!#3:t=zret_of_icall!zAx!#FEw7is_las!#5Bt4TYPE!s|uLEN_!|AvOPY!s}u6ir_ret!{DoZ_O!~9o;Z_BUF_ERROR!uut!#M8$!#67xMEM!u}qMEM!u}%K!#^#:1".
Local Open Scope Z_scope.

(** ** The header arms (InflateHead's AMH), on the same change *)
Definition dth (x : hw) (d : Z) : hw := (dtw (fst x) d, snd x).
Definition dthmap {A} (d : Z) (r : hres A) : hres A :=
  match r with HRun a x => HRun a (dth x d) | HLeave x => HLeave (dth x d) | HRet rc x => HRet rc (dth x d) end.
Definition dcomh {A} (m : AMH A) : Prop := forall x d, m (dth x d) = dthmap d (m x).

Lemma dh_bind : forall {A B} (m : AMH A) (f : A -> AMH B), dcomh m -> (forall a, dcomh (f a)) -> dcomh (hbind m f).
Proof.
  intros A B m f Hm Hf x d. unfold hbind. rewrite Hm.
  destruct (m x) as [a x'|x'|rc x']; cbn [dthmap]; [apply Hf| reflexivity| reflexivity].
Qed.
Lemma dh_ret : forall {A} (a : A), dcomh (hret a).          Proof. intros A a x d. reflexivity. Qed.
Lemma dh_leave : forall {A}, dcomh (@hleave A).             Proof. intros A x d. reflexivity. Qed.
Lemma dh_gs : forall {A} (f : inflate_state -> A), dcomh (hgs f). Proof. intros A f x d. reflexivity. Qed.
Lemma dh_gr : forall {A} (f : iregs -> A), dcomh (hgr f).   Proof. intros A f x d. reflexivity. Qed.
Lemma dh_gh : dcomh hgh.                                     Proof. intros x d. reflexivity. Qed.
Lemma dh_lift : forall {A} (m : AM A), dcom m -> dcomh (hlift m).
Proof.
  intros A m H [w h] d. unfold hlift, dth. cbn [fst snd]. rewrite H. destruct (m w); reflexivity.
Qed.
Lemma dh_head_upd : forall f, dcomh (head_upd f).
Proof.
  intros f [w h] d. unfold head_upd, dth. cbn [fst snd]. change (w_s (dtw w d)) with (w_s w).
  destruct (is_head (w_s w) =? 0); reflexivity.
Qed.
Lemma dh_hgw_bind : forall {B} (k : iw -> AMH B), (forall w d, k (dtw w d) = k w) -> (forall w, dcomh (k w)) ->
  dcomh (hbind hgw k).
Proof.
  intros B k H1 H2 [w h] d. change (hbind hgw k (dth (w, h) d)) with (k (dtw w d) (dth (w, h) d)).
  change (hbind hgw k (w, h)) with (k w (w, h)). rewrite H1. apply H2.
Qed.

Ltac dh_hyp := match goal with H : dcomh ?a |- dcomh ?b => constr_eq a b; exact H end.
Ltac dh_leaf :=
  lazymatch goal with
  | |- dcomh (hret _) => apply dh_ret
  | |- dcomh hleave => apply dh_leave
  | |- dcomh (hgs _) => apply dh_gs
  | |- dcomh (hgr _) => apply dh_gr
  | |- dcomh hgh => apply dh_gh
  | |- dcomh (head_upd _) => apply dh_head_upd
  | |- dcomh (hlift _) => apply dh_lift; dc_t
  | |- _ => dh_hyp
  end.
Ltac dh_t :=
  repeat first
    [ solve [dh_hyp]
    | match goal with |- dcomh (if ?b then _ else _) => destruct b end
    | match goal with |- dcomh (match ?t with _ => _ end) => destruct t end
    | match goal with |- dcomh (let _ := _ in _) => cbv zeta end
    | lazymatch goal with
      | |- dcomh (hbind hgw _) => apply dh_hgw_bind; [intros [? [? ? ? ? ? ? ? ? ? ? ?] ?] ?; reflexivity| intros ?]
      | |- dcomh (hbind _ _) => apply dh_bind; [| intros ?]
      end
    | solve [dh_leaf]
    | progress unfold hus, hur, hname_like ].

Section HeadDc.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma dh_HCRC : dcomh harm_HCRC.                Proof. unfold harm_HCRC. dh_t. Qed.
  Lemma dh_COMMENT : dcomh harm_COMMENT.          Proof. pose proof dh_HCRC. unfold harm_COMMENT. dh_t. Qed.
  Lemma dh_NAME : dcomh harm_NAME.                Proof. pose proof dh_COMMENT. unfold harm_NAME. dh_t. Qed.
  Lemma dh_EXTRA : dcomh harm_EXTRA.              Proof. pose proof dh_NAME. unfold harm_EXTRA. dh_t. Qed.
  Lemma dh_EXLEN : dcomh harm_EXLEN.              Proof. pose proof dh_EXTRA. unfold harm_EXLEN. dh_t. Qed.
  Lemma dh_OS : dcomh harm_OS.                    Proof. pose proof dh_EXLEN. unfold harm_OS. dh_t. Qed.
  Lemma dh_TIME : dcomh harm_TIME.                Proof. pose proof dh_OS. unfold harm_TIME. dh_t. Qed.
  Lemma dh_FLAGS : dcomh harm_FLAGS.              Proof. pose proof dh_TIME. unfold harm_FLAGS. dh_t. Qed.
  Lemma dh_HEAD : dcomh (harm_HEAD iv).           Proof. unfold harm_HEAD. dh_t. Qed.

  Lemma dh_dispatch : dcomh (dispatch_h iv flush).
  Proof.
    pose proof dh_HEAD. pose proof dh_FLAGS. pose proof dh_TIME. pose proof dh_OS. pose proof dh_EXLEN.
    pose proof dh_EXTRA. pose proof dh_NAME. pose proof dh_COMMENT. pose proof dh_HCRC.
    pose proof (dh_lift _ (dc_dispatch iv flush)).
    unfold dispatch_h. dh_t.
  Qed.
End HeadDc.

(** ** The header loop *)
Lemma iterK_nat_comm : forall {A B} n (f : A -> A + B) (p : A -> A) (q : B -> B) a,
  (forall y, f (p y) = match f y with inl y' => inl (p y') | inr b => inr (q b) end) ->
  iterK_nat n f (p a) = match iterK_nat n f a with inl y => inl (p y) | inr b => inr (q b) end.
Proof.
  intros A B n f p q. induction n as [|n IH]; intros a H; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (f a) as [y|b]; [apply IH; exact H| reflexivity].
Qed.

Lemma fuel_dth_in : forall x d, ic_avail_in (w_c (fst (dth x d))) = ic_avail_in (w_c (fst x)). Proof. reflexivity. Qed.
Lemma fuel_dth_out : forall x d, ic_avail_out (w_c (fst (dth x d))) = ic_avail_out (w_c (fst x)). Proof. reflexivity. Qed.

Lemma inf_loop_h_dt : forall iv flush x d,
  inf_loop_h iv flush (dth x d) = (fst (inf_loop_h iv flush x), dth (snd (inf_loop_h iv flush x)) d).
Proof.
  intros iv flush x d. unfold inf_loop_h. rewrite (fuel_dth_in x d), (fuel_dth_out x d), !iterZ_nat.
  (* (change on these terms runs out of memory: name the fuel and the step, and rewrite with the instantiated lemma) *)
  set (N := Z.to_nat _).
  set (F := fun x0 : hw => match dispatch_h iv flush x0 with
                           | HRun _ x' => inl x' | HLeave x' => inr (SLeave, x') | HRet rc x' => inr (SRet rc, x') end).
  assert (H : forall y, F (dth y d) = match F y with inl y' => inl (dth y' d) | inr b => inr (fst b, dth (snd b) d) end).
  { intros y. unfold F. rewrite (dh_dispatch iv flush y d). destruct (dispatch_h iv flush y); reflexivity. }
  pose proof (iterK_nat_comm N F (fun y => dth y d) (fun b => (fst b, dth (snd b) d)) x H) as C. cbv beta in C.
  rewrite C. destruct (iterK_nat N F x) as [y|[stop y]]; reflexivity.
Qed.

(** ** The leave writes data_type before anything reads the call *)
Lemma inf_leave_h_dt : forall {St} (hooks : zhooks St) flush w d, inf_leave_h hooks flush (dtw w d) = inf_leave_h hooks flush w.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcU2DtBlind2U ()) [] "#&Efp%1p%2p%3p%4p%5p%6p'2p200g0000f0O1g001DS10g001bS11Q11Q!s4$38S12g003RS13f5g004`S14g005@S15g006aS16O2S17O2g0083S18f5f4f3g009OS19f1f0O2O4Q!s?'f1O4O3i201dpB1120f0Q!sr$:ZS1:Q1:g00<3S1;Q10Q12Q13f;Q17O2Q18f;f:f9Q19g00=LS1<f4f2f1O3S1=!t5,!sK&=O4O3!t1%i213w_r!s3$1f0g00>bS1>!t0$0Q!s/,!s%2;!u}%@1S1?g00@OS1@g00@mS1Ag00AJg00Ahg00CAS1Bg00D]S1Cg00F8S1DfIg00GSS1Ef1O1!v>$HlS1F!s4%S1Gg00JES1Hg00KWS1Ig00L4S1JQ1G!w[$MNS1Kg00N`S1Lg00O=S1Mf1!sB$PUS1N!sp%O1S1OO2!s1%g00QnS1Pg00RLS1QQ1Qg00S1O1O1S1R!tV&SVS1SO2O1Q1@Q1AQ1OQ!s6%!sD$T4S1TQ1T!wD&R!wD&4Q15Q1:Q13fS!s9$S1U!sL$!s?&O2S1V!v{$TTS1W!s;%g00U4S1XQ1BQ1CQ1DfKQ1Ef3O1O2Q1F!s/%S1YQ1HQ1IQ1JQ1YO1Q1KQ1LQ1Mf3O1Q1N!sM%O1S1Z!tt%S1[g00VPS1\Q!s1$X3S1]Q1[!ux$YMS1^Q10f;Q!vW$ZbS1_!sq%ZO2Q1ZO4O3S1`O2S1ag00\:S1bf>g00]SS1cf3!sl$^lS1df3O1f;Q!se'!tX$!tz%f8!tt%g00`ES1e!s@%d!ty'!t}%f!sR&7!tH$O1S1gQ1`f2f4O;O4Q!vD'Q1[Q1bf>Q!tK%Q!tF;fQ1gf6!se'n010!s#$20101g00a\S1hfTg00bmS1iQ15O1Q17!wk$3fUQ!s9&!xS$cOS1j!xm%g00clS1kf1O1!xv&Q1?!s%$!y4%!wS'!su$Nf5!uT'l!sT&g00eFS1mg00ecS1n!zb&g<S1oO2O2Q1jQ1mQ!s?+hQS1pO2!t,%fRg00ihS1q!vU&2!tn$k<S1rfTfSf1!v?$>f0f7i221ii238ic_inputi24:ic_next_ini25;ic_avail!s5$69ic_outbufi27;!sP'outi28<!sQ+!s6$9;ic_tota!sa%:<!s5+!sE$;8ic_adleri2<<ic_data_typei2=6ic_msgn011220001;012312412512612712812912:12;12<12=!uL$0f0f6!s]RlO6g00lUS1sfT!xB'g00meS1tQ15f1O2O3!y3-000!sM'!s-%Q13fV!}y&uf0Q1s!s5$!zM'6!}{$nGS1vQ1b!wD&2f:!uUW2f9!s]Y8!s]U>f2f7!t<Y6!s]Y5!s]Y4!s]Y3!s]Y2!s]RI!s%%g00ofS1w!#4$$TQ10!#34&11?S1x!s>%!#34%PQ1Q!s%-RO1!s$%S1yO1S1zQ1S!zO1O2!sz'AQ1n!#6p$12XS1{O2!su'!sa$|O1S1}!sf>j!si03nS1~O2!s:05DS20!#46$!t#%|!ti$21!s|8!vT&0!vTPO;!t]'?!t`$?!#66,ef7!#7y$7!#66%22!vV$!#6Y/!sI$N!sI,3!vy%2Q1AfTQ1q!s2&g016[S24f7!uP$83S25!#6/$19CS26Q!sA%!uL1S27O2O4O3Q1sfU!~G/g01:ZS28f2g01<5S29O2Q!~T/1!~TY1!~TY1!~TY1!~TY1!~TY1!~TY1!~TY1!~TY1!~T[Q1wf2!~O1Q1x!s9%!~J&!~'D!sL$!}~$!}nG!sT$!}i,2O1Q!}d&!}W?1!}WTg01=JS2:!{q%i2>2soi2?1sn10112>00021112?01pB012>O5S2;i2@1xi2A1cn200112@00012112?12A!#G;,!#G1$Vf0!#C[,a!#C[KQ1`f5!#DC`5!#DC6Q2;!u-7O3f!wH%!xN%kQ!#Ho-JQ1Ef2!#Ho&!#H=$2<!#Ho+2<O!#Ho,!x,$Nf!#Fp&2=!#Ho%2>Q1\Q2>Q1]Q2>O1Q!#H`$:!s]$_!xU%=O2Q2=O4O3O2S2?O!#ET72=!s<&S2@!#Dt$Q2?O1S2AQ!#E4/2AQ!#E',O!#62$1S2B!#E%$Q!#LA+UQ1hfSQ!#GG3!#B''O2S2Cf0Q1rfSfR!v;0LQ1Ef4!v;'!s/$S2D!v;-D!v;/4!v;%4!v;'E!v;'F!v;$F!v;$F!v;+<!v;&4O1Q2EO2Q2E!v;'Gf<!s@-6Q1s!u8/tQ15Q2G!#C~1101!#C~4U!#C~$2H!#C~$!#8]/f0!#8K$fAQ1cf6!z2%6O1f>Q1_!s6%N!s,%HQ1If;!#;$+!sR,!u_%I!s,%J!sP&:!v1,!sl,!sI%K!s,%LQ1\!w+,NQ1E!sI%Q1F!s/%S2M!w+-MO1Q!sa%O2S2N!vf$N!vf+>!vf&6!sL&Q2KO4O3S2O!#5>-Q1XQ2NQ2OO2S2PO1S2Q!#5M1Q2PO!#5NL!sT$S2R!#5R;S2S!#5U12R!#5Q'2R!#5M=S2TO2f7!#?L72I!#?4'2K!#>t,S!#>t+Q24!v&%5O2O2S2UQ!#>h$6!#>h4V!#>h+T!y1/Q28!{n0MQ1E!#Oo$Q1F!s/%S2W!wh-WO1Q1l!wh'X!{V$X!wn$X!wn+=!wn&5!sR&Q1l!wn%YO2S2ZQ!#?u+f@Q1c!sN%df5O1f=!s^+N!s,%!y~1e!sR-O!#4J'[!sM&9!th&S2\Q2Y!y&02ZO!#;C2!s:&!xtLZO1S2]!#;HJ2]!xq,]!xq&S2^!#;C8f6O;Q!#:a&!#:V>_Q2_!#83$!u;'1a!u;+S2`!#5d,3!xW$O2S2aQ1h!#5[+!xl$rfTfSQ2Z!w6-lO6!#3\2!#PR8!x$&BQ1c!#G$,f?Q1_!#Fm,!wY&<Q22!tj%b!#3d'23!s8%c!~z0OQ1E!#GN$Q1F!s/%S2d!z8-dO1!sa&O2S2e!z2$e!z2+?!z2&7!sL&Q23!z2%f!~z4eQ2fO2S2gO1S2h!w|%f2!xq7S2i!xt3!s[$j!xtLj!xt,j!~g@kO2f8O;Q!#IJ;Q28Q2P!|J/!#7tB2JQ2LQ!#5s-!#5`&f!{W8S2lO2Q2SO2Q!#4F'!zSCS2mO5S2nQ2n!zV%!vD%GO!#DY$S2o!zQ,2HQ1h!#]E+!zG&UfTQ2P!u3,2KO6S2p!#;$4W!{5&q!zT%W!zT8CQ1cf8!v2%8O1f@Q1_!s6%N!s,%!zB$=!#3V+!sR,!zS%r!s,%s!z~+!#;$'!sl,!sI%t!s,%u!{+0PQ1E!sI%Q1F!s/%S2v!{+-vO1Q!sa%O2S2w!{+$w!{++@!{+&8!sL&Q2t!{+%x!{+4wQ2xO2S2yO1S2zQ1zO2S2{!{4,!#:F6|!z]21nQ!sf%}!ze,}!ze@~O2f9!#:N8r!#:N+t!#:N,U!#:N08!#:N'!#:K%8!#:K330!{i,V!{i4g!{i$S31!#46I2bQ2cQ!~e/2h!vL$!{q,!vI63!to$!}K+!{lC33O5S34Q34!{l$2^!#7/,uQ1hfV!{\2VfUQ2g!t{,23O6S35!{\5X!{\%3!{I$s!s5$!{\5DQ1cf9!uz%9O1fAQ1_!s6%N!s,%!{2$>!{\,!sR,!{'$37!s,%8!|-3M!sl-!sI%9!s,%:!{\0QQ1E!sI%Q1F!s/%S3;!{\,3;O1Q!sa%O2S3<Q1]Q3<!{\+A!{\&9!sL&Q39!{\$3=!{\33<Q3=O2S3>O1S3?!{\%3@Q1}O2S3A!{d+!zz73BO2f:!zz837!zz+39!zz-V!zz19!zz39!zz5C!zz,W!zz4y!zz&D!#4\I2sQ2uQ!~[+2{!u_&E!zz+!u_8F!}[&!zuEGO5S3HQ3H!zu%U!#7S,qQ1hfW!zu2WfVQ2y!tv,2tO6S3I!zu5Y!zu&J!zu%Y!zu8EQ1cf:!uu%:O1fBQ1_!s6%N!s,%!zK$?!zu,!sR,O!#D'&3K!{D3M!si-!sI%L!s,%M!zr0RQ1E!sI%Q1F!s/%S3N!zr-NO1Q!sa%O2S3O!zr$O!zr+B!zr&:!sL&Q3L!zr%P!zr4OQ3P!tP%Q!zo&R!x6&SQ21O2f;!zS'f!yo':!yo5T!yo,X!yo33>!yo&U!~oJ38Q3:Q!|n%3A!tT%:O;S3V!yKFWO5S3XQ3XO3f0g01>aS3Y!#5>6!#4~3!#4t=3VQ26!|J;!|?X3E!uN%!{p/S3Z!uN=[O5O2Q!uAi4!#60%4O3Q!tB?\O5O2i2B1bn0112B01!#U7$pB212B!}HC!}04!|~a3KQ3MQ!{$%3SQ1S!zZ&!z:=!z/[!t%$!z/$]!z/F^O5S3_Q3!#Li$!wgf]!z&v!uI$!z&1`!uI=a!z&k]!z&2!tB>bO5O2!y}7!z99!#@R@!tsO!y6R1IQ3@!vn$S3cQ!#=M'!#<I<!#<>^!t4$dQ!#;zMeO5S3fQ3f!#;zF!}X~1IQ3R!u7&g!#9?+!}csc!#8l,h!v=FiO5S3jQ3j!}ckh!}ctd!#8g6k!uI=l!}ckh!}c2!tB>m!}c;!#8b~!#8bBg!#8b|c!#8b,n!y}FoO5S3pQ3p!y}kn!y}v!#8b5q!uI=r!y}kn!y}2!tB>s!#8bN!zM9!#[$@!#Zh3!#Z^`!#7h11IQ2z!#5Z%tQ2|O2Q!#WI'!#VE<!#V:aSO2Q!#UvRuO5S3vQ3v!#UvF!#<J~!#9-$?!vR&w!#KO%x!#<U~3t!t4&y!#<UNzO5S3{Q3{!#<U~!#<UH1IQ3Q!vP&|!uB&}!#<`|x!#<`,~!vHE40O5S41Q41!#5aj~!#5asy!#<`542!uI=3!#5aj~!#5a0!tB?4!#<`~!#<`Z}!#<`|x!#<`+45!y}F6O5S47Q47!y}j45!y}v!#<`448!uI=9!y}j45!y}2!tB>:!#ND~!#NDqw!#5K$4;!#8m~3!#mD$S4<!#8mM4=O5S4>Q4>!#ND~!#NDI|!u7&?!#8b{4;!#8b+4@!v=FAO5S4BQ4B!}ck@!}cs4<!#8b6C!uI=D!}ck@!}c2!tB>E!#8b~!#8bY4?!#8b{4;!#8b,F!y}FGO5S4HQ4H!y}kF!y}v!#8b5I!uI=J!y}kF!y}2!tB>K!#NDb!za9!$2,,!$1{6!$[m,!$>i&ZO2O3Q2mO5S4LQ4L!#6[$!$'JAs!s6/!sn%PO2O3S4MQ33O5S4NQ4N!#{_Gs!s6/!sq%g!sq%OQ3!z'$PQ4P!#t[Gs!s6/!sq%y!sq%QQ3WO5S4RQ4R!zv>4OQ!#m%?4OQ!#l,$!~~W4QQ3^O5S4SQ4S!tSBa!tSB!#fVo4OQ3eO5S4TQ4T!w/G4QQ3iO5S4UQ4U!u@Bl!u@Bm!vm_oO5S4VQ4V!tSBr!tSB!#Xa~!t3%MQ3uO5S4WQ4W!{}G4OQ3zO5S4XQ4X!wZJ!#O|$YQ4Y!v,A!#N%?4OQ!#M,\4QQ!#JR$ZQ4Z!tSB9!tSB:!{Ir!#Dm$[Q4[!vmKAO5S4\Q4\!u@BD!u@BE!vm_GO5S4]Q4]!tSBJ!tSB!#9fw!uK8!$VK-!$UE$!$Tx-!$Th+>O1S4^!$Th04^!$Th$!$TYJ!$TJ-2F!$RwEF!$owC!$Rm`2JQ2Lf9Q!#\4'1wQ2NO1S4_!u?$!$Jj-NO!$JjN!sk$`!$P`<4a!$=@14`!$=8'4`!$=8>4b!$C@&!$OY>2X!$NCN2[Q2\f8!u~1XO!$Mg4X!u{PXO1S4c!$GqJ4c!ux,c!$Mg&4d!$Mg`4eQ4e!}C$!$Mg+[!u;+S4f!~1-!$M]<X!$M]}2bQ2cf:!wB1eO1S4gQ!$Kd4!s?$h!vqLh!vq,h!yk@i!$KdGN!$KdS!|k/4_Q2lO2Q!{b$!{,,!#L2CjO5S4kQ4k!x6%!v#%FO!$KG%4l!x1-!$KG<N!$KG14m!#3P2!#o]df;!x41wO1S4n!$8a$4oQ!$Hl7!sJ$p!wm,p!wm@q!#pIC28Q2e!$8{$4r!zA[4g!$Gg$32O2Q!y2,!wpDsO5S4tQ4t!wp$4d!#8_,!#;-4!$GK&e!$GK14u!w`2!#^qef<!w`03<O1S4v!w`&!#pr%4!#prG28Q2w!v~&y!y3X4o!t>&z!#_5N{O5S4|Q4|!#MrG!$CO%w!$CO14}!vy3!#XCdf!$I:03OO1S4~!vy%50!ua%51!#__F28Q3<!vy%52!xLU4!#qM,53!vqE54O5S55Q55!#C3>!zKN53!#Xj=!yCW4z!#_h556!uH=7!#E,>!u@R!#Xi-!tB?8!#GV[!zK|51!#_gF!yzZ!#_f'59!yzF:O5S5;Q5;!yzk9!yzu!#_e45<!uH==!yzk9!yz2!tB>>!#PlO!#9nA!#9V~Q4!#qH%5?!#9CF!#98]!t3$@!#98M5AO5S5BQ5B!#SXG!#8x~50!u6&C!#8eF!}^W5?!#8Z,D!v;FEO5S5FQ5F!}^kD!}^r5@!#8Z6G!uH=H!}^kD!}^2!tB>I!#8Z~!#8ZYC!#8Zz5?!#8Z,J!yzFKO5S5LQ5L!yzkJ!yzu!#8Z5M!uH=N!yzkJ!yz2!tB>O!#f|c!#P@A!#P$~Q1IQ4n!#5T%P!#Ox$!#O;E!#O0`S!#O0T5QO5S5RQ5R!#O0F!#Np~!u;$v!vP&S!#Jm%T!#<K}5P!t3&U!#<KNVO5S5WQ5W!#<K~!#<KG1IQ4~!vN&X!uA&Y!#<V{T!#<V,Z!vFF[O5S5\Q5\!#5ZjZ!#5ZrU!#<V6]!uH=^!#5ZjZ!#5Z1!tB>_!#<V~!#<VYY!#<V{T!#<V,`!yzFaO5S5bQ5b!yzk`!yzu!#<V5c!uH=d!yzk`!yz2!tB>e!#N2~!#N2o5!$o0$S5f!#8e~P!t3&g!#8eNhO5S5iQ5i!#N2~!#N2HX!u6&j!#8Z{f!#8Z,k!v;FlO5S5mQ5m!}^kk!}^sg!#8Z6n!uH=o!}^kk!}^2!tB>p!#8Z~!#8ZYj!#8Z{f!#8Z,q!yzFrO5S5sQ5s!yzkq!yzu!#8Z5t!uH=u!yzkq!yz2!tB>v!$,evQ!#|kB!$@M5XO2O3Q4jO5S5wQ5w!#Kd$!#xPA!$@M5NO2O3S5xQ4sO5S5yQ5y!#taG!$@M5e!sq%zQ4{O5S5{Q5!$cWG!$@M6w!sq%|Q!#nY$}Q5}!zu>5zQ!#l_?5zQ!#kc\5|Q!#i2$~Q5~!tSB=!tSB!#f<o5zQ5AO5S60Q60!w/G5|Q5EO5S61Q61!u@BH!u@BI!vm_KO5S62Q62!tSBN!tSB!#XO~!t3%xQ5QO5S63Q63!{}G5zQ5VO5S64Q64!wZK[O5S65Q65!v,B^!v,B_!wZ_aO5S66Q66!tSBd!tSBe!{IshO5S67Q67!vmKlO5S68Q68!u@Bo!u@Bp!vm_rO5S69Q69!tSBu!tSB!#9fw!weL12Q13fP!&>z'PfOfNQ19Q1<fIQ1bf<!&>h$f8f7!%q6$f3f2O;f1O3S6:!&?6+!s_%6:O4O3epB0120i2C1r!s1$Ci2D1m!s1$Di2E2dt!s2$Ei2F2ad!s2$Fi2G2to!s2$Gi2H2ti!s2$Hi2I2a!s>%Ii2J2n!s2%Ji2K2ob!s2$Ki2L2a!sV%Li2M2n!s2%M!s+$2!u65f1f0O;!v/$20001;1!%vZCi2N3w_c!sx$N!s+$?!sn&3i2O3w_s!su,3112O12N121i2P1w!sU$Pi2Q5flush!s5$Qi2R5hooks!s5$Ri2S2S!v5%So").
Qed.

(** ** One inflate call *)
Definition went (s : inflate_state) (c : icall) : iw :=
  let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
  let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
  let w := LOAD w in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).
Lemma went_dt : forall s c d, went s (icset_data_type c d) = dtw (went s c) d.
Proof. intros s c d. unfold went. destruct (is_mode s =? TYPE); reflexivity. Qed.

Lemma inflate_hm_eq : forall iv {St} (hooks : zhooks St) s zc flush hd, inflate_hm iv hooks s zc flush hd =
  if inflateStateCheck s then sret ((s, zret_of_icall (icall_of_zcall zc) Z_STREAM_ERROR), hd)
  else let '(stop, x) := inf_loop_h iv flush (went s (icall_of_zcall zc), hd) in
       let '(w, hd) := x in
       match stop with
       | SRet rc => sret ((w_s w, zret_of_icall (w_c w) rc), hd)
       | SLeave => sbind (inf_leave_h hooks flush w) (fun r => sret (r, hd))
       end.
Proof. reflexivity. Qed.

Lemma icall_of_zcall_dt : forall zc d, icall_of_zcall (InflateIeqApi.zc_dt zc d) = icset_data_type (icall_of_zcall zc) d.
Proof. reflexivity. Qed.
Lemma dth_pair : forall w h d, dth (w, h) d = (dtw w d, h).                   Proof. reflexivity. Qed.
Lemma w_s_dtw : forall w d, w_s (dtw w d) = w_s w.                           Proof. reflexivity. Qed.
Lemma w_c_dtw : forall w d, w_c (dtw w d) = icset_data_type (w_c w) d.       Proof. reflexivity. Qed.
Lemma zret_of_icall_dt : forall c rc d, zret_of_icall (icset_data_type c d) rc = ZcU2DtU.zr_dt (zret_of_icall c rc) d.
Proof. reflexivity. Qed.

(** THE CALL: a call whose stream's data_type is changed returns what the original returns, or, where the original
    returns at once (inflateStateCheck, or a return from inside the loop), that result with the changed data_type *)
Theorem inflate_hm_dt : forall iv {St} (hooks : zhooks St) s zc flush hd d,
  inflate_hm iv hooks s (InflateIeqApi.zc_dt zc d) flush hd = inflate_hm iv hooks s zc flush hd
  \/ exists s' zr hd', inflate_hm iv hooks s zc flush hd = sret ((s', zr), hd')
                      /\ inflate_hm iv hooks s (InflateIeqApi.zc_dt zc d) flush hd = sret ((s', ZcU2DtU.zr_dt zr d), hd').
Proof.
  intros iv St hooks s zc flush hd d. rewrite !inflate_hm_eq, icall_of_zcall_dt, went_dt.
  set (c := icall_of_zcall zc). destruct (inflateStateCheck s).
  - right. exists s, (zret_of_icall c Z_STREAM_ERROR), hd. split; [reflexivity|]. rewrite zret_of_icall_dt. reflexivity.
  - rewrite <- (dth_pair (went s c) hd d), inf_loop_h_dt.
    destruct (inf_loop_h iv flush (went s c, hd)) as [stop [w hd']]. cbn [fst snd]. rewrite dth_pair.
    destruct stop as [|rc].
    + left. rewrite inf_leave_h_dt. reflexivity.
    + right. exists (w_s w), (zret_of_icall (w_c w) rc), hd'. split; [reflexivity|].
      rewrite w_s_dtw, w_c_dtw, zret_of_icall_dt. reflexivity.
Qed.

(** ** uncompress2's loop (InflateHead.uncompress2_hloop), from a stream whose data_type is changed *)
Definition u2dt (x : u2st) (d : Z) : u2st :=
  mkU2 (u2_s x) (InflateIeqApi.zs_with_dt (u2_z x) d) (u2_len x) (u2_left x) (u2_in_pos x) (u2_avail_in x)
       (u2_avail_out x) (u2_out_rev x) (u2_err x).
Lemma zc_dt_mk : forall i a z d, InflateIeqApi.zc_dt (mkZCall i a z) d = mkZCall i a (InflateIeqApi.zs_with_dt z d).
Proof. reflexivity. Qed.
Lemma u2_err_dt : forall x d, u2_err (u2dt x d) = u2_err x.      Proof. reflexivity. Qed.

(** one pass: the same, or a pure step to the same state up to the data_type *)
Lemma hbody_dt : forall iv {St} (hk : zhooks St) source x d,
  uncompress2_hbody iv hk source (u2dt x d) = uncompress2_hbody iv hk source x
  \/ exists x', uncompress2_hbody iv hk source x = sret x' /\ uncompress2_hbody iv hk source (u2dt x d) = sret (u2dt x' d).
Proof.
  intros iv St hk source x d. unfold uncompress2_hbody, inflate_h0.
  cbn [u2dt u2_s u2_z u2_len u2_left u2_in_pos u2_avail_in u2_avail_out u2_out_rev u2_err].
  destruct (if u2_avail_out x =? 0 then _ else _) as [ao lft].
  destruct (if u2_avail_in x =? 0 then _ else _) as [ai len].
  rewrite <- zc_dt_mk. set (zc := mkZCall _ ao (u2_z x)).
  destruct (inflate_hm_dt iv hk (u2_s x) zc Z_NO_FLUSH gz_header_zero d) as [E | (s' & zr & hd' & E1 & E2)].
  - left. rewrite E. reflexivity.
  - right. exists (mkU2 s' (zr_strm zr) len lft (u2_in_pos x + zr_consumed zr) (wrap32 (ai - zr_consumed zr))
                   (wrap32 (ao - zlength (zr_output zr))) (List.rev_append (zr_output zr) (u2_out_rev x)) (zr_rc zr)).
    rewrite E1, E2. split; reflexivity.
Qed.

Definition smapS {St A} (f : A -> A) (m : SM St A) : SM St A := sbind m (fun a => sret (f a)).
(** two runs of the loop: the same, or the second is the first with its final stream's data_type changed *)
Definition RELU {St} (m2 m1 : SM St u2st) : Prop := m2 = m1 \/ exists d', m2 = smapS (fun y => u2dt y d') m1.

Lemma step_sret : forall {St B} (y : u2st) (K : bool * u2st -> SM St B),
  sbind (sbind (sret y) (fun x' => sret (u2_err x' =? Z_OK, x'))) K = K (u2_err y =? Z_OK, y).
Proof. reflexivity. Qed.

Lemma hloop_dt_nat : forall iv {St} (hk : zhooks St) source k n x d, n <= Z.of_nat k ->
  RELU (uncompress2_hloop iv hk source n (u2dt x d)) (uncompress2_hloop iv hk source n x).
Proof.
  intros iv St hk source k. induction k as [|k IH]; intros n x d Hn.
  - unfold uncompress2_hloop. rewrite !sloopZ_le0 by lia. right. exists d. reflexivity.
  - destruct (Z_le_gt_dec n 0) as [H0|H0].
    + unfold uncompress2_hloop. rewrite !sloopZ_le0 by lia. right. exists d. reflexivity.
    + unfold uncompress2_hloop. rewrite !sloopZ_step by lia. cbv beta.
      destruct (hbody_dt iv hk source x d) as [E | (x' & E1 & E2)].
      * left. rewrite E. reflexivity.
      * rewrite E1, E2, !step_sret. cbv beta. cbn [fst snd]. rewrite u2_err_dt.
        destruct (u2_err x' =? Z_OK).
        -- apply IH. lia.
        -- right. exists d. reflexivity.
Qed.

(** THE LOOP *)
Theorem hloop_dt : forall iv {St} (hk : zhooks St) source n x d,
  RELU (uncompress2_hloop iv hk source n (u2dt x d)) (uncompress2_hloop iv hk source n x).
Proof. intros iv St hk source n x d. apply (hloop_dt_nat iv hk source (Z.to_nat n)). lia. Qed.
