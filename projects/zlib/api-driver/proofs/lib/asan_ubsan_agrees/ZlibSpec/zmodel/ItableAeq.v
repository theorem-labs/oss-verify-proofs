(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ItableAeq () := KReplay.lz_vm "##cnI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel8Inftrees5ItCtx00!t$u4ItSt00C!t#k9ItableAeq4xrelI47Corelib4Init5Logic3and00!sA82eq!u\n<InflateState8codetype!udn!ve,x_ty!vcv3aeq!t|u6x_lens!wH,7Numbers7BinNums1Z!vCw:!tE%_ofs!t'u7x_!vS$!vLxroot!t#u5x_max!u#xmask!zMv5strel!#44t6ItStep!z3w7it_step!#3u75Fals!~ox6t_huff!yKvt_sym!s~xlen!v#xnext!t#xcurr!t#xdrop!w%yow!u#xused!u#xmi!y&m6ZIface3a!w|w7t_coun!#7Mvt_tbl!w}xworkC!#4G68eq_ind_r!#4e19Datatypes4pro!#A|4!sF-bool00C56Stdlib6ZArith6BinInt1Z3ltb!sC=add!xes7arr_getK!#?\>2!sD=8positive03!wRu8it_matchK!w6A1!u4@1!w4>eb!vos5wrap8!v&yextra!uD=sub!}xvit_base!xqG!y>H1C!x;<and!{d>eq!wst6wrap16K!#3Lt!#Aq%2!t%u!#P&$!vd>neg!xvv<it_incr_back!wk<4land!wlx32!}`tshl!s|u7arr_set!}@yfil!#;:l!#T7/9code_pack!u0u=it_not_enough!yS<6shift!#=ju@it_subtable_curr!~O}3!t%}1!#?z76!#?z$!vSl!#Pe+;!z-&_aeqK!#[x;1K!#[x:1!tbv7aeq!|lp!t%2g!t%x;!#<2%_!#[~n!t,,<!#>Y&_aeq".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition aeq (a b : arr) : Prop := arr_len a = arr_len b /\ forall i, arr_get a i = arr_get b i.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma aeq_len : forall a b, aeq a b -> arr_len a = arr_len b.
Proof. intros a b [L _]. exact L. Qed.
Lemma aeq_get : forall a b i, aeq a b -> arr_get a i = arr_get b i.
Proof. intros a b i [_ G]. apply G. Qed.
Lemma aeq_inb : forall a b i, aeq a b -> arr_inb a i = arr_inb b i.
Proof. intros a b i [L _]. unfold arr_inb. rewrite L. reflexivity. Qed.
Lemma aeq_set : forall a b i v, aeq a b -> aeq (arr_set a i v) (arr_set b i v).
Proof.
  intros a b i v H. split.
  - rewrite !arr_len_set. apply aeq_len. exact H.
  - intros j. rewrite !arr_get_set, (aeq_inb a b i H), (aeq_get a b j H). reflexivity.
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma aeq_init_get : forall n (a : arr), arr_len a = n -> aeq a (arr_init n (arr_get a)).
Proof. intros n a H. split; [rewrite arr_len_init; exact H | intros i; rewrite arr_get_init; reflexivity]. Qed.

(* [comment removed for export] *)
Ltac csplit := repeat match goal with |- _ /\ _ => split end.
Ltac fin_rel := cbv beta iota delta [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work fst snd];
                csplit; first [reflexivity | assumption | apply aeq_set; assumption].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Iter.
  Context {A B : Type} (RA : A -> A -> Prop) (RB : B -> B -> Prop).
  Variables (step1 step2 : A -> A + B) (dflt1 dflt2 : A -> B).
  Hypothesis Hstep : forall x y, RA x y ->
    match step1 x, step2 y with
    | inl x', inl y' => RA x' y'
    | inr b, inr b' => RB b b'
    | _, _ => False
    end.
  Hypothesis Hdflt : forall x y, RA x y -> RB (dflt1 x) (dflt2 y).

  Lemma iterK_nat_rel : forall n x y, RA x y ->
    match iterK_nat n step1 x, iterK_nat n step2 y with
    | inl x', inl y' => RA x' y'
    | inr b, inr b' => RB b b'
    | _, _ => False
    end.
  Proof.
    induction n as [|n IH]; intros x y H; cbn [iterK_nat]; [exact H|].
    pose proof (Hstep x y H) as S. destruct (step1 x) as [x'|b]; destruct (step2 y) as [y'|b']; try contradiction.
    - apply IH. exact S.
    - exact S.
  Qed.

  Lemma iterZ_rel : forall n x y, RA x y -> RB (iterZ n step1 dflt1 x) (iterZ n step2 dflt2 y).
  Proof.
    intros n x y H. rewrite !iterZ_nat. pose proof (iterK_nat_rel (Z.to_nat n) x y H) as K.
    destruct (iterK_nat _ step1 x) as [x'|b]; destruct (iterK_nat _ step2 y) as [y'|b']; try contradiction.
    - apply Hdflt. exact K.
    - exact K.
  Qed.
End Iter.

Lemma loopZ_rel : forall {A} (R : A -> A -> Prop) n (step1 step2 : A -> bool * A) x y,
  (forall x y, R x y -> fst (step1 x) = fst (step2 y) /\ R (snd (step1 x)) (snd (step2 y))) ->
  R x y -> R (loopZ n step1 x) (loopZ n step2 y).
Proof.
  intros A R n step1 step2 x y Hs H. unfold loopZ.
  apply (iterZ_rel R R); [| intros; assumption | exact H].
  intros a b Hab. pose proof (Hs a b Hab) as [E S].
  destruct (step1 a) as [c a'], (step2 b) as [c' b']. simpl in E, S. subst c'. destruct c; exact S.
Qed.

Lemma forZ_rel : forall {A} (R : A -> A -> Prop) lo hi (body1 body2 : Z -> A -> A) x y,
  (forall i a b, R a b -> R (body1 i a) (body2 i b)) ->
  R x y -> R (forZ lo hi body1 x) (forZ lo hi body2 y).
Proof.
  intros A R lo hi body1 body2 x y Hb H. unfold forZ.
  set (R2 := fun p q : Z * A => fst p = fst q /\ R (snd p) (snd q)).
  assert (K : R2 (loopZ (hi - lo) (fun ia : Z * A => let '(i, a) := ia in if i <? hi then (true, (i + 1, body1 i a)) else (false, (i, a))) (lo, x))
                 (loopZ (hi - lo) (fun ia : Z * A => let '(i, a) := ia in if i <? hi then (true, (i + 1, body2 i a)) else (false, (i, a))) (lo, y))).
  { apply loopZ_rel; [| split; [reflexivity | exact H]].
    intros [i a] [j b] [E S]. unfold R2. simpl in E, S |- *. subst j.
    destruct (i <? hi); simpl; repeat split; try reflexivity; first [apply Hb; exact S | exact S]. }
  exact (proj2 K).
Qed.

(* [comment removed for export] *)
Lemma forZ_ext : forall {A} lo hi (body1 body2 : Z -> A -> A) x,
  (forall i a, body1 i a = body2 i a) -> forZ lo hi body1 x = forZ lo hi body2 x.
Proof.
  intros A lo hi body1 body2 x Hb. apply (forZ_rel eq); [| reflexivity]. intros i a b ->. apply Hb.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma it_count_aeq : forall lens lens' ofs codes count, aeq lens lens' ->
  it_count lens ofs codes count = it_count lens' ofs codes count.
Proof.
  intros lens lens' ofs codes count H. unfold it_count. apply forZ_ext.
  intros sym cnt. cbv beta. rewrite (aeq_get lens lens' _ H). reflexivity.
Qed.

Lemma it_sort_aeq : forall lens lens' ofs codes offs work work', aeq lens lens' -> aeq work work' ->
  fst (it_sort lens ofs codes (offs, work)) = fst (it_sort lens' ofs codes (offs, work'))
  /\ aeq (snd (it_sort lens ofs codes (offs, work))) (snd (it_sort lens' ofs codes (offs, work'))).
Proof.
  intros lens lens' ofs codes offs work work' HL HW. unfold it_sort.
  match goal with |- fst (forZ _ _ ?b1 _) = fst (forZ _ _ ?b2 _) /\ _ =>
    apply (forZ_rel (fun p q : arr * arr => fst p = fst q /\ aeq (snd p) (snd q)) 0 codes b1 b2) end.
  - intros sym [o1 w1] [o2 w2] [E S]. cbn [fst snd] in E, S |- *. subst o2.
    rewrite (aeq_get lens lens' _ HL). destruct (negb _); cbn [fst snd]; [| split; [reflexivity | exact S]].
    split; [reflexivity | apply aeq_set; exact S].
  - split; [reflexivity | exact HW].
Qed.

Lemma it_base_aeq : forall ty w w' i, aeq w w' -> it_base ty w i = it_base ty w' i.
Proof. intros ty w w' i H. unfold it_base. destruct ty; try reflexivity. apply aeq_get. exact H. Qed.
Lemma it_extra_aeq : forall ty w w' i, aeq w w' -> it_extra ty w i = it_extra ty w' i.
Proof. intros ty w w' i H. unfold it_extra. destruct ty; try reflexivity. apply aeq_get. exact H. Qed.

Lemma it_fill_aeq : forall here incr huff drop next fill t t', aeq t t' ->
  aeq (it_fill here incr huff drop next fill t) (it_fill here incr huff drop next fill t').
Proof.
  intros here incr huff drop next fill t t' H. unfold it_fill.
  match goal with |- aeq (snd (loopZ _ ?s1 _)) (snd (loopZ _ ?s2 _)) =>
    apply (proj2 (A := fst (loopZ fill s1 (fill, t)) = fst (loopZ fill s2 (fill, t'))));
    apply (loopZ_rel (fun p q : Z * arr => fst p = fst q /\ aeq (snd p) (snd q))) end.
  - intros [f1 t1] [f2 t2] [E S]. cbn [fst snd] in E, S |- *. subst f2.
    destruct (negb _); cbn [fst snd]; (split; [reflexivity|]); (split; [reflexivity | apply aeq_set; exact S]).
  - split; [reflexivity | exact H].
Qed.

(* [comment removed for export] *)
Definition xrel (x x' : ItCtx) : Prop :=
  x_ty x' = x_ty x /\ aeq (x_lens x) (x_lens x') /\ x_lens_ofs x' = x_lens_ofs x /\ x_table x' = x_table x
  /\ x_root x' = x_root x /\ x_max x' = x_max x /\ x_mask x' = x_mask x.
Definition strel (s s' : ItSt) : Prop :=
  t_huff s' = t_huff s /\ t_sym s' = t_sym s /\ t_len s' = t_len s /\ t_next s' = t_next s /\ t_curr s' = t_curr s
  /\ t_drop s' = t_drop s /\ t_low s' = t_low s /\ t_used s' = t_used s /\ t_min s' = t_min s /\ t_count s' = t_count s
  /\ aeq (t_tbl s) (t_tbl s') /\ aeq (t_work s) (t_work s').

Lemma it_step_rel : forall x x' s s', xrel x x' -> strel s s' ->
  match it_step x s, it_step x' s' with
  | ItCont a, ItCont b | ItBreak a, ItBreak b | ItFail a, ItFail b => strel a b
  | _, _ => False
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_ItableAeq ()) [] "#+XIp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10Q10g001JS11Q11g002cf3f2O2g004;S1!s-$VS13g0050S14g006QS15f3O1Q15f4O1O3Q!sN$7hS16g009?S17f4O1Q17f3O1O2Q12Q!si$:XS18g00;6S19!si%9!si+Q13Q!sD$<SS1:!sD%:!sD5=mS1;!sD%;!sD5?FS1<!sD%<!sD'!sA&@^S1=!sA%=!sA%O2!s$'g00B7S1>!us+CPS1?p-0g00DkS1@f6f4O2S1AQ!s=$Q1AQ1>f1f0O2S1Bg00FES1CQ1Ci201xi211bi222stn0112000031012110122!s'$!so-CQ1BQ1C!sQ12!sV,!sQ1CQ1B!sQ6!sV%i231a!sD1!s'-pB1000f0!v2$4Q15f5!x5%6!vf+6Q17f7!x'%6!x',Q18Q19f6!wy%7!w=0Q1:!s?%:!s?4;!s?%;!s?4<!s?%<!s?'!s<%=!s<%=!s<%!we,!th,8!th%7!th4!u%$9f8!th4!s?$:!s?4!ta$Q1;!s?4!ta$Q1<!s?'!th'!s<$=!s<%!tf,>f7f6O!wh+@f:f8O2S1D!s8'D!xJ%!xM4!xx6D!xxMD!xxE!xsF!vp$:!vp%9!vp4!s?$9f;!vp4!s?$:!s?4;!s?%;!s?4<!s?%<!s?'!vp'!s<$=!s<%!xX0!tP';!tP%<!tP4!s?$:!s?4!tI$Q1;!s?4!tI$Q1<!s?'!tP'!s<$=!s<%!x@,;f:!x@/>f<O2S1E!s8'E!x@ME!x@ME!x@h!vX'=!vX%>!vX4>!vX%?!vX4!s?$;!s?4<!s?%<!s?'!vX'!s<$=!s<%!x$4!t-$Q1:f@!t54!s?$;!s?4!t-$Q1<!s?'!t5'!s<$=!s<%!we'?f>!we/Bf@O2S1F!s8'F!weMF!weMF!wen:fA!v=%B!v=4B!v=%C!v=4!s?$<!s?'!v='!s<$=!s<%!wJ2!sk$Q1;fD!sr4!s?$<!s?'!sr'!s<$=!s<%!w/%CfB!w//FfDO2S1G!s8'G!w/MG!w/MG!w/n;fE!uz%F!uz4F!uz%G!uz1!s<$=!s<%!vl0!sP$Q1<fH!sW1!s<$=!s<'>fGfF!vQ/JfHO2S1H!s8'H!vQMH!vQMH!vQn<fI!u_%J!u_1J!u_%K!u_'JfI!v?-g00FbS1I!sM%I!sM'!sD,H;S1J!sD%J!sD5ISS1K!sD%K!sD5JkS1L!sD%L!sD5LDS1M!sD%M!sD5M]S1N!sD%N!sD5O6S1O!sD%O!sD5PNS1P!sD%P!sD5QgS1Q!sD%Q!sD/g00S?S1Rg00TSS1S!sI%S!sI-6g00UmS1TfKO1Q1T!w1$!s>&WES1U!s>%U!s>%!s$7!yw,NfLO2S1V!s8'V!ywMV!ywMV!yw^!yq,IfL!y4%M!vj0Q1JfM!y/%N!s?2K!s?%K!s?4L!s?%L!s?4M!s?%M!s?4N!s?%N!s?4O!s?%O!s?4P!s?%P!s?4Q!s?%Q!s?1RQ1S!s?%S!s?-6Q1TfN!xU%M!xU&Q1U!s9%U!s9%!xP9!v<-!sS$JfO!v<4!s?$K!s?4!v5$Q1L!s?4!v5$Q1M!s?4!v5$Q1N!s?4!v5$Q1O!s?4!v5$Q1P!s?4!v5$Q1Q!s?1R!v5&Q1S!s?-!v<$O!v<%N!v<-!s9$!vC$!v:9!{d'RfPO2S1W!s8'W!{dMW!{dMW!{dhJfP!x5%Q!x54Q!x5%R!x54!s?$L!s?4M!s?%M!s?4N!s?%N!s?4O!s?%O!s?4P!s?%P!s?4Q!s?%Q!s?1!x5$!s?$S!s?-!x5$R!x5%Q!x5-!s9$U!s9%O!{I?!ur$Q1KfS!uy4!s?$L!s?4!ur$Q1M!s?4!ur$Q1N!s?4!ur$Q1O!s?4!ur$Q1P!s?4!ur$Q1Q!s?1R!ur&Q1S!s?-!uy$S!uy%R!uy-!s9$!v$$O!{->VfTO2S1X!s8'X!{-MX!{-MX!{-hKfT!wr%U!wr4U!wr%V!wr4!s?$M!s?4N!s?%N!s?4O!s?%O!s?4P!s?%P!s?4Q!s?%Q!s?1!wr$!s?$S!s?-!wr$V!wr%U!wr-!s9$U!s9%!zk>!uW$Q1LfW!u^4!s?$M!s?4!uW$Q1N!s?4!uW$Q1O!s?4!uW$Q1P!s?4!uW$Q1Q!s?1R!uW&Q1S!s?-!u^$W!u^%V!u^-!s9$!ue$!zP=ZfXO2S1Y!s8'Y!zPMY!zPMY!zPhLfX!wW%Y!wW4Y!wW%Z!wW4!s?$N!s?4O!s?%O!s?4P!s?%P!s?4Q!s?%Q!s?1!wW$!s?$S!s?-!wW$Z!wW%Y!wW-!s9$U!s9%!z5<!u<$Q1Mf[!uC4!s?$N!s?4!u<$Q1O!s?4!u<$Q1P!s?4!u<$Q1Q!s?1R!u<&Q1S!s?-!uC$[!uC%Z!uC-!s9$!uJ$!yr;^f\O2S1Z!s8'Z!yrMZ!yrMZ!yrhMf\!w<%]!w<4]!w<%^!w<4!s?$O!s?4P!s?%P!s?4Q!s?%Q!s?1!w<$!s?$S!s?-!w<$^!w<%]!w<-!s9$U!s9%!yW:!ty$Q1Nf_!u$4!s?$O!s?4!ty$Q1P!s?4!ty$Q1Q!s?1R!ty&Q1S!s?-!u$$_!u$%^!u$-!s9$!u/$!y<9bf`O2S1[!s8'[!y<M[!y<M[!y<hNf`!vy%a!vy4a!vy%b!vy4!s?$P!s?4Q!s?%Q!s?1!vy$!s?$S!s?-!vy$b!vy%a!vy-!s9$U!s9%!xy8!t^$Q1Ofc!te4!s?$P!s?4!t^$Q1Q!s?1R!t^&Q1S!s?-!te$c!te%b!te-!s9$!tl$!x^7ffdO2S1\!s8'\!x^M\!x^M\!x^hOfd!v^%e!v^4e!v^%f!v^4!s?$Q!s?1!v^$!s?$S!s?-!v^$f!v^%e!v^-!s9$U!s9%!xC6!tC$Q1Pfg!tJ4!s?$Q!s?1R!tC&Q1S!s?-!tJ$g!tJ%f!tJ-!s9$!tQ$!x$5jfhO2S1]!s8']!x$M]!x$M]!x$hPfh!vC%i!vC4i!vC%j!vC4!s?$S!s?-!vC$j!vC%i!vC-!s9$U!s9%!we4!t$$Q1Qfk!t/4!s?$S!s?-!t/$k!t/%j!t/-!s9$!t6$!wJ3nflO2S1^!s8'^!wJM^!wJM^!wJhQfl!v$%m!v$4m!v$%n!v$1n!v$%m!v$-!s9$U!s9%!w//R!se&Q1Sfo!sl1o!sl%n!sl-!s9$!ss$!vl1rfpO2S1_!s8'_!vlM_!vlM_!vle!ue$p!ue%q!ue1r!ue%q!ue-!s9$U!s9%!vQ&!sQ$s!sQ%r!sQ-!s9$U!s9'!v6'vftO2S1`!s8'`!v6M`!v6M`!v6b!uJ$u!uJ%t!uJ-v!uJ%uO1O2g00X^S1a!$%<%yO1!s0$?!$'x$Y<S1b!zj$8Q1?g00Y\S1cQ!s:'O2S1dg00Z<S1eg00ZYS1fg00[6S1g!sI$UfxO1Q1JfxO1O3S1hg00\NS1ig00\lS1!}x$S1kg00]QS1lQ15fzO1O1S1m!tk$^lS1n!t<%g00_LS1oQ1hO4S1pQ1cQ!tM$_jS1qQ1mQ1hO2Q!sU-`GS1rg00a]S1s!t%&!tb&g00c8S1tQ1hQ1mO2S1uO3!s=%US1v!sS1Q!sC$4!t%+Q!u6$doS1wQ!s%-g00eTQ!uJ$!s$-Q1oO4S1xn010!s#$!wv$!s401!uA$?g00f9S1yg00fWS1zg00g4S1{Q1tQ!vn&S!td%K!vC$3Q1i!t=%2O1S1|Q1oO2S1}Q1z!sI&Q1<f|!w%%~O2S20g00hKS21g00ifS22!tG$8g00k?S23Q!tB$k]S24Q1I!t9/2S25!t,$O1Q!xQ$m<S26!sK+tQ25!t[-2Q25O2Q1o!uj1S27g00mZS28Q1fQ1J!sc%!u:-29!t_%Q1yQ1}Q23Q1~!tL%:!ux'7f|!tR$Q19!s0%!z#'zO1Q29O3S2;O2O3!u0&!tP3<Q1L!tE%M!s,%N!s,%O!s,%Pfz!xs$o1S2=!ti'!sR&O2S2>g010GS2?!wT4Q1|O4S2@g011_S2Ag0139S2Bf1Q1r!x0$K!t?-O2S2CO1f0O3S2DQ!t:-2CO2S2E!vy+!tn&!u'%2>Q1T!sf$7S2F!ul&O<S2GO1S2H!y]%!v[$eQ1;!v>$2<O2!vg$zQ26Q27Q1=!y%&2IQ1OQ!sa%JO2!s:%K!zI'14YS2LQ15!sl%!wx%P!sU$g0169S2M!u&'g016YS2NQ2@Q2<!x0'zQ1N!t+&O!yQ$!t`+O!{c1S2P!zf'4S2QO2!xy%RO2g018<S2SQ22Q27Q29!t,$fQ1L!t#$Q1Q!t/&TO2S2UQ2QQ2PQ2JQ2RQ2T!t]$FQ1U!sK$O<S2VO1S2Wg019WS2X!s|0!sd,IQ2R!t$$VO1!si$!xZ$2F!tG$:!u8%IO2S2YQ2BQ2Q!uM'1tQ2U!sH&O2!#36$U!sl$O<O1S2Z!ul-101Q2X!u3&[!s?1i243brkn01124!s;,57here_opi268!s1$valn20!#8O&121125126S2!#JY'!#7a+!#6&$!y,$kQ1lf1!#8]$!#6B%Q1q!s;&!#6A0!zx$sf!#5]+!#6,$!se&S2]O3O1Q1v!sH,!s9$4Q!#5DFQ20Q!zq+!z6'Q2Lf3Q2RO2Q2WQ!vR5!vJ2!vC1!v+9!#D0L2!#D0L2!#D0P112!s'-i271cpB0127Q1a!w-$9!#<h$8!t,'!x1EQ15f{O1O1S2_!x922_!x57!sW&!x:12_O2S2`!x6&!sI2!s>$!x;CS2a!x>-1!|c,!~e%!#7_4f3Q!#7H?b!#7HEQ2>!~<+!#5Y&cO1!#5V7b!#5V+!#5G$cO1S2d!#5G$!z4+Q15f}!#5?/cO1Q!#5:+Q!#55%b!#550!sr$e!#550e!v?3f!#55,g!#55&hO2Q!#50/b!#50&c!#50%!t&$iO2S2jQ2gQ2fQ2dQ2hQ2i!#50,c!us%kO!#3W$!st-!s\,IQ2h!sx$k!#5$1!#4q%g!#4q-j!#4q4k!#4q$!#4n5c!s<3!}GGl!}GMl!}GMl!}G`81z!}G$8!}G':!}GF!{`SQ19!yz%!{e$S2m!{h:n!{hZoO1S2p!{k8n!{k3!sR$q!zI%r!{n@!sP$s!{q6n!{q1!sN$t!#EZ$2u!tH+t!{t3v!{t-w!{t'x!{t3n!{t'o!{t&!t,$yO2S2zQ2wQ2vQ2qQ2xQ2y!{t-!sK${O<S2|!{w3nQ!s_,IQ2x!s{$|!{w2!#4L$IO2!{~$w!{~/zf3!{y-|!{y<!tQ$}!{|U~!{|M~!{|M~!{|^!{w1;!{wS!zG0f3!zB&!z&=!yz@2uf3!yb530!yb,3!#XO$1S32!yb52zQ31Q30Q2qQ32!yJ,!yB$33!yB8!sW&IQ32Q1QQ!sL%!#D=3!u6$IO2S34Q2BQ31f3!yE%!sC&!yJ,33!yJ9!yBU35!yBL35!yBL!sQ&!yBg<!yBO!#OQ$!#Qi'f3O2S36O2!#6Q5!#O|'3!$YG$!#6@:37!#6@X38O!#?&3}O1Q37!#6=138O1S39!#?&B!sv$!{;437!#67/!sr%:!#?&'!t?$:!{P3;f3O4S3<!{K'=!{K237!#6/%!u:%Q!s}&>O2S3?Q3<Q3;Q39Q3=Q3!um,!sK$O<S3@!{h237Q!s\+2IQ3=!sx$@!{h2!{Y&<!u+'1tQ3?!{^5@!#6&:38!#>}U3A!{cM!$aHL3A!{cl=!{c^Q1<!v[%S3BO2S3C!{k@B!sP%D!{n=E!{nZF!{n:EO2S3G!#VM-!}e%H!{{$FO1S3I!{{DF!{{8E!{{1!sr$J!{{1J!{{3K!vN'4S3L!|$'M!|$3E!|$'F!|$&!t&$NO2S3OQ3LQ3KQ3IQ3MQ3N!|$-F!v$%P!|$3EQ!s\,HQ3M!sx$P!#8j;3H!#?3$3L!|4/O!|45P!|4<F!|4WQ!|4MQ!|4MQ!|4lIfw!|4M!{n+!#>K%!z=%4f3!#b}+3R!#b}+Q26!#<t$3R!#bs/3R!#bs63S!y<'!|9LAQ2DQ2Ef3!#`,=3T!|^-U!|^/!|O/3SQ1=!~Q'V!|T$UO1S3W!|TDU!|TG!sr$X!|T1X!|T3Y!|T-Z!|T'[!|T+!v>,!|T%!$>^$!t&&\O2S3]Q3ZQ3YQ3WQ3[Q3\!tX$T!{<$U!uv%^!|T+!st+!s\,VQ3[!sx$^!|T/3T!|T/V!|T&Z!|T/]!|T5^!|T<U!|TW!#uFL3!#uFL3_!|TlJ!|TF1!#[}'fQ!#qL-f1O3S3`!|0,Q!#\7$!#[{'oQ3`O4!sf'qQ2_Q3`!#\EE3`!#\E$3a!#\E8!s>$!#aZI!~X:Q1I!sx%!~]+b!~]0!sF+tQ3b!~b1b!~b8c!|h%f!#pa03d!tF&3D!#Tz:!#n=/3dO3!#]p<3e!#3iT!u?+!#3n<f!#3n,gO!#=N8e!#F>+6Q3c!#3z,hQ1OQ3gO1S3i!#3zCg!#3z7e!#3z0!sr$j!#3z0j!#3z2k!#3z,l!#3z&m!#3z+cQ3d!t$$!#3z$!uN$Q!t&&nO2S3oQ3lQ3kQ3iQ3mQ3n!tX$f!~b$g!v&%p!#3z+!st'!s\,hQ3m!sx$p!#3z/f!#3z-h!#3z%l!#3z-o!#3z4p!#3z;g!#3zVq!#3zLq!#3zLq!#3zkK!#3z]Q1JfyO1O3S3r!#4#?r!#4#2r!#4#Fr!#4#%s!#4#9s!#iFF3t!|Q-zQ!#|m4f3!#|h13u!#^4$3vQ1zf3!#I;,w!#Q}'!#4n7!#Gc$x!#4i;x!#4i0x!#4i7y!}W'J!s^%!tg/z!}Q'yQ3vQ23Q3w!~A%!#4{Fz!#4{$S3{f3!tC3|!#4yJ!#{o,f3Q3uO4S3}Q2AQ!#{`+!#A}'O2S3~!#{[$!#{X-3~O2!#5^D40!#5^+41O!#5^8|!#5^/y!#5^+42Q1OQ41O1S43!#5^B!t,$!#5^03}Q3|!#5^/!sr%4!#5^/44!z&245!#5^+46!#5^%47!#5^+yQ3z!t$$fQ1L!tG%1Q!t&&8O2S49Q46Q45Q43Q47Q48Q3}Q!v%$!sK$O<S4:!#5^+!st'!s\,2Q47!sx$:O1Q3}!wv&40!#5^,42!#5^$46!#5^,49!#5^34:!#5^:41!#5^U4;!#5^K4;!#5^K!sQ&!#5^fL!#5^E!#3RCQ1Kf{!$1A34<!#3W$4=!#Uq%!{a$!#3\&4>O2S4?!#AOB{!sS%@!#3d:4@!#3d/4@!#3d64AQ!#3K-4=Q23Q4>O1S4BO2Q3{!t8&!s]3Cf3!~yO!uZ'4<O4S4D!~~1!uw+!#3'&4E!$/`%4F!#3--4EO2S4G!#310f3!#3+0H!#3+,I!#3+84CO2S4J!#3/+4A!#3/,KQ1OQ4IO1S4L!#3/CI!#3/34DQ4C!#3/0!sr$M!#3/0M!#3/2N!#3/,O!#3/&P!#3/'!wn%4C!#3/&I!#3/%!t&$QO2S4RQ4OQ4NQ4LQ4PQ4Q!tX$H!}o$I!v,%S!#3/'!st+!s\,KQ4P!sx$SO1Q4D!#3/&H!#3/-KO2S4TQ2BQ4O!#32-R!#324S!#32;I!#32VU!#32LU!#32LU!#32kM!#32N!~9+!xC,L!#>l$!|Z:!{i+f3O2S4V!wf$AQ4FQ!{t3!sp&Q4V!{y-W!{y-X!{y/!{j+!{[&XO1S4Y!{[DX!{[G!sr$Z!{[1Z!{[3[!{[-\!{[']!{[<X!{[&!t&$^O2S4_Q4\Q4[Q4YQ4]Q4^!tX$W!z@$X!ug%`!{[6!s\+KQ4]!sx$`!{[0WQ!{L&\!{L/_!{L5`!{L<X!{LWa!{LMa!{LMa!{LlN!{LgQ1M!{S'!{L:!sH&O2S4bQ!#8{9!{p%c!#D{44c!#D{'f3!{u+b!{u-d!{u-e!{u?eO1S4f!{uDe!{uG!sr$g!{u1g!{u3h!{u-i!{u'j!{u<!$^g$!t&&kO2S4lQ4iQ4hQ4fQ4jQ4k!tX$d!zi$e!ug%m!{u6!s\+KQ4j!sx$m!{u0d!{u'i!{u/l!{u5m!{u<e!{uWn!{uMn!{uMn!{ulO!{unQ1N!zq'!{u%!{a=!sQ&O2S4o!#A^&p!{i0oO2S4q!#8h,{!#8h,!{q/r!{q-s!{q?sO1S4t!{qDs!{qG!sr$u!{q1u!{q3v!{q-!$2c&4x!{q<s!{q&!t&$yO2S4zQ4wQ4vQ4tQ4xQ4y!tX$r!ze$s!ug%{!{q6!s\+KQ4x!sx${!{q0r!{q'w!{q/!$+:44{!{q<s!{qW|!{qM|!{qM|!{qlP!{quQ1O!{x&!{q%!zk0}!zk?}O1S4~!zkD}!zkG}O1S50!zk05!#\?25!#Nz'4S52!zk&53!zk<}!zk&!t&$4O2S55Q52Q51Q4~Q53Q54!zk-}!ug$56!zk5!s\,KQ53Q1QQ!sL$!zk552!zk-55!zk456!zk<}!zkV57!zkL57!zkL!sQ&!zkdRQ1S!zk%R!zkH!#U/3!#z3$!#U&458!#U&$59Q4>!#aM'!#Sf159Q!#S^?5:!{r?Q1P!#7j&!xQ$!tY+Q58O4S5;!|305<O!#R]75:!#^c'!|?%5<O1S5=!|?C!sv$!|?15;Q5:!|?0!sr%>!|?1>!|?3?!|?-@!|?'A!|?25:!|?&!u?%Q!t&&BO2S5CQ5@Q5?Q5=Q5AQ5BQ!ur'!sK$O<S5D!|?25:Q!s\+4KQ5A!sx$DO1Q5;!|?4@!|?/C!|?5D!|?;5<!|?W!%cnL5!%cnL5E!|?c3g01;2S5F!xM$!#ga&!|J$JfwO1O3S5G!#8CA1!#m?+f!#i2,!#m$3f1!#m#0f1O!#l~Cf1!#l}$5H!#l}8!s>$!#y~I!#`N7!sr$!~J8I!~J&J!~J$S5K!~M:J!~M$S5L!~P=M!~PO!td1Q5IO4S5N!~U1O!~U:M!~U3OO1S5P!~UDO!~U5NQ5M!~U1!sr$Q!~U1Q!~U3R!~U-S!~U'T!~U3M!~U'O!~U&!t&$UO2S5VQ5SQ5RQ5PQ5TQ5UQ!ur'!sK$O<S5W!~U3MQ!s\+4KQ5T!sx$WO1Q5N!~U4S!~U/V!~U5W!~U<O!~UAS5X!~X9!%CtL5!%CtL5Y!#;qd!~S&!}'$y!|a%w!v7&G!$b;%yO1O1S5ZO2S5[O3S5\!~jM!#3U+!t'$!#y'&5]!#3%1S5^!#y-/5]O4S5_!#30-Q5]O2S5`!#34-!$hx$v!#y845]!s}&!$,yG!w|;b!w|Mb!w|Mb!w|lv!w|2!we%c!weH5^Q!v~+!vs1!#7%0yO1Q!vd$1S5d!#7d$!vkYe!vkMe!vkMe!vkl!#;>-!#|w'!{r$!#8_-fO3S5g!w$`5d!zq1!w$+!$$`C5h!#7e%!#9~75L!#~M9f!$4:'!#:55i!#:5I!#9t2jO!#9t8i!#9t2jO1S5k!#9tCj!#9t7i!#9t0!sr$l!#9t0l!vC3m!#9t,n!#9t&o!#9t2i!#9t&!u?$Q!t&&pO2S5qQ5nQ5mQ5kQ5oQ5p!#9t,j!us%r!#9t2iQ!s\+4KQ5o!sx$r!#9t8n!#9t-q!#9t4r!#9t;j!#EKVs!}-Ms!}-Ms!}-r7!#4v$f!$uX&5gO2S5tO3!|yB!{yCf!{^;u!{^Zv!{^:u!{^3vO1S5w!{^Dv!{^8u!{^1!sr$x!{^1x!{^3y!{^-z!{^'{!{^3u!{^'v!{^&!t&$|O2S5}Q5zQ5yQ5wQ5{Q5|!{^-v!us%~!{^3uQ!s\+4KQ5{!sx$~!{^9z!{^/}!{^5~!{^<v!{^V60!{^L60!{^L!sQ&!#WD`!#AU,5G!#A?,5Z!#MB0Q5G!#MC-5ZQ5G!#MD15\O1Q5c!#LlEd!|E/!|T2f0!#9NJ}O!$8u7{!$8u,!|~961!|~M2AQ4pQ!#iO@{O1O7S62!tL&O<S63!}P961!}P263O1S64!}PC!sv$!}P461!}P0!sr%5!}P065!}P266!}P,67!}P&68!}P26!vx%L!tG%1Q!t&&9O2S6:Q67Q66Q64Q68Q69!tX$2Q1U!sK$O<S6;!}P261Q!s\+4KQ68!sx$;!}P/62!}P&67!}P-6:!}P46;!}P;63!}PU!z=6!#TK?|O1Q1Kf|!#TK36!$5s%6!$5s&!sP$<f!%>#$6!#`&+!ww%!$5p-!sz-2S6?!$5p3!$x:%6?!t?-2Q6?O!$5p56@!#D]+!s^$!tq/A!yD'yQ6=Q23Q6>!z4%!|_'~O!|_'!s0$!|_'|O1Q6A!|_,|!|_5BQ1L!t?%M!s,%N!s,%O!s,%P!s,$!#|[0!uf&C!#Vb+!v#,Q6<O4S6!#t95!t',O2S6!$6q&6!$6q/6EO2S6G!vZ+!tZ&!to%6C!}h-H!}h-!$6v5~O1Q6BO!$B|,6@Q1=!xC'J!}w$IO1S6K!}w6~!}w0!$6s46DQ6B!}w1!sr$L!}w+!tN$L!}w3M!yn'4S6N!}w'O!}w+6@Q6A!t$$!}w%!$6s%!t&%PO2S6QQ6NQ6MQ6KQ6OQ6P!tX$H!|k$!$6s$6R!}w+!st+!s\,JQ6O!sx$RO1Q6!#lg&6!$6s&!u'$JO2!~'$N!u='1tQ6Q!sE&!~'-R!~'<!$6pV6S!#<ULS!#<ULS!#<U]f0!#3`%2AQ6FQ!zTA|O1O7Q1R!{]&2!{],}!sX%}!z7%T!$^f$!{Z0TO2Q1I!sO-Q1L!#9:$!}+0!sh$!t:/g01;NQ2Bf3!t<,!ww$N!{M'UO1f2!t<2U!t<%!sO,Q1L!{W%!t<0~!t<'!sH$Tf}O1f8O9Q16!&Xj$!#6c7p+01@O1Q1K!s0&!#6i2V!#6i%W!#6i$!sV+<p+01!$t,$6XO2S6Y!|l$c!#83&c!#?D$!#7-9!sc&!sw&!sm&Z!#742!sL+tQ6Z!#770Z!#777[!#77'!sa+!uB/\!#7:+!v#8!t`1!v#2]!#30$!u;%!sL+!v#&D!sL%!#8-,!s<&!#81$!s3+!#84%!sc'6\!#87'!s9&!uH3^Q1L!t9+M!s0+N!s0+O!s0+P!s0'!y,0!v~-_!#8L'!uc4Q6]O4S6`f4!tl,O<S6aO!#7N2!uA'6^!#7Q/[Q1=!v#+S6bQ1OQ6aO1S6c!#7T4!sj'!#7W+!sP$d!#7Z2`Q6^!#7Z0!sN$!%Ac'!tZ+!%Af26f!w^-4S6!%Ai&6hO2S6i!#7c&[Q6\!t1$!#7c$!t'$jQ1Q!s1&kO2S6lQ6gQ6fQ6cQ6hQ6kQ!vC&!sJ&mO<S6n!#7h+!sy'!s^,bQ6h!sz$nO1Q6`!#w~%4!#7g$!u8+b!#7j%g!uM-1tQ6l!sK,!#7p,n!#7p;a!#7p@!}T01!}T?C!y5+C!xA%o!}T7C!tu&o!}T1o!}T8p!}T0C!}T3q!}TB!t`1!}T2r!}T5C!}T+E!}T8E!}T/E!}T2CO1Q6q!}T0C!}T5s!}T&C!|y+C!}T+C!}T+C!}T+C!}T7!v~&t!}T0!uc0Q6rO4S6u!}T3v!}T8EO1Q6s!}T0p!}T&!v#$S6w!}T$vO1S6x!}T9E!}T0!#WP46uQ6s!}Q1!su$y!}Q/!tW$y!}Q3z!w[-4S6{!}Q'|!#B3+pQ6q!t-$!}N%!#WV%!t0%}O2S6~Q6{Q6zQ6xQ6|Q6}Q!v:&!sJ$O<S70!}H,!ss'!s[,wQ6|Q1QQ70O1S71Q6u!}K5!u2$wO2S7!}N%{!uJ-1tQ6~!sN,!}N,!sw%3O<S74!}T8!#WuAS75!%u<,If0O1Q1If1!%r:-8Q1J!s?%J!s?4K!s?%K!s?4L!s?%L!s?4M!s?%M!s?4N!s?%N!s?4O!s?%O!s?4P!s?%P!s?4Q!s?%Q!s?1RQ1S!s?%S!s?-6Q1T!#r9$Tf0!zW%6Q1U!s9%U!s9%!s$9S76!#Ec31!#Ec675Q1CQ!sT$!#E821!#Ec17!%@^&76!#Ec71!#Ec@g01<mS77!v#'!#6e11Q18p+01Af;i291ii2:6t_huffi2;5t_symi2<5t_leni2=6t_nexti2>6t_curri2?6t_dropi2@5t_lowi2A6t_usedi2B5t_mini2C7t_counti2D5t_tbli2E6t_wo!%aY%90001<012:12;12<12=12>12?12@12A12B12C12D12ES78!u//9!sfU9O2S7:!#9B078Q1tQ7:!#9;/7:!#9;67;Q7;!yu/!#4T%!tb,:!tbS!#9?/7<Q7<O3S7=!{$-!#:5:1Q1R!tC%2!v#U>Q79!#:d17?!#:d-79!#6$%C!#:]7CO!#:],!s3$!tc30!tcU@!ut$O2O3Q79!wA3AQ7AO3S7B!v9-!w>,8!t<UCQ7CO3S7D!sw87!swUEQ7EO3S7F!sw86!swUGQ7GO3S7H!sw85!swUIQ7IO3S7J!sw84!swUKQ7KO3S7L!{y-!#?H+7EO2S7MQ7MO3S7N!#6{+!#?R$!zC$Q7?O4S7OQ7OO3S7P!#7/$!'&\$S7QQ16Q7@!yn,@!ynUO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[O2g01=HS7\!tu$;O2Q77Q7=Q7[Q!s:&<!s:&BQ7Z!s:'A!s:&DQ7Y!s:'C!s:&FQ7X!s:'E!s:&HQ7W!s:'G!s:&JQ7V!s:'I!s:&LQ7U!s:'K!s:&NQ7T!s:'M!s:&PQ7S!s:$RQ7O!s:&QQ7Rf1f9O4!s$7!xu-I!#HZ;AO!#D;&AO1O2S7]!#HZ6!sL$tQ7]!#6E0]!#6E7^!#HZ/!sa$!#47-_!#HZA!t`1!#4t1`!#V1$7a!#H]/!sY$!#4~+S7b!#5%KU!sf'7_!#H`/A!#H`37c!#H`%!t<$M!s0+N!s0+O!s0+P!s0'!#H`3!w+&d!#H`/!ui0Q7`O4S7ef2!tl&@!#EN$fO1!x7&7^Q7_Q!t^X7dQ7ef3!un,O<S7!&?02JQ!t;%JQ!sA4K!sA&K!sA5L!sA$S7h!s1$!sD3M!s_&M!sA5N!s_&i!s1$!sD3O!sD&j!s1$gO1S7k!#DK0!sG&l!s1$!&AL3!sD&m!s1$!&AQ3!td&S!sA/6Q1T!s6$!s-$!&AU,!s;&U!sy&n!#D^:e!#MJ/CO1Q7cO2S7o!#MM+7^!#MM%!zo&pQ7!$-L-!#^%2!#MY>!#LD/!#PAS6tQ6uf5!#QQ+O<S7q!#NSE7qO1S7r!#NS27r!#NS17s!#NS/7t!vB$1S7u!#NS:!tM$1Q!t0&vO2S7wQ7tQ7s!xq$qO1Q7uQ7v!u/'!s9$O<S7x!#NX4!s`+6wQ7u!s|$xO1S7y!#NX+5Q!#NF$7t!#NF07w!#NF7!se$zO<S7{!#NF67q!s<4!#Xf0!x92F!x92!#7K7DO!~~'!#^B$7|!#7K6!#Zv%7|!#7K0|!#7K7}!#7K/!sa$!#6f-~!#7KA!t`1!#7K080!#Y#4!sV$<!ug&!#EH5FO!#7E,!s3$!#7E,DO1Q7~!#7E/D!#7E381!{d&D!{d+D!{d+D!{d+D!{d+D!#7E6!v~%82!#7E/!uc0Q80O4S83!|B284!|B483Q8!#}o084O1S85!|B/FO1Q8!#}r286!vK-4S8!#}u&8!#}u+7}Q7~!t-$!|B$!tM$1Q!t0&9O2S8:Q87Q86Q1O!sD%88Q89Q!u/&!s9$O<S8!#}y+!sx+!s`+26Q7}!#4V%!w}$S8<Q88!t6$;O1Q83!|Q+!#X''!uF$<O2S8=Q2BQ87!u^-1tQ8:!sN,!|c,8!#~J;8!#X;3S8>Q!#T>J8>!#T>K!sQ%!#T>[Q6i!#7_7!ws8!s80!zrT82Q83f6!|&,O<S8?!xm&?O1S8@O2S8A!zA:!sH$B!zA4B!zA3C!zA1DQ8C!ya$?!#4_-!s4%!{\,8D!zh'EQ8@!tv'!sM$O<S8F!z'6AQ!t&%8<Q8E!u:$F!yq/6Q!y_&D!y_2A!y_8F!y_8!#hh1S!#6g;E!~H+!#cU$8G!#6g6!#8o%8G!#6g/8G!#6g68H!#6g/!sa$!#6&-I!#6gA!t`1!#6g1J!#6g4!sV$!x#$G!#6g7GO!#6g,!s3$!#6g,EO1Q8I!#6g/E!#6g4K!{,,8HQ8IQ8K!{,&E!{,+E!{,+E!{,+E!{,+E!#6y6!w8$!#6v/!ur0Q8JO4S8L!{`3!'0s$Q8MO1S8NO2S8O!{`$L!te$!{`/!sH$P!{`/GO1Q8P!{`3Q!v_-4S8RQ8Q!{`$M!{`0M!{`2R!{`'SQ8NQ!tv&!sM$O<S8T!{`+!vQ+8OQ!t&%26Q8H!#6e%!w{$S8UQ8S!uL$TO1Q8L!{r+!#6e'!u0$U!#r7$8R!uE-1tQ8O!sK,!|%-T!|%7S8V!#6LLV!#6LLV!#6L`!#c_CCf;!#WvS8W!sf/!#b>T8XO2S8Y!~p18W!w9$Y!~i1Y!~i8ZQ8ZO3S8[!#YF,!#bA0C!#bAa8\Q8\O3S8]!#Lq,!#bABC!#bAU8^Q8X!#4=2_!#4=-8X!#uxW!tc,!#bAT8`!ut$O2O3Q8X!wD3aQ8aO3S8b!v9-!wA0!#bDS!#4r/!sn,7!#]ZU8cO2S8dQ8dO3S8e!y7-!$AO&!w8$Q8_O4S8fQ8a!#52,!tI,!#beT8g!#O$28g!vX3h!#O$/8iQ8iO3S8j!tt,8hQ8hO3S8k!v{-!te,!#cST8lQ8lO3S8m!|:>!#cYS!#7W/!%:B&8nQ8nO3S8o!uF-cQ8cO3S8p!#V'+8fQ8fO3S8q!#U|$f5f4O2S8rQ16Q8`!zy,B!zyWsO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8|O2S8}O2!#aZ%8ZO2S8~Q77Q8]Q8}!s='\O2S90!s=$bQ8|!s='aO2S91!s=$eQ8{!s='dO2S92!s=$jQ8z!s='iO2S93!s=$kQ8y!s='hO2S94!s=$mQ8x!s='l!#bx$8oQ8w!s:'nO2S95!s=$pQ8v!s='cO2S96!s=$qQ8u!#cb%8fO2S97!s=$rQ8tf3f;!#ceE7!#zn$Q7x!#]b4!#zp$!sA5K!sA&K!sA5L!sA&L!sA5M!sA&M!sA5N!sA&N!sA5O!sA&O!sA5P!sA&P!sA471Q7y!#]F2!#zv$!sR/!#]F$xO!#]F$!#zy'7zQ73O!#]9;77Q!#:#$!#8z$!#5m$!#4$$!~8%!~&/26Q8Z!$'o/98Q98O3S99!sR$!|J$!|<%!|-'!#P&4EO1Q98O2S9:Q2BQ8i!#Yg08d!#Yg0S9;O4!$%u'9:Q9;O4O2S9<Q!|8$9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2Q!|,+9EQ!{z+9DQ!{o+9CQ!{d+9BQ!{Y+9AQ!{N%99Q9@!z{&98!{N+9?Q!{C+9>Q!{8+9=Q!{,%!t}$g01=bf5!u>'f3O5!{>I4!{>&{!{>54!{>&{!{>54!{>&{!{>54!{>&{!{>54!{>&{!{>54!{>&{!{>54!{>&{!{>54!{>&!sA3Q!sA&Q!sA2!{H%4!{H&{!{H2{!{H&4O!#eh,!s;$U!s;&!{R:n0112101!#Fq$pB212!xd$!t\&!#E99B!#E9U9F!sf/!#E9T9GO2S9H!#E909FQ1tQ9H!#E9/9H!#E969IQ9I!w1/!#;z1B!#E6a9JQ9JO3S9K!x<-!#E6BB!#E6U9LQ9GO!#E609M!#E6-9G!$F^V8s!u7$O2O3Q9G!v\3NQ9NO3S9O!uT-!vY,!$#lT9PQ9PO3S9Q!sw8!$#lT9RQ9RO3S9S!sw8!#D,T9TQ9TO3S9U!sw8!#C?T9VQ9VO3S9W!sw8!$#lT9XQ9XO3S9Y!{<-!#HF+9RO2S9ZQ9ZO3S9!#Mp'!$#l&!y^$Q9MO4S9\Q9\O3S9!#M2$6f4f3O2S9^Q16Q8sQ7@O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9h!#Ba'9!#}e%9KQ9h!s:'J!s:&OQ9g!s:'N!s:&QQ9f!s:'P!s:&SQ9e!s:'R!s:&UQ9d!s:'T!s:&WQ9c!s:'V!s:&YQ9b!s:'X!s:&[Q9a!s:'Z!s:&]Q9`!#BI%9\!s:&^Q9_f2f:!#:-E!$Ka/!$OdS6_Q6`!#yt19iO1Q1IQ6!'AK2JQ!sA%J!sA5K!sA&K!sA5L!sA%6j!#:{1!sW%M!sW5N!sW&e!#:v1!s<%c!#:q1!s<%d!#:l1!s<%k!#:g1!tA%S!tA/6Q1T!s6$Q1T!sF$!#:g$6mQ1U!s6&!#:bM!#:v7!#cr,Q6Y!$M]>!$YR02S9j!#cs6!sL$tQ9j!#9u0j!#9u7k!#cs/!sa$!#7g-l!#8{+6WQ23Q6X!#7_3B!#7_-BO!#c#0@O1Q9l!#c#/@!#c#39m!zY&@!zY+@!zY+@!zY+@!zY+@!#bm6!v2$!#bm/!vN0Q6VO4S9n!$'+19oO!$Lf6BO1Q9m!$Lf-9k!#Gu%!$XO$9p!z2$oO1S9qO!$Lf7B!#b]-!t6$!#su09nQ9m!#cx/!su%!#}9/!tW$!#}929s!$^r,4S9!#}9&9!#}9+9kQ9l!t-$f!|r$!&i-%!t0%vO2S9wQ9tQ9sQ9qQ9uQ9vQ!v:&!sJ$O<S9!#}4+!ss+!s[,pQ9u!sw$xO1Q9n!#Il%2!#JZ+!u/$p!#cw$9t!uD-1tQ9w!sK,!#cw+9x!#s[:9o!$W0LQ1yQ7aQ7bO2Q21!$+]%!s?+!$'X&7pQ7j!w}9C!w}+7l!wx27eQ7c!wx,7i!wp/CO1Q7i!wp3y!$4V,4S9!%&0&9!%&0+!$2;+fQ7hQ7mO2S9|Q9zQ9yQ7jQ9{Q7mQ7ef2Q7nO<S9}!#qK+!sa'!sV,pQ9{!w^$}O1Q7e!w^5!tu$!w^'z!u2-1tQ9|!sK,!w^-}!w^;7f!$Q:A9!&m]L9!&m]L9!&m]^ei2F3ATBpB212Fi2G3TB'!s3$Gi2H2!s?&Hi2I4hvalpB012Ii2J3hop!s3$J!$ix$i2K1p!$o3%K0!tr%28128i2L1y!sk$!%%$,xO1Q5tO3g01?=S:0!%3q'!sA'fnO4O6!#6:'fvO1Q5fO3Q:0!%G4'!s<'f0!sR%!%BW-v!%BW%g01@X!%Gm2!sE'f0O5O6!%H60!s_-B7!s_C!tl/!%TD&!tp5!s@%!tt'SfvO1f!se$P!s1$=O6Q1O!s1$AO6Q1N!s1$EO6Q1M!s1$IO6Q1L!s1$MO6Q1K!s1$QO6Q1J!s1$UO6Q1I!s1$YO6Q1=fxO1f]O6Q1<!s1$^O6Q1;!s1$bO6Q1:!s1$fO6Q19!s1$jO6Q15!s1$rO!%#3'@fyfwO2S:!#3X&:1!z~L:1!z~L!sQ&!z~K!'G00ei2M3Swk!zJ$Mi2N2St!s2$N!zV%!zQ$!}H%12!s/&i2O1H!sK$Oi2P3Sc!sX%P!sX=!sS'Q2Si!s2$Q!sRER2Su!s2$R!sRES2Sw!s2$S!sRET2Sd!s2$T!sREU2S!'49$U!sR+1!sR;V2Sn!s2$V!sREW2S!~i%W!sREX2Ss!s2$X!sREY2Sh!s2$Y!sREZ2X!xd%Zi2[2Xm!s2$[!v2E\2Xr!s2$\!sRE]2X!y2%]!sRE^2Xo!s2$^!sRE_2X!v^%_!sRE`3Xty!s3$`!sSEa2s'!s2$ai2b1!w>%bi2c2x!s=%!x|%0o").
Qed.

Lemma it_loop_rel : forall x x' codes s s', xrel x x' -> strel s s' ->
  match it_loop x codes s, it_loop x' codes s' with
  | inl a, inl b | inr a, inr b => strel a b
  | _, _ => False
  end.
Proof.
  intros x x' codes s s' HX HS. unfold it_loop.
  apply (iterZ_rel strel (fun u v : ItSt + ItSt => match u, v with inl a, inl b | inr a, inr b => strel a b | _, _ => False end)).
  - intros a b Hab. pose proof (it_step_rel x x' a b HX Hab) as K.
    destruct (it_step x a); destruct (it_step x' b); try contradiction; exact K.
  - intros a b Hab. exact Hab.
  - exact HS.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem inflate_table_aeq : forall ty lens lens' ofs codes tbl tbl' table bits work work',
  aeq lens lens' -> aeq tbl tbl' -> aeq work work' ->
  let '(r, t, n, b, w) := inflate_table ty lens ofs codes tbl table bits work in
  let '(r', t', n', b', w') := inflate_table ty lens' ofs codes tbl' table bits work' in
  r' = r /\ n' = n /\ b' = b /\ aeq t t' /\ aeq w w'.
Proof.
  intros ty lens lens' ofs codes tbl tbl' table bits work work' HL HT HW.
  unfold inflate_table.
  rewrite <- (it_count_aeq lens lens' ofs codes _ HL).
  set (count := it_count lens ofs codes _).
  destruct (it_find_max count =? 0).
  { cbv beta iota delta [fst snd]. csplit; try reflexivity; [do 2 apply aeq_set; exact HT | exact HW]. }
  destruct (it_left_check count) as [lft|]; [| csplit; try reflexivity; assumption].
  destruct ((0 <? lft) && _); [csplit; try reflexivity; assumption|].
  pose proof (it_sort_aeq lens lens' ofs codes (it_offs count (arr_make 16 0)) work work' HL HW) as [_ SW].
  destruct (it_sort lens ofs codes _) as [o1 w1]. destruct (it_sort lens' ofs codes _) as [o2 w2]. cbn [fst snd] in SW.
  destruct (it_not_enough ty _); [csplit; try reflexivity; assumption|].
  match goal with |- context [it_loop (mkItCtx ty lens ?o ?tb ?r ?m ?k) codes ?s] =>
    match goal with |- context [it_loop (mkItCtx ty lens' o tb r m k) codes ?s'] =>
      pose proof (it_loop_rel (mkItCtx ty lens o tb r m k) (mkItCtx ty lens' o tb r m k) codes s s') as K end end.
  lazymatch type of K with ?P -> ?Q -> _ =>
    assert (HX : P) by (unfold xrel; cbn [x_ty x_lens x_lens_ofs x_table x_root x_max x_mask]; csplit; try reflexivity; exact HL);
    assert (HS : Q) by (unfold strel; cbn [t_huff t_sym t_len t_next t_curr t_drop t_low t_used t_min t_count t_tbl t_work]; csplit; try reflexivity; assumption) end.
  specialize (K HX HS).
  destruct (it_loop _ codes _) as [a|a]; destruct (it_loop _ codes _) as [b|b]; try contradiction;
    destruct K as (Kh & Ks & Kl & Kn & Kc & Kd & Kw & Ku & Ki & Kct & Kt & Kwk).
  - rewrite Kh, Kn, Kl, Kd, Ku. destruct (negb (t_huff a =? 0)); csplit; try reflexivity; try assumption.
    apply aeq_set. exact Kt.
  - csplit; try reflexivity; assumption.
Qed.
