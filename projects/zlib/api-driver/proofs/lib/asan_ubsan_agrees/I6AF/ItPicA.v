(*                  , zlib 1.4. NEW (image-free). At 1.4 inflate_table's CODES arm stores 0 for base / extra, so
   the ASan walk of the main loop may not read them: it needs work[sym] < match = 20 on every trip of a CODES call.
   The fact is the model's (spec/zmodel/ItCov*: the loop invariant IS says work[sym] is the j-th sorted symbol, below
   codes <= 19). This text restates I6P/P_It3's PIc_mod over an arbitrary lens array, for I6AF/It6a_22's two
   body_tail calls: an invariant PIcA of the model's loop with its start, its step and the bound. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees ModelRel InftreesCoverage ItableModel ItCovIface ItCovMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovBits ItCovPre ItCovMath ItCovStep ItCovLoop ItCovMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ItPicA () := KReplay.lz_vm "##OHI47Corelib4Init5Logic2eq00!s@29Datatypes4bool00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel8Inftrees=it_not_enough!t-l;ItableM!t:$itm_used!t+}root!t+x7itm_max!t'x9itm_coun!u2~minK!ykA2I!tKk<InflateState8codetype00K!t/~ype01!{}ntCovPre7N_range!}a83and00C56Stdlib6ZArith6BinInt1Z2le!w9,7Numbers7BinNums1Z!t}w1N!szl9!sz$Main6HtyC19!uB@2!sD=8positive01!sKG!spH3!u]rLoop2CNK!#778x01I!us?!xq?t!txwIS!#3/|st0!#7F|work!t+}offsK!}_<!|}m6ZIface7arr_get!xl<3add!#6s<list01I4!sc&9micromega:ZM!s1';!sx%!t{$!#>T>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!utF5!t~I5!wn<8B!sq&C!z_@CZ!sT$Checker_sound!#6D9q!uQ>!#?h$1!t:A=!t:0C!{5<4find!#;Nu7used_eq!t%\4I6AF6ItPicA2PI4Hmx'!#3C<powC!vh76eq_!uWy4IS0'!tB88!tB%_r!t}<>pow_pos_nonneg!#Af74True!#;t=:pow!sf&!{IF3!#7vwlenC9!xNf4PIcA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition PIcA (ty : codetype) (lens : arr) (lo codes nx bits : Z) (st : ItSt) : Prop :=
  ty = CODES -> exists j, 0 <= j < N lens lo codes /\
    IS ty lens lo codes (itm_root bits (itm_max (itm_count lens lo codes))
                                  (itm_min (itm_count lens lo codes) (itm_max (itm_count lens lo codes)))) nx j st.

Section PI.
Variables (ty : codetype) (lens : arr) (lo codes nx bits : Z) (tbl0 wk0 : arr).
Hypothesis Hc : 0 <= codes <= 288.
Hypothesis Hl : forall s, 0 <= s < codes -> 0 <= arr_get lens (lo + s) <= 15.
Hypothesis HtyC' : ty = CODES -> codes <= 19 /\ bits = 7 /\ forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7.
Hypothesis Hb : 1 <= bits <= 15.
Hypothesis Hwl : arr_len wk0 = 288.
Local Notation CNT := (itm_count lens lo codes).
Local Notation MX := (itm_max CNT).
Local Notation MN := (itm_min CNT MX).
Local Notation ROOT := (itm_root bits MX MN).
Hypothesis Hmx : 1 <= MX.
Hypothesis Hrj : itm_reject ty MX (it_left_check CNT) = false.

Lemma Hmx' : max lens lo codes <> 0.
Proof using All. intro H. change (MX = 0) in H. lia. Qed.

Lemma pica_complete : ty = CODES -> kraft lens lo codes 15 = 2 ^ 15.
Proof using All.
  intros Ety. pose proof (left_eq lens lo codes Hc Hl) as LE.
  change (it_left_check CNT) with (it_left_check (count lens lo codes)) in Hrj.
  rewrite LE in Hrj.
  revert Hrj. generalize MX as mm. generalize (kraft lens lo codes 15) as kk.
  intros kk mm Hrj. unfold itm_reject in Hrj.
  destruct (Z.ltb_spec (2 ^ 15) kk); [discriminate|].
  rewrite Ety in Hrj. cbn [codetype_eqb orb andb] in Hrj.
  destruct (Z.ltb_spec 0 (2 ^ 15 - kk)); [discriminate | lia].
Qed.

Lemma pica_init : it_not_enough ty (itm_used ROOT) = false ->
  PIcA ty lens lo codes nx bits (itm_st0 MN nx ROOT CNT tbl0 (itm_work lens lo codes (itm_offs CNT) wk0)).
Proof using All.
  ltac2:(KReplay.run1z (kr_t_ItPicA ()) [] "##Bap%1p'2g0000S10g000JS11g000jS12p,2tyg002Jg003hp,4bitsg005Fg006cp,4lensp,2lop,5codesO3S13O1S14g008BQ13Q14O2S15O3S16O1S17O2g009_S18O3Q!tE$:?!t:';`O3g00=A!t'7p,2Hcp,2HlO5g00>[S19g00?6S1:g00?RS1;g00@0!th;<O2Q1:Q1<!s;+2!t[$AD!tN$!tB9!ul$p,5HtyC'f1O7Q1:!sD'g00B^S1=g00C<S1>Q1>g00CaS1?Q1?g00DFS1@O1O1O1S1A!s/$2S1Bg00Dk!uYAp,3HmxO6!u#$=Q1@O1Q1<!t}$FAg00F[S1CQ1CQ19!s%$:Q1;f0O2S1Dg00G9S1Ef0!sX$!sZ$GUS1F!u\<Q16p,2nxf0g00HkQ15!s5$Q16Q13p,4tbl0g00JH!sc7g00KfQ13O1p,3wk0O5O6S1GO8O2i201jpB0120Q!wb$MD!t{+Q1;O2S1HQ1E!s4$!tx$Q!tsF!sT$GO8!wZ+3O1!s|$B!s+$0Q1C!w|&!vW$>!s%$!wK+IO3!vT'DQ1Ef0!xz/Q!y_$M_!si%lensg00O7!tU$f1O2O3Q1IO2pB1000i211spB1121O2O2S1JQ1Cg00OTS1Kg00P4S1LO1g00P`S1MQ!s3&Q@Q1Cf!xv$Ng00Q^S1OQ1C!sB$R<S1Pg00R`S1Q!s;'SKS1Rg00SjS1SQ1Sg00TJS1Tg00TjS1UQ!sQ&Q1RQ!sG$Q!sB$UNS1V!t`%V9S1W!ul$!y_%!y$$V\S1Xg00W!y\%@O2S1YO4g00WfS1ZO7g00XFS1[Q1S!tV$XhS1\!t;7Q!tR9Q!tM$Q!tH&!x[$]Q1XQ1]O4Q1ZO7!s^B]g00YLQ1Y!sU&O7O8g00Z3!s[,TO2S1^g00ZUf0f2g00[GQ11g00[aS1_O2!x}$1g00\Af0f!xP$_O3dg00\m!te%f1O3O4S1`i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{D$5!sr$!}_+f0O2!yx$!{C&!yQ$!yL&!yG$5!}Q$f2O2i267__arith!s~$6i27!{=%!s5$7g00]L!#4G?!#37+2Hbg00^gS1aO8!{o%Q17g00`4!th$?!{m&S1bQ16O2S1cO3g00`Q!sP%!s+$0Q11Q!#8K%!u>%8O3i281z!u`$8f5Q1cf0O6!sQ1Q1c!sR&g00`m!#6N>tbl0!~#$!u9+3wk0!u?5bE!zq'?!s%1!#6F$!s$&S1d!wC%!t0'f0O2!ty%g00bcQ!uc&!#3m&b!#8R%;!s<0c!we-000!sH'bO2S1eg00cKS1fg00cg!sv%f1O3pB0!~d$92Ha!t?$9Q1eQ1f!sc'!sz/129!#4]'7O1Q1Jp-!wf%K!~v$Q!~~&Q1NQ!~m&Q1P!|+9\!~O:dK!s?7f3O6!|wBY!}L$!}]%dO2!|}&S1gO7Q!~]&Q1gO8Q1^Q1`!|-%!{z%!{q%!{i%i2:4__p!{w%:!uU'9f1Q1:f0!t$%2Q1:f1!s2$!{t/!s+$!sK$:Q1;!#77+!#;\/O!t<%6!{~%i2;7__sat20!s7$;i2<!s7&1!s7$<g00doQ1C!#:3%2p,3HwlO6Q1af0O>i2=3Hne!sR$=i2>2HU!s2$>O4O4i2?2N!sn%?i2@3C19!s3$@i2A2NR!s2$Ai2B3Ety!uf$Bg00fG!{\>!{U,Q1GO7e!s\$=o").
Qed.

Lemma pica_step : forall st st', PIcA ty lens lo codes nx bits st ->
  it_step (itm_ctx ty lens lo nx ROOT MX) st = ItCont st' ->
  PIcA ty lens lo codes nx bits st'.
Proof using All.
  intros st st' HP Hs Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty lens lo codes bits HtyC' Ety) as C19.
  change (it_step (itm_ctx ty lens lo nx (itm_root bits (max lens lo codes) (min lens lo codes)) (max lens lo codes)) st
          = ItCont st') in Hs.
  rewrite (ctx_eq ty lens lo codes nx bits Hc Hl Hb Hmx') in Hs.
  pose proof (trip ty lens lo codes Hc Hl Hmx (pica_complete Ety) ROOT (Hroot lens lo codes bits Hc Hl Hb Hmx') nx
                (fun _ => C19) j st Hj HIS) as TP.
  unfold trip_post in TP.
  match type of TP with context [it_step ?c st] => assert (Hs2 : it_step c st = ItCont st') by exact Hs; rewrite Hs2 in TP end.
  destruct TP as (HjN & _ & HIS' & _).
  exists (j + 1). split; [lia | exact HIS'].
Qed.

Lemma pica_w : forall st, PIcA ty lens lo codes nx bits st -> ty = CODES ->
  arr_get (t_work st) (t_sym st) < it_match ty.
Proof using All.
  intros st HP Ety. destruct (HP Ety) as (j & Hj & HIS).
  pose proof (HtyC19 ty lens lo codes bits HtyC' Ety) as C19.
  assert (E20 : it_match ty = 20) by (rewrite Ety; reflexivity).
  destruct HIS as (Hsym & _ & _ & _ & _ & Hw & _).
  rewrite Hsym, (Hw j Hj), E20. pose proof (LWr lens lo codes Hc j Hj). lia.
Qed.

(** the forms It6a_22 calls: max / min / root as the walk has them (find_max_rec .., a literal 1), up to equality *)
Lemma pica_init_eq : forall mx mn, mx = MX -> mn = MN ->
  it_not_enough ty (itm_used (itm_root bits mx mn)) = false ->
  PIcA ty lens lo codes nx bits
    (itm_st0 mn nx (itm_root bits mx mn) CNT tbl0 (itm_work lens lo codes (itm_offs CNT) wk0)).
Proof using All. intros mx mn -> ->. exact pica_init. Qed.

Lemma pica_step_eq : forall mx mn, mx = MX -> mn = MN -> forall st st', PIcA ty lens lo codes nx bits st ->
  it_step (itm_ctx ty lens lo nx (itm_root bits mx mn) mx) st = ItCont st' ->
  PIcA ty lens lo codes nx bits st'.
Proof using All. intros mx mn -> ->. exact pica_step. Qed.
End PI.
