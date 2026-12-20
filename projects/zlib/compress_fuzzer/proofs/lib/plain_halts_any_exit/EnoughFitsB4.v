(** * EnoughFitsB4 — B-cluster session 4: the gap law, no-open
    preservation on AJ2, and the hit-trip telescoping (g6-bound lane).

    The hit lemma consumes two WINDOW-DIGESTED premises (the zrev-wall
    supplier family, session 5): Hgeo (an open table's length has not
    passed its lookahead depth) and P2 (a table that fills does so at
    its depth).  The earlier P3 candidate ("touched-full takes no
    code") proved UNNECESSARY: the accounting telescopes even there —
    the DP opens a parallel table, over-accounting in the safe
    direction.

    f1: open_curr remains the sole it_subsz carrier. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Inftrees ItGTblGeom ItGTblCover ItGSubCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import EnoughDP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import EnoughFitsDesign EnoughFitsA12 EnoughFitsB1
  EnoughFitsB2 EnoughFitsB3.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_EnoughFitsB4 () := KReplay.lz_vm "##w'I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel8Inftrees5ItCtx!t-}4ItSt00C56Stdlib6ZArith6BinInt1Z2leK!uo?2!sD=8positive03!vZ,4Init5Logic2eq00C!uNz6s_dropC!tG73not!uK@1!v,<3add!u%{5s_len!v/~curr!uP=subC8!tJb<EnoughFitsB33AJ2!xg29Datatypes4bool00!t@p18step_hi!xL-!tE81!w'{7s_count!|]>t!uiwlen!|q83and00C!v+;3snd!t]d@!t],Design:chain_code!z+=pow!#3@F2!u2=fst!u2u;!u2,s!u3<6to_na!tLv8!tL%at!#6-8or!#6-~_used!#7O9x!}`r27aj_acc!|7=3min!|8q>!|8$noopen_st!#8h79False_indK!wH;2K!|w<1!sz88eq_ind_r!x%|x_lens!t,~work!#;<}sym!#5kvcn!xS96!wW%!z9<>pow_pos_nonneg!#9B<list01I4!sn&9micromega:ZM!s1';!t'%!uI$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!#3O:eq!t<8!sr-=!sr0C!xi<4find!yN@3!sD@2!yNF8!wIE3!sIE2!wlI3!wl<6option!so8!t:24!z^=prod!}@>3na!z}$!sE?2!wU6;ZifyClasses;rew_iff_rev!#;$=ax!snB5mkrel!#?n<of_na!#5;87iff_sym!sc34Znat5Nat2Z7inj_iff!tSEapp!sK68ZifyInst@!tV%_!#AM$_eq!tC>8inj_succ!uL<8max_spec!#6wA!xt7!#6w:!z9E5Psatz06!sOK2!y8A1!snK4!{2>3Pol01!#Q`?3!u{N1!~HF6!sJF5!}~I1!#IVF1!#Gkt=!#Gk$desce!#6}3!~f31!#FUp@!#J],_tail!t,q!uQ&at_step!|t9Z2Nat2id!~t,7!~#&9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!x3%!t8?NReflexive_partial_app!t9>!sa,:respectful!#ERq4Base4zarr!tN?@r!u1,rope!sS@I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!wKE<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%i!#7z<3eqb!#;O=u!|6q49!|6%gap!}6qD!~=/mem_mono!uN<:pow!#Jb%!#S]74True!#GP7!#@[15!sIE7!#8t=N02!tr<9pow_add_!#aO=divK!u6=!#dZ<=pow_le!vC$!t->7min_gl!y6=8le_min_!#A?<8min!#>q6!#Td+!tt=5!t%$!#Ht9x!s_>8eqb!tC$!#Dy;7!~+$c!#L|8!#=<:3!#<pE!#jn85False!#Nx7!#CV-7!#Es%!#C'=9i!#R[+!sr4!#@U75!sOK7!#Xr;transC5!{,+!z}&6IntDef!#ho%!sc77f_equa!y5=7mul_0!yV>!xr$r!#42pF!#32-rem!vo&!t3qC!#>O'!t0,!yVF7!#<?xset!t#w:zset_other".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  The gap law.
   ========================================================================== *)

Lemma chain_gap : forall cnt rt a n,
  rt + 1 <= a ->
  (forall l, a <= l < a + Z.of_nat n -> cnt l = 0) ->
  chain_at cnt rt (a + Z.of_nat n)
  = (fst (chain_at cnt rt a)
       + (if snd (chain_at cnt rt a) =? 0 then 0
          else 2 ^ (a + Z.of_nat n - rt) - 2 ^ (a - rt)),
     snd (chain_at cnt rt a) * 2 ^ Z.of_nat n).
Proof.
  intros cnt rt a n Ha Hz.
  induction n as [|n IH].
  - rewrite Z.add_0_r.
    destruct (chain_at cnt rt a) as [m r]. cbn [fst snd].
    rewrite Z.pow_0_r, Z.mul_1_r.
    destruct (Z.eqb_spec r 0) as [->|Hr].
    + change (0 =? 0) with true. cbv iota.
      f_equal. clear; lia.
    + replace (r =? 0) with false
        by (symmetry; apply Z.eqb_neq; exact Hr).
      cbv iota. f_equal. clear; lia.
  - replace (a + Z.of_nat (S n)) with ((a + Z.of_nat n) + 1)
      by (rewrite Nat2Z.inj_succ; clear; lia).
    rewrite chain_at_step by (clear -Ha; lia).
    cbv zeta.
    rewrite IH by (intros l Hl; apply Hz;
                   rewrite Nat2Z.inj_succ; clear -Hl; lia).
    cbn [fst snd].
    rewrite (Hz (a + Z.of_nat n))
      by (rewrite Nat2Z.inj_succ; clear; lia).
    change (Z.to_nat 0) with O. cbn [chain_codes].
    unfold chain_descend.
    destruct (chain_at cnt rt a) as [m r]. cbn [fst snd].
    assert (Hpn : 0 < 2 ^ Z.of_nat n)
      by (apply Z.pow_pos_nonneg; clear; lia).
    destruct (Z.eqb_spec r 0) as [->|Hr].
    + rewrite Z.mul_0_l.
      change (0 =? 0) with true. cbv iota.
      rewrite Z.mul_0_l.
      apply (f_equal2 (@pair Z Z)); clear; lia.
    + destruct (Z.eqb_spec (r * 2 ^ Z.of_nat n) 0) as [He|Hne].
      { exfalso. clear -He Hpn Hr. nia. }
      assert (Hsplit : 2 ^ (a + Z.of_nat n + 1 - rt)
                       = 2 ^ (a + Z.of_nat n - rt) * 2).
      { replace (a + Z.of_nat n + 1 - rt)
          with ((a + Z.of_nat n - rt) + 1) by (clear; lia).
        rewrite Z.pow_add_r by (clear -Ha; lia). clear; lia. }
      apply (f_equal2 (@pair Z Z)).
      * clear -Hsplit; lia.
      * rewrite Nat2Z.inj_succ.
        rewrite Z.pow_succ_r by (clear; lia). clear; lia.
Qed.

(** rem-nonnegativity of the replay (seed 0; every subsz >= 1). *)
Lemma chain_codes_rem_nonneg : forall k subsz mem rem,
  1 <= subsz -> 0 <= rem ->
  0 <= snd (chain_codes k subsz mem rem).
Proof.
  induction k as [|k IH]; intros subsz mem rem Hs Hr; cbn [chain_codes].
  - cbn [snd]. exact Hr.
  - destruct (chain_code subsz mem rem) as [m' r'] eqn:EC.
    apply IH; [exact Hs|].
    unfold chain_code in EC.
    destruct (Z.eqb_spec rem 0) as [->|Hne]; injection EC as _ <-.
    + clear -Hs; lia.
    + clear -Hr Hne; lia.
Qed.

Lemma chain_at_rem_nonneg : forall cnt rt l,
  rt + 1 <= l ->
  0 <= snd (chain_at cnt rt l).
Proof.
  intros cnt rt l Hl.
  replace l with ((rt + 1) + Z.of_nat (Z.to_nat (l - rt - 1)))
    by (rewrite Z2Nat.id by (clear -Hl; lia); clear; lia).
  induction (Z.to_nat (l - rt - 1)) as [|n IH].
  - rewrite Z.add_0_r. rewrite chain_at_seed by (clear; lia).
    cbn [snd]. clear; lia.
  - replace (rt + 1 + Z.of_nat (S n)) with ((rt + 1 + Z.of_nat n) + 1)
      by (rewrite Nat2Z.inj_succ; clear; lia).
    rewrite chain_at_step by (clear; lia).
    cbv zeta.
    set (SB0 := 2 ^ (rt + 1 + Z.of_nat n - rt)).
    assert (HSB0 : 1 <= SB0).
    { unfold SB0.
      assert (0 < 2 ^ (rt + 1 + Z.of_nat n - rt))
        by (apply Z.pow_pos_nonneg; clear; lia).
      clear -H; lia. }
    pose proof (chain_codes_rem_nonneg
                  (Z.to_nat (cnt (rt + 1 + Z.of_nat n))) SB0
                  (fst (chain_at cnt rt (rt + 1 + Z.of_nat n)))
                  (snd (chain_at cnt rt (rt + 1 + Z.of_nat n)))
                  HSB0 IH) as HK.
    destruct (chain_codes _ SB0 _ _) as [m1 r1].
    cbn [snd] in HK.
    unfold chain_descend. cbn [snd].
    clear -HK; lia.
Qed.

(* ==========================================================================
   2.  No-open (no-hit) preservation on AJ2, phase 2.
   ========================================================================== *)

Lemma aj_noopen_aj2 : forall cnt0 R0 c st,
  1 <= R0 ->
  s_drop st = R0 ->
  s_drop st <> 0 ->
  R0 + 1 <= s_len st ->
  1 <= s_curr st ->
  AJ2 cnt0 R0 st ->
  open_guard c st = false ->
  step_hit st = false ->
  s_count st (s_len st) <= cnt0 (s_len st) ->
  AJ2 cnt0 R0 (step_noopen_st c st).
Proof.
  intros cnt0 R0 c st HR0 Hdrop Hd0 Hlen Hcurr1 HAJ Hop Hhit Hk.
  destruct HAJ as [(Hd & _) | (_ & (paid & Hi1 & Hpw & Hp0))];
    [exfalso; exact (Hd0 Hd)|].
  right.
  split; [cbn [step_noopen_st s_drop]; exact Hd0|].
  unfold aj_acct in *. cbv zeta in *.
  cbn [step_noopen_st s_used s_len s_count s_curr s_drop] in *.
  unfold step_len. rewrite Hhit. cbv iota.
  unfold step_cnt. rewrite zset_same.
  set (SB := 2 ^ (s_len st - R0)) in *.
  assert (HSBp : 0 < SB)
    by (unfold SB; apply Z.pow_pos_nonneg; clear -HR0 Hlen; lia).
  set (B := chain_at cnt0 R0 (s_len st)) in *.
  replace (Z.to_nat (cnt0 (s_len st) - (s_count st (s_len st) - 1)))
    with (S (Z.to_nat (cnt0 (s_len st) - s_count st (s_len st))))
    by (clear -Hk; lia).
  rewrite chain_codes_tail.
  set (CK := chain_codes (Z.to_nat (cnt0 (s_len st) - s_count st (s_len st)))
               SB (fst B) (snd B)) in *.
  destruct Hpw as [Hp | Hp].
  - (* fresh: the DP opens on this code; the witness flips to SB *)
    subst paid.
    destruct (Hp0 eq_refl) as [Hrem Hwin].
    exists SB.
    unfold chain_code. rewrite Hrem.
    change (0 =? 0) with true. cbv iota. cbn [fst snd].
    split; [clear -Hi1; lia | split].
    + right.
      rewrite Z.min_l by (clear -Hwin; lia).
      unfold SB. rewrite Hdrop. reflexivity.
    + intros HSB0. exfalso. clear -HSB0 HSBp; lia.
  - (* touched: keep the witness *)
    exists paid.
    pose proof (chain_code_mem_mono SB (fst CK) (snd CK)
                  ltac:(clear -HSBp; lia)) as HM.
    destruct (chain_code SB (fst CK) (snd CK)) as [m2 r2].
    cbn [fst] in HM |- *.
    split; [clear -Hi1 HM; lia | split].
    + right; exact Hp.
    + intros Hpz. exfalso.
      rewrite Hp in Hpz.
      assert (Hmin0 : 0 <= Z.min (s_len st - s_drop st) (s_curr st))
        by (apply Z.min_glb; [clear -Hlen Hdrop; lia
                             | clear -Hcurr1; lia]).
      pose proof (Z.pow_pos_nonneg 2 _ ltac:(clear; lia) Hmin0) as Hg.
      clear -Hpz Hg; lia.
Qed.

(* ==========================================================================
   3.  The hit-trip telescoping on AJ2 (no open), with the two
       window-digested premises.
   ========================================================================== *)

Lemma aj_hit_aj2 : forall cnt0 R0 c st,
  1 <= R0 ->
  s_drop st = R0 ->
  s_drop st <> 0 ->
  R0 + 1 <= s_len st ->
  1 <= s_curr st ->
  (forall j, 0 <= cnt0 j) ->
  (* Hgeo (window family): an open table's length has not passed its
     lookahead depth *)
  s_len st - s_drop st <= s_curr st ->
  AJ2 cnt0 R0 st ->
  step_hit st = true ->
  s_count st (s_len st) = 1 ->
  s_count st (s_len st) <= cnt0 (s_len st) ->
  (* gap facts (gap_zeros supplier, digested) *)
  s_len st < step_len c st ->
  (forall l, s_len st < l < step_len c st -> cnt0 l = 0) ->
  (* P2 (window family): a table that fills does so at its depth *)
  (snd (chain_code (2 ^ (s_len st - R0))
          (fst (chain_codes
                  (Z.to_nat (cnt0 (s_len st) - s_count st (s_len st)))
                  (2 ^ (s_len st - R0))
                  (fst (chain_at cnt0 R0 (s_len st)))
                  (snd (chain_at cnt0 R0 (s_len st)))))
          (snd (chain_codes
                  (Z.to_nat (cnt0 (s_len st) - s_count st (s_len st)))
                  (2 ^ (s_len st - R0))
                  (fst (chain_at cnt0 R0 (s_len st)))
                  (snd (chain_at cnt0 R0 (s_len st)))))) = 0 ->
   s_curr st <= s_len st - s_drop st) ->
  AJ2 cnt0 R0 (step_noopen_st c st).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_EnoughFitsB4 ()) [] "#,r\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10Q10i201xpB1120Q10g000Ng001ng003MS11g003iS12g004GS13O1f2O!s4$lS14!sY%5FS15f1O1f3O3g006eS16Q!sD$Q15f2O1g007>S17O3O1Q!s{$7\S18f5Q12Q13O1O2S19g0089S1:f!s7$Q11!sD'g009WS1;f4!s?%0!sB$7f9f0O1O2i211j!u:$!t'&;6S1<Q1:f6O1Q15f6!s]%;!s/%g00;SS1=f:f9f7O3Q14g00<eS1>g00=ES1?f8!tC$>\S1@!sG$!u_%?<S1Af9Q1:f9!sy%!u4&3!t_$Af:Q1:f:O1O2f=!s1'!t@%@\S1BQ1:f;!t$$A8S1Cf<f;O2!uG$g00BOS1DQ!sK%=O1f0O2Q1Bf0Q1Cf>f=O2!sQ%4Q10fAf1O1Q17O3pB1000i221l!ux$2!t{+BjS1E!vJ$0g00CGS1Fg00DdS1GQ!x>$EAS1H!u6%1S1IQ!vQ%=O1f?O2O2S1Jg00EfS1K!sl+FCS1Lg00GaS1MQ1<f@!sY&O!uu$=!s4'2O2O1Q1JQ!sb-HAS1Nf@f?!sK'3S1OO3Q!ts'Q1OO3O4S1P!s;0PO3O3O3!uc$!w+$;f>O1!t{&!s0$5f>!tA%!v&%g00I\S1QQ1D!zB,>!vM&S1R!v?+J6S1S!s@%GQ1If@O2O3O2!s^$6Q1R!wo$KUS1T!tZ'D!tO$Sf?!tO&8!uV/KoS1UfBfAf?!u#%GQ1IQ1;f?!tl%f0!x/%DQ1Q!x5&0!tb&V!s6,GQ1Ig00MES1W!u[&!t<$5!sm%!sv-!tz%V!u]-!vR+UfCfBf@O3S1X!vY/!su$@!su%@!}'%YQ1;!s2%!v^'O2O2i234paidpB0123!u-%=fBfAg00MbS1Zf@!y;$3f6!w,0?!w,+[!s;'!vL&!w$$A!w$-!sY'@!sY+\!sY,@!sY+BO2O3Q1=fDfCQ1ZfB!sk%S1]f0!sk,B!sk+^!sk,C!sk+EO2O3g00O?S1_Q1=fGfFQ1ZfEfD!u;$!|]$O2i242_H!uj$4i252H!uv%5f!}C$n20010!s#$12!s-%0i261!sW%6f0O1!yQ'[O1Q!yL5@!yL4Q!we%!y?'@!y?7!y22Q1WQ!w{0!xu@DfCfAO3S1`!xu4A!xu%A!xu%aQ1;!s2%!xu/!xm/!uP%\!uP8A!uP6`!uP/A!uPK!tV/!uP@EfDfB!~w1!uM$!xx$!y#$!|;%B!uJ;Q!yX%6Q1^!uJ8D!uJ6UfGfFfD!~=1D!uRK!tn$!s}$5!s[%!sd-!ub@HfGfEO3S1b!ue4E!su%E!x4%cQ1;!s2%!uh9!u[4E!u[6b!uS/E!uSK!tI/!uC@IfHfF!x#6F!u@%F!v7'F!u=9Q1=fHfGQ1ZfF!~6%f!uI1G!w~8JfIfG!w~1G!w~P!s}$5!s[%!sd-!ua@KfJfHO3S1d!ud4H!su%H!w~%eQ1;!s2%!ug/!uJ,H!uJ6d!uB/!sb&f1O!#9Y2!#5n&f!s6,!uO+!tE/!u?%f!u?9LfKfI!wz6I!u<%I!v3'I!u91Q1=fLfKQ1ZfJfI!wr'!uH$J!wl8MfLfJ!wl1J!uP&3!uP44!uP&g!s6,!wy1K!tl%K!tl'K!u`/g!u`9OfNfL!u`6L!sr%L!wv%hQ1;!s2%!uc/!tj-5!tj&i!s6,!tj+!sc/!tZ%i!tZ9PfOfM!tZ6M!tZ%M!uN'M!tW/Q1=fPfOQ1ZfNfM!w:'!tf'7!sq&!s3'!vO1N!t#%N!t#'N!ts/!sY$8!sf&!t}7SfRfP!t}6P!s|%P!s|'P!t}/g00O^S1j!sy-5Q1ZfQfPO2S1kO!z~'l!sE'SQ!s<%GQ1IfRO!#C9/lO1S1m!#5>4Q1ZfRfQO2S1nO1S1o!z:6TfSQ1n!z;0Q!sT%pO2S1q!#30J!s[&r!u?$n!uk%p!ve'S1s!#34;UfTQ1ZfSfRO2S1t!vh5Q1tO1S1u!t$$t!vm&!s0&S1v!#8A6S1wO2g00P8S1xQ1mQ1wfMQ1meg00PSS1yQ1>Q1@!s+$!#8k3R!}Z6LQ!#In$U!sY$0f1g00Q1S1zfSg00RPS1{fSQ18g00SoS1|!sk%!#OJ&O2O2S1}Q1:fRO1n!#B,&2!#QE$~O1g00UMS20fRQ1~O!#Jd%!v}%<Q1~fT!wH%!t]+N!vT%~O3S21O!#JU,21O3O4!#3O-RO!#8=L~Q15!sW%!s`-!#89=!v4'V!v4&2Q1zfTQ1{fT!v]$|fS!u}422Q1:fS!u}423O1Q20fSQ!#BX$!ux/23fU!ux4VfUQ23O3S24!ux04!ux'!yZ,23Q15fS!uO'SO!#9h1!yM'i271b!s3$7g00VdS25!uP$?!~'%>!y='B!x8&!#Qb,!w|$!vt&V!#Q\1!#QW$!s~%fCQ1@fGO6!sr0Q!sr0zfRQ1{fR!vb&Q!vb56!t<-U!t<8Q!u1+Q!u1&!u''!wr&0Q!zO:!v,&7fEQ1@fHO6!tr,Q26O2!s^$0Q1y!s+$AfS!u0%0!|X6U!|X>Xf2O1f1!xW0f2fW!uW%7!xY0XfWf2O3S28O3S29!x[-!s7$:!{X1U!{XLf2Q15!sV%S2;!sb-!{ZFYf!#[Z%!u6/3fX!zf4YfXf!ze$<!ze0<!ze4f!zd$V!zd'V!zd=81z!s3$8!#3',!|b$!|5'0g00W@S2=!sD,TO1fVO2g00WhS2>g00XHS2?O1g00Y4S2@Q!s3'TS2AQ10!s3$Z2S2B!s3+PS2Cg00[4S2D!s;'[_S2Eg00\>S2FQ2Fg00\^S2Gg00]>S2H!t[%]iS2I!uq$7O2S2Jg00^LS2KQ!s<&IO2S2LO4g00_3S2MO7g00_SQ!t6&Q2GO2S2Ng00`5S2Of0f2g00`gS2P!#7q$O2S2!#>+$>g00aAf0f!v$$@O3dg00am!tK%f1O3S2RO4S2Si294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!{m$7!ty&Tf0i2<7__arith!sG$<S2U!xK'>!vk$Q!vs,bLS2V!v%%bjS2WQ1!tn$S2Xf1Q!w5&O4S2YQ!w5,cHS2Z!ux,EQ!v~$Q2GQ2C!s=9!w3&clS2[!s1%dOS2\!td$!#^0%2S2]!w;'!#ba'2^O3S2_g00e2S2`Q!sY&3O2S2aO4Q2MO7S2bg00eYS2cQ2FO1!tS@Q2JQ2`g00f;S2d!s7$aQ2]O3S2e!sv+fO8Q2NQ2S!wG%!w;%!w2%i2=4__x1!{L$=i2>4__x!{g%>S2g!|k'1Q18f!#5s,S2hf0O2S2i!sB$7Q1<f!}Z$S2j!|X'pB112=!s+$>S2kf0fWQ1:fUO1fQO3!x8%O4!x[%!ss%leQ2l!#45%!sQ&O3g00f^S2!ym%!sM$n!~w'Q1:!}s$1Q1AfV!s4'2O!#g6$g>S2oQ1Lf0f3!#3-'!zU%p!~}+!s6%qO4Q2n!#6h&!u[%!s1$4Q2oQ1Mf\Q1:fYO1O1S2r!t+%]S2s!tW%Q2rf0O2O1O1O3!#35$g00h<!se,[Q1:fX!se%tO1S2uQ!sc,t!vu/vO1S2wO1S2xO!#g=+hgS2yQ17Q2tO2S2zQ18Q!s7&vO2S2{!si/|!vR$iDS2}!tM$!u=&!u+$iiS2~!s}%O1Q2oQ2og00jI!#6{%2~f1O1Q2~f0!#hB$4Q2of1f0!sy$jf!#]>$O3i2?1y!u`$?!s+$0S30Q2uQ2zg00kIS3!v\$!tK&0!u_$0f0!sQ%Q2~!sC$y!xe&!sg'2g00knS33Q2t!s%$P!sM$tO2O<Q2xQ2|Q3!u%&!s}&2sQ2~!su&18f!|v/34!s}%g00l[Q2wQ2{Q!tcC32Q33Q2v!s%$!tK%vO2O<O<O<g00m?S35!w9'Q!#f|%B!s7,!v_%{Q2v!#JO'1Q2vQ17!sD/17O!#Pw$!x,%!yS$!#?Z-Q10Q!t5$f]Q1:fZ!yJ$36!t@2!s7%4!vf+!s7$S3!s-$!tK,36!tK/37!tK2f^Q1:f[!t0%8!#?@%!s%,g00maS39Q2?g00nAS3:g00nmS3;!sD%oVS3<!wN'!s%0g010?S3=!t%%>O1S3?O1S3@O1S3!#aF$3BQ!sn$Q!si%3>O2S3Cg010^S3D!t/$11G!s-&h!xE+EQ!tA+!t,$2S3FO3S3GO3O3g012FS3HO2S3IQ!u0$Q!s/,:!t?'D!s+$!sp'3AO2S3JO3S3K!ta1?O2S3L!s4'=O2S3MO3O3S3NQ3HO2!t#4J!t04LO3S3OQ3MO3S3PO3!s^B!t8%@O2S3QQ3!#RI$!sX8BQ3N!sB'!#;I%O3!s$,!#;U&Q2V!vK$!s+%WQ10f4O2S3Rf2!#;Q+f1!sA&3O2S3SO4S3T!#;b&Q!#;]8g0132S3U!sB;VS3V!#<=SQ2JQ2KQ!#<3+!#s@'3WO2S3X!#:m%!skBag014:S3YQ!sX+O7Q!t^W3XQ2`Q2J!tFJQ3Y!sS,S3Z!tF$!#=Y'!#?E8!va9Q!v\^d!u0'^O3S3[!u2I]Q3YQ!sS+!vM[[!vMO]!vM0!vJG!svA\!#31$4aS3\!#34']Q2`!xu,!t/`3!u#%^!sr4!y'F_!u\'8!s$%!#Bj:!#Bb$!#BZ$i2@4__x!#?5$@i2A4__x!#:s$AQ!#7O/!#8e+f!#_,+0f3!#8W+f3!#8V%V!#9X$!#9?,1<f4!#;}-^!sh+2Q3^!#9B-^!#9B,f2!#^r$3_!sw%1f4f5!sC+5!$$C-!s8$4Q19!#S;,!s+5!#DV'!s+$@!s+$Af0f`Q1:f]!#Ch&]!s4'2f3f1f2f4fRfSO8!#Dy$i2B2z2!s2$Bi2C2H!s2%Ci2D2z1!s2$Di2E2H!s2%EO4Q1AfX!#Bx&2fNO6!#C8%2uQ2sf1O1O3S3`eQ3`Q1Ff5Q2pQ2qO3!#DY%2n!#O{/ZO1f\O2O2S3a!xk$!#F0%!sN$LQ1MQ38O1f0!#Qi/^!uK%[!t9%b!#Qn-3bO3O4g015FS3cf2!#Be$i2F2m1i2G2r1n2001!#xx$12012F12Gi2H5subsz!u[$HS3d!tN$4Q2nf0Q3cf7!u<'S3eO3i2I1p!yl$I!uI$oQ2sf3O1Q2o!s[%!u=2f0f!#V/+f5!t~-f5O3O4Q3cf9!tx%S3f!to7Q!tE%J1n!tE$J!vh'Ff6!#Wb-f3!s6-f4O3S3g!t:,!s6$hO4S3i!vQ0i!#=6$j!uj+!u5/f0Q!ta>!u{'!tV/f2O3S3k!tF,!s6$lO3S3m!t'/f!v<%!#Wf/!uy%n!|7&oQ11Q1;f^!#ZF%:!s0%5f^!#Vz-!u&62Q3cf<!vp%!u29cf:Q3kQ3lO3O3i2K2P2!|N$Ki2L2CC!xv$L!#tq%0g016fS3p!tr&1f0!#Lh$!to+a!to+!s0$5fa!to02P!sT$cf=!ws,!st+3f2O4S3q!wY0qO3O3!#I\%K!t[%i2M2r!s8%Mi2N2m!s2%N!$%<,12I!u\$1128128fMO!}l%I!zT63mQ3cf8!z4'r!vE;!xF-!sO$sQ3nO3S3tO3e!s}7jQ!sr;!sX%L!|:&f6Q3gQ3h!}c$7F!zx$!s7&O6!~V$6O1S3uf1!#3g%!|c3Q3u!{c0Nf]!#Q#$Z!~u%vO3S3w!vr-!s7$xO4!toB!t99Q3aQ3wQ!sf%c!#4q/\O1f^O2O2!z-?!t&-3d!s5'!u%&8!u+&!#L@,3S3yg018e!uK-!t`'!#Z[0Q!#Z2+!#>BX[!s+$a!#A2%zQ2`Q2]!#Bo'{!#=J'3{!#<rHS3|!wY'1Q34f1O2S3}Q11Q2hf2!#X573~f0!#7w%f]fW!#X5+!xi+3y!vR$!#Vj&<f8!vU&[!vU/S40O2S4!#W'&10!sK$8!wk&!sN/2f0O2f9!#Vw&!#Qp%1zf\Q1{!wZ&|!t'1O2O2S4!#vr-43O3S44eS45Q44!weF!wNE3z!#Ec%2]Q3z!#L9$Y!wV,!wFG!wC'!uv'34Q1<f1Q34!zb%O3!wB/f0!$@k$]O1O2!#>Q&O6heq_L!#3C$OQ2~Q1MQ41O1O1S46g01:AS47Q41Q!upK!zWW]Q2KQ!#`n+48Q!#`iLQ!#`d+_O3S49!#D{'!{%H4:!vd'B!#6]$S4;!#`A,Q18f2!ye/<O!{?94=!{?%]O1f:f;!{?'!vv%O2O!$Gt'8Q40Q46O2f8!#D-&!s;$2!wC&1<f9Q4!z@$>O1S4?O1S4@O2S4Af9O3g01:_!#<<%2nO1S4Bg01;Y!s3$Q1Nf`f_f:O3S4C!s4&!|$,]!|$1D!t@,:Q4DO2S4E!xg%FO2S4G!t;$<IS4H!xe'ni2P3len!uj$PS4!#^U%O1g01=DS4J!sL%!s<'Q4BO4S4K!tW$O1Q4Hg01=kS4LQ10Q4I!ve%S4MQ14Q4LO1Q!sh%!s~,Q4KO4S4NQ1Ng01?DQ4LQ4M!s^'OQ4J!s8%!sg,NO4S4Pg01@1Q4OQ!s1%gS4Q!sO&4NQ4Q!t3&4K!s2&2nQ!ve$A^!ve$O4!s$$3Q1NO4f`g01BMS4RQ4Lf`O2O8f_Q4RQ10f_O2f:Q4Gg01C9Q!}A'!v,$Cd!u7&Gf:f0O6O;!#>F'!#t40!wj%4DO3S4SO3S4T!#um$g01DSS4U!#:u+!sE%V!#nw$4W!#^]%!#rP':f_O2S4XO2S4Y!#:U+4Df_!#5#$ZO2!#v^2S4[g01E0S4\Q4V!s[&4FO2O2O4S4]Q4]Q4R!v>$]O2O9i2Q5lemma!|L$Qf0!#Et%!uQ;_f^Q42O3S4^O3!#zU%!uI0^O3S4_!#MQ%!uF0Q4A!#<Z$!s8-2!s8%!u>5Q4\Q4_!u6'@!u6%Q!#IO,4]!#F@+y!tH$!#6<$4!u43!wE'Q!w#4!sD$Df0O2!vo%Q!vo7Q!vg-!#3T$`O2S4aO4!t4,4[Q4aO4!#:04]Q1{f]!#:0%\!#:04b!#:0'9Q4bO3S4ceS4dQ4c!t$&!#:0[!#T6$!#>^$_Q49O3!#9}Yf!vc$2hQ1<f0Q2h!u1$!#9}1!#IT%f;!#9}&!#9s%!uQ'!#5d$4>O2O3Q25Q10f:!ws9!z%/af`!#5=%^!#5=0eO3S4fO3S4g!z@7!s@$h!|c&i!|c30!~P$!zB/ef!x@$jO2S4k!xo:h!sg,;Q4eO2S4l!x1%m!xw/18Q!tb,!tI4;!tI&!t49m!yW1!v7/4[!zD/Q4E!{u%O2!{$%!s7$f0O6!w=$6Q4@Q47Q4>Q!y`%4:Q!#:j&!wk$f<!#:j6!~9&AO3g01EM!~G&Q4?Q!zHE!#`y9{!#>3H!#F6%_!#=}0Of0f2Q2QQ2RO4!zmH!#F#&Q4<!#=g6!#=d+_fY!ux'!sa$DQ11!~g&!$/L$4GO2O2f=f1!zl%!#A|&l!#Z6$!$,\'!z[$_!z[1n!#~Z$Bf!wc%n!$+Y$!#Ou%8f0Q4l!wd$l!#3++_Q1{!#=l%|!{R1!yy%o!#3+';Q4oO3S4peQ4p!xG/`O1f=f>!xG7!uT%ef1!te%!u,$4eQ!z~%O2!tU,`Q1{!}%&|!uL1!tU%q!tU+<Q4qO3S4reQ4r!{a'!y96!#kL$Xf1Q3SO4S4s!yIDV!y`<!#EEE!#HT03!#HT&!#fc+!#L}'!#h<Va!t2$]!#fkJ2KQ3]!#fk+!#F:G!s+$@!vo,1D!{;$!w{&!#J'$2!#J'%O!$3G&B!$#m$!z1$!$Ha$!#bC:f0f>f4Q!#X8$f2!|e&!yC&i2R2Hl!s2$R!zl&R!s+$2O6O6!#8#%!#O9&!#`V$f8O3!#7d;^f]Q40O3S4t!#>g8tO3S4u!#>g6f8f]O!#7J00!s8%!#7D9u!#5o&6!sK$4O3!#G+%_f9O1Q1Af\f9!sA$1Q2og01Fef0Q4Y!u#,4CO3S4v!tm-!s7$wg01HHS4x!t+$X!{H5!#sY$!#=&I!#LK$L!#<wA!#Kr&IO2S4yf0!wk%O3O5!~#$v!#aj/!u<$4vQ4wO4!#i2$!#7SC!#VOEeQ2^!#Qt%!|Y%z!$0/$4z!#R&]1<f0f1O2S4!$'B,Q1<!#Vf%!#R93a!#6[%!#?:&!sp/!#:j&`O!#O1,Q4j!#?E&!sL,_O1faO2S4|!#7K-}!th,4`Q4\!y}$!#DD'!#6M$b!#5N&~!#=,'!#E?%\!z,'|!zb,!t&+5!$?X&!#As%!se-!$;9%!sQ,1Q2T!x]'!s<,2!#nh%50!~%-000S53Q4yg01HlS54Q!zS%!s^&!#Uq$0000i2S2H!#ID$SS55Q4yQ54!t3&!sx0!sF$6Q!$<v-aO1fc!#8c$!tf+!s?$bO1fd!}I%!#pS$!vJ-cO1fe!vJ%!t|/!tG&!tt&!sP$dO1ffO2S57!t},!tw%!tt0!t'%57O2S58!u#1!{B8WQ1!yo%59!{LHg01IHS5:!ss$ag01Ik!s1$Lg01JN!wM%3S5;!{h%!sN&LQ2a!#GjI!yr-\f0!w;$!yy%!$2h$!{M%f0Q58!#fa%<i2T6__sat!s6%Ti2U!s6%!{a%Ui2V!s6%!#=u$Vi2W!s6%!#7h$W!zN'}O2g01JlS5<!z^%!y5'Q2gQ2kf0fb!{D'\!#A8'!#5&f^!#5&B52!#4w&S5=O5O6Q1<Q4nfa!#F7/!vT&k!vM&:O2O3S5>eQ5>Q1jQ11f;g01KO!#8x+<fa!zU%!#@9+S5?Q54g01KlO3Q1QQ!s6$O2!~x'!zy+8!v&&!sc,fbO2S5@!}w&1!$H_+<f>!|#%!#CN&g01LHS5A!zh$@Q1<f=!sc%B!#B-+aQ1{fa!#B-%`!#B-35C!#B-'=Q5CO3S5DeS5EQ5DQ2U!v0$OQ!s5%1!#B@:!#B0D!#@bE!#@5'!#H}H4z!#`2+3]Q2]!#B@+!#@sXB!$G6&!$Rn$h!s3%<f3f!vE$F!#@_??fd!#4O&@!#@_0O5!y]&<O2S5G!#nJ$1Q5G!#3g&BO!#?J,W!xS$!#r]'!#rw%!sH%0g01LoQ1<f?Q15fb!#7M$HQ1;fbO1Q17!xb,cQ1{fc!xb&b!xb5I!xb+?Q5IO3S5JeQ5J!v+-0!$4i3L!s/'C!s/'FQ!$6V%5KO3S5L!$5,1!y5+!$4EC!#NWAX!#fD/!$-,`[!yF'^O3!$,{l!$1?%!{$5f!$,OL!zO%!s+$!$,?1Bf3!#O{$1Q18f3!#3/,4!x6+3f4!$S'%7!zs%4O2S5M!#;S0!{#;!s+$A!#O%$dO1ffQ15!s/$AfBf`fbO7!{8/Q!~`6!#;:-!v^W^!~'$!#ko'5N!#koO!s^,O!w2C!vo$!{v+!vu+7!#=P$P!v@/f0Q1;fc!#wA$!uw%!#F{$17Q1WQ!}0+!#@8$=!}v,@Q15fc!}v'!s/%2Uf0!$MJ'!t:$QeQ5QQ!#7b$!s^%A!w=&!s^%!s/&<fA!#@<$RQ2U!#D%$ff!u<'!s]$B!u<%;fe!sX'Bfg!#8r/MPQ5R!sz-!s`$!s8/5R!#T0-fQ1{ff!#3D%e!#3D4S!z4+BQ5SO3S5TeQ5Tg01N2S5UQ1<fCfhO2S5VQ1;ff!tC%!$4k&!s;0!#Gr$W!s;/S5WQ5V!$4p,!s?%Q5V!sW+5W!sT'!$rZ%!u~$DfiO2S5XQ1;fg!t,%!|T-!#:Ru`!#vg,]O3S5Y!zF+Z!z~+5Z!#:-Y1f0Q2jO2S5[Q11f1Q1<!#S`$S5\!#:&?kfFf1f4!#9}/B!s+$!$,j$O!s+$6!~B'bO6!{=$f!#9{&5R!xU%]eQ5]!$s#+N!$/x$5^!s6,!#:R+Q1:!y@%5!zD'!zM&O2!#A4$!sZ%O!sj&_!s6'fBO3O2fFQ5_g01NT!s>&P!sN&`!s6'fCO3S5a!$6G$X2H!$5Q$X!%0$$!t%'!t]1f!t]%!z#&!ys&!t]%jQ5`Q5a!#~I&!s^1g!s^%!yX$S5b!yd+S5cO!#Mi-fD!#Mh%!$#9&5b!sD+Q4`!sE+!#Nn%fi!sD,!#K~-h!#44$O2!s<4j!t}%!sk&!}T&!sJ-gO1fi!}J%!u#&fe!#x]+!x9%bO2fCO3eQ5cg01NnQ!uG+Q!|$|eQ2`!#;R+S5d!{r,d!{r[Q4{!#B{&2jf3!{f?Q1;fh!x2%!s,$!vk%a!{u'O3O6fPf0O6!vy&!y[$!%7$,2!s-$11000Q1QQ!{V,fAO3O2g01OM!tf'!$l4&!vn$!$l42f:!wL'XO!$if0jfifDO3S5e!$6p-5eO3O4S5fO!$kp,!z9$!$kp;f5!$kM>f;!#JW+E!ye%!tU0kfjfEO3S5g!tU0g!$k=4E!vl&!|X%!s/$!wI'!#9_'3f4Q1x!v/&f!v/89!v/'V!tX2ifh!~@%h!tX0h!$wP2!}z&f4!v+/!%'l'f4O3S5iO2S5j!%'M8!vz%!uN,D!~H-k!w5-S5l!#X;&m!xa%gS5n!$>a+>O3S5oQ17!sC$PIS5p!t9&!s<%3Q4U!s1&2O2!#bO-f?O!$IK&>Q!s\+!sD+@!tn/Sfj!ve8=!xE,Gfl!xE4mflfGO3S5!$=f/5q!vk3j!vk&8!s+$1!tY3A!tY&S5r!#6#&7!s+$!#eQ$>Q2nQ4Uf!$nn%5s!#eY7!xD%tfGO2!t}$!#?1,4S5u!sZ,5tQ1<!$a@/5vO4!#e=0Q5u!#tI:!tA/BO3S5wfF!tA%F!tA1xO2!u801@Q5x!tU-w!w6$!#^G,!tS5xO3e!vE,!t<$yf0!$8v&f@!sH$S5zeQ5z!s}&!$4FUb!#G$I!#G`$!$mI'5!$;iI!tg'i!#G4,Q!$lq8f0fnQ1:flO1fh!#t`+!s],!#:,$kO1fm!zK%!ujD!#f{E^!#B;&!#g+$S5|!#g1%e!#f{^!u$,!#f}-O2Q4{!#fx3oQ1:fmO!#fx6!uo-<!v9'nO2S5}!s{05}!#g0/!s\3mO1foO2S5~!{]-60O2S6!#=5$1Q1IQ4`!#I@&!#fw+5!#=w&!sT%!w;'1!#`l%!|2'=!sI%Q!$vt:!zFF5{!#NHN5|!#YzO!we'!ya,4{!#={$!#fq$2j!vm/!zX8pQ1:fnO1f2!zX'S63!#N#&Q6!#NY,!w<'nO1fpO2S64!wr0!#h9/!sO$oO1fqO2S65!sO0!#hI2!sR$pO1frO2S66!sR/!#hYA!s`$qO1fsO2S6!#kC-68!#hiE68!v42SQ51Q53Q55Q56Q!#Za&g01PlQ3M!#Zi,MQ3C!$hT%!#ZO7!#T|bJ!$Am069!yZJL!yZ$:Q10Q5;!#i`-!#U+F2l!|?'\Q50f!yI4!#du,!wA&sO1fuO2S6:!w{/f5O!$2]-T!s+$!#d7$V!s+$Wi2Y2H!#gn$!$:n&61O2Q!#ie$!{1'60Q5=Q63O5O6Q5~!#h-'Y!s+$6!}d&GO2S6;eQ6;!$:P&cfHQ5wQ5y!$]F%!#@S&3s!#;+/EO3!#b7%IO2O2S6<O!$C<&3n!#sR&<f!#rG-6=O2S6>!$U+'I!$;k=fDO3S6?fH!#<4$H!sm/@O4S6A!tk0!#?f'3cfIQ!$TP&6BO3Q!tg-!#?s'!s?%!tX,LQ5nQ6@!#AO$!#AL'!s7%3Q4U!sB'!#B&$6=!#Ax5<fJ!tr,!#Az%D!#7Y,!uQ-HO3S6CfLO2S6D!%7R%1Q17fL!#}m318Q6C!w-&L!w-%E!uE+!w'+L!yV/S6FQ6FO3S6G!#B5-<fK!tn2S6HQ1_!tt06D!uP%!t3$6G!#Z3+!y{%6O2S6!#f:+LQ6IO3S6JeS6KQ6J!#8?&7O2S6L!#v;2rO1ftO2S6M!#4s16:O2S6N!#4[0S6O!#v95tO1fvO2S6P!#4N2S6Q!#4Q6P!#4Q2S6Rp-!#:&7!#3{b!$N+'^O3S6S!$r406T!#f^`L!#bF06U!su'g01QX!s`7f3O6S6VO8S6W!#4mBi2Z4__p!%1B$ZS6X!vA&!#Jq%v!yE&Y!#3:%1O2f!$k[%S6Z!#;]3ZS6[f0g01R<S6\fPf4f8!#[S/!#4u'[6heq_S!#[c$[O2i2\2He!tT$\!#YQ$6Q6HO1Q1x!zb/fL!za&S6]Q6GQ2P!%/T$Q1<fs!#;T%O1Q1A!#=4$p!#;S%1S6!$nd%2ofIQ6!wn$_eS6`Q6_!{O1!{$$a!{O+MQ6aO3S6beS6cQ6bg01RYS6d!sr&K!tJ&u!{M&!tJ%r!s4'!}J$eO1S6fO3S6!#P=%Q2~fKO1!%&e%6eO2O3S6hQ!%0J2Q!%0E,30fK!s^+P!sk,O2Q6fQ32Q6eO1!%-,I6eQ6e!sl&!tL$<O<f1O4S6iQ6hg01S@S6j!%Ut$!#r;$~!%Uz%6k!%,?$Q1<fw!}L&!ui%t!s4'!ui$lO2S6m!$s</6l!vr'!un'!sK$nQ6l!#eG,6lQ!%,U,6!$j%$!sz%o!%-}'fxQ1:fu!tI'u!s4'!sM$pO2S6q!t5$!$'^,vO1fxO2S6rO2S6s!#4O2wO1fyO2S6t!#BD5:fxO1fzO2S6uO2S6v!#4]2w!#4]5yO1f{O2S6x!#4]4y!#4]6x!#4]4!#O%F!#L=E!$ci']O3S6{!s-$!$LJ,a!$'g,!sH$|O3S6}!#LY^8!$4V%6~!$Aj$8f!#:P%!s<$70O2S7!$_p4U!#;m+QO3S72!#AC/!#A=-D!s+$Ei2]4cstr!s4$]i2^9heq_KPRE!#AX$^!#3c$i2_8!s?'!s8$_Q6]eQ!#:V$6LQ6OQ6QQ6RQ!#8hA!w1?!va+6SO3S7!v~$7!$/SHS74!v\,!#=n$5vO2S75Q75!vC'S76f0fP!$/U&!s+$!#DM-[Q6GeO4i2`3Hn!#6E$`f0O1i2a1ri2b1en10212712a01021112b1112J!se$!#vc$a!#B36!$@'66AO3S77!$?z5!s@%8!}{&7fH!$?T61IQ78O2O4S79O3Q18Q6?!y6&H!}{$7:!#C>4!sQ$!sc%6@O2S7;O3O2e!#D68HQ77Q78O3S7<O3Q!sv8!s?$!sk%fB!$%R$Nfofn!u`$:flO!#t'-3S7=fAO6!t=67=!t0;=!t0+!s]61Nfpfo!t;&m!t;3>!#F<9!s?%>!#`4'n!#`47A!#`4+KfpO!#`42qfpfKO3S7?!#`4-7?!#`42n!#K\%<!w[%@f0!u;6rfq!u;&o!u;1!xH%!~1+GO3S7A!xU&KO!#ou%!uT11Nfsfr!su&p!v23BO3S7CQ6FO3!$_IAtf!#Kw$:fq!sk/S7DO3S7EO3S7F!z{6!s@%GQ!$Gw6Nfs!u|%H!#8h+7D!s;%!$Gz87!$05&!$gx'NQ7D!%I%%2!$_s,!#Mw4JO3S7!$B-+fOft!tK%JO2S7KO!$`E0!s`/IO3S7L!w+&MO!#Z<&!~2<f0!u~61Nfuft!v`&r!v`1MO3S7NO3S7O!vF/7J!v5-M!t}%O2S7P!v88O!v83OQ7M!v8'S7Q!$KH%!u`+!$Df-!v/$M!#Ld/7R!u[AQ18Q7I!v3&N!v3%!uk$5sQ17Q!ts8f0Q!tV75nQ7R!#P:1!s7%3Q4U!sB'!#P:$!t|+N!v_/S!vR$O!#PQ0!sQ+O!uO/!#PY%!uN@!xh+!w_$T!u[&QO2S7UO2S7V!#Ps,!{70Rfw!v[%W!#@y,8!#B%%!u#/X!sO'YO2S7Z!$PM7!u5'Q!u51!xS1RQ7X!xS,[O2S7\!#3w$8Q7TQ7WO2S7]O3!#Qo'!s}+P!t^/^!v7&S7_Q1_!v=?7!$m-$Q!t5&7]O3!#zj5uO1fwO2S7`O2S7!#Ip+QQ7aO3S7beQ7bQ6sQ6wQ6yQ6z!#M8%!$9[2Fg01Se!$;2$TN!t4$IO2!$9^%!$9V:!#Q0a!#?O$!%A6,!#Pw%!#O^D!#OV%7c!#OV/7!%x1$Q!#OA77df0Q6\fUf4f=!#O<6!#?p$!#YN%!#O+'7_O1!}v&7U!t9,!z}2NO3S7e!z}&RO2S7fO2!zo0Sfx!zF%g!#z0&8Q7eQ7g!$$84zfvQ1{fv!t0$|!{71!sj%h!xU+RQ7hO3S7ieQ7i!#P^/y!#JW%!#K+$v!s4'!sf$jO1S7kO!#Pa&OQ7kO3S7leQ7l!#P^0tO2S7mO2S7!#8;%fSQ7mO3S7oeQ7oQ!#PY'Q!tE&{!#K8%!tE%x!s4'!tE$pO1S7q!~s+2~!%k~$yQ17Q7p!#;m$r!#PVBQ!s^+P!sk,O2Q7qQ32Q7p!#PVK7pQ7p!sl&!tL$!#PV%Q7rQ6j!%nL$!#PN&!%s~$!#PK'}Q1:fz!u['z!s4'!u[$sO!%D^0!s7%!ug%y!s7'S7tQ7s!#PH,7s!#PH-7t!#PH'!#PE+~Q1:f{!tC'{!s4'!tC$uO2Q!#PB1|O1f~O2S7v!$T}4}O1p+01@O2S7wO!#PB6~!sH%AO2S7xO2S7y!#kYA:!sw%!s\$BO2S7z!#kOE7zO!#kO2!u9'f[!tN+{!u71f\!t2&!u/4f]p+01CO!#mWBf^p+01DO2S7|!ttG|O2S7}!tw2!yr&!$1|@!#R>D6}!$Ma+6|O3S7~!#R>13]!$wbO!s+$!$1y-!#4^&7!$:g$Q70O2S8!#ez$!$N8$!#R&0!s+$@f0Q7}f]!#59+YO3O3!#644i2c!$W1$5!s6$ci2d!s6%!#kz$d!s+$!$;K-]!s+$!#R;%!s+$_!s+$OQ7YfF!$6E+!#;Y97Z!#;Y0!#P<,!#P2G7Gf0O6Q7F!#MJ&tfsfNO3S81fE!tL581!#=x%LQ7H!$<A0[!#@o,f[fN!#LD's!#LD7F!ze,PfuO!#LD2vfufPO3S82!#LD-82!#LD2s!~Q%fA!~W$83f!#|L%f\!t]&!$,G-!t]$u!t]+7T!sn,!#\`%!#:'&QQ!&9D7!#\l&Q15!#94$S84Q1;!#9@&O3O2Q3_!$2N4!uA%!#<}%1!$$w&x!so%xO!$4}%!#8g%!}Z&!t|%x!v[8K!v[,Ufz!v[4{fzfUO3S86!v[06!v[3!t?&fF!v[%7i2e3Hp!~0%ei2f3Hpw!s3$fi2g3Hi1!s3$g!yy$3S88!tr&t!tr4fLO3S89!t8,!#b&&8:!#Gy&!yN'!wb$7O3S8;!s7-!w81!wy$5!wj%!ws-S8<!w8$8;!w86OO3S8=!w82w!so%w!x%%>Q1;!s2%O2S8?!w>&!#E&/WQ1<fT!sZ-@!sZ+S8AO2S8B!#?b'EQ8BO3S8CeS8DQ8C!#?e/{!&&?$Afx!%~6$O1S8E!#?X'KQ8EO3S8FeS8GQ8F!#A1+zQ1{fz!#A1%y!#A138H!tM+VQ8HO3S8IeS8JQ8I!tM,7sO1S8K!t<+SQ8KO3S8LeS8MQ8L!#Gm5{O1f}O2S8NO2S8O!t3+WQ8!vw$PeS8QQ8P!#A#+U!u_%p+01@!#<^%!ug%|!s4'!t~$RO1S8S!#A&-U!#A&'8RO2O3S8T!#A&BU!s^+P!sk,O2S8UQ8SQ32Q8R!#A,K8RQ8R!so&!tO$!#j]&8VQ8T!uV,P!uV,A!%KH$Af}fZ!uL%WO1S8XO3S8Y!uO,P!uO,W!uO%Z!uOCP!s^+P!sk,O2S8[Q8X!uO$W!uOMWQ8W!uO'W!uO&4O4S8\Q8ZQ6j!&34$!#CY&Q!t7%]Q6jfX!s?/X!s?%^!#Cu'p+01D!%Aa$A!v,%]!u|%_O2S8`!#Ct/8_O!#Ct0!sK%aQ8_!#Ct,8_!#Ct-8a!#Ct'S8b!#Cw'p+01E!%+=$!tE$B!%;1&S8cQ10!tm0F!#B_%C!zC&!s2$!s:-!s\$dO2S8e!t}1d!t}3!sK$fQ8d!t}/d!t}0f!t}-g!t}0G!tA&D!tU-D!s:-!u5&hQ10Q!$WU$aQ15!u_$!w;%iQ1;!s5-j!t{,!sA1!tY&1W!s>2S8kQ8i!u1-!sB+Q8i!u8,k!sZ-!u?&l!#5R%b!t_&!&Qj&!s2+S8mQ!#H1+!s>$G!s>%n!#Et,!s>$H!sb%!#Er-!s>$!&Ma/!#q5%8o!#Es0!sO$J!$ww-!#En$S8p!#Eq5!sU+O!#q528q!#J+-!tL&p+01K!uf%r!#J21!sn&p+01LO!$6l6!sH$K!sH%MO!#H13S8s!#J28L!sY%NO2S8t!uL5u!uL68t!uE5v!uE%f4O2S8w!u3+!%jc$!ty,f6!tg5x!tg/f!$yr3S8!#u$5f7!tQ5z!#Kc+ip+01O!vh%{!#Kc/jp+01PO2S8|!vc4fkp+01QO2S8}!tu5~!#Kl2lp+01RO2S90!u&491!vV690O2S9!u-393!#66&!s%1!%}{;QO3Q5L!#[<3S94!#wj+!%{l-!%{r,7O2S95f4!%{r,!%{~1!sS-5O2S96f3!s5&6O2S97O4O4!$-M`\!u>$\Q!%u+&1O2S98!#Mi,!sG'!%{u'O2S99!%|5+3W!s9%:!#N6'S9;!$/+_!%{^$9:!su+<!su`98!%`709=!$0r`!$e$-!vA$99!$e-$9>Q2J!#Q4,!$?2G!st4!$e|%Q3X!vo-?!%x%N!#R2$!s+$Ai2h4__x5!s4$hi2i4__x6!s4$ii2j4__x7!s4$jQ!{]8!#C^$5Q18f4f6!#O9$1f4f7O2Q11f!%xa%1f3!#IY$f7!zf%!$;M'11f4!sA&5f6O2!#30$S9A!~+/!s+2!#Sb1!s+$A!s+$h!s+$i!s+$jf0Q9!#LG/p+01S!~d$flO3S9BO3S9C!#K<+gO3S9Df]!#8\/!#Ax$9E!#MW/bQ92Q9C!#M3+9B!#M3$S9FQ!t2%PO1fMfZfafJO;!wJ$!#U?$c!#Tw$i2k!#U/$!#SP$ki2l!s6%!%yC$li2m!s6%!x4%mi2n7!%-R$!$$]$ni2o!s7&!#~E$oi2p!s7&!$%`$pi2q2z!#ep$qi2r2H!s2%ri2s2z!#Vz$si2t2H!s2%!&F:$!#VZ%i2u5cstr!t;%u!s+$]i2v6heq_K!s<%v!s+$!#Vy5i2w!sN%!th%wi2x9heq_PAID'!s9$x!yi$!#Vk$f!s+$gf]f0fYfUfTO9!s8$6!$j3,\fO!#T;&fPQ!#PH28:fPO!#O{-fQ!#VK-QQ!#OO%!s5%!#qW%!#No'!#N'$!#MN$!#Lh$!#LD$!#Kg$!#I=$!#Fr/!#Fc+8^Q8`Q8bQ!#Dq$8eQ8gQ!#Bn$8jQ8lQ!#@s$8nQ8oQ8pQ8qQ8rQ8sQ8uQ8vQ8wQ8xQ8yQ8zQ8{Q8~Q91Q!#9V:!s%%!#9\2!&8@'QQ5L!#mr>!#9Y:8O2S9Gf4!s5&9O2O4f2Q97!#9V,96f3Q95O4S9H!#9Eg1H!#9E+S9IO2S9JQ3Y!sD,9!#Cb$!#6#2!t?9!#9DD!#8oD!#8BbJQ2KQ9J!u$J!#8@K9>Q9!#9$59?O8S9K!#8B&!#8DT!#8<$!#84$!#8+$i2y4__x8!s4$yi2z4__x!}?%zQ!zO>!#8N%!%k2+f7!#7r$8!#8Z&5f9!#86$9!%'m$BQ17!s9'5!#8I%9f7O2f:!#8`&6!#8{'8O2!%JI$!#8]=!#8iU!s+$y!s+$z!$SV/:!#7a%!#DZ%O2S9L!#8:$fkQ9Df]Q9EQ!#82/C!#84%jfJO?!w<$!#86/!s+$k!s+$!%O4$m!s+$n!s+$o!s+$!&VB$q!s+$!$9u$s!s+$!#77/!s+$!#7-%!s+$!#6|;!s+$w!s+$!#6eK!$s=/1!$s=&i2{4HL1!u$%{i2|4HB1r!s\$|i2}4HB1m!s4$}!'+,5!s/&i2~3HB!#8W$~i304HSB2pB2130i313H!&+N$31i325Hrem0pB0132!#x~&5rO1Q5nQ1<Q5y!#~7,9MQ!$&V0!s7%3Q4U!s1&!$&V%1<!#`b+CO3!$Qq0!$T%2!sQ,D!sQ33Q7@!$Rc,!sP,EO3S9N!sS2S9OQ!$pv-FO3S9P!u%3P!u%,P!u%/!s\'GO3S9Q!tw6!sG'HO3S9!#:n$S9SQ!$l~,f1!#lX0IfNO2S9TQ7SO4S9U!sD,7I!uE0JO3S9V!w0/W!$mP3!sb07O4S9X!$'/,!sq+IO3S9Y!tl&Z!$&}%2nQ9UQ!sW$8!'?A$!yX$!#~_'9ZO1!#bY%6fO2Q6geQ6g!#\v%6N!#=\'OQ6NO3S9[eQ9[!#_M+MQ1MQ6lO1S9\!#a\-MO1Q6nO3S9]!#_'BM!sV'!#_''!&y=$9\Q32!t&$!$M0JlQ6!#~>&6l!#{X,9]Q6j!&yA$!#^d&!&yG$!#\r$7jO!#{:1jO!#{:1jO2S9^Q7j!#{:-jQ!#\E,9^Q!#{:4z!#i;%!#b]$w!s4'2O2S9_O2S9`!t2$!$Yt$u!#xv-6xO!#zv6zO1f|O!#xo@8N!#xc?8O!#xX4!#@t2GQ3M!$/]^!$Y+,6T!$eZF6!#e^&!&$1$!~:2a!#9e-f!{X-SO3S9bf=O!$K2A!s+$!#w`5!x&'W!~w%!#jv%!#Ke&KO3S9c!xP,cQ9c!sL$p-1Q10O2S9dQ14!s4%Q10O3S9eQ9dQ9e!s%&!uJ&!sw'PO3S9fQ9f!|8+!~h/Q!#5Y-S9g!tb$g01U7!$Ad0!st'RO3S9hg01UUS9i!sn,!s>$!$og,S9kO4S9lQ9l!sl,9hQ17O4g01V4S9!#aQ$n!w,%S9nQ2nQ9nf0Q9iQ9b!#o&,1i331fpB013!%d%,9hO3S9oQ9oQ2PQ9nQ9oO2O6Q!s~'Q9oQ9k!&`L$6O!#RK$C!s+$E!s+$Y!#;_+!w^$!s0B!sT$4!#{y100210!$M,84Q2nfD!v`6FO3S9p!v#$O3S9qeQ9qfa!$Eu27A!sH$!s:$o!tJ$!#q8'7O2S9rfE!$}\&10Q9!%:M%9seQ!s&-!#4&%;!$H6$!~&$!s0$5fo!~o%!$l4+LQ9pQ9P!$l447LO3Q3oO!$kK96C!#8k%t!$k$;M!$k$'9uO3!sw%!#9;0Q!s?$!#4x$!ub&!$`R/!t2$2Q6CO3S9v!s?&!$>%%7!}g+wQ!$`&$6cQ6bQ6iQ6hQ!$]&%6kQ6mQ6oQ!$[,$!$=0,Q1!$Tp\!$Xu+J!$,U%a!$TmH9x!uP$!uV&!%,k%f0!$Th'9yf0Q72!$Ti/!#3gN9ve!$[H4!%\PN!$Z}+!uP'J!uPBQ9w!%\[&Q9weO4!xz-!x0%!$[:$@!$nx86CO3Q9w!$TL9!$Nr69tO3S9z!$KR5!s@%{!y1'!t<6!yQ%9{O2O4S9|O3!tN%!zS3|!zS+!$V29LQ9zQ9{O3S9}!sk;}!sk,f!$/f$7B!$/[$!$Um4B!sk17C!s`&!sR,7F!|N/!$Q/$!$/i&rO!$+46EQ7J!$'~/uftfOO3S9~O!$'~,9~!$'~2!$h[%f@!s+$!$Tv6vfu!t<$:!$14$!#7V'3O3!#:S$!v&21Nfw!$B@%:!#Zt$!sY,S:0!vG&!$TWAxfwQ7XO3S:1O3S:2!xo6!s@%!%9o&7Q!$KH8:3Q7[!$SZ37e!$S117!'-C$!zP<!$Rm:yfx!u`&v!u`/S:4O3S:5O3S:!&o^&!$Rm$g!#BR+:4!$F7$O2S:7!u21S:8!u5&6!sV&!$MC'SQ:4!$MC':9O2S:!'//$!uJ+8!%:y2!uJ:Q7e!$RM/!tS3!$RM&:9!$RM&!t0X!#5K$!sf2!$,g'6pO1S:;O!$,g&NQ:;O3S:<eS:=Q:<!$,g/6rO2S:>!#JW'RQ:>O3S:?eS:@Q:?!$'%19_O1S:AO!#JZ,PO1Q9`O3S:B!$&_K8[Q:AQ32!sv$!#JNI9_Q9!$sF&9_!$+y,:CQ:B!#b\,!$Fw'|Q!$m3$!#IF$y!s4'!y4$DO2S:E!#Jf/:D!#Jf1!sK%FQ:D!#Jf,:!$}R%!sO%:F!#3p%O2S:GQ7tQ!#J@'8NO2S:H!#JC+7v!#JC17w!#J82S:I!#J;/7!$o84:J!#J>/!$Fi/!sF$KQ9xQ9yf!#Ap,VO3S:L!#;\[!zL?T!v+$S:MQ!#Bv$Q7TO3!$Pj$7Q7[O2S:Ng01VQQ7[O1!$AgAT!#;3-!#4+6:N!t2-:3f0O6Q:2!$AS&xfwfRO3S:OfI!t85:O!s`&!t?'!%R1V!%ZP,!#cCV5Y!%#G/!#u:K3YQ!%[|'!#cWP!uc,5[Q11Q5\f!$-P'f2Q5MO3!#aZ@f0!$<N%!$=8';fwO1f7fpO!$Gl$!%A$';fvO1Q84O!$C_'!sQ$!s0$!sH$4`fT!#4^&S:P!sL&8>Q!s2'fy!sS,!#SO-x!%XL'6v!#5G'7n!th&fu!%Wv18>O2fSO3e!t{'0O6Q8Ag01W2Q!$>c'!#5^&zfxQ1{!#9l%|!u$%!$=]/:Q!vP+TQ:QO3S:ReQ:R!vz,!#TC-5K!#m{AX!#mP'3Rf3!$$?+!#mRba!&/%+!#|A%!#k6f99!&8X1!sr&5Z!%npd!vq$0Q5FO3Q1Bf4!%ZZ%!zV%2!#i2F!%nK$y!#NZ$yO1fVQ1;!s/$2fW!%<8%!%v`&3!y<'fEfSO3S:SeQ:S!#ul+!$:w$S:!%b<&afTO3S:U!#DT%y!#DT7L!$0>+Vf{O!$Ib2|f{!#6|$V!#Db-:V!#Db2y!#?b$WO2f!&Bl$B!tS&b!#Ca'1!$M?0{!t]4!uK%X!s{,!$Yg%!$MLF|!v`%|!tU%YQ1;!$DC&O!$ML;!uN$Z!vS&[!te$!$Z+&Q15f~!#[Y$;!s/%S:!%h\'!u7&~!vn8Q!#;b&{O!$$'3Bp+01Af[O3S:]!vn0]!vn3~!#=~&^!%<~$!yD$e!s+$f!s+$!$M=&:_!t]&z!t]+9!&Lm';!$^g':`Q1!$M0'!$Lz=!w\$5!w@%!wI-S:aO!$Lz;U!#I6%S:b!vc,}!so%}!so'!s/$S:cO2S:d!vf'!u2'}!vi8P!zY,Zp!$_#$!vr5A!s@$fZO3S:!%bE/:e!vr3}!ye&!$=&$:ff0Q9rO1S:gQ:dQ1DQ:[Q:\Q6\!#Lb+!uY'!'xR3!x=$!uY$!s0&O!$@M&!s2$fHf1O!%;-$4i343Hr!#o_$4!'u_=351apB2135!#XZ%!#r70cf0f_f[fZ!$%v5b!wJ%y!{<$Q!y%3:`f!'&7+!sV$!#b_$S:h!s6+!xN&!s5%X!ub%!wn,!t#$Y!v&$!{a/:^!}Q%i365!$+'%0136!#I@%8XO2Q8YeS:iQ8Y!#:K'!wv$Q1{!s-&8Q1|!sv%!#:Q0!#j2'f[Q:jO3S:keS:lQ:k!#JG+!$G,$C!$d=+O!$G,&@!s:-!su$mO1S:nO!#Jq&XQ:nO3S:oeS:pQ:oQ!$QZ3!yr$!#xw$CO2S:qO2S:r!tc+\Q:rO3S:seS:tQ:s!#K,+Z!th,E!y?,!th+B!s:-!th$uO1S:v!#KW-ZO!$O@&:u!#S$$w!#K_BZ!s^+P!sk,O2Q:vQ32Q:u!#KkK:uQ:u!sl&!tL$!#Kk'xQ:w!$T>7F!&Q4$!$Lt$!&cr%:yO1S:zO!$T77:y!uL%{!$T7K8UQ:z!u@$y!u@MyQ:y!u@'y!$QW,:|Q:{Q6jfVO!#qX,V!#4N$}Q6j!$Q3$!s?']!s?%~!$Oh/I!&34$!uj$F!&ER$S;0O2S;1!#NQ/;0O!#NQ0!sK%2Q;0!#NQ,;0!#NQ-;2!#NQ+;3!$OX/Jfc!tE+G!&;%&S;!s]$!tm/K!y{&H!z7-H!s:-!s\$5O2S;6!t}15!t}3!sK$!s-$!t}-5!t}0!'HE+S;8!t}0L!$Lz+!tU+I!s:-!u5&9Q1!$OP0J!zz$!$OM1!'t3%!$OM3!'sK/!#tN5!sL%M!$OJ4!$OG;M!sx2!$p7+8t!$r<3!sW&p!$Kh&!$O08N!sH%PO2S;:!t}A!sY'O!sY%QO2S;;!u2F;;!u';|!u'/8}!tr+9!tVAfmp+01SO2S;<!tNG<O2S;=!#x<4!s%2!#xK2OQ5K!$:6H3R!$9p7!#KFj!$9Z$99!#K;gJ!$JR/!$8?n!$IN,!$8?/!$86b!wq6!#;1$5!&;y%f6!#LM+1<Q18f6f4!%a~$O!$I:/4f5O2S;>!$Ut4!#Lz@!s+$!$7-%f0!#Co2T!zL$fmO3S;?O3S;@!#JW+hO3fl!}z0!%$4$!#D|-cQ;=Q;@!#DO+;!%?j'S!sX&fJfbfEO9!#N4,!%,~$!$7S@!$75efKf5!#zH%!#C|E!$759377HPAID'epB2137i383Heq!s3$!$JU${!sj$|!s+$!$7;=!sR$~!s+$Kp!$6}%94Ho!%Ic$39!$1C'OO1g01WQfGfJQ6CQ9R!#er04O2S;A!#Ak'JQ;AO3S;BeQ;B!$,^&5!$,^/6!#4L'6a!#4L=6M!%mOFM!#5h31!%_vV!%lF,5N!%kiM!#FO$f1!tR0=f0!+,,$!s[$!%Ms5g01Y6fq!%rP'Q3|Q!'6t&oO1fqfkO!'h',!uf$9RO2e!&MG$17Q9PO2S;CeQ;!$s'0r!si&O1Q1A!%xE$!#~L%O1S;D!#GC'HQ;DO3S;EeQ;E!%Qq&!#D#&J!ss&tQ!%Fp$!ss%q!s4'2O2S;FO1S;G!#D'-J!#D'';FO2O3S;H!#D'BJ!s^+P!sk,O2Q;GQ32Q;F!#D7K;FQ;!$uI&!tL$!$6f&;HQ6j!+4R$!#Cs&!#?K$!#kG'vQ!#u9$!u[%s!s4'!u[$IO!$7+0;I!#Ar2IO2S;JQ;I!#Ar-I!#Ar/J!#Ar'Q6nQ!#A='7`!{{0r!{{+7m!{{?u!{{@!%\:/!{s\5O!#:kAg01ZXS;K!|Y9TO6!#;SB!sa:3Z!sa-6U!#;7F!y'$1!'kM%Q9aQ6\!vU&3_!s2,11Q1I!&;r/!#:H1f0Q85f9f:f>!%?p/!#nAO1Q1IQ9QO2Q5nQ9!%IM+9SQ4U!s7'!$Cg$!$AK$!$CZ09V!#V~%!$CJ;89f!~V$LQ7^O4S;M!sD,89Q1!$7`,LO!$7`-;NO4S;O!$CJ1;O!$C96KO3S;!&EK%;Q!$C9+;M!sW%:!$C96;!%>=%2nQ;O!sC&4!%2`5012b10!$5e8F!$3>0<!vO$!#V/'4O3S;ReQ;R!$4E+MQ7AQ9Q!$4E49T!#4G'!%y7'9WO2S;SO!%y$;7L!tC$Y!vV/TO4S;U!$4k;N!$4k';VO3!tE/!#?h+VO3Q!tE-LQ5nQ;T!y2+!#3'%!s7$3Q4U!sB'!y=&W!y=51<Q;P!$K`2!tm,!#tQ+!%xW$Q!%xW67TfQO2S;W!u#+!%M2&!xw,M!yY/O2S;XQ;XO3S;Y!%xZ,;!$9R%;Z!%xN/:MQ!t&$;YO2Q!#}g$!#}@$!#{N2:EQ!#z1':HQ:IQ:JQ:KQ6XQ6[f0Q6\Q:Zf9!}L2!#C8-!#Bx-!}L6!zh4ZO!%rb,;W!tv$S;[Q;Y!twX!xT%!%jpZ6{Q3YQ6{!$8hG!s+$!%j;06~Q6~O!%io2ZQ:LO!$EVZ;[e!v#X74Q76f0Q:Z!#}Z[;YeO!'gE$`!$B%5!%h0_;UO3S;\!$1D5!s@%]!|v&7fM!$8_9;]O2O4S;^O!%?e%fMO2S;_!~Q6^!%h$';TO2S;`!$8t=MQ;\Q;]O3S;aO3Q!sv8!s?$!sk%f!%Ac%E!%Bw$!$8H,!s`-7G!sU&!tA67N!#4W07OQ;SO3Q83!$7l4:0O3Q;!$9H+:3!~`$!$7&>:5O3S;bQ:8O2Q::O!%br4!#rj,OO3fSO2S;cQ1!%TG,Tfy!#3w$d!%Tm%SO!#\4%!$6}218Q7efRO2S;!&a>$!xx<!$7/:zfy!ta$:!#|A0S;gO3O3S;hQ!$7+,;d!#[:+;g!tt%O2S;i!yI7;!#qX&!$7%'TQ;g!$7%';j!$5t%;!$5t2!#704N!#702k!ucAQ;c!$7H/!to8f0Q!tR75nQ;k!#:<2k!#:<+k!#:<,!tx+8=!tn/!#:Q4!sO,!&>~1!$qX'!}u:8Q9hfVO2S;lQ!%bV9W!$V|$S;m!#_w,!x@$z!x@1n!sO'oO2S;p!%bV>Q!$Qc-O!%bW3WQ;n!%k>+S;q!#Va$8Q;l!y1$m!zv&!u/$r!sJ%s!%bf39g!ux&S;t!%bWA;!&$T%!t8&;sO3!$tP5!#ie%:}!#gN/B!#{5%!#LN$~!s4'!tc$uO!#LN1uO!#LN1uO2S;vQ;u!#LN-!'81&!y3%!&1I$!vF$!#lj%mO2S;wQ!#LY':q!#e%7B!#d+$DO2S;!$\J7p!%;r$p+01EO2S;!}#$!#M1;!sY+D!sY%FO2S;!%XBF;zO2S;{!#MP17cQ!%c#%!}?,[O3f9fC!#?rktO!%cP&;!'BS$4!{_,:XfWO2S;|!{T0Xf}!x%%}!%c;+!sI%;}!z4&W!#4E$!$Aj-10Q1zf{Q1{f{!t,$|!|'1!sy%~!xB'fWQ;~O3S<0eQ<0!#V^+7uO1S<!$6Y%2ofTQ<1O3S<2eQ<!&=507vO2S<!#yd-<3O3S<4eQ<4!#Vg+V!#sh+A!$#7%!ze%}!s4'2O2S<5O1S<6O!#Vj,VO!#Vj&<5O2O3S<7!#VjBV!s^+P!sk,O2Q<6Q32Q<5!#VjK<5Q<5!sl&!tL$!#Vj&<7Q6jfW!#Vj-WO!#Vj+:m!||2!s7%!|S%wQ:m!|q-:m!|q0w!|q3!%G%%!#zb+O!#q2&A!s:-!xF$!}=,!|s$!}=+;y!}%+!{b0!|e<E!|e%GO2S<!&NRF<!&NR4!%=D'`!}W&!~v1fa!t/&!~k4fbp+01HO!$h5@1<fcp+01IO2S<9!tqG9O2S<:O!#o69!%a~a{Q7!|T$;Q3YQ<;!#IZM!s+$!%ah66~Q80O2S<<Q<<O!%a[8<:fb!#BB+^!%a[8!#4c,!%aGN;ofK!$F^@;lQ;p!#:I0!%aGR:6f0O6Q;b!$Fr&yfxfSO3S<=fJ!tL5<=!#<k%fQ!$S0$7f!#5V$!$/2+`!#?P,f`fSO3Q87fAQ:T!$9k5!$/x+!$9J6!$/k%3_!$/a+:!$6l$!$6x6<>!s{&!$<G+72Q:WO2S<?!#B$&!$6l@!t]$5!$7K$!$7T-<@O!$6l;TO!$49+!$;//S<!%;[%!$6V+|O!$6V6!'=#,Yf!+bL%!sE+Np+01@f~fYO3S<BO!$6P,<B!$6P2!tH&fJ!sk$:gQ<AQ1DQ:bQ:c!$6F7WO!$6F5!,%~$!#5/'!#r`%!s2$fG!$6F+p!$6?Ap!$6:<bf0f^fZfY!$6:/:!',>&UQ!x:3<?!+^>&!y}'V!y}/VQ!wh&:hQ!w<+!$3I/W!v|$!$?y'!wm0!'?0+JQ<CO3S<DeQ<DQ!$5~$!$5:$!$4D$!$3a$!$11$!$-u/!$-f+:~Q;1Q;3Q!$+t$;6Q;8Q!$&q$!%UJ$f!vz&JO1O2S<E!$'&/!#:Q'!s>3!w}%W!s>2S<FQ<E!#:j,!sB+Q<E!s]+<F!sZ-!'-8-g!tY&K!xU-!s2&!$+o0LO!$+o5!+wT%!$+o3!+vb%!#90<!sL$O!$+oMO!sx2!#:}+;:!#<U/;!t_+9L!#<UFQ!#<U$SO2S<G!#:bFG!tV4!%>S-!#<a'np+01!+r8$!#<a-op+01!{-&!#<a0pp+0!+Ad$!#<a@qp+01WO2S<H!t}GHO2S<I!#<a:!s%2!%R??!%?Z$!%R5,!$+f%!%?Hc!%QR/!%N=&9JO3!$'$&:!$oj+9J!+Q#%!%?OI!%?,N!%=5&!%=1d!s+$y!w,<!#3p$6Q18Q;>Q1<f7!#Jj%5!xm%O!%NP%8O2Q11f8!%NP/9@!&{}$Q!%N/f!s+$yf0Q<I!#9g2X!y~$fqO3S<JO3S<Kfp!#@v+lO3fb!}X0UO!$+M2gQ<IQ<K!#:L,J!$+M/UO1fMf_fffJO!#Ad$!%<v~!%<vd!#:Q7!$+g8!sj$!$+IS31i3:4Hge!%<]$:i3;6HremNN!s6$;i3<5HmanypB013<!#f3Ji3=!sm$!$,B%=!#fkLxQ5jQ5mQ1jQ1gQ5i!#<?$f4!za%gQ1_Q5l!#<T2!'-M0<L!#<I'5Q<LO3S<MeQ<M!#S-+iQ1{fi!#S-%h!#S-3<!%98+EQ<NO3S<OeQ<O!#<:%FQ15fi!#;P$PQ1;!s2%!#<4,!s;/!#<1'!s;,S<QQ<P!#<-/fiO1Q<P!#<'+Q!sT'!#<$-GQ15!'-G$Q!'-P&Q!#;z&f0!#8E$5P!#84-f!#8&?f3!#7uD!'n\3S!&iH[3!$hDC!$0r,6V!#5nIZ!&?5&VQ5Qf!$g,:Z!&?/$<f7f:!&?/;!'C~4xO2i3>2Hz!{,$>!+3Y$i3?8Hpaidold!|4$?i3@!$6s$l!$6s$@i3A8!s7$po!~}$3Ai3B5Hmin!#Ew$!t8$36i3C6HpowL!s]%Ci3D5!s6$!s5$Di3E!s5$1!s5$Ei3F3H!%X}$3Fi3G2!s2&Gi3H5Hgap!s]%Hi3I6Hstep!sE%I!u@$Li3J6Hfullk!s<$Ji3K2C!$8#$Ki3L4!&]B&3Li3M1!to%Mi3N4HSBp!s4$Ni3O2!&j^$3Og01[<Q1A!,0`$:!s,%!s7%!s5&O!+<`-<Rf0O4g01\U!s[2<Rf!#G\&22!}-+!s3$3S<SeQ<!#>{&!#w%>!yf9!+?i,!$,f9!$hZF!'x`'6!''oO4!#OX%f1f2O3!$-$'!#;v4!$7|$UO1f2f!#Ty0O!'eL$!,/-3T!#O86!#i1&!+u2$0fT!&~T$O!,+},1!$[I&!#<f+fWfVf1O3S<T!#OL/T!#OL2T!#5u$f!,/+E1Q15!sV%!s_-!#5F$!,/%?Xf2!u1%U!#4f$O1Q27Q29Q!,0`&!#PB%!,0%/!vn%!s0%!,-N$ei3P2!+G3$3Pi3Q4Hadv!s4$Qi3R4Hg!,&o$3R!,6G%!,5T$!w'4Q!w'>TQ1C!,@X%<U!u&%QQ<U!w62Q<U!#u0$!w70TfSQ<UO3S<!$jl/<!$jl3Q!w8LQ<UQ15!&G{%!s`,!w9FUQ1C!,@y%<W!u?%RQ<W!u?4W!,>19<WO3S<X!u?0XO!'G92Q<WQ!,=`5!x%6!wN4o!wJ?rO1Q1AQ1nQ1r!u%31r!wB:1rO3S<Y!u%0Y!u%'!,E50s!v\Eu!tQ&tQ1u!tQ4u!,A_:uO3S<Z!tQ0Z!vT0!,Dt8<[eQ<[eQ1weO!+9/&!#D_%!#Cs>0!%EV&g!sL+1!sL>3!sL7!#YW$!sL-4!srC!#F%%!sD'!#F%/!+^d$013R!s+$Qi3S2Hk!s2$Si3T5Hlast!s5$Ti3U4Hhi!s4%Ui3V3HAJ!s3$Vi3W4Hgeo!s4$Wi3X3Hnn!s3$Xi3Y6Hcurr1!s6$Yi3Z4Hle!sD%Zi3[3Hd!tV$3[i3\5Hdrop!s5$\i3]3HR!sB%]i3^2!tW&^i3_1c!s1$_i3`2!sI&`i3a4cnt!s4%ao").
Qed.
