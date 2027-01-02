(** * ZReproG6M — the RANGE-RESTRICTED scan budget (BL slots [0,19) only).

    OWNER: g6-bound (zlib z-repro campaign, 2026-08-20).

    WHY THIS FILE EXISTS (crc-capstone's statement-time falsifier, register
    R39): [build_tree TK_BL] writes internal-node frequency sums into the
    SAME array at indices >= BL_CODES = 19, and [init_block] clears only
    [0, BL_CODES).  So at every flush after the first, the BL tree carries
    nonzero garbage at indices >= 19, and a TOTAL freshness hypothesis
    ([forall v, t_freq bl v = 0]) is UNSATISFIABLE there.  The restorable
    hypothesis is freshness on [0, 19) — but ScanBase's count law and
    budget lemmas carry [ScanCount.Budget], a TOTAL invariant, which the
    garbage falsifies for every index [m].

    THE REPAIR: [scan_go] only ever reads or bumps the accumulator at slots
    [curlen ∈ [0,15]] and the REP codes 16/17/18 — all < 19 — so the budget
    only needs to constrain those slots.  [RBudget] is [Budget] restricted
    to [0, 19); the lemmas below are ScanBase/ScanCount's proofs with that
    one change (derived from the pinned text by explicit substitution, arm
    by arm, exactly as ScanBase itself was derived from ScanCount).  The
    count-law CONCLUSION stays total-in-[s]: at a bumped slot the no-wrap
    fact comes from [RBudget] (bump slots are < 19); at any other slot it
    is a frame fact needing no budget at all.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  HuffGenCodes ClStream SendItems SendGo SendGoLens SendGoWf HuffCover
  ScanCount BuildChain BtTerm CoverChain ScanBase.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6M () := KReplay.lz_vm "##pSI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees4Tree00!tj,7Numbers7BinNums1Z!sD/!ti$5Logic2eq00C!tbw5t_lenC56Stdlib6ZArith6BinInt1Z3addK!t~?2!sD=8positive03!sKG1!up83and00!tn<2le!tm@1!uP=sub!teG2!tJ>t!u%3Peano2le!u$>6to_natC8!x;b9ZReproG6M7RBudget!ua=mul!ySx6t_freq!t&x7scan_go!t'r9ScanCount:hid_zcount!t2sHuffCover:items_syms!t2r6SendGo:send_!t4$K!#5I?1C!|l78eq_ind_rC4!yR&9micromega;ZifyClasses7rew_iff!yy>ax!sjB5mkrel!{~=of!{~$!sF24Znat5Nat2Z6inj_le!t5Eapp!sK68ZifyInst@!t8%_!}?%_eqK!#6q:!#3D<8max_spec!#7U8or00!wV<4list01I!tq5:ZM!uI,!t?$!y?$!#8c3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE1K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!zc?!sF$1!t@A=!t@0C!y}<4find!#7o{>!#7o+_nil!#5^@!#=e<3ltb!#DF;4andb!sa=eqb!#;Kw9t_setfreq!th=neg!tKy7REP_3_6!vP>e!umzREPZ_3_1!#Frx;!t,$11_138!#I_q8ClStream6CLItem!#K1=3app!sC,5Lists7ListDef6repeatK!tk~tem!#4A>list02!tO~!tO$!t/~!t/%3!t/~!t/$4!#@?=8inj_succ!sJ>9is_nonneg!#71A!#4g<6ltb_geK!#?6L!#;>D5Psatz06!sOK2!tLN1!s{K4!#<C=3Pol!z~/!#Ob53!#AL?!sDA1!#ALE8!#>|H3!xG<6option!#?mJ5!#?JD4!u,F5!wqN3!wqK5!sOK7!tpF6!sJF!#BOE5!#6y;9andb_prop!|c=eqb_eq!sF?_d!#Iu36Specif7sum!#B>$!#N473not!s?86!#NM$!uuF7!#K>75False!#HR7!#M9-;!#O4%_rev!#O}8!sC%fl!#3z@lt!#TK|step_shor!#Xxn=rbudget!t#&!#Eg~!#Eg&app!t6|E!#V\+_!#>o$_li!uM~!t=-!#Si-4Bool!s'$=negb_true!#V'?7eqb_n!#[~s!tx,8!yT$two!yRn;!yR'tw!#]&|B!w%-lit_rep!vC~tep_one!vCwone!zF~!zF,re!zF7>!zF$fals!zG%!tX{=!tX-z3!#7]E:!sJ<!#X,$2!sjF2!vw~!vw,z11".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** [ScanCount.Budget] restricted to the slots [scan_go] can touch. *)
Definition RBudget (bl : Tree) (n : Z) : Prop :=
  forall s, 0 <= s < 19 -> 0 <= t_freq bl s /\ t_freq bl s <= 3 * n.

Lemma Budget_to_RBudget : forall bl n, Budget bl n -> RBudget bl n.
Proof. intros bl n Hb s _. exact (Hb s). Qed.

Lemma RBudget_mono : forall bl n m, RBudget bl n -> n <= m -> RBudget bl m.
Proof.
  intros bl n m Hb Hnm s Hs. destruct (Hb s Hs) as [Ha Hbb]. lia.
Qed.

(** ** The per-trip budget steps (ScanCount's, with the slot range added) *)

Lemma rbudget_short : forall bl i cnt n,
  RBudget bl n -> 0 <= i < 19 -> 0 <= n -> 0 <= cnt <= 3 ->
  3 * (n + 1) <= 65535 ->
  RBudget (t_setfreq bl i (t_freq bl i + cnt)) (n + 1).
Proof.
  intros bl i cnt n Hb Hi Hn Hc Hceil s Hs. destruct (Hb i Hi) as [Hi0 Hi1].
  destruct (Z.eq_dec s i) as [->|Hne].
  - rewrite t_freq_setfreq_same. unfold u16.
    rewrite Z.mod_small by lia. lia.
  - rewrite t_freq_setfreq_other by lia. destruct (Hb s Hs) as [Ha Hbb]. lia.
Qed.

Lemma rbudget_one : forall bl i n,
  RBudget bl n -> 0 <= i < 19 -> 0 <= n -> 3 * (n + 1) <= 65535 ->
  RBudget (t_setfreq bl i (t_freq bl i + 1)) (n + 1).
Proof.
  intros bl i n Hb Hi Hn Hceil. apply (rbudget_short bl i 1 n Hb Hi Hn); lia.
Qed.

Lemma rbudget_two : forall bl i j n,
  i <> j -> RBudget bl n -> 0 <= i < 19 -> 0 <= j < 19 -> 0 <= n ->
  3 * (n + 1) <= 65535 ->
  RBudget (t_setfreq (t_setfreq bl i (t_freq bl i + 1)) j
            (t_freq (t_setfreq bl i (t_freq bl i + 1)) j + 1)) (n + 1).
Proof.
  intros bl i j n Hij Hb Hi Hj Hn Hceil.
  set (b1 := t_setfreq bl i (t_freq bl i + 1)).
  assert (Hb1j : t_freq b1 j = t_freq bl j)
    by (unfold b1; apply t_freq_setfreq_other; lia).
  intros s Hs.
  destruct (Hb i Hi) as [Hi0 Hi1]. destruct (Hb j Hj) as [Hj0 Hj1].
  destruct (Hb s Hs) as [Hs0 Hs1].
  destruct (Z.eq_dec s j) as [->|Hsj].
  - rewrite t_freq_setfreq_same, Hb1j. unfold u16.
    rewrite Z.mod_small by lia. lia.
  - rewrite t_freq_setfreq_other by lia. unfold b1.
    destruct (Z.eq_dec s i) as [->|Hsi].
    + rewrite t_freq_setfreq_same. unfold u16. rewrite Z.mod_small by lia. lia.
    + rewrite t_freq_setfreq_other by lia. lia.
Qed.

(** ** Budget preservation (ScanBase's [scan_go_budget], range-restricted) *)

Lemma scan_go_budget_r : forall f t maxc n prevlen nextlen count maxcnt mincnt bl m M,
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  n <= maxc + 1 -> 0 <= maxc <= 285 ->
  nextlen = t_len t n ->
  0 <= n -> 0 <= count -> mincnt <= 4 ->
  RBudget bl m -> 0 <= m ->
  m + (maxc + 1 - n) <= M -> 3 * M <= 65535 ->
  RBudget (scan_go f t maxc n prevlen nextlen count maxcnt mincnt bl) M.
Proof.
  induction f as [|f IH];
    intros t maxc n prevlen nextlen count maxcnt mincnt bl m M
           Hlen15 Hn Hmc Hnl Hn0 Hc Hmn Hbud Hm0 HmM HM.
  - cbn [scan_go]. apply (RBudget_mono bl m); [exact Hbud | lia].
  - cbn [scan_go].
    destruct (Z.ltb maxc n) eqn:Eexit.
    + apply (RBudget_mono bl m); [exact Hbud | lia].
    + apply Z.ltb_ge in Eexit.
      assert (H15 : 0 <= t_len t n <= 15) by (apply Hlen15; lia).
      assert (Hceil : 3 * (m + 1) <= 65535) by lia.
      destruct ((Z.ltb (count + 1) maxcnt) && (Z.eqb nextlen (t_len t (n + 1))))
               eqn:Eacc.
      * apply (IH t maxc (n + 1) prevlen (t_len t (n + 1)) (count + 1) maxcnt
                 mincnt bl m M); try assumption; try lia.
      * destruct (Z.ltb (count + 1) mincnt) eqn:Emin.
        -- apply Z.ltb_lt in Emin.
           apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                    (if Z.eqb (t_len t (n + 1)) 0 then 138
                     else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                    (if Z.eqb (t_len t (n + 1)) 0 then 3
                     else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                    _ (m + 1) M);
             try assumption; try lia; try if_bound.
           apply rbudget_short; try assumption; lia.
        -- destruct (negb (Z.eqb nextlen 0)) eqn:Ez.
           ++ apply negb_true_iff, Z.eqb_neq in Ez.
              destruct (negb (Z.eqb nextlen prevlen)) eqn:Ep.
              ** apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply rbudget_two; try assumption;
                   try unfold REP_3_6; lia.
              ** apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply rbudget_one; try assumption;
                   try unfold REP_3_6; lia.
           ++ apply negb_false_iff, Z.eqb_eq in Ez.
              destruct (Z.leb (count + 1) 10) eqn:Eten.
              ** apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply rbudget_one; try assumption;
                   try unfold REPZ_3_10; lia.
              ** apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply rbudget_one; try assumption;
                   try unfold REPZ_11_138; lia.
Qed.

(** ** The counting theorem (ScanBase's [scan_go_counts_gen], range-restricted
    premise, TOTAL conclusion) *)

Lemma scan_go_counts_r : forall f t maxc n prevlen nextlen count maxcnt mincnt bl s m M,
  t_len t (maxc + 1) = 65535 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  0 <= count -> 0 <= n - count -> n <= maxc + 1 -> 0 <= maxc <= 285 ->
  nextlen = t_len t n ->
  (maxc < n -> count = 0) ->
  (Z.to_nat (maxc + 1 - n) <= f)%nat ->
  mincnt <= 4 ->
  RBudget bl m -> 0 <= m ->
  m + (maxc + 1 - n) <= M -> 3 * M <= 65535 ->
  t_freq (scan_go f t maxc n prevlen nextlen count maxcnt mincnt bl) s
  = t_freq bl s
    + hid_zcount s (items_syms (send_items f t maxc n prevlen nextlen count maxcnt mincnt)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZReproG6M ()) [] "#/J[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000OQ!s-$10S11g002LS12Q!s%61!s2+g002jS13!s1%3DS14f;g004_S15f:g005<S16g005ZS17O1O2S18O2Q!s:$6?S19Q!s%N7O1O1S1:O1S1;O1!s$;S1<O3S1=!td%6dS1>g007?S1?g007[S1@f0O2S1AQ1?f0f<O2O2Q1>Q1?Q1@Q14f>f!tx$BO2!s:$BQ16Q1;O1S1CO2O2pB1000i201ipB1120S1D!sc%f8O2S1E!s3%g0089S1Ff<f9O2O2S1GQ1?f=Q15f>!sy$!v0$O2S1H!tM+f?!tC$f?!sG$9g008VS1I!u|-I!s%'!v,&JO1S1KO1S1L!u|-!s}$MQ!wb$f=Q14fAf?O2O3S1Ng009;S1OfAf@O2!sJ&>Q1@O3!uQ%S1Pg009WS1Qg00:1S1RQ1FQ15fB!u-,fAO2O1S1SfD!u%%=!sB$!t]$TO2S1Ug00:Qf=f;O2S1V!uV&<O2S1W!s3$5f=!s}&F!s}-EO2O2!sM%XQ!wy$;dS1Y!v-%!ul+Zf=O2Q1!sM$[Q!zA'<AS1\g00=]S1]fJfIfHfGfFfEfDfCfBfAO:!ui%5Q1\!uu%S1^g00?:S1_f@g00@^S1`g00BBS1a!si5O9!v{%!vI'!s+qi211M!yj$1i221m!s1$2i231s!s1$3i242bl!s2$4i256mincnt!s6$5i266max!s6'6i275cou!s5&7i287nextlen!s7$8i297prev!s7'9i2:1!s1%:i2;4maxc!s4$;i2<1!sl%<S1bi2=1fpB012=!~k/!#3':Q1=Q1DQ1EQ1GQ1HQ1MQ1NQ1PQ1QQ1Sg00CcS1cO2Q1UQ1VQ1WQ1XQ1[g00DBS1d!sh$@!s+$3!s+$\!x6$2S1e!x5$ef0O2O3i2>1z!tc$>g00D`S1f!t/$!zw'H!yx,S1gfGO2S1hO1S1iQ!tK%?g00EGS1j!t<$hO2Q1!y4$kg00EdS1lQ10!tN$Qg00FIS1m!sZ%FiS1nQ1i!sB$jQ!#3b$i2?1x!t\$?S1oQ1hO1g00GKS1p!sN$0!v9'RQ12f0!sP%Q1mQ1og00H0S1qQ1hQ1hg00H]S1r!sS$hO2O<Q1c!tp$!s9%@O2O<f5O4Q!tw$I7S1s!sE$!uk$I!|e-HO2S1tO2g00IYS1uQ1>Q1O!sR$t!~c'!u7%!s7$S1vQ1tO3!#5p+t!t<$!sO'vQ1@O3!#68$j!t@,J!t@-I!sD%!#8w%J3S1wg00JSS1x!v,$K?S1yQ!s3'_S1zQ12!#6x${g00L=S1|Q12!sE$L[S1}g00M?S1~!s;'MjS20g00NIS21Q21g00NiS22g00OIS2!~r&P4S24!tU$7O2S25g00PWS26g00Q>S27Q12Q!s<$QaS28!vt'S29O3O4g00RDS2:O7g00RdQ!tK&Q22O2S2;g00SFf0f2Q1rg00T8S2<g00TXS2=!vJ%!s6$U8f0f2O2Q2=O3dg00U!{=&f1O3O4S2>i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!yO$CS2?!|-+f0Q15f0!y0%3!}j$CS2@f0Q1\fEfDO2S2AO1i2D7__arith!sx$Di2E3z16!s3$Ei2F3H!s3&Fi2G3Hf0!s3$GQ1_f@Q1w!u|$!yc$VCS2Bf@O1O6!}X+Q1]Q1c!#6|?^!sp&`Q1a!sR6!#6e+ei2H2HM!u`$Hi2I3Hm!s3%Ii2J3Hm!|K%Ji2K4Hbud!s4$Ki2L3Hmn!s3$Li2M2H!#4_$Mi2N5Hexit!s5$Ni2O3Hnl!s3$Oi2P3Hmc!s3$Pi2Q2H!sg%Qi2R3Hn!s?%Ri2S2H!s2%Si2T6Hlen15!s6$Ti2U6Hguar!tU%U!s+$!wk%2!s+$3!s+$4!s+$!sZ%6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<Q10Q1b!#6kgWkS2CfEO1!#6o6XJS2DfHfGO2Q2<Q1rQ2<f0O2S2E!{2%Q2DfIfHO2f0O!s6$!s<+KfJ!s<&!xs+2<Q11f1fE!s0%g00XgS2FQ2DQ!#7$$g00YES2GfIQ14fMQ15fK!#7M,2HO2S2IO2S2JO2S2KQ1]fOfMfLQ2HfJQ2I!sn$fFfEO:!sB0I!sB$@!tF$2Q2G!s5%O2S2L!t-$I!#B#&!#Ah'S2M!sT'J!sI-!#?S$2NO1S2O!s>$:O1S2Pn010!s#$20000!s41S2Q!sq'LQ1Z!s}-ZQ1T!s`AR!vI%!vA&FO2S2Sg00YbS2TfEfI!#@G%Ef!v4$UQ1gO2!wO&1g00[AS2VQ!vo%@O2O1S2WQ2T!s{'!sA%fJ!s@%XQ!sz,2U!#Ef,3fE!tf3Yg00[_S2Z!tO%Q2YQ2ZO2!s[/!tS+]<S2[Q1g!w01!vh&\O1S2]O1S2^O2S2_!tR$g00]YS2`!uT'Q2`!t&3!sL%_8S2a!sL,a!sL1!vy?!s401O:!s61!s41!#FN$5Q2AQ1_fDQ1`!uR$yg00`YS2bO1f1Q1wQ2bO1!s@%!s1&KQ1a!z_8O9g00b:S2cQ2b!sY0Sg00bWS2dQ2bg00c6S2eQ1RfI!vM%fQ1RQ1gO1S2g!w%&!s`'W!s40Xg00dWS2h!t/$fQ!s/$g00e7S2i!sw&!#AC&g!vS-!~e$!uA%O3O3!s^%Q!sY,2g!sG/!vr1!tO0_!tA+fXS2jQ2gO!vC+!s~'g00h9S2k!sC2!w~M!v~0!~C+QQ2RO9!sn2!xB2!#9D&i2V5E!#8N$112Vf1!#4p+J!|c%lQ2=O3Q!#EO42A!y'%!#EF$pB012>Q!#E<-2HfJO2S2mO1S2nQ2CfN!v~%?!#AY%2m!#;C%mfNO1!wL-2S2oQ!#E8,Q1m!s\$nQ2nQ1oQ2mO1Q!#DiDQ1qQ2mQ2m!#DL%2mO2O<!tW&!sZ$5f0!#6_-p!sd%S2q!tb&!t5&0!t5,2C!t&$mQ2qg00iZS2rfN!u8+!#E[$!sa%2O<O<f8O4Q2og00j>S2sfOO1!#S]&mfO!v,%!#Ew,M!t\/tfLO2S2uO2Q!#Eu-!s7%!#Eu,2uO2S2vQ2u!#Eu,2u!#Eu-2!#Eu9N!t>/wfMO2S2xO2S2y!s\$?Q!#A`&IfHO2O1!#AR$!#AK$!#AD&W4cstr!s4$W!#AK+C!#AK+Q2BfC!#AF/fDfCO2S2z!yX$z!sV&`!{i+!#@y&!wU$V!zQ'lg00jcS2{O3!xb'>!zm,1!#=/$|Q!sF%?f1f!y_$}!#Tq%2~!#X+$1O2S30!s^,!#H0$31!s^$S3!#Ws%Q32Q1?f2f3O2S3!#R:%g00kC!t7%f1n20!|`'1!}Q$000i2X1y!u'$X!zF'!yK%~!|m$X!s+$?f0fLfKf1!tu%KfLO2fAfL!|J,2uO1S34Q2CfP!|@'2v!|8&P!|8235!|8934!|8$u!|8Mu!yK$!|8%u!|8'PO1Q!{u%P!{uBQ2rfP!tp+!{p'P!{p+:O4Q35Q2sfQ!{k/Q!{k4O!zS-36fNO2S37!{k2!s7%!{k-37O2S38Q37!{k-37!{k/38!{k9P!t>/9fOO2S3:O2S3;!vO'!ua%hQ1xg00kcS3<g00lOS3!#_:%m8S3>!v,&2CQ1cO1O1S3?O2S3@Q!sL$Q!sG+!sD$2S3A!s9&1cO2S3BO3S3CO3g00maS3DO2S3E!tB%Q3<Q!t8'nMS3F!s1%o6!s-&W!u3+G!t4,3?O1S3HO2S3IO3!tR'@Q!t7%JO3Q3D!#:i$1x!#;2%!#Q3'105S3K!sW$!s+$!#Q?$!{p$Lf2g010SS3M!~<%4f1Q!s2+Q!#QW'111S3N!#P,+0Q21!s%$2Q1}!s=82!#4W$5g011US3OQ!#Q[%I!uT+PO4Q2:O7S3Qg012<S3RQ21O1Q!t7:!tNW3Pg012^S3SQ25!t>&Q!t6'!u0A!t}%JO2S3TQ26Q29!t~+UO8Q!t{B!t&A9Q3Og013ES3V!vE%Q3TO3!to3!t&\Q3T!sr2g013hS3W!sw[!v\+S3XQ3QO7O8!s$%Q2;Q2>!#U-$!#Tz$!#Tq$pB012Ci2Y4__x!#P+$Yi2Z4__x!#?C$ZQ!}A+30Q1O!#7`&Y!#U?%4!~<$S3Z!#7h%!#3h%Ff2f4!~R%?Q1@f5O2S3[!#h-+4O2S3\Q1?f4!sB%]!#iG&!s+812C!s+$Y!s+$Zf0fNfRfQf5f@fDfEO7!#;i4!#;a-O!#jw0NfLO2S3^!tl%3^Q!#jo$!#8Y,xO1S3_Q2C!#6#&?Q2y!#8Y%Q!#8Y2`!#8Y9_Q1o!sq$!#8YJxQ2x!#8Y&x!#8Y&Q!#8Y'Q!#8YEQ!tp+!#8Y&Q!#8Y';O4Q3`Q2sfR!#8Y-R!#8Y,3:!#8@2:!#7o+;Q3:!#85-:!#85/;!#858Q!#85-afP!#_t%p-0p-!v-+!#88-14LQ3B!#6|,158S3b!s1&a!sS$ZO2S3cQ3B!#6b+b!s+$c!#71,HO1S3dO2S3e!sM,I!sP-@O3!s$%Q3D!te%!#7=&!#7;&Q!#764!x`$ff4Q!#71/!sM4!{F$gf3!sM-!sY-!#7Z+!#3C9g016JS3h!#6`8!~}ZSQ!#4u%!#bK$4!s+$\O2S3iQ!#bQ%!wq,jO3S3kQ3TO3S3l!#3\'mg016nS3n!t:7f6O6S3oO7!tqX3lQ3O!#7f-pQ!t5:7O6S3qO7!#7&a3TQ3OQ3i!t?+r!su_g017RS3s!vt$!vl%!ze$t!#:B&9!#tD$3uO2S3vO3S3w!ug$!sR%<O2S3x!#9Qg!#gr%Q3lO3!uX$v!#<AO!u9%3t!so-!x{$y!st&!ts'!#9QH!#9I$!#9A$i2[4__x!#bW$[i2\4__p!#bw$\i2]4__p!#9y$]!~}6!#mB/FQ15f!zn0z!#:5${O!}2$!#4Q&{Q1@O2f5!~=$33Q1?Q1YQ1Z!#9j$|!w=$!s;$5f3!s|&5!s|/}!#:c$f6!sM&YQ1ZQ15f4!sK/~O!x-%!#:^L!s+$[!s+$\!s+$]f0!#<>%1!#<>$4!s6-!te$S!t@-41fRO2O3fIfSfRfJf2f6f;f<O:!#;M@!u90E!#:c-!v#%!#dD$!#V?$Q2GfLQ14fPQ2wO2!sK$2<Q!#eY+!#dp$5fL!sn,fK!s^%MQ14fQQ36!s^%!#e|1!t3%!#RU$4!sV$OQ14fSQ3aO2O2S43!#fA9Q1]fVfTfSQ15fR!v-/4fQQ14fTQ44O2S45Q36fNfMfL!#eh$!s[%44fPQ45Q!#eh-!s5$O2S46Q!#eQ+G!sN$O2S47Q2OQ!#e>A48!s^&46!#e>+47!#e>E49Q!#e>'36!v-%:Q2TfLfP!#b=%LfPO2S4;!vj%!#cd%!#dq%P!#e4&4<!#e42PfQ!s@%=!su-4;!x`-3fL!t\3>Q!#e/'!s2$O!#e/5Q2[Q36Q2^O2S4?!t'$Q!#d`'L!#d`7LQ!#d['L!#d[m!z&$!vC'!s2$_fK!#dS'Q!#dN&a!xk,QQ!y/+O9Q!#d334:Q2d!s:$eQ1R!#S~$S4@Q1RQ36O1S4A!#d%04<!s40=!#c;%4@!#cD/PO!#cw&36!uo-!#cw>PO1Q4AO!#cwG4?!sa'jQ4AO!#cr3Q2k!s>2!#cmP!|H448Q49!#cm4O!#c_'^4Eac!$'7$^!#c^+!~R%tfL!#3#$NQ14fRQ39!#3#$S4BQ2=O3g0185Q42Q43!~_%!#\W&4!#zR$!s4'3!s4$O!#\x/!xH$O!sN17!s4+!#3N$1]fWfUfTQ41fRQ14fUQ41O2S4CQ39fO!y0$:!tr$!yo%M!s2%_fL!#xp$!sd/!sZ+!#xr+f!#]v+Q!#Fi$!t\/2GfSQ14fWQ15f!#oO,S4!#ES$!sQ%!#;1$!uM+G!#_G%4E!uA-f2f1O3S4F!#_J%4G!#8z&f0O3S4H!sd,!#Nk$4I!sd$S4J!#Nc%4J!sX&3f2O3S4K!#_P&18X!#_P>pB!#y:':S4L!t}&4G!x]$2!s+$:S4Mf0fUQ14fYQ15fW!ua/NO2S4O!#_k$!tO$UQ4O!xg$98fXfYO2g019XS4P!sF&XfYO3S4Qg01:8S4RQ4!#NO$!sG+YfZO3S4SQ4RQ4SO1Q1OfZf[O2!#<@'Zf[O3S4T!#jk$f\!u+$!#Q\&0fY!#;F$?f1Q15f^!t|/UO!$$]&\Q14f`f!xU$Q1Of`f3!sB+]Q!$9i+!$1c/a!sr/Vf4O2O1Q2CfdO!#kV&5fY!sR&b!sR/W!#@?$fX!tg%6fcO!#Qw0ef7O2S4!sF%Q4X!#Qw'!t_$bQ14ffQ15f8!s|/Y!u3'9ffO2i2_3Eeq!wz$_i2`3H15!s3$`!s+$V!s+$I!s+$!$7q$N!s+$O!s+$Q!s+$R!xw%!vk,\fX!vk']Q15f]!tM/Z!tn+[Q14f_f^!t^'_f_!w//!vk9`!sr/[f`!vk'c!vk-XQ1FQ4Vfa!v\$W!tX%bfb!v\2dfcO2S4\!v\&\!v\1a!w#$Q15fd!tA/]O2!zf$:Q!yV$!w#&e!sI/^O!}t%!sm$cf0!#qU&f0Q1<fZ!#kP&fbQ1<O3Q!$8%1f!sq/_ffO2S4`O1S4aQ2CfiO!#qz/4`O!#qz&i!#W5-S4bO2S4c!#W884aQ1oQ4`!#W8K4`Q4`!#VI%4`!#W8&iO!#W8&i!#;k$d!#W;Ai!tv+!#W;&!uE$O<S4e!$8F%4cQ2sfj!#W>-j!uG%f!#ht/h!ub/gfhO2S4hO!#J<0!s7%!#6K$j!s7'S4iQ4h!#We,4h!#We-4i!#We8i!t>/jfiO!#We'!vX'2!#gU1Q3F!s+$GQ3@O3Q3C!#fs3!#V\73f!#V'/!sC+L!s=/S4k!#V9C!#RRC26Q!#PwK!#Tv9!#TF95O6!tLBi!#RP,CO2S4!#VX&!#Tyd26!#Ty+!#gbI5Q!#h?-!#R+R!#Qn$!#Q]0!~>$1!~>&>f4Q1?f3!#3f03f4!#5M$3f3!#PB9!#P<6\f!#e2'4flfkO2S4mO2Q4mfhfkf5f7f<!#d5B!s+$_!u-$!s+%`!s+$V!s+$I!s+$!$:3$N!s+$O!s+$Q!s+$Rf[f0fNfMfKfJfIfEf?f>f3O?i2a1!#y$$af0O1Q4RQ4TO1!#542\!|V/nf[O2S4oO1S4pQ2Cf_!#541oO2S4q!#57%_!#eF14r!#549pQ1oQ4o!#54LoQ4o!#54&o!#54&_!#54'_!#eFE_!tp+!#51&!uB$O<O<fIO4Q4rQ2sf`!#5--`O!#vy/4Uf]O2S4sO2S4t!#4w0s!#4w2!sK$uQ4s!#4w-s!#4w/u!#4w'S4v!#4z/_!wJ/wf^O2S4xO2S4y!{$-!#4S$!#4Q2f!#sv-S4z!#cED:mS4{!#]SU5!~#$!#s{'4|O6!#4SCQ!~NO!t&+!~LKQ!~:/0!#HI$}g01;QS4~!#@8%2}!#p%$3O2S5!~,<f0faf`f5fDO4!}`Ai2b3Hn!|f%bf0O!#H\$12300021112a1!$R>$c2s!$FR$cQ1O!#Gh$f\f[fZ!#E3%!x_+51fXQ14f[Q5!s5$2Q15fV!sG/3fUfTfSfRfQfPfOfN!}z3Z!sT/4fYO2S55O1S56Q2Cf]!}z155!#@0']!}w257!}w956Q1oQ55!}wL55Q55!}0&55!}w']!}w+]!}wF]!tp+!}w'!u?$S58!}z$GO4S59Q57Q2sf^!}}/^!sM%:!~$&4oO2S5;!}v1o!}M,qQ4o!}k/o!}k0q!}k,5<!}k,4Zf\O2S5=O2S5>Q!}Y91{!#>PB3X!|/J!#z3$y!}3'5?!|0CS5!$9Q$A!v6'5f!#Ed-5A!#;$,!sU$Bf0f[fRO2!{fAQ!w:05:Q5;Q5<Q!uz,!u}5!#4CC!urH!#}~'P!#}~4!sfL3y!#jZ%3P!#jZ$5C!st+!#3zP!#Q]+!#e}%!s7&Q5AQ3zO2!v}1!#3l'[f^fQO3!w&~!w&;!#72J3yQ3OQ5C!v4PS5D!tg&30Q1?!u{'!uy5S5Ef0f_f^fB!u|CfJ!u~D!|~=!#:iE!$-N+!|WBF!t:$!#9[%0!$XC'5Gf0Q14f`Q4UO2S5H!$=e6!xE01OfZQ51O2!#7f2[!}P/IfZO2S5JO1S5KQ2C!#4~$!#7f,JO2S5L!#7i%^!#7i2M!#7i9KQ1oQ5J!#7iLJQ5J!#7i&J!#7i&^!#7i'^!#7iE^!tp+!#7i&^!#Bb'HO4Q5MQ2s!#C'$!#7c&_!#Bb,5=O!#PN0!s7%!x2$5>Q5!#bI+?Q5=!#7]-5>!#PC+4uQ!|E,!#A~:4kf1Q3fO4S5N!#O,b3S!#}_/!$U>&2S5O!#3{%P!#yDf5OQ3S!$3o4!#9ab3y!$6k/!#N:R!w/-Of2Q5AO2Q5!#M7%f!z_$Q!#G_&5f3!{^/R!#\O,!#N5@f0f`f_f\f5f6fSO6!},ApB0!#dp$;nS5S!}-,54!#BO%TO1S5Uf]!|s0TO2S5V!#?\'!|c:UQ5V!|^KTQ5T!|^'TO2O<!#@p+58O<!#5C3!#KN+nQ5IO2S5W!{u3WO!#KL05WO2S5XQ5W!|$/W!|$0X!#YE54ZQ4nO2S5YO2S5!x2$4tQ4vQ4y!$20'!#~76!#YX=!$1c'dO1S5[O2S5\O3S5]!sP'e!$1o,BO3S5^O3S5_!#Z2I!#L`$f!s634!$1[%5O2S5`O4!#ZN05!#M@,5a!#ZND!$1\P3q!#9lA!$B^':!{W%bQ26!$1o6NO2S5c!#31%dQ3iO3S5e!#Z,,!$19U5e!$1905f!#[q:8O6S5gO7S5h!#3[E!v@Q!t@99O6S5i!#Q4G!vK$5dQ3kO3S5j!uD+kO7S5l!v8Yj!v80!ts;:O6S5m!#^Mc5b!#B</!#_A`iQ3SQ5c!srkO!sr,S5n!su,QO8S5o!$2sT!s+$[i2d4__x!$nL$!$nv$\!s+$]i2e4__p!#kR$ei2f4__p!$3I$f!#3z>1uQ1>f5!#Bq%4Q1FQ5R!#9R$pO3S5q!#5Q+p!$+s$5rf6O2S5s!#6?&f8!#aH+FQ3~Q5RO2S5tO3S5uO2S5v!sh'!$z4$!%0/$Q1?f6!sQ$Q1Of5!$3B%f6f7O2S5wQ1?!s;%S5x!#:Y$S5y!#:n7!$3ABd!s+$!$3G%!s+$e!s+$f!#v9'3Q1@O3S5z!$66+4VQ4[O2S5{O2Q40!s?/f`O2S5|O2S5}f1faf`Q1mfdO1f3f2f4f6f7fDO!xC%Di2g3z1!#c7$gi2h3H!s3&h!#<P:O4!$vW$!#K~F!#Bb=!s+&gf2!#7N-~f1Q3LO4S60!#PU`!$;:'!#3K$CQ5O!$DQ$!$Nl,S61!#PcI!st5PO3S62!sw2!|>U!vG1?Q!$e&$FQ5Af!$6r$3O2S6!$;7$5!z~&z!z~%64!$;j$!yxAf0fUf^f_fVfHO5!xb%!xH;fBOJi2i3Hl!$~W$i!s+$_i2j1H!s1$j!u'$_i2k4Ema!%,i$k!$$7$!$$5'10121!$$5&212^!sL$^Q!$+:%B!$b@$5S!#@Y&mQ1RfOO1O1S65fOO3S66!#@u-fOO2S67fOO3Q1l!vH'3!wq%!#BY-!s9+!$CK$<YQ4HO!$?|$!$b-%S68Q65Q67!#L7&!w?+m!s%$!ss-!s1-0!#L>+0O1O2!sr'9!u/&!sv'!#DCCfOfO!sr%!uJ%:O<O<!s;$6:O<!#P4/44fQO2S6;O1S6<Q2CfU!#O}06;O!#`e&U!#Oz16=!#F=86<Q1oQ6;!#OzK6;Q6;!us&6;!#Oz&UO!#Oz&U!#OzEU!tp+!vb'U!#Oz'?O4Q6=Q2sfV!#Oz-V!#Oz+fQ!#G&0!s6%!y2-!vC$>fQ!#G#+fQ!#F~-6>!#F~1fRO!ui%!#H=&53fUO2S6?!t81Q!s7%!t9,!s7$S6!s-$!#H<+6?!t<0@!#H<6NfV!#zL+!#G{E!#GQ-!#H51AO3Q3B!$RK,!sc35\!sZ4e!sZ&S6A!s[46A!$cN3!#HQDgO4S6B!#H80!#HL$!#H0s4|!$Q:ZP!#Cm0!#[gF!#GT'6C!#D#F!$`k]!#J9$:O2S6D!tp'5g!tAE!#C,-!#C|VPQ26Q!tA,!sr'4|!#CtZ!s+$!#Cl/!#CJ@4}!}]+1!|G-!%8o$!|F&>Q3[f7O2Q3]!#Cz&f7O3S6E!s5+5!%Fm?!#BGI!#}^%4fZfXO2S6FQ1CO2!#3n%VO2Q6FfYfXfVf3f4f;f<fHO;!#<-,g!s+$!#A\=Q66Q4:Q!$N'/DQ39fN!%4_4Q44fP!$ME21]fZfXfWQ53fTQ14fXQ53O2S6GQ!$Lj-!s5$O2S6H!$Lj/TQ6GO2S6I!$LjE6J!s^&6H!$Lj+6I!$LjE6K!sT$1f1Q2TfPfT!$BQ%PfTO2S6LQ41!$L_3TQ!$L_%6M!$L_2TfU!s@%N!su-6!$QQ,O3f!uA2S6O!$L_+!s2$O!$L_941!$L_$6P!t'$!$L_+P!$L_7P!$L_+P!$L__fOO!$E`&P!s2%_fOQ1`!$L&3f1!$L%/T!#AK$QQ1RQ4!s1$R!$L%06M!s40N!$JJ%6Q!$KN/TO!$L%&4!#>g-!$L%>TO1Q6RO!$L%G6P!$L%+6RO!$L%7!s>1!$L%P!{i-!{_%6JQ6KO9O3!#@~$O3i2l4Emi!%P:$l!%0S,Q3a!#BH$S!$Hd8|!s=%3Y!#N~%6TQ1O!#FM$!sI&31!$H@$6U!sI%Q6U!$2Q$!#rP'g01=7!$H:J!tP&6T!ty$!$H7%f0Q41fQ!$Gs$O!s2$O2Q1dQ1y!#7p%c!s^$`!y30!#B[%RQ15fT!#e/,6VO1S6WO3S6XO1S6Y!$La%[fYfXQ4NfUQ4O!#3F/!s5$O2S6Z!#3F/UQ4!vZ$[!#3FD!#37&Z!#3C,[!#3CDO9S6\O1S6]!#?[%2O1!#5T/\fZ!$KB$X!uW/^fVQ14fZQ6!~'$_!#5c0_!uC&`!uC0VQ6_O2S6a!#5cFb!u:'`!uF-a!#5cFcQ2TfRfV!~L&RfVO2S6dQ4DO2O3O:!#F-$e!sE+!s5$fQ1_fQf0!{3'm1!%Ix$m!xr0!%8O$m!xi+S6gQ6W!vW4!t'%!sz&!yP%f0!xq&!vm%!v^$!vT%6bQ6cO9O1S6h!#<m$!$Fi%!tI%2fU!tC$!t#;!tc%f0Q1RQ4D!~P$!sn2>!%:W&5Q1_fP!sW&U!u/$S6i!#5a$PQ6]!#GG%!t:2!%:z-fCfUQ1f!sH'gfU!#;q+jQ1@fUO2fUO3S6j!#P5G68Q6g!s?0ofUO1S6k!#LB+!#@M'!#P,=!#Om$UO1Q6k!#OmIUfU!#Om%UO2S6lO<O<!s;$6l!$Gl%6j!#Ot/51!#@1$mO1S6nQ2Cf\!#Ot1!%=a+\!#Ot2!%=a96nQ1oQ6!%=aL6mQ6!%=a&6!%=a'\!#Ot'\!#OtE\!tp+!#Ot&\!#Ot'FO4Q6oQ2s!$1|$!#Ot&]!#Ot+Q5JO!#oy1!s7$!xs$5LQ5J!#on-J!#on/L!#E8+4q!tJ$sQ1@fZ!sw1f!$R;'!yk&ZO2S6pfZO3S6!#bG'fZ!#O[/p!#Pq2[O2S6r!#OVJ!#p2/BO3S6s!#OC93I!$KL6S6tO3S6u!#Nu8!#N{15`O4f5Q3gO4f1Q!#o|t!#LlC!%27/qO7S6v!srY5!#oH06w!#qEI2N!#9<$x!#{>0!#lXb!sv&5!#kdI!ui:5g!#mfAcQ3OQ!$N',S6y!t9D!${T_!#R{%!#mA+6z!su,!#Tf9X!x%ES!%$7,9Q3u!#:p${O2S6|!wY,8O8O8S6}!#QQ~!~\/0!$yY$!~D&!%c<$Q3Z!#6F$~!~N%f5f1O3S70!#mn%?f5!$O~&3]Q6E!#Qw$Q1Of5Q6{O2!$yE?!#QgOS71!$PJ-af_O2S7!$QG+1f]O3f1Q72f`f_f]f2f7fBfCfOO<!#QnLi2n5Hcur!#f;$nO!$_Y-\fQfUO2S73!#9s$73!$|t%OO2!#Tk&!sQ%6d!sH%6d!sH&!%2N%!#6Y$\Q1]f]f[fZQ51fWQ52!#CJ/5!%ij%74!#CJ/WQ52O2S75!#CJE76!s^&74!#CJ+75!#CJE77Q2TfSfW!#C'%SfWO2S78Q53!#CJ%RO!#O4&SfRO2S79!#@n%R!#@n%WQ1RQ53O1S7!%5~%_fR!#Bb%!ul476Q77O9S7;!#L=%!$n?%!w8'T!$eb'Q1\fUfYO2!vq&S!s>%!#B?'\Q2TfVf!#Ri%fVfZO2Q51O2O3S7<!x#%=Q1_fU!tZ&`f^f]Q4nfZQ14f^!$+C$7>!wR0!s5$O2S7?!wR0ZQ7>O2S7@!wRGA!wF'?!wR-@!wRG!%k?'!uZ$3!#ED%!uU$WfV!wN&_fV!w?&[!w?$4O1!w<'V!u`&af_f^Q4Z!$i%%Q4ZO2S7C!u`1C!u`&D!u`0[Q7CO2S7E!#LuK7D!u]-E!#LuFO1O2S7FO!{E$G!#Gb5\fVfU!uI%U!ub&Z!ub$1!ub%!v?-!#sH$7FO2Q!sq/!#G_&!#J`$ZO1O1S7HfZO3Q6q!#GWJ7H!#GW1ZO1S7I!#GWVZO1Q7I!#GWIZfZ!#GW%!w~$JO<O<!s;$7J!%R8$S7K!u=$!#GZ&4sO1S7LQ2Cfa!#GP&4u!#GH%a!#GH17!$A:97LQ1o!sq$!#GHI4sQ4s!$\v&s!#GH&aO!#GH&a!#GHEa!tp+!#GH&a!#GH'KO4S7NQ7MQ2sfb!#GK-b!yX%O!$8T,[!#8m$PO2S7Q!#G[/7PO!#o@0!sK%RQ7P!#Gf,7P!#Fc-7R!#Fc'S7S!$96&|O2S7T!so$sQ1@!t@%U!#<A/_!t:1!sI%Vf_!#qg,_!t70V!t7-W!s[&`O2S7XQ1!#=M-!$]v=L!#FT,!#}mF!#}s'PO3Q5OO3Q26!s<,!$Oh'!$##$!#Cg&!#?uKS7Y!u,-!}Y&!}\$f1O2f!}r$5f0Q15!%^r$O!%{o'!#>S-S7Zf0Q1_f]!#5%%hfffeQ4]!$xt&4]O2S7[!#5%0[!#5%%\!#5%/bQ7[O2S7]!#7cF^!#4x&\!#5+,]!#7cF_!#5/&`!u-%!#4f$b!}V$V!#7J&\f^f!u0$a!$OG/!#@3;i2o3Hf!$Vt$o!#@1$Q7=g01=WfV!#<H$UQ!~l%!|907OQ7QQ7SQ!zn%7UQ7WQ!yj,!$Z%^3X!$YTC7b!t4$!$YT%f1!$YD17cf0!v%%bO2S7df9!$YN/!#C8@!u|+!ukO!#G29!#4@$!#Q+1!%_A,2CQ5[O1S7eO1S7fO1S7gO2!sO07fO2S7h!s:1eO2S7iQ3J!#zY,S7j!t9&7jQ!%^G5!#Q~55`!$vC/7kf!%N'07O2f7!sG/l!%NT96O2S7m!%NH-S7n!sa/!#zjsmQ5i!#zj<3pQ!$>le!#Rr$3w!#Ni&7o!$?c`CQ3S!#S?&KO2S7p!#R<I!#y|@!%Ju03vQ3j!$6X'!$zn&S7q!#R6~!tU0!$Gm$]O2S7r!tU2!wUa!uV+!%N>%7r!s}g7pQ!$|j+TO2S7s!#VsJ!vEWi!$V5/S7t!t4+!$#RE!$Un,!s]I!#<d'5CO!%Pt8!s$,!#UhXi2p4__x!&4W$pi2q4__x!&4_$q!s+$!#V+@!s%%!#ba-pO2S7uf7!#@^$5rf8!#Nn%f1!#Ng%6!s7%OQ5R!%PO04YO!%UH%7vQ5w!s?+f;!s>&!s8$5f;!$a/%9!#F6+!t4%f!sJ%f;!xx$Q1Of;f!%`7'f:Q1@O3S7w!#tj%!ss%9Q!&Qj$<!#W@E!#WXZp!s+$q!#Wd-f0Q5z!tg&3Q1FQ4^fdO2O3f[f\f_fefdfaQ7df4f8f=fFfHfMfNfQfSOB!#;R~12Q5@Q5Bf0fafX!#<fTO7O6!#Wx%!#SV,!#SL$7AQ7BQ7<O:fUO2f_!sF;fUQ6V!$wX$!#@JR!#G,2!#:_$!#F}I9!$5;0!|^:!#K,&@O2f!#[\$DS7x!v@M!#BmU!#?n-!%w,'E!#>d-S7y!uk+!$eZa!#;}%T!#6D~TQ!%u%T5O!$9M07zO8S7{!#:2`!$ut05O!#L?'S7|!t$f5O!uYP!$vk29!t]-}!#86&S7~!$gwW?!&Kl%1Of3f1O2Q5z!#5_,@!%tJ$!#Y3$3\!s:+Q3~!{Q$O2S8!#5YMf0fefafdfHfSfWfX!%7%/!#4cwDQ5E!tD$dfH!#MRH!t</fM!t>SFQ5Gf0Q7[!$tg/!uQI1Of]Q4nO2!#\w2[O1O1S81f[!#}d'6rf[O3S82!#]+J8!s?1of[O1S83O!#]+U[O1Q83!#]+I[f[!#]+%[O2S84O<O<!s;$84!%vc$S85Q8!$wd,4xO1S86Q2C!#ZO$Q1?Q4!%yD&bO!#]+08!%0'986Q1o!sq$!#]+JxQ4!%yD&4!%yD'bO!#]+&b!#]+Eb!tp+!#]+&b!#]+'LO4S88Q87Q2sfcO!#]+,!&08$89!#}T&|O2S8:!#At%5}!#[8&TQ5|!#}O-|!#[V/T!#[V+8;!$M+,WfaO2S8<O2S8=!tc$s!#[q&8>!#\q/`!ss,Xf`!#\g,`!t70!$oP+S8!$&6%!t1%!%/@$!#<Wa!#7p-!#<W<!|$%!$Ol$!#<Z'8A!|xM!$tl$Q!$tg'5YO1S8B!uz%?Q5ZQ!%?_+!yt8B!sJ$!$tQHYQ5Y!$tQ&YO2O<!$a_$`!y>/!t:$O<!#3s9!#c5,Q4wO2S8CO!#H,0!s7%!v6%j!s7'S8DQ8C!yJ-8C!x9/8DQ!$SM15{O2!y:+Q8<!t33<!sb,=Q8<!t$/<!t$0=Q1!%P+6c!$9V,8EfbO2S8FO2S8G!tD+fa!tC1!s6%!s|%@fa!zU-a!t@0!$Ui2!t'%H!$vg-!wm'!#Ao1!$,77JO3S8I!$,735_!$,+28J!#Z%?!#Z/'!$u|,!s202!$,;~!$,;C!$uW'S8K!sVB!$vf'KO1S8LO2S8MQ26!si,O7S8N!$'8;fQ!&#hH!uYQ5gQ5k!#[v<5iQ!$VcH!#B\F!%H2'8O!su`8MQ!$t[-S8P!su+!$rn\!s+$!$'M0B012e!$rM@Q7uQ!$r7&5r!%~5%!$VC$7Q5u!s?$f8Q40!#TY%Q1@f3O2S8QQ1?f7Q3~O2Q!$qDl!#}f%FQ15f!&WU,S8RQ4_O2S8S!~Q&!#4<$SO2Q5zf3fgffQ!%^?$f5!$q-%8fJO=!#8g$i2r3z18!s3$ri2s3H!s3&s!#8~LO4Q7?Q2!%tq$!s/$!#|Q$!&`v'Gf\Q5HO2!#l_DQ1TO2f0Q!#A'$!#>P/89Q8:Q8;Q!#=@$8>Q8?Q!#<Fe3tQ3OQ!#^>+!#Qw>Z!tn&!vZ%S8T!vCMQ7E!vA'!$O^$FQ2DQ!%Wd$f0O2!&Qj&!v]&1!vJ7!#`9$8U!y#$^f0!sq0!%<s%8VQ2=!su+!#GO0]!#GO$Wf]!$F51]O2f]O3S8X!#GVKW!#GV1]O1S8Y!#GVV]O1Q8Y!#GVI]f]!#GV%]O2S8ZO<O<!s;$8ZO<f=O4S8[Q8X!#GV+5|O1S8\Q!%p9-7!$[g$mfd!#GV2]!#@`9\Q1o!sq$!#@eJ|Q5|!#@e&|!#GV&dO!#GV&d!#GVEd!tp+!#A>&d!#GV'NO4S8^Q8]Q2sfe!#GV-e!~s%_!#@5&FO2S8`!#@80F!#>X+GQ8F!#@8-F!#>v/G!#FM,a!#G^,]fc!s;%!#tA$s!#?9'c!#@+/b!sp,HfbO3S8d!#@/'b!t70H!t7-e!zS&cO2S8f!sE$!|vN!wP$^!|$,8VQ2{!{v'!y2%!vW08_Q8`Q8aQ!uB%8cQ8eQ!tE%!#3]_7s!#3]LT!#3]1g!ueSi2t1bn0112t00020101f=!#Si%t!s>1!s:%g01?;!#{2&TfH!#xGf!$It:f!$Ib%S8hf!$r-83!$J1'!#v9+S8i!#CwY!$IC<!$HnI9!$Hn&8j!$Hn3S8k!#@n`j!$Hq/S8l!su+!$E9jQ!$C%0ffdO2S8m!|{'f1fbO3f1Q8mfefdfbf2f7fGfHfT!$C%M!#[H&G!#eoZ12Q8J!yG9L!#|B/8nf1Q6B!%tYbyQ3S!$s}5!srW6D!~91!#fj{!#d746C!&\5D!$,+-!#Ip9?!vKEOQ3t!{^,!#HGY!x`1OQ2p!&-i$?f4!#ss'4!s9$!#e,'8Q!#:%%1@!#Gh$1?Q3~Q1ZO2!&FSTf0!#rs&f=fQfSfXO8!{IT>O9!#rjY\fO!$0R~!|_4!#:O2!%9uD!%92P3yQ!%8|eS8o!u+0!%8g&Q5AQ!%8]HS8pf0f[fdfef\fN!%8`/!xBIEOJO6i2u3Hf!%6[$u!s+$G!%8U<i2v1a!sd$v!$gm%c!u3$iQ6]O3O2g01@TS8qfP!s:+6Q6gf5O6Q6Yg01B<!$ez'WO2O6!$vz+6XQ6\O3O1g01CkS8r!s8&2!%U}%l!s+$!%:U$l!#@h%6S!#@`$!$zP$!#Oa$O1Q!$}~-6M!$}w1!sQ$V!sQ&!$}|3!$O{8!se$!$|G$!s1%!sm&WfXO2O1S8s!$Q`,78!${j/S!$<{18t!${j+!s2$O!${j953!${j$8u!t'$!${j+S!${j7S!${j+S!${jO!$SN+79!$R~'!${V6!$y_+8s!$yG&eQ1RfWO1O1!$zT/WO!${/&53!${/IWO1Q7:O!${/G8u!${/+7:O!${/7!s>1!#Su?7;!$z`-w2Ez!|p$w!$z^+!x\$U!yK&S8v!$zL$2<Q1!$z`'Vf0O1!&E4,f!&|7$!}z%S8w!s<&0!#QJ%!s['1!s[&S8!%KA%Q8x!sQ&2!sg-g01ESf0O1!$zx=tQ2<Q8w!u2$tf0!$ZG$1@O2S8yf1O2S8z!tF&8yQ!&~{64E!s=%4RQ4FO1!u1'{!s7$HO!v+'4I!&~a$8|!u$'|!sH$K!sY'g01F4!$|wC!&~X08{!u-$!&~X+Y!$B}$3S8}Q4R!#C<%YQ1@O3S8~O!}9'Zf[!~R4!s@%[f\!~A+!~]2]f^!~\8dfbfaQ4[f^Q14fb!%NU$90Q!$I@-!s5$O2S91!$I@/^Q90O2S92!$I@E9!t_%2Q91!#[f+9!#[_ES94!#41'!%1]$Zf^!~S&Zf^O2S9!&^j,O3S96fZ!si37!#4-+!s2$!#300O:!$]n$!sz&YO2S98Q1_fY!~u;!~g-^!~g4^!~g+4Z!~gJ!sY&4ZO1S99!~o>1a!ww/!wm%93Q94O9S9:!~1/x2E!$5^$x!~12\f]!~0$9;Q!'7C'!%'q3!uW-]!uW4]!uW,n!uW/S9<!uZ1S9=O1S9>!$PC%cfaf`Q4wf]Q14fa!#qj$9?!z%1?!z%&@!z%0]Q9?O2S9A!$^FK9@!y~-A!$^FFS9BO1S9C!%+=9!w>9Q2TQ96!yu-6!yu:S9DQ15Q!yo&!%&N$S9E!%%%/!wM'h!~|$W!s/&2ZQ1!'5e%3S9F!tm4!t#0!%&S-9:O1S9G!#YU%9H!%&=1]!uR$!si;!tK%f0Q!t@$!sl'!%&87X!sR&]!sR$S9IO2!s=%9CO2S9JO2!t85f0O2S9K!%&>'Kf]!#ZCP!%lQP7iO3S9L!%K-,BO3S9M!#ty&6tO3S9N!#Gg'!#W&D!#UeD!#U8,!sH:!&:996CO6S9O!#Uv/S9PO!$t6}6~Q7!%`=&2!#9g$9QQ!&9O&S9RQ1>f9Q1?f6!$sv%S9SQ5x!sY&5f8O3S9T!#O$'f6O2S9UQ1Of6!$t7J!#p%OS9V!#X:-ifgO2S9!%sj'f1feO3f1Q9Wfhfgfef2f7f;fJfKfW!#oi&!#JUE!&F'$!$t62Yf]O2S9!&XG%9X!$G^%WO2S9!&Zg%!sT'95!sK&5!sK&XO2S9!%'o,\Q1]fefcfbQ4Vf_Q14fcQ4VO2S9!$_509!$_5%9!$_50_Q9[O2S9!$_5F9!$_5&9!$_5,9!$_5F9_Q2TQ2Tf[f_!#;o%[!$e4$!#<h-`!#5^,`!#5^6Z!#<U'[fZO2S9!#I5$_fZ!#3I%_Q9!#hd%_fZ!#9,%!v;-!v1%9^Q9!$`m&9bO!$tc3\f`!#w@'\f]!$%b$!wC$!vH$cO2fP!tx$!#p30bO1O1S9dfbO3Q8d!#owJ9d!s?0ofbO1S9eO!#owUbO1Q9e!#owIbfb!#ow%bO2S9fO<O<!s;$9fO<fBO4S9g!u=$!%`#-_feO2S9hO1S9iQ!&Zp49hO2Q4!sw$j!#ox89iQ1oQ9hO!#oxJ9hQ9h!#o1%9hO!&Z\,4dQ4eO<fSO4S9kQ9jQ!&Ys%!&Yd-4g!~9%lO2S9m!#o5/9l!|U,j!s7'S9nQ9l!#o@,9l!#n/-9n!#n/+9o!#o@,jfhO2S9pO2S9!%6a,!tJ$r!#oC/g!tD1!sI%sfgO3S9t!tE'fg!tD0s!tD-u!s^&!t>$v!sn$!#n-A!%ZK]!%-f&8LO1S9wO2S9!$\M'!sf@9xQ3SQ!%/6,!#o/<!#5B'wO2Q1OQ9w!#8A%!#o?'9y!#6j@S9z!s/$!$C8'!sy'!#3J$OQ2Z!sy&S9{eO!#740^!sL$S9|!{/%9|!~K&\O!%+E11\f_!sR&}!sR&}!sR&!%CI%!#79,jfhfgQ4_fdQ14fh!$&I$9~!#790!$H{$S:0!#79/dQ9~O2S:1!#79E:!'gC$2Q:!$%n,:!#~C7S:!#J+1S:!#M1$Tf`fd!#6V%`fdO!#7<0:5!#7<+!s2$O!#7<2_O!#7<&`!s2+_f_!#79%d!#79,_!#79%!v;-!v1%:2Q:4!&t2'!#761a!tC$O!#77&b!tR&!w?$!#7P%!%+u/Q2Tfcfg!tb&c!}#%!uH/!#H>,:!#H>4S:7!#yw$_fb!t~&mfkfjQ4jfgQ14fkQ4jO2S:8!x;0!s5$O2S:9!x;0gQ:8O2S::!x;G;!x/'9!x;-:!#<NE:<!%,B<d!&q/$!w[$c!w[&h!w[-c!u[&nflfkQ15fj!v+,S:=fhQ14flQ:=O2S:!%0-0:!%0-%:!%0-0hQ:>O2S:@!#N+K:!%0',:!%0'E!yA/!#Jp&!#<|0gO1O1S:AfgO3Q9t!#<|J:A!#<|1gO1S:B!#<|VgO1Q:B!#<|Igfg!#<|%gO2S:CO<O<!s;$:C!&Tn%:D!u=$!&G30k!wq/Ef!zU$FO1S:GQ2Cfn!#=30:FO2S:H!xy$mfnO!$-A0:I!#=G8:GQ1oQ:F!#=GK:FQ:F!#=G%:F!#=G&nO!$-A&n!$-AEn!tp+!$-A&!uB$!v4$XO4S:JQ:IQ2sfoO!$-A,o!u~%K!#><+15fm!vA/LflO2S:MO2S:N!#>K/:MO!#>K0!sK%OQ:M!#>K,:M!#=,-:O!#=,+:P!$Gz/!#X#,S:QfmO2S:RO2S:S!t0$sQ1@!tY%T!#>Z/!#?x1!sI%Uf!#?v,f!#?u/:U!tP-V!s[&!t;$W!#RBJ7i!$H8,!%v6'BO3S:X!%vh;!%wD+AQ!sM/!${P<!$'J-Lf5!$'O1!%vB&O4S:Y!$'E~!$'E>;O2S:Z!$'@4:[!#~4_!sy&!$'@':\!suC9!$FIC!%Lgf!%L:,!&iZ\!#D<'O6!$u4d!s+$!#VfE9RQ!#V<$9T!#;2%6Q9wO3!#Vo'!#V&p!#V#-sfqO2S:]O!#V#+oO3S:^f1Q:]frfqfof2f7fEfTfUfaO=S:_!#FD$!#FA@!#F>/!#l''gQ2ZO3O1S:`eS:aQ:`!#;-2h!#;-$bfh!#k_'9vfhO3S:c!#;;Kb!#;;1hO1S:d!#;;VhO1Q:d!#;;Ihf!#O?%fhO2S:eO<O<!s;$:e!&XC$S:fQ:c!#;;2l!#6Z-gfkO2S:!u$$iQ2C!#8S$!#;;,!t%$j!#;;%o!#;;2k!#;;9iQ1oQ:!#Q\L:hQ:!#Q\&:!#Q\'o!#;;'o!#;;Eo!tp+!#;;&o!#;;'YO4S:lQ:kQ2sfp!#;;-p!u~%m!#;;%!#9\$n!#:z0R!#9#+SQ:R!#:o-R!#9E/S!#9E,o!#:o/o!w;/pfnO2S:!{q$!tz%s!#9o's!#:o/!$8L'Q:Wfm!#:e,m!tF0W!tF-t!#:e%!t1$u!#:eD8I!%6P$:v!s:&:v!$[P,:w!#:%>7k!$>;1:x!$[4~!$[48!&K[+qO!&QhYc!${R05g!$YUF!%5xD!#8fV5c!$xG0:y!&{BD!%5FO!$98F!%6H':zO8O8S:{!#:6jS:|!%_1D3O2S:}!%_4,3!#M>%~!%/u&?f1Q3|!#9<'5!{f$S;0!#:a'!~?$!'WL&7!#4c-!%0&$5xQ1?Q3}!%0P$;1!#j7k;2f0Q!'Yo+fpO3fjfpfsfrQ1\flfpO2f2f>fFfTfV!$C@T!uO$!#QO%hO!#T$,!%2R%!#:}0!'<J$;3fi!$V81iO2S;4fiO3S;5!#;/J;3!#;/1iO1S;6!#;/ViO1Q;6!#;/Iifi!#;/%!u,$7O<O<!s;$;7!'00%;5!#;++:MO1S;8Q2C!#8'$Q1?Q:O!#:`%p!#:`1;9!#:`8;8Q1o!sq$!#:`JMQ:M!#:`&M!#:`&p!#:`'p!#:`Ep!tp+!#:`&p!#:`'ZO4Q;9Q2sfq!#:]-qO!%u8+:qO2S;:!#:Z0q!#8t+rQ:q!#:Z-q!#9:/r!#9:+;;!#:Z/p!vP,foO2S;!|A$!$vv,nO2S;!$vv0n!t#,ufn!#:W,n!tC0!'3n,;!$vv&!t1$@!sE$|Q!|]3qO3S;AfkfqftfsQ1\fmQ2Z!|a$:fGfUfW!|a_e!#]d1!|b&!%_1,ffeO2S;BQ1_fe!#[T%j!#[T%O!|Q,!%TD%_ff!#[d%qfofnQ:LfkQ14foQ:LO2S;!%a{0;!%a{%;!%a{0kQ;CO2S;!%a{L;!%a{,;!%a{L;FO!u]'gff!s2&_ff!u]&k!#^3&;F!#\$>j!#3y$Gfj!#3y1jO2S;HfjO3S;I!#3yKG!#3y1jO1S;J!#3yVjO1Q;J!#3yIjfj!#3y%!u,$K!}:$jfjQ;KO<fJO4S;LQ;I!#3|,RO1S;MQ2C!}J'?Q:S!#3|%q!#3|2N!#3|9MQ1o!sq$!#3|JRQ:R!#3|&R!#3|&q!#3|'q!#3|E!sO'!#3|+q!#3|'[O4S;OQ;NQ2sfr!#4#-r!yI%P!#4&%!~r%!%ab0;!$|H+;=Q;!$|H-;!$|H/;!$|H+S;R!#4&/q!#G^,;Sfp!sJ%!%am,oO2S;!%am0!'6/+;@f!'6-,f!'6,/;!$|K+S;!#[B&pO2S;WQ12Q7YQ!%^t&m!}z&xfvfuQ15ft!tc/XfrQ14fvQ;XO2S;Y!~11Y!~1&!&:}0rQ;YO2S;!&:}L;!&:},;[!~1K!u4%!}u%r!#i&'\fnfm!}w%!#6#R!#m6&ffj!#5g'jO!#ln0;\!#m6+!s2$!sF1feO2g01FU!sk$2Zfef2f9f1f4f0O9O6i2y3Hgb!t@$yi2z3Hf!s3%!#tR$b!#s#%!#mj,!#m`$:;Q:<Q:7O:fbO2fl!sF;!$$[$`f_f^Q!#g;$!#d</:KQ:NQ:P!}s$2Q:TQ:VQ:!y%%!%F6N!t%P!#G952!%F?37y!#aN6nf1Q5~O4S;]!#N9~!#N97!'S1,!+'6[i!#N90!%&-H!#MoV3i!#Mo0;^!#Mo,7~!#LM[!#LG&;_!#LG6uQ1>Q:}!+#5&:~!+#,&Z!#Kq-!+:F$!&rH$3O2Q;0!#L4,@Q1F!+:?$O2Q9U!s:+Q15f!'rm,S;!%:1$!$7Qe!#L:'a!#B[$:^fofrfnfqf2fEfUf`fdfe!#BGU!|~Q!%E|&rfqfU!%E|UZ!t>S!%E|%14fsQ;SO2!%F'XjQ4jO2Q!#_b$!#\c/:mQ:nQ:oQ!#[<$:sQ:tQ:u!}~$!%=>]1FQ:=!#|C$;bO1S;c!#[~$!#`R&;bO2S;dQ1mfmO!%=T;;cQ;!#bXIQ;bQ;!$4m%!t+$O<fm!t,&!#?++!t:$O<!wK:!#sj':LQ:gO2S;eO!%<G0!s7%!#Do+!s7$S;fQ;e!#?0-e!#=k/fQ1!%<R3:QQ:L!#Hm&;:Q;;Q!#L+$;>Q;?Q;@!'3?A!#77/!'3E<7g!#;#$!#rB,@!%no+;g!sh&!s/+!sq,A!$Fn3h!sm+7iQ6sO3O3S;h!#sT3;h!t'&i!#`A,;jO!&jiG!#`P$l!+>Q0f!%=F67m!%p$/;k!'h4/7!&kGw!#9uE!&i6,iO7S;!'0cX!$rt$!#8f,m!#uDGLO2S;n!&CNS!u{Q!%?fK3uO1S;oO2S;p!%?f1!%?c=5mO7S;q!u+s!'4E9;O6S;r!%@%?!s`:<O6!%@A%S;s!tzC!%?oa;pQ!'5Lk!y6%!$z[K!#@dV6D!#@d1t!#@d,5oO8S;u!#yPi!+j@$!%oN0B012!'b?$f!#6@D!#Nb-4O2!%o\&!$yL$@O2Q;!%B1%!#8S,1FQ3~f3O2S;vO2S;w!#[P%7Q;v!#8T-v!#M~%x!'5U&uQ1>f;!sT&2!sn$}Q3~O2S;y!s_&f<Q9Q!#Bl$\Q1?f:Q3}!#9@&f:f9O3Q7w!#C,/9!%p/$?f8!&&D$!#BFG!#glN!%ob5!s+$!'6R%S;z!%D=';XQ15fs!#VV0!+EA$!#</&{O2Q5zQ;Af3f1!#^p&mfwO1f5!'6K'8f9fGfWOC!xw$!#@z$!+lA$!%D9P:9Q!%D9?iQ14fmQ:E!wf%!%D@J!#A}Q!%BxN:@Q!%Bx5jfh!%Bx-!%BT9!$LF%;|!%BT,!#[X$!#X}/;PQ;QQ;RQ!#WY$;UQ;VQ!#V_$!%:{^;|!%:{,!tERg!tES!%9V1J!%9VAH7fcfgQ2ZfaQ:afU!#Rhc12Q!$`i,!$4ND!$36D!$2a,!$_~jQ9VQ!$-$U!#4l$!$QL&Ofg!$M>%e!#L%Q!$N`B!tC09{efTfKO:!#M6R!%/E%if\!%/EU!t:Q8oQ8pf0fhfqfrfif[!%+[UR!%+[${3Hg!%+[${i2|3Hg!#L=$|!'>9Av!sL$!%,6C!sR%!$jf%c!wR$IQ9!%b>$8qfX!s5+6Q8Wf=O6Q9>g01IN!$qA+!s,$9<!sJ$!$t`'9=Q9BO3O1Q8r!s3&2O!&,O$!$|\%Q9;!${Z%!$ra<!$rO-4nO1S;}O!$rB,S;~O1S<0Q!$pETfZ!#`t'!s1$O2S<!#i[-!$pF&<2Q!$p589F!t?2<2Q!$oK2!#n@%XQ9FO2Q!$nI0<2Q!$n?-Q2Z!%I]Q!|BH!$gh%Q!$W^4!,7]$S<3O2Q1?Q<3Q!$gc2<!#lu%<1Q!$gY>!$dD,Q2Tf[!vv,[!$e[=!$eR,!v;%!$dx6!$Th0]!su%9cO!&ZX3^!tC&9|!#fI/<4f]O2S<5Q7`!wB-!$R:'_f^O2S<6!tY&^!tY%!s0$!#jQ$ifgffQ4^fcQ14fgQ4!sV$7Q!#jB-!s5$O2S<8!#jB/cQ<7O2S<9!#jBK<8!#?W+<9!#uMK<:O2O2S<;!$ut47aQ1_!$uo$!#x+4<:O2S<<Q!s_-!$f1$!$d;29mQ9oQ!$bu$9rQ9uQ!$an$!#my,e!vN&pfnfmQ:gfjQ14fn!#Xh$<=!vN1!'mU$S<>!vN0jQ<=O2S<?!vNM>!vN-?!vNM@!u$%!xZ$;B!#`#M!|['<5g01K:S<A!z7$f]!vWSbQ!&K|&f!}<&B!&K}O!~4+!tEP!$#u5jO3S<CfdfjfmflQ<Bf2f8f@fNfP!&inN!t]%O5!&7t'!&Sg,!&S]$7^Q7_Q<4O:f]O2fg!sF;!&82$[fZfY!vsSx!txMS<D!t+R;_Q!#gt&<C!vL$iflf2f@fPf[f_f`!vMU!tPR!#gt&mflfP!zsUS<EfU!tAS!#gw%<=!#gpM!t>+FQ1O!xS$O!$7=3!,3'$<Gfc!$&B'8ffcO3S<H!$&8J<!$&82cO1S<!&d~WcO1Q<!&d~Jcfc!$&8%cO2S<!&d~$cfcQ<JO<fCO4S<KQ<H!$K</8RffO2S<LO1S<MQ2C!+NV$!#iY+<!+^n&m!+N}$!#Rr,<!$&J9<MQ1oQ<L!$&JK<LQ<L!#iU%<L!$&J&jO!$&J&j!$&JEj!tp+!#jD&!u?$!uz$TO4S<OQ<NQ2sfk!$&J-k!#6v$!$&J&9pO2S<!$&J09p!#?G'9qQ9p!#Xj,9p!#j@-9!+84,<!$&J,:=fiO2S<SO2S<!$&>,hO2S<!$&>0hO2Q:!+[T'f!+Qy/9!,D\+S<VQ;4Q!#oCJ!{^&!#oC$S<W!#oF/4^!&bB$<XO1S<Y!td%Z!xn-XO2S<[Q1mfh!vK%\!xd:YQ<[!x_KXQ<X!x_'XO2O<fh!t0&!x-,!t=$O<S<!#:c:!${Q,Q8RO2S<^O2S<_!x,0<^O!#oR0!sK%`Q<^!x8-<^!w1/<`!w1-!%kl-jQ4g!s<%!%km+Q!xG%!%kn/!s:$!ss'TQ<S!t9/S!t90!&5_,<dQ:H!y6,!yK$e!y60iO2Q;!$HK+i!#qW/4!sp-fQ;H!#q2M!#pQ=7iQ!%7t'S<gQ!#oj@!s+$;k!#o;-!&,I+!#o_/l!&a&/<h!#oSb!#nb<!#n5B!&,-$!#n&~!#n&A!#iC$!#mo-!#mPF!#kv~!#kv$n!#kvl!w&%!#kv4!#ja~!#ja-Q!#f],:pQ:QO2S<!|M%S<j!}k'!}$$k!&Ww+1flO3f3f1flfo!$qq$r!#f`3BfR!#f`Y!#Es&4Q7\Q!#f`6!%$f2!#f8&!#=]$!#:p/<PQ<QQ<RQ!#9X$<UQ!#8r+T!tZMQ<!#h:'!#ei-]fc!#f8E!&;i%<l!&%f<e!#B=$mfe!$EY1eO2feO3S<n!#BDK!#Ap0ofeO1S<o!#BDVeO1Q<o!#BDIefe!#BD%eO2S<pO<O<!s;$<pO<fEO4S<qQ<n!#BD+9pO1S<rQ2Cfl!#B:&9!+^<&l!#B22s!#<L9rQ1o!sq$!#<QI9pQ9p!#<;%9p!#B2&l!#B2'l!#B2El!tp+!#=&&l!#B2'VO4S<tQ<sQ2s!$,t$!#B2&m!#>e$u!$RZ&FO2S<v!$RZ0!&%f+:HQ:!&%f-:!&%f/:!&$U,<wQ:j!tV$s!$K{&<x!#;e/jO2Q;I!#;e'j!#;e/!sp/y!z4&kO2S<zQ!|3R!w1$!#mJ,<l!#mJ,!xk%!v80<uQ<vQ!u5+<xQ<yQ!tE&g!tES!#mJ1E!#mJ>S<{g01L\S<|!#Ue$\fP!#B&/!%8l%!#_q,fOfFO7!#NLR!#i5%dfW!#V%TS<}!t=R!#i8&cflfmfdfV!#i8M!tC+~fMOJ!#fu%{!s+$|!#hYOF!#hY0!s5&6Q<0g01N3!#gD&;}!%nX0;~!#hK,!s3%!#hK'!x1&1!xI&0!xI&!#V<$!+&Y$w!s+$j!s21012!%g8%Q8v!%o'%!%gt5!%gQ'f!%gL$!#|%$S=!#7k%f0!,-M/!%gt%{O3S=!$eZ%Q=!%^/%f2!sg-g01O[!%gtF=!#}=$tQ!%ga/=O3Q4LQ4MQ8}Q8~Q2[Q5!'kW$Q!%e]/[Q54!s=$!%eZ1[Q4n!s>,!#9I%!#k#?!%cw,!%on+ZQ2`O2S=!$MG0=3!sM&a!sM,aO2S=4!sM15!#`]1!%c~'!%cuGjQ99O!%n67!s>1!#>K1!%bu0}4Et!-;%%}!%bw+[Q5I!%rX$=6!%btCjQ;}!t>/S=7O1S=8!#o&S=!#na&=9Q!%_p>2`!%_g,=:!t12=9!#nt<=:!#nt3=9!#nt1`!&9Sq!%JKe1LO1S=;O2S=<!#G1&!sf@=<!%JKS=;O2Q1OQ=;!%JK2=!%Z=$!#D7H!sv+!%xn$OQ2`!%JH&=>!#qh5!|L$!-IM$Q=?!#qh3=!#p;%=2!#qhQ`!#qh+!%zG1!#qh7!y/%!#qh8!%Wc/!su%!#qh9!tC'^!tC4S=@f]O2S=A!#qo6!#qf,!tW$!#og%=B!#og<=!sI$!{,,<<Q!sU-!#o]X!#m^&!tR$!#m^W=AQ!#mY$`!#mYa!y,$C!#mY~!#mY%!s%2:w!$-V+!%%0C!$~nD:!%9M+!$|`$!#QaX!tw4?f0!%Nn%!,j+$3!#_`$YQ1ZQ;!yv$<!+-q%!&6r$!,VEZdf0!#pY'=C!#pW'9!w[S!#pWD=@!#pW@=@!#pW-!#oTS!s%/!&~j,!$_ID;^!x0+7~!&;~a5zQ1?f1!&<$$Of4f!x%%!#B/&!-Xu%Q1Ff3!xF%S=EQ3[!s=+Q3}Q!$[WI!xA8f0!#rF'!#rD+!x:TQ<EfUQ<FQ!#g8$<ZQ<\Q!#eC;<_Q<aQ!#c~$<cQ!#c2'<eQ!#bL3!wo3!$TR4!%s8-5^O3O3S=F!%Gw8AQ=F!%GlD!$Ry76!#bd,6!#bp=Lf6Q5`O4S=G!#b^[8NQ!+^&]!+\e<5m!&g:I!#`|D!&f8,!|3;t!$Kh/!#_~k!&fbI!&fe,!#<C$5Q5!#p~$!+Yk&5v!%v-$!&fa%!&fW$8!&Em%!sY$!-+}$Q1?f7f8O2S=HQ5w!|uD!#6>C!s+$!$Iz$!&g&2<jQ<k!&fX$!#a]1!#a[&BfRO?!}U-!#aYV<{Q!#Tt$`!#Tt3!#64D!#D$O=>!#U\&<}Q!#S-b=:!#S-/!s5'6Q=8g01P=Q;}!-9;$!#M7&=7!#S#,!s3%!#S#&}!#LD%=6!$<LCk!#L93IO1S=J!#L9T5!#L9&K!#L9@a!#L9-L!#L92K!#L9=L!#L94K!#L91a!#L9~!#L9X;oO1S=MO2S=N!#L9HN!#L9TMO!#L9$M!#L93O!{7N!#L9+a!sv%2a!#L9'P!#L95aO2S=Q!#JI$=Q!#L944!sA&4!#L9Qa!#L9+!&G91!#L98L!#L9<a!#L90a!#L9<a!#L9+!tC2S=R!#L9$S!#L9BL!#L9,T!#L9=L!#L94T!#L9jL!#L9[S!#L9%a!#L9S!s%&!|[3!$ku/!,'w$!#>sCX!#<iAg01QdS=U!sB5!|c6g01RHS=V!|h&5P!}P,!#[2$W!|s&g01R!#?W5=VO5S=XO6S=Y!tf,X!#>%J!v6'A!#\T+3z!#`A%{O3S=ZQ5Q!#<I:f0fi!#P&%!|v$[f9f=!,Fn/!#P+~!#P+%!#Eg45\Q!-Av5!xb2=G!%R~+n!+mw-!xoE!#PqD!wQ/!#Q;C!t4;!%P=D!s_:!#D#+7z!&cW,!%P4$!#D4d!wJ7?f0!%OP$=Z!#4#%6Q1@O3S=\Q7vQ1Of7f6O2Q=\!y\%Q!%O2ep!#Rf+fiQ=[f8f=f@fNf[!+Y{N!zA%!#RjER!#RjAR!#Rjk!#ML2e!,b8?!#S5D!zLE!#SW,!yk;!'QKC!'Pk,!'O?+!#TI_!#in+A!#4@+Q3ZQ=DQ=EQ8!yST!#Sr,=f@f[f_!&i#M!#Sp~!#Sp:!$7;+i!s/&<g!#S?C<h!+CL&!s>+gf7Q7m!$6P]!';d?5i!$5~t5m!$za?;r!#SP~!#SP1!#=`IQ!#=['!&l>%TQ3j!&l>$!#=['Q=X!%a_D!#Th,!#8HP!#I&?5c!%>K1!t1'!-RZ/Q!#8r+O!$7+z!$z^F!$yy'6!$yy,;xf7O!$yn+9!sI&1Q!$yc+:!#VM09!#VM'!#3P$;`!#3P,7wQ1Of:f9!#Io&f9Q1!,z1+=H!#:AC!#:MO!s+$!$yk5!#Vu5fk!#Vw4?fBf]OA!#4^,!#Vy_a!#VyV!#NhN=P!#VynL!#Vy0L!#Vy'Jg01SL!#Vy4I!#Vy-I!#Vy/!$&z9}!s+$!$&zA!sb:w!sb'012l!sJ:!&so$ti2~4Hcu!x'%~!sX$^!sX:^!sX&305Hcei!sg$3!v<%`!s+$V!ti-V!sk:!sJ%t!#R9-Q2CfKO1!/-mL!sV9!/-q,!tP$H!s+$!,sc$J!s+$K!s+$L!s+$!,su4P!s+$!,s{%!s+$S!s+$T!s+$!/,bki312I!tj$3!st%=f0O!sl%=o").
Qed.

(** ** Entry points, on the guarded tree [scan_tree] builds itself *)

Lemma scan_tree_budget_r : forall t maxc bl m M,
  0 <= maxc <= 285 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  RBudget bl m -> 0 <= m -> m + (maxc + 1) <= M -> 3 * M <= 65535 ->
  RBudget (snd (scan_tree t maxc bl)) M.
Proof.
  intros t maxc bl m M Hmc Hlen15 Hbud Hm0 HmM HM.
  unfold scan_tree. cbn [snd].
  set (tg := t_setlen t (maxc + 1) 65535).
  assert (H15 : forall i, 0 <= i <= maxc -> 0 <= t_len tg i <= 15).
  { intros i Hi. unfold tg. rewrite t_len_setlen_other by lia. apply Hlen15. lia. }
  assert (H0 : t_len tg 0 = t_len t 0)
    by (unfold tg; apply t_len_setlen_other; lia).
  destruct (Z.eqb (t_len t 0) 0) eqn:E0;
    (eapply scan_go_budget_r; try eassumption; try lia).
Qed.

Theorem scan_tree_counts_r : forall t maxc bl s m M,
  0 <= maxc <= 285 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  RBudget bl m -> 0 <= m -> m + (maxc + 1) <= M -> 3 * M <= 65535 ->
  t_freq (snd (scan_tree t maxc bl)) s
  = t_freq bl s
    + hid_zcount s (items_syms (send_tree_items (fst (scan_tree t maxc bl)) maxc)).
Proof.
  intros t maxc bl s m M Hmc Hlen15 Hbud Hm0 HmM HM.
  unfold scan_tree. cbn [fst snd].
  set (tg := t_setlen t (maxc + 1) 65535).
  assert (Hg : t_len tg (maxc + 1) = 65535)
    by (unfold tg; rewrite t_len_setlen_same; reflexivity).
  assert (H15 : forall i, 0 <= i <= maxc -> 0 <= t_len tg i <= 15).
  { intros i Hi. unfold tg. rewrite t_len_setlen_other by lia. apply Hlen15. lia. }
  assert (H0 : t_len tg 0 = t_len t 0)
    by (unfold tg; apply t_len_setlen_other; lia).
  assert (Hfuel : (Z.to_nat L_CODES + 3 = 289)%nat) by reflexivity.
  unfold send_tree_items. rewrite H0.
  destruct (Z.eqb (t_len t 0) 0) eqn:E0;
    (eapply (scan_go_counts_r _ _ _ _ _ _ _ _ _ _ _ m M);
       try eassumption; try lia).
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions scan_tree_counts_r.
Print Assumptions scan_tree_budget_r.
Unset Printing All.
