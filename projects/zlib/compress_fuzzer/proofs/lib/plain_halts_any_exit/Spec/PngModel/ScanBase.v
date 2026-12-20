(** * ScanBase — SEAM A: [scan_tree] at a NON-FRESH frequency table.

    OWNER: huffman-id.  This repairs the one real gap CoverChain.v found, and it
    is a gap in my own ScanCount.v.

    THE DEFECT, and why it survived being Qed.  [ScanCount.scan_tree_counts] and
    [scan_tree_positive] both require [Budget bl 0] / [forall s', t_freq bl s' = 0]
    — a FRESH frequency table.  That is true of [init_block]'s table
    ([Trees.v:347]) and false of the one the SECOND [scan_tree] call sees, because
    [build_bl_tree] scans twice into the same [bl_tree] ([Trees.v:806-810]).  So
    the theorems applied to the literal tree and to nothing else.

    Nobody noticed because nothing consumed them.  The freshness hypothesis is
    checkable only at a call site, and until CoverChain.v there was no call site —
    which is the general shape: a hypothesis is tested when something tries to
    discharge it, and a theorem with no consumer has never had its hypotheses
    tested at all.

    WHY POSITIVITY DOES NOT JUST SURVIVE.  [t_setfreq] applies [u16]
    ([Trees.v:227]), so a frequency CAN DECREASE — wrap 65536 to 0 and a symbol
    that was counted becomes uncounted.  Monotonicity across the second scan is
    therefore not a structural fact; it needs the same no-wrap budget the counting
    theorem needed, and needs it at a base that is no longer zero.

    THE FIX, and the one design decision worth recording: DECOUPLE THE BUDGET
    INDEX FROM THE LOOP INDEX.  ScanCount's [Budget bl n] ties the allowance
    [3 * n] to the loop's own position, which is what makes it unusable at a
    non-zero base.  Here the budget carries its own index [m] plus a CEILING
    parameter [M] that is CONSTANT across the recursion, with the invariant
    [m + (maxc + 1 - n) <= M].  Because [M] does not move, every recursive call's
    side condition is the same expression and falls to [lia]; a formulation where
    the conclusion's index moved with the recursion made every arm's [Budget] goal
    a different arithmetic shape from the one [budget_short] produces.

    [scan_go_counts_gen] below is ScanCount's induction with that change and no
    other.  It was derived from the pinned text by explicit substitution rather
    than retyped, and reviewed against the original arm by arm. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees DeflateSpec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  HuffGenCodes ClStream SendItems SendGo SendGoLens SendGoWf HuffCover
  ScanCount BuildChain BtTerm CoverChain.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ScanBase () := KReplay.lz_vm "##q/I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees4Tree00!tj,7Numbers7BinNums1Z!sD/!ti$5Logic2eq00C!tbw5t_lenC56Stdlib6ZArith6BinInt1Z3addK!t~?2!sD=8positive03!sKG1!up83and00!tn<2le!tm@1!uP=sub!teG2!tJ>t!u%3Peano2le!u$>6to_nat!x;r9ScanCount6Budget!un=mul!y`x6t_freq!t&x7scan_go!vT|:hid_zcoun!w`tHuffCover:items_syms!t2r6SendGo:send_!t4$K!#5V?1C!|y78eq_ind_rC4!yR&9micromega;ZifyClasses7rew_iff!yy>ax!sjB5mkrel!|3=of!|3$!sF24Znat5Nat2Z6inj_le!t5Eapp!sK68ZifyInst@!t8%_!}L%_eqK!#6~:!#3Q<8max_spec!#7b8or00!wV<4list01I!tq5:ZM!uI,!t?$!y?$!#8p3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE1K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!zc?!sF$1!t@A=!t@0C!y}<4find!#7o{>!#7o+_nil!#5^@!#=r<3ltb!#DS;4andb!sa=eqb!#;Kw9t_setfreq!th=neg!tKy7REP_3_6!vP>e!umzREPZ_3_1!#G#x;!t,$11_138!#Ilq8ClStream6CLItem!#K>=3app!sC,5Lists7ListDef6repeatK!tk~tem!#4A>list02!tO~!tO$!t/~!t/%3!t/~!t/$4!#@?=8inj_succ!sJ>9is_nonneg!#71A!#4g<6ltb_geK!#?6L!#;>D5Psatz06!sOK2!tLN1!s{K4!#<C=3Pol!z~/!#Oo53!#AL?!sDA1!#ALE8!#>|H3!xG<6option!#?mJ5!#?JD4!u,F5!wqN3!wqK5!sOK7!tpF6!sJF!#BOE5!#6y;9andb_prop!|c=eqb_eq!sF?_d!#Iu36Specif7sum!#B>$!#N473not!s?86!#NM$!uuF7!#K>75False!#HR7!#M9-;!#O4%_rev!#O}8!sC%fl!#3z@l!#Wy|:step_shor!t2}<budget!t4~!#Et2app!t6|E!#Vi+_!#>|$_li!uM~!t=-!#Sv-4Bool!s'$=negb_true!#V8?7eqb_n!#\3s!tx,8!ya$tw!#\8}!y_&!t2~tB!w6-lit_rep!vP~tep_one!vP~!vP%!t2~!z`0re!z`7>!z`$fals!za%!tX{=!tX-z3!#8+E:!sJ<!#XT$2!sjF2!vw~!vw,z11".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** Budget preservation

    The output table's allowance, at a ceiling that does not move.  Note this
    needs NO fuel bound and NO [count] hypotheses: a budget is preserved whether
    or not the loop had enough fuel to finish, which is what lets the fuel
    argument stay entirely inside the counting theorem. *)
Lemma scan_go_budget : forall f t maxc n prevlen nextlen count maxcnt mincnt bl m M,
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  n <= maxc + 1 -> 0 <= maxc <= 285 ->
  nextlen = t_len t n ->
  0 <= n -> 0 <= count -> mincnt <= 4 ->
  Budget bl m -> 0 <= m ->
  m + (maxc + 1 - n) <= M -> 3 * M <= 65535 ->
  Budget (scan_go f t maxc n prevlen nextlen count maxcnt mincnt bl) M.
Proof.
  induction f as [|f IH];
    intros t maxc n prevlen nextlen count maxcnt mincnt bl m M
           Hlen15 Hn Hmc Hnl Hn0 Hc Hmn Hbud Hm0 HmM HM.
  - cbn [scan_go]. apply (Budget_mono bl m); [exact Hbud | lia].
  - cbn [scan_go].
    destruct (Z.ltb maxc n) eqn:Eexit.
    + apply (Budget_mono bl m); [exact Hbud | lia].
    + apply Z.ltb_ge in Eexit.
      assert (H15 : 0 <= t_len t n <= 15) by (apply Hlen15; lia).
      assert (Hceil : 3 * (m + 1) <= 65535) by lia.
      destruct ((Z.ltb (count + 1) maxcnt) && (Z.eqb nextlen (t_len t (n + 1))))
               eqn:Eacc.
      * (* ACCUMULATE: no store, so the budget index does not advance *)
        apply (IH t maxc (n + 1) prevlen (t_len t (n + 1)) (count + 1) maxcnt
                 mincnt bl m M); try assumption; try lia.
      * destruct (Z.ltb (count + 1) mincnt) eqn:Emin.
        -- (* short run: one slot, up to [mincnt - 1 <= 3] added *)
           apply Z.ltb_lt in Emin.
           apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                    (if Z.eqb (t_len t (n + 1)) 0 then 138
                     else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                    (if Z.eqb (t_len t (n + 1)) 0 then 3
                     else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                    _ (m + 1) M);
             try assumption; try lia; try if_bound.
           apply budget_short; try assumption; lia.
        -- destruct (negb (Z.eqb nextlen 0)) eqn:Ez.
           ++ apply negb_true_iff, Z.eqb_neq in Ez.
              destruct (negb (Z.eqb nextlen prevlen)) eqn:Ep.
              ** (* two slots: [curlen] and 16, distinct because curlen <= 15 *)
                 apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply budget_two; try assumption; try unfold REP_3_6; lia.
              ** apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply budget_one; try assumption; lia.
           ++ apply negb_false_iff, Z.eqb_eq in Ez.
              destruct (Z.leb (count + 1) 10) eqn:Eten.
              ** apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply budget_one; try assumption; lia.
              ** apply (IH t maxc (n + 1) nextlen (t_len t (n + 1)) 0
                          (if Z.eqb (t_len t (n + 1)) 0 then 138
                           else if Z.eqb nextlen (t_len t (n + 1)) then 6 else 7)
                          (if Z.eqb (t_len t (n + 1)) 0 then 3
                           else if Z.eqb nextlen (t_len t (n + 1)) then 3 else 4)
                          _ (m + 1) M);
                   try assumption; try lia; try if_bound.
                 apply budget_one; try assumption; lia.
Qed.

(** ** The counting theorem at a non-zero base

    ScanCount's induction with the budget index decoupled, and nothing else
    changed.  Every arm still supplies exactly the arithmetic its
    [budget_short]/[budget_one]/[budget_two] step needs; the only difference is
    that the allowance it spends is [m], not the loop position. *)
Lemma scan_go_counts_gen : forall f t maxc n prevlen nextlen count maxcnt mincnt bl s m M,
  t_len t (maxc + 1) = 65535 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  0 <= count -> 0 <= n - count -> n <= maxc + 1 -> 0 <= maxc <= 285 ->
  nextlen = t_len t n ->
  (maxc < n -> count = 0) ->
  (Z.to_nat (maxc + 1 - n) <= f)%nat ->
  mincnt <= 4 ->
  Budget bl m -> 0 <= m ->
  m + (maxc + 1 - n) <= M -> 3 * M <= 65535 ->
  t_freq (scan_go f t maxc n prevlen nextlen count maxcnt mincnt bl) s
  = t_freq bl s
    + hid_zcount s (items_syms (send_items f t maxc n prevlen nextlen count maxcnt mincnt)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ScanBase ()) [] "#-o`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000OQ!s-$10S11g002LS12Q!s%61!s2+g002jS13!s1%3DS14f;g004_S15f:g005<S16g005ZS17O1O2S18O2Q!s:$6?S19Q!s%N7O1O1S1:O1S1;O1!s$;S1<O3S1=!td%6dS1>g007?S1?g007[S1@f0O2S1AQ1?f0f<O2O2Q1>Q1?Q1@Q14f>f!tx$BO2!s:$BQ16Q1;O1S1CO2O2pB1000i201ipB1120S1D!sc%f8O2S1E!s3%g0089S1Ff<f9O2O2S1GQ1?f=Q15f>!sy$!v0$O2S1H!tM+f?!tC$f?!sG$9g008VS1I!u|-I!s%'!v,&JO1S1KO1S1L!u|-!s}$MQ!wb$f=Q14fAf?O2O3S1Ng009;S1OfAf@O2!sJ&>Q1@O3!uQ%S1Pg009WS1Qg00:1S1RQ1FQ15fB!u-,fAO2O1S1SfD!u%%=!sB$!t]$TO2S1Ug00:Qf=f;O2S1V!uV&<O2S1W!s3$5f=!s}&F!s}-EO2O2!sM%XQ!wy$<1S1Y!v-%!ul+Zf=O2Q1!sM$[Q!zA'<NS1\g00=jS1]fJfIfHfGfFfEfDfCfBfAO:!ui%5Q1\!uu%S1^g00?GS1_f@g00@kS1`g00BOS1a!si5O9!v{%!vI'!s+qi211M!yj$1i221m!s1$2i231s!s1$3i242bl!s2$4i256mincnt!s6$5i266max!s6'6i275cou!s5&7i287nextlen!s7$8i297prev!s7'9i2:1!s1%:i2;4maxc!s4$;i2<1!sl%<S1bi2=1fpB012=!~k/!#3':Q1=Q1DQ1EQ1GQ1HQ1MQ1NQ1PQ1QQ1Sg00D0S1cO2Q1UQ1VQ1WQ1XQ1[g00DOS1d!sh$@!s+$3!s+$\!x6$2S1e!x5$ef0O2O3i2>1z!tc$>g00DmS1f!t/$!zw'H!yx,S1gfGO2S1hO1S1iQ!tK%?g00ETS1j!t<$hO2Q1!y4$kg00F1S1lQ10!tN$Qg00FVS1m!sZ%G6S1nQ1i!sB$jQ!#3b$i2?1x!t\$?S1oQ1hO1g00GXS1p!sN$0!v9'RQ12f0!sP%Q1mQ1og00H=S1qQ1hQ1hg00HjS1r!sS$hO2O<Q1c!tp$!s9%@O2O<f5O4Q!tw$IDS1s!sE$!uk$I!|e-HO2S1tO2g00IfS1uQ1>Q1O!sR$t!~c'!u7%!s7$S1vQ1tO3!#5p+t!t<$!sO'vQ1@O3!#68$j!t@,J!t@-I!sD%!#8w%J@S1wg00J`S1x!v,$KLS1yQ!s3'lS1zQ12!#6x${g00LJS1|Q12!sE$LhS1}g00MLS1~!s;'N7S20g00NVS21Q21g00O6S22g00OVS2!~r&PAS24!tU$7O2S25g00PdS26g00QKS27Q12Q!s<$QnS28!vt'S29O3O4g00RQS2:O7g00S1Q!tK&Q22O2S2;g00SSf0f2Q1rg00TES2<g00TeS2=!vJ%!s6$UEf0f2O2Q2=O3dg00V!|,%@f1O3O4S2>i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!yO$CS2?!|-+f0Q15f0!y0%3!}j$CS2@f0Q1\fEfDO2S2AO1i2D7__arith!sx$Di2E3z16!s3$Ei2F3H!s3&Fi2G3Hf0!s3$GQ1_f@Q1w!u|$!yc$VPS2Bf@O1O6!}X+Q1]Q1c!#6|?^!sp&`Q1a!sR6!#6e+ei2H2HM!u`$Hi2I3Hm!s3%Ii2J3Hm!|K%Ji2K4Hbud!s4$Ki2L3Hmn!s3$Li2M2H!#4_$Mi2N5Hexit!s5$Ni2O3Hnl!s3$Oi2P3Hmc!s3$Pi2Q2H!sg%Qi2R3Hn!s?%Ri2S2H!s2%Si2T6Hlen15!s6$Ti2U6Hguar!tU%U!s+$!wk%2!s+$3!s+$4!s+$!sZ%6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<Q10Q1b!#6kgX8S2CfEO1!#6o6XWS2DfHfGO2Q2<Q1rQ2<f0O2S2E!{2%Q2DfIfHO2f0O!s6$!s<+KfJ!s<&!xs+2<Q11f1fE!s0%g00Y4S2FQ2DQ!#7$$g00YRS2GfIQ14fMQ15fK!#7M,2HO2S2IO2S2JO2S2KQ1]fOfMfLQ2HfJQ2I!sn$fFfEO:!sB0I!sB$@!tF$2Q2G!s5%O2S2L!t-$I!#B#&!#Ah'S2M!sT'J!sI-!#?S$2NO1S2O!s>$:O1S2Pn010!s#$20000!s41S2Q!sq'LQ1Z!s}-ZQ1T!s`AR!vI%!vA&FO2S2Sg00YoS2TfEfI!#@G%Ef!v4$UQ1gO2!wO&1g00[NS2VQ!vo%@O2O1S2WQ2T!s{'!sA%fJ!s@%XQ!sz,2U!#Ef,3fE!tf3Yg00[lS2Z!tO%Q2YQ2ZO2!s[/!tS+]IS2[Q1g!w01!vh&\O1S2]O1S2^O2S2_!tR$g00]fS2`!uT'Q2`!t&3!sL%_ES2a!sL,a!sL1!vy?!s401O:!s61!s41!#FN$5Q2AQ1_fDQ1`!uR$yg00`fS2bO1f1Q1wQ2bO1!s@%!s1&KQ1a!z_8O9g00bGS2cQ2b!sY0Sg00bdS2dQ2bg00cCS2eQ1RfI!vM%fQ1RQ1gO1S2g!w%&!s`'W!s40Xg00ddS2h!t/$fQ!s/$g00eDS2i!sw&!#AC&g!vS-!~e$!uA%O3O3!s^%Q!sY,2g!sG/!vr1!tO0_!tA+feS2jQ2gO!vC+!s~'g00hFS2k!sC2!w~M!v~0!~C+QQ2RO9!sn2!xB2!#9D&i2V5E!#8N$112Vf1!#4p+J!|c%lQ2=O3Q!#EO42A!y'%!#EF$pB012>Q!#E<-2HfJO2S2mO1S2nQ2CfN!v~%?!#AY%2m!#;C%mfNO1!wL-2S2oQ!#E8,Q1m!s\$nQ2nQ1oQ2mO1Q!#DiDQ1qQ2mQ2m!#DL%2mO2O<!tW&!sZ$5f0!#6_-p!sd%S2q!tb&!t5&0!t5,2C!t&$mQ2qg00igS2rfN!u8+!#E[$!sa%2O<O<f8O4Q2og00jKS2sfOO1!#S]&mfO!v,%!#Ew,M!t\/tfLO2S2uO2Q!#Eu-!s7%!#Eu,2uO2S2vQ2u!#Eu,2u!#Eu-2!#Eu9N!t>/wfMO2S2xO2S2y!s\$?Q!#A`&IfHO2O1!#AR$!#AK$!#AD&W4cstr!s4$W!#AK+C!#AK+Q2BfC!#AF/fDfCO2S2z!yX$z!sV&`!{i+!#@y&!wU$V!zQ'lg00k0S2{O3!xb'>!zm,1!#=/$|Q!sF%?f1f!y_$}!#Tq%2~!#X+$1O2S30!s^,!#H0$31!s^$S3!#Ws%Q32Q1?f2f3O2S3!#R:%g00kP!t7%f1n20!|`'1!}Q$000i2X1y!u'$X!zF'!yK%~!|m$X!s+$?f0fLfKf1!tu%KfLO2fAfL!|J,2uO1S34Q2CfP!|@'2v!|8&P!|8235!|8934!|8$u!|8Mu!yK$!|8%u!|8'PO1Q!{u%P!{uBQ2rfP!tp+!{p'P!{p+:O4Q35Q2sfQ!{k/Q!{k4O!zS-36fNO2S37!{k2!s7%!{k-37O2S38Q37!{k-37!{k/38!{k9P!t>/9fOO2S3:O2S3;!vO'!ua%hQ1xg00l0S3<g00l\S3!#_:%mES3>!v,&2CQ1cO1O1S3?O2S3@Q!sL$Q!sG+!sD$2S3A!s9&1cO2S3BO3S3CO3g00mnS3DO2S3E!tB%Q3<Q!t8'nZS3F!s1%oC!s-&d!u3+G!t4,3?O1S3HO2S3IO3!tR'@Q!t7%JO3Q3D!#:i$1x!#;2%!#Q3'10BS3K!sW$!s+$!#Q?$!{p$Lf2g010`S3M!~<%4f1Q!s2+Q!#QW'11>S3N!#P,+0Q21!s%$2Q1}!s=82!#4W$5g011bS3OQ!#Q[%I!uT+PO4Q2:O7S3Qg012IS3RQ21O1Q!t7:!tNW3Pg012kS3SQ25!t>&Q!t6'!u0A!t}%JO2S3TQ26Q29!t~+UO8Q!t{B!t&A9Q3Og013RS3V!vE%Q3TO3!to3!t&\Q3T!sr2g0145S3W!sw[!v\+S3XQ3QO7O8!s$%Q2;Q2>!#U-$!#Tz$!#Tq$pB012Ci2Y4__x!#P+$Yi2Z4__x!#?C$ZQ!}A+30Q1O!#7`&Y!#U?%4!~<$S3Z!#7h%!#3h%Ff2f4!~R%?Q1@f5O2S3[!#h-+4O2S3\Q1?f4!sB%]!#iG&!s+812C!s+$Y!s+$Zf0fNfRfQf5f@fDfEO7!#;i4!#;a-O!#jw0NfLO2S3^!tl%3^Q!#jo$!#8Y,xO1S3_Q2C!#6#&?Q2y!#8Y%Q!#8Y2`!#8Y9_Q1o!sq$!#8YJxQ2x!#8Y&x!#8Y&Q!#8Y'Q!#8YEQ!tp+!#8Y&Q!#8Y';O4Q3`Q2sfR!#8Y-R!#8Y,3:!#8@2:!#7o+;Q3:!#85-:!#85/;!#858Q!#85-afP!#_t%p-0p-!v-+!#88-14YQ3B!#6|,15ES3b!s1&n!sS$ZO2S3cQ3B!#6b+b!s+$c!#71,HO1S3dO2S3e!sM,I!sP-@O3!s$%Q3D!te%!#7=&!#7;&Q!#764!x`$ff4Q!#71/!sM4!{F$gf3!sM-!sY-!#7Z+!#3C9g016WS3h!#6`8!~}ZSQ!#4u%!#bK$4!s+$\O2S3iQ!#bQ%!wq,jO3S3kQ3TO3S3l!#3\'mg017;S3n!t:7f6O6S3oO7!tqX3lQ3O!#7f-pQ!t5:7O6S3qO7!#7&a3TQ3OQ3i!t?+r!su_g017_S3s!vt$!vl%!ze$t!#:B&9!#tD$3uO2S3vO3S3w!ug$!sR%<O2S3x!#9Qg!#gr%Q3lO3!uX$v!#<AO!u9%3t!so-!x{$y!st&!ts'!#9QH!#9I$!#9A$i2[4__x!#bW$[i2\4__p!#bw$\i2]4__p!#9y$]!~}6!#mB/FQ15f!zn0z!#:5${O!}2$!#4Q&{Q1@O2f5!~=$33Q1?Q1YQ1Z!#9j$|!w=$!s;$5f3!s|&5!s|/}!#:c$f6!sM&YQ1ZQ15f4!sK/~O!x-%!#:^L!s+$[!s+$\!s+$]f0!#<>%1!#<>$4!s6-!te$S!t@-41fRO2O3fIfSfRfJf2f6f;f<O:!#;M@!u90E!#:c-!v#%!#dD$!#V?$Q2GfLQ14fPQ2wO2!sK$2<Q!#eY+!#dp$5fL!sn,fK!s^%MQ14fQQ36!s^%!#e|1!t3%!#RU$4!sV$OQ14fSQ3aO2O2S43!#fA9Q1]fVfTfSQ15fR!v-/4fQQ14fTQ44O2S45Q36fNfMfL!#eh$!s[%44fPQ45Q!#eh-!s5$O2S46Q!#eQ+G!sN$O2S47Q2OQ!#e>A48!s^&46!#e>+47!#e>E49Q!#e>'36!v-%:Q2TfLfP!#b=%LfPO2S4;!vj%!#cd%!#dq%P!#e4&4<!#e42PfQ!s@%=!su-4;!x`-3fL!t\3>Q!#e/'!s2$O!#e/5Q2[Q36Q2^O2S4?!t'$Q!#d`'L!#d`7LQ!#d['L!#d[m!z&$!vC'!s2$_fK!#dS'Q!#dN&a!xk,QQ!y/+O9Q!#d334:Q2d!s:$eQ1R!#S~$S4@Q1RQ36O1S4A!#d%04<!s40=!#c;%4@!#cD/PO!#cw&36!uo-!#cw>PO1Q4AO!#cwG4?!sa'jQ4AO!#cr3Q2k!s>2!#cmP!|H448Q49!#cm4O!#c_'^4Eac!$'7$^!#c^+!~R%tfL!#3#$NQ14fRQ39!#3#$S4BQ2=O3g018BQ42Q43!~_%!#\W&4!#zR$!s4'3!s4$O!#\x/!xH$O!sN17!s4+!#3N$1]fWfUfTQ41fRQ14fUQ41O2S4CQ39fO!y0$:!tr$!yo%M!s2%_fL!#xp$!sd/!sZ+!#xr+f!#]v+Q!#Fi$!t\/2GfSQ14fWQ15f!#oO,S4!#ES$!sQ%!#;1$!uM+G!#_G%4E!uA-f2f1O3S4F!#_J%4G!#8z&f0O3S4H!sd,!#Nk$4I!sd$S4J!#Nc%4J!sX&3f2O3S4K!#_P&18e!#_P>pB!#y:':S4L!t}&4G!x]$2!s+$:S4Mf0fUQ14fYQ15fW!ua/NO2S4O!#_k$!tO$UQ4O!xg$9EfXfYO2g019eS4P!sF&XfYO3S4Qg01:ES4RQ4!#NO$!sG+YfZO3S4SQ4RQ4SO1Q1OfZf[O2!#<@'Zf[O3S4T!#jk$f\!u+$!#Q\&0fY!#;F$?f1Q15f^!t|/UO!$$]&\Q14f`f!xU$Q1Of`f3!sB+]Q!$9i+!$1c/a!sr/Vf4O2O1Q2CfdO!#kV&5fY!sR&b!sR/W!#@?$fX!tg%6fcO!#Qw0ef7O2S4!sF%Q4X!#Qw'!t_$bQ14ffQ15f8!s|/Y!u3'9ffO2i2_3Eeq!wz$_i2`3H15!s3$`!s+$V!s+$I!s+$!$7q$N!s+$O!s+$Q!s+$R!xw%!vk,\fX!vk']Q15f]!tM/Z!tn+[Q14f_f^!t^'_f_!w//!vk9`!sr/[f`!vk'c!vk-XQ1FQ4Vfa!v\$W!tX%bfb!v\2dfcO2S4\!v\&\!v\1a!w#$Q15fd!tA/]O2!zf$:^!yV$!w#&e!sI/^O!}t%!sm$cf0!#qU&f0Q1<fZ!#kP&fbQ1<O3Q!$8%1f!sq/_ffO2S4`O1S4aQ2CfiO!#qz/4`O!#qz&i!#W5-S4bO2S4c!#W884aQ1oQ4`!#W8K4`Q4`!#VI%4`!#W8&iO!#W8&i!#;k$d!#W;Ai!tv+!#W;&!uE$O<S4e!$8F%4cQ2sfj!#W>-j!uG%f!#ht/h!ub/gfhO2S4hO!#J<0!s7%!#6K$j!s7'S4iQ4h!#We,4h!#We-4i!#We8i!t>/jfiO!#We'!vX'2!#gU1Q3F!s+$GQ3@O3Q3C!#fs3!#V\73f!#V'/!sC+L!s=/S4k!#V9C!#RRC26Q!#PwK!#Tv9!#TF95O6!tLBi!#RP,CO2S4!#VX&!#Tyd26!#Ty+!#gbI5Q!#h?-!#R+R!#Qn$!#Q]0!~>$1!~>&>f4Q1?f3!#3f03f4!#5M$3f3!#PB9!#P<6\f!#e2'4flfkO2S4mO2Q4mfhfkf5f7f<!#d5B!s+$_!u-$!s+%`!s+$V!s+$I!s+$!$:3$N!s+$O!s+$Q!s+$Rf[f0fNfMfKfJfIfEf?f>f3O?i2a1!#y$$af0O1Q4RQ4TO1!#542\!|V/nf[O2S4oO1S4pQ2Cf_!#541oO2S4q!#57%_!#eF14r!#549pQ1oQ4o!#54LoQ4o!#54&o!#54&_!#54'_!#eFE_!tp+!#51&!uB$O<O<fIO4Q4rQ2sf`!#5--`O!#vy/4Uf]O2S4sO2S4t!#4w0s!#4w2!sK$uQ4s!#4w-s!#4w/u!#4w'S4v!#4z/_!wJ/wf^O2S4xO2S4y!{$-!#4S$!#4Q2f!#sv-S4z!#cED;:S4{!#]SU5!~#$!#s{'4|O6!#4SCQ!~NO!t&+!~LKQ!~:/0!#HI$}g01;^S4~!#@8%2}!#p%$3O2S5!~,<f0faf`f5fDO4!}`Ai2b3Hn!|f%bf0O!#H\$12300021112a1!$R>$c2s!$FR$cQ1O!#Gh$f\f[fZ!#E3%!x_+51fXQ14f[Q5!s5$2Q15fV!sG/3fUfTfSfRfQfPfOfN!}z3Z!sT/4fYO2S55O1S56Q2Cf]!}z155!#@0']!}w257!}w956Q1oQ55!}wL55Q55!}0&55!}w']!}w+]!}wF]!tp+!}w'!u?$S58!}z$GO4S59Q57Q2sf^!}}/^!sM%:!~$&4oO2S5;!}v1o!}M,qQ4o!}k/o!}k0q!}k,5<!}k,4Zf\O2S5=O2S5>Q!}Y91{!#>PB3X!|/J!#z3$y!}3'5?!|0CS5!$9Q$A!v6'5f!#Ed-5A!#;$,!sU$Bf0f[fRO2!{fAQ!w:05:Q5;Q5<Q!uz,!u}5!#4CC!urH!#}~'P!#}~4!sfL3y!#jZ%3P!#jZ$5C!st+!#3zP!#Q]+!#e}%!s7&Q5AQ3zO2!v}1!#3l'[f^fQO3!w&~!w&;!#72J3yQ3OQ5C!v4PS5D!tg&30Q1?!u{'!uy5S5Ef0f_f^fB!u|CfJ!u~D!|~=!#:iE!$-N+!|WBF!t:$!#9[%0!$XC'5Gf0Q14f`Q4UO2S5H!$=e6!xE01OfZQ51O2!#7f2[!}P/IfZO2S5JO1S5KQ2C!#4~$!#7f,J!#7f'^!#7f2L!#7f9KQ1oQ5J!#7fLJQ5J!#7f&J!#7f&^!#7f'^!#7fE^!tp+!#7f&^!#B_'HO4Q5LQ2s!#C$$!#7`&_!#B_,5=O!#PK0!s7%!x/$5>Q5!#bF+?Q5=!#7Z-5>!#P@+4uQ!|B,!#A{:4kf1Q3fO4S5M!#O&b3S!#}\/!$U;&2S5N!#3x%O!#yAf5NQ3S!$3l4!#9^b3y!$6h/!#N7R!w/-Of2Q5AO2Q5!#M4%f!z_$!#aS%Q!#w}$!{[,Q!#\L,!#N2@f0f`f_f\f5f6fSO6!}&ApB0!#dm$<;S5R!}',54!#BL%SO1S5Tf]!|p0SO2S5U!#?Y'!|c:TQ5U!|^KSQ5S!|^'SO2O<!#@m+58O<!#5@3!#KK+nQ5IO2S5V!{u3VO!#KI05VO2S5WQ5V!|$/V!|$0W!#YB54ZQ4nO2S5XO2S5YQ12Q4tQ4vQ4y!$2,'!#~46!#YU=!$1`'dO1S5ZO2S5[O3S5\!sP'e!$1l,BO3S5]O3S5^!#Z/I!#L]$f!s634!$1X%5O2S5_O4!#ZK05!#M=,5`!#ZKD!$1YP3q!#9iA!$B[':!{W%aQ26!$1l6NO2S5b!#31%cQ3iO3S5d!#Z&,!$16U5d!$1605e!#[n:8O6S5fO7S5g!#3[E!v@Q!t@99O6S5h!#Q1G!vK$5cQ3kO3S5!$2;'5jO7S5k!v8Yi!v80!ts;:O6S5l!#^Jc5a!#B9/!#_>`iQ3SQ5b!srkO!sr,S5m!su,QO8S5n!$2pT!s+$[i2d4__x!$nI$!$ns$\!s+$]i2e4__p!#kO$ei2f4__p!$3F$f!#3z>1uQ1>f5!#Bn%4Q1FQ5Q!#9R$oO3S5p!#5Q+!#O/$S5qf6O2S5r!#6?&f8!#aE+FQ3~Q5QO2S5sO3S5tO2S5u!sh'!#Z^$!%0+$Q1?f6!sQ$Q1Of5!$3?%f6f7O2S5vQ1?!s;%S5w!#:Y$S5x!#:n7!$3>Bd!s+$!$3D%!s+$e!s+$f!#v6'3Q1@O3S5y!$63+4VQ4[O2S5zO2Q40!s?/f`O2S5{O2S5|f1faf`Q1mfdO1f3f2f4f6f7fDO!xC%Di2g3z1!#c4$gi2h3H!s3&h!#<P:O4!$vT$!#K{F!#Bb=!s+&gf2!#7N-}f1Q3LO4S5~!#PR`!$;7'!#3K$CQ5N!$DN$!$Ni,S60!#P`I!st5OO3S61!sw2!|>U!vG1?Q!$e#$FQ5Af!$6o$3O2S6!sA'!z~%z!z~%63!$;g$!yxAf0fUf^f_fVfHO5!xb%!xH;fBOJi2i3Hl!$~T$i!s+$_i2j1H!s1$j!u'$_i2k4Ema!%,f$k!$$4$!$$2'10121!$$2&212^!sL$^Q!$+7%B!$b=$5R!#@Y&mQ1RfOO1O1S64f!vu$5!#@u-fOO2S66fOO3Q1l!vH'3!wq%!#BY-!s9+!$CH$<fQ4HO!$?y$!$b'%S67Q64Q66!#L7&!w?+m!s%$!ss-!s1-0!#L>+0O1O2!sr'8!u/&!sv'!#DCCfOfO!sr%!uJ%9O<O<!s;$69O<!#P1/44f!xQ$:O1S6;Q2CfU!#Oz06:O!#Oz&U!#Oz16<!#F=86;Q1oQ6:!#OzK6:Q6:!us&6:!#Oz&UO!#Oz&U!#OzEU!tp+!vb'U!#Oz'?O4Q6<Q2sfV!#Oz-V!#Oz+fQ!#G&0!s6%!y2-!vC$=fQ!#G#+fQ!#F~-6=!#F~1fRO!ui%!#H=&53fUO2S6>!t81Q!s7%!t9,!s7$S6?Q6>!#H<,6>!t<0?!#H<6NfV!#zI+!#G{E!#GQ-!#H51AO3Q3B!$RH,!sc35[!sZ4e!sZ&S6@!s[46@!$cK3!#HQDgO4S6A!#H80!#HL$!#H0s4|!$Q7ZP!#Cm0!#[dF!#GT'6B!#D#F!$`h]!#J9$:O2S6!#DI'5f!tAE!#C,-!#C|VPQ26Q6!#Ed34|!#CtZ!s+$!#Cl/!#CJ@4}!}]+1!|G-!%8l$!|F&>Q3[f7O2Q3]!#Cz&f7!$9['4f5!%Fg?!#BDI!#}X%4fZfXO2S6DQ1CO2!#3k%VO2Q6DfYfXfVf3f4f;f<fHO;!#<',g!s+$!#AY=Q65Q4:Q!$M}/DQ39fN!%4Y4Q44fP!$M?21]fZfXfWQ53fTQ14fXQ53O2S6EQ!$Ld-!s5$O2S6F!$Ld/TQ6EO2S6G!$LdE6H!s^&6F!$Ld+6G!$LdE6I!sT$1f1Q2TfPfT!$BK%PfTO2S6JQ41!$LY3TQ!$LY%6K!$LY2TfU!s@%L!su-6!%CG,O3f!uA2S6M!$LY+!s2$O!$LY941!$LY$6N!t'$!$LY+P!$LY7P!$LY+P!$LY_fOO!$EZ&P!s2%_fOQ1`!$K|3f1!$K{/T!#AH$OQ1RQ4!s1$P!$K{06K!s40L!$JD%6O!$KH/TO!$K{&4!#>d-!$K{>TO1Q6PO!$K{G6N!$K{+6PO!$K{7!s>1!$K{P!{i-!{_%6HQ6IO9O3!#@{$O3i2l4Emi!%P4$l!%0M,Q3a!#BE$Q!$H^8|!s=%3Y!#N{%6RQ1O!#FJ$!sI&31!$H:$6S!sI%Q6S!$2K$!#rJ'g01=D!$H4J!tP&6R!ty$!$H1%f0Q41fQ!$Gm$O!s2$O2Q1dQ1y!#7m%c!s^$`!y30!#BX%RQ15fT!#e+,6TO1S6UO3S6VO1S6W!$L[%[fYfXQ4NfUQ4O!#3F/!s5$O2S6X!#3F/UQ4!vZ$Y!#3FD!#37&X!#3C,Y!#3CDO9S6ZO1S6[!#?X%2O1!#5T/\fZ!$K<$X!uW/\fVQ14fZQ6\O2S6]!#5c0]!uC&^!uC0VQ6]O2S6_!#5cF`!u:'^!uF-_!#5cFaQ2TfRfV!~L&RfVO2S6bQ4DO2O3O:!#F'$c!sE+!s5$dQ1_fQf0!{3'm1!%Ir$m!xr0!%8I$m!xi+S6eQ6U!vW4!t'%!sz&!yP%f0!xq&!vm%!v^$!vT%6`Q6aO9O1S6f!#<j$!$Fc%!tI%2fU!tC$!t#;!tc%f0Q1RQ4D!~P$!sn2>!%:Q&5Q1_fP!sW&U!u/$S6g!#5a$PQ6[!#GD%!t:2!%:t-f!#K=$1!$Ip'\fQ!#I,$hO2Q1?Q6h!$g3%O!tO$!$JC,6b!sH&b!sH&!$te%!z$-]f[fZQ51fWQ52!yg05!%T%%6i!yg0WQ52O2S6j!ygGk!y['i!yg-j!ygGlQ2TfSfW!yH&SfWO2S6mQ53!yg&R!#9Q'SfRO2S6n!w3&R!w3&WQ1RQ53O1S6!$-p%_fR!y#&!ul46kQ6lO9S6p!#6Z%!$XV%!w8'T!$Oy'Q1\fUfYO2!vq&S!s>%!x\+\Q2TfVf!#=-%fVfZO2Q51O2O3S6q!x#%rQ1_fU!tZ&`f^f]Q4nfZQ14f^!#n]$6s!~;1!#`&$S6t!wR0ZQ6sO2S6u!wRGv!wF't!wR-u!wRGw!$[b&!zg+f0!uU&WfV!wN&_fV!w?&[!w?$4O1!w<'V!u`&af_f^Q4Z!$S@%Q4ZO2S6x!u`1x!u`&y!u`0[Q6xO2S6z!#7:Ly!u]-z!#7:F!#6c${O!{E$|!~#6\fVfU!uI%U!ub&Z!ub$1!ub%!~$/15f0Q6{O2Q!sq/f!sD'mQ1RfZ!#4}$}fZ!#F{+jQ1@fZO2fZO3S6~!#[<G67Q6}!s?0ofZO1S70!#WI+!#KT'!#[4=!#Zt$ZO1Q70!#ZtIZfZ!#Zt%ZO2S71O<O<!s;$71!%<c$S72Q6~!#Z~+4sO1S73Q2Cfa!#Zt&4u!v}$mfa!#Zl174!#Zl873Q1o!sq$!$GIJsQ4s!$GI&s!#Zl&a!#Zl'a!#ZlEa!tp+!#Zl&a!#Zl'KO4S75Q74Q2sfb!#Zo-b!yl$76!#{&,[f_O2S77O2S78!#Yn/7!%?>2!sK%9Q7!%?>-7!%?>/79!#PN'S7:!#{d&{O2S7!%?$$sQ1@!t@%<!#\=/_!t:1!sI%=f_!#\=,_!t70!#\=+S7>!s[&`O2S7!%E?&!s%&!$HI=L!#Xv,!#hCF!#hI'PO3Q5NO3Q26!s<,!$:;'!#iU$!#U1&!#TvKS7@!u,-!}m&!}p$f1O2f!~-$5f0Q15!%IE$O!%fB'!#Sm-S7Af0Q1_f]!#5=%hfffeQ4]!$cG&4]O2S7B!#5=/!s5$O2S7C!#5=/bQ7BO2S7D!#7wE7!%`X$2Q7C!#5@+7D!#7wE7F!#5C%7G!u-%!#4z$b!}V$V!#7^&\f^f!u0$H!$9r/!#UT;i2n3Hf!$AG$ni2o5Hcur!#i}$oQ6rg01=dfV!#<e$UQ!~u%!|B076Q78Q7:Q!zw%7<Q7>Q!ys,!$D]^3X!$D0C7I!t4$!$D0%f1!$Cx17Jf0!v2%bO2S7Kf9!$D&/!#Xb@n!u|&!ukP!#\<9!#4I$!#de1!%Iu,2CQ5ZO1S7LO1S7MO1S7NO2!sO07MO2S7O!s:1LO2S7PQ3J!#e8,S7Q!t9&7QQ!%H{5!#dT0!s+$5_!$`w/7Rf!%8_07O2f7!sG/S!%9096O2S7T!%8|-S7U!sa/!#eIsmQ5h!#eI<3pQ!$%Ke25Q3OQ3w!#eE&7V!$&B`CQ3S!#e&&KO2S7W!$%Yg!%5Q03vQ3j!#y7'!$eJ&S7X!#gMCr!tUj!$2L$]O2S7Y!tU2!wUa!uV+!%8r%7Y!s}g7WQ!$gF+TO2S7Z!s}J!$-OZ!$@l,S7[!#}oH!#j1$!$@M,!#~NQ5C!%;P9!s$,!#jrXi2p4__x!%w3$pi2q4__x!%w;$q!s+$!#k6@!s%%!$>;-oO2S7\f7!#@g$5qf8!#O3%f1!#O+%6!s7%OQ5Q!%;'04YO!%?|%7]Q5v!s?+f;!s>&!s8$5f;!$Kc%9!#F?+!t4%f!sJ%f;!xx$Q1Of;f!%Jk'f:Q1@O3S7^!#_L%!ss%9Q!&<F$!%<;@!s+A!#l{Bp!s+$q!#m/15y!tg&3Q1FQ4^fdO2O3f[f\f_fefdfaQ7Kf4f8f=fFfHfMfNfQfSOB!#;R~12Q5@Q5Bf0fafX!#<fTO7O6!#X=%!#Ss,!#Si$6vQ6wQ6qO:fUO2f_!sF;fUQ6!$b4%!#@JR!#G62!#:_$!#G-I9!#wr0!|^:!#K6&@O2f!#BQ$DS7_!v@M!#BmU!#?n-!%aa'E!#>d-S7`!uk+!$P9a!#;}%T!#6D~TQ!%_]T5N!#|+07aO8S7b!#:2`!$`P05N!#LH'S7c!t$f5N!uYP!$aG29!t]-d!#86&S7e!$RVW?!&6H%1Of3f1O2Q5y!#5_,@!%^~$!#YP$3\!s:+Q3~!#vG$2S7f!#5YLf0fefafdfHfSfWfX!$y]/!#4cwDQ5E!tD$df!#M[I!t</fM!t>SFQ5Gf0Q7B!$_C/!uQI1Of]Q4nO2!#]<2[O1O1S7gf[!#]<1[O2f[O3S7h!#]<J7g!#]<1[O1S7iO!#]<U[O1Q7i!#]<I[f[!#]<%[O2S7jO<O<!s;$7j!%aF$S7kQ7h!#]<,xO1S7lQ2C!#Z_$Q1?Q4!%d#&bO!#]<1m!#]<9lQ1o!sq$!#]<JxQ4!%d#&4!%d#'bO!#]<&b!#]<Eb!tp+!#]<&b!#]<'LO4S7nQ7mQ2sfcO!#]<,!%rs$7o!$b+&{O2S7p!#A{%5|!#[H&;Q5{!#\w,5{!#[f/!%d$+S7q!$7j,WfaO2S7rO2S7s!tc$s!#\%'!$~g/f`!ss,?f`!#\w,`!t70!$8x+S7u!zK&!t1$v!t+$!#<^a!#7w-!#<^<!{n%@!tX$!#<a+w!}#M!$_R$Q!$_M'5XO1S7x!uz%?Q5YQ!%&B+!yt8x!sJ$!$_7HXQ5X!$_7&XO2O<!$LE$`!y>/!t:$O<!#3z9!#cE,Q4wO2S7yO!#H40!s7%!~~,!s7$S7zQ7y!#cC-y!x90zQ!$>315zO2!y:+Q7r!t33r!sb,sQ7r!t$/r!t$0sQ1!%:g6c!#|?,7{!#Zk$|O2S7}!tD+fa!tC1!s6%!s|%vfa!zU-a!t@0!&-d2!t'%~!$aM-!wm'!#Av1!$?h'!$a%-JO3S80!$?]35^!$?]1S81!#Z0?!#Z6'!$`b,!s20!$?}$f1Q!$`wt!#?@CSQ!$`='S8!sVC!$aL'KO1S83O2S84Q26!si,O7S85!tZ;5eQ!%jKH!uYQ5fQ5j!#[}<5hQ!$AIH!#BcF!%2m'86!su`84Q!$_A-S8!tl,!$]T\!s+$!$@^0B012e!$]3@Q7\Q!$\u&5q!%hp%!$A%$7Q5t!s?$f8Q40!#T`%Q1@f!xh$8Q1?f7Q3~O2Q!$\&l!#~2%FQ15f!&B8,S89Q4_O2S8!%x;&OQ1@Q8:O2Q5yf3fgffQ!%Hz$f5!$[l%8fJO=!#8g$i2r3z18!s3$ri2s3H!s3&s!#8~LO4Q6tQ2!%_T$?!#l]$f0!#lh+2Gf\Q5HO2!#loDQ1TO2f0Q!#A'$!#>P/7oQ7pQ7qQ!#=@$7tQ7uQ!#<Fe3tQ3OQ!#^E+!#Q~>Z!tn&!vZ%S8;!vCMQ6z!vA'!$:G$FQ2DQ!%BG$f0O2!&<M&!v]&1!vJ7!#`@$8<!y#$^f0!sq0!%#V%8=Q2=!su+!#GV0]O1O1S8>f]!#GV1]O2f]O3S8?!#GVJ8>!#GV1]O1S8@!#GVV]O1Q8@!#GVI]f]!#GV%]O2S8AO<O<!s;$8AO<f=O4S8BQ8?!#GV+5{O1S8C!%Zt/7;!#GV%d!#GV18D!#@`88CQ1o!sq$!#@eJ{Q5{!#@e&{!#GV&dO!#GV&d!#GVEd!tp+!#A>&d!#GV'NO4S8EQ8DQ2sfe!#GV-e!~s%F!#@5&|O2S8G!#@80|!#>X+}Q7|!#@8-|!#>v/}!#FM+8H!#G^,]fc!s;%!#tH$s!#?9&8J!#@+/b!sp,~fbO3S8K!#@/'b!t70~!t7-L!zS&cO2S8MQ12Q!|vO!wP$^!|$,8=Q2{!{v'!y2%!vW08FQ8GQ8HQ!uB%8JQ8LQ!tE%!#3]_7Z!#3]LT!#3]1N!ueSi2t1bn0112t00020101f=!#Sp%t!s>1!s:%g01?H!#{9&TfHfG!#_NZ12Q8!$lr9L!#uy/8Of1Q6A!%XlbyQ3S!$X;5!srW6C!wi1!#`I{!#]n46B!&@HD!#~c-!#CH9?!vKEOQ3t!#EZ'!#AwZ!x`1OQ2p!%j|$?f4!#mR'4!s9$!#^d'88!#3Y%1@!#A@$1?Q3~Q1ZO2!&&fTf0!#lR&f=fQfSfXO!#@4$!#]JN>O8!#lIY\fO!$&1~!|_4!#4#2!$v3D!$uHP3yQ!$u:eS8P!u+0!$t}&Q5AQ!$tsHS8Qf0f[fdfef\fN!$tv/!xBIEOJO6i2u3Hf!$rq$u!s+$G!$tk<i2v1a!sd$v!$L-%c!u3$gQ6[O3O2g01@nS8RfP!s:+6Q6ef5O6Q6Wg01BV!$Nn%Q6UO2O6!$[;+6VQ6ZO3O1g01DES8S!s8&2!%:;%l!s+$!$vk$l!#:@%6Q!#:8$!$^i$SQ1@!%pE$!$b?,6K!$b81!sQ$!%7v$O1!$b=3!$Iw8!se$!$``$!s1%!sm&WfXO2O1S8T!$K\,6m!$`'/S!$6c18U!$`'+!s2$O!$`'953!$`'$8V!t'$!$`'+S!$`'7S!$`'+S!$`'O!$MJ+6n!$Lz'!$_o6!$]x+8T!$]`&eQ1RfWO1O1!$^m/WO!$_H&53!$_HIWO1Q6oO!$_HG8V!$_H,oO!$_H8!s>0!#MM?6p!$^y-w2Ez!|p$w!$^w+!x\$U!yK&S8W!$^e$2<Q1!$^y'Vf0O1!&%G,f!&`J$!}z%S8X!s<&0!#Jz%!s['1!s[&S8!$_Z%Q8Y!sQ&2!sg-g01Emf0O1!$_9=tQ2<Q8!&`]$tf0!$TC$1@O2S8Zf1O2S8[!tF&8ZQ!&c664E!s=%4RQ4FO1!u1'\!s7$HO!v+'4I!&bt$8]!u$']!sH$K!sY'g01FN!$a8C!&bk08!#T]$!&bk+Y!$<\$3S8^Q4!%%O%!s;$O3S8_O!}9'Zf[!~R4!s@%[f\!~A+!~]2]f^!~\8dfbfaQ4[f^Q14fb!%2k$8`Q!$C$-!s5$O2S8a!$C$/^Q8`O2S8b!$C$E8c!s^&8a!#U>+8b!$C$E8d!#41'!$mv$Zf^!~S&Zf^O2S8!%}H,O3S8ffZ!si3g!#4-,g!#4-3O:!$Wj$!sz&YO2S8hQ1_fY!~u;!~g-^!~g4^!~g+4Z!~gJ!sY&4ZO1S8i!~o>1a!ww/!wm%8cQ8dO9S8j!~1/x2E!$/=$x!~12\f]!~0%kQ!&sV'!$h23!uW-]!uW4]!uW,n!uW/S8l!uZ1S8mO1S8n!$J'%cfaf`Q4wf]Q14fa!#kB$8o!z%1!%<j%8p!z%0]Q8oO2S8q!$XBK8p!y~-q!$XBFS8rO1S8s!$hV9!w>9Q2TQ8f!yu-f!yu:S8tQ15Q!yo&!$fg$S8u!$eB/!wM'h!u'$>!s/&2ZQ1!&qx%3S8v!tm4!t#0!$fl-8jO1S8w!#S,&x!$fV1]!uR$!si;!tK%f0Q!t@$!sl'!$fQ7X!sR&]!sR$S8yO2!s=%8sO2S8!#ol&!t80f0O2S8{!$fW'K!yl%!$fW,Y!#ZO$|!#J$$8|!$9b%WO2S8}O!$fZ/8e!sK&e!sK&XO2S8~O2!x/0efcfbQ4Vf_Q14fcQ4VO2S90!z=0!s5$O2S91!z=0_Q90O2S92!#5@E9!#6y$2Q91!z@,9!#cQES94Q2TQ2Tf[f_!#4<%[!$WA$!#55,95!z',!s2$!z'4Z!#4z'[fZO2S96!wn&Z!wn&_!wn$!wk%Z!}R&!v;-!v1%93Q94!$Rz%97O!$g+3\f`!#i='\f]!#s_$!wC$[O2S98O2fPQ2Z!xC2^!u#$S99!s`%99!sZ&\O!$ku11\f_!sR&:!sR&:!sR&]!sP%!xH-jfhfgQ4_fdQ14fh!#iU$9;!xH1;!xH&<!xH0dQ9;O2S9=!xHG>!x<'<!xH-=!xH7S9?!s73@!xK&`fd!we&`fd!xK3A!xK-A!xK7_!xK+`!s2+_f_!xH&d!xH-_!xH&!v;-!v1%9>Q9@!&Ey'!xE2a!tC$!xF+b!tR&!w?$!x_&!$lM/Q2Tfcfg!tb&cfg!uH3B!uH-B!uH4S9C!#a'$_fb!t~&mfkfjQ4jfgQ14fkQ4jO2S9D!x;1D!x;&E!x;0gQ9DO2S9F!x;GG!x/'E!x;-F!}]GH!$lr<d!&Bv$!w[$c!w[&h!w[-c!u[&nflfkQ15fj!v+,S9IfhQ14flQ9IO2S9J!uj1J!uj&K!uj0hQ9JO2S9L!#;`K9K!ug-LQ!$l|I!#8L0!#m=0gO1O1S9Mfg!#m=1gO2S9NfgO3S9O!#m@J9M!#m@1gO1S9PO!#m@UgO1Q9P!#m@Igfg!#m@%!u,$QO<O<!s;$9Q!%~t%9RQ9O!%q92k!x0/Sf!zl$TO1S9UQ2CfnO!%H=/9TO2S9!$~Y$mfnO!#md09W!#md89UQ1oQ9TO!#mdJ9TQ9T!#lu%9T!#md&nO!#md&n!#mdEn!tp+!#md&!uB$!v4$XO4S9XQ9WQ2sfoO!#md,o!u~%Y!&C$/!#Ut,S9ZflO2S9[O2S9\!#m}/9[!#7~+j!s7'S9]Q9[!#n0,9[!#lw-9]!#lw+9^!$/E/!#Er,S9_fmO2S9`O2S9a!t0$sQ1@!tY%b!#nB/l!tS1!sI%cfl!$/R,l!tP0c!tP-d!s[&!t;$e!%HyJ7P!$/[,!%H?'BO3S9f!%Hq;!%IM+AQ!sM/!$bzCff5!%HK$9g!%i]1!s1%!%Hp%!%H[&!$/n~!$/n9!$K@,qO!%I/X!$M<$!%I/J!$0\$;O2S9h!$[O0!$-lb!sv&5!#mII!&;f96B!&;9E!$1J;!to@5bQ3OQ!&HCM!$cOa!%M;$!%hM4!&>X\!&zF'83O1S9iO2!uB'6!$_fd!s+$!%KZD!#3B%0!&s_$!#3,%!#Jj$Q3Z!#F/+f5!&^#,2!#Zx$9jQ!&>s'1>f9!%gV$!&J?%5w!s_+8!s_+6Q9iO3!s\+!s+J!%LAP@Q14fsfqO2S9k!u5+1foO3S9lf1Q9kfrfqfof2f7fEfTfUfa!$2C&!#kWL!#]~+gQ2ZO!x0$meS9nQ9m!#?M2h!#?M$ofh!#?M1hO2S9pfhO3S9q!#?MKo!#?M1hO1S9r!#?MVhO1Q9r!#?MIhfh!#?M%!u,$sO<O<!s;$9s!&-^$S9tQ9q!#?M2l!#:l-ufkO2S9vO1S9wQ2C!#<e$!#?M,vO2S9x!#?M%o!#?M2y!#?M9wQ1oQ9v!#?MLvQ9v!#?M&v!#?M&oO!#?M&o!#?MEo!tp+!#?M&o!#?M'YO4S9zQ9yQ2sfp!#?M-p!u~%{!#?M%!#=n$|!#?40!$MX+9aQ9!$MY,Q9!$MZ/9a!#=W,}!#?%/o!w;/~fnO2S:0O2S:!%gE$s!#>%&:!~e1m!t&,efm!#>w,m!tF0e!tF,:3!{1&!t1$4!#>wD80!$z4$:5!s:&:5!$G,,:6!#>;3!#>',7R!$Fr-O4S:7!$Fi~!$Fi8b!#=yc!#:X$!#=y+5f!#:]F!$y\D!#:$V5b!$d'0:8!#=GD!$y&O!$'=F!$z+':9O8O8S::!#;@jS:;!#;CD3O2S:<!#;F,3!#Qg$:=!$sY&?f1Q3!$8Z'f5!#;F$:>!#;F,!',d,7!#4c-!$sf$5wQ1?Q3}!$t4$:?!#;:jS:@f0Q!'0/+fpO3fjfpfsfrQ1\flfpO2f2f>fFfTfVO<!#;,S1?!#Ux'hO!#XQ,!$v6%!#;/0!&jb$:Afi!#;/1iO2S:BfiO3S:C!#;/J:A!#;/1iO1S:D!#;/ViO1Q:D!#;/Iifi!#;/%!u,$EO<O<!s;$:E!&^H%:C!#;++9[O1S:FQ2C!#8'$Q1?Q9]!#:`%p!#:`1:G!#:`8:FQ1o!sq$!#:`J[Q9!$d>%Q9[!#:`&p!#:`'p!#:`Ep!tp+!#:`&p!#:`'ZO4Q:GQ2sfq!#:]-qO!&EE+!#9G$H!#:Z/:0!#8t':1Q:0!#:Z,:0!#9:-:1!#9:,I!#:Z/p!vP,foO2S:JO2S:!%2t$s!#9a'L!}y0n!t#,4fn!#:W,n!tC04!tC-M!zY&!t1$N!sE$;Q!|]3qO3S:OfkfqftfsQ1\fmQ2Z!|a$:fGfUfW!|a_e!#b51!|b&!%K2,ffeO2S:PQ1_fe!#_}%j!#_}%O!|Q,!%@1%_ff!#`5%qfofnQ9ZfkQ14foQ9ZO2S:QQ!#_~-!s5$O2S:R!#_~/kQ:QO2S:S!#_~K:R!#_~+:S!#_~JS:TO!u]'gff!s2&_ff!u]&k!#b\&:T!#`Q>j!#3y$Ufj!#3y1jO2S:VfjO3S:W!#3yKU!#3y1jO1S:X!#3yVjO1Q:X!#3yIjfj!#3y%!u,$Y!}:$jfjQ:YO<fJO4S:ZQ:W!#3|,`O1S:[Q2C!}J'?Q9!$2r$!}\$!#3|0\!#3|9[Q1o!sq$!#3|J`Q9!&|2&9!&|2'q!#3|'q!#3|E!sO'!#3|+q!#3|'[O4S:]Q:\Q2sfr!#4#-r!yI%^!#4&&!~r$_!#4&0J!~G,KQ:J!#4&-J!~e0K!~e-`!#4&/q!#G^,:afp!sJ%b!tw$s!#34'c!#4&/!&dG+:Nf!&dF,f!&dE/:N!tC-!#_T&pO2S:eQ12Q7@Q!%Ja&m!}z&xfvfuQ15ft!tc/ffrQ14fvQ:fO2S:g!~11g!~1&h!~10rQ:gO2S:i!~1Mh!~1-i!~1K!u4%!}u%r!#mS'\fnfm!}w%!#6#R!#q_&ffj!#5g'jO!#q?0:j!#q_+!s2$!sF1feO2g01Fo!sk$2Zfef2f9f1f4f0O9O6i2y3Hgb!t@$yi2z3Hf!s3%z!s+$b!#wP%!#r;,!#r1$9GQ9HQ9CO:fbO2fl!sF;!#z;$`f_f^Q!#kM$!#hN/9YQ9\Q9^!}s$2Q9bQ9dQ9!y%%!%1rN!t%P!#G952!%1{37`!#e`58Of1Q5}O4S:k!#N9~!#N97!'%I,!'YN[!&L+2!$mcG!#MoV3i!#Mo1l!#Mo,7e!#LM[!#LG'm!#LG6uQ1>Q:<!'UM&:=!'UE&Z!#Kq-!'h^$!&Hc$3O2Q:>!#L4,@Q1F!'hW$O!$kr&!%AC&!#5|&!'I4,S:!#B@$!%@3K!#LG<!#LA'o!#Bb$9lfofrfnfqf2fEfUf`fdfe!#BNU!},Q!%1g&rfqfU!%1gUZ!t>S!%1g%14fsQ:aO2!%1nXjQ4jO2Q!#_i$!#\j/9{Q9|Q9}Q!#[C$:2Q:3Q:4Q12Q!%$z^1FQ9I!$$s$:pO1S:q!#\,$!#`Y&:pO2S:rQ1mfmO!%%8;:qQ:!#b_IQ:pQ:p!#>u%:pO2O<fm!t,&!#?3+!t:$O<!wK:!#x''9ZQ9uO2S:sO!%$'0:!',~2:sO2S:tQ:!',~-:s!#=r/tQ!%$649_Q9!#j_%2Q:HQ:IQ!#L3$:LQ:MQ:N!&aaA!#7>/!&ag<7!+1_$!'lC-@!%ZZ+:u!#_L&u!sq4A!sz37O!sm+!#x#'3e!&Af'S:v!#wx3:v!t6&w!#`S-xO!&A>G!#`b$S!'l{0f!%%567T!%[v/:y!'>^/7!&Atw!#:/E!&?c,hO7S:z!srX!$e3$!#8x,{!#xCGLO2S:|!#xCS!u{Q!%'UK3u!#8\$}!%'R1!%'O=5lO7S:~!u%s!&bo9;O6S;0!%'m?!s`:<O6!%+,%S;1!tzC!%'[a:}Q!&cvk!y3%!$loK!#@sV6C!#@s0;2!#@s,5nO8S;3!#zii!+@g$!%[A0B012!'8f$f!#6HD!#Nq-4O2!%[O&!$k`$@O2Q:>!#7T$!#8[,1FQ3~f3O2S;4O2S;!&ds&7Q;4!#8\,;!sh%S;6!&d#&uQ1>f;!sT&2!sn$}Q3~O2S;!%wl&f<Q9j!#B{$\Q1?f:Q3}!#9H&f:f9O3Q7^!#C</9!%[z$?f8!%n7$!#BNG!#g{N!%[U5!s+$!&d|%S;8!%0%':fQ15fs!#Ve/;9!#;[%!vZ$;9O2Q5yQ:Of3f1!#_#&mfwO1f5!&du'8f9fGfWOC!xw$!#A&$!+Bh$!%/}P9EQ!%/}?iQ14fmQ9!&0x%!%0+J!#B,P!%-dO9LQ!%-d5jfh!%-d-!%-@94gfgO2S;:!%-@,!#[g$!#Y4/:^Q:_Q:`Q!#Wh$:cQ:dQ!#Vn$!$~g^;:!$~g,!tER!$}GS!$}B1J!$}BAHQfcfgQ2ZfaQ9nfUfTfKO8!#HaR!$t|%if\!$t|U!t:Q8PQ8Qf0fhfqfrfif[!$r:UR!$r:${3Hg!$r:${i2|3Hg!#Gh$|!&h-Av!sL$!$rmC!sR%!$XE%c!u1$yQ8!#G;$8RfX!s5+6Q8>f=O6Q8ng01J5!$^x+!%4/$l!sJ$!$b?'8mQ8rO3O1Q8S!s3&2O!%le$x!z2&8k!$i9%!$`@<!$`--4nO1S;;O!$_y,S;<O1S;=Q!$]|TfZ!#\N'!s1$O2S;!+~&-!$]}&;?Q!$]l88v!t?2;?Q!$]&2!#ir%XQ8vO2Q!$\$0;?Q!$[v-!$VZ4!+`H$S;@O2Q1?Q;@Q!$[n2;>!sA&>Q!$[d>!$XO,Q2Tf[!uo,[!$Yf=!$Y],!u4$!$Y'7!$Sd0]!su%98O!&A+3^!tC&99!#`t/;Af]O2S;BQ7G!v;-!$Q6'_f^O2S;C!tY&^!tY%!s0$!#d|$ifgffQ4^fcQ14fgQ4!sV$!$Sd0;!$Sd%;!$Sd0cQ;DO2S;F!#dmK;!$Sa,;F!#oxK;G!#<6$H!$bL47HQ1_!$bG$!#rW4;GO2S;IQ!s_/!#p40bO1O1S;JfbO3Q8K!#ouJ;J!#ou1bO1S;K!#ouVbO1Q;K!#ouIbfb!#ou%bO2S;LO<O<!s;$;LO<fBO4S;M!u=$!&rP-_feO2S;NO1S;OQ!'m>4;NO2Q4!sw$P!#W38;OQ1oQ;N!#ovK;NQ;N!#Vz%;NO!'m&,4dQ4eO<fSO4S;QQ;PQ!'lA%!'l2-!#=]&RO2S;S!#EP/;RO!#W,0!sK%TQ;R!#EO-R!#W,-;T!#my+;U!#W0+!#?;$S;VO2S;W!sy$sQ!$WK%;X!#G?/gO2Q9O!t-'fg!t,/9!#o$,;YQ9!v@$!#nv,e!|x&pfnfmQ9ufjQ14fn!#Y^$;Z!|x1Z!|x&[!|x0jQ;ZO2S;\!|xM[!|x-\!|xM]!u$%8vO2Q:P!#`uM!'g_$oQ;Bg01KaS;^f^Q2Zf]Q!zQ%!x[3;SQ;UQ!w=%;XQ!vW,IQ!&8]&!$pH$S;_!&8^O!tW+!tEP!$$r5jO3S;`fdfjfmflQ;_f2f8f@fNfP!#eCM!t]&O5!%|U'!&@Q,!&@G$7EQ7FQ;AO:f]O2fg!sF;!%|k$[fZfY!vsS_!txMS;a!vZSmQ!#hj&;`!vL$iflf2f@fPf[f_f`!vMU!tPR!#hj&mflf!zsVS;bfU!tAS!#hm%;Z!#hfM!t>+cQ1O!xS$O!$8:3!+b@$;dfc!$'?'8MfcO3S;e!#:>Kd!#:>1cO1S;f!#:>VcO1Q;f!#:>Icfc!#:>%cO2S;gO<O<!s;$;gO<fCO4S;hQ;e!#:>/89ffO2S;iO1S;jQ2C!'}k$!#:>,i!#B-$!%\1$!#S`0k!#:O9jQ1oQ;i!#:OLiQ;!$:;%!t>$!#:O$jO!$'G&j!$'GEj!tp+!#k:&!u?$!uz$TO4S;lQ;kQ2sfk!$'G-k!#6v$m!#;D%!#:'$n!#;:0!'Mv+;WQ;!'Mk-;!'Mk/;!'Mk+S;o!#k9,IfiO2S;pO2S;qQ!#;/'hO2S;r!#;//hO2Q9q!#;/'!+%6/9p!t,-sQ:BQ!#p9J!{^&!#p9$S;t!#p</4^!&O+$;uO1S;v!td%w!xn-uO2S;xQ1mfh!vK%!$Qe9;vQ;x!x_KuQ;!+oy&;uO2O<fh!t0&!x-,!t=$O<S;z!~{:!#@@,Q89O2S;{O2S;!$Q-0;{!#@A2!sK$}Q;!%x~-;!%x~/;!%XF,;~!#@A-Q4g!s<$<0!x6+Q!xG$<1!tD1p!ss,qQ;p!t9/p!t90!'mn,<2Q9V!y6,iO2S<3!y60iO2Q:C!y6+i!sp/:B!sp-4Q:V!#r$M!#qG=!$j'+[!#q&%!#pj$<5Q!#p`@!#s\$y!#p1-!%r-+!#pU/S!&Mn/<6!#pIb!#oX<!#o'B!%qk$!#nx~!#nxA!#j<$!#nh-!#nIF!#lo~!#lo$|!#lol!w&%!#lo4!#kZ~!#kZ-Q!#gV,9~Q9_O2S<!&bV$S<8!}v&<7O2S<9!&Dc+1flO3f3f1flfo!$w3$r!#gY3BfR!#gYY!#E~&4Q7CQ!#gY6!%-?2!#g1&!#=h$!#:{/;mQ;nQ;oQ!#9c$;rQ!#8}'!#e6G!#D3'FQ!#g15]fc!#g1E!&$N%<:!%nK<eO1O1S<;fe!$Fa1eO2feO3S<<!#BOJ<;!#BO1eO1S<=!#BOVeO1Q<=!#BOIefe!#BO%eO2S<>O<O<!s;$<>O<fEO4S<?Q<!'I9,;VO1S<@Q2Cfl!#BE&;!&xW$mfl!#B=1<A!#<W8<@Q1o!sq$!#<\JVQ;V!#<\&V!#B=&l!#B='l!#B=El!tp+!#=5&l!#B='VO4S<BQ<AQ2s!$-u$!#B=&mO1O2S<C!$g>&TO2S<D!#;p/9T!#@p+VQ9T!#;p,9T!#A6/V!#:~,EQ9x!tV$s!$M'&<F!#;p/jO2Q:W!#;p'j!#;p/!sp/G!z4&kO2S<HQ!|3R!w1$!#nC,<!#nC-!xk%!v80<CQ<DQ!u5+<FQ<GQ!tE&N!tES!#nC1E!#nC>S<Ig01MCS<J!#Up$\fPfOfFO6!#N8R!#nD%dfW!#UmTS<K!t=R!#nG&cflfmfdfV!#nGM!tC+LfMOJ!#l+%{!s+$|!#mhOv!#mh0!s5&6Q;=g01Ng!#lS&;;!%aF0;<!#mZ,!s3%!#mZ'!wj&1!x&&0!x&&x!s+$!'Y]$!#IQ$j!s21012w!z,&8W!%aq%!%Zb5!%Z?'f!%Z:$!#|[$S<M!s<&0!+]N/!%Zb%{O3S<N!#}p%<N!sQ&2!sg-g01PO!%ZbF<!+VP$tQ!%ZO/=O3Q4LQ4MQ8^Q8_Q2[Q5!'B^$Q!%XK/[Q54!s=$!%XH1[Q4n!s>,!#9&%!#p6?!%Ve,!%b\+ZQ2`O2S<O!#l:/<P!sM&a!sM,aO2S<Q!sM1R!#`I1!%Vl'!%VcGjQ8iO!%`|7!s>1!#>+1!%Uc0}4Et!,j&%}!%Ue+[Q5I!%eF$<S!%UbCjQ;;!t>/S<TO1S<U!#t9S<P!#sp%<VQ!%R^>2`!%RU,<W!t12<V!#t'<<W!#t'3<V!#t'1`O!#t'3!xQ$!+^~%<X!#t'3<O!sA&O!#t'Q`!#t'+!%i:1!#t'7!u4$!#t'9!%N1/!su%!#t'9!tC'^!tC4S<!%S`$<Z!#t26!#t%,!tW$!#r&%<[!#r&<<WO!#r&/;IQ!sU-!#d$Q!#kN%!#iO&!tR$!#iOW<ZQ!#iJ$`!#iJa!y,$\!#iJ~!#iJ%!s%2:6!#S,'!$}vD!${\D:!%~}+!$yN$!#MGX!tw4?f0!%P,%!,=2$3Z!z^$YQ1ZQ:nO!$l;%3]Q!%}e%!,%KZdf0!#lJ'<\!#lH'9!w[S!#lHD<Y!#lH@<Y!#lH/a!xU^!&g<,!$\7D:l!$Y//!&&q_5yQ1?f1!&&s$Of4f!x%%!#>4&]!#3|&Ff3!xF%S<^Q3[!s=+Q3}Q1!$X>H!&&~:!#n7&!#n5+!x:TQ!#lw$cQ!#c%$;wQ;yQ!#a4;;|Q;~Q!#_o$<1Q!#^{'<3Q!#^=3!wo3!$Q9=7P!$P='5[Q5]O3O3S<_!%I&8AQ<_!%HwK!$O`06!#^U,6!#^a=Lf6Q5_O4S<!&Qy\85Q!+1>]!+/y<5l!&OhI!#\mD8!#]{D2!$HR/!#[ok!&O8I!&O;,!#<N$5Q5!$o}$!+,#&5u!%Cv$!&O7%!&O,$8!&4k%!sY$!,X6$Q1?f7f8O2S<aQ5v!}$D!#6IC!s+$!$Fd$!&OX2<8Q<9!&O-$!#]N1!#]L&BfRO?!}`-!#]JV<IQ!#Pe$`!#Pe,<KQ!#N7b<W!#N7/!s5'6Q<Ug01Q1Q;;!,cE$!#H@&<T!#N0,!s3%!#N0&}!#GM%<S!$<dCk!#GB3bO1S<c!#GBTR!#GB&d!#GB@a!#GB-e!#GB2d!#GB=e!#GB4d!#GB1a!#GB4aO2S<f!#G#%f!#GB4Q!sA&Q!#GBQa!#GB+!&151!#GB8e!#GB<a!#GB0a!#GB<a!#GB+!tC2S<g!#GB$h!#GBBe!#GB,i!#GB=e!#GB4i!#GBje!#GB[h!#GB%a!#GBS!s%&!'K^8!$cZ%!+R1$!#9qC!%A5Bg01RXS<j!sB5!#mE5g01S<S<k!%Bn&OQ!'9+'!#R@$!%X/&g01S\!sy5<kO5S<mO6S<n!tf,XO!+m#QA!#Sb+3z!#WO%{O3S<oQ5P!#7G:f0fi!#K3%!|v$pf9f=!+l}/!#K5~!#K5%1!++27!,h,4!xb2<`!%Ju+U!+<1-!xoE!#KzD!wQ/!#LDC!t4;!%H4D!s_:!'>9+7a!&MS,!%H'$!#?2d!wJ7?f0!%GG$<o!#4#%6Q1@O3S<qQ7]Q1Of7f6O2Q<q!y\%Q!%G%ep!#Mo+fiQ<pf8f=f@fNf[!+$8N!zA%!#MsEg!#MsAg!#Msk!#HJ2e!,0G?!#N>D!zLFl!zLD!'4~C!'4F,!'2r+!&SE`!#`|'A!#4@+Q3ZQ<]Q<^Q!'2UN!yS%!#N{,=f@f[f_!&R{M!#Ny~!#Ny:!$-5+w!s/&<5!#N=C<6f2Q5_!#Mq-gf7Q7T!$,?]!&w8?5h!&w8ul!$rI?;0!#NN~!#NN1!#=`IQ!#=['!&V:%TQ3j!&V:$!#=['Q<m!%YVD!#Of,!#8HP!$,d?5b!%6B1!t1'!,xi/Q!#8r+O!$,sz!$rFF!$qa'6!$qa,;6f7O!$qV+9!sI&1Q!$qK+:!#QK09!#QK'!#3P$:n!#3P,7^Q1Of:f9!#Io&f!'je$!#:A%<a!#:AC!#:MO!s+$!$qS5!#Qs5fk!#Qu4?fBf]OA!#4^,!#Qw_a!#Qwqe!#Qw0e!#Qw'cg01T@!#Qw4b!#Qw-b!#Qw/!#y%9}!s+$!#y%A!sb:w!sb'012l!sJ:!&\d$ti2~4Hcu!v|%~!sX$^!sX:^!sX&305Hcei!sg$3!v<%`!s+$V!ti-V!sk:!sJ%t!#Q2-Q2CfKO1!-SuL!sV9!-Sy,!tP$H!s+$!,@k$J!s+$K!s+$L!s+$!,@}4P!s+$!,A'%!s+$S!s+$T!s+$!-Rjki312I!tj$3!st%=f0O!sl%=o").
Qed.

(** ** Entry points, on the guarded tree [scan_tree] builds itself *)

Lemma scan_tree_budget : forall t maxc bl m M,
  0 <= maxc <= 285 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  Budget bl m -> 0 <= m -> m + (maxc + 1) <= M -> 3 * M <= 65535 ->
  Budget (snd (scan_tree t maxc bl)) M.
Proof.
  intros t maxc bl m M Hmc Hlen15 Hbud Hm0 HmM HM.
  unfold scan_tree. cbn [snd].
  set (tg := t_setlen t (maxc + 1) 65535).
  assert (H15 : forall i, 0 <= i <= maxc -> 0 <= t_len tg i <= 15).
  { intros i Hi. unfold tg. rewrite t_len_setlen_other by lia. apply Hlen15. lia. }
  assert (H0 : t_len tg 0 = t_len t 0)
    by (unfold tg; apply t_len_setlen_other; lia).
  destruct (Z.eqb (t_len t 0) 0) eqn:E0;
    (eapply scan_go_budget; try eassumption; try lia).
Qed.

Theorem scan_tree_counts_gen : forall t maxc bl s m M,
  0 <= maxc <= 285 ->
  (forall i, 0 <= i <= maxc -> 0 <= t_len t i <= 15) ->
  Budget bl m -> 0 <= m -> m + (maxc + 1) <= M -> 3 * M <= 65535 ->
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
  (* [m] and [M] must be given: neither occurs in the conclusion. *)
  destruct (Z.eqb (t_len t 0) 0) eqn:E0;
    (eapply (scan_go_counts_gen _ _ _ _ _ _ _ _ _ _ _ m M);
       try eassumption; try lia).
Qed.

(** ** SEAM A, DISCHARGED

    Every symbol either stream uses is positive in the TWICE-scanned table.  The
    two halves are the two reasons a symbol can be positive there, and they need
    different facts: the distance tree's symbols are counted BY the second scan,
    while the literal tree's symbols were counted by the first and must SURVIVE
    the second.  Both come out of the same equation — which is the argument for
    generalising the count rather than proving a bare monotonicity lemma. *)
Theorem scan_keeps_pos : ScanKeepsPos.
Proof.
  unfold ScanKeepsPos.
  intros tL maxcL tD maxcD bl p1 p2 s HmcL HmcD H15L H15D Hfresh Hp1 Hp2 Hin.
  (* SUBSTITUTE the two scan results away rather than rewriting with [Hp1]/[Hp2].
     THIS IS NOT COSMETIC.  With [p1] left as a variable, [assumption] and
     [exact] have to decide whether [send_tree_items (fst p1) maxcL] and
     [send_tree_items (fst (scan_tree tL maxcL bl)) maxcL] are convertible, and
     the only way to try is to unfold [send_tree_items] -> [send_items] at its
     LITERAL fuel [Z.to_nat L_CODES + 3 = 289] over a symbolic tree.  That is the
     fatal cell of the fuel-conversion cost model: a match-bodied fuelled
     definition whose scrutinee can step.  The first version of this proof was
     killed at 700 MB and 99.9% CPU with flat RSS -- expensive conversion, not a
     runaway -- and every step ran in about a second once the terms were
     syntactically identical. *)
  subst p2. subst p1.
  assert (Hb0 : Budget bl 0) by (intro s'; rewrite Hfresh; lia).
  (* after the first scan the allowance is 286; the u16 wrap is at 65536 *)
  assert (Hb1 : Budget (snd (scan_tree tL maxcL bl)) 286).
  { apply (scan_tree_budget tL maxcL bl 0 286); try assumption; lia. }
  (* the second scan's count equation, at that base -- the whole point of the
     generalisation *)
  assert (Heq : t_freq (snd (scan_tree tD maxcD (snd (scan_tree tL maxcL bl)))) s
                = t_freq (snd (scan_tree tL maxcL bl)) s
                  + hid_zcount s (items_syms (send_tree_items
                      (fst (scan_tree tD maxcD (snd (scan_tree tL maxcL bl)))) maxcD))).
  { apply (scan_tree_counts_gen tD maxcD (snd (scan_tree tL maxcL bl)) s 286 572);
      try assumption; lia. }
  assert (Hnn1 : 0 <= t_freq (snd (scan_tree tL maxcL bl)) s)
    by (destruct (Hb1 s); lia).
  destruct Hin as [Hin|Hin].
  - (* counted by the FIRST scan: positive there, and the second scan can only
       ADD, so the u16 never wraps it back to zero *)
    assert (Hpos1 : 0 < t_freq (snd (scan_tree tL maxcL bl)) s).
    { apply (scan_tree_positive tL maxcL bl s); try assumption. }
    assert (Hz : 0 <= hid_zcount s (items_syms (send_tree_items
                    (fst (scan_tree tD maxcD (snd (scan_tree tL maxcL bl)))) maxcD)))
      by (unfold hid_zcount; lia).
    lia.
  - (* counted by the SECOND scan: at least one use, on top of a nonneg base *)
    assert (Hc : (0 < count_occ Z.eq_dec
                    (items_syms (send_tree_items
                       (fst (scan_tree tD maxcD (snd (scan_tree tL maxcL bl)))) maxcD)) s)%nat)
      by (apply (count_occ_In Z.eq_dec); exact Hin).
    assert (Hpos2 : 0 < hid_zcount s (items_syms (send_tree_items
                       (fst (scan_tree tD maxcD (snd (scan_tree tL maxcL bl)))) maxcD)))
      by (unfold hid_zcount; lia).
    lia.
Qed.

(** ** THE COMPOSITION, with no hypothesis left that is mine

    [cover_both_streams] with [ScanKeepsPos] discharged.  What remains are facts
    about the heap ([bt_init]/[bt_force2]'s results), the representation
    ([LensOf], the length of [cl]), and the two trees' length bounds — none of
    them mine, and SEAM D (that the caller sends at the [maxc] it scanned at)
    still sits with the dynamic seam. *)
Corollary cover_both_streams_final :
  forall (st st2 : TSt) (cl : list nat) tL maxcL tD maxcD p1 p2
         t0 hp0 dep0 hlen0 maxc0 t1 hp1 dep1 hlen1 maxc1 ol1 sl1,
  0 <= maxcL <= 285 -> 0 <= maxcD <= 285 ->
  (forall i, 0 <= i <= maxcL -> 0 <= t_len tL i <= 15) ->
  (forall i, 0 <= i <= maxcD -> 0 <= t_len tD i <= 15) ->
  (forall s', t_freq (ts_trees st TK_BL) s' = 0) ->
  p1 = scan_tree tL maxcL (ts_trees st TK_BL) ->
  p2 = scan_tree tD maxcD (snd p1) ->
  ts_trees st2 TK_BL = snd p2 ->
  DlNn (snd p2) ->
  bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_BL) (ts_trees st2 TK_BL)
          (ts_heap st2) (ts_depth st2) 0 (-1) = (t0, hp0, dep0, hlen0, maxc0) ->
  bt_force2 3%nat (sd_stree TK_BL) t0 hp0 dep0 hlen0 maxc0
            (ts_optlen st2) (ts_statlen st2)
    = (t1, hp1, dep1, hlen1, maxc1, ol1, sl1) ->
  LensOf (ts_trees (build_tree TK_BL st2) TK_BL) cl ->
  (19 <= length cl)%nat ->
  (exists bits, cl_bits cl (send_tree_items (fst p1) maxcL) = Some bits)
  /\ (exists bits, cl_bits cl (send_tree_items (fst p2) maxcD) = Some bits).
Proof.
  intros. edestruct (cover_both_streams st st2 cl tL maxcL tD maxcD p1 p2)
    as [Hc1 Hc2]; try eassumption; try exact scan_keeps_pos.
  split; apply cl_bits_total; assumption.
Qed.

Print Assumptions scan_go_budget.
Print Assumptions scan_go_counts_gen.
Print Assumptions scan_tree_counts_gen.
Print Assumptions scan_keeps_pos.
Print Assumptions cover_both_streams_final.
