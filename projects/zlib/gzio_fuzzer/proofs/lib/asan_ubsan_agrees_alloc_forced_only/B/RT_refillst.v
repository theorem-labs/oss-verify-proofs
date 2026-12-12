(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/A/RT_refillst.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 154 lines of code is new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_popfree R_popfree_B R_popfree_T R_getfrom R_prim_lists RT_state RT_rep RT_malstate RT_refillstmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_refillst () := KReplay.lz_vm "##d8I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state5regst00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1C!v:y6reg_wf!uX>t!tHq;RT_refillst5rf_n!tJ=3div!tKpA;R_sizeclass8MaxCount!wEG2!tV}?ClassSize_range!t8}9!t8+!{R82eq!{Q>6modulo!{U@1!yA}4rf_k!t,}7rf_newc!zJ=mul!sC=sub!sC=add!}sz7r_muser!v6}6rf_msz!~a~rf_au!t-}<!u7%_facts!wMz8kUserCap!t-z5kUMap!}P=of_natC!~219Datatypes6length!#<Ky4ckst00!uqz4r_st!vu{r_mfa!#<FzkFa!y$}4r_flI35stdpp4base5NoDup!#@T-5Lists7ListDef6Forall!#@u3!y=-option00C4!z#&!sh%4List9nth_error!zE=to_na!#<<,!t-:1K!zG~01!#:y74True!zcr!#<I/7rz!s3$!t0~ClassID!t0}6needed!#:g<pow!sC<7div_mo!sd44Znat5Nat2Z9is_nonneg!yx+9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW1!zD<4li!y<%!sw4:ZM!s1';!u2%!v|$!|@>!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#5VC2!slF7!uJI1!x^<8B!sq&!sH6!{O-CZ!sT$Checker_soundK!#J::1!yU=bool00K!sFA1!tZA=!tZ0!sR6!|E&4f!{05!ts%5False!#L2==mod_pos_b!u_%!w&G5!st<Bdiv_le_lower!sy<!~K,3!sD@!{PF!{%F5!sIE4!xO83and01C!sA8not!xi<:comparison!xo>!sL/2K!#=8<!#POo3Lib9LiaTuning9zify_done!y5Aneg!x:%!sM+5!vd$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#:,A!~q7!#:,:2!zuD5Psatz06!sOK5!sOK4!ys>3Pol01!#Ut?3!t6K!#7-<3nat!sEC1!ttC2!sGC!twL7!w~N1!sRN3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma sum_cls_upd : forall (f g : Z -> Z) (k : nat) (c : Z), 1 <= c <= Z.of_nat k -> (forall c', c' <> c -> g c' = f c') ->
  sum_cls g k = sum_cls f k + g c - f c.
Proof.
  intros f g k. induction k as [|k IH]; intros c Hc Hfg; [lia|].
  cbn [sum_cls]. destruct (Z.eq_dec (Z.of_nat (S k)) c) as [E|E].
  - rewrite <- E. rewrite (sum_cls_ext g f k) by (intros j Hj; apply Hfg; lia). lia.
  - rewrite (Hfg _ E). rewrite (IH c ltac:(lia) Hfg). lia.
Qed.

Lemma rt_eager_one : forall Σ Σ' c, 1 <= c <= 31 -> sec Σ' = sec Σ -> sec_nres Σ' = sec_nres Σ ->
  (forall c', c' <> c -> pr Σ' c' = pr Σ c') ->
  rt_eager Σ' = rt_eager Σ + (r_muser (pr Σ' c) + r_mfa (pr Σ' c)) - (r_muser (pr Σ c) + r_mfa (pr Σ c)).
Proof.
  intros Σ Σ' c Hc E1 E2 Hpr. unfold rt_eager. rewrite E1, E2.
  rewrite (sum_cls_upd (fun c0 => r_muser (pr Σ c0) + r_mfa (pr Σ c0)) (fun c0 => r_muser (pr Σ' c0) + r_mfa (pr Σ' c0)) 31 c)
    by (first [lia | intros c' Hne; rewrite (Hpr c' Hne); reflexivity]).
  lia.
Qed.

Definition set_reg (Σ : rtsA) (c : Z) (r : regst) : rtsA :=
  mkRtsA (lay Σ) (fun c' => if c' =? c then r else pr Σ c') (ca Σ) (ca_init Σ) (sec Σ) (sec_nres Σ) (aw Σ) (ql Σ) (qg Σ) (dep Σ)
    (fs0 Σ) (fs2 Σ) (fs4 Σ) (ia_init Σ) (credit Σ) (live Σ) (frames Σ).

Lemma rt_eager_set_reg : forall Σ c r, 1 <= c <= 31 ->
  rt_eager (set_reg Σ c r) = rt_eager Σ + (r_muser r + r_mfa r) - (r_muser (pr Σ c) + r_mfa (pr Σ c)).
Proof.
  intros Σ c r Hc. rewrite (rt_eager_one Σ (set_reg Σ c r) c Hc eq_refl eq_refl).
  - cbn [set_reg pr]. rewrite Z.eqb_refl. reflexivity.
  - intros c' Hne. cbn [set_reg pr]. rewrite (proj2 (Z.eqb_neq c' c) Hne). reflexivity.
Qed.

Lemma rt_eager_refill : forall Σ c, 1 <= c <= 31 ->
  rt_eager (refillΣ Σ c) = rt_eager Σ + (r_muser (refill_reg (pr Σ c) c) + r_mfa (refill_reg (pr Σ c) c))
                            - (r_muser (pr Σ c) + r_mfa (pr Σ c)).
Proof.
  intros Σ c Hc. rewrite (rt_eager_one Σ (refillΣ Σ c) c Hc eq_refl eq_refl).
  - cbn [refillΣ pr]. rewrite Z.eqb_refl. reflexivity.
  - intros c' Hne. cbn [refillΣ pr]. rewrite (proj2 (Z.eqb_neq c' c) Hne). reflexivity.
Qed.

Definition rf_nf (r : regst) : Z := Z.of_nat (length (r_fl r)).
Definition rf_au (r : regst) (c : Z) : Z := ClassSize c * Z.of_nat (length (r_st r)).
Definition rf_k (r : regst) (c : Z) : Z := MaxCount c / 2 - rf_nf r.
Definition rf_msz (r : regst) (c : Z) : Z := umap_size (rf_au r c) (r_muser r) (rf_k r c) (ClassSize c).
Definition rf_newc (r : regst) (c : Z) : Z := pfa_newc (rf_au r c) (r_muser r) (rf_msz r c) (ClassSize c).
Definition rf_mfa (r : regst) (c : Z) : Z :=
  if r_mfa r <? 4 * (rf_nf r + rf_newc r c) then round_fa (4 * (rf_nf r + rf_newc r c)) else r_mfa r.
Definition rf_fl (r : regst) (c : Z) : list Z :=
  r_fl r ++ rev (map (fun j => Z.of_nat (length (r_st r)) + Z.of_nat j) (seq 0 (Z.to_nat (rf_newc r c)))).

Lemma MaxCount_half : forall c, 1 <= c <= 31 -> 1 <= MaxCount c / 2 <= 8.
Proof.
  intros c Hc. pose proof (MaxCount_range c Hc) as (H1 & _).
  split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia.
Qed.

Lemma rf_fast : forall r c, MaxCount c / 2 <= rf_nf r ->
  refill_reg r c = mkReg (r_muser r) (r_mfa r) (r_st r) (firstn (length (r_fl r) - Z.to_nat (MaxCount c / 2)) (r_fl r))
  /\ refill_ca r c = skipn (length (r_fl r) - Z.to_nat (MaxCount c / 2)) (r_fl r).
Proof.
  intros r c H. unfold refill_reg, refill_ca, rf_nf in *. rewrite (proj2 (Z.ltb_ge _ _) H). split; [destruct r; reflexivity | reflexivity].
Qed.

Lemma rf_slow : forall r c, 1 <= c <= 31 -> reg_wf c r -> rf_nf r < MaxCount c / 2 ->
  refill_reg r c = mkReg (r_muser r + rf_msz r c) (rf_mfa r c) (r_st r ++ repeat CkIdle (Z.to_nat (rf_newc r c)))
                     (firstn (length (rf_fl r c) - Z.to_nat (MaxCount c / 2)) (rf_fl r c))
  /\ refill_ca r c = skipn (length (rf_fl r c) - Z.to_nat (MaxCount c / 2)) (rf_fl r c).
Proof.
  intros r c Hc HW H. pose proof (ClassSize_range c Hc) as (HS & _). destruct HW as (_ & _ & W3 & W4 & _).
  assert (Hlt : r_muser r < rf_au r c + rf_k r c * ClassSize c).
  { unfold rf_au, rf_k. assert (1 <= MaxCount c / 2 - rf_nf r) by lia. clear - W4 H0 HS. nia. }
  assert (EP : populate r (ClassSize c) (rf_k r c) = mkReg (r_muser r + rf_msz r c) (rf_mfa r c)
                 (r_st r ++ repeat CkIdle (Z.to_nat (rf_newc r c))) (rf_fl r c)).
  { unfold populate. fold (rf_au r c). rewrite (proj2 (Z.ltb_lt _ _) Hlt). unfold rf_mfa, rf_fl, rf_newc, pfa_newc, rf_msz, umap_size, rf_nf.
    f_equal. }
  unfold refill_reg, refill_ca. rewrite (proj2 (Z.ltb_lt _ _) H). fold (rf_k r c). rewrite EP. cbn [r_muser r_mfa r_st r_fl].
  split; reflexivity.
Qed.

Lemma rf_msz_facts : forall r c, 1 <= c <= 31 -> reg_wf c r -> rf_nf r < MaxCount c / 2 ->
  0 < rf_msz r c /\ rf_msz r c mod 0x40000 = 0
  /\ rf_au r c + rf_k r c * ClassSize c <= r_muser r + rf_msz r c < rf_au r c + rf_k r c * ClassSize c + 0x40000.
Proof.
  intros r c Hc HW H. pose proof (ClassSize_range c Hc) as (HS & _). destruct HW as (_ & _ & W3 & W4 & _).
  assert (Hlt : r_muser r < rf_au r c + rf_k r c * ClassSize c).
  { unfold rf_au, rf_k. assert (1 <= MaxCount c / 2 - rf_nf r) by lia. clear - W4 H0 HS. nia. }
  unfold rf_msz, umap_size. pose proof (round_fa_ge (rf_au r c + rf_k r c * ClassSize c - r_muser r) ltac:(lia)) as R1.
  pose proof (round_fa_aligned (rf_au r c + rf_k r c * ClassSize c - r_muser r)) as R2. lia.
Qed.

Lemma rf_newc_facts : forall r c, 1 <= c <= 31 -> reg_wf c r -> rf_nf r < MaxCount c / 2 ->
  rf_k r c <= rf_newc r c /\ rf_newc r c * ClassSize c <= r_muser r + rf_msz r c - rf_au r c < rf_newc r c * ClassSize c + ClassSize c
  /\ rf_newc r c * ClassSize c < rf_k r c * ClassSize c + 0x40000.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_refillst ()) [] "#&M6p%1p%2p%3p%4p%5p%6p%7p'2g0000g001OS1!s-$mS11g002HS12g002dS13g003BS14O1f0O2S15Q12f0Q!s?%gS16Q!s%,4O1O1O1S17O1S18O1S19O2O2g004Lf1f!s1%5jS1:g006Ff3O1g007fS1;g008CS1<f2O1!t+%9fS1=!s{&S1>!so&:Kf3f2O2Q11!s%$2Q13Q1=!s%1!sZ&?!s,%@O1S1AO1S1Bg00<5S1Cf3O1O2!sd$!s2$!sk7!s%5A!uV%!s$,S1DO1S1E!s2%FO1S1G!tv&=YS1HQ!vv$>3S1I!t7+B!sE$>SS1JO3!u>0BQ1Cf4!tg-4O1Q!sw%Q!sr$Q!sm%4!sm&Q1JO3!sc%g00?1S1Kf6f5O2S1Lg00@PS1M!s7'N!t8-g00B2S1OQ1NQ1Cf5O1O2S1Pg00BOS1Qg00BlS1Rg00CIS1Sf6!wl$DhS1T!su%!u8$FIS1U!s6'S1VO2Q1:Q1VQ1RQ1P!t#+!u4%:!s9$RQ1OQ1L!sB+!w<-!vZ$WO1S1XO1S1Y!s_%O!z%$!v<-6!v<-6!v<97!v</g00Gif9f8f7!ty$5!st$:Q1JQ1Tf9f8O2S1Z!v:&!sk+ZQ1Y!v}0!u1$U!sV%!u:$K!s2'Cf8!u\%S1[!sL$Sf9O1Q1ZO2S1\!uq&\!s@$[Q!uM,!t@&!tW':f9O2S1]!tW3]!tW:!sV$!tW&!s2&Cf9!tW'^!tW&:O1Q1]O2S1_!tW&_!s@$^!tW-!s}'Kf;f:O2S1`Q1M!s2'aO!z]/OQ1aQ1Cf:!yF%bQ1Q!t7&;O1Q1T!s\%O2Q1U!s1'S1c!tH&c!sQ$b!sf+O!y,'b!y,'`!sB+Q!xm1!vC'<f;!u$+!v@+Tf=f<O2S1d!vI:!sE$!vI&!s2&Cf<!vI'e!u8&=O1Q1dO2S1f!tf&f!s@$e!vI3!tG->f=O2S1g!tG:!sE$!tG&!s2&Cf=!tG'h!tG&>O1Q1gO2S1i!tG&i!s@$h!tG+!wh,?f>O2S1jQ1M!s2'k!wh3kQ1Cf>!wh%l!wh,?!wh%!s\$!wh%!s1&S1m!tF&m!sQ$l!sf+!wh+l!wh'j!sB+!wh2!v3-@f?!sE&!v05Af@!v0+!s2&Cf@!v0'n!ty&A!ty%!sG$O2S1o!tU&o!sF$n!v64!t%$BfA!t%+!s2&CfA!t%'p!t%&B!t%%!sG$O2S1q!t%&q!sF$p!t%&!w7,CfBO2S1rQ1M!s2's!w73sQ1CfB!w7%t!w7,C!t9%!s\$!w7%!s1&S1u!tD&u!sQ$t!sf+!w7+t!w7'r!sB+!w72!um'DfC!um+!s2&CfC!ss%!tW&D!tW%!sD$!t0+!s@$E!s@%EfD!sU+!s{$!s7$!s{&!s2&CfD!s{'!vA,!uy%JQ1SfFO!#7=&!s2$g00IPS1vO!|D4!sE'K0S1wO!y:1OQ1CfE!sE$LMS1xg00LmS1yg00MMS1zg00NkS1{!t<%!w8%|!tL-!#6N$!s5$!u@$|!sv&!u#3g00PGS1}!u+-}!te&QdS1~!u+5!sE$Q!u#73Q1?O1S20Q1xQ1y!#>-$SBS21!tt,Q!t9,1g00T^S22Q10Q!sJ'!s=%U3S23!t?$0!t{/f0O2S24Q1:f!t2+zQ1{fG!t,'O2Q1Hg00UTS25Q1z!u?$V6S26!sP,g00VTS27f0O1O3g00W4Q!vo$WVO2S28O3O2i201ipB012!ti+!u`$23!sn$zQ1zp-0f0g00Y4S29!tq$5!tw'Rg00YPf0!#DU%2:Q1C!tr%!vf%fGg00[2g00\T!tT$1S2;O3!{x$2<Q2<Q29i212sti221nn0112100040010122!s'$00!tn$1Q!xs&3!tI$|g00^5Q1>Q19O2S2=!|8'!s$/!tv'KfGfFO2S2>Q1M!s2'?!y70OQ2?Q1C!wc%S2@!~3,G!|@%!s\$O!~3$!s1&S2AO!|h$2AQ1RQ2@!sf+!sO%:!s9$!~3$2>!sB+!~3/C!|^0H!|^-HO1Q!|Y9I!zS:C!sZ%!yC-I!|@+2B!s`&O!|@-!so$RQ2B!sb&O!~A4}!sY'2!s2&Q!|69!ta:!|--Q21!t],!t#-1Q!{|+!s8,!{w1!{m7J!sq%S2C!t]%HQ!{k&Q!{f+JO1Q!{a'Q!{R%!{M,I!{M;Q!{H2!{8%J!{8-JQ!{$,DQ2DQ29!zuE!t>&2Q2BQ!zh>!xT-J!xT<IO1Q2CO2S2E!sO&!xC/J!xC&E!sQ&!xC7J!xC-J!xC<J!xCHJ!xC/J!xC4J!xCNKO!#52-!x@5K!x@?J!x@QK!x@-K!x@-FQ2F!x@HJ!x@+E!x@8!vO'KfKfJO2S2GQ1M!s2'HO!#4$1H!y|+S2I!#4$+K!#4$$!s\$O2Q1U!s1'S2JO!#3g$J!x\$I!sf+O!#4$&I!#4$&G!{$-!#CF8SfL!z+<L!#3Z1M!wk'S2KQ1S!s6%!z=,M!z=&K!sb&O!z=6M!z=-M!z=<M!z=HM!z=/M!z=4M!z=NN!sq%S2LO!z@;N!z@?M!z@QN!z@-N!z@-MQ2M!z@HM!z@+K!z@@!x5$MO1Q2LO2S2NQ1S!tK'!w|'N!w|&N!sQ&!w|7N!w|-N!w|<N!w|HN!w|/N!w|4N!w|NOO!#3;@O!wy?N!wyQO!wy-O!wy-OQ2O!wyHN!wy+N!wy6!vM'KfOfNO2S2PQ1M!s2'QO!#391Q!y[+S2R!#39+O!#39$!s\$O2Q1U!s1'S2SO!~x%S!xZ$R!sf+O!#39&R!#39&P!z_-!#KH2O!v$&!wL0P!x?,S!s3%!ys,Q!ys%!s_%P!s_2Q!s_'S2T!sF&O!z;6!sM$!z;&Q!z;<Q!z;H!tA+!t#-!z;-!s8,!z;ER!sq%S2UO!z>;R!z>?Q!z>QR!z>-R!z>-VQ2V!z>HQ!z>+T!z>;!wy$R!wy/QO1Q2UO2S2W!s5&!wh7R!wh-R!wh<R!whHR!wh/R!wh4R!whNSO!~}AS!we?R!weQS!we-S!we-XQ2X!weHR!we+W!we4!vK'KfSfRO2S2YQ1M!s2'ZO!~{2Z!yE+S2[!~{,S!~{%!s\$O!~{$!s1&S2!#c;%2\!~{$[!sf+O!~{'[!~{'Y!zI-!#`@2SfT!yQ/S!~L2T!xG,!vM&!y_5U!y_-U!y_<U!y_HU!y_/U!y_4U!y_NV!vk%]O1S2^O!ye;V!ye?U!yeQV!ye-V!ye-_Q2_!yeH!t>&!#7Z&T!wS2!v;,!z&3g00^RS2`!yO,V!yO%Vf!#5?%U!s1'S2aQ1CfUO1g00_3S2bQ2]O!x='2^!ss$_XS2cQ1TfWfVO2S2!#f3&!sJ%d!s1+1YO2S2e!s4'IQ1TfYfXO2S2f!z&&pB1000!s+%g00`IS2gQ1<fWO1Q1>!sp,!s8$!s5,>O2S2h!s4';Q1<fY!sX&!sz1p-0!#Zl$a:S2ig00aZS2j!uT$bFS2kQ!s3'fS2lQ10f!y+$mg00cDS2nQ10!sE$cbS2og00dFS2p!s;'e1S2qg00ePS2rQ2rg00f0S2sg00fPS2tQ!sQ&Q2qQ!sG$Q!sB$g4S2u!sB;XS2v!u#%hCS2w!{&$BO2S2xg00hfS2yg00iMS2z!sA$4O2S2{O4g00j0S2|O7g00jPS2}!t/7f3O6O7S2~g00k4S30Q2r!u@$kVS31!sX7Q!tx9Q!ts$Q2{g00l:S32Q!ty&JO2S33O4Q2|O7O6O8g00la!si,sO2S34g00mCf0f2g00n5S35g00nOS36g00noS37!|6%!s6$oOf0f2O2Q37O3dg010;!t8%f1O3O4S38i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|f$6i274__p!s4%7!yD%!#4,&Bf0O2!y#$39!}n&1Q1JO3g010ZS3:!z#0B1126!s+$7!#B8%C!zR%GO!s2'fRO3i287__arith!t^$8i296__sat5!s6$9i2:!s6%6!s6$:i2;4cstr!s4$;O3!#65%2a!#7=+UO1Q1;Q!}q+!~2%I!s71!u,$17S3;!~e,WO1!}f&U!~&%O2S3<!#4[%Q2b!#3c+!}4$S3=!~i+1xQ3=!#3t$c!sw,X!#3^$XfW!#3^&!s1&S3>Q1C!}{03!~=-CfX!~=/!#S9,Z!sx%ZfY!sm%?Q1U!s4,@!vx&!~U3Q2cQ!#3j%!#4E&fO2Q!#4:1[fZO2S3A!#4:5Q2gQ!t+-!u%'@!u%/Z!u%/!vt-\!u%%\f[O2S3B!u~%!s4$O2S3CQ1Cf[!u%7gQ1<!uf%!#5O/!t5%!#5D1\!#5D=Q2iQ2jO1Q!#55%Q2mQ!#4y%Q2o!~-9~Q!~l&!~PA3!y[$^S3DQ2{!~E'8Q34Q38!}6%!}&%!|y%!|q%!|i%S3E!tl&39Q1:!}w%2!|J5S3F!|M+\!|M-\O1fUO!t,%!t9%9!|-'<!|>%7!s6$<i2=!s6%!sL%=!|F,!zy+IQ!{K+O2S3!t0$:Q3G!s:+O2Q1;Q!zq00g012E!xS,YO1!yj$S3HQ1U!#:u$O2S3I!{3&Q1K!#;2%3JQ35Q10!sy$!sE'O2S3KO!#>M&0Q3KO3S3LeQ3L!}-0!xk$S3MO1S3N!}1-!s7$OO2S3P!}70[O1Q3A!z1%!{E$O2S3Q!zl33Q!{-/[!}1:]!{-%]f\O2S3RO2S3SQ1U!s7%O2S3T!w_&!}473B!#>=$3U!tB'B!}75^f]O2S3V!}76S3W!}:$!t2,!sn'T!u2/]!v>%X!}=6_!u5%_f^O2S3!tZ$ZQ1U!s7%!yk%^!}=<]!}=4]!}=7_!}=8Q3EQ!{,-_!{,-_O1fX!{,7!z{%!zq/i2>5heq_q!s5$>!y[,1QQ3H!#8I%!z$$!#D3,!#5b$!{%&!z$+[!z$/[O3S3\eQ3\Q3NQ!yV%!#5Z%!w%'A!wq23R!#5y91<!z0$!vH1[!vH7]!vH9!zz%3S!uE&\!uE2]!uE,S3]!xy4]O2Q!xj,!zy$3Z!sq&^!sq2_!sq/^!xl?!yW'^O1Q3VO2S3_!sz&]!sz2^!sz/`!zN+!tm'`O2S3a!zk,!sU$S3b!zk6`!zk%`f_O2S3cO2S3d!tC&_!tC2`!tC%S3e!tF%f!sK&!uB41!s%1!#8d1g0131S3gQ10Q!s+%!#G#$4O2f2g013OS3hQ10O1O4f1!sI05O2f3Q!sD+O4!#9UC!#9J=g013mS3i!s1%4PS3j!t8${Q!#Fb%6!$=b,3kO2S3lO3S3mQ!sO&!sL%!sI&2S3nQ2{O3S3oO3Q2yQ!t$$!sr-!sL&p!s9'?O2S3qO3S3r!#:o%!#;QI!tu'3nO3S3sQ2yg0153S3t!sE$rQ3mO3!#;jIi2?4__x!#Pk$?i2@4__x3!s4$@i2A4__x4!s4$Ai2B4__x!s^%BQ!xR21!$+/$Of!x6$Q1Of1f0!~k%Rf2f3!s1%!s?&!s2$QQ1Rf3!sT,5O2!y_0!#=/&?!s+$@!s+$A!s+$Bf0Q3eQ3c!z~+K!z~%!#5>&KO6!#5>F!#55%12!#5%,3JO2Q3IO2eO5Q12Q3!$%x$3ueQ3ug015VS3v!sY$K!#D;$S3wf!}0$!#Y++f1Q!#CE&S3x!#CB%:Q3@Q1RQ3x!sC+!|T%y!sB$x!#G{%3w!sE+!#5P%S3zO2f0Q3vQ3yQ3z!#=j,!#DU+S3{!#6h'1Q3!zE$|eQ3|!#=j/[!sQ%}O1S3~!~j'xQ3}!s>$4!#<,$!#DU+!#3T&C!#6b+!#5]0!#5O%_Q1U!#<@$O2S41!#4<'!#=25R!#8</R!#8<2Y!#8<9!s{-!sT&41O2Q!#5#13dQ1U!xx%!xz+!#6f7<!#7J$!#92/^O!#925`!sM&S4!sm4`!#<t-g0161S4!#M9&1>Q1JO3O1S44!s9'!ss&!#MP$>Q4!#M@%!t305O2O3!t/&3!tO-Q35g016Jg0170O2S46!#FG$!s]$eS47!#E;-45!z,%45!#;=%g017VS48g0182S49Q1<fa!tB+:eQ4:Q!#ZA-c!#8`$cfb!x?%;Q1U!s4'Q1Cfb!vH$!uc,!s8$!ug$S4<O!#_D'!su'd!su%dfc!su%=Q1U!s4,>!v1'C!tF%;Q4>!s3&!t>%I!s71!v>/!s?-!v-'!s5+1!za0!tX%e!tX%efd!tJ%?Q1U!s4,!|[$d!{p%!$0\%4A!s:+!xm'g019VS4BQ!sV-!tK$!s2$Q1JO!#it'C!t?%!tO-f!tO%ffe!uR%U!s1'S4C!sV&O2S4D!zV%4D!su$!tH-:=S4EQ!sR-!wI,e!wI&!s8'!#=x,g!tD%gff!tD'!s1&S4FQ1Cff!sp%J!vy'g01:cS4GQ!sE0!t7'f!t72!uU-h!t7%hfg!t7'!s1&S4HQ1Cfg!yO%H!x2+48Q49Q!sC-S4IeQ4I!zM$TfifhO!#5\$S4J!z/-Y!z'&K!z',TfjfiO2S4L!yf'Y!yb$L!#3W%!y^$!s3%S4M!y],S4N!y`$LQ1YQ!|e,YO2eO3S4O!|e-M!y&&M!#7>&4P!u7&1Tfkfj!ty+QeS4RQ4Qp-0!s%+!#;u3!s%0g01;IS4SQ2jg01;iS4Tg01<US4U!sD%=>S4VQ10Q!s7+gS4W!s1%>PS4X!s1%?1S4Y!#?O&4Zg01?OS4[!sC%@8S4\Q!s%Rg01@WS4]O1O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4j!si%kO1S4lO2S4mO3S4n!uH%Q!ts$Q4aO2S4oQ!uQ$Q4Z!s='_O2S4pO3S4qO3O3S4r!s]'!sO2kO2S4sO3S4t!sB4gO2S4uO3S4v!sk%w!sk4!w%%!t'+!sj5bO2S4xO3S4y!sj%zO3!sT'!sc2m!s/'p!sc']O2S4{O3S4|!sc%}!sa1!v#/\Q4lO1S4~O2Q4qO3S5!sG+n!tm-!sY/cO2S51!sT&2O3O3!tj3!tg2!yV&A6S5!#nt$4g01AWS54!sE$ZQ14Q!yp$!#e4$55O4O3!t<'eO2S56O3Q!uC%!t'4!sL%`O2S57Q4p!ug$58O3S59!tc/g01B8S5:!t4$3Q!$`\/!s%>8!$^G2!$^O'5;O1S5<O1S5=O2S5>Q4s!tm,!x=$!ud'Q!u_&!uY$5=O2!s:$!u\%!uQ%!vU$5>Q4x!vm%!s$,g01BaS5?O2S5@Q!}p$Q4T!w57n!tJE13!}j&!tO,S5A!tR&!sc%qQ!yP$5B!w3$!vg%C!t=1!z8+nQ!sM%S5D!tJ04ZQ4w!sy,z!y3@s!x71iO2S5E!x7&O3Q50!vs2!u@%4YQ5<O1O2S5F!w?D5F!w74!sM%F!w76Q!w2%G!w2&!w;+!s8P!wh,!}18v!tF$Q4rO3S5H!sH0!}56uQ!|t+59!ts0I!t=3!wq+!wX55H!z#+!wI25E!tf-!w>/!t:0J!uZ'!tC'!s8J!#TB%!w,3!s$3!#fH'!#T]-!#Ti4:O2S5Kf:!#TI+f4!sA&8O2S5LO4f2!sX06O2S5M!sX/!#UC,!s+&!s@%f5!sY&9O2S5NO4f3!sp07O2S5O!sp1!#UoE!#u{7Q!#tm9<O6!#t?A!#Ub&3k!{e%PQ3D!#tJ&YO2S5Q!#T?&7S5R!#U?+!tl:!s=9!#v%V5QQ32Q!#uq,S5S!#VfIq!s`$iQ!#Vr'5Q!u_'@O2O3Q5P!#Vf/!uJX!tQAn!u30S5T!u1I!#Z9+=!$rw+S5U!wb%V!s{$!#X{'lO3S5W!u>c!tiR6Q!t\'X!wf1!vf|D!vf/Y!t4,t!su[5V!#]M&!|D:=O6S5Z!uJ|3!uJ$n!uJ+[!uJa3Q2y!uJ,S5\!|fBV!tM2]!u_^!~7:5TO6S5^!yoI5W!}e33nQ5XO3Q5V!}]~!}]$!vZ%W!#cM3!sr\!vv-_!#xoJ!tR$X!u_+!uaF!}^@{Q32!sv,!sra!~R'!#8l&`Q2y!#zf+!t&D!#:JO>O6Q5]!u$b!yc0o!yX/!xKar!|C$!s}%!s+%l!#9R&`Q3nO3O3S5aQ5Q!t>i5a!yc$r!srhP!#:&1b!{Nc3DQ3q!xrb!z5@x!|Y2c!yJ;?O6!tQ/!#6=Vs!~a1!ytD!xu+s!xf%!}m&!}o$!s$A!$'{E?!#o#$!#nw$!#no$i2C4__x!sF%Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x1!$@]$G!$,&$i2H4__p!#pD$Hi2I4__p!#pD$Ii2J4__p!#pD$J!#[KLQ11f:Q1:f5!#]J&4KQ!$7Q&S5d!#lL%5!#]w'f;O2S5ef7!#dD,!sJ%3!#^_$5f!s6&:!#p|%5f6O2!sV64!#``,f<!#aA,S5g!t`&!#c^'f6f<O2f@!#bu&S5h!$/|%6O!#eN+!%#V$:f=!t<$!sQ+i!t2&7!t?%!uT,j!#g\-f9f:O2!uU%k!#s]%8f?O2f>O2S5l!u4,2Q1JQ5k!#d^$1J!%,`$!s0$A!tC,m!ub08f@O3S5nQ12f?!sW%1fFQ1:fA!%'f&!tX-=f>O2!%#9$!tU$<f;O2fBO2O3!ul$Rf>f?O2S5!$~\$Rf@Q1OfBf=!sp%!#bZ%2Q1RfAQ1OfC!%%7&Rf?f@O2S5p!t@'fC!w|&q!vn&B!vn,BfAO2fM!s7,OfAfBO2S5r!tw&CfDO2fEO2S5s!wA$Q5sQ1RQ5r!$~5$!#n}0!s+~!#w_?!s+$C!s+$D!s+$E!s+$F!s+$G!$6F$!s+$H!s+$I!s+$J!$-N'lO!$-N&!#lJ3m!#hJ$mflO2S5tO2S5uQ1U!s7'vO2S5w!sj&O2S5x!sl%5x!{A&!sw'5t!#Nn%yO2S5zQ1;!s9,{!s4$!sl,!sd$K!t1'|Q5yQ5v!sU$!t^&!sN$fDf2f3f5f6f7f8f9f>fBfCfEfFfWfXf\f`feOO!#zN$!xM,CQ1Cf!#>l%}!u],!ux$Tflfk!#k%&!s1&S5~!xe&~!xe$}!sf+O2O2ei2K3H11!t4$Ki2L3H10!s3$Li2M2H!#{i$Mi2N2H!#6X$Ni2O2H!$:8$Oi2P2H!#|A$Pi2Q2H!$Cx$Qi2R2H!#6|$Ri2S2H!#76$Si2T2H2!s2$Ti2U2H!tG%Ui2V2H!tF%V!s+$!#}1B!$3@/?!#s-%YO1Q3O!uv%!#{E&60!|U+1Q60O3S61eQ61Q3~Q40Q3UQ!$7<$!$?g,!xb'<!#zq%!#xI1!#xp&!#zc5!$0>,3a!#y{,IQ!$/9<2gQ!$1r,!sX&3^!tU,!s]&!tR-!xb'a!xb%af`!uj%!u{$`O!$0j0aO!$2/+62!sH&O2S63!#zW4!tt-!#wm/_!#r9%!#pe'62!#wD+`O1Q63O2Q1IQ!t/-!#w80!s?-!#w8+!s5&!#w86b!uQ%bfa!uQ-a!uQ2b!uQ/4!sH&O2S6!#{/%65!s:+!ub'Q4BQ!sQ-!#w5%!t#$!#wG/!tN$!t^$4;!tL&b!tL2c!tL/6!sH&O2S67!ws%67!#wL/Q4EQ!sM-Q4<!v~'!x@$4=!#{3-!t5-d!t5/8Q!#zg+!#<z'Q4GQ!s@0!w}'cO!#w854!|<'d!t72e!t7/9Q!#zb'69!#w=1!sC-S6:eQ6!#~d$<!#ya$>O2Q!$$k-fO!$$k,!|P%f!|P+!$$w%!s7'S6;!$$w3!sB%Q!$$Y06;!xP&;!so'!#vo%<!#zs$!sr$<eQ6<Q4JQ4NQ4OQ4PQ!#v|,Q1!s%@!#vq&CMS6=!#ih0\Q4~O1S6!t2$?!sB'oQ57O3O3S6@!#l^2!#o'+=!s%X6!sYU!s\'5;!#ov:!s$3S6A!sKE!s$$2!#hd&{!v636>O1S6BO2S6!#iN'1!#ky%S6DO3S6E!#t%1!v:c=!#mm$!s$FS6!%5M$6G!#jt0!#mp$A!u<'hO2!#tz+\Q4!$H\$6HO3S6IQ6IO3!u8t16!u;$S6J!u<GKO1S6L!s4$!wP'6I!#mS26CO3S6M!wg1dO2Q!#z=%6NO3S6O!uA>!vL$!x[-!sM$!sx+5E!sp+P!tJ4?O3S6Q!#{i3jO2S6RO3S6SO3S6T!vhAX!tM%S6U!u['NQ!sZ%S6V!tA1!#sg&16Q!v<%W!v:/N!u2'!t`-56!#o'$S6X!#t\:!yD%!sk'TQ!t~6!y`2!{Z+!~s,u!{c$S6Y!t;%ZQ6P!ul5>!su'DQ!|2%[!v6;!}Y$!wX+!vt%^O2!s]&\!s]<!v-0H!sU&]!up;!#|YJ!s%1!#3ELS6^!y:$!tF&6^!wU+!s$7Q5?!#:0$_!#tQ%6=Q!#6a=!|$$2Q!#3n36UQ!{U-!yX;!}8$2Q!y+/!sd'!s/&ZQ6N!x1-6[!tU:!%5?$6`Q!w]46`Q!wB=!xP%S6a!v@0a!v@:!v:+b!v:'!vC+b!vLH1=!s%X6!s54!s%G!sS2E!yBF!s$-S6c!sKE!s$$!xl6!$+uS!s%-!#7<F!w{%d!xP'!#75&!#7#2fO2S6e!sC'R!#6A%!s$%S6f!y=1dQ!#7F=6Q1WO1S6!$:z$6h!tH3!#=%+!%Sk$!#7S&i!#3&;c!sp%j!sp'PQ6DO!#5H3!uY'!u9&!#5H'SQ!#5:$!uo36R!s/'e!ud2k!ud4!#5M;1=!s%W!v:$!s$G2S6l!tA'7!~=&S6m!tn1h!sH-!v6$S6n!sB'j!~C$O!}U=o!}C~!s%3!{>J!sP2D!v&%S6p!vKB!s$+S6q!sKE!s$$2S6rQ!#D#L!#FlI6!s87!upI!u[M!s$J2S6s!}84!yE'5!up$!uj/BO2!s<$O3S6tO!|D-!~`2lQ!}f46r!s/'NQ!sb0!vs3!#7I[7!u^=S6u!s922S6v!~p1S!$6n$!#;k0!~J2s!sY1!$9d'u!sk,!$7M&!u[7!tA+6D!t62!}j'6n!v49!zq$2!#=%5v!#=%/!vi5!vB2!s%J!sS1!v[4!s$DS6w!t~%RO3!#>g3!sA%!#Ap>O!#41-x!#41&!#4:'x!$7P:!$7@>!$67%:Q5N!$6w,5Of5!$6m=5Mf4!$7f,!$6c&5Lf:Q5K!$6TH!$50[!$4BJ!$d|+?!{?%y!$4R<7!$4Rk!$2:J5`!$3`,!$f|,5UO2S6zQ6yO3S6{!$'e+3lO3S6|O3S6}!ts~!ts1V!$3wh!$3Jh`!#yg&!$3/_!$2Zh`!#{CH`!$2W/O7S6~!u/]!$2;I6}!$2;6VO3Q5`!$2;~!$2;'!z^+!t1C!$1f,5\O!$1<iV!tKJ6~!t<`!w+0o!vy/!s}a{!$/\26|!x4'p!$q|$70O3S71!$/_k71!w{$!$3hJ!$/2g6yO!$/2_5c!#38C2y!$Gz&GO2!}7+!wca|!vH$z!u24!tY@s!x@,70!w|/O!$-}y!$-u$!$-m$!$-e$!$-]$!$-T-!$-L$!$-&O6!$$r&!$,v'7Q1RQ5ef8!#lQ,!$,_37!&3O%f4f6!#sJ/5gQ5hQ5iQ!$+@1;!&/+%f8!&0g%72Q!$+737!tW$!$'u&5n!$,d+!$v@$f@!&1W&!t$'5oQ1Of;!$'5&R!s4%:O2fA!$'i&5!&&[$!$++%>!tT%=f<O!$'g2!s>%?!sG%>!sy+f@!&'4$Q!$'^'CO!$'^,!%<F$f@!&7p'!$'c%CO2!&$I$:Q5r!t+&C!$+A$!$u83!s+~!$'Ti!$'H%I!w:$u!#tH%l!#tH1mO1O2O1S7!%P,$74Q!$'5'7!$3H%5zQ!$&d$!sC-Q75Q5y!$&U,73Q5|Q!$&[/8f9f:f;f<f=fB!$&Y0fLOM!|O$8!w2$}!#tt&K!$&8$Q!$%}&!w>&e!sR$K!s+$L!s+$!sd%N!s+$!$'M$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!$%6IzeO4O4i2W2Hk!s:$Wi2X1!%5o$Xi2Y1B!s1$Yi2Z1D!s1$Z!yr'K!%R8$S76Q1M!s2'7O!%YV077Q!%GO&S78Q2a!z1%!%H2$78Q!%Gl,!s?$78!v>&76!sB+!v8&!v<$i2[3_H!%Js$[i2\2W!$:f$\!%'U$n201100!%U>$!s/$0!$;^$Vi2]2W!$;H$]!sRE^3_H!s3%^!sSE_2_H!s2$_!sR=i2`2M!ty%`i2a2M!tY%a!t+Eb2M!$=]$b!sREc2M!v9%c!sR?!y4%012_i2d2HS!s2$d!sX+0!sX9i2e1!u]%ei2f2HW!s2$fi2g2Hc!s2$gi2h1!s1%hi2i1r!s1$io").
Qed.

Lemma rf_mfa_facts : forall r c, reg_wf c r ->
  r_mfa r <= rf_mfa r c /\ rf_mfa r c mod 0x40000 = 0 /\ 4 * (rf_nf r + rf_newc r c) <= rf_mfa r c
  /\ rf_mfa r c <= Z.max (r_mfa r) (4 * (rf_nf r + rf_newc r c) + 0x40000)
  /\ (r_mfa r < rf_mfa r c <-> r_mfa r < 4 * (rf_nf r + rf_newc r c)).
Proof.
  intros r c HW. destruct HW as (_ & _ & _ & _ & W5 & W6 & W7 & _). unfold kUMap in *. unfold rf_mfa.
  destruct (Z.ltb_spec (r_mfa r) (4 * (rf_nf r + rf_newc r c))) as [X|X].
  - pose proof (round_fa_ge (4 * (rf_nf r + rf_newc r c)) ltac:(lia)) as R1. pose proof (round_fa_aligned (4 * (rf_nf r + rf_newc r c))) as R2.
    repeat split; lia.
  - repeat split; lia.
Qed.

Lemma rf_fl_len : forall r c, 0 <= rf_newc r c -> Z.of_nat (length (rf_fl r c)) = rf_nf r + rf_newc r c.
Proof.
  intros r c H. unfold rf_fl, rf_nf. rewrite length_app, length_rev, length_map, length_seq. lia.
Qed.

Lemma cpw_eq : forall c i, cpw c i = Z_to_bv 64 ((i * ClassSize c) / 16).
Proof. reflexivity. Qed.

Lemma carve_prefix : forall (fl : list Z) (ws : list word) (st_len newc : nat) (c : Z),
  firstn (length fl) ws = map (cpw c) fl -> (length fl + newc <= length ws)%nat ->
  firstn (length fl + newc) (carve ws (Z.of_nat (length fl + newc)) (ClassSize c * Z.of_nat st_len) (ClassSize c) newc)
  = map (cpw c) (fl ++ rev (map (fun j => Z.of_nat st_len + Z.of_nat j) (seq 0 newc))).
Proof.
  intros fl ws st_len newc c HP HL. apply nth_error_ext. intros p.
  rewrite nth_error_firstn, nth_error_map.
  destruct (Nat.ltb_spec p (length fl + newc)) as [Hp|Hp].
  - destruct (Nat.lt_ge_cases p (length fl)) as [H1|H1].
    + rewrite carve_nth_other by lia. rewrite nth_error_app1 by exact H1.
      assert (E : nth_error (firstn (length fl) ws) p = nth_error (map (cpw c) fl) p) by (rewrite HP; reflexivity).
      rewrite nth_error_firstn, nth_error_map in E. rewrite (proj2 (Nat.ltb_lt _ _) H1) in E. exact E.
    + set (j := (length fl + newc - 1 - p)%nat).
      replace p with (Z.to_nat (Z.of_nat (length fl + newc) - 1 - Z.of_nat j)) at 1 by (unfold j; lia).
      rewrite carve_nth_new by (unfold j; lia).
      rewrite nth_error_app2 by exact H1. rewrite nth_error_rev, length_map, length_seq.
      rewrite (proj2 (Nat.ltb_lt (p - length fl) newc) ltac:(lia)). rewrite nth_error_map, nth_error_seq.
      rewrite (proj2 (Nat.ltb_lt (newc - S (p - length fl)) newc) ltac:(lia)). cbn [option_map]. f_equal. rewrite cpw_eq. f_equal. f_equal.
      unfold j. replace (newc - S (p - length fl))%nat with (length fl + newc - 1 - p)%nat by lia. nia.
  - rewrite (proj2 (nth_error_None _ _)); [reflexivity|]. rewrite length_app, length_rev, length_map, length_seq. lia.
Qed.

Lemma dest_prefix : forall (fl : list Z) (ws chs : list word) (c : Z) (base n : nat),
  firstn (length fl) ws = map (cpw c) fl -> (base + n = length fl)%nat -> (n <= length chs)%nat ->
  (forall i, In i fl -> 0 <= i * ClassSize c / 16 < 2 ^ 31) ->
  firstn n (dest ws chs (Z.of_nat base) n) = map (cpw c) (skipn base fl).
Proof.
  intros fl ws chs c base n HP HL HC Hsm. apply nth_error_ext. intros p.
  rewrite nth_error_firstn, nth_error_map, nth_error_skipn.
  destruct (Nat.ltb_spec p n) as [Hp|Hp].
  - rewrite (dest_nth_copied ws chs (Z.of_nat base) n p Hp HC). rewrite Nat2Z.id.
    assert (E : nth_error (firstn (length fl) ws) (base + p) = nth_error (map (cpw c) fl) (base + p)) by (rewrite HP; reflexivity).
    rewrite nth_error_firstn, nth_error_map in E. rewrite (proj2 (Nat.ltb_lt (base + p) (length fl)) ltac:(lia)) in E.
    destruct (nth_error fl (base + p)) as [i|] eqn:Ei; [|apply nth_error_None in Ei; lia].
    rewrite (nth_error_nth' ws (Z_to_bv 64 0) ltac:(apply nth_error_Some; rewrite E; discriminate)) in E.
    injection E as E. rewrite E. cbn [option_map]. f_equal. rewrite cpw_eq. apply sx32_zw. exact (Hsm i (nth_error_In _ _ Ei)).
  - rewrite (proj2 (nth_error_None _ _)); [reflexivity|]. lia.
Qed.
