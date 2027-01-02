(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_refillst.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 154 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_cache_defs R_prim_defs R_popfree R_popfree_B R_popfree_T R_getfrom R_prim_lists RT_state RT_rep RT_malstate RT_refillstmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_refillst () := KReplay.lz_vm "##aPI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state5regst00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1C!v0o6reg_wf!uN>t!t>g;RT_refillst5rf_n!t@=3div!tAfA;R_sizeclass8MaxCount!w#G2!tLs?ClassSize_range!t-s9!t-+!zx82eq!zw>6modulo!z{@1!xqs4rf_k!s{s7rf_newc!yp=mul!sC=sub!sC=add!},p7r_muser!uzs6rf_msz!}iwau!s|s<!t{%_facts!v}p8kUserCap!s|p5kUMap!|X=of_natC!}:19Datatypes6length!#:oo4ckst00!u]p4r_st!vWqr_mfa!#:VpkFa!xNs4r_flI35stdpp4base5NoDup!#>P-5Lists7ListDef6Forall!#>q3!xc-option00C4!yM&!sh%4List9nth_error!yk=to_na!#:V,!t-:1K!ymu1!#9E74True!z1h!#:c/7rz!s3$!s~tClassID!s~s6needed!#9%<pow!sC<7div_mo!sd44Znat5Nat2Z9is_nonneg!yP+9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW1!yt<4li!xv%!sw4:ZM!s1';!u2%!vr$!{p>!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#5-C2!slF7!uJI1!x^<8B!sq&!sH6!{O-CZ!sT$Checker_soundK!#H@:1!yU=bool00K!sFA1!tZA=!tZ0!sR6!|E&4f!{05!ts%5False!#J8==mod_pos_b!u_%!w&G5!st<Bdiv_le_lower!sy<!~K,3!sD@!{PF!{%F5!sIE4!xO83and01C!sA8not!xi<:comparison!xo>!sL/2K!#<r<!#NUe3Lib9LiaTuning9zify_done!y'Aneg!x0%!sM+5!vZ$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#9{A!~g7!#9{:2!zkD5Psatz06!sOK5!sOK4!yi>3Pol01!#Sp?3!t6K!#6|<3nat!sEC1!ttC2!sGC!twL7!w~N1!sRN3".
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
  ltac2:(KReplay.run1z (kr_t_RT_refillst ()) [] "#&B6p%1p%2p%3p%4p%5p%6p%7p'2g0000g001ES1!s-$cS11g002>S12g002ZS13g0038S14O1f0O2S15Q12f0Q!s?%]S16Q!s%,4O1O1O1S17O1S18O1S19O2O2g004Bf1f!s1%5VS1:g0062f3O1g007HS1;g007eS1<f2O1!t+%9>S1=!s{&S1>!so&9cf3f2O2Q11!s%$2Q13Q1=!s%1!sZ&?!s,%@O1S1AO1S1Bg00;CS1Cf3O1O2!sd$!s2$!sk7!s%5A!uV%!s$,S1DO1S1E!s2%FO1S1G!tv&<]S1HQ!vv$=7S1I!t7+B!sE$=WS1JO3!u>0BQ1Cf4!tg-4O1Q!sw%Q!sr$Q!sm%4!sm&Q1JO3!sc%g00>5S1Kf6f5O2S1Lg00?JS1M!s7'N!t8-g00@bS1OQ1NQ1Cf5O1O2S1Pg00A?S1Qg00A\S1Rg00B9S1Sf6!wl$CNS1T!su%!u8$DeS1U!s6'S1VO2Q1:Q1VQ1RQ1P!t#+!u4%:!s9$RQ1OQ1L!sB+!w<-!vZ$WO1S1XO1S1Y!s_%O!z%$!v<-6!v<-6!v<97!v</g00F;f9f8f7!ty$5!st$:Q1JQ1Tf9f8O2S1Z!v:&!sk+ZQ1Y!v}0!u1$U!sV%!u:$K!s2'Cf8!u\%S1[!sL$Sf9O1Q1ZO2S1\!uq&\!s@$[Q!uM,!t@&!tW':f9O2S1]!tW3]!tW:!sV$!tW&!s2&Cf9!tW'^!tW&:O1Q1]O2S1_!tW&_!s@$^!tW-!s}'Kf;f:O2S1`Q1M!s2'aO!z]/OQ1aQ1Cf:!yF%bQ1Q!t7&;O1Q1T!s\%O2Q1U!s1'S1c!tH&c!sQ$b!sf+O!y,'b!y,'`!sB+Q!xm1!vC'<f;!u$+!v@+Tf=f<O2S1d!vI:!sE$!vI&!s2&Cf<!vI'e!u8&=O1Q1dO2S1f!tf&f!s@$e!vI3!tG->f=O2S1g!tG:!sE$!tG&!s2&Cf=!tG'h!tG&>O1Q1gO2S1i!tG&i!s@$h!tG+!wh,?f>O2S1jQ1M!s2'k!wh3kQ1Cf>!wh%l!wh,?!wh%!s\$!wh%!s1&S1m!tF&m!sQ$l!sf+!wh+l!wh'j!sB+!wh2!v3-@f?!sE&!v05Af@!v0+!s2&Cf@!v0'n!ty&A!ty%!sG$O2S1o!tU&o!sF$n!v64!t%$BfA!t%+!s2&CfA!t%'p!t%&B!t%%!sG$O2S1q!t%&q!sF$p!t%&!w7,CfBO2S1rQ1M!s2's!w73sQ1CfB!w7%t!w7,C!t9%!s\$!w7%!s1&S1u!tD&u!sQ$t!sf+!w7+t!w7'r!sB+!w72!um'DfC!um+!s2&CfC!ss%!tW&D!tW%!sD$!t0+!s@$E!s@%EfD!sU+!s{$!s7$!s{&!s2&CfD!s{'!vA,!uy%JQ1SfFO!#7=&!s2$g00GXS1vO!|D4!sE'HnS1wO!y:1OQ1CfE!sE$JAS1xg00JaS1yg00KAS1zg00LUS1{!t<%!w8%|!tL-!#6N$!s5$!u@$|!sv&!u#3g00MgS1}!u+-}!te&O:S1~!u+5!sE$Q!u#73Q1?O1S20Q1xQ1y!#>-$PNS21!tt,Q!t9,1g00Q`S22Q10Q!sJ'!s=%R5S23!t?$0!t{/f0O2S24Q1:f!t2+zQ1{fG!t,'O2Q1Hg00RVS25Q1z!u?$S8S26!sP,g00SVS27f0O1O3g00T6Q!vo$TXO2S28O3O2i201ipB012!ti+!u`$23!sn$zQ1zp-0f0g00UlS29!tq$5!tw'Rg00VHf0!#DU%2:Q1C!tr%!vf%fGg00W`g00Y8!tT$1S2;O3!{x$2<Q2<Q29i212sti221nn0112100040010122!s'$00!tn$1Q!xs&3!tI$|g00ZOQ1>Q19O2S2=!|8'!s$/!tv'KfGfFO2S2>Q1M!s2'?!y70OQ2?Q1C!wc%S2@!~3,G!|@%!s\$O!~3$!s1&S2AO!|h$2AQ1RQ2@!sf+!sO%:!s9$!~3$2>!sB+!~3/C!|^0H!|^-HO1Q!|Y9I!zS:C!sZ%!yC-I!|@+2B!s`&O!|@-!so$RQ2B!sb&O!~A4}!sY'2!s2&Q!|69!ta:!|--Q21!t],!t#-1Q!{|+!s8,!{w1!{m7J!sq%S2C!t]%HQ!{k&Q!{f+JO1Q!{a'Q!{R%!{M,I!{M;Q!{H2!{8%J!{8-JQ!{$,DQ2DQ29!zuE!t>&2Q2BQ!zh>!xT-J!xT<IO1Q2CO2S2E!sO&!xC/J!xC&E!sQ&!xC7J!xC-J!xC<J!xCHJ!xC/J!xC4J!xCNKO!#52-!x@5K!x@?J!x@QK!x@-K!x@-FQ2F!x@HJ!x@+E!x@8!vO'KfKfJO2S2GQ1M!s2'HO!#4$1H!y|+S2I!#4$+K!#4$$!s\$O2Q1U!s1'S2JO!#3g$J!x\$I!sf+O!#4$&I!#4$&G!{$-!#CF8SfL!z+<L!#3Z1M!wk'S2KQ1S!s6%!z=,M!z=&K!sb&O!z=6M!z=-M!z=<M!z=HM!z=/M!z=4M!z=NN!sq%S2LO!z@;N!z@?M!z@QN!z@-N!z@-MQ2M!z@HM!z@+K!z@@!x5$MO1Q2LO2S2NQ1S!tK'!w|'N!w|&N!sQ&!w|7N!w|-N!w|<N!w|HN!w|/N!w|4N!w|NOO!#3;@O!wy?N!wyQO!wy-O!wy-OQ2O!wyHN!wy+N!wy6!vM'KfOfNO2S2PQ1M!s2'QO!#391Q!y[+S2R!#39+O!#39$!s\$O2Q1U!s1'S2SO!~x%S!xZ$R!sf+O!#39&R!#39&P!z_-!#KH2O!v$&!wL0P!x?,S!s3%!ys,Q!ys%!s_%P!s_2Q!s_'S2T!sF&O!z;6!sM$!z;&Q!z;<Q!z;H!tA+!t#-!z;-!s8,!z;ER!sq%S2UO!z>;R!z>?Q!z>QR!z>-R!z>-VQ2V!z>HQ!z>+T!z>;!wy$R!wy/QO1Q2UO2S2W!s5&!wh7R!wh-R!wh<R!whHR!wh/R!wh4R!whNSO!~}AS!we?R!weQS!we-S!we-XQ2X!weHR!we+W!we4!vK'KfSfRO2S2YQ1M!s2'ZO!~{2Z!yE+S2[!~{,S!~{%!s\$O!~{$!s1&S2!#c;%2\!~{$[!sf+O!~{'[!~{'Y!zI-!#`@2SfT!yQ/S!~L2T!xG,!vM&!y_5U!y_-U!y_<U!y_HU!y_/U!y_4U!y_NV!vk%]O1S2^O!ye;V!ye?U!yeQV!ye-V!ye-_Q2_!yeH!t>&!#7Z&T!wS2!v;,!z&3g00ZlS2`!yO,V!yO%Vf!#5?%U!s1'S2aQ1CfUO1g00[MS2bQ2]O!x='2^!ss$\2S2cQ1TfWfVO2S2!#f3&!sJ%d!s1+1YO2S2e!s4'IQ1TfYfXO2S2f!z&&pB1000!s+%g00\cS2gQ1<fWO1Q1>!sp,!s8$!s5,>O2S2h!s4';Q1<fY!sX&!sz1p-0!#Zl$]TS2ig00^4S2j!uT$^`S2kQ!s3&_@S2lQ10f!y+$mg00_^S2nQ10!sE$`<S2og00``S2p!s;'aKS2qg00ajS2rQ2rg00bJS2sg00bjS2tQ!sQ&Q2qQ!sG$Q!sB$cNS2u!sB:d2S2v!u#%d]S2w!{&$BO2S2xg00e@S2yg00egS2z!sA$4O2S2{O4g00fJS2|O7g00fjS2}!t/7f3O6O7S2~g00gNS30Q2r!u@$h0S31!sX7Q!tx9Q!ts$Q2{g00hTS32Q!ty&JO2S33O4Q2|O7O6O8g00i;!si,sO2S34g00i]f0f2g00jOS35g00jiS36g00kIS37!|6%!s6%if0f2O2Q37O3dg00lU!t8%f1O3O4S38i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|f$6i274__p!s4%7!yD%!#4,&Bf0O2!y#$39!}n&1Q1!#t=$m4S3:!z#0B1126!s+$7!#B8%C!zR%GO!s2'fRO3i287__arith!t^$8i296__sat5!s6$9i2:!s6%6!s6$:i2;4cstr!s4$;O3!#65%2a!#7=+UO1Q1;Q!}q+!~2%I!s71!u,%QS3;!~e,WO1!}f&U!~&%O2S3<!#4[%Q2b!#3c+!}4$S3=!~i+1xQ3=!#3t$!~i$XfWO2S3>!~i/3>O2Q!~^2ZfYO2S3?!~^6!sp$!ti'YO1Q2fO2S3@Q1U!#3=$O2S3AQ1CfX!~j-3A!~u,!w+$!s5,!#T$,[!#5G$[fZO2S3BO2S3CQ1U!s7%!wg%Z!vF%!t`1g!si,ZO1Q3?O2S3DQ1U!u?%O2S3E!tF33E!t`/Z!t`/!wB-\!t`%\f[O2S3FO2S3GQ1U!s7%O2S3HQ1Cf[!tc:<!t]$!#5x0!t8%!#5m1\!#5m=Q2iQ2jO1Q!#5^%Q2mQ!#5J%Q2o!~W9~Q!#3=%!~yA33g00n8S3IQ2{!~n'8Q34Q38!}_%!}S%!}J%!}B%!}:%S3J!tl&39Q1:!~H%2!|s5S3K!|v+\!|v-\O1fUO!t,%!t9%9!|W'<!|g%7!s6$<i2=!s6%!sL%=!|o,!{J+IQ!{t+O2S3LO2Q1:Q3L!s:+O2!xB0XO1!{[%1U!{w%!ta%!#:Y%0g00n_Q!{%+Q1K!#;U%3MQ35Q10Q1;!sE,O2S3NO!#>p&0Q3NO3S3OeQ3O!}Q0!xe$S3PO1S3Q!}T-!s7$RO2S3SQ2cQ3B!}Q0B!}Q5]f\O2S3T!}Q:!zO-!sk'H!{O/\!tV%U!}46^!{R%^f]O2S3VO2S3WQ1U!s7%O2S3XQ1Cf]!}7B]O1Q3TO2S3YQ1U!t}%O2S3Z!tL+!tf'!~C$[!ti,!t$$S3\!}=6_!ti%_f^O2S3!tn$^Q1U!s7%O2S3_Q1Cf^!}=<]!|n&S3`!}@,]!}@7_!}@8S3aQ3JQ!{3-_!{3-_O1fX!{37!{%%!zw/i2>5heq_q!s5$>!yg,1QQ3@!#8x%!z4$!#Db,YO!#Me,!z4+b!z4/bO3S3ceQ3cQ3QQ!yb%1QQ3C!sy&Z!sy2!y7$S3dO1S3e!va%fQ!#5^13f!yO/!yi/!yL%3Y!t'&\!t'2]!t~,S3g!xf+!yK83G!sk&[!sk2\!sk/h!{;4hO2S3iQ!{/,!va%W!st&]!st2^!st/j!{-<cQ!|g&!t5'T!}723]!}-73`Q3a!#L;&!s%'!#7]1g00oKS3kQ10Q!s+%!#FI$4O2f2g00oiS3lQ10O1O4f1!sI05O2f3Q!sD+O4!#8NC!#8C=g010GS3m!s1&jS3n!t8${Q!#F+%6!$=+,3oO2S3pO3S3qQ!sO&!sL%!sI&2S3rQ2{O3S3sO3Q2yQ!t$$!sr-!sL&t!s9'?O2S3uO3S3v!#9h%!#:JI!tu'3rO3S3wQ2yg011MS3x!sE$vQ3qO3!#:cIi2?4__x!#P5$?i2@4__x3!s4$@i2A4__x4!s4$Ai2B4__x!s^%BQ!xR21!$'Q$Of!x6$Q1Of1f0!}^%Rf2f3!s1%!s?&!s2$QQ1Rf3!sT,5O2!ye0!#<$&?!s+$@!s+$A!s+$B!#Rz1`!{9%Q1Tf`f_O2S3yQ1Sf`!#:Q$!s9$!#4K&KO6!#4KF!#4B%12!#46,3MO2Q3AO2eO5Q12Q3Mf0O2S3zeQ3zg0120S3{!sY$K!#Dd&|f!}^$!#Xh+f1Q!#B[&S3}!#BX%:Q3EQ1RQ3}!sC+!}T%~!sB$}!#G_%3|!sE+!}0&S40O2f0Q3{Q3~Q40!#=',!#Ck+S41!#5u'1Q41O3S42eQ42Q2bQ3dO1S43!~B'eO2S44!~[$F!~[0F!~[3V!#<c:!#:{,3[Q!#:a+IQ!#:8?!#<@,!tB'X!#6r-^O!#El8`O1Q3yO2Q1U!xW%!xY+!#6d7<!#=q$>O2S45!su'<!t+&!#;F1`!sP+6!#;I147Q2`!#;i-S48g012KS4!#N7%Q1>Q1JO3O!#[|'!sv&!#Lq$>Q46O2Q1I!t61:O2O3!t2';Q3!tU-Q35g012dg013JO2S4<!#EB$!s`$eO3S4=!#D6+4:!ym%4:!#=W%S4>g0140S4?g014LS4@Q1<fa!tH+AeS4BQ4AQ!#Yk-c!|a%cfb!sj%CQ1U!s4'Q1Cfb!vT$!ui,!s8$!um&S4D!s='!su'd!su%dfc!su%EQ1U!s4,F!v:'C!tF%;Q4F!s3&!t>%I!s71!vG'Q3!sP0!v4'!s5&S4G!#GE/!t[+e!t[%efd!tM%HQ1U!s4,IQ1Cfd!sg%!#{/%4J!s:+!x|'g015fS4KQ!sV-!tN$!s2$!#V[$4L!tN$!s;$!tB$!tR-f!tR%ff!#?]$4MQ1U!s4,N!sY&O2S4O!{b%4O!s{$!tN-6MS4PQ!sR-!wR,e!wR&S4Q!s;'!|F-g!tJ%gff!t<%RQ1U!s4,SQ1Cff!sv%J!w0'g0173S4TQ!sE0!t='f!t=+U!#dW,!t='h!t=%hfg!t/%VQ1U!s4,WQ1Cfg!yd%W!xG+4?Q4@Q!sC-S4XeQ4X!zb$TfifhO!#5_$S4Y!zD-Y!tU&ZO!}2+TfjfiO2S4!#gj&1Y!yw$!$LI&!ys$!s3%S4\!};/]!yu$[Q1YQ!}$,Y!}$&^!}$-!#i5%4\!#7A'_!u7&1Tfkfj!ty+`eS4aQ4`p-0!s%+!#<:3!s%0g017YS4bQ2jg0189S4cg018eS4d!sD%9NS4eQ10Q!s7':7S4f!s1&`S4g!s1%;AS4h!#?l&4ig01;_S4j!sC%<HS4kQ!s%Rg01<gS4lO1O1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4y!si%zO1S4{O2S4|O3S4}!uH%Q!ts$Q4pO2S4~Q!uQ$Q4i!s='nO2S50O3S51O3O3S52!s]'!sO2zO2S5!sH$4!sB4vO2S55O3S56!sk%7!sk4!w%$!t'+!sj6qO2S58O3S59!sj%:O3!sl'!sc14|!sl'!uS+lO2S5;O3S5<!sc%=!sa0!v#0kQ4{O1S5>O2Q51O3S5?!sG'}!tm-!sY/rO2S5@!sT&AO3O3!tj2!tg2!yV'=FS5!#Cr$4g01=gS5C!sE$iQ14Q!yp$!#5>$5DO4O3!t<'tO2S5EO3Q!uC%!t'4!sL%oO2S5FQ50!ug%GO3S5H!tc/g01>HS5I!t4$3Q!$`C/!s%>8!$^-2!$^6'5JO1S5KO1S5LO2S5MQ5!tm-!x=$!ud'Q!u_&!uY$5LO2!s:$!u\%!uQ$!xA&MQ58!vm%!s$,g01?1S5NO2S5OQ!}p$Q4c!w57}!tJE13!}j&!tO,S5P!tR&!xZ%1Q!yP%Q!w3$!vg%R!t=0!z8,}Q!sM%S5S!tJ04iQ57!sy,:!y3?53!x71xO2S5T!x7&O3Q5?!vs2!u@%4hQ5KO1O2S5U!w?D5U!w74!sM%U!w76Q!w2%V!w2&!w;+!s8P!wh+!}1856!tF$Q52O3S5W!v|1!}555Q!|t+5H!ts0X!t=4!wq'!wX6W!z#+!wI3T!tf-!w>/!t:0Y!uZ'!tC'!s8J!#T_%!w,3!s$3!#e^'!#Tz-!#U-4:O2S5Zf:!#Tf+f4!sA&8O2S5[O4f2!sX06O2S5\!sX/!#U`,!s+&!s@%f5!sY&9O2S5]O4f3!sp07O2S5^!sp1!#V4E!#ub7Q!#tT9<O6!#s~A!#V#&3o!{e%_Q3I!#t1&YO2S5`!#T\&7S5a!#U\+!tl:!s=9!#uhV5`Q32Q!#uX,S5b!#W'Iu!s`$mQ!#W7'5`!u_'@O2O3Q5_!#W'/!uJX!tQAr!u30S5c!u1I!#ZV+=!$r^+S5!#If$5e!s{$!#Y@'pO3S5f!u>c!tiR6Q!t\'g!wf1!vf|I!vf/h!t4,t!su[5e!#]j&!|D:=O6S5i!uJ|3!uJ$r!uJ+j!uJa3Q2y!uJ,S5k!|fBe!tM2l!u_^!~7:5cO6S5m!yoI5f!}e33rQ5gO3Q5e!}]~!}]$!vZ%f!#cj3!sr\!vv-n!#x,J!tR$g!u_+!uaF!}^@{Q32!sv,!sra!~R'!#8l&oQ2y!#y|+!t&D!#:JO>O6Q5l!u$b!yc0s!yX/!xKav!|C$!s}%!s+%p!#9R&oQ3rO3O3S5pQ5`!t>i5p!yc$v!srh_!#:&1q!{Nc3IQ3u!xrb!z5@x!|Y2r!yJ;?O6!tQ/!#6=Vw!~a1!ytD!xu+w!xf%!}m&!}o$!s$A!$'9E?!#oD$!#o<$!#o4$i2C4__x!sF%Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x1!$@D$G!$+@$i2H4__p!#pa$Hi2I4__p!#pa$Ii2J4__p!#pa$J!#[KLQ11f:Q1:f5!#]J&4ZQ!$78&S5s!#lO%5!#]w'f;O2S5tf7!#dY,!sJ%3!#^_$5u!s6&:!#qA%5f6O2!sV64!$Ez%!s3$<!#aG,S5v!t`&JO!$N;%f6f<O2f@!#c%&S5w!$/:%6O!$Iy'J!%#=$:f=!t<$!sQ+x!t2&7!t?%!uT,y!#gq-f9f:O2!uU%z!#sz%8f?O2f>O2S5{!u4,2Q1JQ5z!#dj$1J!%,G$!s0$A!tC,|!ub08f@O3S5}Q12f?!sW%1fFQ1:fA!%'M&!tX-=f>O2!$~x$!tU$<f;O2fBO2O3!ul$Rf>f?O2S5~!sG$Rf@Q1OfBf=!sp%!#bZ%2Q1RfAQ1OfC!%$v&Rf?f@O2S60!t@'fC!w|%6!%0M%fB!vn,BfAO2fM!s7,OfAfBO2S6!#vd&CfDO2fEO2S63!wA$Q63Q1RQ6!t|%!$6'2!s+~!#w|>!s+$C!s+$D!s+$E!s+$F!s+$G!$5\$!s+$H!s+$I!s+$J!$,^'lO!$,^&!#l\3m!#hM$mflO2S64O2S65Q1U!s7'6O2S67!sj&O2S68!sl%68!{A&!sw'64!#Nn$69O2S6:Q1;!s9,;!s4$!sl,!sd$K!t1'<Q69Q66!sU$!t^&!sN$fDf2f3f5f6f7f8f9f>fBfCfEfFfWfXf\f`feOO!#zQ$!xM,CQ1Cfk!tz%=!u],!ux$Tflfk!y]%U!s1'S6>!xe&>!xe$=!sf+O2O2ei2K3H11!t4$Ki2L3H10!s3$Li2M2H!#{l$Mi2N2H!#6X$Ni2O2H!$9N$Oi2P2H!#|D$Pi2Q2H!$C_$Qi2R2H!#6|$Ri2S2H!#76$Si2T2H2!s2$Ti2U2H!tG%Ui2V2H!tF%V!s+$!#}4B!$2P/D!#sC%YO1Q3!$Uu%!#{H&6?!|U+1Q6?O3S6@eQ6@Q43Q!#{5%!$/},!$/r/IQ!$/J=gQ!$1J,!sX&3gO2Q!$6x13^!tk&^O!$0Z0!#zE$!#u7%!#{b9c!#|[&!t/'V!#|z2y!#|z645Q47Q48Q4;Q4=Q4>Q!#x/-4!$4|&b!t`2c!t`1!#x1%!#wr,4E!#wL-!s`-d!s`,S6A!#wt36AQ!#wt0!s70!#wt-!s?-Q!#we44H!s~&d!tN2e!tN/BQ!#wg'6C!{a&CQ!#wg2Q4KQ!sQ-Q!#wS84M!t@&e!t@2f!t@/DQ!#wU'6!$G6%6E!#wU/Q4PQ!sM-Q!#w>14!vO'f!t52g!t5/FQ!#w@5Q4TQ!s@/!#w%14V!t$&g!t$2h!t$/GQ!#w''6G!#w'1!sC-S6HeQ6HQ4YQ4]Q4^Q4_Q!#u#,!#@TA!#tt&?]S6I!#gk0kQ5>O1S6JO2S6K!sB'~Q5FO3O3S6L!#ja2!#m-+=!s%X6Q5KO1S6M!#mE:!s$22!tF';!u/36JO1S6NO2S6O!#em&@!#hu%S6PO3S6Q!#ri2!u3/X!t-%S6R!#fk0!#ig$P!t7'wO2!#pq+kQ4!#:K%SO3S6T!#ga26OO3S6U!ty1sO2Q!#tK%6VO3S6W!te2!tP+6V!sw4KO3S6X!#uL3yO2S6YO3S6Z!#g<%!s_0!#lh&!w,$2!t+3!sv/5E!#g~'!ta8!sX&!w$'!y:+55!w1$S6[!sb$6V!si5PQ!wL%\!wJ9!tj%S6]!t8'!uP%mO2!s^&^!sw3!sP'6S!sH&_!un;!$>C%!z[U1=Q5J!zSD!s$,2S6`!wk$!tP&6`!vp-!s$/Q5!$vN$6a!#l_%!s/?IQ!}/w!s53!s%G!sS2E!v1F!s$-S6b!sKE!s$$2Q!}c>6!s%T!#3eI2S6c!yj'!~&'!}t3uO2S6d!sC'Y!~$&!s$%S6e!z`1cQ!~;4!u=0WO1S6f!tH%g!tH3!#50+!$|3$!#3:&h!sx;!v|$2S6i!}b1!u7'5T!si&!|<$!|[3c!~?:ZQ!~1&!st26Y!s/'d!uz2j!uz4\!#6v>!s%U!vP$!s$G2S6k!tA'F!#4B%S6l!tn1g!sH-!v6$S6m!sB'iQ6^O!}t?n!}Y~!s%3!{TJ!sP2D!v&%S6o!vKB!s$+S6p!sKE!s$$2S6qQ!#<D@!u72!u^J!s85!upI!u[M!s$J2S6r!}N4!yE'5TO3!uj1BO2!s<$O3S6sO!|D-!~v2kQ!}|46q!s/'VQ!sb0!vs3!#7_[7!u^=S6t!s922S6u!~p1Z!$+/$!#=p/!~J3r!sY1!#Bf'5!sk-!$+f%!u[7!tA+6P!t62!}j'6m!v49!zq$2Q!#>b4uQ!#>T-!vi5!vB2!s%J!sS1!v[4!s$DS6v!t~%YO3!#C&3!sA%!#>u8O!#414w!#41&!#4:'w!$+i:!$+Y>!$'P%:Q5]!$+8,5^f5!$+-=5\f4!$,#,!$'|&5[f:Q5Z!$'mH!$&I[!$%[J!$ZZ+?!{?%x!$%k<7!$%kk!$#SJ5o!$$y,!$\Z,5dO2S6yQ6xO3S6z!#x~+3pO3S6{O3S6|!ts~!ts1e!$%8h!$$cho!#o$&!$$H_!$#sho!#p\Ho!$#p/O7S6}!u/]!$#TI6|!$#T6eO3Q5o!$#T~!$#T'!z^+!t1C!$##,5kO!#~Uie!tKJ6}!t<`!w+0s!vy/!s}az!#|u26{!x4't!$gZ$6~O3S70!#|xk70!w{$z!w{K!#|Kf6xO!#|K_5r!#38C2y!$=;&GO2!}7+!wca{!vH$y!u24!tY@w!x@,6~!w|/O!#|>y!#|6$!#|-$!#{~$!#{v$!#{m-!#{e$!#{CO6!#v3&!#{7'7Q1RQ5tf8!#gj,!#zx37!&$O%f4f6!#h</5vQ5wQ5xQ!#yY1;!%|+%f8!%}g%71Q!#yP371O2Q!#y6'5}!#z}+@O2Q1:f@!%~W&!t$'5~Q1Of;!#xN&R!s4%:O2fA!#y&&60!#xy$!#yE$>!tT%=f<O!#y$2!s>%?!sG%>!sy+f@!%x4$Q!#xw'CO!#xw,!th$2f@!&+p'!#x|%CO2!%uI$:Q6!t+'C!#yZ$!#mq3!s+~!#xmi!#xa%IQ1QQ65!#is%l!#is1mO1O2O1S7!$p;$73Q!#xN'74!#xF$6:Q!#w}$!sC-Q74Q69!#wn,72Q6<Q!#wt9?fB!#wr0fLOM!|O$8!w2$=!#p6&K!#wQ$Q!#w>&!w>&e!sR$K!s+$L!s+$!sd%N!s+$!#xf$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!#vOH40eO4O4i2W2Hk!s:$Wi2X1!%&@$Xi2Y1B!s1$Yi2Z1D!s1$Z!yr'K!%G8$S75Q1M!s2'!$'{&!#zV%Q76Q!%<O&S77Q2a!z1%!%=2$77Q!%<l,!s?$77!v>&75!sB+!v8&!v<$i2[3_H!%?s$[i2\2W!$0#$\!$y3$n201100!%J>$!s/$0!$0w$Vi2]2W!$0a$]!sRE^3_H!s3%^!sSE_2_H!s2$_!sR=i2`2M!ty%`i2a2M!tY%a!t+Eb2M!$2v$b!sREc2M!v9%c!sR?!y4%012_i2d2HS!s2$d!sX+0!sX9i2e1!u]%ei2f2HW!s2$fi2g2Hc!s2$gi2h1!s1%hi2i1r!s1$io").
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
