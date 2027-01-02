(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/OverlayHuff2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Wf_nat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_OverlayHuff2 () := KReplay.lz_vm "##C_I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool!sF?list00I46Stdlib5Lists4List5NoDup00C!sB62InC!sy15Logic3notI!s?72eq00K!ttA1!s`9or00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<OverlayHuff1=lsum_in_spli!u-;x!v\4!ua&and00C!uI;3appK!w<A2!uLy4lsumK!yE?1C5!xA&6ZArith6BinInt1Z3add!xG88eq_ind_r!sD86!sD%!y@79in_app_or!sD;or_!vJ5!xj,1!t@89False_ind!s_<2!t?7>!{;$_remove_1K!zj;!tD96or_ind!x~85!t`$!{KD2!y'B1!}A+9micromega:ZM!s1';!ww%!yC$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'!#3++!su35eK!vQ5!ul-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF2!|r=8positive!t98!u/13Op201K!v>A1!v}<8B!uo&C!yN@CZ!sT$Checker_sou!}e-!sX8=!sX0C!yb<4find!#4xx9lsum_zero!t-y8!t-$ext!t,~!#52$!~1L2!yFD5Psatz06!sOK4!{0>3Pol!z:/!#8z53!t6K!#5/<3nat!sEC1!vBN1!#5M?3!sD@1!#5ME8!~7G1!sKG!uk=6option02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Fixpoint rangeZ (lo : Z) (n : nat) : list Z :=
  match n with O => [] | S k => lo :: rangeZ (lo + 1) k end.

Lemma rangeZ_in lo n x : In x (rangeZ lo n) <-> lo <= x < lo + Z.of_nat n.
Proof.
  revert lo. induction n as [|n IH]; intros lo; [cbn; lia|].
  cbn [rangeZ In]. rewrite IH. lia.
Qed.

Lemma rangeZ_nodup lo n : NoDup (rangeZ lo n).
Proof.
  revert lo. induction n as [|n IH]; intros lo; cbn; constructor; [|apply IH].
  rewrite rangeZ_in. lia.
Qed.

Lemma lsum_zsum f lo n : lsum f (rangeZ lo n) = zsum f lo n.
Proof. revert lo. induction n as [|n IH]; intros lo; [reflexivity|]. cbn [rangeZ lsum]. rewrite IH, zsum_shift. reflexivity. Qed.

Lemma lsum_filter f (P : Z -> bool) l : lsum f (filter P l) = lsum (fun x => if P x then f x else 0) l.
Proof. induction l as [|x r IH]; cbn; [reflexivity|]. destruct (P x); cbn; rewrite IH; lia. Qed.

Lemma filter_nodup {A} (P : A -> bool) l : NoDup l -> NoDup (filter P l).
Proof. apply NoDup_filter. Qed.

Lemma lsum_ind2 (P : Z -> bool) f l a b :
  NoDup l -> In a l -> In b l -> a <> b -> P a = true -> P b = true ->
  (forall c, In c l -> P c = true -> c = a \/ c = b) ->
  lsum (fun c => if P c then f c else 0) l = f a + f b.
Proof.
  ltac2:(KReplay.run1z (kr_t_OverlayHuff2 ()) [] "#$3vp%1p%2p'2g0000S10g000NS11pB1000Q10Q10i201xpB112!sE$nS12Q10O1!sD%g001NS13Q10f2O2g001jS14!s5$f3O3Q!s2'4O3g002AS15g002ZS16Q10f4f3O3O1Q16Q11f8f5O1g0034S17O3!s<&9f5O1Q!s7%0!sw&0f9!sF+<f1!sF&g003TS18!s?$0f2f:!sK&0f2f9O3O2!uP%!s+%i211c!uP$!tB$nS19f9f8f5f6O4g005RS1:Q!ue+!s-'!s94g005lS1;!t8$!s9%f;g006GS1<Q10f1g006dS1=Q10f:f0O3O!v9$;Q15!uF&:f1!u~%!s7,0O3O1O2O2i222l2pB012!s4$32l1!s4$3O2Q!tpHQ!tk1<Q!tf&Q!ta%;!ta8;!ta3;!ta,!t['!tU%!w%%g007DS1>!wk$1Q10f>f0O1f=f!vB%8_S1?n010!s#$20!wN$0121f;!yO$9=S1@f<f:O1f<f9!t7$3f0!uMM>!uM2=!uM8=!uM3=!uM5!t:E?!t:&2!t:&>!t:8>f2!t:1>!t:3!vY%Q!vT/B!vT$Af!tC$!vO9?O2Q1@f@f>O1f@f=!vJ5!t{0A!t{&4!t{&@!t{8@f4!t{1@!t{,!sw2B!sw&5!sw&A!vr$!sw3Af5!sw1!sM%1O!ul7F!ul$E!ul?C!ul%DfBO1fDfA!ul,!th,D!th&7!th&Cf3!th6Df8!th1D!ur%!u_&!s<'Ef9!sM1E!uH'!u54J!u5$I!u5?G!u5%HfFO1fHfE!u5,!t,'Gf;!t>1H!tv%g009ZS1A!xM,!uZ$=!uZ&I!tu$3S1B!sG,!to4N!to$M!to?0!to%LfJO1fLfI!to%i241l!sH$4g00:8S1C!w4+J!t?,!#7?+1!#7?'O!#7?'Q!#7:,M!#7:,LO3S1D!#7=0!#78$!t@%fAQ1Bf5O6!t/-!ut&>!ut&Jf:!ut%E!tF+N!tF1D!t=+K!#8Q2!t:%Q!uI-K!uI,4!xG'3!t[&FQ1Ef6O6!sA&IQ!tB%!sc,L!sc2L!sc-H!u-&?!u-&K!x[$3S1Ff7!sy+KQ1F!sy1M!sy,3!uu$!#3@%4fJ!sw&@!sw&Lf<!sw%Gf8O6!sU%Q1!z4$A!s1$@!y#0Q!y#$P!y#>S1HfAO2!s\$H!t3&Mf=O3S1IO2O2S1J!su$6!w]&@fPfN!sz$MO1O2S1KO3i251z!su$5!tU$1Q17!s+$6!ta6R!ta$Q!ta@LfB!ze$!sY&0!tB%!sU4!s~$Lf>O2!#4m$!tY$61b!sm$6g00:TS1MQ10fAQ1IfLf2O5!yC$!w~&AO!#@I&LQ1IO3O2g00;2S1NQ10fBf>fM!sU,MfB!sU+M!vG&Nf>!#3}$!sK'NfCO3S1O!s5+?O3O2f0Q1OfRfP!|R$g00;PS1P!sJ&PfEO3S1Q!s5+AO3S1Rf1O3i272H0pB2127i281H!uO$8f!z:,N!tW&O!t7$!}8-PfO!t|+Of@!sA&QQ1R!t]%!sK$QfP!#6Y'0fRfQO3g00;jS1S!uI,RfGO3S1T!s5+!uX$UO2!#3t$O2i293Heq!tu$9!tp/RfTfR!ui'<IS1VQ1TQ1Uf1O3!uK%!sT,n20!xI+!s-$1!x~+!sF:1000O5i2:2Ib!st$:!x:,!|A$Af=O3!uH$<cQ!x>&Nf1O5!|D'<!s<&O3O2S1Wf0i2;2ND!ss$;Q1WQ19!sK&Cf?O3fNf1f0O4!#BlV!sn&E!z1%!#@O/P!#=>7P!#@O2P!#Bv:!#DMX!tS&F!{;%!t_0Q!t_8Q!t_3Q!#DW@!~U3U!~U$T!~U@XfE!#:<$SfQO1!se$XfA!~<'!s=&fSfP!#DeS!uY&HfD!ue4S!ue8S!ue3S!#DoU!t8&IfE!tD+!#Dy&T!tD8T!#Dy2T!#Dy:!v{1Y!v{$X!v{@YfI!vd%WfU!v{&YfE!v{,!s=$fWfT!#E>@!u>&KfG!uJ+!#EH&V!uJ8V!#EH2V!#EH:!su&LfH!t%+!#ER&W!#ER7W!#ER2W!#ER2!vE1]!vE$\!vE@ZfM!v-%[fY!vE&ZfI!vE,!s=$f[fX!#Eo5!u'&NfJ!u7+!#Ey&Y!#Ey7Z!#Ey2Z!#Ey7[!#Ey2[!#Ey0!u\1a!u\$`!u\@[fQ!uE%_f]!u\&[fM!u\,!s=$f_f\!#F>4]!#F>2^!u;'!#CC2UfQO3S1\O3S1]!sV$6Q10f1faO3O1S1^fff2O1Q11g00=FS1_Q1!#Ew%6Q11fgf3O1f0O3!#?2&1fif5!s9'6!uh,1fif6!ud6Q1?O3i2<2P!#UX$<f!sn'hf4O!#Dk&S!tf&h!#W$$?O3Q!#>s$ZfVf5f4!#>r-5fZO!#<E&5fVO3O2Q!#>l$[!xW&gfWO3S1`f6g00=`S1a!sU&6f[O3S1b!s5+!sN$c!t&$b!#=O+gf6O3Q1c!wP%bfjfh!vz&!#>o&8f]O3S1d!sZ,if8O3S1e!sG+YO3S1fO2S1g!#<[2Q1c!sz-VQ1dQ1g!s/$eQ1f!|u%!#=316!tr'!u/%Q1`O3O2eO5i2=2Ic!sT$=!v3'!xj&Z!v,&f!vC$3O3fMf6!#JV&!u-'6fg!x8'f6ff!vl%!sC'7fh!sC+7fgO3g00><S1h!#@?'8fiO3!#Fv$fj!z=5_f[!}#%!z7,k!|D+1fp!z:%7!x>+!}i'b!u1&nf^!}i'h!yU$8!y[%i2>2N!yg%>!s+$=!|d'i!sp&j!sp&^fZO3S1j!tS/kfj!tS-ofl!tS1m!sa&a!tS&mf]O3O3S1k!zU+bf^fnf3!zU/nfb!sh+!u,%2Q!z7+ofcO3S1l!s5+_O3S1mQ1hQ1lfrfpO!#9:%1O1!s;$SQ1hf0O2S1ni2?2H2!xP$?i2@2H1!s2$@!uh$7Q1m!sf,X!sf+n!sV%!sP/f0O6!y>%!yl%!s+$<!s+$>!s+$=f9f0f8f7f4f3O:!s\+1!xZ+h!xZ+iQ!w0+iQ!v|1j!v|2k!v|1lQ!vf%_!vy$!#8u&fmfmO!~g%hf3!#FS$!#FL-!t{M!#E|/1!#E|&i2A1o!sw$A!s+$8!#=c%<!tu&hf4O1g00>Y!tj'Q1?!sJ'n0112600020100f0O!wH%<i2B2b!#J:$B!ti/!s+$!~;%]Q1^!uX%!#5~%ff2O1fe!{_%!#6&6!#S<6!#W72!#TA&`f:O3S1oO3S1p!sJ,!t=%!#:,,ff0!tC$!#:,>qf0O2fdfaO1!#SQ&!#R-8!sm$fd!ss@rf>O2S1s!s_$rQ1oO2O2S1t!sl$!x^$0!t90!#Qj=q!#_k%!#Q>'!s^$!#Q>8qf;O2S1uO2!uA26!uA'!u>%?!s;$0f>O2!t`+Q1@!#Sb$!t-&!sk55!sk9:!sk1!sE3!#ay%!so$!~0%v!s~;?!t[<!sy1;!#>c$!skF!s5$!t>60g00?9S1wg00?YS1xO!#Ge$x!{k$@ES1yQ10f1O2g00@cS1z!yq$g00AAS1{g00AeS1|!s;'BPS1}g00BoS1~Q1~g00COS20g00CoS2!#Q5%DZS22!s1%E=!tz%O2S23Q!s<+`S24!s1%FCS25O2S26Q23O!#PQ$FhS27Q2!#mJ$GOS28O7g00GoQ!tX&Q20O2S29g00HQf0f2!~$$1Q17!#@^&g00ICf0f2O2Q17O3dg00Io!tZ%f1O3O4S2:i2C4__ff!~7$Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x!#_/$F!wD4!x7$?!wv$0!~<$12F!{d+1i2G7__arith!st$G!xZ/00!yt$g00JNS2;f:O1O6!sG3>O2Q2;f>!sB+r!sZ&KnS2<!}4$!zk/!s4$!#=:$f;O3f2f!#3f5!#^$&bf<O3S2=O3S2>!sJ,!se$2!#_Y+S2?!#B`%@Q2=f1Q1V!sK&1f@O3S2@!#?9+bf1O3S2A!sG+!t0$BO2S2CQ1VQ2AQ2B!#L3$Q18Q2@!sO'Q2=O3O2S2DeO!#@p&WfSO3S2E!#_n$!#?G%bO3S2F!#:F%c!uf/>!#?-+!#7J'!sA$cf=O3f5!#5%$!#<+'!#9k$=f2f0f1O!#CB'5Q2FO1S2Ge!uv&!sr&O4O6Q1sQ!w;5>!tS/?!w;52>Q!v`4PQ2@Q2Cf0O3Q!ui%!u]&!uQ9B!uQ=AO3f6!uQH!uI8fdf`O1fZ!w$'Q1tfcf`O1O3e!#8,&p!z/$MMS2HQ1rf>Q1oO3O6Q1\!#fD$!#:/'rQ1\O2!sf'Q1C!s?'q!x@&VfR!#Ap$!#8v+efb!#4i+f!#8f,VO!#da$qfRO2O2S2IQ2H!s?$!sk$!tF'2I!#5T&!s|$!s%+=Q1xg00Nlg00OX!#3}$PA!s-&j!s-%QKQ25O!#5]$QiS2J!s=%RRg00S1S2K!#NZ$Q!s?$Q2KO2O3g00SPO2Q1wQ1x!tE%!#6X'T<S2L!sQ$!s+$!#6d$4O2f2g00TZ!x}$O4f1!s@&3O2O4Q!#6{+U8!#5A'1}Q1~Q1~Q20Q1{!s=8!#?i$2!vk$26Q!#6Y&U\!uJ&S2MO3Q27!s@+VAS2NQ2N!sF%!sH$OO4Q!#6f%VfQ1~O1!t<K!s/%4!s+$N!t@+PQ2M!~:$27!sI'PQ2OO3!t6&O8Q29Q2:!#6z$!#6n$!#6e$!#6]$i2H4__x!#Bw$Hi2I4__x!y2%Ii2J4__x4!s4$J!x[1!#<C'f2O!$%f%!s9'1Q1@f2!w2$2!s1%4O2!#Bf,12F!s+$H!s+$I!s+$Jf0fffc!#=1+1Q10fhf0O1fg!#AP>2QfTO2fffd!sb%2QfXO2f1O5!#8M$!}T'2128i2K4REST!s4$Ki2L2M!un%Li2M2M!#9g$Mf1f0O2!#Ft,1!#es$!#f8&i2N2E!s^%N!sREO2m!sR%O!sR712!sR/P2m!tR%P!sR=i2Q1e!u7$Qi2R3ND'!s3$Ri2S3Ib!s3%S!#o/$fG!#31+JQ1@fO!s<$OfL!|s%!#3t$!#r<&A!#mD%!~Q$H!s5'!#LO$;i2T2Ia!s2$!v\%:i2U4ONLY!s4$UfJf5O6i2V2N!ud%Vi2W2N!uD%W!vDEX1!zM%X!sQC!s+$2!viC!s+$3!sL?212Q!sL$Ui2Y2P!#pl$Yi2Z2Pa!s2$Zi2[2N!td%[!s+$!#M%$T!s+$;!s+$6i2\1!sU%\!s+$4i2]1f!s1$]i2^1P!s1$^o").
Qed.

Section GTree.
Variable g : gtree.
Hypothesis G : gtree_ok g.

Notation lo := (g_lo g).
Notation hi := (g_hi g).
Notation par := (g_par g).
Notation leaf := (g_leaf g).
Notation wt := (g_wt g).
Notation ext := (g_ext g).
Notation depth := (g_depth g).

Definition npos : nat := Z.to_nat (hi - lo + 1).
Definition allpos : list Z := rangeZ lo npos.
Definition nonroot : list Z := rangeZ (lo + 1) (Z.to_nat (hi - lo)).
Definition leaves : list Z := filter leaf allpos.
Definition internals : list Z := filter (fun p => negb (leaf p)) allpos.

Lemma lohi : lo < hi. Proof. exact (go_range g G). Qed.

Lemma allpos_in x : In x allpos <-> lo <= x <= hi.
Proof. unfold allpos, npos. rewrite rangeZ_in. pose proof lohi. rewrite Z2Nat.id by lia. lia. Qed.
Lemma nonroot_in x : In x nonroot <-> lo < x <= hi.
Proof. unfold nonroot. rewrite rangeZ_in. pose proof lohi. rewrite Z2Nat.id by lia. lia. Qed.
Lemma leaves_in x : In x leaves <-> (lo <= x <= hi /\ leaf x = true).
Proof. unfold leaves. rewrite filter_In, allpos_in. tauto. Qed.
Lemma internals_in x : In x internals <-> (lo <= x <= hi /\ leaf x = false).
Proof. unfold internals. rewrite filter_In, allpos_in. destruct (leaf x); cbn; intuition congruence. Qed.
Lemma allpos_nodup : NoDup allpos. Proof. apply rangeZ_nodup. Qed.
Lemma nonroot_nodup : NoDup nonroot. Proof. apply rangeZ_nodup. Qed.
Lemma leaves_nodup : NoDup leaves. Proof. apply filter_nodup, allpos_nodup. Qed.
Lemma internals_nodup : NoDup internals. Proof. apply filter_nodup, allpos_nodup. Qed.

Lemma depth_fuel_S f i : g_depth_fuel g (S f) i = if i <=? lo then 0 else 1 + g_depth_fuel g f (par i).
Proof. reflexivity. Qed.

Lemma depth_fuel_stable : forall f i, lo <= i <= hi -> (Z.to_nat (i - lo) <= f)%nat ->
  g_depth_fuel g f i = g_depth_fuel g (S f) i.
Proof.
  induction f as [|f IH]; intros i Hi Hf.
  - assert (i = lo) by lia. subst i. cbn. rewrite Z.leb_refl. reflexivity.
  - rewrite (depth_fuel_S (S f) i), (depth_fuel_S f i). destruct (Z.leb_spec i lo); [reflexivity|].
    pose proof (go_par_lt g G i ltac:(lia)). rewrite <- IH; [reflexivity|lia|lia].
Qed.

Lemma depth_fuel_stable' : forall f f' i, lo <= i <= hi -> (Z.to_nat (i - lo) <= f)%nat -> (f <= f')%nat ->
  g_depth_fuel g f i = g_depth_fuel g f' i.
Proof.
  intros f f' i Hi Hf Hff. induction Hff; [reflexivity|]. rewrite IHHff. apply depth_fuel_stable; [assumption|lia].
Qed.

Lemma depth_root : depth lo = 0.
Proof. unfold g_depth. pose proof lohi. destruct (Z.to_nat (hi - lo + 1)) eqn:E; cbn; [reflexivity|]. rewrite Z.leb_refl. reflexivity. Qed.

Lemma depth_step i : lo < i <= hi -> depth i = 1 + depth (par i).
Proof.
  intros Hi. unfold g_depth. pose proof (go_par_lt g G i Hi).
  destruct (Z.to_nat (hi - lo + 1)) as [|f] eqn:E; [lia|]. rewrite depth_fuel_S.
  destruct (Z.leb_spec i lo); [lia|]. f_equal.
  apply depth_fuel_stable'; lia.
Qed.

Lemma depth_nonneg i : lo <= i <= hi -> 0 <= depth i.
Proof.
  intros Hi. remember (Z.to_nat (i - lo)) as n eqn:E. revert i Hi E.
  induction n as [n IH] using lt_wf_ind; intros i Hi E.
  destruct (Z.eq_dec i lo) as [->|NE]; [rewrite depth_root; lia|].
  rewrite depth_step by lia. pose proof (go_par_lt g G i ltac:(lia)).
  assert (0 <= depth (par i)) by (apply (IH (Z.to_nat (par i - lo))); lia). lia.
Qed.

Lemma depth_pos i : lo < i <= hi -> 1 <= depth i.
Proof. intros. rewrite depth_step by lia. pose proof (go_par_lt g G i H). pose proof (depth_nonneg (par i) ltac:(lia)). lia. Qed.

Lemma root_internal : leaf lo = false.
Proof.
  pose proof lohi. pose proof (go_par_lt g G (lo + 1) ltac:(lia)).
  replace lo with (par (lo + 1)) by lia. apply (go_par_int g G). lia.
Qed.

Lemma wt_nonneg i : lo <= i <= hi -> 0 <= wt i.
Proof.
  intros Hi. remember (Z.to_nat (hi - i)) as n eqn:E. revert i Hi E.
  induction n as [n IH] using lt_wf_ind; intros i Hi E.
  destruct (leaf i) eqn:L.
  - pose proof (go_wt_leaf g G i Hi L). lia.
  - destruct (go_two g G i Hi L) as (a & b & NE & Ha & Hb & Pa & Pb & _).
    pose proof (go_par_lt g G a Ha). pose proof (go_par_lt g G b Hb).
    rewrite (go_wt_sum g G i a b Hi L Ha Hb NE Pa Pb).
    assert (0 <= wt a) by (apply (IH (Z.to_nat (hi - a))); lia).
    assert (0 <= wt b) by (apply (IH (Z.to_nat (hi - b))); lia). lia.
Qed.

Lemma ext_mono i x : lo < i <= hi -> lo < x <= hi -> ext i < ext x -> wt i <= wt x.
Proof.
  intros Hi Hx. remember (Z.to_nat (ext x)) as n eqn:E. revert x Hx E.
  induction n as [n IH] using lt_wf_ind; intros x Hx E LT.
  destruct (leaf x) eqn:Lx.
  - apply (go_greedy g G i x Hi Hx LT). left; exact Lx.
  - destruct (go_two g G x ltac:(unfold g_pos; lia) Lx) as (a & b & NE & Ha & Hb & Pa & Pb & _).
    rewrite (go_wt_sum g G x a b ltac:(unfold g_pos; lia) Lx Ha Hb NE Pa Pb).
    pose proof (wt_nonneg a ltac:(lia)). pose proof (wt_nonneg b ltac:(lia)).
    destruct (Z.eq_dec a i) as [->|NA]; [lia|]. destruct (Z.eq_dec b i) as [->|NB]; [lia|].
    destruct (Z_lt_le_dec (ext a) (ext i)) as [La|La].
    + enough (wt i <= wt x) by (rewrite (go_wt_sum g G x a b ltac:(unfold g_pos; lia) Lx Ha Hb NE Pa Pb) in H1; lia).
      apply (go_greedy g G i x Hi Hx LT). right. exists a. auto.
    +
      assert (ext i <> ext a) by (intros EQ; apply NA; symmetry; apply (go_ext_inj g G i a); auto).
      pose proof (go_ext_par g G a Ha ltac:(lia)). rewrite Pa in H2.
      pose proof (go_ext_nonneg g G a Ha).
      assert (wt i <= wt a) by (apply (IH (Z.to_nat (ext a))); lia). lia.
Qed.

Lemma regroup (f : Z -> Z) :
  lsum f nonroot = lsum (fun p => lsum (fun c => if par c =? p then f c else 0) nonroot) internals.
Proof.

  transitivity (lsum (fun c => lsum (fun p => if par c =? p then f c else 0) internals) nonroot).
  - apply lsum_ext. intros c Hc. apply nonroot_in in Hc.
    pose proof (go_par_lt g G c Hc). pose proof (go_par_int g G c Hc).
    assert (In (par c) internals) by (apply internals_in; lia || (split; [lia|assumption])).
    destruct (lsum_in_split internals (par c) H1 internals_nodup) as (l1 & l2 & E & N1 & N2).
    rewrite E, lsum_app. cbn. rewrite Z.eqb_refl.
    rewrite (lsum_ext _ (fun _ => 0) l1) by (intros p Hp; destruct (Z.eqb_spec (par c) p); [subst; tauto|reflexivity]).
    rewrite (lsum_ext _ (fun _ => 0) l2) by (intros p Hp; destruct (Z.eqb_spec (par c) p); [subst; tauto|reflexivity]).
    rewrite !lsum_zero; lia.
  -
    generalize internals nonroot. clear. intros L1 L2.
    induction L2 as [|c r IH]; cbn.
    + induction L1; cbn; lia.
    + rewrite IH. clear IH. induction L1 as [|p s IH]; cbn; [lia|]. rewrite <- IH. lia.
Qed.

Lemma children_sum (f : Z -> Z) p : lo <= p <= hi -> leaf p = false ->
  exists a b, a <> b /\ lo < a <= hi /\ lo < b <= hi /\ par a = p /\ par b = p /\
    lsum (fun c => if par c =? p then f c else 0) nonroot = f a + f b /\ wt p = wt a + wt b.
Proof.
  intros Hp L. destruct (go_two g G p Hp L) as (a & b & NE & Ha & Hb & Pa & Pb & ONLY).
  exists a, b. repeat (split; [assumption|]). split.
  - apply lsum_ind2; try assumption.
    + apply nonroot_nodup. + apply nonroot_in; lia. + apply nonroot_in; lia.
    + apply Z.eqb_eq; assumption. + apply Z.eqb_eq; assumption.
    + intros c Hc E. apply nonroot_in in Hc. apply Z.eqb_eq in E. apply ONLY; assumption.
  - apply (go_wt_sum g G p a b Hp L Ha Hb NE Pa Pb).
Qed.

Lemma lsum_nonroot_split (f : Z -> Z) :
  lsum f nonroot + f lo = lsum f leaves + lsum f internals.
Proof.
  unfold leaves, internals. rewrite !lsum_filter.
  rewrite <- lsum_add.
  rewrite (lsum_ext (fun x => (if leaf x then f x else 0) + (if negb (leaf x) then f x else 0)) f) by (intros x _; destruct (leaf x); cbn; lia).
  unfold allpos, nonroot, npos. pose proof lohi.
  replace (Z.to_nat (hi - lo + 1)) with (S (Z.to_nat (hi - lo))) by lia. cbn. lia.
Qed.

Theorem W_leaves : g_W g = lsum wt leaves.
Proof.
  unfold g_W.
  pose proof (lsum_nonroot_split wt).
  rewrite regroup in H.
  rewrite (lsum_ext (fun p => lsum (fun c => if par c =? p then wt c else 0) nonroot) wt internals) in H; [lia|].
  intros p Hp. apply internals_in in Hp. destruct Hp as [Hp L].
  destruct (children_sum wt p Hp L) as (a & b & _ & _ & _ & _ & _ & E & W). lia.
Qed.

Theorem kraft_eq D : (forall i, lo <= i <= hi -> leaf i = true -> depth i <= D) ->
  lsum (fun i => 2 ^ (D - depth i)) leaves = 2 ^ D.
Proof.
  intros HD.
  assert (HD' : forall i, lo <= i <= hi -> depth i <= D).
  { intros i Hi. destruct (leaf i) eqn:L; [apply HD; assumption|].

    remember (Z.to_nat (hi - i)) as n eqn:E. revert i Hi L E.
    induction n as [n IH] using lt_wf_ind; intros i Hi L E.
    destruct (go_two g G i Hi L) as (a & b & NE & Ha & Hb & Pa & Pb & _).
    pose proof (go_par_lt g G a Ha). pose proof (depth_step a Ha). rewrite Pa in H0.
    destruct (leaf a) eqn:La.
    - pose proof (HD a ltac:(lia) La). lia.
    - assert (depth a <= D) by (apply (IH (Z.to_nat (hi - a))); try lia; exact La). lia. }
  pose proof (lsum_nonroot_split (fun i => 2 ^ (D - depth i))). cbn in H.
  rewrite regroup in H. rewrite depth_root, Z.sub_0_r in H.
  rewrite (lsum_ext (fun p => lsum (fun c => if par c =? p then 2 ^ (D - depth c) else 0) nonroot) (fun p => 2 ^ (D - depth p)) internals) in H; [lia|].
  intros p Hp. apply internals_in in Hp. destruct Hp as [Hp L].
  destruct (children_sum (fun i => 2 ^ (D - depth i)) p Hp L) as (a & b & NE & Ha & Hb & Pa & Pb & E & _).
  rewrite E. rewrite (depth_step a Ha), (depth_step b Hb), Pa, Pb.
  pose proof (HD' a ltac:(lia)). rewrite (depth_step a Ha), Pa in H0.
  replace (D - depth p) with (Z.succ (D - (1 + depth p))) by lia. rewrite Z.pow_succ_r; lia.
Qed.

End GTree.
