(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/cks/CkMathCrc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 11 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzW/S1/cks/CkMathCrc.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Btauto.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.S1.cks Require Import CkTables CkModel CkXt CkMultmodp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_CkMathCrc () := KReplay.lz_vm "##n[I47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z00C!sc15Peano2ltK!s{@2!sEA1!ta25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!ty?1!s`>t!s`@2!sD=8positive!sKI3C!uO78eq_ind_r!um82eq!w,/5Lists7ListDef3nth!uN<6to_nat!xN<4list00C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3GzW2S13cks8CkTables?crc_braid_tab!wl/!t^81!t^z4CkXt9!tV+C4!vT&9micromega;ZifyClasses;rew_iff_rev!w#=of_nat!sF<3max!t6B5mkrel!y,9!tM%fl!siEappK!yR;1!se68ZifyInst@!u8%_!y@%_eq!t:B7!v5&!ui34Znat5Nat2Z6inj_lt!sH>9is_nonneg!vX<8max_spec!{y9or00!y]B2I!u@5:ZM!uK,!t?$!yu$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!s{K4!sO67EnvRing3Pol01!#5I?3!se66VarMap1t!sDB2!sD@1I!sD?!wP75Tauto8GFormula08I!uzC7!sQ'0C!su;5eKind!#5q<uni!t\?4kind!wT8!t|36!sJF5!sJF3!sJF4K!v8L1!y6>5PExpr!{PF3Op2!y_/!vc81!smI3!t_E!t8=6option02!x^<8B!up&!sH6!|{-CZ!sT$Checker_sou!y;?bool!#47>!sF$1!t@A=!t@0!sR6!|'&4find!#8v+7!#77%9MorphismsNtrans_sym_co_inv_impl_m!sF&!sa5?Relation!s6'Equivalence_PER!sXE>eq_e!s[,!tl@Reflexive_partial_app!tl>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vKE<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%ic!#@G<eqb!#A+<eqb_eq!#C,y:CkMultmodp?forallb_seq_nth!|'+!#G&$4List7!sJ&!#GG;seq!u]=add!#@6=8inj_succ!#4ID3!#5;H5!#@]2!#ME%e!#M_33Nat!tm$!s~5!#Bn-9and!|S%!#BpCe!sqB6mkapp2!sn+5!sm$8!tp$Na!t_,!t6=7inj_!sIA2id!#K5~bles4bta!z{=3pow!#K#~<lxor_bound32!tT<4lxor!tU~t5byteZ!t0~t3xtn!t-~t6wordLE!wr~t<!t1%_bytes!#NA76!#TH$!tS~t<!#QH$round4!yG<:!ym$assoc!t[~t@!t[/_xtn!v485proj!#TU~t;!z}$_range!t6z9CkMathCrc>btab!#WG+!#ZfF!#\:<>pow_po!#R?&!#Qu74True!#]`=:pow!#S#&!usy7CkModel6!ul$1!w%~!w%%4xtnl!uf<9bits_inj'!z,2!#Gq,xor!#7{<7testbit!#;$'6btauto7ReflectPreduce_poly_of_f!#J%$!#IU$_altK!s_:7!sP&07!sHD!#R6+!sH'Algebra4poly!#PY,!sE81!#JcA2C!se:6!uQ%!sE;8!ui$!#?--!u62?!v22!wk=lxor_spec!yD~!yD%8xtnl_!#;h|!t8,5comb5!#4x~7xtn!wF$!uA~!uA$7!vS$at!uC~!uC%!w^~!w^+8combine5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).





Definition bytes (bs : list Z) : Prop := Forall (fun b => 0 <= b < 256) bs.

Lemma bytes_firstn : forall n bs, bytes bs -> bytes (firstn n bs).
Proof.
  unfold bytes. intros n bs H. revert n. induction H; intros [|n]; cbn; try constructor; auto.
Qed.

Lemma bytes_skipn : forall n bs, bytes bs -> bytes (skipn n bs).
Proof.
  unfold bytes. intros n bs H. revert n. induction H; intros [|n]; cbn; try constructor; auto.
Qed.



Lemma bytes_In : forall bs, bytes bs -> forall b, In b bs -> 0 <= b < 256.
Proof. intros bs H. apply Forall_forall. exact H. Qed.

Lemma firstn_add_skipn : forall {A} (a b : nat) (l : list A),
  firstn a l ++ firstn b (skipn a l) = firstn (a + b) l.
Proof.
  intros A a. induction a as [|a IH]; intros b l; [reflexivity|].
  destruct l as [|x l]; cbn; [now rewrite firstn_nil | now rewrite IH].
Qed.

Lemma skipn_skipn' : forall {A} (a b : nat) (l : list A), skipn a (skipn b l) = skipn (b + a) l.
Proof. intros. rewrite skipn_skipn. f_equal. lia. Qed.






Lemma ctab_xtn : forall i, 0 <= i < 256 -> ctab i = xtn 8 i.
Proof.
  intros i Hi. unfold ctab.
  replace i with (Z.of_nat (Z.to_nat i)) at 2 by lia.
  apply Z.eqb_eq.
  apply (forallb_seq_nth (fun j => nth j crc_table 0 =? xtn 8 (Z.of_nat j)) 0 256 (Z.to_nat i)); [|lia].
  vm_compute. reflexivity.
Qed.



Lemma btab_braid_tab : forall (k : nat) i, (k < 4)%nat -> 0 <= i < 256 ->
  btab (Z.of_nat k) i = braid_tab k i.
Proof.
  ltac2:(KReplay.run1z (kr_t_CkMathCrc ()) [] "#$$kp%1p%2p'2g0000S10g000OS11g000mS12f1g001ES13Q!s%'g001dS14O1O1S15O1S16O1S17O2g002CS18g002^S19g003:S1:f1O2S1;g003XS1<!s{$44S1=g004RS1>Q!s%7g0057S1?!t7%@O1!s$/S1AO2!t@$5\Q10f3Q!u3$6:S1BQ!u6$6TS1C!s1%70S1Df3O1Q1Cg007PS1EQ11O1f0g0080S1Fg009`S1G!s=$O4Q1:O4g00:@S1Hf4f3O2O3i201npB0120g00;fS1IQ!t<'<QS1JQ1Df2!tl%Kf2O3S1L!sG+=1S1MQ1:f2O2S1Nf2O3g00=NS1OQ11!s%$B!tK$Q11f0i211x!t9$!s>/!sp%>3!s9%f1f0O3S1PO1i221y!sU$2!s['KQ1Ng00>QS1QQ10!t2'1Q1J!s%$1f0!sQ'!s1-0g00?6S1R!sP%f0O1O!sy+!uS$Q1NQ1Q!sE$!s{+D!sj0J!s:$!ub$0!sc'S1Sg00?PS1Tf2f2Q!t/$!v%%UO<O<!s;%UO<g00@=S1VQ12f3Q17O2Q1<Q1J!x+%=Q1@O1S1WO2S1XQ1O!tS'2!tE$!sd$dS1Yf3!sY+!u@'3O1O2Q17Q1W!s;'!sl$ZO<f!x_$Xg00AFS1[f4O1Q19Q1:Q1Jf4O1!y}$AkS1\Q1:f4!s5$BMS1]Q18!tl$!s;$!w[%!uo&4O2S1^f4O3O2!sL$9f!yj$!sL+^Q1:O3O2O2!sX&5O2!s?$8!tI%f6!up$f6Q1A!s\'f1f7O3f4!sH&8O2S1_Q1<f9!sK$p-0!y:+BgS1`g00CGS1ag00D3S1bg00D_S1c!sI%EHS1d!sW$5O2S1eQ!s?$Q!s:&3Q!~@$2!s6'!uG$fO3!zt$F1S1gO2S1hQ1`Q1aQ1b!sd1!u3$!t6&F]!s-%GF!s-&gQ!~2$2Q1eO3Q1fO3S1iO3Q!sy%j!sy-i!s:&kQ1GQ1aO1O3O3O3Q1E!s4$g00HES1l!s~%HcS1m!yl&f1g00IAS1n!~-&S1og00I_S1p!s8$g00J=S1qg00JaS1r!s;'KLS1sg00KkS1tQ1tg00LKS1ug00LkS1vQ!sQ&Q1sQ!sG$Q!sB$MOS1w!sB:N3S1x!sB7f4O6S1yg00NWS1z!se:O;S1{!uX%OfS1|!v~$?O2S1}g00PIS1~Q!s<&>!vw&S20O4g00Q0S21O7S22O7Q!tn9Q!tF9Q!tA$Q20g00QPS23g00R7S24!t6$:O2S25O4Q21O7!shA1}Q1~Q!sS+S26O7O7g00RZS27Q1tO1Q1q!thV5Q23Q20!s~+8Q!su'22O8O8g00S<!sg,uO2S29g00S^f0f2Q1Rg00TPS2:g00U0S2;O2S2<Q1BQ!s9%Pf0f2O2Q2;O3dg00V<!uq%f1O3O4S2=i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#5s$7i284__p!sB%8!}}+Q1]Q18f!~['0f1O3S2>!#3W'1!#3W,f0Q1:O3S2?!#3Y$9!#9`&2@!sG&2f3O3pB1000!s++126!s+$7!s+$8f0!#4|%;O2f;f5f6f2O5i297__arith!uA$9i2:2H!t{%:i2;1H!s1$;f1f0O2n20010!s#$12!s/&i2<2z0!sc$<i2=2H!s2%=i2>4cstr!s4$>i2?3Hk!sA%?O4Q!#<&&Q!#<F$3O1O1f!#4-$V[!s>$B!}l'WV!s61XH!~U%3Q1C!s@$D!#7z$CQ!#>6&5Q1FQ!#>+0S2AQ1Hf5!#7r$Hf5!tG&!#@w$2BO2S2Cg00Y9!#;@'i2@1i!vZ$!w+%0!tL$Z4S2D!x1'!#=R&!s-%O4S2EQ1Hg00Z[!sm+!sh%!w\%S2FQ2D!sA2!t''Q2EO4S2Gg00[HQ2FQ!s1$\>S2H!sX32EQ2H!tS1g00]5!tU&O4O3Q1HO4f5g00]dQ10f5O2f4Q2Bg00^P!s^1_;!u=%2Bf4f0O6O;O7i2A5lemma!xm$Af!zt+8!|T+_jS2I!y-%!|W$!zI+1!zI'S2JQ1P!sW%Q2I!sA$!sR%S2K!sI%Q2K!s^&3f2!s^'g00`G!t$%f1!z200!z2'B1m!th$B!#C8$!tl&2J!v?$B!s+$0f0Q2AQ!xE$`gQ10Q2I!yI%f0!yD/6!yD5Q1Hf6!#AX'O2i2C1j!t8$CQ14Q!#GV,!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%57!#Na0!s$~!s$~!s$~!s$~!s$~!s$FS2L!#<R'0Q12f0!#Nx%!#8V%bYS2M!sA$!#6`:2!#6`82!#6`,!#6[$g00c5Q14Q2LO2S2NO3Q2;O3i2D2HkpB112Df5Q12Q14!tR%!#C[&Q!tPA!sV$!tQ6!s>$!tR2Q!tE+d!s7$!#=E$0!tD$3f0O1!ut-!tED3!#S[$!tI8!sB&!tM<!uf&!tH&Q14!tI'!ukL!s['!tM9!sC&!uuO!ux&O1S2O!u}P!ud&O1S2P!t^92P!v%K5!u|R5!uw:5!urR2OO1S2Q!unQ2PO1S2R!uj:R!ujK6!ujR!#@b8!s>$!ujH!ug%Q!{S+V!xn+!x;&!~x&SO1S2TO1S2U!#Zm&g00cQS2VQ!s%+1Jf!tc$=!#Uq'!s0AWO2S2W!#[F4Q1YQ2UQ11Q2Vf0!sX,!u-$1S2XQ!s%+!tA%O1S2YO1S2ZO1S2[O1Q!#^l%!#FL'3!#^o%2Xg00cnS2\Q2TQ2[!sO>Q2\Q2SQ2Z!sJB!vC%Q2Y!sNAf1!v>+!#]c&1!wf$<!s$%!#]k&ZO<f0O4Q2WQ1[!#3@$!#][&2!vU%!#\J&?!wM$f?!#\J'!}WJ!xH&5!#8F+]!zu:]!y\>f=!tU&!tK$<fB!#]T/!#[/$!#[%&Q1l!s<$mQ11f1O2f1Q!#Zr'Q!#Zj%!#V?:!#Uj,!#VaUg00dRS2^!yc$!s+50Q!#X[%!yy'S2_O3Q!s'1g00e5S2`!sR'WO2!#Y+&!th+!#[a83O6O8O8Q29Q2=!#Va$!#VU$!#VL$!vq$6!s+$!#V-'9!#eG%Q1<!|g,2Vf!|eQf!#Uz:8f0!y@U9!y@,a!y@:a!y@>Q1Jf8O1f5f6O!up%9!sI$=!s+$!#Vp21!#Vp+!#VP$!#VI$!#4b$i2E1k!s1$Ef0O1n011!s^$2011112!#i3$0!sAn!#hL$IQ18g00e\S2bQ14!#VN&2S2cQ12!s5&g00f6!#@b+dO2S2e!}f-Q1^O2S2fQ1<Q1^Q2V!s:$AO2S2gO2S2hO2g00fMQ2cQ2eQ2fQ2h!#5r+2bQ1JQ19g00g!t4$1:!#3O&:O2S2i!#CA'^!#lGDSQ1Tf4f4!#l/%4O2O<S2jO<!#728!t$,2jQ2dQ2gg00gX!#5C&!t6+1g00h>!#5K%1JQ2Vg00h^!t|&2iQ2LQ1A!u,'AO2OBO<O6!#9l$f5!#m>-5O!#lH%2k!tb8f5!sL+!#6L&5O!#m1,ZO<f3O4Q2kQ1[f6O!#6D,6!sN%\!#ke'!#lo,!s6$!#lo,6O2S2lf6!#lo,6!#`>,Q2lQ!#lo1!u9$!#Y5$_Q1<f8!#7D%8Q1;Q1<f1Q2gO2O2f6!~J&!ss$<f;!#lk0!#j]&k!s/'!#jo'h!#jd8Q1o!#6HB!#in8!#gyX5Q2`!#f7+Q!#hj?yQ!#gV$!#7n^Q20Q!#7$+!|C$m!#7'3!u?Z3Q1}!#i}J2`!#91&5Q2mO3!s^&O7!#86I7!#8<01!z<01O2Q!#g@%f2Q!#g'&<f2!yZ+2@!s6%!yZ%!#g-D9f=!zm$f=f5f6f1O5!#6~,:!#6~70!#6~1<!#fd$!#72-O4O6O!uX%;O2!s-%Q1DQ!#wF%1g00iA!s1$6!|6%g00i_!sE&f!uK$Hf3f2O2O3ei2F2Hi!tY$F!#83$!s+$@!#84$o").
Qed.


Lemma ctab_range : forall i, 0 <= ctab i < 2 ^ 32.
Proof.
  intros i. unfold ctab.
  pose proof (forallb_nth (fun v => (0 <=? v) && (v <? 2 ^ 32)) crc_table 0 (Z.to_nat i)
                ltac:(vm_compute; reflexivity) eq_refl) as H.
  cbn beta in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma btab_range : forall k i, 0 <= btab k i < 2 ^ 32.
Proof.
  intros k i. unfold btab.
  set (P := fun v => (0 <=? v) && (v <? 2 ^ 32)).
  assert (HP : forall v, P v = true -> 0 <= v < 2 ^ 32).
  { intros v Hv. unfold P in Hv. apply andb_prop in Hv as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. }
  apply HP.
  assert (Hrow : forall r, In r crc_braid_table -> forallb P r = true).
  { intros r Hr. cbn in Hr.
    destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity. }
  destruct (nth_in_or_default (Z.to_nat k) crc_braid_table []) as [Hin|Hdef].
  - apply forallb_nth; [apply Hrow; exact Hin | reflexivity].
  - rewrite Hdef. destruct (Z.to_nat i); reflexivity.
Qed.





Lemma land_255 : forall x, Z.land x 255 = x mod 256.
Proof. intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land_M32 : forall x, Z.land x M32 = x mod 2 ^ 32.
Proof. intros x. change M32 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land_M32_small : forall x, 0 <= x < 2 ^ 32 -> Z.land x M32 = x.
Proof. intros x Hx. rewrite land_M32. apply Z.mod_small. exact Hx. Qed.

Lemma xtn8_shiftl8 : forall y, 0 <= y -> xtn 8 (Z.shiftl y 8) = y.
Proof. intros y Hy. change (Z.shiftl y 8) with (Z.shiftl y (Z.of_nat 8)). apply xtn_shiftl_exact. exact Hy. Qed.

Lemma split8 : forall x, 0 <= x -> x = Z.lxor (Z.shiftl (Z.shiftr x 8) 8) (x mod 256).
Proof.
  intros x Hx. rewrite Z.lxor_comm.
  assert (Hs : Z.shiftr x 8 = x / 256) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite (lxor_shiftl_add (x mod 256) (Z.shiftr x 8) 8); rewrite ?Hs; change (2 ^ 8) with 256; lia.
Qed.


Lemma xtn8_split : forall x, 0 <= x -> xtn 8 x = Z.lxor (Z.shiftr x 8) (xtn 8 (x mod 256)).
Proof.
  intros x Hx. rewrite (split8 x Hx) at 1. rewrite xtn_xor, xtn8_shiftl8; [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. lia.
Qed.

Lemma crc_word1_xtn : forall x, 0 <= x -> crc_word1 x = xtn 8 x.
Proof.
  intros x Hx. unfold crc_word1. rewrite land_255, (xtn8_split x Hx).
  rewrite ctab_xtn by lia. reflexivity.
Qed.

Lemma crc_word_xtn : forall x, 0 <= x -> crc_word x = xtn 32 x.
Proof.
  intros x Hx. unfold crc_word.
  rewrite (crc_word1_xtn x Hx).
  rewrite (crc_word1_xtn (xtn 8 x)) by (apply xtn_nonneg; exact Hx).
  rewrite (crc_word1_xtn (xtn 8 (xtn 8 x))) by (apply xtn_nonneg, xtn_nonneg; exact Hx).
  rewrite (crc_word1_xtn (xtn 8 (xtn 8 (xtn 8 x)))) by (apply xtn_nonneg, xtn_nonneg, xtn_nonneg; exact Hx).
  rewrite <- !xtn_add. reflexivity.
Qed.


Lemma crc_byte_step : forall c b, 0 <= c -> 0 <= b < 256 -> crc_byte c b = crc_step c b.
Proof.
  intros c b Hc Hb. unfold crc_byte, crc_step.
  assert (Hx : 0 <= Z.lxor c b) by (apply Z.lxor_nonneg; lia).
  rewrite (xtn8_split _ Hx).
  rewrite shiftr_lxor.
  replace (Z.shiftr b 8) with 0
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 8) with 256; symmetry; apply Z.div_small; lia).
  rewrite Z.lxor_0_r. rewrite land_255, (Z.lxor_comm b c).
  rewrite ctab_xtn by lia. reflexivity.
Qed.

Lemma crc_bytes_fold : forall bs c, bytes bs -> 0 <= c < 2 ^ 32 -> crc_bytes c bs = crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c Hbs Hc; [reflexivity|].
  inversion Hbs as [|b' bs' Hb Hbs']; subst.
  rewrite crc_bytes_cons, crc_fold_cons. rewrite crc_byte_step by lia.
  apply IH; [exact Hbs'|]. unfold crc_step. apply xtn_range. apply lxor_bound32; lia.
Qed.


Lemma braid1_lane : forall c w, 0 <= c < 2 ^ 32 -> 0 <= w < 2 ^ 32 ->
  braid1 c w = xtn 160 (Z.lxor c w).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkMathCrc ()) [] "##a8p%1p%2p'2g000OS10Q10g002CS11g002^S12g003:S13f1O!s2$XS14f1g00kDg0044S15g004RS16g0057S17O1O1S18Q15Q16!s%1!sB&9O1!s/%:O1S1;O2S1<O2O2S1=Q1=g00kaf3f2f1f0O4Q11Q12Q13g00mJS1>f3f!sR$?O2Q14Q1?!t87!s%e:!ts'@!s/%!s$OS1AO2O2Q1>f4f3O2!vw%5\S1B!s1%:@S1Cg001dS1Dg00mhS1Ef0Q1DO2S1FO2S1G!sP%6:S1HQ10Q1>!s%%f0g00i_S1Ig00<QS1Jg001ES1KQ1D!tK%LQ1Ef1Q!s8'2S1M!t]%IQ1J!s=$!sR,NO1S1O!sW&NO2S1PO2S1Q!sU0!sK$RO1S1S!sP&RO2S1TO2S1U!y/$oJS1V!t%'!s%~!s%~!s%~!s%~!s%~!s%,!xi$WO1!s$~!s$~!s$~!s$HS1Xf!}<$YO3i201zpB0120Q!~k$Q1C!w%$DO1Q!~a%!}l,ZO2S1[!sK$!~a0!sZ$D!}@&DO2S1\O2S1]f0O2Q!}q%UO2Q1YO3!t94N!t4&!~I$^O2S1_!t/7]!tf0MO2S1`O2S1a!t2%!t,<R!t,&!~~$bO2S1c!t,4a!tW'PO2S1dO2S1e!s}%!sx-HQ10g010jS1fQ1FQ1ZQ1^Q1bO4S1gf0O3g00V!v:,O1g00WV!s61X!s0%O3!tE$e!to'TO2S1hO2S1iQ1YQ1VQ1XQ1fQ1\Q1MQ1PQ1TO4S1jO2g00Y9g0000S1k!t&$0i211cpB1121!t8$k!t8$Z4S1l!sG%!tN'!s-'O4S1mQ1Vg00Z[Q!sm'!sh%pB1!t&$nQ1l!sA2!t''Q1mO4S1og00[HQ1nQ!s1$\>S1p!sX4mQ1p!tS1g00]5!tU&O4O3Q1VO4Q1Xg00]d!sf$XO2f1Q1jg00^P!s`1_;!u?&jf1f0O6O;O7i225lemma!wn$2g012Mf0!#>\$146!w{%4R!wx3q!xs-if0!yO3!y-%GQ1[O2S1r!s4$_Q1cO2S1sO2S1t!sf+f0!z^'>Q1`!s+$dQ1hO2!s$$!s~&S1u!t%-G!s+$[Q1s!#?K$vQ1ug00?6S1w!sJ$vO2Q1tg016;S1x!tW%Q1sO3O6!tj'rQ1_O2!ta&yQ1x!s9%Q1c!sL%!uQ%yQ1qO3e!yi'g!v4$6_!v+/g018LS1z!#@b$Q1F!#@T%FQ15Q1@O1S1{!s]$8gS1|!#>Q'}O3Q!s[,Z!s[&ZQ1{O2Q!sN%!#3>+~!sS0^!sS&^!sS/NO2S20!sN0b!sN&b!sN/RO2S21O3O8O6!#>Q%S!sQ$g01:OS22!|`$bQ!vh&>f5f4O2S23O2!wv+23O3S24eS25Q24g00;fS26g000mS27!sg$W!tJ&5g01<?!#DW&2!#Ds$9O1S29O2S2:g00=NS2;!{a&27Q1JQ14g00@dS2<Q1RQ28!t[&28O2Q1WQ29!s7'!sj$=O<g01<dQ18Q1;O2S2>!tI$3Q1!sW$!v'%;!t_&3Q1<O2!}^%!}d&2?!sK'8O2S2@g01=LS2Ag01=h!s|%f1!zH$000i232H!|;%3S2BQ2@Q2A!sf'!t$/!sF$C!#Fk'f3O2S2DQ14f3Q1AO2S2EQ2:f4!sE&5O2S2FQ14f6!sE&G!sb,!uL$HQ14f;!t3$S2IQ2:f9!sE&=O2S2JQ14f>!sE&K!sb,@O2S2LQ14f@!sC&MQ2:f>!sE&BO2S2NQ14fC!sE&Og009`S2Pg00CGS2QO1g007PS2RQ!s3&IAS2S!#3\&I_S2T!s3'NWS2Ug00JaS2V!s;'KLS2Wg00KkS2XQ2Xg00LKS2Yg00O;S2Z!#G?$R7S2[!xV'g00e5S2\Q!s9&!xX$]O4g00Q0S2^O7g00S<Q!t3&Q2YO2S2_g00S^f0f2Q1wg00TPS2`g00U0S2a!{#%!s6%Pf0f2O2Q2aO3dg00V<!{T$3f1O3O4S2bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q2:f0i277__arith!s<$7i282H4!yB$8i292H!#4|$9f1f0O2n20010!s#$12!s/&i2:2H2!sL$:i2;2H1!s2$;!sX?<2H0!sL$<i2=1H!s1$=!sW+1!sW5>6__sat0!ts$>i2?!s6%1!s6$?O4i2@5heq_x!s7$@Q21O4O6Q1IQ1O!#4+$22Q1NQ1^Q!~_$Q26!}o$N!~U,8!wx&cQ!~94Q2<!sQ$!~4'1!~4,2=O<Q2>Q2?Q2BQ!|K%2DQ2EQ2cf4Q2FQ!{{%2HQ2IQ2cf9Q2JQ!{S%2LQ2MQ2cf>Q2NQ2OQ2P!zl$Q!zt&Q!zo&Q!zj&Q2U!yS,WQ!zV$Q2YQ!zL$!z4&!ti$2\Q2]O4Q2^O7Q2_Q2b!y&%!xv%!xm'cf!vm%7!x\%!xVC!xP%!xJC!xD%!x?C!x5%!x''!wz'0!wz+L!#9U$22!#D,+Z!x#1!s='!#7['Q17O1!x1&d!x1:!s['!sS&!x;&!s4%!x@Gd!x@6d!x@6d!x@p!tn+!xEId!xE~!xEW1~!xE+J!wF&F!xJ&DQ1F!xE1D!x@,3!x;&e!x;:DQ13!x1'3!x+Ge!x+6e!x+6e!x+p3!x#Le!x#~!x#X}O4O6i2A1!#6T$Ai2B2H!s2%B!#M3'>L!#^J$!#EF&?O2O3ei2C2Hw!tE$Ci2D2Hc!s2$Di2E1!s=%E!s+$1o").
Qed.


Lemma wle_wordLE : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  wle b0 b1 b2 b3 = wordLE b0 b1 b2 b3.
Proof.
  intros. unfold wle. rewrite wordLE_sum by assumption.
  change (2 ^ 8) with 256. change (2 ^ 16) with 65536. change (2 ^ 24) with 16777216. lia.
Qed.

Lemma wle_range : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= wle b0 b1 b2 b3 < 2 ^ 32.
Proof.
  intros. unfold wle.
  change (2 ^ 8) with 256. change (2 ^ 16) with 65536. change (2 ^ 24) with 16777216. lia.
Qed.






Lemma xtnl_locked : { f : nat -> Z -> Z | f = xtn }. Proof. exists xtn. reflexivity. Qed.
Definition xtnl : nat -> Z -> Z := proj1_sig xtnl_locked.
Lemma xtnl_eq : xtnl = xtn. Proof. exact (proj2_sig xtnl_locked). Qed.
Lemma xtnl_at : forall n c, xtnl n c = xtn n c. Proof. intros. rewrite xtnl_eq. reflexivity. Qed.
Lemma xtnl_xor : forall n a b, xtnl n (Z.lxor a b) = Z.lxor (xtnl n a) (xtnl n b).
Proof. intros. rewrite !xtnl_at. apply xtn_xor. Qed.
Lemma xtnl_0 : forall n, xtnl n 0 = 0.
Proof. intros. rewrite xtnl_at. apply xtn_0. Qed.
Lemma xtnl_range : forall n c, 0 <= c < 2 ^ 32 -> 0 <= xtnl n c < 2 ^ 32.
Proof. intros. rewrite xtnl_at. apply (xtn_range n c). assumption. Qed.


Definition comb5 (x0 x1 x2 x3 x4 : Z) : Z :=
  Z.lxor (xtnl 160 x0) (Z.lxor (xtnl 128 x1) (Z.lxor (xtnl 96 x2) (Z.lxor (xtnl 64 x3) (xtnl 32 x4)))).

Lemma comb5_xor : forall a0 a1 a2 a3 a4 b0 b1 b2 b3 b4,
  comb5 (Z.lxor a0 b0) (Z.lxor a1 b1) (Z.lxor a2 b2) (Z.lxor a3 b3) (Z.lxor a4 b4)
  = Z.lxor (comb5 a0 a1 a2 a3 a4) (comb5 b0 b1 b2 b3 b4).
Proof. ltac2:(KReplay.run1z (kr_t_CkMathCrc ()) [] "##dSp%1p%2p%3p'2g000OS10Q!s%=g005\S11!s1%mJS12g01@2S13g001ES14Q!s%~!s%~!s%~!s%~!s%~!s%8g001dO1!s$aS15!sKE!s$AS16!sKE!s$AS17!sKE!s$AS18!sKE!s$AS19f9O2S1:Q13Q19f4O2S1;O2S1<!|s%6:S1=!}4$2f0Q12!sN$8Q12f!sS&>O2!s='7Q12f8f3O2S1?!s=,6Q12f7f2O2S1@O!s:%5Q12f6f1O2S1AO2S1BO2S1CO2S1DO2!sb&!sQ%9f:O2S1E!tK+!u$%F!tD+f8O2S1G!t=+f7O2S1H!t6%f6O2!s$'!sx,5O2S1I!sx,!u@$J!sx,!u9$K!sx,!u2$L!sx&1!sx,O2S1MO3i201zpB0120Q11!vL%!t$&!tj$N!s3&!s}$OO2S1P!sK$!vw&!s%$EQ1IO2S1Q!w0&!u}&MO3!t#77!u[%R!s3&!tW$SO2S1T!t#1Q!t,'FQ1JO2S1U!t,&C!v1'!t/:6f6O2S1V!s3&!wo$WO2S1X!t/7U!t5'GQ1KO2S1Y!t5&B!wB,!t7:5!wS%Z!s3&0O2S1[O2S1\!t7=Y!t='HQ1LO2f0!t46g01AX!sK$<!s+$P!s+$T!s+$XQ1\!x/,]!st':!s+$N!s+$R!s+$VQ1ZO!yT/;!s+$O!s+$S!s+$WQ1[O!x}-^!|F%2^g003:f0O2Q11g00TPS1_g01B;S1`g01BYS1a!sh$!zP$!}&$b!s3&!wA$cO2S1d!w@%eQ!sR&!ym'!{y$f!s3&!v_$gO2S1h!sK-7!|6%i!s3&!{I$jO2S1k!sK-6!z_%l!s3&!z_$mO2S1n!sH'5!z$%o!s3&!uZ$pO2S1qO2S1rO2S1sO2S1t!tx%uO2Q1_!w~$_f0!u,19f<O2S1v!u=,!ul$w!u$,!uM$x!tk,!u8$y!tI&!tx$z!wU0!s{$!tn${!s{,!v\$|!s{,!v=$}!s{,!v$$~!s{&3O2S2!yV+S21O2!uZ$22O3i211b!yd$1!zr$_Q1`!uH$b!ub$23!s3$c!s3%4!uo-Q1`!ur0wQ1|!#5&+xQ1}!s4,yQ1~!s4&zQ20O2S25O2S26O2S27!t\%O2Q22!{?&!tY2h!tL%8!s3$s!s3%9!tY1!sQ'v!uO%:!s3${!s3%;O2S2<!zd$!t0;f!s{%=!s3$g!s3%>!t022<!ui+27f!wh'!sx;k!sk%?!s3$r!s3%@!sx7!sW'w!t{%A!s3$|!s3%BO2S2C!~Y%!t8<i!t'%D!s3$j!s3%E!t882C!u8,6!u8'!t$>n!ss%F!s3$q!s3%G!t$=!s]'x!u3%H!s3$}!s3%IO2S2J!#4s&!t@<l!t3%K!s3$m!s3%L!t@>2J!uH,5!uH,!t0>o!s{%M!s3$p!s3%N!t0C!sc'y!uC%O!s3$~!t>%S2P!#7B,!tE;2Q1b!s+$f!s+$i!s+$lQ1oO2S2QO2S2RO2S2SO2S2T!td%U!s_'c!s+$g!s+$j!s+$mQ1pO2S2VO2S2WO2S2XO2S2Y!s_%Z!uED2P!tf'z!uH%[!v`$0!v`/O2S2\f0!uE5!~q%2S!t;%]!t;/2\!wU,1!t$%^O!v06!|w%2R!si%_!si4!sJ$!#9N$!sg:!{T$2Q!sg%`!sg:!s+$A!|M'!so9KQ2M!se@!s+$H!zx,!sm94!t^$X!t^%a!swF!s+$OQ2!#<F'S2b!t3$!t&5>!t&$W!t&%c!t&52b!s+$;!tr&!sg5E!sg$V!sg%d!sg=!s+$B!{4+!so5LQ!|:1!se7!s+$I!{y,!sm,_!s%>g01C:g00BgS2e!#<E$!s-%1!s-&2!s-&3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9g009`Q1_O1O3!s$5g01D3S2fQ2fg01DUS2gg004RS2hg01<?S2iQ2hg0057S2jO1O1S2k!s,%lQ2gQ!sE$!s%$!sC&m!s,%nO2Q!s|$!sK$hQ!s>'o!s['i!sX&O1S2p!sS3!sC/q!s;$kO1S2r!sN0mO1S2s!sv'!tM&t!sI&g!tb/u!s6$jO!#IK,S2v!sq'l!s+$o!s+$q!s+$sQ2u!sO'!s7$n!s+$p!s+$r!s+$t!sy7wg00?6g01E7S2xg01EVS2yg01F5S2zO1O2Q1=Q!s@$FUg01G4g01GUS2{Q2vO1Q2{Q2w!sy$1Q2yQ!sY$3dO4i223b1!y^%2Q1a!#@e%;O2f:O2O1i233b12!sF$3!sF,?O2f9!sF%43b11!sF$4!sF'6f:O2f8!sF%53b10!sF$5!sF,>O2f7!sF%62b9!sE$6!sE$if6!s>%72b8!s>$7!s]'7f=O2f5!sE%82b7!sE$!#@I$Nf4!s>%92b6!s>$9!s]'8f<O2f3!sE%:2b5!sE$:Q2;O!u-%1Q23O1Q2dg01H=S2|!#8T$f1O3O6Q2cQ2|Q1j!~D%!s8$a!s8$g!#3?$!s8$Z!s8$c!#4U$!s8$`!s8$l!#;\$!s8$_!s8$i!#6Y$!s8$]!s8$f!#7T$!s8$U!s8$b!#8Q$3O!v1%2Q2TQ2YO2f1O2Q2|!s5%!sY'G!sY$o!u#-F!tI'm!s8'@!s8$n!#?P$!s8$?!t[&1j!s8'9!s8$k!#B0$!s8$8!tm&1g!t['u!s8$h!#DX$!s8$e!u#&1c!u#01dQ1t!u#,!s5$!sG%i2;2Hn!w>$;i2<1!s1%<O3Q1!#Nj$]Q1^O3e!z#%Q12f!#O;$2}O2g01H`S2~Q15!s<$!t>$!#Ux$AO2Q2~Q16f6!tW'!#VP$@!s?&7f7f2!s?+8Q1?!s?&8f8f3!s?+9Q1>!s?&9f9f4!s?%=Q10g01JJS30Q1>Q1?Q1@Q1AQ2}O5Q12Q30f9f8f7f6f5O5Q30f4f3f2f1f0O5O2O3ei2=2b4!uc$=i2>2b!}&%>i2?2b!|n%?i2@2b!zR%@i2A2b!|F%Ai2B2a!sb%Bi2C2a!sb%Ci2D2a!sb%Di2E2a!sb%Ei2F2a!sb%Fo").
Qed.

Lemma comb5_shift : forall x0 x1 x2 x3 x4,
  comb5 (xtnl 160 x0) (xtnl 160 x1) (xtnl 160 x2) (xtnl 160 x3) (xtnl 160 x4)
  = xtnl 160 (comb5 x0 x1 x2 x3 x4).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkMathCrc ()) [] "##e8p%1p%2p'2g000OS10Q!s%-g005\S11!s1%mJS12g01@2S13g001ES14Q!s%~!s%~!s%~!s%~!s%~!s%8g001dO1!s$aS15!sKE!s$AS16!sKE!s$AS17!sKE!s$AS18!sKE!s$AS19Q13Q19f4O2S1:O2S1;!s8%Q12!s/$8f3O2S1<!s6'7f2O2S1=!s6'6f1O2S1>!s3$5f0O2S1?O2S1@O2S1AO2S1BO2S1CO2!}m%6:S1D!~-$2!t8'!tP$5O!t#$E!tG+Q1:O2!tE+!sL&!t[$F!s>,6!s>&!sb$GO!s;%5!s;&!th$HO2S1IO2S1JO2S1KO2S1LO2S1Mf0O3i201zpB0120Q11!te1<O2S1N!s4'!uA$O!u<$Q!u7&M!sS$Ef0O2O3!sk:=O2S1P!s4'!v3$Q!sk7!v,18f4!v,%R!t'$!t,=>O2S1S!s4'!w?$T!t,<R!t317f3!t3%U!t3&!t52g00oJS1V!sV$:!s|02f0Q1L!wM$f0!t&-U!t016f!s}$!s8-5f1!tB%WO2S1XO2S1YO2S1Z!uZ5V!zV+[!tH/!s?&!z#$\!tS'Q1\Q!sj:8Q!yF%!sh3!sn&!z5&]!u@&K!t~%2Q1]!sw$S1^!tf8!zF$_!s|1]!t&'8f0O2!sr+!sg77Q!zk%!se9Q1[O2S1`!tb&J!wc%!sp9!{a&a!sr7`!sx'7!t_%!so@6Q1H!ta9!sm,Q1_O2S1b!tg&I!yL&!ti<!}7$c!sz=b!t$'6!to%!swB!~6'!xj$d!t{?!t#,Q1aO2S1e!{I+!t&7\!spCe!tN%!tH%f!umBQ1<!tjE!sx&Q1cO2S1gO2S1hO2S1iO2S1jO2S1k!s`+f0Q1YO2!{E9!zI%l!t>-!s_,!uP$!s`;!#4K$!s^:!|0+!#48'm!tW&XO2!sw:!#8i%n!sy:m!t_'!sh=!#5#$!sf@!tg+!#4l'o!tg&W!w]'!{C7!zI%p!t%@o!to'!sp?!#6d$!snF!tw+!#5[%S1q!zB,!t#3f!swFqQ1\!sf3g0146S1r!tl%g00f6S1s!tH$9O2S1t!#6?$u!t,-!vJ$jO!#7a,!t32!u/+!#7R'vO2S1wO2S1xO2S1y!u6/!tI&Q!tD&8O2S1z!zR%{!tD/!sJ$tf5O2S1|!tJ&iO!#6k&|Q1yO2S1}!t#<7O2S1~!yx$20!t#1|!t,'z!ud$21!t,&h!vJ%Q!s|>6O2S22!y3$23!s|6!sr$!sV$~!uJ$24!t&&g!wP'!t+?5O2S2!#3;$26!t+<!sz$Q1VQ22!uU%7!#4Z-!t+:8!xO%2!~]%29!t+B27!t/$!x@&!s$%S2:!sS+f0Q1x!yo/!t<17!t<&;!to%<!t<,!sj-!t0$8!wI%=!sz&wO2!s|=6!s|&>!wF%?!s|9!sr$!t&$;!ub%@!t&&vO2!t+?5!t+$!wC%A!t%?!sw$!t/$>f2!sX%!s~1g00?6!vy'V!#K~U!s%~!s%~!s%~!s%~!s%f9!#MOD!s$AS2B!sKE!s$AS2C!sKE!s$AS2D!sKE!s$AS2E!sKE!s$Af4!#81%VQ2Ef3!s3,Df2!s3,Cf1O!s0%B!}6-!sG$!#5''u!s+${!}i$!s8$23Q26!sO,!sI'29!s+$<!s+$?Q2A!~-,!#BS$9Q1fO2g01L1S2F!#30$f0O3O6!sE'pO2Q2F!#4P$f1!s@/n!s@&7!#HH$!s@-l!s@&8!#J=$!s@'5Q1\!s@&9!#Dp$!s@'6Q1c!s@,6!t6-7Q1a!s@,7!t6-8Q1_!s@,8!t6-9Q1[!s@,9f4!s@%?g01MUS2G!#F<%O6Q1TQ2G!sL$?!s6%>!s6$6f1!s5%S!sE'>!s6%=!s6$7f2!s5%P!sE'=!s6%<!s6$8f3!s5%N!sE'<!s6%d!s6%!tJ'!#TL$dO2!s=$!s1%O6Q1H!sM&1!sM+!#KV%!ti$!s1$O6Q1G!sM&2!sM+!#M`%!tq$!s1$O6Q1F!sM&3!sM+!#Ol%!ty$!s1$O6Q1:!sM&4!s5%;!u1':!s6%Qg01H`S2H!v+%Q1?!vr%OQ!s9&=Q1@!s9%C!s9'<Q1A!s9%!#RQ$2Q1:Q1B!z`$!sI&!s6$!sI$DQ10g01JJS2I!s>$FQ1GQ1HQ1dO!#LZ%Q2If4f3f2f1f0O5!{'$i212x4pB0121i222x!#:F$2i232x2!s2$3i242x1!s2$4i252x0!s2$5o").
Qed.


Lemma fold_word : forall q b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  crc_fold q [b0; b1; b2; b3] = xtnl 32 (Z.lxor q (wordLE b0 b1 b2 b3)).
Proof. intros. cbn [crc_fold fold_left]. rewrite xtnl_at. apply crc_step4; assumption. Qed.

Lemma fold_block : forall q b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19,
  Forall (fun b => 0 <= b) [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19] ->
  crc_fold q [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19]
  = Z.lxor (xtnl 160 q) (comb5 (wordLE b0 b1 b2 b3) (wordLE b4 b5 b6 b7) (wordLE b8 b9 b10 b11)
                            (wordLE b12 b13 b14 b15) (wordLE b16 b17 b18 b19)).
Proof.
  intros. repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  change [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19]
    with ([b0;b1;b2;b3] ++ ([b4;b5;b6;b7] ++ ([b8;b9;b10;b11] ++ ([b12;b13;b14;b15] ++ [b16;b17;b18;b19])))).
  rewrite !crc_fold_app. rewrite !fold_word by assumption.
  unfold comb5. rewrite !xtnl_at. rewrite !xtn_xor. rewrite <- !xtn_add. cbn [Nat.add].
  xor_ac.
Qed.

Definition lane_step (l w : Z) : Z := xtnl 160 (Z.lxor l w).

Lemma lane_step_range : forall l w, 0 <= l < 2 ^ 32 -> 0 <= w < 2 ^ 32 ->
  0 <= lane_step l w < 2 ^ 32.
Proof. intros. unfold lane_step. apply xtnl_range. apply lxor_bound32; assumption. Qed.


Definition combine5 (l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 : Z) : Z :=
  xtnl 32 (Z.lxor (Z.lxor l4 w4) (xtnl 32 (Z.lxor (Z.lxor l3 w3) (xtnl 32 (Z.lxor (Z.lxor l2 w2)
    (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0))))))))).

Lemma combine_split : forall l0 l1 l2 l3 l4 w0 w1 w2 w3 w4,
  combine5 l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 = Z.lxor (comb5 l0 l1 l2 l3 l4) (comb5 w0 w1 w2 w3 w4).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkMathCrc ()) [] "#$K`p%1p%2p%3p%4p'2g000OS10Q!s%=g005\S11!s1%oJS12g001ES13Q!s%~3g001dO1!s$aS14g00mJS15Q15f5f0O2S16g01@2S17Q14Q!s@%6f1O2S18Q!s;/7f2O2S19!s;08f3O2S1:!s;+f9f4O2S1;O2S1<O2S1=O2S1>O2S1?O2S1@O2S1AO2S1BO2S1CO2!vj%6:S1DQ10f0!t%%!sx$3!s%~!s%~!s%~!s%~!s%64!ykE!s$AS1E!sKE!s$AS1F!sKE!s$AS1G!sKE!s$AS1Hf:O2!zW'Gf9!s3,Ff8!s3,Ef7O2!{u%f6O2S1IO2S1JO2S1KO2S1L!sQ,Hf5!sx/4!sx/3!sx/2!sx+!}N$MO2S1NO2S1OO2S1PO2S1QO2S1RO3i201zpB0120Q11Q10Q12!}P$A!|w$Q!|r$!s:'5Q18f0O!t,$RO3!s]7?!s]:!s2-9!si%!sm@=!smF!s2-:!sy,!s}@;O2S1S!t$P!s2-;!t41!t8=Hf9O2S1T!t7\!s2+f:f5O2O2S1U!s,%V!s,%W!s,%X!s,%Y!s\$5f0Q!yE%QO2!td6Gf8O2S1Z!td-!s_&!u'&:O2S1[!so&K!uU%!sq9Ff7O2S1\!sq7[!sw'!{Z$S1]!sw&J!vP'!sy9E!{d%^!sy=]!t#'!|N$S1_!t#&I!wS,!t%94f5O2S1`!t%C_!t/'!}J$S1a!zg/!t%9H!#:\$b!t%Ia!t]&!u`$c!t&'S1d!u@&P!s7$!x$73O2S1e!t44d!u$'!~y$S1f!so&O!t&&!x$7!t@$g!sq:f!sw'G!uO%h!sw&N!t{'!x$81O2S1i!sy@h!t#'F!uB%j!t#&M!t#+!x$90O2S1k!t%Fj!t/'E!uX%l!}c0!t%2!sP%4Q1!wP$m!s4'!}[GS!wy%n!s,%o!s,%pO2!#4_,!#?y%!tr;l!uQ&!vT$q!ts,S1r!tv6`Q1kO2S1s!uz-!vX$!tc%!~`$Q!s`8!sG%!|9$t!s4'oO2S1uO2S1v!sv/!s%$cQ1qO2S1w!t@$!sz?tO2!s1'u!up0!sJ$wf0!se8w!sM2!s+$k!wB1!#5-%x!uLCcO2S1y!s4'!u,$z!tV4!vG&!ssD9O2S1{!s4'nO2S1|O2S1}!u#75!u#/!#3-$~O2S20!s>02O2S21O2S2!s0$3!sC'kO2S24!t_C{O2S2!s4+|O2S26O2S27!t_623!s|$!sw@25!ww+26!ww6!sn%!#=p&!sm7~Q!uD%8!tP:5Q24!x81!s+%V!{A&29!s/%!t+523!sy<1kQ!s^=!uS,0O2S2!#<,&!w6%;!uY:!y$%!s{F1:O2S2<!s4'SO2S2=O2S2>!t|=5!uw5f8O2S2?O2S2@O2S2A!sI63O2S2BO2S2CO2S2DO2S2E!uD'4O2S2F!uzE<O2S2G!s4'!tx$HO2S2I!wv=E!t+$!t#CGO2S2J!s4'!sz$KO2S2L!t#?!zO%!t#AJ!zQ,K!zQ<!sv%!#7p&!su82?Q!v\%M!t`@5Q2F!wC5!s+'UO!#7&&2!#;0'!t<9@Q!wm%O!t<C4Q!sq?2E!sfB1kQ!tYB!v[&AO2S2P!s4'!yT$Q!vl@!{j&!t'Ff9O2S2R!s3&!zI$!{o$T!u2C!{p6Q2RO2S2UO2S2VO2S2W!sJ7!t,$XO2S2YO2S2ZO2S2[!sC'!{m&!wb=UQ!sb%\!wbC[!ss-!sq9VQ!tP%]!sqF4!xU>[!sfE!|;'!xUAWO2S2^!s4'!v7$_!xUCQ2[!#F@-!t'+g0146S2!#G6$2g00f6S2a!wM$!xS$bf6O2S2c!t+6!yR%!su$!u9/!x_7!s+-f:!x%/!sP;`!sI'S2dO2S2eO2S2fO2S2g!v<3!u2'Q2bf1O2S2h!tz8!sH&7O2S2if0O2Q!sq@Q!#=`$j!sr92i!su&!tr&k!v-,DO2Q2f!w-4S2l!t,-!w#$2bO2S2m!ta%nQ!sG0b!#<R%o!xD7k!uH-m!#9M$p!uH%!tF7q!s}-m!#?s$rQ!s<0bQ!#:0$s!t;?2p!sh&3!ui%t!ui,ZO2Q2eO!ys5S2u!tK/Q!#;D$vQ!s=0!v&%mO2S2w!uC%x!sG1b!#6e%y!tm<!t['!sU$w!#4Y$z!v0%!te9{!te1BO2S2|Q!s=0w!#<{$}!s<1bQ!#4`$~!tZE2z!sn&!~r$S30!vL&dO2!tb731!tb1UO2S32Q!s=0w!#68$33!s=1!v`%wO2S3!#7N$35!sG1b!#4p$36!u+B3!#3l&3!}]$!#ML-!ty07!ty1XO2S38Q!s=0w!#7g$39!s=03!#91$3:Q37g01AX!t>$s!x+'^Q1i!#3U$15Q1\Q1g!s4,ZQ1e!s4&TQ1b!th,S3;!sJ'T!sP'!sd%!sx%!#3Q'!s7$b!s+$e!s+$g!s+$i!#6t,O2S3<!#gz$2^g003:!#L-$1g00TPS3=g01B;S3>g01BYS3?Q28f1O2S3@Q3?!tU'2Q1E!{0$3!#Cj$E!ya$3BO2S3C!sK-F!ws%D!s3&!v8$EO2S3F!sK-Gf:O2S3!#CV$Gf5O2S3HO2S3I!sH'Hf;O2S3!#Bw$Hf6O2S3KO2S3LO2S3MO2S3NO2S3O!tx%PO2Q3=Q1DQ3=f0!u,1Hf<O2S3Q!tK,!t%$R!u$,!t[$S!u],!u8$T!~8$!w+-!sq$7O2S3U!sq,!tg$V!sq,!uA$W!sq,!uv$X!}D$!wR'YO2f!s/$ZO3i211b!z@$1Q11Q3=Q3>!u4$~!uN%[Q3?Q21!s3%\!u[-Q3>!u^/3TQ3X!yn+3SQ3W!s4,RQ3V!s4%3QQ3!}:$]O2S3^O2S3_!t\%O2Q3Z!{s&!tY13C!tL%`!s3$N!s3%a!tY1!sQ&2?!uO%b!s3$B!s3%cO2S3d!z1$!t0;A!s{%e!s3$B!s3%f!t03d!ui+3_f!w^'!sx;F!sk%g!s3$M!s3%h!sx7!sW'T!t{%i!s3$X!#;I%3j!#PA%!t5;D!t$%k!s3$!#[m$3l!t59j!u5,^!u5'!t$>I!ss%m!s3$L!s3%n!t$=!s]'S!u=%o!s3$W!s3%pO2S3q!#K&'!t@;G!t3%r!s3$H!s3%s!t@?q!uH,]!uH,!t0>J!s{%t!s3$K!s3%u!t0C!sc'R!uC%v!s3$V!s3%wO2S3x!#D1,!tH:15Q3J!s+$G!s+$D!s+$A!#AE$3yO2S3zO2S3{O2S3|!tg%}!s_'K!s+$H!s+$E!s+$B!#@V$3~O2S40O2S41O2S42!s_$43!uHEx!uK'Q!u>$44!s3$U!s3%5!vh,S46f0!uH6!v`%{!t>%7!t>/46!w[,Y!sv%8!#aT'!si/!xU%z!si%9!si4Q3>Q44!}k$!sg:!{Z%y!sg%:!sg:!s/$v!|S&!so:eQ3[!se@!s+$o!z~+!sm:uQ3?Q4!#6$$4;!swF!s+$iQ3!#<d'S4<!t3$!t&5s!t&$0!t&%=!t&54<!s+$5!tr&!sg5l!vK$!#7z$4>!sg=!sS$w!{7+!so5fQ!#8T0!se7!s+$p!#@v,!sm'3=!s%>g01C:g00BgS4?!#<4$!s-%1!s-&2!s-&3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9g009`Q3=O1O3!s$5g01D3S4@Q4@g01DUS4Ag004RS4Bg01<?S4CQ4Bg0057S4DO1O1S4E!s,%FQ4AQ!sE$!s%$!sC&G!s,%HO2Q!s|$!sK$BQ!s>'I!s['C!sX&O1S4J!sS3!sC/K!s;$EO1S4L!sN0GO1S4M!sv'!tM&N!sI&A!tb/O!s6$DO1!~:/P!sq'O!s+$M!s+$K!s+$IQ4!#Tn+!st&DO1!s1$N!s+$L!s+$JQ4H!sy/Qg00?6g01E7S4Rg01EVS4Sg01F5S4TO1O2Q1DQ!s@$FUg01G4g01GUS4UQ4PO1Q4UQ4Q!tt$1Q4SQ!sY$3dO4i222b8!y]$2Q3?!#AB%?O2f:O2O1i232b7!sE$3!sE,CO2f9!sE%42b6!sE$4!sE'Gf<O2f8!sE%52b5!sE$5!sE,@O2f7!sE%62b4!sE$6!|U$Df6!s>%72b!{A%7!s]'Ff=O2f5!sE%82b2!sE$8!sE$^f4!s>%92b1!s>$9!s]'Ef:O2f3!sE%:2b0!sE$:Q3cO1!|J'[O1Q4>g01H=S4V!#8S$f1O3O6Q4=Q4VQ3E!~@%!s8$;!s8$H!#3;$!s8$3!s8$K!#4Q$!s8$:!s8$A!#Cr$!s8$9!s8$D!#6U$!s8$7!s8$G!#7P$3O6Q3}!s8$J!#8M$!s8$!#:E$|Q42O2f1O2!sG$|Q42!sG'n!sY'K!s8'm!s}'H!s8'h!s8$I!#?R$!s8$g!t['E!s8'a!s8$F!#B/$!s8$`!u9&3B!s8'P!s8$C!#DW$!s8$@Q4V!#j~$!u#028Q3O!u#,!s5$!sG%i2;2Hn!w>$;i2<1!s1%<O3Q!#OL$3;Q3<O3eQ!#O[+!#N'&2cQ2h!#Fw'2nQ2r!s4,xQ2}!#G,%5Q3!#ZP-!su%39g01L1S4W!#Q1$f4!t}%8Q!s8&mQ2S!s9%6!s9'bQ2X!s9$2_!s9&14Q2Y!sL%3!sL'wf9!s8%2!sq-R!s^%~!sq-U!s9%^!sq-V!s9%|!s_+f3!s8%y!s^-B!s9%Q!s^-C!s9%v!s^,8!s8%s!s^-?!s9%P!s^-@!s9%o!sL+f2!s8%;!sK-!x6%2j!sK,7!s8%:!sK,1~!s9$1z!s9+!xm&1y!s8,6!s8%!#a&$[O2g01O>S4X!s6$WQ2Z!sF/]O2Q!sA&V!w&'!sA&\!sA,U!wX'!sA&T!sA,R!x-'1S!s9%f9!xR&!sR&E!sR,AQ2D!sA/O!sA,@!v|'!sA&M!sA,?!wR+<!t0&8!wv&!sR&L!sR,JQ2K!sA/I!sA,GQ2H!sA/>!sA,<Q2=!sA%n!s9&!#}J$!sT-3!sT,0Q22!sA/8!sA+!#uG$!sA${!ty&7f!sR07!sm,5Q2!wp/1}!sm,{Q1|!sA%o!s9'9Q1n!sT/w!sT,cQ1q!sA%t!tC&6!y+'!sR%v!sR,tQ1u!sA%p!s9'8Q1o!s9%m!se&5f0!se/5Q16Q!$$;%!sZ&!s6$!sI$7!$&M%g01MUS4Y!s5&!sA&E!#48$Y!s0&!s<&Ff2!s<&!s0$!s<&Gf3!s<&!s0$!s<&Hf4!s<&!s0$!tA+5!s<&!s0$!t<+6!t<+6!t<-7!t<+7!t<-8!t<+8!t<-9!t<+9!s<%<!t5%Q1;!s6%>!s6'=!s6%@!s6'?!s6%B!s6'A!t|,Q1C!t}'!s1$O6!#6e$g01Pbf9f8f7f6f5f4f3f2f1f0O:Q15g01JJS4Z!sG,O5Q4Z!sL-5O2O3ei2=2w!#=b$=i2>2w!#=V$>i2?2w!#=C$?i2@2w!#<e$@i2A2w!#<|$Ai2B2l!sb%Bi2C2l!sb%Ci2D2l!sb%Di2E2l!sb%Ei2F2l!sb%Fo").
Qed.

Definition binv (l0 l1 l2 l3 l4 q : Z) : Prop := comb5 l0 l1 l2 l3 l4 = xtnl 160 q.

Lemma binv_init : forall c, binv c 0 0 0 0 c.
Proof. intros c. unfold binv, comb5. rewrite !xtnl_0, !Z.lxor_0_r. reflexivity. Qed.

Lemma binv_step : forall l0 l1 l2 l3 l4 q w0 w1 w2 w3 w4 q',
  binv l0 l1 l2 l3 l4 q ->
  q' = Z.lxor (xtnl 160 q) (comb5 w0 w1 w2 w3 w4) ->
  binv (lane_step l0 w0) (lane_step l1 w1) (lane_step l2 w2) (lane_step l3 w3) (lane_step l4 w4) q'.
Proof.
  intros l0 l1 l2 l3 l4 q w0 w1 w2 w3 w4 q' HI Hq. unfold binv in *. unfold lane_step.
  rewrite comb5_shift, comb5_xor, HI, Hq. reflexivity.
Qed.

Lemma binv_combine : forall l0 l1 l2 l3 l4 q w0 w1 w2 w3 w4,
  binv l0 l1 l2 l3 l4 q ->
  combine5 l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 = Z.lxor (xtnl 160 q) (comb5 w0 w1 w2 w3 w4).
Proof. intros * HI. rewrite combine_split. unfold binv in HI. rewrite HI. reflexivity. Qed.






Lemma block20 : forall blk : list Z, length blk = 20%nat ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19,
    blk = [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19].
Proof.
  intros blk H.
  destruct blk as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 [|x l]]]]]]]]]]]]]]]]]]]]];
    cbn in H; try lia.
  now exists b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19.
Qed.


Definition lanes_ok (cs : list Z) (q : Z) : Prop :=
  exists l0 l1 l2 l3 l4, cs = [l0; l1; l2; l3; l4] /\
    0 <= l0 < 2 ^ 32 /\ 0 <= l1 < 2 ^ 32 /\ 0 <= l2 < 2 ^ 32 /\ 0 <= l3 < 2 ^ 32 /\ 0 <= l4 < 2 ^ 32 /\
    binv l0 l1 l2 l3 l4 q.

Lemma lanes_ok_init : forall c, 0 <= c < 2 ^ 32 -> lanes_ok [c; 0; 0; 0; 0] c.
Proof.
  intros c Hc. exists c, 0, 0, 0, 0. repeat split; try lia. apply binv_init.
Qed.

Lemma braid_step_ok : forall cs q blk, lanes_ok cs q -> bytes blk -> length blk = 20%nat ->
  lanes_ok (braid_step cs blk) (crc_fold q blk).
Proof.
  intros cs q blk (l0 & l1 & l2 & l3 & l4 & -> & H0 & H1 & H2 & H3 & H4 & HI) Hb Hlen.
  destruct (block20 blk Hlen) as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&b12&b13&b14&b15&b16&b17&b18&b19&->).
  unfold bytes in Hb.
  repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  cbn [braid_step words_le List.combine map fst snd].
  pose proof (wle_range b0 b1 b2 b3) as W0. pose proof (wle_range b4 b5 b6 b7) as W1.
  pose proof (wle_range b8 b9 b10 b11) as W2. pose proof (wle_range b12 b13 b14 b15) as W3.
  pose proof (wle_range b16 b17 b18 b19) as W4.
  rewrite !braid1_lane by (assumption || (apply W0 || apply W1 || apply W2 || apply W3 || apply W4; assumption)).
  rewrite <- !xtnl_at. fold (lane_step l0 (wle b0 b1 b2 b3)). 
  exists (lane_step l0 (wle b0 b1 b2 b3)), (lane_step l1 (wle b4 b5 b6 b7)), (lane_step l2 (wle b8 b9 b10 b11)),
         (lane_step l3 (wle b12 b13 b14 b15)), (lane_step l4 (wle b16 b17 b18 b19)).
  split; [reflexivity|].
  repeat match goal with |- _ /\ _ => split end;
    try (apply lane_step_range; [assumption | (apply W0 || apply W1 || apply W2 || apply W3 || apply W4); assumption]).
  eapply binv_step; [exact HI|].
  rewrite !wle_wordLE by assumption.
  apply fold_block. repeat constructor; lia.
Qed.




Lemma braid_state_S_front : forall cs i bs,
  braid_state cs (S i) bs = braid_state (braid_step cs (firstn 20 bs)) i (skipn 20 bs).
Proof. reflexivity. Qed.

Lemma blocks_of_S : forall n bs, blocks_of (S n) bs = firstn 20 bs :: blocks_of n (skipn 20 bs).
Proof. reflexivity. Qed.

Lemma block_S : forall i bs, block i (skipn 20 bs) = block (S i) bs.
Proof. intros. unfold block. rewrite skipn_skipn'. f_equal. f_equal. lia. Qed.

Lemma blocks_of_S_snoc : forall i bs, blocks_of (S i) bs = blocks_of i bs ++ [block i bs].
Proof.
  induction i as [|i IH]; intros bs.
  - cbn. unfold block. cbn [Nat.mul skipn]. reflexivity.
  - rewrite blocks_of_S, (IH (skipn 20 bs)), blocks_of_S, block_S. reflexivity.
Qed.

Lemma braid_run_app : forall cs bl1 bl2, braid_run cs (bl1 ++ bl2) = braid_run (braid_run cs bl1) bl2.
Proof. intros cs bl1; revert cs; induction bl1 as [|b bl1 IH]; intros; cbn; [reflexivity | apply IH]. Qed.


Lemma braid_state_S : forall cs i bs,
  braid_state cs (S i) bs = braid_step (braid_state cs i bs) (block i bs).
Proof. intros. unfold braid_state. rewrite blocks_of_S_snoc, braid_run_app. reflexivity. Qed.

Lemma block_length : forall i bs, (20 * S i <= length bs)%nat -> length (block i bs) = 20%nat.
Proof. intros i bs H. unfold block. rewrite length_firstn, length_skipn. lia. Qed.

Lemma braid_state_ok : forall i cs q bs, lanes_ok cs q -> bytes bs -> (20 * i <= length bs)%nat ->
  lanes_ok (braid_state cs i bs) (crc_fold q (firstn (20 * i) bs)).
Proof.
  induction i as [|i IH]; intros cs q bs Hcs Hbs Hlen.
  - cbn [Nat.mul firstn]. rewrite crc_fold_nil. exact Hcs.
  - rewrite braid_state_S.
    replace (20 * S i)%nat with (20 * i + 20)%nat by lia.
    rewrite <- (firstn_add_skipn (20 * i) 20 bs), crc_fold_app.
    apply braid_step_ok.
    + apply IH; [exact Hcs | exact Hbs | lia].
    + apply bytes_firstn, bytes_skipn, Hbs.
    + apply block_length. exact Hlen.
Qed.



Lemma crc_word_xtnl : forall x, 0 <= x < 2 ^ 32 -> crc_word x = xtnl 32 x.
Proof. intros x Hx. rewrite xtnl_at. apply crc_word_xtn. lia. Qed.


Lemma braid_last_combine5 : forall l0 l1 l2 l3 l4 w0 w1 w2 w3 w4,
  0 <= l0 < 2 ^ 32 -> 0 <= l1 < 2 ^ 32 -> 0 <= l2 < 2 ^ 32 -> 0 <= l3 < 2 ^ 32 -> 0 <= l4 < 2 ^ 32 ->
  0 <= w0 < 2 ^ 32 -> 0 <= w1 < 2 ^ 32 -> 0 <= w2 < 2 ^ 32 -> 0 <= w3 < 2 ^ 32 -> 0 <= w4 < 2 ^ 32 ->
  crc_word (Z.lxor (Z.lxor l4 w4) (crc_word (Z.lxor (Z.lxor l3 w3) (crc_word (Z.lxor (Z.lxor l2 w2)
    (crc_word (Z.lxor (Z.lxor l1 w1) (crc_word (Z.lxor l0 w0)))))))))
  = combine5 l0 l1 l2 l3 l4 w0 w1 w2 w3 w4.
Proof.
  intros l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 L0 L1 L2 L3 L4 W0 W1 W2 W3 W4. unfold combine5.
  assert (R0 : 0 <= Z.lxor l0 w0 < 2 ^ 32) by (apply lxor_bound32; assumption).
  rewrite (crc_word_xtnl _ R0).
  assert (R1 : 0 <= Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R0]. }
  rewrite (crc_word_xtnl _ R1).
  assert (R2 : 0 <= Z.lxor (Z.lxor l2 w2) (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)))) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R1]. }
  rewrite (crc_word_xtnl _ R2).
  assert (R3 : 0 <= Z.lxor (Z.lxor l3 w3) (xtnl 32 (Z.lxor (Z.lxor l2 w2)
                 (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)))))) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R2]. }
  rewrite (crc_word_xtnl _ R3).
  assert (R4 : 0 <= Z.lxor (Z.lxor l4 w4) (xtnl 32 (Z.lxor (Z.lxor l3 w3) (xtnl 32 (Z.lxor (Z.lxor l2 w2)
                 (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)))))))) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R3]. }
  rewrite (crc_word_xtnl _ R4).
  reflexivity.
Qed.

Lemma braid_last_ok : forall cs q blk, lanes_ok cs q -> bytes blk -> length blk = 20%nat ->
  braid_last cs blk = crc_fold q blk.
Proof.
  intros cs q blk (l0 & l1 & l2 & l3 & l4 & -> & H0 & H1 & H2 & H3 & H4 & HI) Hb Hlen.
  destruct (block20 blk Hlen) as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&b12&b13&b14&b15&b16&b17&b18&b19&->).
  unfold bytes in Hb.
  repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  cbn [braid_last words_le].
  assert (V0 : 0 <= wle b0 b1 b2 b3 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V1 : 0 <= wle b4 b5 b6 b7 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V2 : 0 <= wle b8 b9 b10 b11 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V3 : 0 <= wle b12 b13 b14 b15 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V4 : 0 <= wle b16 b17 b18 b19 < 2 ^ 32) by (apply wle_range; assumption).
  rewrite (braid_last_combine5 l0 l1 l2 l3 l4) by assumption.
  rewrite (binv_combine l0 l1 l2 l3 l4 q) by exact HI.
  rewrite !wle_wordLE by assumption.
  symmetry. apply fold_block. repeat constructor; lia.
Qed.


Lemma align4_range : forall adr, 0 <= align4 adr <= 3.
Proof. intros adr. unfold align4. lia. Qed.

Theorem crc_braid_phase_fold : forall adr c bs,
  bytes bs -> 0 <= c < 2 ^ 32 -> 23 <= Zlen bs ->
  let na := Z.to_nat (align4 adr) in
  let blks := Z.to_nat ((Zlen bs - align4 adr) / 20) in
  crc_braid_phase adr c bs
  = (crc_fold c (firstn (na + 20 * blks) bs), skipn (na + 20 * blks) bs).
Proof.
  intros adr c bs Hbs Hc Hlen na blks. unfold crc_braid_phase.
  pose proof (align4_range adr) as Hna.
  unfold Zlen in *.
  set (bs1 := skipn (Z.to_nat (align4 adr)) bs).
  assert (L1 : Z.of_nat (length bs1) = Z.of_nat (length bs) - align4 adr).
  { subst bs1. rewrite length_skipn. lia. }
  rewrite L1. fold na.
  set (B := (Z.of_nat (length bs) - align4 adr) / 20) in *.
  assert (HB : 1 <= B) by (subst B; apply Z.div_le_lower_bound; lia).
  assert (HB20 : 20 * B <= Z.of_nat (length bs) - align4 adr) by (subst B; lia).
  rewrite crc_bytes_fold by (try apply bytes_firstn; assumption).
  assert (Hq : lanes_ok [crc_fold c (firstn na bs); 0; 0; 0; 0] (crc_fold c (firstn na bs))).
  { apply lanes_ok_init. apply crc_fold_range; [exact Hc|]. apply bytes_In. apply bytes_firstn. exact Hbs. }
  assert (Hbs1 : bytes bs1) by (apply bytes_skipn; exact Hbs).
  assert (Hlen1 : (20 * S (Z.to_nat (B - 1)) <= length bs1)%nat) by lia.
  pose proof (braid_state_ok (Z.to_nat (B - 1)) _ _ bs1 Hq Hbs1 ltac:(lia)) as Hst.
  rewrite (braid_last_ok _ _ _ Hst) by (try apply block_length; try (apply bytes_firstn, bytes_skipn); assumption).
  rewrite <- crc_fold_app. unfold block. rewrite firstn_add_skipn.
  rewrite <- crc_fold_app. subst bs1. rewrite firstn_add_skipn, skipn_skipn'.
  replace (Z.to_nat (align4 adr) + (20 * Z.to_nat (B - 1) + 20))%nat with (na + 20 * blks)%nat by lia.
  replace (na + (20 * Z.to_nat (B - 1) + 20))%nat with (na + 20 * blks)%nat by lia.
  replace (Z.to_nat (align4 adr) + Z.to_nat (20 * B))%nat with (na + 20 * blks)%nat by lia.
  reflexivity.
Qed.





Definition crc32_spec (c : Z) (bs : list Z) : Z := Z.lxor (crc_fold (crc_pre c) bs) M32.

Lemma crc_pre_range : forall c, 0 <= crc_pre c < 2 ^ 32.
Proof. intros c. unfold crc_pre. rewrite land_M32. apply Z.mod_pos_bound. lia. Qed.

Lemma testbit_M32 : forall m, 0 <= m -> Z.testbit M32 m = (m <? 32).
Proof.
  intros m Hm. change M32 with (Z.ones 32). rewrite Z.testbit_ones by lia.
  destruct (Z.leb_spec 0 m); [reflexivity | lia].
Qed.

Lemma crc_pre_xor : forall c, 0 <= c < 2 ^ 32 -> crc_pre c = Z.lxor c M32.
Proof.
  intros c Hc. unfold crc_pre. apply Z.bits_inj'. intros m Hm.
  rewrite Z.land_spec, Z.lnot_spec, Z.lxor_spec, testbit_M32 by lia.
  destruct (Z.ltb_spec m 32).
  - destruct (Z.testbit c m); reflexivity.
  - rewrite (testbit_high c 32 m) by lia. reflexivity.
Qed.

Lemma crc_pre_0 : crc_pre 0 = M32.
Proof. reflexivity. Qed.

Lemma lxor_M32_range : forall x, 0 <= x < 2 ^ 32 -> 0 <= Z.lxor x M32 < 2 ^ 32.
Proof. intros. apply lxor_bound32; [assumption | unfold M32; lia]. Qed.

Lemma crc32_spec_range : forall c bs, bytes bs -> 0 <= crc32_spec c bs < 2 ^ 32.
Proof.
  intros c bs Hbs. unfold crc32_spec. apply lxor_M32_range.
  apply crc_fold_range; [apply crc_pre_range | apply bytes_In; exact Hbs].
Qed.

Theorem crc32_z_model_spec : forall adr c bs, bytes bs ->
  crc32_z_model adr c bs = crc32_spec c bs.
Proof.
  intros adr c bs Hbs. unfold crc32_z_model, crc32_spec.
  pose proof (crc_pre_range c) as Hc0.
  destruct (Z.ltb_spec (Zlen bs) 23) as [Hlt|Hge].
  - cbn [fst snd]. rewrite crc_bytes_fold by assumption. reflexivity.
  - rewrite (crc_braid_phase_fold adr (crc_pre c) bs Hbs Hc0) by lia. cbn [fst snd].
    rewrite crc_bytes_fold.
    + rewrite <- crc_fold_app, firstn_skipn. reflexivity.
    + apply bytes_skipn. exact Hbs.
    + apply crc_fold_range; [exact Hc0|]. apply bytes_In, bytes_firstn. exact Hbs.
Qed.




Corollary crc32_z_model_range : forall adr c bs, bytes bs -> 0 <= crc32_z_model adr c bs < 2 ^ 32.
Proof. intros. rewrite crc32_z_model_spec by assumption. apply crc32_spec_range. assumption. Qed.





Theorem crc32_spec_app : forall c xs ys, bytes xs ->
  crc32_spec (crc32_spec c xs) ys = crc32_spec c (xs ++ ys).
Proof.
  intros c xs ys Hxs. unfold crc32_spec at 1 3.
  rewrite (crc_pre_xor (crc32_spec c xs)) by (apply crc32_spec_range; exact Hxs).
  unfold crc32_spec. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
  rewrite crc_fold_app. reflexivity.
Qed.

Corollary crc32_spec_nil : forall c, 0 <= c < 2 ^ 32 -> crc32_spec c [] = c.
Proof.
  intros c Hc. unfold crc32_spec. rewrite crc_fold_nil, (crc_pre_xor c Hc).
  rewrite Z.lxor_assoc, Z.lxor_nilpotent. apply Z.lxor_0_r.
Qed.


Theorem crc_fold_affine : forall bs c,
  crc_fold c bs = Z.lxor (xtn (8 * length bs) c) (crc_fold 0 bs).
Proof.
  induction bs as [|b bs IH]; intros c.
  - cbn [length Nat.mul crc_fold fold_left xtn]. symmetry. apply Z.lxor_0_r.
  - rewrite !crc_fold_cons. rewrite (IH (crc_step c b)), (IH (crc_step 0 b)).
    unfold crc_step. rewrite Z.lxor_0_l, xtn_xor.
    cbn [length]. replace (8 * S (length bs))%nat with (8 + 8 * length bs)%nat by lia.
    rewrite (xtn_add 8 (8 * length bs) c). rewrite !xtn_xor. xor_ac.
Qed.

Theorem crc32_spec_affine : forall c bs, 0 <= c < 2 ^ 32 ->
  crc32_spec c bs = Z.lxor (xtn (8 * length bs) c) (crc32_spec 0 bs).
Proof.
  intros c bs Hc. unfold crc32_spec. rewrite (crc_pre_xor c Hc), crc_pre_0.
  rewrite (crc_fold_affine bs (Z.lxor c M32)), (crc_fold_affine bs M32).
  rewrite xtn_xor. xor_ac.
Qed.


Theorem crc32_combine_op_spec : forall c bs,
  bytes bs -> 0 <= c < 2 ^ 32 -> Zlen bs < 2 ^ 29 ->
  crc32_combine_op c (crc32_spec 0 bs) (crc32_combine_gen (Zlen bs)) = crc32_spec c bs.
Proof.
  intros c bs Hbs Hc Hlen. unfold crc32_combine_op, crc32_combine_gen, crc32_combine_gen64.
  unfold Zlen in *.
  rewrite multmodp_x2nmodp_3 by lia.
  rewrite land_M32_small by (apply crc32_spec_range; exact Hbs).
  rewrite (crc32_spec_affine c bs Hc).
  replace (Z.to_nat (8 * Z.of_nat (length bs))) with (8 * length bs)%nat by lia.
  reflexivity.
Qed.


Lemma crc32_combine_gen_op : forall c1 c2 len,
  crc32_combine c1 c2 len = crc32_combine_op c1 c2 (crc32_combine_gen len).
Proof.
  intros. unfold crc32_combine, crc32_combine64, crc32_combine_op, crc32_combine_gen, crc32_combine_gen64.
  reflexivity.
Qed.
