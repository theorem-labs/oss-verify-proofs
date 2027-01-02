(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Mem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Mem () := KReplay.lz_vm "##glI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!ty;8list_ind!uC<6option00I!tz=Z00C56Stdlib6ZArith6BinInt1Z2le!u\>Z01!s`<3add!sC<6of_nat!uO<6length!t'=pow!tf@2!v025Logic2eq00C4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_memC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem2wa!zH=bool00!vD<4andb!vB=lebC!{'@;bv_unsigne!wq=3ltbC4!sC&5Lists4List9nth_error!xT=to!xT$!t%<subK!}=A!yv=9leb_spec0!v^<7reflect!}`/!sI23na!t3At!t3&!|0>tK!x/A1C!zJ79False_ind!v|+9micromega;ZifyClass!u<$w_iff!sMB5mkrel!t988iff_reflK!{{;1!t'B6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!wy@!wV44Znat5Nat2Z9is_nonneg!w{<>pow_po!sN'!#3374True!#5q=:pow!sf9!tz,:comparison!sp>7!sL%eI!v65:ZM!vA,!s\$Proof00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!#:v>4uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!#=gH1!tAD3Op205!t=E3!sIE1K!vbA!sF=!#>z&2!t}I3!w3F3!x^<8B!sJ&!sH6!{k-CZ!sT$Checker_sou!#6>7!sX-=!sX0C!{C<4f!z-5!~g%5False!#<v3!sC%3no!#8NB2!#;&A2!#7[8eq_ind_r!#@>:5Riscv7Prelude6bv_eqb!x;D1!#>Q@D!#>Q,_in_range!v483and00!stA:bv_modulus!#Ahl;wa!#@DD4of_N!#9^A9and_morph!#;DBeq_iff!#Gi=N!#?IB2!#:N=8inj_succK!{/@!#8N/!}JE5Psatz06!sOK2!tLN!#5_E7!~lF5!#DH<eq!#FW<8eq!#Bs$!#4FH!#Cd<8sub_diag!y?Cnot!y?%!uKF7!w7K4!vc>3Pol!#7@-!#LP53!u'B;!#De%_rev!w-=max!#4+77iff_sym!zu>7inj!#En9!#Cx'@!#ON$_!#J#$_eq!wR=max!xC$!#Nw8or!#?aG6!zWE4!uf8!~A$nd!#4}@6bv_addK!#UpC1!#H77!#E#$1!#5`l7wa_succ!#P/;7nat!uM$!xn=ul!#RnJ6BvBase=Z_to_le_bytes!t$<6moduloC3!vJ%7tactics<f_equal_help!w4A7!t7$b!z{=6shiftr!vnm<!t@&8_mod!s}m@mod_mod8_of_modw!#3$J5!sOK7!{]E!#6j=div!yX,7!#5J&MorphismsMtrans_co_!|2$v_impl!#5e$ism!s`5?Relation!s6&=eq_Tran!#F{$!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%ic!#Ql<add_0_l!sG<9div_smal!sI==mod_pos_bou!#4U=7div_!#b->8mul_comm!t[=rem_mul_!#]E<9pow_add!sI>?!#3y$_div_pow2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition wa (a : Z) : word := Z_to_bv 64 a.

Lemma wa_unsigned : forall a, (0 <= a < 2^64)%Z -> bv_unsigned (wa a) = a.
Proof. intros. unfold wa. apply unsigned_lit. assumption. Qed.

Lemma wa_succ : forall a, (wa a + 1 : word) = wa (a + 1).
Proof.
  intros. unfold wa. apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  change (bv_unsigned (1 : word)) with 1%Z. unfold bv_wrap. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma firstn_skipn_step : forall {A} (bs : list A) k n b,
  nth_error bs k = Some b -> b :: firstn n (skipn (S k) bs) = firstn (S n) (skipn k bs).
Proof.
  intros A bs. induction bs as [|x bs IH]; intros k n b E.
  - destruct k; discriminate.
  - destruct k as [|k]; cbn in E.
    + inversion E; subst. reflexivity.
    + cbn [skipn]. apply IH. exact E.
Qed.

Section WithSegs.
Variable segs : list Segment.

Definition mrd (m : word -> option byte) (a : word) : option byte :=
  match m a with Some b => Some b | None => seg_rom segs a end.

Lemma rdn_unfold : forall m a n,
  rdn segs m a n = match n with
                   | O => Some []
                   | S n' => match mrd m a with
                             | Some b => match rdn segs m (a + 1) n' with Some r => Some (b :: r) | None => None end
                             | None => None end
                   end.
Proof. intros m a [|n']; reflexivity. Qed.

Definition bytes_at (m : word -> option byte) (a : Z) (bs : list byte) : Prop :=
  (0 <= a)%Z /\ (a + Z.of_nat (length bs) <= 2^64)%Z /\
  forall i, (i < length bs)%nat -> mrd m (wa (a + Z.of_nat i)) = nth_error bs i.

Definition wr_at (m : word -> option byte) (a : Z) (n : Z) : Prop :=
  (0 <= a)%Z /\ (a + n <= 2^64)%Z /\
  forall i, (0 <= i < n)%Z -> wview segs m (wa (a + i)) <> None.

Definition ro_addr (a : word) : bool :=
  match find_segment segs (bv_unsigned a) 1 with
  | Some seg => negb (seg_writable seg)
  | None => false
  end.

Definition seg_addr (a : word) : bool :=
  match find_segment segs (bv_unsigned a) 1 with
  | Some _ => true
  | None => false
  end.

Definition UTOP : Z := 0x800000000000%Z.

Definition mem_ok_at (m : word -> option byte) (a : word) : bool :=
  (if seg_addr a then Z.ltb (bv_unsigned a) UTOP else true) &&
  match m a with
  | Some _ => negb (ro_addr a) && Z.ltb (bv_unsigned a) UTOP
  | None => true
  end.
Definition mem_inv (m : word -> option byte) : Prop := forall a : word, mem_ok_at m a = true.

Lemma mem_inv_ro : forall m a b, mem_inv m -> m a = Some b -> ro_addr a = false.
Proof.
  intros m a b H E. specialize (H a). unfold mem_ok_at in H. rewrite E in H.
  apply andb_prop in H. destruct H as [_ H]. apply andb_prop in H. destruct H as [H _].
  destruct (ro_addr a); [discriminate|reflexivity].
Qed.

Lemma mem_inv_ov_below : forall m a b, mem_inv m -> m a = Some b -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a b H E. specialize (H a). unfold mem_ok_at in H. rewrite E in H.
  apply andb_prop in H. destruct H as [_ H]. apply andb_prop in H. destruct H as [_ H].
  apply Z.ltb_lt. exact H.
Qed.

Lemma mem_inv_seg_below : forall m a, mem_inv m -> seg_addr a = true -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a H E. specialize (H a). unfold mem_ok_at in H. rewrite E in H.
  apply andb_prop in H. destruct H as [H _]. apply Z.ltb_lt. exact H.
Qed.

Lemma mem_inv_intro : forall m,
  (forall a, seg_addr a = true -> (bv_unsigned a < UTOP)%Z) ->
  (forall a b, m a = Some b -> ro_addr a = false /\ (bv_unsigned a < UTOP)%Z) ->
  mem_inv m.
Proof.
  intros m H1 H2 a. unfold mem_ok_at. apply andb_true_intro. split.
  - destruct (seg_addr a) eqn:E; [|reflexivity]. apply Z.ltb_lt. exact (H1 a E).
  - destruct (m a) eqn:E; [|reflexivity]. destruct (H2 a _ E) as [R B].
    rewrite R. apply Z.ltb_lt in B. rewrite B. reflexivity.
Qed.

Lemma bytes_at_rdn : forall m a bs k n,
  bytes_at m a bs ->
  (k + n <= length bs)%nat ->
  rdn segs m (wa (a + Z.of_nat k)) n = Some (firstn n (skipn k bs)).
Proof.
  intros m a bs k n (Ha & Hlen & H). revert k.
  induction n as [|n IH]; intros k Hk.
  - reflexivity.
  - rewrite rdn_unfold. rewrite (H k) by lia.
    destruct (nth_error bs k) as [b|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    rewrite wa_succ. replace (a + Z.of_nat k + 1)%Z with (a + Z.of_nat (S k))%Z by lia.
    rewrite (IH (S k)) by lia.
    f_equal. apply firstn_skipn_step. exact E.
Qed.

Lemma bytes_at_ov_read : forall m a bs k n,
  bytes_at m a bs ->
  (k + n <= length bs)%nat ->
  ov_read_bytes segs m (wa (a + Z.of_nat k)) n = Some (firstn n (skipn k bs)).
Proof. intros. rewrite ov_rdn. apply bytes_at_rdn; assumption. Qed.

Lemma bytes_at_read : forall m a bs (k : Z) n,
  bytes_at m a bs ->
  (0 <= k)%Z -> (Z.to_nat k + n <= length bs)%nat ->
  ov_read_bytes segs m (wa (a + k)) n = Some (firstn n (skipn (Z.to_nat k) bs)).
Proof.
  intros m a bs k n H Hk Hn. rewrite <- (Z2Nat.id k) at 1 by lia.
  apply bytes_at_ov_read; assumption.
Qed.

Lemma wr_at_store_ok : forall m a n (k : Z) (j : nat),
  wr_at m a n -> (0 <= k)%Z -> (k + Z.of_nat j <= n)%Z ->
  store_ok segs m (wa (a + k)) j = true.
Proof.
  intros m a n k j (Ha & Hn & H) Hk Hj. revert k Hk Hj.
  induction j as [|j IH]; intros k Hk Hj; [reflexivity|].
  cbn [store_ok]. destruct (wview segs m (wa (a + k))) eqn:E.
  2:{ exfalso. apply (H k); [lia|exact E]. }
  rewrite wa_succ. replace (a + k + 1)%Z with (a + (k + 1))%Z by lia.
  apply (IH (k + 1)%Z); lia.
Qed.

Lemma write_to_mem_spec : forall bs m (a : Z) (x : word),
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  write_to_mem m (wa a) bs x =
    if (Z.leb a (bv_unsigned x) && Z.ltb (bv_unsigned x) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (bv_unsigned x - a))
    else m x.
Proof.
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "#&/:p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1S18g002[Q17Q18Q11Q12Q!s`'Q!sO%O1S19O1S1:O1S1;g003=Q!sc%<pB1!tR$=g003_S1>Q!sG$4=S1?g004YS1@f1O2S1AQ!s8$57S1Bf2g005TS1Cg0064S1DQ17f4O2O1O2g006TS1Eg0071S1F!tW$!u4&GQ1FQ!t[%HO2S1I!sU$7OS1JQ1<g007iS1Kf4g008mS1Lf3O1f5f2O4g00::S1M!sM%:ZS1Ng00;8S1Of3g00;US1PQ1:f2O2S1QO2S1Rg00<?S1SQ1QQ1Bf3Q1CQ!ty%5!ty%O2!tN$<\S1T!s=$g00=:S1Ug00=ZS1VQ1Qf3O2O1S1WO3f4f2O1n010!s#$20000O3!va%!s+%i201xpB1120i211a!s1$1i221m!s1$2S1Xi232bspB0123Q1=Q!w:$Q!v~$Q1Bf2!tt+g00>7S1Y!wr&ZO2S1[O1S1\O2Q!vY&>WS1]f3Q1Q!s5$?:S1^Q1?!s8&Q1RO2Q1Of4Q!v;%3O2S1_O2S1`Q1MQ!sR%5!sC&4O2S1aO2Q!wS$f8f6O1!sL$<Q1Nf1Q1S!sO&6O2S1bQ1Bf7Q!xq$?]S1cO!y=$dO2S1eO2Q!vp$Q1ZQ1UQ1VQ1bf7!w;$3!t#%!vd3f1Q1?f6!t0&5O2S1fO2S1gg00@<S1hQ1bQ!t+%iQ1^g00@_S1j!s<'Q1eO2S1k!ts,7O2S1lQ1Bf8!vp$!tn$O2S1m!up'j!sP&8O2S1nQ1Bf9!sP1o!v$&<f:!v$-g00A;S1p!{}%q!u_4!sz$:O2S1rf;!ui%S1s!sk%!ul7!tU'9O2S1tQ1Bf:!tU1ug00A[S1v!t]1sO3g00B:S1w!sk$rQ1Bf;!sa,S1xO2!s@0@!sv%yg00BaS1z!z9$>!sI$>f0!zP$0!s4%Q1>g00CFS1{Q1jf1f0O2O1i241y!sM$4!sS%S1|!t+$rg00CdS1}!sa$rO2Q1x!tB&!t#-@O1S1~!zf$D>S20!tM'!s%/B!sX0!s19B!sS'}!tu%DdS21!u'+EGS22Q1B!u'&4O2!s^$2i251n!s1$5S23f;f;!sg%f;O2!vS'Q1~g00EkS24g00FPS25!tj-C!s%$!tb825!ss%Q1Cf0O1!tB&0S26Q1cQ1@!sD'@O2O<OBO<f0O4Q!wP$FoS27Q1[O1!~_$@Q1\!vA$GTQ1GQ1HO2S28!w\$@Q1GO2S29!sO'H!xN&@!~l$!#7q%2:!s/';!sN'!s\$<g00H<S2=g00HX!t&%f1O3pB0000i262Ha!u+$6S2>Q2<Q2=!sf'!t'+pB1!sF$?f1Q1}g00I<g00Ib!t4'O2Q29eO1S2@Q2:p-!xQ+Yg00JCS2AO1Q10Q2AO1g00JoS2B!w|%KMS2CQ1>O1f1g00KkS2DQ1>f2O2S2EO4S2Fg00LIS2G!sL$g00LgS2Hg00MKS2I!s;'N6S2Jg00NUS2KQ2Kg00O5S2Lg00OUS2MQ!sQ&Q2JQ!sG$Q!sB$P9S2N!tX%PdS2O!s1%QGS2P!#:Z$2S2Qg00QlS2Rg00RSS2SQ1>Q!sQ$Q14O2S2Tg00S6S2U!xY'S2VO3O4g00SYS2WO7g00T9S2XQ2KO1Q2H!t\7Q!ts9Q!tn$Q!t3$T[S2YQ2QO4Q2WO7S2ZQ!sz&g00UBS2[!sh7f4O6S2\O8O8g00Uf!sJ,LO2S2]g00VHf0f2!zk$MQ1p!#8Y%Mg00W:f0f2O2Q1pO3dg00Wf!u\%f1O3O4S2^i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!z1$:i2;4__x!|E%;i2<4__p!sB%<!y]-jf1Q1Bf0!#4y%Q1?f1f2O2f4!#<s-!zd$:!s+$;!s+$<f0g00XES2_!#6j%!wc$`fAf5f:O5i2=7__arith!tk$=i2>6__sat2!s6$>i2?!s6%1!s6$?!s<'@4cstr!s4$@i2A2l!sF%A!#<2'!#900Q1p!vt$S2aQ!#8`:ei2B2l!#3^$Bf0!xA$XbS2bQ1uO1S2c!wd$!t$&O2S2d!t9;g00Y;S2eO2S2f!t>=!#5i$f0O1i2C1bi2D1ri2E1ln10212C12D01021112E11125!uY$C!s+$D!sc$Ef0O1Q2bQ1gO1Q1iQ1kQ!#<T+!#<38Q2ef!u5$gQ!#;b>uQ!uV;2e!vi&h!uQB!tl&c!sp?!vC%i!w[?F2n!w[%Ff0O1!v:L5!sTK!tj%Q1Kf4Q!#Fv$Q1Zf2O4!xA-RQ!#FJ-\!#F>$!#?f,!#Ey;ei2G2Hl!t`$G!#83$!#:?$!s+$!|v%2!#Ja&X!#EkBY[S2jQ17f6f5O3!#Gp$!#Ef&Z;S2k!sa$L!tu&F!#6?'lO1S2m!sC$!ub&!s2$!#II%ZYS2nQ1:f0Q1Lf5O1O3g00[FS2oQ17f9O2S2pf6!vn$!uU0!u:%f0f7f3!vM0`!vM$_Q1Bf4!u6+Q!u1%8f7O3S2q!#I~+!vf&2q!#CN&_!#L?%3f5f3!tC3S2rO3!tH$CQ2k!t@$!tF+OQ2l!#HM%!wu&!s7$!#KB&6O2S2sO1S2t!tH/f6!tG'QQ2l!tH%!s{&!v6%2!y-&O3Q!v1%7O2!x]7!s41!tc$!{]$0Q2rO3i2H1o!u/$Hg00[h!#MI%g00\[S2u!#>1&Q!#?A%Qg00]6Q1:!vE%g00]_f4Q1wQ!sR,_O2S2v!sU$_Q1EQ1Gg00_5S2w!s^$S2xO2S2yO2S2zO2Q2uQ!sT,IO2O2S2{g00_SS2|Q2vQ2zQ!su1!#BS/HO1S2}O2S2!#Dy$`<S30!s]$vQ1}p-0Q2vO2Q1J!s1%Q2vO3eO3Q!#Fm=|!t8$_!#C'&_O2Q2yQ2~Q!#Ez8E!#EzEE!sS'!sy$!#Eu&Q22Q1E!#Ep2!#3/$!u^$G!tR'GO2Q2xQ2}Q24g00`bS31!tQ,2wQ2w!tI:31!tC'w!#Ea-Q1:Q1H!t,'H!#E^$S32O<O6f0O4Q2{Q1w!~M&5!#O=$a@S33!zt&8O2S34O1S35O1S36O2S37!x-$!sZ,BQ1CQ!sK%8!~W,!~{&S39!wJ-?!u40?!s='{!#=i$0O2O!#4D$!#K/&3:Q37!t5&!um/!#>M%!#3k'3;!sW'<Q38O1S3=O1S3>O2Q!#K7^23f5f!#IZ%f5O2Q36Q3>Q24Q!#J@K6Q35Q3=!sZ&!s]+3!#W<$CQ3<g00a_S3?Q34Q38!wq&38!wq$<OBQ1I!s%$!x0%I!#?J%>!s=%O3eS3@O<f2O4Q39Q27!w~&9O2S3A!#J{+CQ3AO1S3BO2Q28Q2;Q2>Q2?Q2@Q2:!tb&2jQ2Ag00bCS3Cg00boS3D!#G9$cXS3E!u-&!s%%1cO1O1S3FO1S3GO2S3HQ!sT$Q!sO&FO2S3I!s4&1cO2S3JO3S3KO3g00dAS3LO2Q1YQ2A!#5J$!#J>$Q2FQ!#Ic%!#GPXVQ!#GK-Q!#HD_!#Ib$T!s/'QQ!#I[%!z6,MO3S3NO3Q2Yg00dm!sN$!sK%GO2Q1:O3S3O!t[h!uO%T!#It&3P!#It,ePS3Q!sc83P!#JxBQ2RQ!tq+O7O8O8O8Q2]Q2^!#IK$!#I?$!#I6$!{=$:!s+$;!yM&!#>l'1!#>q%!v<,R!~c&!zD%f2O2S3S!#99'f3O2Q1jf3!#8^%!#IC1!#II1f0!#<:+>O2O1f;f4f5f9O!#B/$=!#Hr$i2I!#I&$0!s6$I!#I0,@i2J3Hl!s?%Ji2K3Hx!s3%K!|d,PQ1:Q1Lf!u8$f4O3Q2k!~\$!sD$J!#>121Bf6!uh/TQ1f!#>@%fQ1BQ3TQ3B!#>-/9!#>-&fQ3T!#>--g00f4S3UQ1ff0O2!#>+%:O2f7f5!#>+B!ta,f6!tQ1f6!#A;2:f9O3S3V!#A;33V!tj+f6!#A;%!tJ6O3i2L1z!xs$Lg00fQQ1af5O2Q1^!ve'af5O3Q3U!s@&S3WO2!s5$!t$$!#JC&!sR%bf7O3!vz99!vz/XQ1nO2S3Y!uR$n!v}$X!y',<O2S3ZO1S3[!w70<!uK'nQ3X!w7/f1!w&&=O2f:f8!w&N9!tY$!tV+!#ax$33Q3ZO1!#E02!w:$=f<O3!tW+f9!v|&!tD6!#Lp$!v8%lf8O3S3\Q1]Q!uu+]!#f>$!s7'Q3YO2S3^!vP&:!vP,Q1tO2S3_!w4'!}[$;!sF/rO2S3`!wA2!#fq-!vr$aQ1BQ1Bf=!wS/b!w?,@O2S3!#bZ$3dO2S3eO2S3f!wE&@!ul&3aQ3b!#dF%3g!w@&AO2!w+>=Q3a!w+%!tR$f=!w+'c!w+:Af@!w++3af=!w+&>f<!#I?33h!#hK%Q1Bf<!v3/!uo$;O2O2S3iQ1h!u0$!uN$j!#gf%!s7&Q!u_%!#hK,=O2!vJ&!#8s,!vG,A!}$'S3l!w['!#g,&>!sa+?!sa7B!sa,m!wv1!#hX%fD!un&2`Q1BfA!#Bg-!w:%n!w:&EO2S3o!w=>AQ2`O2S3pQ1S!su,!w@$!t[%D!sy$!wG7EfD!wG+2`!ug&3fBf@!wG5q!#i~0?!uw+@!uw7C!uw,rQ1]!ts+s!#o4%!s6%Q3pO2S3tQ1OfB!t#&A!s\%u!{m+fC!s@&B!s@%v!vo02a!vo&H!#lH/DO2S3wQ1BfE!vy5x!vy&IO2S3y!vy:!|f%!sj+!vn-H!vn'S3zO2S3{!vt2IfH!{=,wfE!vt&FfD!vt5|!#pb&D!u/&C!u[%}!{0$wQ!t0%~!{0'!s7%Q3{O2S40!{0,E!wT$fF!tv0I!xf,S41!{$3F!sY%G!sY0J!sY/2!w/9L!w/0HO2S43Q1BfI!w//S44O1S45O3S46!w5&MO2S47!ux248!|$2!vc&MfLO3S4!#<m&43!wt$4:O1S4;O3S4<fJfH!vo44=!ze1G!u\%H!u\0K!u\/>Q!#qi&Q46Q4<O3Q!#qa$!uL+!s`-LO2S4?O1S4@O1S4AO2S4BO2S4C!sX0BQ1CQ!sN%D!z=02S4E!#RB@43!sm$}Q1>Q43O2S4FQ4B!s~&!#PN,<Q4DO1S4GO1S4!wK$I!#MRbIf!#K~%fIO2Q4AQ4H!#MRQ4@Q4G!#MR=Q3?Q4?Q4D!uW'D!#MM&O<S4Jf0O4S4KQ4E!#Wa0!x8$!xm$!wF$M!w2$LQ2yO2S4N!#WS$!s<+!#WS%4OQ2|Q4MQ4N!sB,2~O2Q30!s=$M!#W-%4MO!#W-&!s=$!#W-E4L!t7$!u9%L!#W-'!#TU%FO4S4PQ4O!#TX+K!y[0NO2S4QO1S4RO1S4SO2S4T!#TS-K!yX'!sK$U!yX/!#TS$4V!#TS=3:Q4T!sm&!yG1UO1S4WO1S4X!#SpdKfK!yD&KO2Q4SQ4X!yDSRQ4W!yDCQQ4U!w1'U!#Sk13@O<fHO4S4YQ4V!#ST+OO2S4ZO1S4[!#SW+4ZO1O2S4\!#SW4!#uY-Q!#uT-!#R<c!#QH&3MO3S4]!#RJ/S4^!#Pp`Qg00g3S4_!#Pu,4`!sz,\O8S4a!#P'H!s+$<S4b!v&-?Q3;f1O!#N&%f2f1O3!#qz&S4c!#q}:S4df0Q!#q{'PO2S4efQfDfH!#Ob&S4fi2M!#O_$4!s9$Mi2N!s6%3!s6$N!s<%!#Oo$!#Oh$!#Oa$i2O2l!sJ%O!ti&<Q!#9;'2aQ!#8g:gO3ei2P2l!#_Q$P!#ou&4>O1S4h!#8T-!sg%O3S4i!#47/!#76$j!#89%!#4,$k!#4,%!s<'!#4,&lQ2|Q4jQ4k!sB,!#4,'j!s:$!#4,$j!#4,+jQ4j!#4,F3!s%$F!#3}0EO4S4mQ4l!#3}+J!#3}/MO2S4nO1S4oO1S4pO2S4q!#3}-J!#3}&!sK$r!#3}5s!#3}Aq!sm&!#3}0rO1S4tO1S4u!#3}dJfJ!#3}%JO2Q4pQ4u!#3}RoQ4t!#3}BnQ4r!#3}&r!#3}6GO4S4vQ4sQ27!#7O%w!y='UO2S4x!#`G54bQ!|'1OO2S4yfPfCfG!|',z!{i->!s2-!{o0!{c6f!{c<{!#y9/!#u@:i2Q2b!#YY$Q!s+$!#ut$A!|9'3}O1S4|Q3~Q40Q!#E%'4!tX5g!tX<}O3f1Q!#BT$4iQ!#>+$!#;u$!#7l$4[Q!#7J6Q4f!v4G!s+$PS4~!v=6h!tc;5!#y}'!ua%!~l%4iQ!|^%!xU%4wQ!xB9z!t`-?!s2-!tf0S51!t`6i!t`<2!t`'!#zgD!wq/5!sTPB!xG+rO1S53Q3sQ3tQ!#N:'!#N%2fQ3xQ!#MG3!#L2%3}!y-<!z],6Q!#Iw354Q!#I'%!#HY/7Q4<O3S55Q!x:-54Q4g!wr7!s['!#7`'56Q!w8-54Q!{i,F!vBV!{[>54Q!{;056!{;U!ySB!s+$A!uD/!zp,B!u|-56!zpO!t=%!#eH/!tC/!t=02O3ei2R2n!#rN$R!vaP!{%~!$-T+3iO1S57Q3jQ3kQ!#ZO'!#Yu12gQ3nQ!#YE3!#X'%3r!{hCh!{hah!{h98!{h-!#i5$IQ1!#i5&!#SB$NO2S59!#S$/NfMO3S5:!#S$$f0!#Tk%3!$%$%L!sq%Q1@!sr,!sh+!s\$f0!sU01}!tx$!sF$!#S~%@!sG$2Q1VfIf!$+i$gZfIO1O6Q43f@O6!t#'8!}O:56Q1wQ2bQ4C!#BM%EO1S5;g00h<Q!#S='4IO2Q4JO3f0O4S5<Q5;!|NG!#F',!#I25BQ1>!s+'DQ1>f3O2f3Q!$?h%O4f1Q2EO4S5=!#I[Ag00heS5>!#HrVQ2R!#tG3!$?4$5O2S5?Q3MO3O3!#I6&5@O6S5A!#J7a!tC,4]Q5?!t,-B!t$,!$>}85O6S5C!#sZJi2S4__x!yY%S!s+$<!w[1!$=c'3RO2O2S5DQ2_!#Jb%5EQ1jf!#a~&1!#h~,5Ff3!sU%Gf5!$>4?S!$>:&Q2_Q!#b]'TO2O1S5HQ4efQf7f!vt$!#5A$=S5!#58$!#6sFR!#5\+8!#99}8!#99\!w4,2jQ2AQ3C!#}n0!#~9%2S5Kg00iIS5L!#~b$j2!s-&S!w;+MQ3JO3O3Q!#~&[!|2;ZO6S5N!z:+!#QLP!#QI-f0f!ty$O!y\-PQ!#QC<!y-%!xt$<!#Q6,5Q!xqL!#<f,8!#<f<!#4aKQ!z<&!#FFAi2T2n!$En$T!tO0!#DG'!#<r~!#<D$!#D?Di!#;U`i!#;U8R!#D?055!{tW!#8_5!#86CQ5@!#6wB!{G:5BO6S5S!sd+!#6@L!#68;5DQ5G!{L-T!#5_HQ!#5=+U!yy-!{JLR!#=_,!{J[!u>0!#4E2I!s/&5K!#3tA!wuE!$0OE5?!#;A'V!xJD!#<eC!#_D,!xP%!xRb3S!#;G&f1!$D=$2!x`-W!wZ$>f3f2O3S5Xf6!$0A@!#;V4!#;G&4f7fHO!tn%!$0G$!#SMFT!y+0{!#4#XE!#;CCR!#MV]!{J&!uDGB!uD/5!$PG1!#7nV!u\%M!tC-!#c57U2n!#c5$U!tO0!#7n'T!vmP!#N8~!#N8Ki2V1E!sY$Vf!#N=&\O1Q3]Q3^Q!$-@'!$-%13fQ3g!$'c6Q!$'c%3i!#N|A1qQ3n!$$+6!#O#LaQ3x!#|x6!#:SLa!#gG'!#:V2Y!#:V+g00k1Q1JQ25Q33Q45O1S5ZQ4;O3S5[!~6%Q1Bg00k\S5\Q1@Q44O2S5]!#G'-^Q!sA&:O2S5_!#g>$!#c9%JQ25O1Q1C!ss%O1!#cU$g00l9!t-'Cf1!sI$f0!#6W$JQ25f1f0O3g00lV!$HQ%!#I3$!$HQ%Q5ZQ5^!#dLB5Q5]Q24Q1>!#eO,U!#eI/CQ1>!u5%f0!$jG'5`g00m9S5aQ44Q44!#e8&4!#e8$Q4;Q5_!t#D5`Q5aQ4:Q4:!sg':!sg'!#3@8g00mfS5!$i8$!$$H&LO2fMO2S5cO2g00nHS5dQ2uQ1jQ1@Q5c!}e&!u<&!s7$S5eQ5cO3!#lb$1?Q5cQ1@!sO,eQ1@O3O2O2!s[&!t;+MO2fN!#jh$>Q!tW2NO2Q1BfO!$%v/5fO2Q!t_0f!t_3fO2S5gQ5f!t_/f!t_0g!t_64yQ1BfP!$#~0!w8$!#=^5!#B/0!#K'<33Q3GO1S5hO1O2!#=y&L!s+$M!sM&5hO2S5iO3Q3KO3S5j!#>:&!s{25i!#>a,!so2IO3Q3JO3S5k!#>z+!sf55k!sB45j!#?O1!s$%!#V,2Ef1!#V2/4!#V20O4!#V&DnbS5l!#>~7!$I'9!#T996O6!$ICC4_g00oFS5!$KQ$O!s+$P!%&k+O2S5nQ3NO3S5o!$Ik'!tW<!t<?5oQ2YQ2V!$LL'!tiD!sS,!tC$!#B]B!vRQ!#D&BRQ!v2%5nQ2QO3S5p!u/I!#Z;$3!#7''qQ4_Q!sc+!vZ[p!vZ2!x`97O6!vHG!t9@3NQ2YQ5n!$Q;3!s[?4]!u\$q!u\'!#FYQi2W4__x!#9:$W!s+$<i2X4__p!#8I$X!#3Q55dQ2uf4!#4Y$f0Q1Vf3Q3RO2S5r!#5$-r!#5$,!$rs$!#5#%!#5s,1Vf4f3O2S5s!sQ+2Q5s!sn/s!sn$f6!#5E$?Q!$gW$!#5[&!$L?$J!xq$lf4!%1g0!#H:?W!#H@$!s+$Xf0!tL&6!tw$!tm+!#89%TO2S5tQ1BfU!#6~15tfUf6f4f5f7fHO9!w1$=i2Y!$%L$6!s6$Yi2Z!s6%!#Bn$Z!s<'[2z!$%~$[i2\2H!s2%\i2]2z!#ES$]i2^2H!s2%!xA%!#GH4OO4Q5[g00oi!#@F%!$<&%L!#}m%!$A>/1S5uQ25!#AS&TQ17fN!$=q/J!#:v$K!$Aw2!#i</OfNO3f0!#hV'5!#hV/5:Q5u!#hQ$!tY&!#i\$f0O6i2_1H!u/$_!tS&5Y!#Qs,Pf!#wq/!#gzh!#VAE!#PSC!#eZ-!#Pu9^!#W,Y4`O6S5v!#Q[/S5wO8S5x!#W7dEQ5GQ1?Q3R!|y%y!{Q&4f3O3!#Qn'f7!#Qv&z!s/'{!#QhT7f@fDfHO8S5|!{q%!s+$!#OOFF!#M~+YQ!$%0I!s_$!#Lz-A!#QmCYQ!$$Z[!$8~^!#dt,!yT]!y8,2\O8S5}!y3P!y,-5PQ1?Q5Ff2O2S5~Q5X!xv,!#]E%S6!#6C@!#ey0DfHO6S6!%&@$=S62!xeGS6!#5/$P!xh/!$'[;!#U9L!tL&!$'aB6!#6m$R!tL0!$'G~!$'G1!$'?H!#RT`f!#RT:65!$'E5!sP%!$'H$66!#f=~!#f=R!#ey,x!#eygTQ!#55HQ!#4vS!{4,65!#|L7}!w0+O2S67!sS-!#tWz65!#5K0!x[-!$0H'68!x^&!{}&A!u=/!#pN868!}K&!}~&T!sY0!#oX~!#oX'!$,LV!$,DH!#]F`h!}pdh!}p<9!}p1!}_Z!$L`TZ!#@lZ^O6S6:!}x,!#:U\OQ5~!#:H'Q!#:@BQ!#:-+;!s/$!#:-C<!s/$!}x-9!$/F9!{a+!#:-G;!tF-!#:-=!#3j$R!tL0!~q|9!~q-!#43+9!~IC!#HX~!#HXl!z+/wO8S6>!#Gmi5y!z=,!#GO'6?!#9@x!#6N,9!$#$~!$#$Y!#56`i!#56;@!#569!|-&!#:7,@!#{;9!#:7+<!vg3@!#uh|6@!#<T0!#<@'!#Ax~!#AxU!{sgDQ5TQ!{^{B!wu/!#xA8!#4>[!#i&:3H!$$ec!$$8f!#P5,!wm%!$$8d5WQ1?f2f3!$$3,Q1?!#^m$!s9/JQ1>f5!%/s$!#Os&8!xP2!s+5!$$UI!#P1$9!xx-!#|pA!s+$U!xx0!#|j~!#|j~!sT+Vf0O1i2`1e!sY5`!sY4!#6-/!%0:'5!#y`,6AQ!%lA$SQ1aQ1BQ6A!%?9$2O2S6B!#`l%8!#`l&aQ6!$~%%S6C!s~&3WQ2pf6f4!#7-2!#7~1!tT-f5!tD1f5!$B_'!#aS%9f8O3S6D!$~K&O!${o&6!%%5&!%36$O1O3!tJ7S6EO3e!#bm$!%P>&2f0!$K='!t[%6BQ!u=+!%M[$4!%Pk'!uKI!t5$i2a3Ewa!w:$ai2b2Hx!s2$b!%Qy-Q!%Qt,4O!%Nd+8O2f!xr%!t$0!x\$1S6FQ2mf6f2O4f5Q6FQ2lf2!$e~+3!$e~%2sO1S6GO1S6HO2S6I!$et-3Q1BQ2t!$el46J!$el@6I!se&!$el/2tO1S6KO1S6L!$eld3f!$zR%f3O2Q6HQ6L!$elQ6GQ6K!$$FA2s!uw$!%Lf$t!$el60O4S6MQ6J!$rk+7O2S6NO1S6OQ!$rk'6N!|F%P!#Ht51!#M'5DQ1>f1O2!#8IB!%C++!$:;F4]!#qf'!#8'@!xI'@f0!x~&@Q5F!%kv/:f0f9f7O!#^1$!%AT%!s+$!$[$5Q!vB%6OQ!ux<!$SV;Ef1!#|=+!$uth!s/%5q!$Rj%Q2YQ!%Gk5!sqE4]Q5q!sf2!%FZP!|x$0!vz$!}2-!#dO%!s8$!#;64f0Q3[f9f5O3!wBGO5O6g010E!#5&%3O1g010j!s5$!~:%g011!v$$g011if3O1!#5H+!%ap,!#6b$7f6O3S6Q!%a|?!#7=&6Q!#714Q!%b1>!v=$!%b';i2c2IH!s2$c!s+$!%^k%f0O5!s6%o").
Qed.

Lemma bytes_at_write_same : forall m a bs,
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  bytes_at (write_to_mem m (wa a) bs) a bs.
Proof.
  intros m a bs Ha Hl. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite write_to_mem_spec by lia.
  rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (a + Z.of_nat i)); destruct (Z.ltb_spec0 (a + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb]; try (exfalso; lia).
  replace (Z.to_nat (a + Z.of_nat i - a)) with i by lia.
  destruct (nth_error bs i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
Qed.

Lemma bytes_at_write_other : forall m a bs c cs,
  bytes_at m c cs ->
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  (c + Z.of_nat (length cs) <= a \/ a + Z.of_nat (length bs) <= c)%Z ->
  bytes_at (write_to_mem m (wa a) bs) c cs.
Proof.
  intros m a bs c cs (Hc & Hcl & H) Ha Hal Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite write_to_mem_spec by lia. rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb]; try (exfalso; lia);
  apply H; exact Hi.
Qed.

Definition upd_bytes (cs : list byte) (k : nat) (bs : list byte) : list byte :=
  firstn k cs ++ bs ++ skipn (k + length bs) cs.

Lemma upd_bytes_length : forall cs k bs, (k + length bs <= length cs)%nat ->
  length (upd_bytes cs k bs) = length cs.
Proof.
  intros. unfold upd_bytes. rewrite !app_length, firstn_length, skipn_length. lia.
Qed.

Lemma upd_bytes_nth : forall cs k bs i, (k + length bs <= length cs)%nat -> (i < length cs)%nat ->
  nth_error (upd_bytes cs k bs) i =
    if (Nat.leb k i && Nat.ltb i (k + length bs))%bool then nth_error bs (i - k) else nth_error cs i.
Proof.
  intros cs k bs i Hk Hi. unfold upd_bytes.
  destruct (Nat.leb_spec0 k i); destruct (Nat.ltb_spec0 i (k + length bs)); cbn [andb].
  - rewrite nth_error_app2 by (rewrite firstn_length; lia).
    rewrite firstn_length. replace (Nat.min k (length cs)) with k by lia.
    rewrite nth_error_app1 by lia. reflexivity.
  - rewrite nth_error_app2 by (rewrite firstn_length; lia).
    rewrite firstn_length. replace (Nat.min k (length cs)) with k by lia.
    rewrite nth_error_app2 by lia.
    rewrite nth_error_skipn. f_equal. lia.
  - rewrite nth_error_app1 by (rewrite firstn_length; lia).
    rewrite nth_error_firstn. destruct (Nat.ltb_spec0 i k); [reflexivity| exfalso; lia].
  - rewrite nth_error_app1 by (rewrite firstn_length; lia).
    rewrite nth_error_firstn. destruct (Nat.ltb_spec0 i k); [reflexivity| exfalso; lia].
Qed.

Lemma nth_error_write : forall m a bs c cs i,
  bytes_at m c cs ->
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  (i < length cs)%nat ->
  mrd (write_to_mem m (wa a) bs) (wa (c + Z.of_nat i)) =
    if (Z.leb a (c + Z.of_nat i) && Z.ltb (c + Z.of_nat i) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (c + Z.of_nat i - a))
    else nth_error cs i.
Proof.
  intros m a bs c cs i (Hc & Hcl & H) Ha Hal Hi. unfold mrd. rewrite write_to_mem_spec by lia.
  rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb];
  try (apply H; exact Hi).
  destruct (nth_error bs _) eqn:E2; [reflexivity|]. apply nth_error_None in E2. lia.
Qed.

Lemma bytes_at_write_inside : forall m c cs (k : Z) bs,
  bytes_at m c cs ->
  (0 <= k)%Z -> (Z.to_nat k + length bs <= length cs)%nat ->
  bytes_at (write_to_mem m (wa (c + k)) bs) c (upd_bytes cs (Z.to_nat k) bs).
Proof.
  intros m c cs k bs Hat Hk Hkl. pose proof Hat as (Hc & Hcl & H).
  split; [lia|]. split. { rewrite upd_bytes_length by lia. lia. }
  intros i Hi. rewrite upd_bytes_length in Hi by lia.
  rewrite (nth_error_write m (c + k) bs c cs i Hat) by lia.
  rewrite upd_bytes_nth by lia.
  destruct (Z.leb_spec0 (c + k) (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (c + k + Z.of_nat (length bs)));
  destruct (Nat.leb_spec0 (Z.to_nat k) i); destruct (Nat.ltb_spec0 i (Z.to_nat k + length bs)); cbn [andb]; try (exfalso; lia); try reflexivity.
  f_equal. lia.
Qed.

Lemma wview_write_mono : forall m a bs x,
  wview segs m x <> None -> wview segs (write_to_mem m a bs) x <> None.
Proof.
  intros m a bs. revert m a. induction bs as [|b bs IH]; intros m a x H; cbn; [exact H|].
  apply IH. unfold wview in *. destruct (bv_eqb x a); [discriminate|]. exact H.
Qed.

Lemma wr_at_write : forall m a n c bs,
  wr_at m a n -> wr_at (write_to_mem m c bs) a n.
Proof.
  intros m a n c bs (Ha & Hn & H). split; [lia|]. split; [lia|].
  intros i Hi. apply wview_write_mono. apply H. lia.
Qed.

Lemma write_to_mem_some : forall bs m (a : word) x b,
  write_to_mem m a bs x = Some b ->
  m x = Some b \/ (exists i, (i < length bs)%nat /\ x = wa (bv_unsigned a + Z.of_nat i)).
Proof.
  induction bs as [|b0 bs IH]; intros m a x b H; cbn in H.
  - left; exact H.
  - destruct (IH _ _ _ _ H) as [H1 | (i & Hi & Hx)].
    + destruct (bv_eqb x a) eqn:E.
      * right. exists 0%nat. split; [cbn; lia|]. unfold bv_eqb in E. apply Z.eqb_eq in E.
        apply bv_eq. rewrite wa_unsigned. 2:{ pose proof (bv_unsigned_in_range 64 a); unfold bv_modulus in *; cbn [Z.of_nat]; lia. }
        cbn [Z.of_nat]. lia.
      * left; exact H1.
    + right. exists (S i). split; [cbn; lia|]. rewrite Hx. unfold wa. apply bv_eq.
      rewrite !Z_to_bv_unsigned, bv_add_unsigned. change (bv_unsigned (1:word)) with 1%Z.
      unfold bv_wrap. rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma store_ok_wview : forall m a j i, store_ok segs m a j = true -> (i < j)%nat ->
  wview segs m (wa (bv_unsigned a + Z.of_nat i)) <> None.
Proof.
  intros m a j. revert a. induction j as [|j IH]; intros a i Hs Hi; [lia|].
  cbn [store_ok] in Hs. destruct (wview segs m a) eqn:E; [|discriminate].
  destruct i as [|i].
  - replace (wa (bv_unsigned a + Z.of_nat 0)) with a. { rewrite E. discriminate. }
    unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. cbn [Z.of_nat]. rewrite Z.add_0_r, bv_wrap_small; [reflexivity|apply bv_unsigned_in_range].
  - specialize (IH (a + 1) i Hs ltac:(lia)).
    replace (wa (bv_unsigned a + Z.of_nat (S i))) with (wa (bv_unsigned (a + 1) + Z.of_nat i)); [exact IH|].
    unfold wa. apply bv_eq. rewrite !Z_to_bv_unsigned, bv_add_unsigned. change (bv_unsigned (1:word)) with 1%Z.
    unfold bv_wrap. rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma wview_not_ro : forall m a, wview segs m a <> None -> m a = None -> ro_addr a = false.
Proof.
  intros m a H Hm. unfold wview, ro_addr in *. rewrite Hm in H.
  destruct (find_segment segs (bv_unsigned a) 1) as [seg|]; [|reflexivity].
  destruct (seg_writable seg); [reflexivity|]. exfalso; apply H; reflexivity.
Qed.

Lemma mem_inv_store : forall m a bs,
  mem_inv m -> store_ok segs m a (length bs) = true -> mem_inv (write_to_mem m a bs).
Proof.
  intros m a bs Hinv Hok. apply mem_inv_intro; [intros x; exact (mem_inv_seg_below _ _ Hinv)|]. intros x b Hx.
  destruct (write_to_mem_some _ _ _ _ _ Hx) as [H | (i & Hi & ->)].
  - exact (conj (mem_inv_ro _ _ _ Hinv H) (mem_inv_ov_below _ _ _ Hinv H)).
  - pose proof (store_ok_wview _ _ _ _ Hok Hi) as W.
    destruct (m (wa (bv_unsigned a + Z.of_nat i))) eqn:E.
    + exact (conj (mem_inv_ro _ _ _ Hinv E) (mem_inv_ov_below _ _ _ Hinv E)).
    + split; [exact (wview_not_ro _ _ W E)|].
      apply (mem_inv_seg_below _ _ Hinv). unfold wview, seg_addr in *. rewrite E in W.
      destruct (find_segment segs (bv_unsigned (wa (bv_unsigned a + Z.of_nat i))) 1); [reflexivity|].
      exfalso; apply W; reflexivity.
Qed.

Lemma wview_below : forall m a, mem_inv m -> wview segs m a <> None -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a Hinv W. destruct (m a) eqn:E.
  - exact (mem_inv_ov_below _ _ _ Hinv E).
  - apply (mem_inv_seg_below _ _ Hinv). unfold wview, seg_addr in *. rewrite E in W.
    destruct (find_segment segs (bv_unsigned a) 1); [reflexivity|]. exfalso; apply W; reflexivity.
Qed.

Lemma mrd_below : forall m a b, mem_inv m -> mrd m a = Some b -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a b Hinv H. unfold mrd in H. destruct (m a) eqn:E.
  - exact (mem_inv_ov_below _ _ _ Hinv E).
  - apply (mem_inv_seg_below _ _ Hinv). unfold seg_addr. unfold seg_rom, memory_read in H. cbn [Z.of_N] in H.
    destruct (find_segment segs (bv_unsigned a) 1); [reflexivity|discriminate].
Qed.

Lemma bytes_at_below : forall m a bs,
  mem_inv m -> bytes_at m a bs -> bs <> [] -> (a + Z.of_nat (length bs) <= UTOP)%Z.
Proof.
  intros m a bs Hinv (Ha & Hl & H) Hne.
  destruct bs as [|b0 bs'] using rev_ind; [congruence|].
  rewrite length_app in *. cbn [length] in *.
  specialize (H (length bs') ltac:(lia)).
  rewrite nth_error_app2 in H by lia. rewrite Nat.sub_diag in H. cbn [nth_error] in H.
  pose proof (mrd_below _ _ _ Hinv H) as B. rewrite wa_unsigned in B by lia. lia.
Qed.

Lemma wr_at_below : forall m a n,
  mem_inv m -> wr_at m a n -> (0 < n)%Z -> (a + n <= UTOP)%Z.
Proof.
  intros m a n Hinv (Ha & Hl & H) Hn.
  specialize (H (n - 1)%Z ltac:(lia)).
  pose proof (wview_below _ _ Hinv H) as B. rewrite wa_unsigned in B by lia. lia.
Qed.

Definition ro_byte (a : Z) (b : byte) : Prop :=
  seg_rom segs (wa a) = Some b /\ ro_addr (wa a) = true.

Lemma mem_inv_ro_read : forall m a b,
  mem_inv m -> ro_byte a b -> mrd m (wa a) = Some b.
Proof.
  intros m a b Hinv [Hro Hnw]. unfold mrd. destruct (m (wa a)) eqn:E.
  - exfalso. pose proof (mem_inv_ro _ _ _ Hinv E). congruence.
  - exact Hro.
Qed.

Fixpoint ro_bytes (a : Z) (bs : list byte) : Prop :=
  match bs with
  | [] => True
  | b :: bs' => ro_byte a b /\ ro_bytes (a + 1) bs'
  end.

Lemma ro_bytes_nth : forall bs a i b, ro_bytes a bs -> nth_error bs i = Some b -> ro_byte (a + Z.of_nat i) b.
Proof.
  induction bs as [|x bs IH]; intros a i b H Hn; [destruct i; discriminate|].
  destruct H as [H1 H2]. destruct i as [|i]; cbn in Hn.
  - inversion Hn; subst. rewrite Z.add_0_r. exact H1.
  - replace (a + Z.of_nat (S i))%Z with (a + 1 + Z.of_nat i)%Z by lia. apply IH; assumption.
Qed.

Lemma ro_bytes_at : forall m a bs,
  mem_inv m -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  ro_bytes a bs -> bytes_at m a bs.
Proof.
  intros m a bs Hinv Ha Hl H. split; [lia|]. split; [lia|].
  intros i Hi. destruct (nth_error bs i) eqn:E. 2:{ apply nth_error_None in E; lia. }
  apply mem_inv_ro_read; [assumption|]. eapply ro_bytes_nth; eassumption.
Qed.

Lemma bytes_at_app : forall m a bs1 bs2,
  bytes_at m a (bs1 ++ bs2) <-> bytes_at m a bs1 /\ bytes_at m (a + Z.of_nat (length bs1)) bs2.
Proof.
  intros m a bs1 bs2. unfold bytes_at. rewrite app_length. split.
  - intros (Ha & Hl & H). repeat split; try lia.
    + intros i Hi. rewrite (H i) by lia. rewrite nth_error_app1 by lia. reflexivity.
    + intros i Hi. replace (a + Z.of_nat (length bs1) + Z.of_nat i)%Z with (a + Z.of_nat (length bs1 + i))%Z by lia.
      rewrite (H (length bs1 + i)%nat) by lia. rewrite nth_error_app2 by lia. f_equal. lia.
  - intros ((Ha & Hl1 & H1) & (Ha2 & Hl2 & H2)). repeat split; try lia.
    intros i Hi. destruct (Nat.ltb_spec0 i (length bs1)).
    + rewrite nth_error_app1 by lia. apply H1. lia.
    + rewrite nth_error_app2 by lia. rewrite <- (H2 (i - length bs1)%nat) by lia. f_equal. f_equal. lia.
Qed.

Lemma bytes_at_nil : forall m a, (0 <= a <= 2^64)%Z -> bytes_at m a [].
Proof. intros. split; [lia|]. split; [cbn; lia|]. intros i Hi; cbn in Hi; lia. Qed.

Lemma bytes_at_bound : forall m a bs, bytes_at m a bs -> (0 <= a /\ a + Z.of_nat (length bs) <= 2^64)%Z.
Proof. intros m a bs (Ha & Hl & _). lia. Qed.

Lemma bytes_at_ext : forall m a bs bs', bytes_at m a bs -> bs = bs' -> bytes_at m a bs'.
Proof. intros; subst; assumption. Qed.

End WithSegs.

Definition le8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition le4 (v : word) : list byte := Z_to_le_bytes 4 (bv_unsigned v).
Definition le2 (v : word) : list byte := Z_to_le_bytes 2 (bv_unsigned v).
Definition le1 (v : word) : list byte := Z_to_le_bytes 1 (bv_unsigned v).

Lemma length_Z_to_le_bytes : forall n z, length (Z_to_le_bytes n z) = n.
Proof. induction n; intros; cbn; [reflexivity| now rewrite IHn]. Qed.
Lemma length_le8 : forall v, length (le8 v) = 8%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le4 : forall v, length (le4 v) = 4%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le2 : forall v, length (le2 v) = 2%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le1 : forall v, length (le1 v) = 1%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.

Lemma bytes_le_to_Z_to_le_bytes : forall n z, (0 <= z)%Z ->
  bytes_le_to_Z (Z_to_le_bytes n z) = (z mod 2 ^ (8 * Z.of_nat n))%Z.
Proof.
  induction n as [|n IH]; intros z Hz.
  - cbn. rewrite Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH by (apply Z.shiftr_nonneg; lia).
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 z) with (z mod 2^8)%Z.
    set (w := (8 * Z.of_nat (S n))%Z). set (w' := (8 * Z.of_nat n)%Z).
    assert (Hw : (w = w' + 8)%Z) by lia. assert (Hw' : (0 <= w')%Z) by lia.
    apply Z.bits_inj'. intros k Hk.
    rewrite Z.lor_spec, Z.shiftl_spec by lia.
    rewrite <- !Z.land_ones by lia. rewrite !Z.land_spec.
    destruct (Z.ltb_spec0 k 8).
    + rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite (Z.ones_spec_low 8) by lia.
      rewrite (Z.ones_spec_low w) by lia. rewrite orb_false_r. reflexivity.
    + rewrite (Z.ones_spec_high 8) by lia. rewrite andb_false_r. rewrite orb_false_l.
      rewrite Z.shiftr_spec by lia. replace (k - 8 + 8)%Z with k by lia.
      destruct (Z.ltb_spec0 k w).
      * rewrite !Z.ones_spec_low by lia. reflexivity.
      * rewrite !Z.ones_spec_high by lia. reflexivity.
Qed.

Lemma le_bytes_to_word_le8 : forall v : word, le_bytes_to_word (le8 v) = v.
Proof.
  intros v. unfold le_bytes_to_word, le8, word_to_le_bytes.
  rewrite bytes_le_to_Z_to_le_bytes by (apply bv_unsigned_in_range).
  apply bv_eq. rewrite Z_to_bv_unsigned. change (8 * Z.of_nat 8)%Z with 64%Z.
  pose proof (bv_unsigned_in_range 64 v) as Hr. unfold bv_modulus in Hr.
  rewrite Z.mod_small by lia. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma bytes_le_to_Z_le4 : forall v : word, bytes_le_to_Z (le4 v) = (bv_unsigned v mod 2^32)%Z.
Proof. intros. unfold le4. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.
Lemma bytes_le_to_Z_le2 : forall v : word, bytes_le_to_Z (le2 v) = (bv_unsigned v mod 2^16)%Z.
Proof. intros. unfold le2. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.
Lemma bytes_le_to_Z_le1 : forall v : word, bytes_le_to_Z (le1 v) = (bv_unsigned v mod 2^8)%Z.
Proof. intros. unfold le1. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.

Lemma Z_to_bv8_mod : forall x y, (x mod 2^8 = y mod 2^8)%Z -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros. apply bv_eq. rewrite !Z_to_bv_unsigned. change (bv_wrap 8 ?a) with (a mod 2^8)%Z. exact H. Qed.

Lemma shiftr_mod_mod8 : forall z k w, (0 <= k)%Z -> (k + 8 <= w)%Z ->
  (Z.shiftr (z mod 2^w) k mod 2^8 = Z.shiftr z k mod 2^8)%Z.
Proof.
  intros z k w Hk Hw. apply Z.bits_inj'. intros i Hi.
  rewrite <- !Z.land_ones by lia. rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  rewrite Z.land_spec.
  destruct (Z.ltb_spec0 i 8).
  - rewrite !Z.ones_spec_low by lia. rewrite !andb_true_r. reflexivity.
  - rewrite (Z.ones_spec_high 8) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma mod_mod8_of_modw : forall z w, (8 <= w)%Z -> ((z mod 2^w) mod 2^8 = z mod 2^8)%Z.
Proof.
  intros z w Hw. pose proof (shiftr_mod_mod8 z 0 w ltac:(lia) ltac:(lia)) as H.
  rewrite !Z.shiftr_0_r in H. exact H.
Qed.

Lemma Z_to_le_bytes_mod : forall n z w, (8 * Z.of_nat n <= w)%Z ->
  Z_to_le_bytes n (z mod 2^w) = Z_to_le_bytes n z.
Proof.
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "##v$p%1p%2p%3p'2g00FPS10g013;Q10g003_S11Q11g004=S12g013\S13g0071S14g001QS15Q!s%$g0026S16O1O1O1S17O1S18g005TS19f2O1O2f0O2g007OS1:g0000S1;g000Pg0013Q!sZ%<O1S1=O1S1>g0149S1?f3g0156S1@f2g006TS1AQ14!tG$!t?$S1Bf1O2O2S1CO2Q1?f3f2O2O3pB1000i201wpB1120i211z!s1$1S1Di221npB0122Q!ub$Q12Q13Q18Q19g00?]S1E!u0-CdS1FQ1>Q1?Q1E!t1$2i232Hw!sk$3!s+$0!s+$1Q10Q1D!s}8a@S1Gf3!vI$!t%&15VS1H!t%$>g00Y[S1IQ1=g0163S1JQ1<Q1CO2S1KO2Q!sA$Q!s<$f!uk$L!uk%4g016YS1MQ1CQ18O2S1N!s@&Q1Mf2!s:&OO2Q1H!si$>Q1>!vB%S1P!s~%O1S1QQ1QQ1KQ1LQ1F!sO$P!sL%Q1Q!t|$79Q1Cf2g018Pf2f1g00B:S1R!u_/Q1Gf4!wd%SO2S1Tf1O2!sG+g0057S1UQ19f4O1!x=$6O!x3$f1O2S1Vg00BaS1W!va-1f0i241x!w$$4!s9%!z`%CFQ12f1f0O2O1i251y!sJ$5!sP%S1XQ1T!th'1f0!sg'1Q1Uf0!tK,S1Y!sX'Z!th&O1S1[O1S1\!xq$D>S1]!ta'!s%/3!t#1!s183!sS'F!u+%Dd!u7+EGQ13!u7&4O2i261m!s]$6!z^%S1^!u3$8!sc%!x9&_Q1SQ1\g00EkS1`!z2$!t`+9!s%$!tX90!sm'9f0O1O2!ul'a!w|&Q1[Q!sv&!sy+G!sy'Zg00a_S1bf4!x,+!st'4!x2$<O<OBf1f!s?&!}S$<f0O4S1cQ!xI$FoS1df5O1Q12g004YS1eQ19f5!wM%f!tC'Ig00JCS1gg00bCS1hg00boS1i!vU$19k!s-%:T!v3'g00cXS1j!u%'GQ!}y$1S1kO2O3S1lQ!sc$Q!sI,!~A$S1m!s9'EO2O3O3g00dAS1n!sz$>7S1oQ1gO1O3S1pQ1;!s3$g00JoS1q!x3%KkS1rQ11!}L%s!{~$KMS1tQ11O1O4S1ug00LIS1v!s8$g00LgS1wg00MKS1x!s;'N6S1yg00NUS1zQ1zg00O5S1{g00OUS1|Q!sQ&Q1yQ!sG$Q!sB$P9S1}!tX%S6S1~!uC$eO2S20g00T[S21g00PdS!#5E%!#6=%2S23O4g00SYS24O7S25g00T9S26Q1zO1Q1w!t?7Q!tV9Q!tQ&1;=S27!t6$~!wb'S28g00RSS29Q11Q23!sB'!}6+2:O3O3S2;Q21Q!tu&6O2S2<O4Q!tk%=Q!tf+!tO>Q28!si$!s^'O8O8g00Uf!sY,{O2S2>g00VHf0f2Q1Fg00::S2?g00A;S2@O2Q1:Q!s6$W:f0f2O2Q2@O3dg00W!za%ef1O3O4S2Ai274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!}0$:i2;4__x!}>%;!{c'2!t-%2S2B!#6X,Uf2!#6,32C!sG$8f2O2!#7Q$!s++12:!s+$;f0Q19f7O1f4f1f2O4i2<7__arith!tb$<i2=4cstr!s4$=i2>3Hw0!s3$>O3O3!v`$Z;S2D!xP&`S2EQ1CQ1AQ1B!xP&FO!w|%:!#;n$f5f0O2S2G!s2$Q1Mf3!sO$!#=4$0121Q!su$Q2Ef2Q!sd5Q2EQ1@f3!t2%!#<a$!sM$O2Q2G!sj+1cQ1VQ!#3X&!wa%!}e%!}`'Q!}P%1O2Q!}4&!yVB!za%8g00oFS2H!s4$<Q28O3S2I!~|$g3S2J!yy,Q2>Q2A!xm%!xa%!xX%!xP%!uM'1Q1U!#;F$=ZS2Kf0!v,&f0O3!wt%f0f4O1!wX%!wP%!wI%!se/Q2Kf1!s`'1O3!sB3!#>&%2LO2S2Mf2O3g01<!#>0$:Q1>O1S2Ng01=7!s3$Q1?f6!w1&4!w1&3O2S2OO2S2P!w7$S2Q!#?3$!sO2!tC,!xH%S2RO2S2SO2S2TO2S2U!se&VO2g01=gS2W!#9L&>!#Bi%2X!te$0O1g01>bS2Y!sE%!uM%O1Q2NO4S2ZQ1?g01?IS2[Q10Q2X!#@K%2\Q2Y!s8%!so'Q2ZO4S2]g01@6S2^Q2\Q!s4%lS2_!sR&2ZQ2_!t9&!v-$AcS2`!v1$O4O4O3Q1?O4f6g01BRS2aQ10f6O2Q2QQ2VQ2[!}_'1i2?1b!uC$?i2@1a!s1$@S2bQ!uA&1Q11!sF%!uJ,!s@+!s7&!s-&O4S2cO4S2dQ2^Q2bQ2d!tt'!sl-2c!s;-!sx'`!sg+eO4S2fO3Q2EQ2PQ2UQ2W!tW<cQ1@!uD/!sF%!vz'gQ!tX&!s/%fO3Q1@O4f4Q2aQ11f4O2Q2OQ2T!t145!t10A!t145!t1'h!vE4!sa/O4S2i!tP$hQ2i!v&45!v&$e!wu%AO4Q1B!th%Q1BO2f3Q2Sg01C>!vH-g01Ci!t,&Sf3f0O6O;O;Q2F!s%$!sc$2FO2O:O;!{Y'f4!{-&jO2S2kQ2k!sO$>Q2kO2O9i2A5lemma!~M$Af0!#5-%13Q2F!|8&!}E%lO2S2m!t\'>!|a0f0!#55,k!#5y11U!#5a$!tU%n!t%'@Q2E!s<+oQ!t-%pO2S2qO2S2r!t84f0!t15g00oi!#6s+pO2!#32'!to,!tN$!u}'s!tN-j!uW'RO2O2S2t!#7M,f0O3i2B1l!t7$BQ1H!t_$!t8%!#4%$5O1!zf$r!#8O$2p!#D~&!#Kc%!sJ&O2!vr-p!tU&u!xE+!tq&2s!vc+Q2t!va52EQ2n!sc&v!u`&!sh&f0!sX-S2w!s['e!t2,1U!sK%!t&62pQ2w!u0&!s}%UQ1e!s1$g01DXQ2pO1O6Q2vg01E9!tT%g01E\!x+$Q!#MU45O1O1S2xO2S2yf2!#MU,!t&$9!v^%!#>I,!wC$zQ!#MK2!#Il&2Q1XQ2y!#Lw5Z!#HJ&1S2{O1S2|O2Q!#LW_!#Ku'_Q2xQ2|Q!#KeNa!ut&Q2{!#KM=Q1bf5!u}+!#KH&5!#KH,2f2!#KH%2O2O<f1O4S2}Q2zQ1df6O!#BA%Q19f!#EU%~g00GTS30!#@_'31g00@_S3!sP%BO2S33!s^'!sG$4Q!sB%!yi$3!#5&&36!s/'7!sT'!sb$8g00H<S39g00HXS3:!t8%f1!yd$000i2C2H!#3L$CS3;Q38Q39!si&2F!#Ce,!sF$<f1!#F7$I<g00Ib!t7'O2Q33eO1S3=Q36!#AC4!#KY$!#AAI0g00QlS3>g00d!#4h$!#I-$BO2Q1<O3S3?!#A;AQ35f0!#E<&D6__sat!#@r$Di2E!s6%!sF%E!s<%!#A0-O3O3O!#41&2nQ2u!~?&g01FC!s8$pQ2FQ!xI02~Q31Q37Q3;Q3<Q!u~Hg00he!#L[SQ3?Q2JQ20!#K2&6!u|<!#4W%FQ1eO3g00XE!x=%!v:'!ur-!u~6S3@O4O6Q2qg01Fd!ui$pO2O6O8!#7^%oO2f4Q2oQ2L!v+4!|N&!ux3u!xs,!#ONTQ!#OI$28!#GV&<Q!#O%$Q21Q23!y'+!#NpG!sq+<!sf&!#HC$3Q28O!sq'O8!#H5@!s+$!#MW-!#5A$Y!#M>$!s8+!s3$2L!|\0!#M='!#3[$8O1f2O3!w^-!zL,6!#<w%m!zA$GF!#7g$2lQ3@!zC50Q1BQ2Kf4!#H~%Q!#3F'2Kf5!s;+!#3&$!#<5$Kf6!#3c%AO!#O81!~n&!#3>$2Kf7!sO&B!#3H+!#3B$!#3?/!s~%3BO2S3C!#3J0Q3=!sK&3A!tV+!sK,Q!#7X+IQ1gQ1h!#Y63kO!vy$!s<%lQ1m!xo$1nO2!z+'O3!z-,q!sM$sf!#NP&3O2O4!zBD!zYW0!y[-2!#Xf$QG!#Vh&3D!ym/!z`J0Q3>!#OW+S3EO8Q!#XtA25Q!#Y>]Q!#XX$3D!tv33EO8O8!{tIi2F4__x!#@<$F!x?-!zC%LO2S3F!xg%f1!xf,!s6$!#?[1f3!#?V/4!yG'f3!#Vv3!|e2!s+$Ff0f8Q19f;O1!{R,8!#R#'f4f5O6!#5aFO5O6!sh'M!}<%i!#<8$!#5Q7!#;E`!y^$8!#;$C4!#7l&S3G!tz/!#70:p!#7'M!y]E!#^WK!uE%I!#^W,!#6QM2BQ2CQ3F!xU;!#\S$8O1f5!#\S$!x;-!x%-O2i2G1H!s7$GQ1Og01HLS3Hf2!y~$!#Zl1!vm1S3I!#7%$NQ3H!#oQ$Q!s9%O8!#Kx'!#i>'!#ro$!s5&!#rt$e!uH$!#qd/i2H2IH!s2$!s+%2f0O4!s0%o").
Qed.

Lemma store_bytes_8 : forall v : word, Z_to_le_bytes (width_bytes 64) (bv_unsigned v) = le8 v.
Proof. reflexivity. Qed.

Lemma store_bytes_4 : forall v : word, Z_to_le_bytes (width_bytes 32) (bv_unsigned (low32 v)) = le4 v.
Proof.
  intros. unfold le4, low32. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 32 ?x) with (x mod 2^32)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Lemma store_bytes_2 : forall v : word, Z_to_le_bytes (width_bytes 16) (bv_unsigned (bv_extract 0 16 v)) = le2 v.
Proof.
  intros. unfold le2. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 16 ?x) with (x mod 2^16)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Lemma store_bytes_1 : forall v : word, Z_to_le_bytes (width_bytes 8) (bv_unsigned (bv_extract 0 8 v)) = le1 v.
Proof.
  intros. unfold le1. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 8 ?x) with (x mod 2^8)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Definition zx32 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^32).
Definition sx32 (v : word) : word := Z_to_bv 64 (bv_swrap 32 (bv_unsigned v)).
Definition zx16 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^16).
Definition sx16 (v : word) : word := Z_to_bv 64 (bv_swrap 16 (bv_unsigned v)).
Definition zx8 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^8).
Definition sx8 (v : word) : word := Z_to_bv 64 (bv_swrap 8 (bv_unsigned v)).
Definition zxb (b : byte) : word := Z_to_bv 64 (bv_unsigned b).
Definition sxb (b : byte) : word := Z_to_bv 64 (bv_signed b).

Lemma zext_small : forall n (b : bv n) , zext 64 b = Z_to_bv 64 (bv_unsigned b).
Proof. intros. reflexivity. Qed.
Lemma sext_small : forall n (b : bv n), sext 64 b = Z_to_bv 64 (bv_signed b).
Proof. intros. reflexivity. Qed.

Lemma extract_low_mod : forall n (w : word), (0 < n)%N -> bv_unsigned (bv_extract 0 n w) = (bv_unsigned w mod 2^(Z.of_N n))%Z.
Proof. intros. rewrite bv_extract_unsigned, Z.shiftr_0_r. reflexivity. Qed.

Lemma signed_of_extract : forall n (w : word), (0 < n)%N ->
  bv_signed (bv_extract 0 n w) = bv_swrap n (bv_unsigned w).
Proof.
  intros. unfold bv_signed. rewrite extract_low_mod by assumption. unfold bv_swrap.
  f_equal. unfold bv_wrap, bv_modulus. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma le_bytes_to_word_le4 : forall v : word, bv_unsigned (le_bytes_to_word (le4 v)) = (bv_unsigned v mod 2^32)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le4.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^32)). lia.
Qed.
Lemma le_bytes_to_word_le2 : forall v : word, bv_unsigned (le_bytes_to_word (le2 v)) = (bv_unsigned v mod 2^16)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le2.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^16)). lia.
Qed.
Lemma le_bytes_to_word_le1 : forall v : word, bv_unsigned (le_bytes_to_word (le1 v)) = (bv_unsigned v mod 2^8)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le1.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^8)). lia.
Qed.
Lemma le_bytes_to_word_byte : forall b : byte, bv_unsigned (le_bytes_to_word [b]) = bv_unsigned b.
Proof.
  intros. unfold le_bytes_to_word. cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r, Z_to_bv_unsigned.
  apply bv_wrap_small. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. lia.
Qed.

Lemma load_u64 : forall v : word, bv_extract 0 64 (le_bytes_to_word (le8 v)) = v.
Proof.
  intros. rewrite le_bytes_to_word_le8. apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma zext_extract_le4 : forall v : word, zext 64 (bv_extract 0 32 (le_bytes_to_word (le4 v))) = zx32 v.
Proof.
  intros. rewrite zext_small. unfold zx32. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le4.
  change (Z.of_N 32) with 32%Z. apply Z.mod_mod. lia.
Qed.
Lemma zext_extract_le2 : forall v : word, zext 64 (bv_extract 0 16 (le_bytes_to_word (le2 v))) = zx16 v.
Proof.
  intros. rewrite zext_small. unfold zx16. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le2.
  change (Z.of_N 16) with 16%Z. apply Z.mod_mod. lia.
Qed.
Lemma zext_extract_le1 : forall v : word, zext 64 (bv_extract 0 8 (le_bytes_to_word (le1 v))) = zx8 v.
Proof.
  intros. rewrite zext_small. unfold zx8. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le1.
  change (Z.of_N 8) with 8%Z. apply Z.mod_mod. lia.
Qed.
Lemma sext_extract_le4 : forall v : word, sext 64 (bv_extract 0 32 (le_bytes_to_word (le4 v))) = sx32 v.
Proof.
  intros. rewrite sext_small. unfold sx32. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le4.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 32) with 32%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma sext_extract_le2 : forall v : word, sext 64 (bv_extract 0 16 (le_bytes_to_word (le2 v))) = sx16 v.
Proof.
  intros. rewrite sext_small. unfold sx16. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le2.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 16) with 16%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma sext_extract_le1 : forall v : word, sext 64 (bv_extract 0 8 (le_bytes_to_word (le1 v))) = sx8 v.
Proof.
  intros. rewrite sext_small. unfold sx8. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le1.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma zext_extract_byte : forall b : byte, zext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = zxb b.
Proof.
  intros. rewrite zext_small. unfold zxb. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_byte.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (Z.of_N 8) with 8%Z in *. lia.
Qed.
Lemma sext_extract_byte : forall b : byte, sext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = sxb b.
Proof.
  intros. rewrite sext_small. unfold sxb. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_byte.
  reflexivity.
Qed.

Lemma le1_zxb : forall b : byte, le1 (zxb b) = [b].
Proof.
  intros. unfold le1, zxb. cbn [Z_to_le_bytes]. f_equal. apply bv_eq.
  pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in H.
  rewrite !Z_to_bv_unsigned, (bv_wrap_small 64) by (unfold bv_modulus; lia).
  apply bv_wrap_small. unfold bv_modulus; lia.
Qed.
