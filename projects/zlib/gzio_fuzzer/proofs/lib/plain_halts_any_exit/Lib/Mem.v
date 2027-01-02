(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Mem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Mem () := KReplay.lz_vm "##cOI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!ty;8list_ind!uC<6option00I!tz=Z00C56Stdlib6ZArith6BinInt1Z2le!u\>Z01!s`<3add!sC<6of_nat!uO<6length!t'=pow!tf@2!v025Logic2eq00C4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_memC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit3Lib3Mem2wa!zC=bool00!v?<4andb!v==lebC!z~@;bv_unsigne!wl=3ltbC4!sC&5Lists4List9nth_error!xO=to!xO$!t%<subK!}8A!yq=9leb_spec0!v^<7reflect!}[/!sI23na!t3At!t3&!|'>tK!x/A1C!zE79False_ind!v|+9micromega;ZifyClass!u<$w_iff!sMB5mkrel!t988iff_reflK!{v;1!t'B6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!wy@!wV44Znat5Nat2Z9is_nonneg!w{<>pow_po!sN'!#3-74True!#5l=:pow!sf9!tz,:comparison!sp>7!sL%eI!v65:ZM!vA,!s\$Proof00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!#:q>4uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!#=bH1!tAD3Op205!t=E3!sIE1K!vbA!sF=!#>u&2!t}I3!w3F3!x^<8B!sJ&!sH6!{k-CZ!sT$Checker_sou!#6>7!sX-=!sX0C!{C<4f!z-5!~g%5False!#<v3!sC%3no!#8NB2!#;&A2!#7[8eq_ind_r!#@9:5Riscv7Prelude6bv_eqb!x;D1!#>Q@D!#>Q,_in_range!v483and00!stA:bv_modulus!#Acg;wa!#@?D4of_N!#9YA9and_morph!#;?Beq_iff!#G_=N!#?DB2!#:I=8inj_succK!{&@!#8I/!}EE5Psatz06!sOK2!tLN!#5ZE7!~gF5!#DC<eq!#FR<8eq!#Bn$!#4AH!#C_<8sub_diag!y?Cnot!y?%!uKF7!w7K4!vc>3Pol!#7;-!#LF53!u'B;!#D`%_rev!w-=max!#4#77iff_sym!zu>7inj!#Ei9!#Cs'@!#OD$_!#Iz$_eq!wR=max!xC$!#Nm8or!#?\G6!zWE4!uf8!~A$nd!#4x@6bv_addK!#UfC1!#H27!#Dz$1!#5[g7wa_succC:!ssf8WithSegs8bytes_at!wK3Peano2l!#;F43Nat3addC!sW9t!tnq3mrd!sxq9upd_!ul$K!#:~;1!{k>6inj_le!sH+5!sG$8!uu$Na!v=,!|UBad!uNr@!uN+_!#Y78!u:4t!u:@leb!sFAtb!y07su!s]@!#Tm+!sLA!#T-'3!}0%7tactics<f_equal_help!tn@!tW/!ux5;!#<p$b_max!wNq=!wN,nth!t&q?!#Ys'_write".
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
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "#&/:p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1S18g002[Q17Q18Q11Q12Q!s`'Q!sO%O1S19O1S1:O1S1;g003=Q!sc%<pB1!tR$=g003_S1>Q!sG$4=S1?g004YS1@f1O2S1AQ!s8$57S1Bf2g005TS1Cg0064S1DQ17f4O2O1O2g006TS1Eg0071S1F!tW$!u4&GQ1FQ!t[%HO2S1I!sU$7OS1JQ1<g007iS1Kf4g008mS1Lf3O1f5f2O4g00:5S1M!sM%:US1Ng00;3S1Of3g00;PS1PQ1:f2O2S1QO2S1Rg00<:S1SQ1QQ1Bf3Q1CQ!ty%5!ty%O2!tN$<WS1T!s=$g00=5S1Ug00=US1VQ1Qf3O2O1S1WO3f4f2O1n010!s#$20000O3!va%!s+%i201xpB1120i211a!s1$1i221m!s1$2S1Xi232bspB0123Q1=Q!w:$Q!v~$Q1Bf2!tt+g00>2S1Y!wr&ZO2S1[O1S1\O2Q!vY&>RS1]f3Q1Q!s5$?5S1^Q1?!s8&Q1RO2Q1Of4Q!v;%3O2S1_O2S1`Q1MQ!sR%5!sC&4O2S1aO2Q!wS$f8f6O1!sL$<Q1Nf1Q1S!sO&6O2S1bQ1Bf7Q!xq$?XS1cO!y=$dO2S1eO2Q!vp$Q1ZQ1UQ1VQ1bf7!w;$3!t#%!vd3f1Q1?f6!t0&5O2S1fO2S1gg00@7S1hQ1bQ!t+%iQ1^g00@ZS1j!s<'Q1eO2S1k!ts,7O2S1lQ1Bf8!vp$!tn$O2S1m!up'j!sP&8O2S1nQ1Bf9!sP1o!v$&<f:!v$-g00A6S1p!{}%q!u_4!sz$:O2S1rf;!ui%S1s!sk%!ul7!tU'9O2S1tQ1Bf:!tU1ug00AVS1v!t]1sO3g00B5S1w!sk$rQ1Bf;!sa,S1xO2!s@0@!sv%yg00B\S1z!z9$>!sI$>f0!zP$0!s4%Q1>g00CAS1{Q1jf1f0O2O1i241y!sM$4!sS%S1|!t+$rg00C_S1}!sa$rO2Q1x!tB&!t#-@O1S1~!zf$D9S20!tM'!s%/B!sX0!s19B!sS'}!tu%D_S21!u'+EBS22Q1B!u'&4O2!s^$2i251n!s1$5S23f;f;!sg%f;O2!vS'Q1~g00EfS24g00FKS25!tj-C!s%$!tb825!ss%Q1Cf0O1!tB&0S26Q1cQ1@!sD'@O2O<OBO<f0O4Q!wP$FjS27Q1[O1!~_$@Q1\!vA$GOQ1GQ1HO2S28!w\$@Q1GO2S29!sO'H!xN&@!~l$!#7q%2:!s/';!sN'!s\$<g00H7S2=g00HS!t&%f1O3pB0000i262Ha!u+$6S2>Q2<Q2=!sf'!t'+pB1!sF$?f1Q1}g00I7g00I]!t4'O2Q29eO1S2@Q2:p-!xQ+Yg00J>S2AO1Q10Q2AO1g00JjS2B!w|%KHS2CQ1>O1f1g00KfS2DQ1>f2O2S2EO4S2Fg00LDS2G!sL$g00LbS2Hg00MFS2I!s;'N1S2Jg00NPS2KQ2Kg00O0S2Lg00OPS2MQ!sQ&Q2JQ!sG$Q!sB$P4S2N!tX%P_S2O!s1%QBS2P!#:Z$2S2Qg00QgS2Rg00RNS2SQ1>Q!sQ$Q14O2S2Tg00S1S2U!xY'S2VO3O4g00STS2WO7g00T4S2XQ2KO1Q2H!t\7Q!ts9Q!tn$Q!t3$TVS2YQ2QO4Q2WO7S2ZQ!sz&g00U=S2[!sh7f4O6S2\O8O8g00Ua!sJ,LO2S2]g00VCf0f2!zk$MQ1p!#8Y%Mg00W5f0f2O2Q1pO3dg00Wa!u\%f1O3O4S2^i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!z1$:i2;4__x!|E%;i2<4__p!sB%<!y]-jf1Q1Bf0!#4y%Q1?f1f2O2f4!#<s-!zd$:!s+$;!s+$<f0g00X@S2_!#6j%!wc$`fAf5f:O5i2=7__arith!tk$=i2>6__sat2!s6$>i2?!s6%1!s6$?!s<'@4cstr!s4$@i2A2l!sF%A!#<2'!#900Q1p!vt$S2aQ!#8`:ei2B2l!#3^$Bf0!xA$X]S2bQ1uO1S2c!wd$!t$&O2S2d!t9;g00Y6S2eO2S2f!t>=!#5i$f0O1i2C1bi2D1ri2E1ln10212C12D01021112E11125!uY$C!s+$D!sc$Ef0O1Q2bQ1gO1Q1iQ1kQ!#<T+!#<38Q2ef!u5$gQ!#;b>uQ!uV;2e!vi&h!uQB!tl&c!sp?!vC%i!w[?F2n!w[%Ff0O1!v:L5!sTK!tj%Q1Kf4Q!#Fv$Q1Zf2O4!xA-RQ!#FJ-\!#F>$!#?f,!#Ey;ei2G2Hl!t`$G!#83$!#:?$!s+$!|v%2!#Ja&X!#EkBYVS2jQ17f6f5O3!#Gp$!#Ef&Z6S2k!sa$L!tu&F!#6?'lO1S2m!sC$!ub&!s2$!#II%ZTS2nQ1:f0Q1Lf5O1O3g00[AS2oQ17f9O2S2pf6!vn$!uU0!u:%f0f7f3!vM0`!vM$_Q1Bf4!u6+Q!u1%8f7O3S2q!#I~+!vf&2q!#CN&_!#L?%3f5f3!tC3S2rO3!tH$CQ2k!t@$!tF+OQ2l!#HM%!wu&!s7$!#KB&6O2S2sO1S2t!tH/f6!tG'QQ2l!tH%!s{&!v6%2!y-&O3Q!v1%7O2!x]7!s41!tc$!{]$0Q2rO3i2H1o!u/$Hg00[c!#MI%g00\VS2u!#>1&Q!#?A%Qg00]1Q1:!vE%g00]Zf4Q1wQ!sR,_O2S2v!sU$_Q1EQ1Gg00^kS2w!s^$S2xO2S2yO2S2zO2Q2uQ!sT,IO2O2S2{g00_IS2|Q2vQ2zQ!su1!#BS/HO1S2}O2S2!#Dy$`2S30!s]$vQ1}p-0Q2vO2Q1J!s1%Q2vO3eO3Q!#Fm=|!t8$_!#C'&_O2Q2yQ2~Q!#Ez8E!#EzEE!sS'!sy$!#Eu&Q22Q1E!#Ep2!#3/$!u^$G!tR'GO2Q2xQ2}Q24g00`XS31!tQ,2wQ2w!tI:31!tC'w!#Ea-Q1:Q1H!t,'H!#E^$S32O<O6f0O4Q2{Q1w!~M&5!#O=$a6S33!zt&8O2S34O1S35O1S36O2S37!x-$!sZ,BQ1CQ!sK%8!~W,!~{&S39!wJ-?!u40?!s='{!#=i$0O2O!#4D$!#K/&3:Q37!t5&!um/!#>M%!#3k'3;!sW'<Q38O1S3=O1S3>O2Q!#K7^23f5f!#IZ%f5O2Q36Q3>Q24Q!#J@K6Q35Q3=!sZ&!s]+3!#W<$CQ3<g00aUS3?Q34Q38!wq&38!wq$<OBQ1I!s%$!x0%I!#?J%>!s=%O3eS3@O<f2O4Q39Q27!w~&9O2S3A!#J{+CQ3AO1S3BO2Q28Q2;Q2>Q2?Q2@Q2:!tb&2jQ2Ag00b9S3Cg00beS3D!#G9$cNS3E!u-&!s%%1cO1O1S3FO1S3GO2S3HQ!sT$Q!sO&FO2S3I!s4&1cO2S3JO3S3KO3g00d7S3LO2Q1YQ2A!#5J$!#J>$Q2FQ!#Ic%!#GPXVQ!#GK-Q!#HD_!#Ib$T!s/'QQ!#I[%!z6,MO3S3NO3Q2Yg00dc!sN$!sK%GO2Q1:O3S3O!t[h!uO%T!#It&3P!#It,eFS3Q!sc83P!#JxBQ2RQ!tq+O7O8O8O8Q2]Q2^!#IK$!#I?$!#I6$!{=$:!s+$;!yM&!#>l'1!#>q%!v<,R!~c&!zD%f2O2S3S!#99'f3O2Q1jf3!#8^%!#IC1!#II1f0!#<:+>O2O1f;f4f5f9O!#B/$=!#Hr$i2I!#I&$0!s6$I!#I0,@i2J3Hl!s?%Ji2K3Hx!s3%K!|d,PQ1:Q1Lf!u8$f4O3Q2k!~\$!sD$J!#>121Bf6!uh/TQ1f!#>@%fQ1BQ3TQ3B!#>-/9!#>-&fQ3T!#>--g00ejS3UQ1ff0O2!#>+%:O2f7f5!#>+B!ta,f6!tQ1f6!#A;2:f9O3S3V!#A;33V!tj+f6!#A;%!tJ6O3i2L1z!xs$Lg00fGQ1af5O2Q1^!ve'af5O3Q3U!s@&S3WO2!s5$!t$$!#JC&!sR%bf7O3!vz99!vz/XQ1nO2S3Y!uR$n!v}$X!y',<O2S3ZO1S3[!w70<!uK'nQ3X!w7/f1!w&&=O2f:f8!w&N9!tY$!tV+!#ax$33Q3ZO1!#E02!w:$=f<O3!tW+f9!v|&!tD6!#Lp$!v8%lf8O3S3\Q1]Q!uu+]!#f>$!s7'Q3YO2S3^!vP&:!vP,Q1tO2S3_!w4'!}[$;!sF/rO2S3`!wA2!#fq-!vr$aQ1BQ1Bf=!wS/b!w?,@O2S3!#bZ$3dO2S3eO2S3f!wE&@!ul&3aQ3b!#dF%3g!w@&AO2!w+>=Q3a!w+%!tR$f=!w+'c!w+:Af@!w++3af=!w+&>f<!#I?33h!#hK%Q1Bf<!v3/!uo$;O2O2S3iQ1h!u0$!uN$j!#gf%!s7&Q!u_%!#hK,=O2!vJ&!#8s,!vG,A!}$'S3l!w['!#g,&>!sa+?!sa7B!sa,m!wv1!#hX%fD!un&2`Q1BfA!#Bg-!w:%n!w:&EO2S3o!w=>AQ2`O2S3pQ1S!su,!w@$!t[%D!sy$!wG7EfD!wG+2`!ug&3fBf@!wG5q!#i~0?!uw+@!uw7C!uw,rQ1]!ts+s!#o4%!s6%Q3pO2S3tQ1OfB!t#&A!s\%u!{m+fC!s@&B!s@%v!vo02a!vo&H!#lH/DO2S3wQ1BfE!vy5x!vy&IO2S3y!vy:!|f%!sj+!vn-H!vn'S3zO2S3{!vt2IfH!{=,wfE!vt&FfD!vt5|!#pb&D!u/&C!u[%}!{0$wQ!t0%~!{0'!s7%Q3{O2S40!{0,E!wT$fF!tv0I!xf,S41!{$3F!sY%G!sY0J!sY/2!w/9L!w/0HO2S43Q1BfI!w//S44O1S45O3S46!w5&MO2S47!ux248!|$2!vc&MfLO3S4!#<m&43!wt$4:O1S4;O3S4<fJfH!vo44=!ze1G!u\%H!u\0K!u\/>Q!#qi&Q46Q4<O3Q!#qa$!uL+!s`-LO2S4?O1S4@O1S4AO2S4BO2S4C!sX0BQ1CQ!sN%D!z=02S4E!#RB@43!sm$}Q1>Q43O2S4FQ4B!s~&!#PN,<Q4DO1S4GO1S4!wK$I!#MRbIf!#K~%fIO2Q4AQ4H!#MRQ4@Q4G!#MR=Q3?Q4?Q4D!uW'D!#MM&O<S4Jf0O4S4KQ4E!#Wa0!x8$!xm$!wF$M!w2$LQ2yO2S4N!#WS$!s<+!#WS%4OQ2|Q4MQ4N!sB,2~O2Q30!s=$M!#W-%4MO!#W-&!s=$!#W-E4L!t7$!u9%L!#W-'!#TU%FO4S4PQ4O!#TX+K!y[0NO2S4QO1S4RO1S4SO2S4T!#TS-K!yX'!sK$U!yX/!#TS$4V!#TS=3:Q4T!sm&!yG1UO1S4WO1S4X!#SpdKfK!yD&KO2Q4SQ4X!yDSRQ4W!yDCQQ4U!w1'U!#Sk13@O<fHO4S4YQ4V!#ST+OO2S4ZO1S4[!#SW+4ZO1O2S4\!#SW4!#uY-Q!#uT-!#R<c!#QH&3MO3S4]!#RJ/S4^!#Pp`Qg00fiS4_!#Pu,4`!sz,\O8S4a!#P'H!s+$<S4b!v&-?Q3;f1O!#N&%f2f1O3!#qz&S4c!#q}:S4df0Q!#q{'PO2S4efQfDfH!#Ob&S4fi2M!#O_$4!s9$Mi2N!s6%3!s6$N!s<%!#Oo$!#Oh$!#Oa$i2O2l!sJ%O!ti&<Q!#9;'2aQ!#8g:gO3ei2P2l!#_Q$P!#ou&4>O1S4h!#8T-!sg%O3S4i!#47/!#76$j!#89%!#4,$k!#4,%!s<'!#4,&lQ2|Q4jQ4k!sB,!#4,'j!s:$!#4,$j!#4,+jQ4j!#4,F3!s%$F!#3}0EO4S4mQ4l!#3}+J!#3}/MO2S4nO1S4oO1S4pO2S4q!#3}-J!#3}&!sK$r!#3}5s!#3}Aq!sm&!#3}0rO1S4tO1S4u!#3}dJfJ!#3}%JO2Q4pQ4u!#3}RoQ4t!#3}BnQ4r!#3}&r!#3}6GO4S4vQ4sQ27!#7O%w!y='UO2S4x!#`G54bQ!|'1OO2S4yfPfCfG!|',z!{i->!s2-!{o0!{c6f!{c<{!#y9/!#u@:i2Q2b!#YY$Q!s+$!#ut$A!|9'3}O1S4|Q3~Q40Q!#E%'4!tX5g!tX<}O3f1Q!#BT$4iQ!#>+$!#;u$!#7l$4[Q!#7J6Q4f!v4G!s+$PS4~!v=6h!tc;5!#y}'!ua%!~l%4iQ!|^%!xU%4wQ!xB9z!t`-?!s2-!tf0S51!t`6i!t`<2!t`'!#zgD!wq/5!sTPB!xG+rO1S53Q3sQ3tQ!#N:'!#N%2fQ3xQ!#MG3!#L2%3}!y-<!z],6Q!#Iw354Q!#I'%!#HY/7Q4<O3S55Q!x:-54Q4g!wr7!s['!#7`'56Q!w8-54Q!{i,F!vBV!{[>54Q!{;056!{;U!ySB!s+$A!uD/!zp,B!u|-56!zpO!t=%!#eH/!tC/!t=02O3ei2R2n!#rN$R!vaP!{%~!$-T+3iO1S57Q3jQ3kQ!#ZO'!#Yu12gQ3nQ!#YE3!#X'%3r!{hCh!{hah!{h98!{h-!#i5$IQ1!#i5&!#SB$NO2S59!#S$/NfMO3S5:!#S$$f0!#Tk%3!$%$%L!sq%Q1@!sr,!sh+!s\$f0!sU01}!tx$!sF$!#S~%@!sG$2Q1VfIf!$+i$gPfIO1O6Q43f@O6!t#'8!}O:56Q1wQ2bQ4C!#BM%EO1S5;g00h2Q!#S='4IO2Q4JO3f0O4S5<Q5;!|NG!#F',!#I25BQ1>!s+'DQ1>f3O2f3Q!$?h%O4f1Q2EO4S5=!#I[Ag00h[S5>!#HrVQ2R!#tG3!$?4$5O2S5?Q3MO3O3!#I6&5@O6S5A!#J7a!tC,4]Q5?!t,-B!t$,!$>}85O6S5C!#sZJi2S4__x!yY%S!s+$<!w[1!$=c'3RO2O2S5DQ2_!#Jb%5EQ1jf!#a~&1!#h~,5Ff3!sU%Gf5!$>4?S!$>:&Q2_Q!#b]'TO2O1S5HQ4efQf7f!vt$!#5A$=S5!#58$!#6sFR!#5\+8!#99}8!#99\!w4,2jQ2AQ3C!#}n0!#~9%2S5Kg00i?S5L!#~b$ih!s-%jI!w;+MQ3JO3O3Q!#~&[!|2;ZO6S5N!z:+!#QLP!#QI-f0f!ty$O!y\-PQ!#QC<!y-%!xt$<!#Q6,5Q!xqL!#<f,8!#<f<!#4aKQ!z<&!#FFAi2T2n!$En$T!tO0!#DG'!#<r~!#<D$!#D?Di!#;U`i!#;U8R!#D?055!{tW!#8_5!#86CQ5@!#6wB!{G:5BO6S5S!sd+!#6@L!#68;5DQ5G!{L-T!#5_HQ!#5=+U!yy-!{JLR!#=_,!{J[!u>0!#4E2I!s/&5K!#3tA!wuE!$0OE5?!#;A'V!xJD!#<eC!#_D,!xP%!xRb3S!#;G&f1!$D=$2!x`-W!wZ$>f3f2O3S5Xf6!$0A@!#;V4!#;G&4f7fHO!tn%!$0G$!#SMFT!y+0{!#4#XE!#;CCR!#MV]!{J&!uDGB!uD/5!$PG1!#7nV!u\%M!tC-!#c57U2n!#c5$U!tO0!#7n'T!vmP!#N8~!#N8Ki2V1E!sY$Vf!#N=&\O1Q3]Q3^Q!$-@'!$-%13fQ3g!$'c6Q!$'c%3i!#N|A1qQ3n!$$+6!#O#LaQ3x!#|x6!#:SLa!#gG'!#:V2Y!#:V+g00jgQ1JQ25Q33Q45O1S5ZQ4;O3S5[!~6%Q1Bg00kRS5\Q1@Q44O2S5]!#G'-^Q!sA&:O2S5_!#g>$!#c9%JQ25O1Q1C!ss%O1!#cU$g00ko!t-'Cf1!sI$f0!#6W$JQ25f1f0O3g00lL!$HQ%!#I3$!$HQ%Q5ZQ5^!#dLB5Q5]Q24Q1>!#eO,U!#eI/CQ1>!u5%f0!$jG'5`g00loS5aQ44Q44!#e8&4!#e8$Q4;Q5_!t#D5`Q5aQ4:Q4:!sg':!sg'!#3@8g00m\S5bQ1@!$$H+LO2fMO2S5cO2g00n>S5dQ2uQ1jQ1@Q5c!}e&!u<&!s7$S5eQ5cO3!#lb$1?Q5cQ1@!sO,eQ1@O3O2O2!s[&!t;+MO2fN!#jh$>Q!tW2NO2Q1BfO!$%v/5fO2Q!t_0f!t_3fO2S5gQ5f!t_/f!t_0g!t_64yQ1BfP!$#~0!w8$!#=^5!#B/0!#K'<33Q3GO1S5hO1O2!#=y&L!s+$M!sM&5hO2S5iO3Q3KO3S5j!#>:&!s{25i!#>a,!so2IO3Q3JO3S5k!#>z+!sf55k!sB45j!#?O1!s$%!#V,2Ef1!#V2/4!#V20O4!#V&DnXS5l!#>~7!$I'9!#T996O6!$ICC4_g00o<S5mQ!#VX'2P!%&k+O2S5nQ3NO3S5o!$Ik'!tW<!t<?5oQ2YQ2V!$LL'!tiD!sS,!tC$!#B]B!vRQ!#D&BRQ!v2%5nQ2QO3S5p!u/I!#Z;$3!#7''qQ4_Q!sc+!vZ[p!vZ2!x`97O6!vHG!t9@3NQ2YQ5n!$Q;3!s[?4]!u\$q!u\'!#FYQi2W4__x!#9:$W!s+$<i2X4__p!#8I$X!#3Q55dQ2uf4!#4Y$f0Q1Vf3Q3RO2S5r!#5$-r!#5$,!$rs$!#5#%!#5s,1Vf4f3O2S5s!sQ+2Q5s!sn/s!sn$f6!#5E$?Q!$gW$!#5[&!$L?$J!xq$lf4!%1g0!#H:?W!#H@$!s+$Xf0!tL&6!tw$!tm+!#89%TO2S5tQ1BfU!#6~15tfUf6f4f5f7fHO9!w1$=i2Y!$%L$6!s6$Yi2Z!s6%!#Bn$Z!s<'[2z!$%~$[i2\2H!s2%\i2]2z!#ES$]i2^2H!s2%!xA%!#GH4OO4Q5[g00o_!#@F%!$<&%L!#}m%!$A>/1S5uQ25!#AS&TQ17fN!$=q/J!#:v$K!$Aw2!#i</OfNO3f0!#hV'5!#hV/5:Q5u!#hQ$!tY&!#i\$f0O6i2_1H!u/$_!tS&5Y!#Qs,Pf!#wq/!#gzh!#VAE!#PSC!#eZ-!#Pu9^!#W,Y4`O6S5v!#Q[/S5wO8S5x!#W7dEQ5GQ1?Q3R!|y%y!{Q&4f3O3!#Qn'f7!#Qv&z!s/'{!#QhT7f@fDfHO8S5|!{q%!s+$!#OOFF!#M~+YQ!$%0I!s_$!#Lz-A!#QmCYQ!$$Z[!$8~^!#dt,!yT]!y8,2\O8S5}!y3P!y,-5PQ1?Q5Ff2O2S5~Q5X!xv,!#]E%S6!#6C@!#ey0DfHO6S6!%&@$=S62!xeGS6!#5/$P!xh/!$'[;!#U9L!tL&!$'aB6!#6m$R!tL0!$'G~!$'G1!$'?H!#RT`f!#RT:65!$'E5!sP%!$'H$66!#f=~!#f=R!#ey,x!#eygTQ!#55HQ!#4vS!{4,65!#|L7}!w0+O2S67!sS-!#tWz65!#5K0!x[-!$0H'68!x^&!{}&A!u=/!#pN868!}K&!}~&T!sY0!#oX~!#oX'!$,LV!$,DH!#]F`h!}pdh!}p<9!}p1!}_Z!$L`TZ!#@lZ^O6S6:!}x,!#:U\OQ5~!#:H'Q!#:@BQ!#:-+;!s/$!#:-C<!s/$!}x-9!$/F9!{a+!#:-G;!tF-!#:-=!#3j$R!tL0!~q|9!~q-!#43+9!~IC!#HX~!#HXl!z+/wO8S6>!#Gmi5y!z=,!#GO'6?!#9@x!#6N,9!$#$~!$#$Y!#56`i!#56;@!#569!|-&!#:7,@!#{;9!#:7+<!vg3@!#uh|6@!#<T0!#<@'!#Ax~!#AxU!{sgDQ5TQ!{^{B!wu/!#xA8!#4>[!#i&:3H!$$ec!$$8f!#P5,!wm%!$$8d5WQ1?f2f3!$$3,Q1?!#^m$!s9/JQ1>f5!%/s$!#Os&8!xP2!s+5!$$UI!#P1$9!xx-!#|pA!s+$U!xx0!#|j~!#|j~!sT+Vf0O1i2`1e!sY5`!sY4!#6-/!%0:'5!#y`,6AQ!%lA$SQ1aQ1BQ6A!%?9$2O2S6B!#`l%8!#`l&aQ6!$~%%S6C!s~&3WQ2pf6f4!#7-2!#7~1!tT-f5!tD1f5!$B_'!#aS%9f8O3S6D!$~K&O!${o&6!%%5&!%36$O1O3!tJ7S6EO3e!#bm$!%P>&2f0!$K='!t[%6BQ!u=+!%M[$4!%Pk'!uKI!t5$i2a3Ewa!w:$ai2b2Hx!s2$b!%Qy-Q!%Qt,4O!%Nd+8O2f!xr%!t$0!x\$1S6FQ2mf6f2O4f5Q6FQ2lf2!$e~+3!$e~%2sO1S6GO1S6HO2S6I!$et-3Q1BQ2t!$el46J!$el@6I!se&!$el/2tO1S6KO1S6L!$eld3f!$zR%f3O2Q6HQ6L!$elQ6GQ6K!$$FA2s!uw$!%Lf$t!$el60O4S6MQ6J!$rk+7O2S6NO1S6OQ!$rk'6N!|F%P!#Ht51!#M'5DQ1>f1O2!#8IB!%C++!$:;F4]!#qf'!#8'@!xI'@f0!x~&@Q5F!%kv/:f0f9f7O!#^1$!%AT%!s+$!$[$5Q!vB%6OQ!ux<!$SV;Ef1!#|=+!$uth!s/%5q!$Rj%Q2YQ!%Gk5!sqE4]Q5q!sf2!%FZP!|x$0!vz$!}2-!#dO%!s8$!#;64f0Q3[f9f5O3!wBGO5O6g010;!#5&%3O1g010`!s5$!~:%g011CO3O3g011_f3O1!#5H+!%ap,!#6b$7f6O3S6Q!%a|?!#7=&6Q!#714Q!%b1>!v=$!%b';i2c2IH!s2$c!s+$!%^k%f0O5!s6%o").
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
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "#%~Qp%1p%2p%3p%4p%5p%6p'2g000PS10g0013S11g001QS12Q!s%1g0026S13O1O1S14O1S15O1!s4%6O1S17O1g003=Q10Q11Q!sD%S18O1S19pB1000g003_S1:g0000S1;Q!sD%<Q1:Q1<g012lS1=f4f3f2O3g004=S1>g004YS1?f2O2S1@g014CS1Ag014]S1Bg00=5S1Cf3!tO$64S1DQ18f2O2O2Q!s2%4O2O2f2Q1=f7f6f5!t'$\VS1EQ1>Q1?f7O2Q!s3$g0057S1Ff7g005TS1G!si&6O2O1O2g006Tg0071S1H!v8$!v0&IQ1HQ!v$%JO2S1K!sR$FKS1Lg0154S1Mf0!sr&7O2!sD$7OS1NQ19g015LS1Of:g008mS1PQ1Ff9Q1Gf1O1!tG+<WS1QQ18f8f1O3O3!vs%i201ipB1120O2Q1=g007iS1Rf9Q!sn%!u2&f5O3f8g016^S1Sf7Q1Cf6!s=%O3f0!v#&9!v#'Q1Ff:Q!uu+9!tT%Q1KO2Q1LQ!uD-:O2S1TO2Q!uB$Q1Of=!tH&<!u80Q!u3%;!u3/!u-,!tB';!tB$T!t;;;!xD%!t8'>!t8&=!t87<!t85Q1=Q1R!to,f:!v9$9O3f<Q1Sf;Q1Cf:!s8%!v4+!t,%!tO&<O2S1UO1S1V!tp9>O2S1W!ts/A!t<&@!ts7?!ts5g0186S1X!wY&?!v=/?!tX+Q1Sf>Q1Cf=O1f<O3O2S1Y!vU+S1Z!tf1Q1Sf?Q1Cf>O1f=O3O!|\$[!tt+Q1RfB!tw&Af?!v5$>O3!s8'!u16Q1Sf@Q1Cf?!sQ%S1\!uB5S1]!zz$B5S1^Q1AQ1B!u&&Q1UO2S1_Q1WO2S1`!uW%g00kRS1aQ1?f=O2S1bQ1VO2S1c!uo$WO1S1dO2S1eg00B\S1f!u]$:!t%$G!}w$18QS1gQ1_Q1F!s@$!ss$0O2i211xpB0121S1hf=O1S1i!t,$g00D9S1j!sr$L!sx':Q1:g0193S1k!t'$!s%%Fg019SS1l!u?+ig00EfS1m!sZ$!sc+CQ1:f0!t?%!s`$hg00loS1nf=f=g00C_S1oQ1:f=O2O<S1pQ1UQ1VQ!s;$!un&qOBQ1WQ1d!s<'!ut$rO<f9O4S1sQ!v$$FjS1t!z?&?O2S1uO1S1v!yX%!tJ$!s7$wO2S1xQ1t!vh&y!sG'!s{$zg00m\S1{Q1?f@O2S1|g00n>S1}Q1Eg00@ZS1~!sC&!yO$!v{'@O2S20f@O3!zj'f@Q1?!sL+20Q1?!z2&21!s[&AO2S22!w&$0GOQ1IQ1JO2S23Q!t3$Q1IO2S24!tq'JO2!s?'KO2!yz%S25!s/'6!sN'!s\$7g00H7S28g00HS!t&%f1O3pB0000i222Ha!w_$2S29Q27Q28!sf'!t'+!{#$2S2:f1Q1og00I7g00I]!t4'O2Q24eO1S2;Q25!u>%>2S2<g00J>S2!y1$;Q2=O1g00KfS2>Q1:f1O2S2?g00LDS2@Q1:!sE$LbS2Ag00MFS2B!s;'N1S2Cg00NPS2DQ2Dg00O0S2Eg00OPS2FQ!sQ&Q2CQ!sG$Q!sB$P4S2G!t^%S1S2H!wn$?O2S2Ig00TVS2Jg00P_S2K!sA$3O2S2LO4g00STS2MO7S2Ng00T4S2OQ2DO1Q2NO8g00Ua!tA,EO2S2Pg00VCf0f2!vA%:5S2Qg00A6S2R!xm%!s6$W5f0f!vP$RO3dg00Wa!td%f1O3O4S2Si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!x3$6!sr$>!~E&S2T!s3&!w1$U!x<-6f0fHf>O2i277__arith!sv$7i286__sat3!s6$8i29!s6%2!s6$9!s<':2z1!s2$:i2;2H!s2%;i2<5cstr0!s5$<i2=4cstr!s4$=i2>4Hkl!sB%>Q1XQ1ZQ1]g00Z6S2VQ1L!~?$L!#80%@Q1Gf0!#7o'i2?1n!u\$?Q!~L$Q1vQ1xQ1yQ1zQ1|Q21Q!|T$Q23Q26Q29Q2:Q!zQ'!s>$<Q!zJ2JjS2W!sA$!zP$!}L$Xf!zd$HS2Y!xO$O4S2ZQ!z_&Q2A!z&7Q!zA9Q!z<'RNS2[!t6$LQ!z&&!#Ag%2S2\O3S2]Q!zJ$dc!sL$!zh%IO2Q17O3S2^O4Q!zM%_Q!zH+_O8Q2PQ2S!y@%!y4%!y'%!x{%i2@4__x2!s4$@!u{&!vz%0!y%%`!#=N%!s:$1!uv%a!~X36!s+$@f0!#>:+GO2S2bO1S2cfHf:O!tK%7!y2%!y>/!y8%!y2%!y%%!xy%!xq'Yg01:6S2d!#=X,g00jgS2eQ1`!xT$!#:w2Q!#:r%cQ!#:F6Q!#:A0Q!#:<,bQ!#9O+!#9D,rO<!ygZ!yj5Q!ye&Xf1!yj&3O2S2fO4!yX_Q!y5$!yP%g00QBS2g!yU+h!y2+i!y2,i!y2C!y&%i2A4__x3!s4$AS2j!ve->Q2`f2!y4%2af3!y&7!s+$AS2kf0Q2c!y6,EO2O1S2lf4f8O4!y3YO4O4O6!xI$[g00o_!s1$!#CH$\O2S2m!#C^%2f0O!{J%?!#ER'@O2S2nQ2d!#Bw,Q2e!#BV+?O1!#BN$2oQ2n!{j'!#=#%?O2S2p!#>K$2qQ1GQ2nO1S2rO2!zM92oQ2q!zMN?O1Q2pQ!#A^DQ1nf?f?!#A%$f?O2O<!zu,BQ2nQ2r!#AF%2rO2S2sO<Q1^Q1Mf1Q2m!#>h%Gf1O!sw$2mO1S2tO2S2u!u@-M!t;$~g01;US2vf1!sY+!#BH$!#Fp%Q2mQ2t!t='tO2O<f0O4Q2uQ!#FQ-@O1Q1uO2S2w!wT&AO2S2xO2S2!#BF$FQ20Q1wO2S2z!te$xO1S2{O2S2|!w#:w!v[$hf@O1S2}!sc$!w6N@O1Q2}!w6J@f@!w6&@O2O<S2~Q1uQ1w!v+'wO2S30OBQ2xQ2{!v,'{O2S31O<f<O4Q2|Q1tf3O1!#B&&Gf!}d$Q!#Er'CO2S32O1S33!sJ+Q!s7%4O2S35!sQ+Q1SfDQ1CfCO1fBO3O2S36!t$-Q36!t%$33Q35Q!#F2$EO2S37Q1}Q1E!#DZ$fE!#F$1!sI$8fE!#F$,E!#F$-38!#F$+39!s[&FO2S3!#5N$!#5i32jQ!~f$!~c+LO2S3;O1S3<!s;,J!~x$3=f4f:!~x'i2B!#?I$5!s6$Bi2C!s6%!sF%C!s<'D2z!#4x$Di2E2H!s2%Ei2F5cstr!#@-$Fi2G!s5$!#?w$G!#3^4i2H3Hi!#?k$H!#3k&!|=$nO2Q2VQ19Q2QQ19g00:US3>g00;3S3?Q1FfBf@O2S3@!s2$Q1Gf2O1O2S3AO2S3Bg00<:S3CQ3AQ1FQ3@!yC$!#TW$!#RB$Q1Cg00=US3DQ3AQ3@O2O1O3!sE&Af2O3S3En010!s#$20000Q19!#QS$f0!#P~+!|x$AO1f@O3f3O3O3i2I1o!{2$I!u</Q3>g01<7S3F!{p&f2O2g01<WS3Gf2Q2w!to/g01=7S3Hf2!sT&O2O3Q!ta<!t2+Q!v>%C!~J$3I!s2$!{]+S3JO2S3KQ3CQ3J!v9$IQ2r!v90@Q1CQ3DQ3JQ3I!v40Bf3O3!tN1f0O!#:R$Ig00>RQ3@Q3AO2g00?5S3LQ1>!s9'Q3BO2Q3KQ2QQ3!#E0&DfBO2!s/$Q1Gf4!u[$2!uG2f1Q3CQ1FfFQ1Gf!|q$S3MQ1F!s:$fDO2S3NQ!}c%OO2S3P!uA+C!uA'MQ3N!uA0Ef6O3S3Q!vl2!vc,!wj$DO1f6O2Q3Gf6!#6R%DO1Q32!vO0CQ3Hf6!sC&!wl%!s~2O3f!#3,$FfEfC!uh%EQ1Gf5!uh%S3Rg00@7!tw$!u:$S!vB$~!s7'Q3PO2S3T!v$&GQ1Gf7!#4v$!u}$G!#3\$!~:'!v2$UO1S3V!t,%W!w<'~Q1FfHQ1Gf8!se-HfFO2Q2l!sS%X!yh32Rf!w;$Y!ug&G!vu&1FfJQ1Gf:!sq&fJfH!v8$1O3S3Z!sT&If:O3S3[!w1AHO1f:O2S3\Q3Gf:!w4&HO1Q2b!w40GQ3Hf:!sC&!w4%!t%2S3]!w7%!uc$IQ1Gf9!uc-IfG!vJ/F!#\/$O2S3^g01=N!t\0_!vT$A!s:-Q3\O2S3`!u-&IO1f;O2S3a!w%'!sS$JO1f<O2S3b!vk5Q2RO2S3c!uG&K!vl,NQ1Gf>!vl'NfL!vl,d!sT&Mf>O3S3e!vl:f1Q3Gf>!v]&LO1!u\&K!uX%fO2S3g!vj+KQ3H!#If$L!vj'!t#2S3h!vj%!uL$KO1f=O2S3ig01>4f>Q!sx%j!uo$M!s6&Q3gO2S3kQ3Gf?!tX&MO1Q3;!tS%l!vH'Mf@!sE&N!tw+M!x[%S3m!vW1!vL'O!vL,RQ1GfB!vL'RfP!s_%nO1S3oO3S3p!sZ&QfBO3S3q!uQ3r!t''!{?'OQ3H!#7w$P!#3m$sO3S3tQ!sa5u!v4%Mf!#BJ&O!u8+N!u8'vg01>!#cz$9!t/'O2S3wQ3wQ3oQ3sQ1o!sE%!#IG$Q3wO2Q2e!up$L!sI%O3!#>k-Q3nO2S3x!s4'D!uy&!#>T%PO2S3y!tL%zO3!#CH,NQ1!x{$G!st%O1!#C4$g00ko!t/'!#Es&f0!#6#$NQ1Lf1f0O3g00l!s1%2O3i2J1ypB012J!#C7%3oQ3x!#CZHQ3!s%$!#C1$3nO2O<Q3sQ3zQ!#cq9?7!#Dt,:!v#-D!t^&2i2K1m!t5$K!#KB$g01?W!#>S$B!#Ga-!yA$S3{!xN&Q3y!#E^IPfP!#E^%PO2O<S3|OB!#IT'B!xo&P!xo+!xS$}O2S3~O2S40!#Ip%!tZ$F!tD$GQ3}O1S4!#3~$42!#Ix4Q2v!u8,3{Q3~!#HE%PO1S43Q41O2S44!#HHMPO1Q43Q3|Q3}Q4!v5'!tQ$BO<S45f0O4S46Q42!#Jc&CfQO1fCO2S47Q1>!y{&QO2Q1GfC!vl$48!#Um9!sb$Q1hfQO1S49!w0JQfQ!w0&QO2O<!#@H$C!x3/!tE$O<S4:f5O4S4;Q48!wP&D!wF&SO2S4<O!#N0&D!{^%4<O1S4=O2S4>!w69D!sT+!t;'DO1O2Q4<Q4=!vN'=!tf$BO4S4?Q4>!#N-/S!xq+RO2S4@O2S4A!s8&TO2S4BO!#R=0S!#:#$4@O1S4C!s3&BO1S4DO2S4E!vz94A!xz&SO1S4FQ!s`%!xwLSO1Q4F!wWJSfS!wW&S!}b$4@Q4C!v&'CO2OBQ4BQ4D!s9'D!v=$OO4S4GQ4EQ1tfF!#M9,fF!yL%H!#N>+VO2S4IO1S4J!#M`+4I!sN%K!sN,UO2S4LO1S4M!sN-L!sN%N!#N,%WO2S4O!#N,/!#uN&!#N,&!sI$PfW!#N,,W!#N,-4P!#N,+4Q!s[&XO2S4R!sk${!#6w+KO1f0O2S4!x6$!tB,Q!s7%!#7],4!zR$TQ4S!tE,Q4S!tF0T!tF+!#8+/LO1f!#G=%!tL/Ff]Q1GfM!#;E&]f[!u%%U!tZ3U!tZ3!vh$VQ4U!tZ/U!tZ0V!tZ7Ff^Q1GfN!tA'^f\!#;1$Q!#Q=6p-0Q!zG,!#7w'0YVS4WQ2=g00b9S4Xg00beS4Y!sD%cNS4Z!s1%a6S4[Q!s%1g00?XS4\O1O1S4]O1S4^O1S4_O1S4`O1S4aO2S4bQ!sv'i?S4c!s1&h!s-%jI!#`@&4dQ!t;$Q4_O2S4eO3S4f!s9'\O2S4gO3S4hO3g00d7S4iO2Q!u3$Q4X!t1%Q!t+$Q4dQ4bO3S4j!s='eQ4gO3O3S4kQ!s^A!t=%`O2S4lO3S4m!sH'!s?%^O2S4n!st$S4oO3S4p!sw9l!t$4nO3S4q!tW&!s[9b!t~-!t`2]O2S4rO3S4s!sf+S4t!si't!sr4!s]%[Q4a!v|%u!th4nQ!sr%!t\DlQ4h!sMFf!s/'r!tR4\!tR%v!vW&wO3S4x!sy=!w~/!tz+!s/%s!x8+y!sf=mQ4y!sB;!uu+q!t}-!td$z!w_Ir!sM@p!sB;uQ4k!sB>!tk2rQ4vO3S4{!t;,!#jq%!wx%!s$=!#k92!s+/>Q1:f6O2f4Q!#q|'f2!s>&5O2S4|O4f1Q!#k_Eg00nXS4}!sB:eFS4~!#l?UIg00QgS50g00o<S51!s<$!#s&$!#s#$4O2S52!#s5+!#la&1O2S53O3!sT&52Q2!zs$S54!#lx%!tIBLg00fiS55Q!sX+O7Q!u<W54Q2JQ2I!tFJQ55!sS,!tC$!#nn'!#oz8!w<9!tyX2IQ50Q!w,%53!vt'5O2S56O3S57!u:I\Q55Q!sS+!vU[7!vUO\!vU~!{&%U=S58!sB7f8O6S59!uDB6!to$h!v2a2h!v2N!tA&!v2O!y3C2J!u9,!sr,!{6F\!tS'8!s$%!#vuF!#vm$i2L4__x4!s4$Li2M4__x!sN%Mi2N4__x!sV%Ni2O4__p!$'j$O!#@q7!#B[/!#Am$3f4O2S5:!s2%2O2S5;O2S5<!#BO&f0Q5<!#Bl,5<!#Bl,f!$3p+!t&2f5f6O2S5=!sQ+2Q5=!sn/=!sn/2!sn2f8!s?&7f4!#G4,4!sZ/7!sZ->Q1?f5!sA+4f5!$;_,!s+5!#z:1!s+$L!s+$M!s+$N!s+$Of!#R~$?faO2f8Q1GfSO1fcfaf6f4f5f7f9f^O;!#n_&P!#nO$!#zc$Pi2Q!s6%6!s6$Q!s<'R2z!#o%$Ri2S2H!s2%Si2T2z!xt%Ti2U2H!s2%U!s+$D!s+$E!s+$!#nk5!s+$Hi2V2l!yd%V!s+%O4O!ve%9Q!#\>+cQ!#[{65>O3ei2W2l!#{k$Wf0O1g00X]S5?Q3vO1S5@g00AVS5A!sz'pQ3qO3S5BQ1^Q5?Q40O1!s-$2O1S5Cg00h2S5DQ!#Ve/44O2Q45O3f0O4S5EQ5CQ!#S0$!#Qk$!#NZ/4HQ4JQ4KQ4MQ4NQ4OQ4QQ!#L[$!#IK6!{[6!#?C2!#Aq-wO3S5F!#?m35F!#?I3!#?,8ff2Q!#>b&!#?9,!|_$Gf5!#?<+O4S5H!$'bB!#:fP!#7297O6S5I!#5oA3Q55Q2L!#4B%S5JO7S5K!#78XL!#78/S5L!tJH!sV,M!#7>Eg00h[S5N!tmU52Q50!#A:&!#=g&2g!$PX+O2S5OO3!t]+PO6S5Q!#8v`!#B~$\Q52O3S5R!tP,!s@+2LO3S5SQ!tI0T!tD+59!#8tR!#8l$!#8d$!#8N$i2X4__p!~+%X!|&9!#6h$5!#62'0O3O2S5U!#6k%0!$@U$5V!sG'Q1?O3S5W!#6q$~f3Q1Ff5!{V%XO2S5Yg00X@S5Z!$DU%5[Q1~Q5:Q1FQ5;f5O2O2S5\f9!#7;WO!s+$Xf0Q5Z!#7>%]O2S5]f4Q1!#pA&\O2O1S5^Q1GfOO1f_f]f5f<fEO!$2b$!#7C$!#~l$!$2z$Ci2Y2z!#~W$Yi2Z2H!s2%Z!#6m@!s+$Wi2[2n!#~e$[!#9t%!#6k->Q2Rg00Y6S5_O2S5`!#6{8aO3e!wo$?f0O1i2\1bi2]1ri2^1ln10212\12]01021112^1112?!tC$\!s+$]i2_2l!#>8$_f!#7+%3iO1S5bQ3jQ3kQ!#o@'!#n{'!tt/5_f!{q$!#8k9dO3f1Q3vQ5AQ5BQ!#e_'5?Q47!#8B%8O1S5eQ5DQ!#eg$49!#dA'Q4:O3f5O4S5fQ5e!#87h!{63!#875{!#Up&5g!sE7w!#PZ3S5h!#8:>5G!#8:$!#7}&S5i!#7{~!#7{'6O6Q!#7K$j!s`<IQ!#6IG!#FaF52!#4B'k!suC!#7;W3!t42lO6S5m!u0`5S!sz$R!sz+n!#6L3!#6NYO!#6@$i2`4__p!$,#$`!zA9!#6N$4!#6,%3!#6N&o!#6d-3!#F32!sI$pQ1>!#6H&qQ!#6>&!$&u%4!sJ%r!s2%5O2S5sO2S5tf:!#FaW!#6F%!s+$`!#6L%>f]!#8<%uQ!#6O%!#6=,8f;fI!#Ff&!#63$!s+$8!s2-Y!s+$!#63AS5v!s/$[!s+$W!#6075_!$#k$5w!#4;8x!#6'&!#5@%@!#4D%!#Dy$!#3hjQ!#DvDxO3S5y!#3h%z!#3L+!#3G'!#CzD!{\E!#?sD!#>w,!sH;!{s-I!{s`!#?C%!#?26>f4f2O2!z{+S5{Q5[Q5\Q5t!#>/9!#>5I!za$f4Q!#=k0;f<fEfI!#=m<!zTMi2a2n!$=a$a!s+%!zW;!#=\$|!zW9}!zW'[f0O1!#=MF!sT$?!sTKi2b2l!#u\$b!#={'^O1S5~Q3_Q3`Q!$1_'!$1Q15`Q3d!$/f3Q!$/f%3i!#>b;!se,p!ug560Q!$,B%!#>X$!vP&qQ3tO3S61!#>f%!#OCm!}N<5z!s/'g!#Nu7!#N<[!#M,<59!#<`%S62!}7DP!#<6Y5TO6S63!#;aCN!~?,!#?%89O6S64!~ZhB012X!s+$!#;M::Q1}Q5UQ1Ef6Q!#JM$S65Q5Y!~l$!#:{&5pf;!~u_!#:d4!#:Z&!#It5fZO!~W%!#:]`6!#Zj$W!s+%!#3+'60Q5>!#:531o!{v%O2S67!sP-a!#3-X!~R&!#IG<60Q!#Hx/!}F,qO3S68!}F&!#;h$!u@&!#5F$_!u@0!#<O'b!#<O,68!#<O/5vi2c2n!#M@$c!s+%!sk0!#5c'a!u[P!#69y!sT$^!#63'RO1Q3SQ3TQ!$Dl'!$DH15cQ3Z!$B\3Q!$B\%3^!#6oBw!#6o`w!#6o89!#6o0!#6a~!#6a&!#A-5z!#w_:q!#Mj6!#7+-!#MEZ!#Lf=LQ5I!#LfF!#L9El!#7KZnO6S6:!#K7q!#6`?}Q5oQ1EQ5V!#YK$Q5pQ5qQ5t!#6]'!#J:l5W!#J0~S6!sk%!#6Q39!#6Q6!#47-!#?>~!#?>&!{B,eQ4o!{^;f!#Vi+!#?d~!#?d/LQ59!{^j!#K$e!{d-64O8S6<!#?Q~!#?Q7Q5Vf6!{r'1~f4Q1Ff6!#bR%6=!#S[,~Q5sQ1FQ5r!sW%S6>Q1>Q5X!#cU$6O2S6?!#L8,f<!s-%S6@!#@>qW!#@>88!#LI%=!|me!s+$_!s+$a!|j0!#?k{9!#?k,!#A,+9!#?=H!~+~!~+3!#:m'!$40=f!#:oB!~7D!#J:E!}WE!#U{p!#I}+!}T~!}T'65!}E$>f6f4!|a-Q1~f5Q1Ff7!}j'!}T-6?!}T$X!%BW$!}4'!}1r!#JI98!#VV$!}1l!#GA39!#GA~!#GA,!#Fk%!#UpC|!#F#`|!#F#8A!#F#~!#F#8!~D85!$@G;e!#=Jc!~9h!#UoC!#US,!#<C~!#<C1!}m%6=Q6>!}Q,!#;Esu!#;E~B!#E4$B!s/$!#;H$!#RE,A!#E4,b!#E4<!#Es%b!s+$c!se0a!}|Y^!#</CA!#Tt0!#Tf2!uG%!#3^$b!t`0!#<O'^!#<O~!y;,5h!#v%8?f3Q2fO4f3!%3o+3!$/3-!%3l`!#tR$O!$<53!#<M~!#<M'!#_E95O6!}RZ!#jj02UQ2UQ5{Q5[f7!||R!#jF56!#:n$O!|F%!|X%!yV%C!s2-!$8lId2n!uG%d!s+%!z:0!#:r'c!{tP!#[c~!#[cK!$n~$Q1SfAQ!%$K%?O!%]j%1@>!s<-f2Q2eQ2yQ!%2`=2z!%2QR0Q!%1s'!%1h,31!$kM'2Q2xO2S6C!$;M%2O1!%2%$6D!$fl82!sL'!$fl'!%U_$!t$,S6Ef0O4S6FQ6D!$fg/AO!%,{$S6!$/y&BO2S6H!#zO%FQ22Q!%9Z$GQ6HO1S6IO2S6J!v/96!uc%hfAO1S6K!s`&!v>LAO1Q6K!$fNIAfA!$fN%AO2O<!%9n%2sOBQ6HQ6I!v+&6IO2O<f=O4S6LQ6JQ1tf4!$fF-4O1O2S6MQ1tQ3UO1S6N!sC&3VO2S6O!%4t%37Q39Q!%3pB3<Q3=f4f9!%?I/!#:nYO4Q2eQ6CQ6DQ6EQ!x+%!u<06MQ6NQ!trJ!#3{%!%DL2!%Jg_Q2LQ50!$Ky+S6!#@r+6P!#5vH!xV'~!%Iy$Q1~!%In$!#5V4!w#%1Gf=O1!%IY1!w%\S6QO6O6!%_L%CQ1PQ3!~s&!s2$AO1O2g01AZfCQ3@f?fBfAf2f>!wVj!#F%+x!#Ev1!wiON!#:tB!$QcF\!$QcP!s[%]!$Qc,!x\N2TQ1@!}<'Ff2f3O!xa/!xg4fKfMfCfH!|fg!x$c!#VqNq!$+h$6R!#Ka36R!$JWH5G!$JW,!%NtE!$9;Q!$IuH!$W9'!$Z%Y\!$Z%0!$9tf!$Hu'hO!$8q0!s}f2LQ52!s}%!%X7'!{|J!sf%]!te+!sf+O!$0Ww!$Hc11!$XM,1!$XM$!$HP&>!#cw$3O2f4!s6+2!$XU$!%Yh'Q5:!s8+!#O`X!$XT'KO2f4!#;W%KfMf5f9f?O9!}ugQO:O6i2e2Hi!s9$!#Ec$!s+%0O4O4i2f1H!s5$fi2g3Hcl!s3$g!%08$n20!#Wh&12!s/&i2h2H!#?K$hi2i2Hc!s2$i!sX+1!sX3!tH$hi2j3Hk!t,%ji2k2Hk!s2$ki2l3Hat!s3$li2m2bs!s2$mi2n1!sJ%ni2o2c!s=%oi2p1!tB%p!s+$Ko").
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
  induction n as [|n IH]; intros z w Hw; [reflexivity|].
  cbn [Z_to_le_bytes]. f_equal.
  - apply Z_to_bv8_mod. apply mod_mod8_of_modw. lia.
  - rewrite !Z.shiftr_div_pow2 by lia.
    replace w with (8 + (w - 8))%Z at 1 by lia. rewrite Z.pow_add_r by lia.
    rewrite Z.rem_mul_r by lia.
    rewrite <- (IH (z / 2^8)%Z (w - 8)%Z) by lia. f_equal.
    rewrite Z.mul_comm, Z.div_add by lia. rewrite (Z.div_small (z mod 2^8)) by (apply Z.mod_pos_bound; lia).
    rewrite Z.add_0_l. reflexivity.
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
