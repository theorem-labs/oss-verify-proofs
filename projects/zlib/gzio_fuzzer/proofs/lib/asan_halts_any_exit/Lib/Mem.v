(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Mem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Mem () := KReplay.lz_vm "##roI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C!ty;8list_ind!uC<6option00I!tz=Z00C56Stdlib6ZArith6BinInt1Z2le!u\>Z01!s`<3add!sC<6of_nat!uO<6length!t'=pow!tf@2!v025Logic2eq00C4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_memC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit3Lib3Mem2wa!zB=bool00!v><4andb!v<=lebC!z}@;bv_unsigne!wk=3ltbC4!sC&5Lists4List9nth_error!xN=to!xN$!t%<subK!}7A!yp=9leb_spec0!v^<7reflect!}Z/!sI23na!t3At!t3&!|&>tK!x/A1C!zD79False_ind!v|+9micromega;ZifyClass!u<$w_iff!sMB5mkrel!t988iff_reflK!{u;1!t'B6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!wy@!wV44Znat5Nat2Z9is_nonneg!w{<>pow_po!sN'!#3,74True!#5k=:pow!sf9!tz,:comparison!sp>7!sL%eI!v65:ZM!vA,!s\$Proof00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!#:p>4uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!#=aH1!tAD3Op205!t=E3!sIE1K!vbA!sF=!#>t&2!t}I3!w3F3!x^<8B!sJ&!sH6!{k-CZ!sT$Checker_sou!#6>7!sX-=!sX0C!{C<4f!z-5!~g%5False!#<v3!sC%3no!#8NB2!#;&A2!#7[8eq_ind_r!#@8:5Riscv7Prelude6bv_eqb!x;D1!#>Q@D!#>Q,_in_range!v483and00!stA:bv_modulus!#Abf;wa!#@>D4of_N!#9XA9and_morph!#;>Beq_iff!#G]=N!#?CB2!#:H=8inj_succK!{%@!#8H/!}DE5Psatz06!sOK2!tLN!#5YE7!~fF5!#DB<eq!#FQ<8eq!#Bm$!#4@H!#C^<8sub_diag!y?Cnot!y?%!uKF7!w7K4!vc>3Pol!#7:-!#LD53!u'B;!#D_%_rev!w-=max!#3~77iff_sym!zu>7inj!#Eh9!#Cr'@!#OB$_!#Iy$_eq!wR=max!xC$!#Nk8or!#?[G6!zWE4!uf8!~A$nd!#4w@6bv_addK!#UdC1!#H17!#Dy$1!#5Zf7wa_succC:!sre8WithSegs8bytes_at!wI3Peano2l!#;C43Nat3addC!sW9t!tmp3mrd!swp9upd_!uj$K!#:y;1!{g>6inj_le!sH+5!sG$8!us$Na!v;,!|QBad!uMq@!uM+_!#Y08!u94t!u9@leb!sFAtb!y,7su!s]@!#Tg+!sLA!#T$'3!}'%7tactics<f_equal_help!tn@!tW/!ux5;!#<k$b_max!wMp=!wM,nth!t%p?!#Yk'_write!#[a;7nat_in!#Zu=mul!#^BJ6BvBase=Z_to_le!uR%!t$<6modulo!#6O@7!sr$b!#:><6shiftr!#61f<!t:&8_mod!swg@mod_mod8_of_modw!#>7J5!sOK7!#:lD!#Ay=div!y/,7!#@Y&MorphismsMtrans_co_eq_inv_impl!#@t$ism!s`5?Relation!s6&=eq_Tran!#R+$!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%ic!yN<7add_0_l!sG<9div_smal!sI==mod_pos_bou!#4+=7div_!#m1>8mul_comm!t[=rem_mul_!#hN<9pow_add!sI>?!#3m$_div_pow2".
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
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "#&/:p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16!s2%7O1S18g002[Q17Q18Q11Q12Q!s`'Q!sO%O1S19O1S1:O1S1;g003=Q!sc%<pB1!tR$=g003_S1>Q!sG$4=S1?g004YS1@f1O2S1AQ!s8$57S1Bf2g005TS1Cg0064S1DQ17f4O2O1O2g006TS1Eg0071S1F!tW$!u4&GQ1FQ!t[%HO2S1I!sU$7OS1JQ1<g007iS1Kf4g008mS1Lf3O1f5f2O4g00:4S1M!sM%:TS1Ng00;2S1Of3g00;OS1PQ1:f2O2S1QO2S1Rg00<9S1SQ1QQ1Bf3Q1CQ!ty%5!ty%O2!tN$<VS1T!s=$g00=4S1Ug00=TS1VQ1Qf3O2O1S1WO3f4f2O1n010!s#$20000O3!va%!s+%i201xpB1120i211a!s1$1i221m!s1$2S1Xi232bspB0123Q1=Q!w:$Q!v~$Q1Bf2!tt+g00>1S1Y!wr&ZO2S1[O1S1\O2Q!vY&>QS1]f3Q1Q!s5$?4S1^Q1?!s8&Q1RO2Q1Of4Q!v;%3O2S1_O2S1`Q1MQ!sR%5!sC&4O2S1aO2Q!wS$f8f6O1!sL$<Q1Nf1Q1S!sO&6O2S1bQ1Bf7Q!xq$?WS1cO!y=$dO2S1eO2Q!vp$Q1ZQ1UQ1VQ1bf7!w;$3!t#%!vd3f1Q1?f6!t0&5O2S1fO2S1gg00@6S1hQ1bQ!t+%iQ1^g00@YS1j!s<'Q1eO2S1k!ts,7O2S1lQ1Bf8!vp$!tn$O2S1m!up'j!sP&8O2S1nQ1Bf9!sP1o!v$&<f:!v$-g00A5S1p!{}%q!u_4!sz$:O2S1rf;!ui%S1s!sk%!ul7!tU'9O2S1tQ1Bf:!tU1ug00AUS1v!t]1sO3g00B4S1w!sk$rQ1Bf;!sa,S1xO2!s@0@!sv%yg00B[S1z!z9$>!sI$>f0!zP$0!s4%Q1>g00C@S1{Q1jf1f0O2O1i241y!sM$4!sS%S1|!t+$rg00C^S1}!sa$rO2Q1x!tB&!t#-@O1S1~!zf$D8S20!tM'!s%/B!sX0!s19B!sS'}!tu%D^S21!u'+EAS22Q1B!u'&4O2!s^$2i251n!s1$5S23f;f;!sg%f;O2!vS'Q1~g00EeS24g00FJS25!tj-C!s%$!tb825!ss%Q1Cf0O1!tB&0S26Q1cQ1@!sD'@O2O<OBO<f0O4Q!wP$FiS27Q1[O1!~_$@Q1\!vA$GNQ1GQ1HO2S28!w\$@Q1GO2S29!sO'H!xN&@!~l$!#7q%2:!s/';!sN'!s\$<g00H6S2=g00HR!t&%f1O3pB0000i262Ha!u+$6S2>Q2<Q2=!sf'!t'+pB1!sF$?f1Q1}g00I6g00I\!t4'O2Q29eO1S2@Q2:p-!xQ+Yg00J=S2AO1Q10Q2AO1g00JiS2B!w|%KGS2CQ1>O1f1g00KeS2DQ1>f2O2S2EO4S2Fg00LCS2G!sL$g00LaS2Hg00MES2I!s;'N0S2Jg00NOS2KQ2Kg00NoS2Lg00OOS2MQ!sQ&Q2JQ!sG$Q!sB$P3S2N!tX%P^S2O!s1%QAS2P!#:Z$2S2Qg00QfS2Rg00RMS2SQ1>Q!sQ$Q14O2S2Tg00S0S2U!xY'S2VO3O4g00SSS2WO7g00T3S2XQ2KO1Q2H!t\7Q!ts9Q!tn$Q!t3$TUS2YQ2QO4Q2WO7S2ZQ!sz&g00U<S2[!sh7f4O6S2\O8O8g00U`!sJ,LO2S2]g00VBf0f2!zk$MQ1p!#8Y%Mg00W4f0f2O2Q1pO3dg00W`!u\%f1O3O4S2^i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!z1$:i2;4__x!|E%;i2<4__p!sB%<!y]-jf1Q1Bf0!#4y%Q1?f1f2O2f4!#<s-!zd$:!s+$;!s+$<f0g00X?S2_!#6j%!wc$`fAf5f:O5i2=7__arith!tk$=i2>6__sat2!s6$>i2?!s6%1!s6$?!s<'@4cstr!s4$@i2A2l!sF%A!#<2'!#900Q1p!vt$S2aQ!#8`:ei2B2l!#3^$Bf0!xA$X\S2bQ1uO1S2c!wd$!t$&O2S2d!t9;g00Y5S2eO2S2f!t>=!#5i$f0O1i2C1bi2D1ri2E1ln10212C12D01021112E11125!uY$C!s+$D!sc$Ef0O1Q2bQ1gO1Q1iQ1kQ!#<T+!#<38Q2ef!u5$gQ!#;b>uQ!uV;2e!vi&h!uQB!tl&c!sp?!vC%i!w[?F2n!w[%Ff0O1!v:L5!sTK!tj%Q1Kf4Q!#Fv$Q1Zf2O4!xA-RQ!#FJ-\!#F>$!#?f,!#Ey;ei2G2Hl!t`$G!#83$!#:?$!s+$!|v%2!#Ja&X!#EkBYUS2jQ17f6f5O3!#Gp$!#Ef&Z5S2k!sa$L!tu&F!#6?'lO1S2m!sC$!ub&!s2$!#II%ZSS2nQ1:f0Q1Lf5O1O3g00[@S2oQ17f9O2S2pf6!vn$!uU0!u:%f0f7f3!vM0`!vM$_Q1Bf4!u6+Q!u1%8f7O3S2q!#I~+!vf&2q!#CN&_!#L?%3f5f3!tC3S2rO3!tH$CQ2k!t@$!tF+OQ2l!#HM%!wu&!s7$!#KB&6O2S2sO1S2t!tH/f6!tG'QQ2l!tH%!s{&!v6%2!y-&O3Q!v1%7O2!x]7!s41!tc$!{]$0Q2rO3i2H1o!u/$Hg00[b!#MI%g00\US2u!#>1&Q!#?A%Qg00]0Q1:!vE%g00]Yf4Q1wQ!sR,_O2S2v!sU$_Q1EQ1Gg00^iS2w!s^$S2xO2S2yO2S2zO2Q2uQ!sT,IO2O2S2{g00_GS2|Q2vQ2zQ!su1!#BS/HO1S2}O2S2!#Dy$`0S30!s]$vQ1}p-0Q2vO2Q1J!s1%Q2vO3eO3Q!#Fm=|!t8$_!#C'&_O2Q2yQ2~Q!#Ez8E!#EzEE!sS'!sy$!#Eu&Q22Q1E!#Ep2!#3/$!u^$G!tR'GO2Q2xQ2}Q24g00`VS31!tQ,2wQ2w!tI:31!tC'w!#Ea-Q1:Q1H!t,'H!#E^$S32O<O6f0O4Q2{Q1w!~M&5!#O=$a4S33!zt&8O2S34O1S35O1S36O2S37!x-$!sZ,BQ1CQ!sK%8!~W,!~{&S39!wJ-?!u40?!s='{!#=i$0O2O!#4D$!#K/&3:Q37!t5&!um/!#>M%!#3k'3;!sW'<Q38O1S3=O1S3>O2Q!#K7^23f5f!#IZ%f5O2Q36Q3>Q24Q!#J@K6Q35Q3=!sZ&!s]+3!#W<$CQ3<g00aSS3?Q34Q38!wq&38!wq$<OBQ1I!s%$!x0%I!#?J%>!s=%O3eS3@O<f2O4Q39Q27!w~&9O2S3A!#J{+CQ3AO1S3BO2Q28Q2;Q2>Q2?Q2@Q2:!tb&2jQ2Ag00b7S3Cg00bcS3D!#G9$cLS3E!u-&!s%%1cO1O1S3FO1S3GO2S3HQ!sT$Q!sO&FO2S3I!s4&1cO2S3JO3S3KO3g00d5S3LO2Q1YQ2A!#5J$!#J>$Q2FQ!#Ic%!#GPXVQ!#GK-Q!#HD_!#Ib$T!s/'QQ!#I[%!z6,MO3S3NO3Q2Yg00da!sN$!sK%GO2Q1:O3S3O!t[h!uO%T!#It&3P!#It,eDS3Q!sc83P!#JxBQ2RQ!tq+O7O8O8O8Q2]Q2^!#IK$!#I?$!#I6$!{=$:!s+$;!yM&!#>l'1!#>q%!v<,R!~c&!zD%f2O2S3S!#99'f3O2Q1jf3!#8^%!#IC1!#II1f0!#<:+>O2O1f;f4f5f9O!#B/$=!#Hr$i2I!#I&$0!s6$I!#I0,@i2J3Hl!s?%Ji2K3Hx!s3%K!|d,PQ1:Q1Lf!u8$f4O3Q2k!~\$!sD$J!#>121Bf6!uh/TQ1f!#>@%fQ1BQ3TQ3B!#>-/9!#>-&fQ3T!#>--g00ehS3UQ1ff0O2!#>+%:O2f7f5!#>+B!ta,f6!tQ1f6!#A;2:f9O3S3V!#A;33V!tj+f6!#A;%!tJ6O3i2L1z!xs$Lg00fEQ1af5O2Q1^!ve'af5O3Q3U!s@&S3WO2!s5$!t$$!#JC&!sR%bf7O3!vz99!vz/XQ1nO2S3Y!uR$n!v}$X!y',<O2S3ZO1S3[!w70<!uK'nQ3X!w7/f1!w&&=O2f:f8!w&N9!tY$!tV+!#ax$33Q3ZO1!#E02!w:$=f<O3!tW+f9!v|&!tD6!#Lp$!v8%lf8O3S3\Q1]Q!uu+]!#f>$!s7'Q3YO2S3^!vP&:!vP,Q1tO2S3_!w4'!}[$;!sF/rO2S3`!wA2!#fq-!vr$aQ1BQ1Bf=!wS/b!w?,@O2S3!#bZ$3dO2S3eO2S3f!wE&@!ul&3aQ3b!#dF%3g!w@&AO2!w+>=Q3a!w+%!tR$f=!w+'c!w+:Af@!w++3af=!w+&>f<!#I?33h!#hK%Q1Bf<!v3/!uo$;O2O2S3iQ1h!u0$!uN$j!#gf%!s7&Q!u_%!#hK,=O2!vJ&!#8s,!vG,A!}$'S3l!w['!#g,&>!sa+?!sa7B!sa,m!wv1!#hX%fD!un&2`Q1BfA!#Bg-!w:%n!w:&EO2S3o!w=>AQ2`O2S3pQ1S!su,!w@$!t[%D!sy$!wG7EfD!wG+2`!ug&3fBf@!wG5q!#i~0?!uw+@!uw7C!uw,rQ1]!ts+s!#o4%!s6%Q3pO2S3tQ1OfB!t#&A!s\%u!{m+fC!s@&B!s@%v!vo02a!vo&H!#lH/DO2S3wQ1BfE!vy5x!vy&IO2S3y!vy:!|f%!sj+!vn-H!vn'S3zO2S3{!vt2IfH!{=,wfE!vt&FfD!vt5|!#pb&D!u/&C!u[%}!{0$wQ!t0%~!{0'!s7%Q3{O2S40!{0,E!wT$fF!tv0I!xf,S41!{$3F!sY%G!sY0J!sY/2!w/9L!w/0HO2S43Q1BfI!w//S44O1S45O3S46!w5&MO2S47!ux248!|$2!vc&MfLO3S4!#<m&43!wt$4:O1S4;O3S4<fJfH!vo44=!ze1G!u\%H!u\0K!u\/>Q!#qi&Q46Q4<O3Q!#qa$!uL+!s`-LO2S4?O1S4@O1S4AO2S4BO2S4C!sX0BQ1CQ!sN%D!z=02S4E!#RB@43!sm$}Q1>Q43O2S4FQ4B!s~&!#PN,<Q4DO1S4GO1S4!wK$I!#MRbIf!#K~%fIO2Q4AQ4H!#MRQ4@Q4G!#MR=Q3?Q4?Q4D!uW'D!#MM&O<S4Jf0O4S4KQ4E!#Wa0!x8$!xm$!wF$M!w2$LQ2yO2S4N!#WS$!s<+!#WS%4OQ2|Q4MQ4N!sB,2~O2Q30!s=$M!#W-%4MO!#W-&!s=$!#W-E4L!t7$!u9%L!#W-'!#TU%FO4S4PQ4O!#TX+K!y[0NO2S4QO1S4RO1S4SO2S4T!#TS-K!yX'!sK$U!yX/!#TS$4V!#TS=3:Q4T!sm&!yG1UO1S4WO1S4X!#SpdKfK!yD&KO2Q4SQ4X!yDSRQ4W!yDCQQ4U!w1'U!#Sk13@O<fHO4S4YQ4V!#ST+OO2S4ZO1S4[!#SW+4ZO1O2S4\!#SW4!#uY-Q!#uT-!#R<c!#QH&3MO3S4]!#RJ/S4^!#Pp`Qg00fgS4_!#Pu,4`!sz,\O8S4a!#P'H!s+$<S4b!v&-?Q3;f1O!#N&%f2f1O3!#qz&S4c!#q}:S4df0Q!#q{'PO2S4efQfDfH!#Ob&S4fi2M!#O_$4!s9$Mi2N!s6%3!s6$N!s<%!#Oo$!#Oh$!#Oa$i2O2l!sJ%O!ti&<Q!#9;'2aQ!#8g:gO3ei2P2l!#_Q$P!#ou&4>O1S4h!#8T-!sg%O3S4i!#47/!#76$j!#89%!#4,$k!#4,%!s<'!#4,&lQ2|Q4jQ4k!sB,!#4,'j!s:$!#4,$j!#4,+jQ4j!#4,F3!s%$F!#3}0EO4S4mQ4l!#3}+J!#3}/MO2S4nO1S4oO1S4pO2S4q!#3}-J!#3}&!sK$r!#3}5s!#3}Aq!sm&!#3}0rO1S4tO1S4u!#3}dJfJ!#3}%JO2Q4pQ4u!#3}RoQ4t!#3}BnQ4r!#3}&r!#3}6GO4S4vQ4sQ27!#7O%w!y='UO2S4x!#`G54bQ!|'1OO2S4yfPfCfG!|',z!{i->!s2-!{o0!{c6f!{c<{!#y9/!#u@:i2Q2b!#YY$Q!s+$!#ut$A!|9'3}O1S4|Q3~Q40Q!#E%'4!tX5g!tX<}O3f1Q!#BT$4iQ!#>+$!#;u$!#7l$4[Q!#7J6Q4f!v4G!s+$PS4~!v=6h!tc;5!#y}'!ua%!~l%4iQ!|^%!xU%4wQ!xB9z!t`-?!s2-!tf0S51!t`6i!t`<2!t`'!#zgD!wq/5!sTPB!xG+rO1S53Q3sQ3tQ!#N:'!#N%2fQ3xQ!#MG3!#L2%3}!y-<!z],6Q!#Iw354Q!#I'%!#HY/7Q4<O3S55Q!x:-54Q4g!wr7!s['!#7`'56Q!w8-54Q!{i,F!vBV!{[>54Q!{;056!{;U!ySB!s+$A!uD/!zp,B!u|-56!zpO!t=%!#eH/!tC/!t=02O3ei2R2n!#rN$R!vaP!{%~!$-T+3iO1S57Q3jQ3kQ!#ZO'!#Yu12gQ3nQ!#YE3!#X'%3r!{hCh!{hah!{h98!{h-!#i5$IQ1!#i5&!#SB$NO2S59!#S$/NfMO3S5:!#S$$f0!#Tk%3!$%$%L!sq%Q1@!sr,!sh+!s\$f0!sU01}!tx$!sF$!#S~%@!sG$2Q1VfIf!$+i$gNfIO1O6Q43f@O6!t#'8!}O:56Q1wQ2bQ4C!#BM%EO1S5;g00h0Q!#S='4IO2Q4JO3f0O4S5<Q5;!|NG!#F',!#I25BQ1>!s+'DQ1>f3O2f3Q!$?h%O4f1Q2EO4S5=!#I[Ag00hYS5>!#HrVQ2R!#tG3!$?4$5O2S5?Q3MO3O3!#I6&5@O6S5A!#J7a!tC,4]Q5?!t,-B!t$,!$>}85O6S5C!#sZJi2S4__x!yY%S!s+$<!w[1!$=c'3RO2O2S5DQ2_!#Jb%5EQ1jf!#a~&1!#h~,5Ff3!sU%Gf5!$>4?S!$>:&Q2_Q!#b]'TO2O1S5HQ4efQf7f!vt$!#5A$=S5!#58$!#6sFR!#5\+8!#99}8!#99\!w4,2jQ2AQ3C!#}n0!#~9%2S5Kg00i=S5L!#~b$if!s-%jG!w;+MQ3JO3O3Q!#~&[!|2;ZO6S5N!z:+!#QLP!#QI-f0f!ty$O!y\-PQ!#QC<!y-%!xt$<!#Q6,5Q!xqL!#<f,8!#<f<!#4aKQ!z<&!#FFAi2T2n!$En$T!tO0!#DG'!#<r~!#<D$!#D?Di!#;U`i!#;U8R!#D?055!{tW!#8_5!#86CQ5@!#6wB!{G:5BO6S5S!sd+!#6@L!#68;5DQ5G!{L-T!#5_HQ!#5=+U!yy-!{JLR!#=_,!{J[!u>0!#4E2I!s/&5K!#3tA!wuE!$0OE5?!#;A'V!xJD!#<eC!#_D,!xP%!xRb3S!#;G&f1!$D=$2!x`-W!wZ$>f3f2O3S5Xf6!$0A@!#;V4!#;G&4f7fHO!tn%!$0G$!#SMFT!y+0{!#4#XE!#;CCR!#MV]!{J&!uDGB!uD/5!$PG1!#7nV!u\%M!tC-!#c57U2n!#c5$U!tO0!#7n'T!vmP!#N8~!#N8Ki2V1E!sY$Vf!#N=&\O1Q3]Q3^Q!$-@'!$-%13fQ3g!$'c6Q!$'c%3i!#N|A1qQ3n!$$+6!#O#LaQ3x!#|x6!#:SLa!#gG'!#:V2Y!#:V+g00jeQ1JQ25Q33Q45O1S5ZQ4;O3S5[!~6%Q1Bg00kPS5\Q1@Q44O2S5]!#G'-^Q!sA&:O2S5_!#g>$!#c9%JQ25O1Q1C!ss%O1!#cU$g00km!t-'Cf1!sI$f0!#6W$JQ25f1f0O3g00lJ!$HQ%!#I3$!$HQ%Q5ZQ5^!#dLB5Q5]Q24Q1>!#eO,U!#eI/CQ1>!u5%f0!$jG'5`g00lmS5aQ44Q44!#e8&4!#e8$Q4;Q5_!t#D5`Q5aQ4:Q4:!sg':!sg'!#3@8g00mZS5bQ1@!$$H+LO2fMO2S5cO2g00n<S5dQ2uQ1jQ1@Q5c!}e&!u<&!s7$S5eQ5cO3!#lb$1?Q5cQ1@!sO,eQ1@O3O2O2!s[&!t;+MO2fN!#jh$>Q!tW2NO2Q1BfO!$%v/5fO2Q!t_0f!t_3fO2S5gQ5f!t_/f!t_0g!t_64yQ1BfP!$#~0!w8$!#=^5!#B/0!#K'<33Q3GO1S5hO1O2!#=y&L!s+$M!sM&5hO2S5iO3Q3KO3S5j!#>:&!s{25i!#>a,!so2IO3Q3JO3S5k!#>z+!sf55k!sB45j!#?O1!s$%!#V,2Ef1!#V2/4!#V20O4!#V&DnVS5l!#>~7!$I'9!#T996O6!$ICC4_g00o:S5mQ!#VX'2P!%&k+O2S5nQ3NO3S5o!$Ik'!tW<!t<?5oQ2YQ2V!$LL'!tiD!sS,!tC$!#B]B!vRQ!#D&BRQ!v2%5nQ2QO3S5p!u/I!#Z;$3!#7''qQ4_Q!sc+!vZ[p!vZ2!x`97O6!vHG!t9@3NQ2YQ5n!$Q;3!s[?4]!u\$q!u\'!#FYQi2W4__x!#9:$W!s+$<i2X4__p!#8I$X!#3Q55dQ2uf4!#4Y$f0Q1Vf3Q3RO2S5r!#5$-r!#5$,!$rs$!#5#%!#5s,1Vf4f3O2S5s!sQ+2Q5s!sn/s!sn$f6!#5E$?Q!$gW$!#5[&!$L?$J!xq$lf4!%1g0!#H:?W!#H@$!s+$Xf0!tL&6!tw$!tm+!#89%TO2S5tQ1BfU!#6~15tfUf6f4f5f7fHO9!w1$=i2Y!$%L$6!s6$Yi2Z!s6%!#Bn$Z!s<'[2z!$%~$[i2\2H!s2%\i2]2z!#ES$]i2^2H!s2%!xA%!#GH4OO4Q5[g00o]!#@F%!$<&%L!#}m%!$A>/1S5uQ25!#AS&TQ17fN!$=q/J!#:v$K!$Aw2!#i</OfNO3f0!#hV'5!#hV/5:Q5u!#hQ$!tY&!#i\$f0O6i2_1H!u/$_!tS&5Y!#Qs,Pf!#wq/!#gzh!#VAE!#PSC!#eZ-!#Pu9^!#W,Y4`O6S5v!#Q[/S5wO8S5x!#W7dEQ5GQ1?Q3R!|y%y!{Q&4f3O3!#Qn'f7!#Qv&z!s/'{!#QhT7f@fDfHO8S5|!{q%!s+$!#OOFF!#M~+YQ!$%0I!s_$!#Lz-A!#QmCYQ!$$Z[!$8~^!#dt,!yT]!y8,2\O8S5}!y3P!y,-5PQ1?Q5Ff2O2S5~Q5X!xv,!#]E%S6!#6C@!#ey0DfHO6S6!%&@$=S62!xeGS6!#5/$P!xh/!$'[;!#U9L!tL&!$'aB6!#6m$R!tL0!$'G~!$'G1!$'?H!#RT`f!#RT:65!$'E5!sP%!$'H$66!#f=~!#f=R!#ey,x!#eygTQ!#55HQ!#4vS!{4,65!#|L7}!w0+O2S67!sS-!#tWz65!#5K0!x[-!$0H'68!x^&!{}&A!u=/!#pN868!}K&!}~&T!sY0!#oX~!#oX'!$,LV!$,DH!#]F`h!}pdh!}p<9!}p1!}_Z!$L`TZ!#@lZ^O6S6:!}x,!#:U\OQ5~!#:H'Q!#:@BQ!#:-+;!s/$!#:-C<!s/$!}x-9!$/F9!{a+!#:-G;!tF-!#:-=!#3j$R!tL0!~q|9!~q-!#43+9!~IC!#HX~!#HXl!z+/wO8S6>!#Gmi5y!z=,!#GO'6?!#9@x!#6N,9!$#$~!$#$Y!#56`i!#56;@!#569!|-&!#:7,@!#{;9!#:7+<!vg3@!#uh|6@!#<T0!#<@'!#Ax~!#AxU!{sgDQ5TQ!{^{B!wu/!#xA8!#4>[!#i&:3H!$$ec!$$8f!#P5,!wm%!$$8d5WQ1?f2f3!$$3,Q1?!#^m$!s9/JQ1>f5!%/s$!#Os&8!xP2!s+5!$$UI!#P1$9!xx-!#|pA!s+$U!xx0!#|j~!#|j~!sT+Vf0O1i2`1e!sY5`!sY4!#6-/!%0:'5!#y`,6AQ!%lA$SQ1aQ1BQ6A!%?9$2O2S6B!#`l%8!#`l&aQ6!$~%%S6C!s~&3WQ2pf6f4!#7-2!#7~1!tT-f5!tD1f5!$B_'!#aS%9f8O3S6D!$~K&O!${o&6!%%5&!%36$O1O3!tJ7S6EO3e!#bm$!%P>&2f0!$K='!t[%6BQ!u=+!%M[$4!%Pk'!uKI!t5$i2a3Ewa!w:$ai2b2Hx!s2$b!%Qy-Q!%Qt,4O!%Nd+8O2f!xr%!t$0!x\$1S6FQ2mf6f2O4f5Q6FQ2lf2!$e~+3!$e~%2sO1S6GO1S6HO2S6I!$et-3Q1BQ2t!$el46J!$el@6I!se&!$el/2tO1S6KO1S6L!$eld3f!$zR%f3O2Q6HQ6L!$elQ6GQ6K!$$FA2s!uw$!%Lf$t!$el60O4S6MQ6J!$rk+7O2S6NO1S6OQ!$rk'6N!|F%P!#Ht51!#M'5DQ1>f1O2!#8IB!%C++!$:;F4]!#qf'!#8'@!xI'@f0!x~&@Q5F!%kv/:f0f9f7O!#^1$!%AT%!s+$!$[$5Q!vB%6OQ!ux<!$SV;Ef1!#|=+!$uth!s/%5q!$Rj%Q2YQ!%Gk5!sqE4]Q5q!sf2!%FZP!|x$0!vz$!}2-!#dO%!s8$!#;64f0Q3[f9f5O3!wBGO5O6g0109!#5&%3O1g010^!s5$!~:%g011AO3O3g011]f3O1!#5H+!%ap,!#6b$7f6O3S6Q!%a|?!#7=&6Q!#714Q!%b1>!v=$!%b';i2c2IH!s2$c!s+$!%^k%f0O5!s6%o").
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
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "#%~^p%1p%2p%3p%4p%5p%6p'2g000PS10g0013S11g001QS12Q!s%1g0026S13O1O1S14O1S15O1!s4%6O1S17O1g003=Q10Q11Q!sD%S18O1S19pB1000g003_S1:g0000S1;Q!sD%<Q1:Q1<g012iS1=f4f3f2O3g004=S1>g004YS1?f2O2S1@g014?S1Ag014YS1Bg00=4S1Cf3!tO$64S1DQ18f2O2O2Q!s2%4O2O2f2Q1=f7f6f5!t'$\US1EQ1>Q1?f7O2Q!s3$g0057S1Ff7g005TS1G!si&6O2O1O2g006Tg0071S1H!v8$!v0&IQ1HQ!v$%JO2S1K!sR$FJS1Lg0150S1Mf0!sr&7O2!sD$7OS1NQ19g015HS1Of:g008mS1PQ1Ff9Q1Gf1O1!tG+<VS1QQ18f8f1O3O3!vs%i201ipB1120O2Q1=g007iS1Rf9Q!sn%!u2&f5O3f8g016YS1Sf7Q1Cf6!s=%O3f0!v#&9!v#'Q1Ff:Q!uu+9!tT%Q1KO2Q1LQ!uD-:O2S1TO2Q!uB$Q1Of=!tH&<!u80Q!u3%;!u3/!u-,!tB';!tB$T!t;;;!xD%!t8'>!t8&=!t87<!t85Q1=Q1R!to,f:!v9$9O3f<Q1Sf;Q1Cf:!s8%!v4+!t,%!tO&<O2S1UO1S1V!tp9>O2S1W!ts/A!t<&@!ts7?!ts5g0180S1X!wY&?!v=/?!tX+Q1Sf>Q1Cf=O1f<O3O2S1Y!vU+S1Z!tf1Q1Sf?Q1Cf>O1f=O3O!|\$[!tt+Q1RfB!tw&Af?!v5$>O3!s8'!u16Q1Sf@Q1Cf?!sQ%S1\!uB5S1]!zz$B4S1^Q1AQ1B!u&&Q1UO2S1_Q1WO2S1`!uW%g00kPS1aQ1?f=O2S1bQ1VO2S1c!uo$WO1S1dO2S1eg00B[S1f!u]$:!t%$G!}w$18KS1gQ1_Q1F!s@$!ss$0O2i211xpB0121S1hf=O1S1i!t,$g00D8S1j!sr$L!sx':Q1:g018mS1k!t'$!s%%Fg019MS1l!u?+ig00EeS1m!sZ$!sc+CQ1:f0!t?%!s`$hg00lmS1nf=f=g00C^S1oQ1:f=O2O<S1pQ1UQ1VQ!s;$!un&qOBQ1WQ1d!s<'!ut$rO<f9O4S1sQ!v$$FiS1t!z?&?O2S1uO1S1v!yX%!tJ$!s7$wO2S1xQ1t!vh&y!sG'!s{$zg00mZS1{Q1?f@O2S1|g00n<S1}Q1Eg00@YS1~!sC&!yO$!v{'@O2S20f@O3!zj'f@Q1?!sL+20Q1?!z2&21!s[&AO2S22!w&$0GNQ1IQ1JO2S23Q!t3$Q1IO2S24!tq'JO2!s?'KO2!yz%S25!s/'6!sN'!s\$7g00H6S28g00HR!t&%f1O3pB0000i222Ha!w_$2S29Q27Q28!sf'!t'+!{#$2S2:f1Q1og00I6g00I\!t4'O2Q24eO1S2;Q25!u>%>1S2<g00J=S2!y1$;Q2=O1g00KeS2>Q1:f1O2S2?g00LCS2@Q1:!sE$LaS2Ag00MES2B!s;'N0S2Cg00NOS2DQ2Dg00NoS2Eg00OOS2FQ!sQ&Q2CQ!sG$Q!sB$P3S2G!t^%S0S2H!wn$?O2S2Ig00TUS2Jg00P^S2K!sA$3O2S2LO4g00SSS2MO7S2Ng00T3S2OQ2DO1Q2NO8g00U`!tA,EO2S2Pg00VBf0f2!vA%:4S2Qg00A5S2R!xm%!s6$W4f0f!vP$RO3dg00W`!td%f1O3O4S2Si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!x3$6!sr$>!~E&S2T!s3&!w1$U!x<-6f0fHf>O2i277__arith!sv$7i286__sat3!s6$8i29!s6%2!s6$9!s<':2z1!s2$:i2;2H!s2%;i2<5cstr0!s5$<i2=4cstr!s4$=i2>4Hkl!sB%>Q1XQ1ZQ1]g00Z5S2VQ1L!~?$L!#80%@Q1Gf0!#7o'i2?1n!u\$?Q!~L$Q1vQ1xQ1yQ1zQ1|Q21Q!|T$Q23Q26Q29Q2:Q!zQ'!s>$<Q!zJ2JiS2W!sA$!zP$!}L$Xf!zd$GS2Y!xO$O4S2ZQ!z_&Q2A!z&7Q!zA9Q!z<'RMS2[!t6$LQ!z&&!#Ag%2S2\O3S2]Q!zJ$da!sL$!zh%IO2Q17O3S2^O4Q!zM%_Q!zH+_O8Q2PQ2S!y@%!y4%!y'%!x{%i2@4__x2!s4$@!u{&!vz%0!y%%`!#=N%!s:$1!uv%a!~X36!s+$@f0!#>:+GO2S2bO1S2cfHf:O!tK%7!y2%!y>/!y8%!y2%!y%%!xy%!xq'Yg01:0S2d!#=X,g00jeS2eQ1`!xT$!#:w2Q!#:r%cQ!#:F6Q!#:A0Q!#:<,bQ!#9O+!#9D,rO<!ygZ!yj5Q!ye&Xf1!yj&3O2S2fO4!yX_Q!y5$!yP%g00QAS2g!yU+h!y2+i!y2,i!y2C!y&%i2A4__x3!s4$AS2j!ve->Q2`f2!y4%2af3!y&7!s+$AS2kf0Q2c!y6,EO2O1S2lf4f8O4!y3YO4O4O6!xI$[g00o]!s1$!#CH$\O2S2m!#C^%2f0O!{J%?!#ER'@O2S2nQ2d!#Bw,Q2e!#BV+?O1!#BN$2oQ2n!{j'!#=#%?O2S2p!#>K$2qQ1GQ2nO1S2rO2!zM92oQ2q!zMN?O1Q2pQ!#A^DQ1nf?f?!#A%$f?O2O<!zu,BQ2nQ2r!#AF%2rO2S2sO<Q1^Q1Mf1Q2m!#>h%Gf1O!sw$2mO1S2tO2S2u!u@-M!t;$~g01;NS2vf1!sY+!#BH$!#Fp%Q2mQ2t!t='tO2O<f0O4Q2uQ!#FQ-@O1Q1uO2S2w!wT&AO2S2xO2S2!#BF$FQ20Q1wO2S2z!te$xO1S2{O2S2|!w#:w!v[$hf@O1S2}!sc$!w6N@O1Q2}!w6J@f@!w6&@O2O<S2~Q1uQ1w!v+'wO2S30OBQ2xQ2{!v,'{O2S31O<f<O4Q2|Q1tf3O1!#B&&Gf!}d$Q!#Er'CO2S32O1S33!sJ+Q!s7%4O2S35!sQ,BO2S36!sr-Q36O1S37!sv-Q1SfEQ1CfDO1fCO3O2S38!sY08!tN%{Q1?fEO2S39Q1}Q1E!#Dy$fE!#FG1!sI$:fE!#FG,E!#FG-3:!#FG+3;!s[&FO2S3<Q!#6072jQ2k!#9:-LO2S3=O1S3>!s;,JO!uy$?f4f:!#3?&i2B!#?h$5!s6$Bi2C!s6%!sF%C!s<'D2z!#5?$Di2E2H!s2%Ei2F5cstr!#@M$Fi2G!s5$!#@>$G!#3}4i2H3Hi!#@2$H!#42&!|\$nO2Q2VQ19Q2QQ19g00:TS3@g00;2S3AQ1FfBf@O2S3B!s2$Q1Gf2O1O2S3!x\$Dg00<9S3EQ3CQ1FQ3B!yb$!#Tv$!#Ra$Q1Cg00=TS3FQ3CQ3BO2O1O3!sE&Af2O3S3Gn010!s#$20000Q19!#Qr$f0!#QE+!}?$AO1f@O3f3O3O3i2I1o!{Q$I!u</Q3@g01<0S3H!|7&f2O2g01<PS3If2Q2w!to/g01=0S3Jf2!sT&O2O3Q!ta<!t2+Q!v>%C!~i$3K!s2$!{|+S3!xz$MQ3EQ3L!v9$KQ2r!v90@Q1CQ3FQ3LQ3K!v40Bf3O3!tN1f0O!#:q$Ig00>QQ3BQ3CO2g00?4S3NQ1>!s9'Q3DO2Q3MQ2QQ!s?%1FfDfBO2!s/$Q1Gf4!u[$2!uG2f1Q3EQ1FfFQ1Gf6!u=%OQ1F!s:$fDO2S3PQ!~&%QO2S3R!uA+C!uA'OQ3P!uA0Ef6O3S3S!vl2!vc,H!~A'6O2Q3If6!#6q%DO1Q32!vO0CQ3Jf6!sC&!wl%!s~2O3f!#3#$FfEfC!uh%EQ1Gf5!uh%S3Tg00@6!tw$!u:$U!vB$~!s7'Q3RO2S3V!v$&GQ1Gf7!#3m$!u}$G!#3\$!~:'!v2$WO1S3X!t,%Y!w<'~Q1FfHQ1Gf8!se-HfFO2Q2l!sS%Z!yh32Rf!w;$[!ug&G!vu&1FfJQ1Gf:!sq&fJfH!v8$1O3S3\!sT&If:O3S3]!w1AHO1f:O2S3^Q3If:!w4&HO1Q2b!w40GQ3Jf:!sC&!w4%!t%2S3_!w7%!uc$IQ1Gf9!uc-IfG!vJ/F!#\N$O2S3`g01=G!t\0a!vT$A!s:-Q3^O2S3b!u-&IO1f;O2S3c!w%'!sS$JO1f<O2S3d!vk5Q2!x;$e!uG&K!vl,NQ1Gf>!vl'NfL!vl,f!sT&Mf>O3S3g!vl:f1Q3If>!v]&LO1!u\&K!uX%hO2S3i!vj+KQ3J!#J,$L!vj'!t#2S3j!vj%!uL$KO1f=O2S3kg01=mf>Q!sx%l!uo$M!s6&Q3iO2S3mQ3If?!tX&MO1Q3=!tS%n!vH'Mf@!sE&N!tw+M!x[%S3o!vW1!vL'O!vL,RQ1GfB!vL'RfP!s_%pO1S3qO3S3r!sZ&QfBO3S3s!uQ3t!t''!{?'OQ3J!#7w$P!#3m$uO3S3vQ!sa5w!v4%Mf!#Bi&O!u8+N!u8'xg01>SQ1LQ19!t/'O2S3yQ3yQ3qQ3uQ1o!sE%!#If$Q3yO2Q2e!up$L!sI%O3!#>k-Q3pO2S3z!s4'F!uy&!#>T%PO2S3{!tL%|O3!#Cg,NQ1!x{$G!st%O1!#CS$g00km!t/'!#F:&f0!#6#$NQ1Lf1f0O3g00lJ!s1$2O3i2J1ypB012J!#CV%3qQ3z!#CyHQ3pQ3p!#CP%3pO2O<Q3uQ3|Q!#d89?0!#E;,:!v#-F!t^&2i2K1m!t5$K!#Ka$g01?P!#>S$B!#H$-!yA$S3}!xN&Q3{!#E}IPfP!#E}%PO2O<S3~OB!#Is'B!xo&P!xo+OO2S40O2S41O2S4!#J7&!tZ$F!tD$GQ40O1S4!#C[$44!#J?4Q2v!u8,3}Q41!#Hd%PO1S45Q43O2S46!#HgMPO1Q45Q3~Q40Q43!v5&!tQ$BO<S47f0O4S48Q44!#K&&CfQO1fCO2S49Q1>!y{&QO2Q1GfC!vl$4:!#V49!sb$Q1hfQO1S4;!w0JQfQ!w0&QO2O<!#@H$C!x3/!tE$O<S4<f5O4S4=Q4:!wP&D!wF&SO2S4>O!w>'D!{^%4>O1S4?O2S4@!w69D!sT+!t;'DO1O2Q4>Q4!#O~%Q4?!tf$BO4S4AQ4@!#NM/S!xq+RO2S4BO2S4C!s8&TO2S4DO!#R\0S!#:#$4BO1S4!#=X%4DO1S4FO2S4G!vz94C!xz&SO1S4HQ!s`%!xwLSO1Q4H!wWJSfS!wW&S!}b$4BQ4E!v&'EO2OBQ4DQ4F!s9'F!v=$OO4S4IQ4GQ1tfF!#M3,fF!yL%J!#N2+VO2S4KO1S4L!#MZ+4K!sN%M!sN,UO2S4NO1S4O!sN-N!sN%P!#N,%WO2S4Q!#N,/!#um&!#N,&!sI$RfW!#N,,W!#N,-4R!#N,+4S!s[&XO2S4T!sk${!#6w+KO1f!~F$UO2!tB/Q!s7%!#7],4!u4$VQ4U!tE,Q4U!tF0V!tF+!#8+/LO1f!#G=%!tL/Ff]Q1GfM!#;E&]f[!u%%W!tZ3!uw2!s7$S4XQ4!uy-Q4!uz1X!tZ7Ff^Q1GfN!tA'^f\!#;1$Q!#Q=6p-0Q!zG,!#7w'0YUS4YQ2=g00b7S4Zg00bcS4[!sD%cLS4\!s1%a4S4]Q!s%1g00?WS4^O1O1S4_O1S4`O1S4aO1S4bO1S4cO2S4dQ!sv'i=S4e!s1&f!s-%jG!#`_&4fQ!t;$Q4aO2S4gO3S4h!s9'^O2S4iO3S4jO3g00d5S4kO2Q!u3$Q4Z!t1%Q!t+$Q4fQ4dO3S4l!s='gQ4iO3O3S4mQ!s^A!t=%bO2S4nO3S4o!sH'!s?%`O2S4p!st$S4qO3S4r!sw9n!t$4pO3S4s!tW&!s[9d!t~-!t`2_O2S4tO3S4u!sf+S4v!si'v!sr4!s]%]Q4c!v|%w!th4pQ!sr%!t\DnQ4j!sMFh!s/'t!tR4^!tR%x!vW&yO3S4z!sy=!w~/!tz+!s/%u!x8+{!sf=oQ4{!sB;!uu+s!t}-!td$|!w_It!sM@r!sB;wQ4m!sB>!tk2tQ4xO3S4}!t;,!#k8%!wx%!s$=!#kX2!s+/>Q1:f6O2f4Q!#rC'f2!s>&5O2S4~O4f1Q!#k~Eg00nVS50!sB:eDS51!#l^UIg00QfS52g00o:S53!s<$!v2$!#sF%4O2S54!#sT+!#m$&1O2S55O3!sT&54Q2hO3O3S56!#m?%!tIBLg00fgS57Q!sX+O7Q!u<W56Q2JQ2I!tFJQ57!sS,!tC$!#o5'!#pA8!w<9!tyX2IQ52Q!w,%55!vt'5O2S58O3S59!u:I\Q57Q!sS+!vU[9!vUO\!vU~!{&%U<S5:!sB7f8O6S5;!uDB8!to$h!v2a2h!v2N!tA&!v2O!y3C2J!u9,!sr,!{6F\!tS'8!s$%!#w<F!#w4$i2L4__x4!s4$Li2M4__x!sN%Mi2N4__x!sV%Ni2O4__p!$+1$O!#@q7!#B[/!#Am$3f4O2S5<!s2%2O2S5=O2S5>!#BO&f0Q5>!#Bl,5>!#Bl,f!$47+!t&2f5f6O2S5!sQ,2Q5?!sn/?!sn/2!sn2f8!s?&7f4!#G4,4!sZ/7!sZ->Q1?f5!sA+4f5!$;~,!s+5!#zY1!s+$L!s+$M!s+$N!s+$Of0!#Hw%aO2f8Q1GfSO1fcfaf6f4f5f7f9f^O;!#n_&P!#nO$!#{&$Pi2Q!s6%6!s6$Q!s<'R2z!#o%$Ri2S2H!s2%Si2T2z!xt%Ti2U2H!s2%U!s+$D!s+$E!s+$!#nk5!s+$Hi2V2l!yd%V!s+%O4O!ve%9Q!#\>+eQ!#[{65@O3ei2W2l!#|2$Wf0O1g00X\S5AQ3xO1S5Bg00AUS5C!sz'rQ3sO3S5DQ1^Q5AQ42O1!s-$4O1S5Eg00h0S5FQ!#Ve/46O2Q47O3f0O4S5GQ5EQ!#S0$!#Qk$!#NZ/4JQ4LQ4MQ4OQ4PQ4QQ4SQ!#L[$!#IK6!{[6!#?C2!#Aq-yO3S5H!#?m35H!#?I3!#?,8ff2Q!#>b&!#?9,!|_$If5!#?<+O4S5J!$+%B!#:fP!#7297O6S5K!#5oA5Q57Q2L!#4B%S5LO7S5M!#78XL!#78/S5N!tJH!sV,O!#7>Eg00hYS5P!tmU54Q52!#A:&!#=g&2g!$Pw+O2S5QO3!t]+RO6S5S!#8v`!#B~$\Q54O3S5T!tP,!s@+2LO3S5UQ!tI0V!tD+5;!#8tR!#8l$!#8d$!#8N$i2X4__p!~+%X!|&9!#6h$5!#62'0O3O2S5W!#6k%0!$@t$5X!sG'Q1?O3S5Y!#6q$~f3Q1Ff5!{V%ZO2S5[g00X?S5\!$Dt%5]Q1~Q5<Q1FQ5=f5O2O2S5^f9!#7;WO!s+$Xf0Q5\!#7>%]O2S5_f4Q1!#pA&\O2O1S5`Q1GfOO1f_f]f5f<fEO!$3%$!#7C$!#~l$!$3A$Ci2Y2z!#~W$Yi2Z2H!s2%Z!#6m@!s+$Wi2[2n!#~e$[!#9t%!#6k-@Q2Rg00Y5S5aO2S5b!#6{8cO3e!wo$?f0O1i2\1bi2]1ri2^1ln10212\12]01021112^1112?!tC$\!s+$]i2_2l!#>8$_f0!#7+$3kO1S5dQ3lQ3mQ!#o@'!#n{'!tt/5af!{q$!#8k9fO3f1Q3xQ5CQ5DQ!#e_'5AQ49!#8B%:O1S5gQ5FQ!#eg$4;!#dA'Q4<O3f5O4S5hQ5g!#87h!{63!#875}!#Up&5i!sE7y!#PZ3S5j!#8:>5I!#8:$!$CX'5k!#7{~!#7{'6O6Q!#7K$l!s`<KQ!#6IG!#FaF54!#4B'm!#JdC!#7;V5!t42nO6S5o!u0`5U!sz$T!sz+p!#6L3!#6NYO!#6@$i2`4__p!$,#$`!zA9!#6N$4!#6,%3!#6N&q!#6d-3!#F32!sI$rQ1>!#6H&sQ!#6>&!$&u%4!sJ%t!s2%5O2S5uO2S5vf:!#FaW!#6F%!s+$`!#6L%>f]!#8<%wQ!#6O%!#6=,8f;fI!#Ff&!#63$!s+$8!s2-Y!s+$!#63AS5x!s/$[!s+$W!#6075a!$#k$5y!#4;8z!#6'&!#5@%B!#4D%!#Dy$!#3hjQ!#DvDzO3S5{!#3h%|!#3L+!#3G'!#CzE!{\D!#?sD!#>w,!sH;!{s-K!{s`!#?C%!#?26>f4f2O2!z{+S5}Q5]Q5^Q5v!#>/9!#>5I!za$f4Q!#=k0;f<fEfI!#=m<!zTMi2a2n!$=a$a!s+%!zW;!#=\$~!zW860!zW'[f0O1!#=MF!sT$?!sTKi2b2l!#u\$b!#={'`O1S61Q3aQ3bQ!$1_'!$1Q15bQ3f!$/f3Q!$/f%3k!#>b;!se,r!ug62Q!$,B%!#>X$!vP&sQ3vO3S63!#>f%!#OCm!}N<5|!s/'i!#Nu7!#N<\!#M,;5;!#<`%S64!}7DR!#<6Y5VO6S65!#;aCN!~?,!#?%89O6S66!~ZhB012X!s+$!#;M::Q1}Q5WQ1Ef6Q!#JM$S67Q5[!~l$!#:{&5rf;!~u_!#:d4!#:Z&!#It5fZO!~W%!#:]`6!sY%W!s+%!#3+'62Q5@!#:531o!{v%O2S69!sP-c!#3-X!~R&!#IG<62Q!#Hx/!}F,sO3S6:!}F&!#;h$!u@&!#5F$_!u@0!#<O'b!#<O,6:!#<O/5xi2c2n!#M@$c!s+%!sk/!#5c+a!u[P!#69y!sT$^!#63'TO1Q3UQ3VQ!$Dl'!$DH15eQ3\!$B\3Q!$B\%3`!#6oBy!#6o`y!#6o8;!#6o0!#6a~!#6a&!#A-5|!#w_:s!#Mj6!#7+-!#ME[!#Lf<NQ5K!#oUG!#L9Dn!#7KZpO6S6<!#K7q!#6`?}Q5qQ1EQ5X!#YK$Q5rQ5sQ5v!#6]'!#J:l5Y!#J0~S6!s5%!#6Q3;!#6Q6!#47-!#?>~!#?>&!{B,gQ4q!{^;h!#Vi+!#?d~!#?d/NQ5;!{^j!#K$e!{d-66O8S6>!#?Q~!#?Q7Q5Xf6!{r'1~f4Q1Ff6!#bR%6?!#S[,~Q5uQ1FQ5t!sW%S6@Q1>Q5Z!#cU$6O2S6A!#L8,f<!s-%S6B!#@>qY!#@>88!#LI%=!|me!s+$_!s+$a!|j0!#?k{;!#?k,!#A,+;!#?=H!~+~!~+3!#:m'!$40=h!#:oB!~7D!#J:E!}WE!#U{p!#I}+!}T~!}T'67!}E$>f6f4!|a-Q1~f5Q1Ff7!}j'!}T-6A!}T$Z!%Bv$!}4'!}1r!#JI98!#VV$!}1l!#GA3;!#GA~!#GA,!#Fk$!#UpD~!#F#`~!#F#8C!#F#~!#F#8!~D85!$@G;g!#=Jc!~9h!#UoC!#US,!#<C~!#<C1!}m%6?Q6@!}Q,!#;Esw!#;E~B!#E4$!$/a$!#;H$!#RE,C!#E4,b!#E4<!#Es%b!s+$c!se0c!}|Y^!#</CC!#Tt0!#Tf2!uG%!#3^$b!t`0!#<O'^!#<O~!y;,5j!#v%8?f3Q2fO4f3!%46+3!$/3-!%43`!#tR$Q!$<53!#<M~!#<M'!#_E95O!#_BZ!#jj02UQ2UQ5}Q5]f7!||R!#jF56!#:n$O!|F%!|X%B!s+$C!s2-!$8lId2n!uG%d!s+%!z:/!#:r+c!{tP!#[c~!#[cK!$n~$Q1SfAQ!%$K%?O!%^1%1@7!s<-f2Q2eQ2yQ!%3#=2z!%2pR0Q!%2:'!%2/,31!$kM'2Q2xO2S6!$AT$Gf2O1!%2H$6F!$fl82!sL'!$fl'!%U~$!t$,S6Gf0O4S6HQ6F!$fg/AO!%,{$S6IQ36!#zE%FQ22Q2rO2Q37O2S6J!uu96I!$f<%AO1S6!%&\$!v+NAO1Q6K!$f<IAfA!$f<%AO2O<!%9{%2sOBQ36Q37!$q>&7O2O<f=O4S6LQ6JQ1tf4!$f4-4O1O2S6MQ1tQ3WO1S6!%'G$?Q3XO2S6OQ33Q35Q39Q3;Q!%3^B3>Q3?f4f9!%?V/!#:\YO4Q2eQ6EQ6FQ6GQ!wr%!u<06MQ6NQ!trJ!#3i%!%DY2!%Jt_Q2LQ52!$Kg+S6P!#@>+P!#5dH!xV'~!%J-$Q1~!%I{$!#5D4!w#%1Gf=O1!%If1!w%\S6QO6O6!%_Y%CQ1PQ3B!~a%!s2$CO1O2g01ARfCQ3Bf?fBfAf2f>!wVj!#Eo+z!#Ed1!wiON!#:bB!$QQF\!$QQP!s[%]!$QQ,!x\N2TQ1@!}<'Ff2f3O!xa/!xg4fKfMfCfH!|fg!x$c!#V_Ns!$+V$6R!#KO36R!$JEH5I!$JE,!%O%E!$9%Q!$IcH!$W#'!$YoY\!$Yo0!$9bf[!tm&2hO3!$8_/!s}f2LQ54!s}%!%XD'!{|J!sf%]!te+!sf+O!$0Ew!$HQ11!$X;,1!$X;$!$H>&>!#ce$3O2f4!s6+2!$XC$!%Yu'Q5<!s8+!#ONX!$XB'KO2f4!#;W%KfMf5f9f?O9!}ugQO:O6i2e2Hi!s9$!#EQ$!s+%0O4O4i2f1H!s5$fi2g3Hcl!s3$g!%/~$n20!#WV&12!s/&i2h2H!#?K$hi2i2Hc!s2$i!sX+1!sX3!tH$hi2j3Hk!t,%ji2k2Hk!s2$ki2l3Hat!s3$li2m2bs!s2$mi2n1!sJ%ni2o2c!s=%oi2p1!tB%p!s+$Ko").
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
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "##v$p%1p%2p%3p'2g00FJS10g01BoQ10g003_S11Q11g004=S12g01CPS13g0071S14g001QS15Q!s%$g0026S16O1O1O1S17O1S18g005TS19f2O1O2f0O2g007OS1:g0000S1;g000Pg0013Q!sZ%<O1S1=O1S1>g01CmS1?f3g01DjS1@f2g006TS1AQ14!tG$!t?$S1Bf1O2O2S1CO2Q1?f3f2O2O3pB1000i201wpB1120i211z!s1$1S1Di221npB0122Q!ub$Q12Q13Q18Q19g00?WS1E!u0-C^S1FQ1>Q1?Q1E!t1$2i232Hw!sk$3!s+$0!s+$1Q10Q1D!s}8a4S1Gf3!vI$!t%&1>SS1H!t%$>g00YUS1IQ1=g01EJS1JQ1<Q1CO2S1KO2Q!sA$Q!s<$f!uk$L!uk%4g01F0S1MQ1CQ18O2S1N!s@&Q1Mf2!s:&OO2Q1H!si$>Q1>!vB%S1P!s~%O1S1QQ1QQ1KQ1LQ1F!sO$P!sL%Q1Q!t|$FPQ1Cf2g01Gaf2f1g00B4S1R!u_/Q1Gf4!wd%SO2S1Tf1O2!sG+g0057S1UQ19f4O1!x=$6O!x3$f1O2S1Vg00B[S1W!va-1f0i241x!w$$4!s9%!z`%C@Q12f1f0O2O1i251y!sJ$5!sP%S1XQ1T!th'1f0!sg'1Q1Uf0!tK,S1Y!sX'Z!th&O1S1[O1S1\!xq$D8S1]!ta'!s%/3!t#1!s183!sS'F!u+%D^!u7+EAQ13!u7&4O2i261m!s]$6!z^%S1^!u3$8!sc%!x9&_Q1SQ1\g00EeS1`!z2$!t`+9!s%$!tX90!sm'9f0O1O2!ul'a!w|&Q1[Q!sv&!sy+G!sy'Zg00aSS1bf4!x,+!st'4!x2$<O<OBf1f!s?&!}S$<f0O4S1cQ!xI$FiS1df5O1Q12g004YS1eQ19f5!wM%f!tC'Ig00J=S1gg00b7S1hg00bcS1i!vU$1I6!s-&_!v3'g00cLS1j!u%'GQ!}y$1S1kO2O3S1lQ!sc$Q!sI,!~A$S1m!s9'EO2O3O3g00d5S1n!sz$>1S1oQ1gO1O3S1pQ1;!s3$g00JiS1q!x3%KeS1rQ11!}L%s!{~$KGS1tQ11O1O4S1ug00LCS1v!s8$g00LaS1wg00MES1x!s;'N0S1yg00NOS1zQ1zg00NoS1{g00OOS1|Q!sQ&Q1yQ!sG$Q!sB$P3S1}!tX%S0S1~!uC$eO2S20g00TUS21g00P^S!#5E%!#6=%2S23O4g00SSS24O7S25g00T3S26Q1zO1Q1w!t?7Q!tV9Q!tQ&1JHS27!t6$~!wb'S28g00RMS29Q11Q23!sB'!}6+2:O3O3S2;Q21Q!tu&6O2S2<O4Q!tk%=Q!tf+!tO>Q28!si$!s^'O8O8g00U`!sY,{O2S2>g00VBf0f2Q1Fg00:4S2?g00A5S2@O2Q1:Q!s6$W4f0f2O2Q2@O3dg00W`!v}%f1O3O4S2Ai274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!}0$:i2;4__x!}>%;!{c'2!t-%2S2B!#6X,Uf2!#6,32C!sG$8f2O2!#7Q$!s++12:!s+$;f0Q19f7O1f4f1f2O4i2<7__arith!tb$<i2=4cstr!s4$=i2>3Hw0!s3$>O3O3!v`$Z5S2D!xP&kS2EQ1CQ1AQ1B!xP&FO!w|%:!#;n$f5f0O2S2G!s2$Q1Mf3!sO$!#=4$0121Q!su$Q2Ef2Q!sd5Q2EQ1@f3!t2%!#<a$!sM$O2Q2G!sj+1cQ1VQ!#3X&!#3D$!}e%!}`'Q!}P%1O2Q!}4&!yVB!za%8g00o:S2H!s4$<Q28O3S2I!~|$fgS2J!yy,Q2>Q2A!xm%!xa%!xX%!xP%!uM'1Q1U!#;F$=TS2Kf0!v,&f0O3!wt%f0f4O1!wX%!wP%!wI%!se/Q2Kf1!s`'1O3!sB3!#>&%2LO2S2Mf2O3g01K!#?G$:Q1>O1S2Ng01LB!s3$Q1?f6!w1&4!w1&3O2S2OO2S2P!w7$S2Q!#?3$!sO2!tC,!xH%S2RO2S2SO2S2TO2S2U!se&VO2g01M2S2W!#9L&>!#Bi%2X!te$0O1g01MmS2Y!sE%!uM%O1Q2NO4S2ZQ1?g01NTS2[Q10Q2X!#@K%2\Q2Y!s8%!so'Q2ZO4S2]g01OAS2^Q2\Q!s4$P7S2_!sR&2ZQ2!#90$>Q!v-$PnS2`!v1$O4O4O3Q1?O4f6g01Q]S2aQ10f6O2Q2QQ2VQ2[!}_'1i2?1b!uC$?i2@1a!s1$@S2bQ!uA&1Q11!sF%!uJ,!s@+!s7&!s-&O4S2cO4S2dQ2^Q2bQ2d!tt'!sl-2c!s;-!sx'`!sg+eO4S2fO3Q2EQ2PQ2UQ2W!tW<cQ1@!uD/!sF%!vz'gQ!tX&!s/%fO3Q1@O4f4Q2aQ11f4O2Q2OQ2T!t145!t10A!t145!t1'h!vE4!sa/O4S2i!tP$hQ2i!v&45!v&$e!wu%AO4Q1B!th%Q1BO2f3Q2Sg01RI!vH-g01S4!t,&Sf3f0O6O;O;Q2F!s%$!sc$2FO2O:O;!{Y'f4!{-&jO2S2kQ2k!sO$>Q2kO2O9i2A5lemma!~M$Af0!#5-%13Q2F!|8&!}E%lO2S2m!t\'>!|a0f0!#55,k!#5y11U!#5a$!tU%n!t%'@Q2E!s<+oQ!t-%pO2S2qO2S2r!t84f0!t15g00o]!#6s+pO2!#32'!to,!tN$!u}'s!tN-j!uW'RO2O2S2t!#7M,f0O3i2B1l!t7$BQ1H!t_$!t8%!#4%$5O1!zf$r!#8O$2p!#D~&!#Kc%!sJ&O2!vr-p!tU&u!xE+!tq&2s!vc+Q2t!va52EQ2n!sc&v!u`&!sh&f0!sX-S2w!s['e!t2,1U!sK%!t&62pQ2w!u0&!s}%UQ1e!s1$g01ScQ2pO1O6Q2vg01TD!tT%g01Tg!x+$Q!#MU45O1O1S2xO2S2yf2!#MU,!t&$9!v^%!#>I,!wC$zQ!#MK2!#Il&2Q1XQ2y!#Lw5Z!#HJ&1S2{O1S2|O2Q!#LW_!#Ku'_Q2xQ2|Q!#KeNa!ut&Q2{!#KM=Q1bf5!u}+!#KH&5!#KH,2f2!#KH%2O2O<f1O4S2}Q2zQ1df6O!#BA%Q19f!#EU%~g00GNS30!#@_'31g00@YS3!sP%BO2S33!s^'!sG$4Q!sB%!yi$3!#5&&36!s/'7!sT'!sb$8g00H6S39g00HRS3:!t8%f1!yd$000i2C2H!#3L$CS3;Q38Q39!si&2F!#Ce,!sF$<f1!#F7$I6g00I\!t7'O2Q33eO1S3=Q36!#AC4!#KY$!#AAI0g00QfS3>g00d!#6X$!#I-$BO2Q1<O3S3?!#A;AQ35f0!#E<&D6__sat!#@r$Di2E!s6%!sF%E!s<%!#A0-O3O3O!#41&2nQ2u!~?&g01UN!s8$pQ2FQ!xI02~Q31Q37Q3;Q3<Q!u~Hg00hY!#L[SQ3?Q2JQ20!#K2&6!u|<!#4W%FQ1eO3g00X!#<T%!v:'!ur-!u~6S3@O4O6Q2qg01Uo!ui$pO2O6O8!#7^%oO2f4Q2oQ2L!v+4!|N&!ux3u!xs,!#ONTQ!#OI$28!#GV&<Q!#O%$Q21Q23!y'+!#NpG!sq+<!sf&!#HC$3Q28O!sq'O8!#H5@!s+$!#MW-!#5A$Y!#M>$!s8+!s3$2L!|\0!#M='!#3[$8O1f2O3!w^-!zL,6!#<w%m!zA$VQ!#7g$2lQ3@!zC50Q1BQ2Kf4!#H~%Q!#3F'2Kf5!s;+!#3&$!#<5$Kf6!#3c%AO!#O81!~n&!#3>$2Kf7!sO&B!#3H+!#3B$!#3?/!s~%3BO2S3C!#3J0Q3=!sK&3A!tV+!sK,Q!#7X+IQ1gQ1h!#Y63kO!vy$!s<%lQ1m!xo$1nO2!z+'O3!z-,q!sM$sf!#NP&3O2O4!zBD!zYW0!y[-2!#Xf$QA!#Vh&3D!ym/!z`J0Q3>!#OW+S3EO8Q!#XtA25Q!#Y>]Q!#XX$3D!tv33EO8O8!{tIi2F4__x!#@<$F!x?-!zC%LO2S3F!xg%f1!xf,!s6$!#?[1f3!#?V/4!yG'f3!#Vv3!|e2!s+$Ff0f8Q19f;O1!{R,8!#R#'f4f5O6!#5aFO5O6!sh'M!}<$W4!#<8$!#5Q7!#;E`!y^$8!#;$C4!#7l&S3G!tz/!#70:p!#7'M!y]E!#^WK!uE%I!#^W,!#6QM2BQ2CQ3F!xU;!#\S$8O1f5!#\S$!x;-!x%-O2i2G1H!s7$GQ1Og01WWS3Hf2!y~$!#Zl1!vm1S3I!#7%$NQ3H!#oQ$Q!s9%O8!#Kx'!#i>'!#ro$!s5&!#rt$e!uH$!#qd/i2H2IH!s2$!s+%2f0O4!s0%o").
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
