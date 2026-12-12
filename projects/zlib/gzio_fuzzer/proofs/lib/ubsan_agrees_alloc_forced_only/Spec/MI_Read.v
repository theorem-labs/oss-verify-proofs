(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Read.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 14 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl KInv MI_Tree MI_Inv MI_Kit MI_Arith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_Read () := KReplay.lz_vm "##J}I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!tq<6modulo!vR82eq!vQ>3add!sC=mulC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6MI_Inv7byte_of!v0G!wy=3div!sC<7div_mo!uQ=>pow_pos_nonneg!vX84True!vZ>:pow!sf&K!w@;1!t$29Datatypes:comparison!t2>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%!x,$!|i4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool00K!sFA1!t@A=!t@0C!y[<4f!xF5!|]%5False!y&89SatDivModCZ_mod!}L&!s,&!sWCdiv!sW3!tM66!#7+$!#3y@div!xPI5!~/B2K!vl@!~/02!tAD5Psatz06!sOK5!sOK7!sOK2!uf<3nat!sEC1!v+N1!taK4!}e>3Pol!}</!#>453!#5}?!sDA2!#4#E8!y_I3!#3{D!v{=6option!t^8!sk2!t6F5!uLF!sJG3!|r<9mod_small!#<_73and!#>p=!}X$pos!sG<Bdiv_lt_upper_bound!ulE7!y<>N02!#Avn7MI_Read9!#Aw%_3!t+~f_!u2~of_1!t+~f_0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rd8_known {R} st q v (k : Z -> M R) :
  cell_read (get_shadow st (fst q)) (snd q) = Known v -> rd8 st q k = k v.
Proof. intros H. unfold rd8. rewrite H. reflexivity. Qed.

Lemma known_at st rid o v rid' o' :
  known st (rid, o) v -> o' = o -> rid' = rid -> cell_read (get_shadow st rid') o' = Known v.
Proof. intros H -> ->. exact H. Qed.

Lemma rd8_ftree {R} L st q (k : Z -> M R) Post :
  (forall v, cell_read (get_shadow st (fst q)) (snd q) = Known v -> 0 <= v < 256) ->
  (forall v, 0 <= v < 256 -> ftree L (k v) Post) ->
  ftree L (rd8 st q k) Post.
Proof.
  intros Hk H. unfold rd8. destruct (cell_read _ _) as [v|h] eqn:E.
  - apply H. apply Hk. reflexivity.
  - cbn [ftree]. intros v Hv. unfold peek_answer_ok.
    destruct (Z.leb_spec 0 v), (Z.ltb_spec v 256); cbn [andb]; try lia. apply H. lia.
Qed.

Lemma rd16_ftree {R} L st q (k : Z -> M R) Post :
  (forall q' v, cell_read (get_shadow st (fst q')) (snd q') = Known v -> 0 <= v < 256) ->
  (forall v, 0 <= v < 65536 -> ftree L (k v) Post) ->
  ftree L (rd16 st q k) Post.
Proof.
  intros Hk H. unfold rd16. apply rd8_ftree; [apply Hk|]. intros b0 H0. apply rd8_ftree; [apply Hk|]. intros b1 H1. apply H. lia.
Qed.

Lemma known_byte st rid o v :
  (forall sh o' v' t, s_shadow st !! rid = Some sh -> r_cells sh !! o' = Some (v', t) -> 0 <= v' < 256) ->
  cell_read (get_shadow st rid) o = Known v -> 0 <= v < 256.
Proof.
  intros Hc H. unfold cell_read, get_shadow in H. destruct (s_shadow st !! rid) as [sh|] eqn:E; cbn [default id] in H.
  - destruct (r_cells sh !! o) as [[v' t]|] eqn:E2.
    + match type of H with (if ?c then _ else _) = _ => destruct c end; inversion H. subst. eapply Hc; eauto.
    + match type of H with (if ?c then _ else _) = _ => destruct c end; inversion H. lia.
  - rewrite !lookup_empty in H. cbn in H. inversion H. lia.
Qed.

Lemma land_255 x : 0 <= x -> Z.land x 255 = x mod 256.
Proof. intros. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma byte_of_0 x : 0 <= x -> byte_of x 0 = x mod 256.
Proof. intros. unfold byte_of. rewrite Z.mul_0_r, Z.shiftr_0_r. apply land_255. lia. Qed.
Lemma byte_of_1 x : 0 <= x -> byte_of x 1 = (x / 256) mod 256.
Proof. intros. unfold byte_of. replace (8 * 1) with 8 by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. apply land_255. apply Z.div_pos; lia. Qed.
Lemma byte_of_2 x : 0 <= x -> byte_of x 2 = (x / 65536) mod 256.
Proof. intros. unfold byte_of. replace (8 * 2) with 16 by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536. apply land_255. apply Z.div_pos; lia. Qed.
Lemma byte_of_3 x : 0 <= x -> byte_of x 3 = (x / 16777216) mod 256.
Proof. intros. unfold byte_of. replace (8 * 3) with 24 by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 24) with 16777216. apply land_255. apply Z.div_pos; lia. Qed.

Lemma u16_bytes q : 0 <= q < 2^16 -> byte_of q 0 + 256 * byte_of q 1 = q.
Proof. intros. rewrite byte_of_0, byte_of_1 by lia. rewrite (Z.mod_small (q / 256)) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). pose proof (Z.div_mod q 256 ltac:(lia)). lia. Qed.

Lemma u32_bytes r : 0 <= r < 2^32 ->
  byte_of r 0 + 256 * byte_of r 1 + 65536 * byte_of r 2 + 16777216 * byte_of r 3 = r.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_Read ()) [] "#$#&p%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB&:O1!s/%;O1S1<O2S1=O2S1>O2g004DS1?Q!t\$4bS1@f1!sq1;!sd'AO1S1BO2S1C!sU%5BS1D!s1&\S1EQ!s%$!t}$69S1FQ1Bg006VS1Gf2!s{$8O1O2O2O2Q1F!u#7!s%+A!tC%!s$,S1HO1S1IQ!sr%9O2O2S1J!spEH!sp3O1S1K!sm&6g0081S1L!vJ+M!t#%NO2f2O3i201zpB0120Q!vC$Q1@g008VS1Of1Q!v+%P!s-$!sC$D!s+$!v#&Q1@f2!sJ&Q!tu$B!xH%RO2Q!u1%!t5&!t02Q!t'%IO2!t$<!sv&!sS&!t4'S!s-&T!u;%U!sK$If0!w8%!t;@K!t;;!sk&!t8,!te'!x5+K!uL%V!t,/g0093S1W!vC$g009TQ19Q!z:%XQ15Q13!x3$S1YQ12!s4$<O2!s?'=O2pB1!|3$Z!s/'[!sN'!s\$\g00:<S1]g00:X!t&%f1!tL$000i212Ha!tX$1S1^Q1\Q1]!sf'!t'+pB1!sF$_f1g00;<S1`g00;Vg00<<!t9'O2Q1YeS1aO1S1bQ1Zg00<]S1cg00==S1dO1g00=iS1eQ!s3&>IS1fQ10!s3%gS1g!s3'?ES1hg00?iS1i!s;'@TS1jg00A3S1kQ1kg00ASS1lg00B3S1mQ!sQ&Q1jQ!sG$Q!sB%WS1n!}3%CBS1o!wy$!xl$pg00CeS1qQ!s<&3O2S1rO4g00DLS1sO7O6g00Dl!t%,lO2S1tg00ENf0f2Q!v%$F@S1ug00F`S1vO2!y-$ug00G@f0f!v8$vO3dg00Gl!t6%f1O3O4S1wi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!z0'BQ13O3g00HKS1x!wl%f0i257__arith!sU$5S1yi266__sat1!s9$6i27!s6%0!s6$7!s<%O3!t$%f1!{1$!|@%PO2Q1CO2O3Q1WQ!|B$Q1XQ1[Q1^Q1_g00HhS1zf4!{v&2Q13f4O2S1{!yY'!w,$|!s4'@f6!{w&!yn+000g00IYS1}f5!sn/5O2S1~Q!sc,Of7!sv%20!sf1f3Q1aO1Q1ZQ1yi28!uU%5!uO$8i29!s6%2!s6$9i2:!s6%3!s6$:i2;!s6%4!s6$;!s\%!v,'!uk$!v-+O!uz%!{Q%TO2!wG$JJS21!sQ$OQ1Of!uj&2!#3&3O!vE&S23!sy$RQ1@Q23!#3#&!~l&f0!sk&!t@%!sB$S24g00JfS25!t,$!s%$}Q!t1&S26!v@&2!tf$!vN,Q1O!vq+!w;4S27!x:/Q1z!wb&S28!wH&6!su0@f8!sm89Q1}!w`+:!sa&7!tX1f9!sF&;O2S2<!sg1=Q1zQ1O!t,&S2>!s-&?!uM'>!tV1Q1Of:!uM=@f4!x}$S2A!y$'<!xP%!{Q%<!xf%!x\/i2=!sH%6!s6$=!sN%i2>!s<%8!s6$>Q26Q!vS228Q29Q2:Q2=Q2?Q2@Q!tC&cQ1dO1Q!#5@%Q!#5;%Q!#56%Q!#4Y8Q1n!y@$rg00KGS2BQ1pO4Q1sO7Q1tQ1w!tV$!{-%!z|%4!#8U&BO2f!~-%5S2C!u^;!uT/!uJ%O5O6!z_&22!{P,24O2!z]$!#:^'!~`%!{&$IO2S2D!~j2!v%01}f8!#;D%!x|$8O2S2E!x/'!sf$F!y2,:!s9$!x51Q1zQ2;!xS%2<!xl3!s?%S2G!xo6f5!~k-!u[%!v#H!~O'2D!~O0!u_$!~O%@!s3,O3Q!~R/5!uK&H!zT&!~R-6!sA&I!~R-I!sl+!~R/5!#>|&!~R&JQ25!t$$!~M'!t+%S2K!{~'H!~M57!t=&L!|%8M!~P3!}%'NQ2E!~I0:!sf8OQ1}f9!t1&P!xK&9O2S2QQ!x@/;!sI&RO2S2S!sj1TQ1}!t,&S2U!sj&:O2S2V!#38/<!sI&WO2S2X!sj1Y!y5$R!sH&ZQ2S!y83=!tP&[!u>8\!sf$W!sf&]Q2X!sf3!#42$!sc8^f6!#3f%_!~IHh!~I9!~`@!#?s$!u8$`Q1qQ1r!~f&O6!~h=!z1%IQ13O3Q!#>R+!sE$5i2?7!#>D$!s7%?!{uAi2@!#5R$9!s6$@!sZ%i2A!sk&!#?2$AQ2KQ!yl22NQ2OQ2PQ2TQ2UQ2YQ2ZQ2\Q2]Q2^Q!vR%!#4P%!tRB!tH/!t=%!#4\-H!#4\,J!}U&H!}U,!#I&%!}7$KO2S2a!}M-!#K<,!#:W$!#JA+20!sj'2!#ID+!|]+O2Q1VO2f7!#J:+!uq4!|1%BO2Q2Q!ym,2G!#572}!#5O%Q2V!|K0<!xg&bO2S2c!sZ3;!#KF%!|E$;O2S2d!sa'!u]$e!so,=!s9$!tE2!wM%1zQ!|%&!tm'[!#<R4?!#L/-!sk/f7!{g&fQ1Zp-0!vr$!s%3g00KnS2gQ1dg00LNS2hg00M:S2i!sD%McS2j!s1%NLS2k!{Y'g00O5S2l!sA%O^S2mQ!s%'g00P=S2nO1O1S2oO1S2pO1O2S2qO3Q!t$$Q!s{$Q!sv&!wM$l!s7$pO2S2r!sM,!s<%oO2S2s!s4'nO2S2tO3O!#H&$P\S2uO2Q!u<$Q2hQ!u2'QHS2v!s1%R1S2w!s1&RS2x!#SM$2Q!t`/v!s+$w!s+$x!#T`$2Q!tZ/!sG28!sG%sO3Q!t\'Q!tW$!#3s%!s7$!#M\+S0S2y!sb$y!tW%SNS2zQ10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7O2O4O4Q!#NB+SlS2{!#4U7!s=:!#@eDTPS2|g00U7S2}!s<$LQ1!#Yu&O2S2~!#5?%S30g00UZS31Q1kO1!tAZQ2|Q2`!#A{&!sr'!s[G!tl+L!tl,32!#7,&8O8Q!thB!s=:30Q!uIe!#DF+!uIU7!uI13!uIN!t3@32Q1qg00V<S34!zF%V_S35!tC$p!tL':O2S36O3!w#-!{T$S37O3!uK3!tUX3Q1qQ!tP$Q!tK+32!t@,7!t@+8!t@i2~!t@73!t@,8O2S39!t;Kg00WBS3:!yT:g00WfS3;!sE7f9O6!y&K!t~&!s+/9!u5-8O3O3!s6&2`Q!wd$!s6'!#@,%KO2S3<Q36!#4=$qQ!}s+O8!s$,!#@>:i2B4__x1pB012Bi2C4__x2!s4$Ci2D4__x!#<R$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__x6!s4$Gi2H4__x7!s4$Hi2I4__p!t0%I!#:F:Q1{Q2FQ2E!#<X0~Q1|!s;4DQ10f8!#?_'f5O2f4!#?U$!sA39!sA'S3=Q3=Q11Q2Qf<O2!#?j1f6!sW&7!#?Y+f8!s2+Kf9O2O2f:O3!tY/!s+>12B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q15f@Q1=O2S3>Q1Of@!#?e$3?!s3&BO2S3@f@!s5&K!#BI$3?!#>|%@Q3@!s1'!sU&f5f6f:f<f>f?O!#CL$!#Z&$A!#CvRQ1@Q2a!s{$g00XJ!s3%g00Xm!#@F&aO2Q15!sL-YHf6Q1K!#Ej;!#BV$!zz$AQ2VQ!#Ah-<!#Ah5S3B!#BV%!v$$CQ2d!#Kn/=!s?&DO2S3!yF0S3FQ1zQ2b!sH&GQ2c!#K-5!#BB8S3HQ1zQ3!#Q$$S3IQ3E!#C#5!#Kk93JQ!#B{/!#Kj1!#>/$1O2S3K!#Ko'!#:N::!#:CZ39!#=b'LQ!#4_93O6S3M!#4b,3L!#39<!#31$!~,%S3N!uS'1Q14f1!#G;'1!v&-!{s'IS3Of0Q3>f@f?O3!zRa!yo:3AQ3BQ3CQ3FQ3GQ3HQ3IQ!wO'!#[XbQ2BQ3<!#[SIK!#[S+!uZYS3PO4g00Yi!|Z&BQ3P!uoY!z@:!z6\3M!#:uA9Q2Bg00ZU!#:H,9!~x$[8!#wH$!#A$'!#;pJ9!wD$5!s2$<Q1p!sh,!ziH!zf+f1Q1>O2Q15f1!#8+$!}r3!zn+f0!{4&@O2!zreO5O4O3O6i2J2E!sp%J!s+%i2K2E!u0%K!s+%i2L2E!#U5$LQ1Gf1Q1M!v]%Vf1!#\-0bQ1ZQ3NQ!|j$15f5Q1=O2f5f4!t}0!#e'$!#m~%S3QO2O6!t$&!w_%]4f1Q!s>0!#{F&g00^R!sC33!s>$`0!s>+!#tx&M1r!w8$Mo").
Qed.

Lemma land31_idx i r : 0 <= i <= 31 -> 0 <= r -> Z.land (i + 32 * r) 31 = i.
Proof.
  intros. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. change (2 ^ 5) with 32.
  replace (i + 32 * r) with (i + r * 32) by lia. rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.
Lemma shiftr5_res i r : 0 <= i <= 31 -> 0 <= r -> Z.shiftr (i + 32 * r) 5 = r.
Proof.
  intros. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 5) with 32.
  replace (i + 32 * r) with (r * 32 + i) by lia. rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma area_of_mslot a k : snd a mod PGSZ = 0 -> 0 <= k < NSLOTS -> area_of (mslot a k) = a.
Proof.
  intros Ha Hk. unfold area_of, mslot, aadd, AREA_HDR, META_SIZE, NSLOTS, PGSZ in *. destruct a as [r o]; cbn in *. f_equal.
  rewrite <- Zplus_mod_idemp_l, Ha. cbn [Z.add]. rewrite Z.mod_small by lia. lia.
Qed.

