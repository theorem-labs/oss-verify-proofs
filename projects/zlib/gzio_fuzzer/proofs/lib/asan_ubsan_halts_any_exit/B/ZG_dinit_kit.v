(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 61 of its 226 lines of code are new or changed and 389 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Startup_glue Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZG_dinit_kit () := KReplay.lz_vm "#$H,C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B<ZG_dinit_kit1S6Recast:r!s,$_lenI47Corelib4Init5Logic2eq00!s@29Datatypes3nat00C!sE;6lengthI45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z6to_nat!tV>Z!t1I1!wr};!wr,ZI!tw?0!u]=of_natC9!trc3Lib4Step8rw_cellsK!xt;4list02I!tBh5Cells4cell00K!syt5!u<B1C!|378eq_ind_rC:!xjt7cb_subZ!zX@1C4!x_&9micromega;ZifyClasses7rew_iff!y-<3max!sjB5mkrel!uv87iff_sym!t,34Znat5Nat2Z7inj_iffK!#3k:1!tMEapp!sK68ZifyInst@!{B%_!~$%_eq!t]>9is_nonneg!v1<2le!sB<8max_spec!#628or!#623!s@%3and!}T>2ltI!uW5:ZM!v/,!sW$!yp$!#7==!zj%0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#<6-!sF81!t@A=!t@0C!y7<4findK!zhM2!vpD5Psatz06!sOK4!x5>3Pol01!#6-?3!t6K2!vo<3nat!sEC1!vBN1!}d@3!sD@2!}dF8!sJF6!sJF5!sJF3!|sE2!|sI1!w#<6option!so8!t:2!#C|<3add!#ABd1P;Z!#=I+3sub!#;l76!#>d$!t[<7add_0!#?'w@!#C'&_!#Dq$G!uks7dsA_raw!s~s2j!sygZ<DeflateState<ds_of_oracle!xltorc!u{upK!#?4;1!#?O74True!#8]3!sB/1!tts:sub_!#OW$!#CQA;!#Ed%_rev!u43Peano2le!#Pd33Nat!}e$!#C[<6inj_le!tLB6mkapp2!sn+5!sm$8!tG$Na!t6G7inj_!#3@g!#KE+8!}U%wf!#LBt1!syu2C!#U%?7Z_to_bv!}qt9ds_status!t%tCds_pending_buf_size!t3t:!t3,!t&t7ds_wrap!u'xgzindex!y`u4!y:xmethod!t%t=ds_last_flush!u0xw!z7y!t%%bits!t%zmask!t%t>ds_windo!v4z8ds_ins_!x9u<ds_hash!u-y!t++!x?x!t++!xBx=!v8+hift!yIxblock_star!t-u?ds_match!#@y&!v>wprev!t4%!t,tB!u6+availabl!z]u;ds_str!wGy>!u7+!t-y<ds_lookahead!u4x!xL$!yTzC!v<$x_chain!t3{A!t3&lazy!zez8ds_level!z[{ategy!}sxgood!v4z=ds_nice!t,&!#\j;ap!#D4e3Lib3Mem3le8!u@g6ZIface8init_u64!tpp4!tpn7swrap32!uku!szp!tu%!vfg!#Tv0;concat_subs!wjjTac7sum!#yph!t|1>!t|-_eq!#UR'5Lists4List9app_nil_r!tKs7le4_!#[7u9!s~&_s!u$v8!u$z8!u$l!{H+!|D%8!u{v1!u{i!#R++;!#Z^$byte!w{udsD!#e3i!#?t4lit_buf!#Knw;ds_sym_nex!#C/t:!t'&end!t&xopt_len!t&t=!#]Z%ic!t,x:!#GF&e!#UAxinsert!#[Ot3!t|xbi_buf!{?xbi_vali!#\Txhigh_water!#4Sh!#A]%!#@bu16!#E^+!#<c$7ListDef6repeat!$:n|9sub_zeroZ!$6T8!#my$fl!#m#A3inj!$2v>7Inj_Z_!t3-7!s`&9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$>C$!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`&!#?-t2_orc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wq := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Section S.
Variable segs : list Segment.

Lemma rw_cells_recastG : forall (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells segs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma cb_sub : forall (m : mem) A (junk : list byte) (off n : nat), rw_cells segs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells segs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB segs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as SP.
  cbn [app mk_CB_cells] in SP.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in SP.
  apply (rw_cells_app segs) in SP. destruct SP as [_ SP]. apply (rw_cells_app segs) in SP. destruct SP as [SP _].
  cbn [cells_size csize] in SP. rewrite Nat.add_0_r in SP. exact SP.
Qed.

Lemma cb_subZ : forall (m : mem) A (junk : list byte) (off n : Z), rw_cells segs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells segs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.

Section Recast.
Variable I : dimg.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells segs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).
Local Notation L0 := (mkDL 0 As 0 0 0 0 0 0).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof. rewrite recast_len. lia. Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma recast_A :
  rw_cells segs m As (dsA_raw (jw junk 0) (jw junk 16) (jw junk 32) (jw junk 56) (jw junk 96) (jw junk 112) (jw junk 120) s0
                         (jp junk 12 4) (jp junk 52 4) (jp junk 73 3) (jp junk 92 4) (jp junk 148 4)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZG_dinit_kit ()) [] "#+/Vp%1p%2p%3p%4p%5p%6p%7p'2g0000g001US1!s-$oS11g002NS12g002ng003QS13g003oS14Q!s%$g004TS15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g0059S1;g005YS1<Q!si'!sl%67S1=!s4$!s++=!s2'!t+&>O1S1?O1S1@O1S1AO1!s$1S1BO1S1CO3S1Dg006\Q!uB$8BS1Eg008`S1FQ1:O1S1GQ1BO3p,1Hg009@S1Hp,4segsp,1mp,2Asg00:TS1Ig00;4S1Jg00<GS1KQ1C!uM+g00=ZS1LQ1JO1O3O4g00>:S1MQ11Q1C!s+$!t#4Q1IQ1JQ1Kf0!so+Q!sj-i201npB0120f0Q1:f2O6!sm?Q1:!sn8g00>X!sU+!sI&g00@3S1NQ!wG,!w<2!w3&O!s,%P!v{,Qf0g00@QQ1DQ10Q1EQ1Gg00A8S1RQ1NQ1BO2S1SO3S1Tg00AUS1U!ux$E!sU$1O1Q1F!s`%O1!s?$1g00B:!ss'Ff!sI%f0O1O3!sZ%f1f0O3g00BW!s1$2O3i211y!v=$1i221x!s1$2Q1:!t]%C:S1V!tk%O2S1W!wM$EQ!tq$f0O2!sU%S1XQ1BO1g00CTS1Y!sI$!ty%EQ1;Q1Ef0!t#'FQ1Xg00D9S1ZQ1B!s%$!t0%BO2O<O<f3O4S1[Q!um$Df!yx&\g00EKS1]!v:$!t[$^g00EgS1_!vM,`g00FIS1ag00FcS1bg00G>S1c!sI,d!v?'S!zr$O2Q1bQ1]!tV$NO2S1e!sG-NO3O2O2S1f!s5$EQ1Lg00GZS1g!ud$HFS1hQ!s3'fS1i!wU$g00IDS1j!s3+bS1kg00JFS1l!s;'K1S1mg00KPS1nQ1ng00L0S1og00LPS1pQ!|t$M;S1q!tH$!tk$rg00M^S1sQ1r!zR$NES1tO7g00NeQ!t'&Q1oO2S1ug00OGf0f2Q1Vg00P9S1vg00PYS1wO2!u]$vg00Q9f0f2O2Q1wO3dg00Qe!t?%f!{_$S1xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q!wl&NO2f0i267__arith!sD$6S1yi272z0!s5$7i282H!s2%8i294cstr!s4$9i2:4LEN!sB%:Q!y%$Q1\Q1^Q1`Q!wY-!wG$Q!wO&Q!wJ&Q!wE&Q1k!v6,mQ!w1$Q1oQ!w#$Q1rQ1sQ!w$&QO2S1zO4Q1tO7Q1uQ1x!uh%!u\%!uS1QO2f!ti%6!u?%!u9%!u1%!u%Ap-0p-0!|,'IQ1gg00RDS1{g00S0S1|!xj%SYS1}!s1%TB!s-&c!#3Y$2S1~g00UAS20!s@%UjS21Q21g00VIS22O1O1S23O2S24O3Q!sz$Q!su$Q1~Q!s\$Q21Q!sO$2O3!s8'2O2O3S25O3g00VhS26!#5]%g!#3M$!{T+WT!tF%X2S27Q1Ef2O2f!wD+O4S28Q!{h,XPS29!wN7g00Y4S2:!sB;XS2;!sB:Z<S2<!sB7f4O6S2=!xh@g00Z`S2>!v-$!#;[%2S2?g00[CS2@!y&'BO2S2A!y&&S2BO7Q!t_9!y~A2AQ!}j&!ys%!u/:5O6S2CO7!~/$[jS2DQ1nO1Q!vZ9!tAB!uR%5O2S2EQ2@Q2?!tL+!s}&!v?B\LS2F!|4'zO3Q1sQ2E!sk&O8O8!|2;i2;4__x1pB012;i2<4__x!#8z$<i2=4__p!sB%=i2>4__p!sB%>!|#1aQ1bf!#4U$Ef1!#7T-ef3O2O!sA+f2O3Q1]g00\oS2G!}U+2O2pB1000!s++12;!s+$<!s+$=!s+$>f0!t2,NO3S2HQ1df1Q1Gf2f4O6!~CAO9!#?40Q2G!#?7%NO2S2I!#??,;Q1QO1S2Jg00]LS2K!#?+%!s@$NO1Q2JO3S2L!#?_-S2MO4g00^`S2N!xE$I!v;$!tA/f0Q2MO4i2?1z!vg$?f0!#BS&_<!s0$O1!#A+8!t+&_]!s9/g00aAg00bYS2O!tr+!uE$PQ!s8-!#A&$7O1S2!uN$RO2S2S!sH4!sC%TO1S2UO2S2V!sj54!#E{,!#Ah$2W!#A_%2XO1S2YO2S2Z!s_;4Q1OO1S2[O1S2\O1S2]O1S2^O1S2_O2S2`!tc5X!t+%aO2S2b!t`=!tV'!sT%cO2S2dg00clg00eJS2e!#D[&1p,1bp,2csO3S2fg00f^S2g!s}-!tm%hQ21!s%$3O1S2iO1S2jO3Q!sP014Q1PO1S2kO1S2lQ!sH6=!vS-6O1S2mO1S2nO1S2o!tz%pQ2i!t#7AO1S2qO1S2rQ!tI9!uo%n!um,s!sO$O=S2tf0g00h1S2ug00hLS2vQ1bQ!s+%10Q11Q12Q19Q!{C02hO1S2w!sl$S2xO2!s0&y!sb,!s+;!sz=lO1S2z!sp&{!sz+|!snSpO1S2}!vK$S2~O2!s0%30!tdYrO1S31!tZ%32!td'33!u`E!t:UsO1S34!t0&5!t:+6!t:]!s+>2vO2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2g00hhS3_Q2uQ2vQ3^Q!s2&yQ3]g00iDS3`!w0'!zv$g00j_S3ag00kJS3bg00kdS3c!sD%O2S3dQ1:O2Q1]Q2G!#M6$Q2hO2S3e!|e$6O1S3fO2S3gQ1GO2Q!#O4'3bQ1F!#:]$l;S3hQ3dQ3gg00l]S3i!#O@$!#Md,Eg00mCS3j!s\$!s%$2Gg00mcS3!t{$3eQ!#N@DQ1ZQ2hQ2h!#N;%2hO2O<Q2jQ3f!s9&!t|%lOB!#Os$Q1WO<!#FJ&_!uU'!#=<$Q!#Mw$!uf%m!#MV%3eQ2h!#Mw,2h!#9:$3n!sG,!#Mw&!s2$!#G>5Q1{!#F8%24Q25O3Q!#Ef0S3o!#In'!#EF+!#Ae:!#E<8!#CV:!#DoAQ!#B3$!#DU$!up%p!#AQ&!#DRX3p!#DR1C!sq%!#D2@2B!#CUGQ!#CP$2E!u$&!xL%q!#C[%!#DH&O8S3r!#C^<!#CV$!#CN$!#CF$!#C>C0!xs-3n!#C>/2Q1BO3S3s!|C%f2!tc$f3!#C<&S3t!#C?C2HQ3mQ1Gf1f2f8!#C2<O4O4!~L'\Q!~X,[!s2-Z!s2-Y!s2-X!s2'|Q3WQ!~w-z!|>$aQ3bQ3c!s5%O2S3u!~h6lO2S3v!w<&w!~`:Q3hQ3uQ3wQ!~V7Q!~Q1Q3!tP$3v!~LKlQ2l!~L'l!~L-!~A@l!~A3!u?$x!}x'vQ2l!~A/l!~A&y!sG,!~A,v!~A3!}s~!}sP!uJ$z!}sbz!}s@!|du!w>+3y!|d&!|=Jx!|=RV!{q-U!s2-T!s2&30Q3S!{}/}Q2i!{}-}Q2iO2S3{!{}6pO2S3|!#FO&!#Ip$3}O2S3~!|2?{Q3~!|2L}Q3|!|2KpQ2p!|2'p!|2%iQ3}!#;X&}O2!|:>p!|:3pO2S4!#Pk%Q3|Q2p!|:/p!|:%41!sG,!|:,|!|:~!|:`!uJ$2!|:a42!#;/~!#;/2}O2!#;+3!}Cs!xG+41!}C'!#:t,}!#:t-!}ZG40!}ZRR!}N-Q!s2-P!s2-O!}f'3Q3N!}f-31!#:e/!#L'$2S43!}f6rO2S44!#:e$45!}Y>43Q45!}YK31Q44!}YKrQ2r!}Y'r!#:eJr!}Q3!u?$6!}0&44Q2r!}Q/r!}Q&7!sG,!}Q+44!}Q~!}Q`!uJ$8!}Qb8!#:e~!#:e5!w>+47!#:eO46!|1RM!{q-L!s2-K!s2-J!s2-I!s2-H!s2-G!s2-F!s2-E!|m'6Q3D!|m/4!|m14!|m&9!|m6sO2S4:!|m&;!|m?9Q4;!|mL4Q4:!|mKsQ2s!|m's!|mKs!|m3!u?$<!|L':Q2s!|m/!#dJ%4=!sG,!|m,:!|m~!|m`!uJ$>!|mb>!|m~!|m7!w>+4=!|mQ<!|mRC!{q-B!s2-A!s2-@!s2-?!s2->!s2-=!s2-<!s2-;!s2-:!s2-9!s2-8!s2-7!s2,2vQ3_Q3_O4!s$ug00nFS4?!#lT$g00o[S4@Q2PO1!s9'10nS4Ag012AS4BQ13Q14Q2TO1S4CO1S4Dg012gQ2fO1O2O1S4E!#mI+2jQ2xO2S4F!s:&4@Q2S!t&'Q4@Q4BQ!sh$4B!sh-G!sT-V!sT75!t>/H!sF'A!sF+7C!sF-I!t^1{O2S4J!t0-Z!t078\!sh-K!v&+:8Q4BQ18g01;K!sH-L!t2-iQ2~O2S4M!tf5<f!sZ-N!sF5>E!sF-O!sF5?`!sF-P!sF5A;!sF-Q!un032O2S4R!un-`!un7BV!sh-S!sT-b!sT/2d!s4,!tL,D6!sb+!sC5EP!sC>Fn!sC>HL!sC>Ij!sC3!ue&5O2!uT5KI!sq>Li!sC>NJ!sC>O!s`?QM!sC>Rj!sC>T!tB?Uh!sC>WH!sC>Xm!sC>Z!wm?[!t|?]G!sC>^!{_,!$9K,!s$HS4T!sKE!s$-1eQ4?Q2tO1eQ1MQ1hQ19O1S4U!#n<0!#vE%oO1S4VO1S4WO1!$,#'3S4XQ4UQ10Q4Ug01`ES4YQ19g01`bS4Z!uN+b0S4[Q!#vD,Q!$2W$3O2S4\O1S4]Q!s`'cDS4^!s`+dRS4_g01eeS4`!sh1<!#z3$4a!sp%!vT$S4b!so%Q2x!s/&!tU'Q!tP22R!tP+cO1S4d!sVB1<Q2!ty$!#iF'1S4f!t3CU!t3+gO1S4h!t3E!#z5+>O1S4iO1S4jO1S4kO1S4l!tK-m!ss'!vM&Q4_Q!vC52]O1S4n!vC0o!vC'{!u6CY!u6+pO1S4q!u6E!#;5$r!tv-s!s[%f0!tD'~!u/H!#zB+m!#z@%4tO1S4u!uA0v!sr4!so7!v[%wO1S4x!th-y!scH!tT%!wP%z!tW%{O1S4|!sp-}!spL4Q1?O1S4~!sp$50O1S51!sp,52!sp&32!wbC_!wb'53O1S54!yrH2kO1S55O1S56!tD-7!t;Ca!t;+8O1S59!sVCc!sV+:O1S5;!wmIC!v3%<!th-=!wjN2Q!$$\'5>!sj-?!wdO=!#3^$5@!sr,A!sr-B!t^N!sj/C!sj-D!v+IV!s`%E!s`-F!y4'5!wG2g01g9!xa94t!sn%G!|G/5H!tRIw!sb%I!tR-J!|DOj!ux,K!sj-L!sj4!~a:4{!sc%M!u30N!tQOz!tQ,O!tQ-P!sjH50!s`%Q!s`-R!tLO~!tL,S!sj-T!sjH2q!s`%U!s`-V!tLN1!z?-W!sj-X!tLI^!s`%Y!s`-Z!x#K!}H&\!tO,[!x10\!soO!sr%[O1S5]!sw,^!sw0_!}OO!sl-`!uT-a!tcK5!#o+$5b!tQ0cQ1L!#A~$5dO3O3S5eO3S5f!#BZ0S5g!s/'hO3!s$[!tx&2LQ5dO3S5iO3i2@1lpB012@Q1MQ!#CR25G!#CB%!s%+!}S-jO3S5k!#CT'!u~'!#Bv%Q!#B65!#Ag'!#A;'!#@l'!#@$'!#?O4!#?$'!#>T%Q4!zJ'!#>U+!#=j'!#=6'!#<M&!#;d4!#;='!#:a'!#::'!#9k'!#9:'!#8W'!#7l'!#71'!#6X3f0Q!we`5iO3!wR=1NO1Q!w;%l!w;2!#A^'!w:~!w:~!w:_Q5k!w;4S5mO3S5nO3S5oO3S5p!w13S5qO3S5r!s4'sO3S5tO3S5uO3S5vO!wYI2R!wY+w!{n35l!v4'!wZ3f0Q!t0L4e!t0+x!t0MQ5w!t9,u!um,!uECU!t;+y!t;VQ5!uW-t!tD,!u[El!tF+z!tF_Q5y!tO,s!tO/!uqEY!tQ+{!tQhQ5z!s\'!|l3f0Q!z8'!trP4r!tr+|!tr~!tr$Q5!t{-q!t{7!vqE_!t}+}!t}~!t}1Q5|!sJ'!#4__f0Q!#3<4!s$9!u}B56!u}+~!u}~!u}yQ5!sA&f0Q5o!v&E!s$%!y/Ca!v0'60!v0~!v0~!s/%!se&f0Q5n!v3E!s$'!v;Cc!v;+1!v;~!v;~!v;0Q6!#@%%f0Q5m!v<E!s$,!#5cBaO!$Rk%62!vF;!#\,+!vE~!vEqQ61!vF6S6!s524!sH3!vLCn!vL+5!yl<6!tm'!vMOf0Q!t\Uu!t\+6!t\qQ6!#DE&!x'Of0Q!w#1!uFR5M!uF+7!uF~!uFLQ66!sA'!zKd!sA&!#HiZ!s/&!#[F&!#Zc&f0Q!#R0&!s$]!w\C[!w\+8!w\~!w\~!w\~!w\8Q6!#N['!#^$&!#]O'!#\l'!#\;'!#[X'!#[#&f0Q!#W^2!s$c!xQC^!xQ+9!xQ~!xQ~!xQ~!xQwQ68!s/%f0Q5e!x-E!s$Q!x\Cb!x\+:!x\~!x\~!x\~!x\~19Q6!#ZK'!#cu%f0Q!#c6$!s$s!#>yBx!xr+;!xr~!xrU!#_i+!xq~!xq~!xqUQ6:!#gn$6<!x%%S6=O3S6>O3S6?O3S6@O3S6AO3S6B!sF%CO3S6D!sT'EO3S6FO3S6GO3S6HO3S6I!xz/S6JO3S6KO3!s$A!yJC|!yJ+L!#3>~!#3>T6!#d%%f0Q!u\d51!u\+M!u\~!u\^Q6!#D++6J!ueC!ugE<!ug+N!ug~!uggQ6M!s/&!~jOf0Q!{v1!s$E!vQC>!vQ+O!vQ~!vQ~!vQBQ6!#}}%f0Q6H!vNE!s$1!v\CA!v\+P!v\~!v\~!v\KQ6O!s/%f0Q6G!vWE!s$3!vgCC!vg+Q!vg~!vg~!vgTQ6!#<l%f0Q6F!v`E!s$5!vrCE!vr+R!vr~!vr~!vr]Q6Q!s/%f0Q6E!viE!s$7!v}CI!v}+S!v}~!v}~!v}fQ6!#Dh&!#EO3f0Q!#C_&!s$Y!wFCK!wF+T!wF~!wF~!wF~!sA$S!s/%f0Q6C!w5E!s$?!wQCO!wQ+U!wQ~!wQ~!wQ~!wQ/Q6!#Mv&!#NB&f0Q!#Ly$!s$a!wgCQ!wg+V!wg~!wg~!wg~!wgAQ6!vG&f0Q6A!wPE!s$E!wrCS!wr+W!wr~!wr~!wr~!wrJQ6!#We%f0Q6@!wYE!s$G!w}CU!w}+X!w}~!w}~!w}~!w}SQ6W!s/%f0Q6?!wbE!s$I!x0CW!x0+Y!x0~!x0~!x0~!x0\Q6!uN&f0Q6>!wkE!s$K!x;CY!x;+Z!x;~!x;~!x;~!x;eQ6Y!s/%f0Q6=!wtE!s$M!xFC`!xF+[!xF~!xF~!xF~!xFnQ6!#l];f0Q!#lN&!s$o!xg6L!xP~!xP~!xP~!xP~!xP-Q6[!xQxf0!xP'S6\Q2N!$wW$hL!~>+!%&E$1Q5j!s/&2!s/45!s/F!s\G!$y5%!s4'i!sa<2!tZs!t$P2!s/~!s/7LQ11!$~-L!s$OS6]O3S6^Q6\Q1VQ4UQ6^O2!#8+01NO1g01ihQ6]O1O3g01k!&:A&Q6!&-K$!%=c$y!%7}$S6_O4O6Q5ig01l!zz$2LO2O6Q5ag01m7S6!%@l'5`!sc'!&0Tj5`O2S6a!%;h&!&0T@5`!&0T19!t]'!%gg,25!%g\26b!%?9+7Q1Ef1O2S6c!%?CB!%>jE!&+Y+6d!%QeN6aQ!%ec'!&&@+!%>J@!u[$!%>#%1BO3S6e!%D}%5`!%dy$1!%Q',12;f0Q1Gf6O2S6f!vR/!x\%ZQ!xE-Y!xEtYO2S6g!xEJY!xE=!x&-!wxE!wKRg!wKY!w>,Y!w>8Q!w57X!w5/W!w5tWO2S6h!w5JW!w5~!w5>h!w5cW!w5MV!w5/U!w5tUO2S6i!w5JU!w5~!w5>i!w5cU!w5MT!w5/S!w5tSO2S6j!w5JS!w5~!w5>j!w5cS!w5MR!w5/Q!w5tQO2S6k!w5JQ!w5~!w5>k!w5cQ!w5MP!w5/O!w5tOO2S6l!w5JO!w5~!w5>l!w5cO!w5ML!w5/K!w5tKO2S6m!w5JK!w5~!w5>m!w5cK!w5MJ!w5/I!w5tIO2S6n!w5JI!w5~!w5>n!w5cI!w5MF!w5/E!w5tEO2S6o!w5JE!w5~!w5>o!w5cE!w5MD!w5/C!w5tCO2S6p!w5JC!w5~!w5>p!w5cC!w5MB!w5/A!w5tAO2S6q!w5JA!w5~!w5>q!w5cA!w5M?!w5/>!w5t>O2S6r!w5J>!w5~!w5>r!w5c>!w5M=!w5/<!w5t<O2S6s!w5J<!w5~!w5>s!w5c<!w5M2!w5/1!w5t1O2S6t!w5J1!w5~!w5>t!w5c1!w5L4}!w5-4|!w5s4|O2S6u!w5I4|!w5~!w5>u!w5b4|!w5My!w5/x!w5txO2S6v!w5Jx!w5~!w5>v!w5cx!#3SLcg01nOS6w!#3X'b!#3XsbO2S6x!#3XIb!w:~!w:>x!#3Xbb!w:M_Q!w5-^!w5t^O2S6y!w5J^!w5~!w5>y!w5c^!w5M\!w5/[!w5t[O2S6!'$~I5[!w5~!w5>z!w5c[!w5MN!w5/M!w5tMO2S6{!w5JM!w5~!w5>{!w5cM!#;vLv!w5-4u!#;vsuO2S6|!#;vIu!w5~!w5>|!#;vbu!w5Mo!w5/n!w5tnO2S6}!w5Jn!w5~!w5>}!w5cn!w5Mb!w5/a!w5taO2S6~!w5Ja!w5~!w5>~!w5ca!#7bL;g01oiS7!'I;&Q2c!w:s2cO2S71!w:I2c!w:~!w:=71Q6~!w:_2c!yE%!w:G9Q!w5-!{It2aO2S72!w5J!{I~!{I>72!w5ca!w5M7!w5-56!#@,s6O2S73!#@,I6!w5~!w5>3!w5b56!w5M4!{D/_!{Dt_O2S74!{DJ_!w5~!w5>4!{Dc_!w5L4s!w5-4r!#;vsrO2S75!#;vIr!w5~!w5>5!w5b4r!w5Mq!{D/!$Cts2YO2S76!{DJ!$Ct~!$Ct<76!{DcY!w5Mm!{D/l!{DtlO2S77!{DJl!w5~!w5>7!{Dcl!w5Mh!{D/!$Cts2UO2S78!{DJ!$Ct~!$Ct<78!{DcU!w5Mf!{D/e!{DteO2S79!{DJe!w5~!w5>9!{Dce!w5Md!{D/R!{DtRO2S7:!{DJR!w5~!w5>:!{DcR!w5M]!w5-1NQ6_!uY~!uY,1r!uYb!#UO&!#FjFHg021A!#J{'G!yjs5GO2S7;!yjI5G!yj~!yj>;!#J{bG!w7L1IQ19Q!&op%22!&TJ04!&NN&Q5dO3g023n!#6['!$[os4WO2S7<!#6[I!$[o~!$[o<7<!t{&1<!'k/%!#6h_W!sn,!wrH0Q4Ug025FS7=!x$$!&oy$\O!&kn'!&wX&!&wM-4c!sF,!&w6,4g!s=,!&vw'!&v`&!&vU-4p!sO,!&v>%Q!&u}'!&ur+!&u['!&uD'!&u,'!&tn&!&tc-53!s|,!&tL,58!s=,@Q5:O1Q!&mLRQ7=Q2MO1S7>O3e!$yX%7=Q2tO1Q!s:$O7i2A2GA!vz$!s+&i2B2H'!s2$B!s+%i2C4LENZ!s4$Ci2D3LEN!s3$Do").
Qed.

Lemma recast_Bi :
  rw_cells segs m (As + 2904) (dsBi_cells s0 (jw junk 2904) (jw junk 2920) (jw junk 2928) (jw junk 2944) (jw junk 2952) (jw junk 2968)
                                  (jp junk 2916 4) (jp junk 2940 4) (jp junk 2964 4)).
Proof.
  prep GA 2904 72.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsBi_cells, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsBi_cells, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_l_max_code ds_d_max_code ds_bl_max_code].
    rewrite ?le8_orc, ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 2904) (Z.to_nat 72))).
    change (sub junk (Z.to_nat 2904) (Z.to_nat 72)) with (sub junk (Z.to_nat 2904) (sum_nat [8;4;4;8;8;4;4;8;8;4;4;8]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_C : rw_cells segs m (As + 5300) (dsC_cells s0).
Proof.
  prep GA 5300 8.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsC_cells. cbn [cells_wf cell_wf]. auto.
  - unfold dsC_cells.
    cbn [cells_bytes cbytes ds_of_oracle ds_heap_len ds_heap_max].
    rewrite ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 5300) (Z.to_nat 8))).
    change (sub junk (Z.to_nat 5300) (Z.to_nat 8)) with (sub junk (Z.to_nat 5300) (sum_nat [4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

(* 1.4: deflateInit2_ zeroes the state past its first 8 bytes (memset(s + 8, 0, 5960)) before the recast, so every
   byte from 8 on is 0. The tail's two pads are zero cells, and high_water (5952) reads the same zeros the 1.3.1
   oracle reads at 5944. *)
Hypothesis HZ : forall k, 8 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Lemma sub_zero : forall n off, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub junk off n = repeat b0 n.
Proof.
  induction n as [|n IH]; intros off H8 Hn; [reflexivity|].
  pose proof recast_lenZ as LEN.
  rewrite sub_S by lia. rewrite HZ by lia. cbn [repeat]. f_equal. apply IH; lia.
Qed.

Lemma sub_zeroZ : forall off n, 8 <= off -> off + Z.of_nat n <= 5968 -> sub junk (Z.to_nat off) n = repeat b0 n.
Proof. intros off n H8 Hn. apply sub_zero; lia. Qed.

Lemma recast_D :
  rw_cells segs m (As + 5881) (dsD_raw (jw junk 5888) s0 (jp junk 5881 7) (jp junk 5908 4) (jp junk 5938 2) (jp junk 5944 4) (jp junk 5960 4)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZG_dinit_kit ()) [] "#%^#p%1p%2p%3p%4p%5p'2g0000g001US1!s-$oS11g002NS12g002ng003QS13g003oS14Q!s%$g004TS15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g0059S1;g005YS1<Q!si'!sl%67S1=!s4$!s++=!s2'!t+&>O1S1?!s2%@!s,%AO1!s$,S1BO1S1CO3S1Dg006\Q!uB$8BS1Eg008`S1FQ1:O1S1GQ1BO3p,1Hg009@S1Hp,4segsp,1mp,2Asg00:TS1Ig00;4S1Jg00<GS1KQ1C!uM+g00=ZS1LQ1JO1O3O4g00>:S1MQ11Q1C!s+$!t#4Q1IQ1JQ1Kf0!so+Q!sj-i201npB0120f0Q1:f2O6!sm?Q1:!sn8g00>X!sU+!sI&Q1<!vt'!w'/!w1+?!vo/!vw,N!s^'!sO+>!sE/Of0g00@QQ1DQ10Q1EQ1Gg00A8S1Pg00@3S1QQ1BO2S1RO3S1Sg00AUS1T!v@$E!sZ$1O1Q1F!se%O1!s?$1g00B:!sx'Ff!sI%f0O1O3!sZ%f1f0O3g00BW!s1$2O3i211y!v]$1i221x!s1$2Q1:!tb%C:S1U!tp%O2S1V!wm$EQ1PQ1Qf0O2!sU%S1WQ1BO1g00CTS1X!sI$!ty%EQ1;Q1Ef0!t#'FQ1Wg00D9S1YQ1B!s%$!t0%!ug$ZO<O<f3O4S1[Q!up$Df!zC&\g00EKS1]Q1Q!t^&^g00EgS1_Q!vP+`g00FIS1ag00FcS1bg00G>S1c!sI,d!vB'R!{=$O2Q1bQ1]!tY$QO2S1e!sG-QO3O2O2S1f!s5$EQ1Lg00GZS1g!ug$HFS1hQ!s3'fS1i!wX$g00IDS1j!s3+bS1kg00JFS1l!s;'K1S1mg00KPS1nQ1ng00L0S1og00LPS1pQ!}?$M;S1q!tH$!tk$rg00M^S1sQ!s<&NO2S1t!{$$NES1uO7g00NeQ!t6&Q1oO2S1vg00OGf0f2Q1Ug00P9S1wg00PYS1xO2!uh$wg00Q9f0f2O2Q1xO3dg00Qe!tJ%f!|5$S1yi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q!ww&NO2f0i267__arith!sD$6S1zi272z0!s5$7i282H!s2%8i294cstr!s4$9i2:4LEN!sB%:Q!y4$Q1\Q1^Q1`Q!wd-!wR$Q!wZ&Q!wU&Q!wP&Q1k!v6,mQ!w<$Q1oQ!w2$Q1rQ!vu,OO2S1{O4Q1uO7Q1vQ1y!uh%!u\%!uS1OO2f!ti%6!u?%!u9%!u1%!u%Ap-0p-0!|;'IQ1gg00RDS1|g00S0S1}!xu%SYS1~!s1%TB!s-&c!#8<$2S20g00UAS21!s@%UjS22Q22g00VIS23O1O1S24O2S25O3Q!sz$Q!su$Q20Q!s\$Q22Q!sO$2O3!s8'3O2O3S26O3g00VhS27!#63%g!#3[$!{_+WT!tF%X2S28Q1Ef2O2f!wD+O4S29Q!{s,XPS2:!wN7g00Y4S2;!sB;XS2<!sB:Z<S2=!sB7f4O6S2>!xh@g00Z`S2?!v4$4!vs+@g00[CS2A!y&'BO2S2B!y&&S2CO7Q!t_9!y~A2B!y~$r!ys'!u/:5O6S2DO7!~/$[jS2EQ1nO1Q!vZ9!tAB!uR%5O2S2FQ2AQ2@!tL+!s}&!v?B\LS2G!sk$tQ1{O3Q1sQ2F!sk&O8O8!|2;i2;4__x1pB012;i2<4__x!#90$<i2=4__p!sB%=i2>4__p!sB%>!|#1aQ1bf!#4U$Ef1!#7_-ef3O2O!sA+f2O3Q1]g00\oS2HQ1N!}U%2O2pB1000!s++12;!s+$<!s+$=!s+$>f0!t2,QO3S2IQ1df1Q1Gf2f4O6!~CAO9!#?b0Q2H!#?e%NO2S2J!#?m,;Q1OO1S2Kg00]LS2L!#?Z';Q1NO1S2MQ2KO3S2N!#@8-S2OO4g00_]!t-%JQ2Og026^g00bY!#@F-4!s%7@O1S2PO1S2QO1S2R!#?~,2SO2S2Tg00clg00eJS2U!#Aa&1p,1bp,2csO3S2Vg00f^S2W!t=+NQ22!s%14!sz%X!t''YO3Q!sW-<!#B3,!s+$!t^%ZO1S2[!ta,\Q2X!s_7!#Br0!uG%]O1S2^O1S2_O1S2`!sj'aQ24!tK:!tH%!sZ$b!tC,c!tC:!u#/AO1S2dO1S2e!s_,f!s_$O7S2gf0g00h1S2h!#BY$Q12Q19Q!xT,2MQ2YO3S2iO2!s0$Q1bg00hLS2jQ1bQ!s+5!sn91;Q2\O1S2k!tK$S2lO2!s0&m!sn9!szIaO1S2n!vY$S2oO2!s0&p!sbGcO1S2q!tT&r!t^+s!tLMfO1S2t!s^&u!sh+v!sb&2jO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2g00iDS38!wg0g00j_S39g00kJS3:g00kdS3;!x,&2S3<Q1:O2Q1]Q2H!#G>$!~J%3=!#I{,5!y8&3>O2S3?Q1GO2Q!#IF'3:Q1F!#4a$l;S3@Q3<Q3?g00l]S3A!#IR$!#Gv,Eg00mCS3B!s\$!s%$2Hg00mcS3CQ2MQ3=Q!#HRDQ1YQ1N!s%$!#HM$NO2O<Q2YQ3>!s9&3>O2OB!#J&$Q1VO<!#@K&_!u\'!#7=$Q!#H'%!um$!#LA&3=Q1N!#H'-N!#F>$3E!sG-!#H'%!s2$!#A?5Q1|!#@9%25Q26O3Q!#?g0S3F!#Co'!#?G+!#;f:!#?=8!#=W:!#>pAQ!#<4$1t!#;G&!#>HX1t!#>H1D!sq%!#>$@2C!#=KGQ!#=F$2F!#@M%!x>$!#=N$@!#=NE!#=F$!#=>$!#=6$!#=-C0!xb-3E!#=-/2Q1BO3S3G!|9%f2!t]$f3!#=+K2IQ3DQ1Gf1f2f7!#<w<O4O4Q2hQ2jQ37g00hhS3H!s7'6Q!s2,5!s2-4!s2'mQ33Q!~c-kQ2XQ39Q3:Q3;!s5%O2S3I!~T52\O2S3J!~T$6O1S3KO2S3L!~J:Q3@Q3IQ3LQ!~@7Q!~;1Q3CQ2kQ3J!~6J2\Q2\!}{&2\!~6%XQ3K!~6'!th$M!~9=2\!~92!uR%N!}p'JQ2\!~9-2\!~9&O!sG,!~9,J!~93!}k~!}kJq!v7'S3P!}va3P!}v~!}v4!w~$Q!}y4S3R!}|r!xM,3O!}|&!}o/K!}o/S3S!}rHN!}rR2!}U-1!s2-0!s2,2~!s2-}!s2'pQ2|!}y/nQ24!}y-nQ24O2S3T!}y6aO2S3U!#Cv&!#dw$3VO2S3W!}~?TQ3W!}~LnQ3U!}~KaQ2a!}~'a!}~%4Q3V!}~'V!#=6>2a!}{3!uT$X!}Z'UQ2a!}{/a!}{&Y!sG,!}{,U!}{~!}{`!uJ$Z!}{bZ!}{~!}{4!ye$[!#<v~!}x$!xJ+3Y!}x6V!#<iSX!}uQ2{!}E'sQ2z!}E/q!#<@0q!#<@%\!}E6cO2S3]!#5N%^!}8?\Q3^!}8LqQ3]!}8KcQ2c!}8'!t]$_!#<;'!#<0?c!}33!sc$`!|j']Q2c!}3/c!}3&a!sG,!}3,]!}3~!}3`!uJ$b!}3bb!}3@!#:yt!w>+3a!|#'!#:_H`!{hRy!#:;,x!s2'vQ2w!{t/t!{t1t!{t&c!{t6fO2S3d!{t&e!{t?cQ3e!{tLtQ3d!{tKfQ2f!{t'f!#E-,!{q@f!{q3!u?$f!{P'dQ2f!{q/f!{q&g!sG,!{q,d!{q~!{q`!uJ$h!{qbh!{q~!{q7!w>+3g!{qQf!{qRjQ3HQ3HO4!s$Eg00nFS3i!#dX+2YQ2iO2S3j!s:%g00o[S3kQ2TO1!s9'10nS3lg012AS3mQ13!#`@,7!#`0'3ng0286Q2VO1O2!sd'Q3lQ3mQ!sC$9V!sC>;3!sC31KQ2XQ2lO2!sT'k!sT+<O!sq4!sC,=k!t6>?J!sC>@f!sC2g02BA!sE+CT!tr74Q2o!tr,!ss,Do!uH:r!sT4!}M&oO1S3p!uG5FL!sp:u!sp,p!$&O,!s$@S3q!s/$1eQ3iQ2gO1eQ1M!~H$9O1S3r!#ae1SO1Q22Q2YO1S3sO3S3tQ3rQ10Q3rg01`ES3uQ19Q2iQ!s/$f0!s-%g01cDS3v!u<'1eeS3wQ!#in,!#gS3RO1S3x!yh,y!#4L&1S3z!s|%Q!sw'Q!sr<=Q!sj/{!sj-|!sjL4Q!#jH,3}!sj-~!sj&2l!u]+`bS40!u]+b0S41!u]@Z!t$'O1S42!t&,43!t&&!st'Q!so?!tt%]O1S44!sw/5!sw-6!ugN1=Q44O1S4!~1,48!sr-9!wGN!sj/:!sj-;!vR'2G!{D,I9!sn9!#m|'4<!si-=!wF'o!t^2g01dR!tc?2_!tc,>!sx%!|a$S4?!sz'r!sz-oO1S4@!wXB!#E3$!ti&A!sm'u!s\'@!}K$9O1S4B!}2$4C!}E44DO3S4E!s<1!sp'NQ4BO3S4FO3i2?1lpB012?Q1MQ!}^342O1Q!}V$4G!}V+!sm'!}Q&Q3t!s/'!|]+!{z+!{?3f0Q!td44FO3!tQ>5!tQ+H!tQhQ4G!tZ,D!tZ1!t\A2q!tW&I!tWqQ4H!s/'!{v'!{;'Q!zY5!yo5!yg'f0Q!xy5!uWO1;Q4>O1!#qr$4J!u\~!u\C!#8>&!u[5Q4I!u\$S4KO3S4LO3S4M!ue\3y!ue+N!ueD!tc+!xBuJQ4MO3S4OO3S4PO3S4QO3S4R!u='S4SO3S4T!uMK{!uM+U!x4E4N!uV+!t0M}!t0+V!t0MQ4U!t9,S!wlL48!t;+W!t;VQ4V!sS'!wm<f0Q!w4,!tgM:!tg+X!tgzQ4W!tp,Q!tp5!trE<O1!#~J$4Y!tr~!tr$Q4X!t{,P!t{7!t}6g02JMS4Z!tV$mQ18!#F7$4[!vx&\!u+,4@f0!sc'S4]Q1!{D$4\O2S4^!um1!#=;/!$+Z+4_!wx+`g02JlS4aQ4_Q2X!#Rb&!$?6_!$9+$<Q17O1S4bO2S4c!$?I+4_O2S4d!#P=&!$?I=4b!sS$!$?I/9Q39!#V_%4_Q1FQ2XO1S4eO2S4fQ1B!#V}'4_!#Vr$4g!$:_$4hQ1T!#Pa&]!#V#/]!s=%g02LPQ1]!$JC%!$7D$!s+%2S4iQ4fQ4gQ3A!sk'!s%-2H!sw0!s18!sJ$!s%$U!t;&n!tF+MQQ2H!tF&4O2i2@1m!s]$@!s+$0S4jQ4_!uh$U!vb'Q4eQ3KQ1X!#Xy/!#Xv%!t[91!$%l&!$M6$!$L6&4k!#X_+<S4lOB!$Ki&Z!#Xd+!y$_!#gs$4dQ!#re'B!xmC4h!xe1O4O4O6!{h+Q4`O3S4m!~J&4\Q4]Q!{d@!$4_+4n!{d+oQ4aQ4n!{_j!{L0nO2S4p!{LJn!{L>nQ!{D%q!{D0n!{D&r!{D&s!{D>4iQ4qQ4r!zz`4j!tY$n!z@'n!z@+!yG}p!yGOs!yGBoO3!yD'ZQ19Q4[!#FG%!#S{+f0!yW;!#MM$dO!#Ot,u!#Ha'v!#9p1!sx-Q4t!#7S+!#7P&tO2Q4v!z9$uQ3s!z9tuO2S4w!z9Ju!z9>uQ1FQ3sO1S4xO2S4y!zA0uQ!#8&$z!zA&{!zAByQ4z!zAdu!td$U!u^'Q4xQ4b!#5[N4kQ3s!sZ$!sk%bO2O<S4|!{&{wQ4c!{&L{!{&84IQ4aQ2c!yBp!#oh'!y7B2c!y7=2cQ!y/%}!y//2c!y/&~!y/%50!y/B}Q4~!y/c!#uI$3_!y#&!x>|3b!x>$S51!xAI50!#4E>IQ4vO3Q4mg02N5!#3<'O1S52g02No!s3$!#E~~!s/%YQ4PO3S53O3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<!#YC+!th~!s\'!#P4,!s8&!#Rs'`Q4KO3S5=O3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3g02O_S5KQ3r!s%%!$2M%5LQ!wY$PZS5M!sC&52Q52O4S5!uc&O1S5Og02QAS5P!sG$L!sd'QQ!s\%!sm$Q5NO4S5Rg02QnQ5QQ!s1$RdS5S!sJ'NQ!s2%!t4$g02S[!xx$!yT$3S5TQ5OO4S5UQ2ig02TJS5VQ3rQ2iO2Q5<Q5JQ!u9%!t>'Q5OQ5UQ3tQ!sO%3tO2Q5;Q5I!sO94N!sO&4NO2Q5:Q5H!sO:U!sO'UO2Q59Q5G!sO:V!sO'VO2Q58Q5F!sO92l!sO&2lO2Q57Q5E!sx:G!sx'GO2Q56Q5D!sO:H!sO'HO2Q55Q5C!sO:W!sO'WO2Q54Q5B!sO:X!sO'XO2Q53Q5A!sO:Y!sO'YO2Q4PQ5@!ul:o!ul'oO2Q4OQ5?!sx:J!sx'JO2Q4MQ5>!sx:r!sx'rO2Q4LQ5=Q5P!z,%Q!yX$!#Gn$f0Q4KQ4K!s}'KO2O:O;!s$=Q4FQ4F!sU'FO2O9i2A5lemmapB012Af2!#A@&oQ!#Ss~!#Ss-!#31J!s/&I!sA'!#gx%f0Q!#go$!s$C!#Vg44v!u[~!u[^!#au+!#jT'o!u[&S5W!u^U2N!x;~!x;`vQ!uFE!#Y&,5Xg00^`!#vd$h!#Ig+NQ1IQ11Q2Y!s/&3s!s8'X!s/E!sS+!s\?4!s/4!swF!sA0LQ11!#z%DO!xS$YO3S5ZQ5X!#K@%5ZO2!#l9-Mg01ihQ5YO1O3g01k!$~c&Q5!$Xu$!#Al$z!#@I'6Q4Fg01lY!wO$NO2O6Q4If0O6Q4@f1O6O2i2B2ZH!sX$Bi2C2ZB!s2$Ci2D2ZA!s2$DQ4=g02U6!t<'4!#C#g!$tv-4<O2S5[!#FaE1Q!sS$!#Fa1!t]&!$Z0,26!$Y}25\!$1;+8Q1Ef1O2S5]!$1EB!$0lE!$p{+5^!$BMN5[Q!$BB'!$nb+!$0L@!u[$!$0%%1BO3S5_!#OG&<!$Ah$1!$Ah,12;f0Q1Gf5O2S5`!#FX16Q4;g01m7S5a!xJ+:!xJt:O2S5b!xJJ:!xJ=!x/-!w}E!wPRb!#Wa+!wPO!wC,:!$Q#$!wC2Q!w:79Q!w5-8!w5t8O2S5c!w5J8!w5~!w5>c!w5c8!w5L3~!w5-3}!w5s3}O2S5d!w5I3}!w5~!w5>d!w5b3}!w5M|!w5/{!w5t{O2S5e!w5J{!w5~!w5>e!w5c{!w5Mz!w5/y!w5tyO2S5f!w5Jy!w5~!w5>f!w5cy!#7bL?g01nO!#7d'>!#7ds>O2S5g!#7dI>!w7~!w7>g!#7db>!w7MAg01oiS5h!#G+'c!w:m3!#?|I!#e'5!w/~1EQ!#c5%!v|U4~!vtH6Q!vo,45!{'t5O2S5i!{'J5!{'~!{'>i!#lW+!{'Y5Q4b!{'J3!w5/2!w5t2O2S5j!w5J2!w5~!w5>j!w5c2!w5M!$E9:S!$E9%S5kO1!wY-2S!wYs2SO2S5l!#3dIS!wY~!wY>l!wYb2S!wYL10!$5J$5FS5mQ1!$So$!$Xx%Q3kQ!wW$!$SU&Q5mQ2OO1S5nO3e!#]X%5mQ2!u|$nO3eO7i2E2G!#WE$Ei2F2H'!s2$F!s+%i2G4LENZ!s4$Gi2H3LEN!s3$Ho").
Qed.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

Lemma recast_lt : dlt segs m L0 s0.
Proof.
  arr_prep GA 212 2292.
  unfold dlt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_ltree_fc ds_dyn_ltree_dl].
  rewrite (avct_orc junk _ _ 212 573) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_dt : ddt segs m L0 s0.
Proof.
  arr_prep GA 2504 244.
  unfold ddt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_dtree_fc ds_dyn_dtree_dl].
  rewrite (avct_orc junk _ _ 2504 61) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_bt : dbt segs m L0 s0.
Proof.
  arr_prep GA 2748 156.
  unfold dbt, u16arr. cbn [dl_As ds_of_oracle ds_bl_tree_fc ds_bl_tree_dl].
  rewrite (avct_orc junk _ _ 2748 39) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_blc : dblc segs m L0 s0.
Proof.
  arr_prep GA 2976 32.
  unfold dblc, u16arr. cbn [dl_As ds_of_oracle ds_bl_count].
  rewrite (av16_orc junk _ 2976 16) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_heap : dheap segs m L0 s0.
Proof.
  prep GA 3008 2292. apply u8arr_of_rw_cells in GA.
  unfold dheap, u32arr. cbn [dl_As ds_of_oracle ds_heap].
  destruct GA as [GB GW]. split.
  - rewrite (av32_orc_s junk _ 3008 573) by (try lia; intros i Hi; rewrite arr_s32_of_get; f_equal; f_equal; lia). exact GB.
  - rewrite av32_length. rewrite sub_length in GW by lia. exact GW.
Qed.
Lemma recast_dep : ddep segs m L0 s0.
Proof.
  arr_prep GA 5308 573.
  unfold ddep. cbn [dl_As ds_of_oracle ds_depth].
  rewrite (av8_orc junk _ 5308 573) by (try lia; intros i Hi; rewrite arr_u8_of_get; reflexivity). exact GA.
Qed.
End Recast.

Lemma recast_bytes : forall (m : mem) A (junk : list byte) n, rw_cells segs m A [CB (Z.to_nat n) junk] -> 0 <= n ->
  u8arr segs m A (av8 (blk_bytes (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat n) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  rewrite (av8_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_bytes; rewrite arr_get_init; unfold init_u8; rewrite wrap8_g by apply orc_range; reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

Lemma recast_ush : forall (m : mem) A (junk : list byte) n, rw_cells segs m A [CB (Z.to_nat (2 * n)) junk] -> 0 <= n ->
  u16arr segs m A (av16 (blk_ush (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat (2 * n)) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  unfold u16arr.
  rewrite (av16_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_ush; rewrite arr_get_init, (init_u16_ole _ (orc_range junk)); reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

Lemma c2_u8arr : forall (m : mem) A (w : word), rw_cells segs m A [C2 w] -> u8arr segs m A (le2 w).
Proof.
  intros m A w [[_ Hb] Hw]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. cbn [cells_size csize] in Hw.
  split; [exact Hb| rewrite length_le2; exact Hw].
Qed.

Lemma head_cleared : forall (m : mem) A (a : arr),
  u8arr segs m A (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) ->
  rw_cells segs m (A + 65534) [C2 (wq 0)] -> arr_len a = 32768 ->
  u16arr segs m A (av16 (arr_fill (arr_set a (32768 - 1) DeflateState.NIL) 0 (32768 - 1) 0) 32768).
Proof.
  intros m A a H1 H2 LEN. apply c2_u8arr in H2.
  unfold u16arr. rewrite (av16_zero _ 32768) by (first [lia | intros i Hi; apply RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * 32768))) with (repeat (Z_to_bv 8 0) (Z.to_nat 65534) ++ le2 (wq 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length. replace (A + Z.of_nat (Z.to_nat 65534)) with (A + 65534) by lia. exact H2.
  - change (le2 (wq 0)) with (repeat b0 2). rewrite <- repeat_app.
    replace (Z.to_nat (2 * 32768)) with (Z.to_nat 65534 + 2)%nat by lia. reflexivity.
Qed.

Lemma dhead_LM_cleared : forall (m : mem) L X, ds_hash_size X = 32768 -> dlens X ->
  u8arr segs m (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) ->
  rw_cells segs m (dl_Ah L + 65534) [C2 (wq 0)] -> dhead segs m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X EHX LENS POST H2.
  unfold dhead, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred. rewrite EHX.
  apply head_cleared; [exact POST| exact H2| exact (ln_head _ LENS)].
Qed.

Lemma zs_tail_recast : forall (m : mem) A pre (jrest : list byte), rw_cells segs m A (pre ++ [CB 24 jrest]) ->
  exists (dt : word) (p3 : list byte) (adl resv : word), rw_cells segs m A (pre ++ [C4 dt; CB 4 p3; C8 adl; C8 resv]).
Proof.
  intros m A pre jrest H.
  assert (LEN : length jrest = 24%nat).
  { destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [_ [W _]]. exact W. }
  destruct (P.Zh_kit.le4_of_bytes (firstn 4 jrest)) as (zd & _ & Ed); [rewrite length_firstn; lia|].
  destruct (P.Zh_kit.le8_of_bytes (firstn 8 (skipn 8 jrest))) as (za & _ & Ea); [rewrite length_firstn, length_skipn; lia|].
  destruct (P.Zh_kit.le8_of_bytes (skipn 16 jrest)) as (zr & _ & Er); [rewrite length_skipn; lia|].
  exists (wq zd), (firstn 4 (skipn 4 jrest)), (wq za), (wq zr).
  eapply rw_cells_recastG; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 _]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf]. repeat split. rewrite length_firstn, length_skipn. lia.
  - rewrite !cells_bytes_app. f_equal. cbn [cells_bytes cbytes]. rewrite Ed, Ea, Er, !app_nil_r.
    transitivity (firstn 4 jrest ++ skipn 4 jrest); [f_equal| apply firstn_skipn].
    transitivity (firstn 4 (skipn 4 jrest) ++ skipn 4 (skipn 4 jrest)); [f_equal| apply firstn_skipn].
    rewrite skipn_skipn. change (4 + 4)%nat with 8%nat.
    transitivity (firstn 8 (skipn 8 jrest) ++ skipn 8 (skipn 8 jrest)); [f_equal; rewrite skipn_skipn; reflexivity| apply firstn_skipn].
Qed.
End S.
