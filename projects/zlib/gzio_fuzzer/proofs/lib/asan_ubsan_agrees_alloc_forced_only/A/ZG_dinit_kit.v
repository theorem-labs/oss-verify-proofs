(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 62 of its 227 lines of code are new or changed and 389 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/ZG_dinit_kit.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Startup_glue Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZG_dinit_kit () := KReplay.lz_vm "##~fC;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1A<ZG_dinit_kit1S6Recast:r!s,$_lenI47Corelib4Init5Logic2eq00!s@29Datatypes3nat00C!sE;6lengthI45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z6to_nat!tV>Z!t1I1!w|~!w|+;!w|,ZI!u%?0!ug=of_natC9!t|m3Lib4Step8rw_cellsK!y0;4list02I!tLr5Cells4cell00K!t'~5!uPB1C!|[78eq_ind_rC:!y:~7cb_subZC4!xi&9micromega;ZifyClasses7rew_iff!y8<3max!{v@1!t0B5mkrel!v$87iff_sym!tK34Znat5Nat2Z7inj_iffK!#4E:!tMFapp!sK68ZifyInst@!{j%_!~Z%_eq!t]>9is_nonneg!vO<2le!sB<8max_spec!#6d8or!#6d3!s@%3and!}|>2ltI!uW5:ZM!v/,!sW$!yz$!#7o=!zt%0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#<h-!sF81!t@A=!t@0C!y7<4findK!zhM2!vpD5Psatz06!sOK4!x5>3Pol01!#5B?3!t6K2!vo<3nat!sEC1!vBN1!}d@3!sD@2!}dF8!sJF6!sJF5!sJF3!|sE2!|sI1!w#<6option!so8!t:2!#DV<3add!#Ajn1P;Z!#=S+3sub!#>Z~S@!#Bx&_!#Dp$G!uB}7dsD_raw!t0}2j!t'qZ<DeflateState<ds_of_oracle!xa~orc!vA~jpK!#?=;1!#?X74True00!tb}:sub_!#P$$!#CHA;!#Ey%_rev!tz3Peano2le!#Q533Nat!}\$!#CR<6inj_le!tLB6mkapp2!sn+5!sm$8!tG$Na!t6G7inj_addK!w-=1C!#Klw8!~C%wf!#Ls~1!t'~02C!#V4?7Z_to_bv!~_~>ds_lit_bufsize!t8~;ds_sym_next!t5~:!t5&end!t4~:ds_opt_len!t4~=ds_static!t7~!uE'matches!t4~9ds_insert!|b~03!u8~9ds_bi_buf!|7~;!t3%valid!ys~=ds_high_water!#ce;3app!#7er3Mem3le4!uTq6ZIface8init_u32!u+z8!u+~u64!u+z2!u+~u16!t+x7swrap32!zZ,5Lists7ListDef6repeat!#hZ~!#hZ&9sub_zeroZ!#cz8!#CF$fl!#BLA3inj!#`:>7Inj_Z_!t3-7!s`&9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#l9$!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,rop!#45-!sS5I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`3!y<-6!#j8$!|:p!#K;/;concat_subs!#3NsTac7sum!#p^r!u81>!u8-_eq!|:+!~W%4List9app_nil_r!tU}7le2_!#Qj~t7le4!t0~kit9!t0&_s!u<~le8!u<s!#CV+;!#OF$bytes".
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
  prep GA 0 212. rewrite Z.add_0_r in GA.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsA_raw, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsA_raw, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match].
    rewrite ?le1_orc by lia.
    rewrite ?le8_orc_s, ?le8_orc, ?le4_orc_s, ?le4_orc by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 0) (Z.to_nat 212))).
    change (sub junk (Z.to_nat 0) (Z.to_nat 212)) with (sub junk (Z.to_nat 0) (sum_nat [8;4;4;8;8;8;8;4;4;8;8;1;3;4;4;4;4;4;8;8;8;8;4;4;4;4;4;4;8;4;4;4;4;4;4;4;4;4;4;4;4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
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
  ltac2:(KReplay.run1z (kr_t_ZG_dinit_kit ()) [] "#%^#p%1p%2p%3p%4p%5p'2g0000g001_S10g0029S11g002XS12g0038g003[S13g0049S14Q!s%$g004^S15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g005CS1;g005cS1<Q!si'!sl%6AS1=!s4$!s++=!s2'!t+&>O1S1?!s2%@!s,%AO1!s$,S1BO1S1CO3S1Dg006fQ!uB$8VS1Eg0094S1FQ1:O1S1GQ1BO3p,1Hg009TS1Hp,4segsp,1mp,2Asg00;2S1Ig00;RS1Jg00<oS1KQ1C!uM+g00>LS1LQ1JO1O3O4g00>lS1MQ11Q1C!s+$!t#4Q1IQ1JQ1Kf0!so+Q!sj-i201npB0120f0Q1:f2O6!sm?Q1:!sn8g00?J!sU+!sI&Q1<!vt'!w'/!w1+?!vo/!vw,N!s^'!sO+>!sE/Of0g00@oQ1DQ10Q1EQ1Gg00AVS1Pg00B3S1QQ1BO2S1RO3S1Sg00BQS1T!v@$E!sZ$1O1Q1F!se%O1!s?$1g00C6!sx'Ff!sI%f0O1O3!sZ%f1f0O3g00CS!s1$2O3i211y!v]$1i221x!s1$2Q1:!tb%D6S1U!tp%O2S1V!wm$EQ1PQ1Qf0O2!sU%S1WQ1BO1g00DPS1X!sI$!ty%EQ1;Q1Ef0!t#'FQ1Wg00E5S1YQ1B!s%$!t0%!ug$ZO<O<f3O4S1[Q!up$Eb!zC&\g00FGS1]Q1Q!t^&^g00FcS1_Q!vP+`g00GES1ag00G_S1bg00H:S1c!sI,d!vB'R!{=$O2Q1bQ1]!tY$QO2S1e!sG-QO3O2O2S1f!s5$EQ1Lg00HVS1g!ug$IBS1hQ!s3'bS1i!wX$g00J@S1j!s3+^S1kg00KBS1l!s;'KmS1mg00LLS1nQ1ng00LlS1og00MLS1pQ!}?$N7S1q!tH$!tk$rg00NZS1sQ!s<&NO2S1t!{$$OAS1uO7g00OaQ!t6&Q1oO2S1vg00PCf0f2Q1Ug00Q5S1wg00QUS1xO2!uh$wg00R5f0f2O2Q1xO3dg00Ra!tJ%f!|5$S1yi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q!ww&NO2f0i267__arith!sD$6S1zi272z0!s5$7i282H!s2%8i294cstr!s4$9i2:4LEN!sB%:Q!y4$Q1\Q1^Q1`Q!wd-!wR$Q!wZ&Q!wU&Q!wP&Q1k!v6,mQ!w<$Q1oQ!w2$Q1rQ!vu,OO2S1{O4Q1uO7Q1vQ1y!uh%!u\%!uS1OO2f!ti%6!u?%!u9%!u1%!u%Ap-0p-0!|;'IQ1gg00S@S1|g00SlS1}!xu%TUS1~!s1%U>!s-&_!#8<$2S20g00V=S21!s@%VfS22Q22g00WES23O1O1S24O2S25O3Q!sz$Q!su$Q20Q!s\$Q22Q!sO$2O3!s8'3O2O3S26O3g00WdS27!#63%g!#3[$!{_+XP!tF%XnS28Q1Ef2O2f!wD+O4S29Q!{s,YLS2:!wN7g00Z0S2;!sB;TS2<!sB:[8S2=!sB7f4O6S2>!xh@g00[\S2?!v4$4!vs+@g00\?S2A!y&'BO2S2B!y&&S2CO7Q!t_9!y~A2B!y~$r!ys'!u/:5O6S2DO7!~/$\fS2EQ1nO1Q!vZ9!tAB!uR%5O2S2FQ2AQ2@!tL+!s}&!v?B]HS2G!sk$tQ1{O3Q1sQ2F!sk&O8O8!|2;i2;4__x1pB012;i2<4__x!#90$<i2=4__p!sB%=i2>4__p!sB%>!|#1aQ1bf!#4U$Ef1!#7_-ef3O2O!sA+f2O3Q1]g00]kS2HQ1N!}U%2O2pB1000!s++12;!s+$<!s+$=!s+$>f0!t2,QO3S2IQ1df1Q1Gf2f4O6!~CAO9!#?b0Q2H!#?e%NO2S2J!#?m,;Q1OO1S2Kg00^HS2L!#?Z';Q1NO1S2MQ2KO3S2N!#@8-S2OO4g00_f!t-%JQ2Og00aTg00c6!#@F-4!s%7@O1S2PO1S2QO1S2R!#?~,2SO2S2Tg00dSg00f;S2U!#Aa&1p,1bp,2csO3S2Vg00gYS2W!t=+NQ22!s%14!sz%X!t''YO3Q!sW-<!#B3,!s+$!t^%ZO1S2[!ta,\Q2X!s_7!#Br0!uG%]O1S2^O1S2_O1S2`!sj'aQ24!tK:!tH%!sZ$b!tC,c!tC:!u#/AO1S2dO1S2e!s_,f!s_$O7S2gf0g00i6S2h!#BY$Q12Q19Q!xT,2MQ2YO3S2iO2!s0$Q1bg00iQS2jQ1bQ!s+5!sn91;Q2\O1S2k!tK$S2lO2!s0&m!sn9!szIaO1S2n!vY$S2oO2!s0&p!sbGcO1S2q!tT&r!t^+s!tLMfO1S2t!s^&u!sh+v!sb&2jO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2g00imS38!wg0g00kRS39g00l=S3:g00lWS3;!x,&2S3<Q1:O2Q1]Q2H!#G>$!~J%3=!#I{,5!y8&3>O2S3?Q1GO2Q!#IF'3:Q1F!#4a$lnS3@Q3<Q3?g00mPS3A!#IR$!#Gv,Eg00n6S3B!s\$!s%$2Hg00nVS3CQ2MQ3=Q!#HRDQ1YQ1N!s%$!#HM$NO2O<Q2YQ3>!s9&3>O2OB!#J&$Q1VO<!#@K&_!u\'!#7=$Q!#H'%!um$!#LA&3=Q1N!#H'-N!#F>$3E!sG-!#H'%!s2$!#A?5Q1|!#@9%25Q26O3Q!#?g0S3F!#Co'!#?G+!#;f:!#?=8!#=W:!#>pAQ!#<4$1t!#;G&!#>HX1t!#>H1D!sq%!#>$@2C!#=KGQ!#=F$2F!#@M%!x>$!#=N$@!#=NE!#=F$!#=>$!#=6$!#=-C0!xb-3E!#=-/2Q1BO3S3G!|9%f2!t]$f3!#=+K2IQ3DQ1Gf1f2f7!#<w<O4O4Q2hQ2jQ37g00o9S3H!s7'6Q!s2,5!s2-4!s2'mQ33Q!~c-kQ2XQ39Q3:Q3;!s5%O2S3I!~T52\O2S3J!~T$6O1S3KO2S3L!~J:Q3@Q3IQ3LQ!~@7Q!~;1Q3CQ2kQ3J!~6J2\Q2\!}{&2\!~6%XQ3K!~6'!th$M!~9=2\!~92!uR%N!}p'JQ2\!~9-2\!~9&O!sG,!~9,J!~93!}k~!}kJq!v7'S3P!}va3P!}v~!}v4!w~$Q!}y4S3R!}|r!xM,3O!}|&!}o/K!}o/S3S!}rHN!}rR2!}U-1!s2-0!s2,2~!s2-}!s2'pQ2|!}y/nQ24!}y-nQ24O2S3T!}y6aO2S3U!#Cv&!#dw$3VO2S3W!}~?TQ3W!}~LnQ3U!}~KaQ2a!}~'a!}~%4Q3V!}~'V!#=6>2a!}{3!uT$X!}Z'UQ2a!}{/a!}{&Y!sG,!}{,U!}{~!}{`!uJ$Z!}{bZ!}{~!}{4!ye$[!#<v~!}x$!xJ+3Y!}x6V!#<iSX!}uQ2{!}E'sQ2z!}E/q!#<@0q!#<@%\!}E6cO2S3]!#5N%^!}8?\Q3^!}8LqQ3]!}8KcQ2c!}8'!t]$_!#<;'!#<0?c!}33!sc$`!|j']Q2c!}3/c!}3&a!sG,!}3,]!}3~!}3`!uJ$b!}3bb!}3@!#:yt!w>+3a!|#'!#:_H`!{hRy!#:;,x!s2'vQ2w!{t/t!{t1t!{t&c!{t6fO2S3d!{t&e!{t?cQ3e!{tLtQ3d!{tKfQ2f!{t'f!#E-,!{q@f!{q3!u?$f!{P'dQ2f!{q/f!{q&g!sG,!{q,d!{q~!{q`!uJ$h!{qbh!{q~!{q7!w>+3g!{qQf!{qRjQ3HQ3HO4!s$Eg00oUS3i!#dX+2YQ2iO2S3j!s:%g0114S3kQ2TO1!s9+2QS3lg013nS3mQ13!#`@,7!#`0'3ng014TQ2VO1O2!sd'Q3lQ3mQ!sC$6>!sC>7e!sC31KQ2XQ2lO2!sT'k!sT+9K!sq4!sC,;1!t6><Z!sC>>@!sC2g01?e!sE+AB!tr74Q2o!tr,!ss,Bg!uH:r!sT4!}M&oO1S3p!uG5DN!sp:u!sp,p!$&O,!s$@S3q!s/$1eQ3iQ2gO1eQ1M!~H$9O1S3r!#ae1SO1Q22Q2YO1S3sO3S3tQ3rQ10Q3rg01F7S3uQ19Q2iQ!s/$f0!s-%g01FTS3v!u<+GlS3wQ!#in,!#gS3RO1S3x!yh,y!#4L&1S3z!s|%Q!sw'Q!sr<=Q!sj/{!sj-|!sjL4Q!#jH,3}!sj-~!sj&2l!u]+IJS40!u]+JbS41!u]@Z!t$'O1S42!t&,43!t&&!st'Q!so?!tt%]O1S44!sw/5!sw-6!ugN1=Q44O1S4!~1,48!sr-9!wGN!sj/:!sj-;!vR+L@!vO+MX!sn9!#m|'4<!si-=!wF'o!t^2g01O6!tc?2_!tc,>!sx%!|a$S4?!sz'r!sz-oO1S4@!wXB!#E3$!ti&A!sm'u!s\'@!}K$9O1S4B!}2$4C!}E44DO3S4E!s<1!sp'NQ4BO3S4FO3i2?1lpB012?Q1MQ!}^342O1Q!}V$4G!}V+!sm'!}Q&Q3t!s/'!|]+!{z+!{?3f0Q!td44FO3!tQ>5!tQ+H!tQhQ4G!tZ,D!tZ1!t\A2q!tW&I!tWqQ4H!s/'!{v'!{;'Q!zY5!yo5!yg'f0Q!xy5!uWO1;Q4>O1!#qr$4J!u\~!u\C!#8>&!u[5Q4I!u\$S4KO3S4LO3S4M!ue\3y!ue+N!ueD!tc+!xBuJQ4MO3S4OO3S4PO3S4QO3S4R!u='S4SO3S4T!uMK{!uM+U!x4E4N!uV+!t0M}!t0+V!t0MQ4U!t9,S!wlL48!t;+W!t;VQ4V!sS'!wm<f0Q!w4,!tgM:!tg+X!tgzQ4W!tp,Q!tp5!trE<O1!#~J$4Y!tr~!tr$Q4X!t{,P!t{7!t}6g01PSS4Z!tV$mQ18!#F7$4[!vx&\!u+,4@f0!sc'S4]Q1!{D$4\O2S4^!um1!#=;/!$+Z+4_!wx+`g01Q2S4aQ4_Q2X!#Rb&!$?6_!$9+$<Q17O1S4bO2S4c!$?I+4_O2S4d!#P=&!$?I=4b!sS$!$?I/9Q39!#V_%4_Q1FQ2XO1S4eO2S4fQ1B!#V}'4_!#Vr$4g!$:_$4hQ1T!#Pa&]!#V#/]!s=%g01R`Q1]!$JC%!$7D$!s+%2S4iQ4fQ4gQ3A!sk'!s%-2H!sw0!s18!sJ$!s%$U!t;%S>!tF+SaQ2H!tF&4O2i2@1m!s]$@!s+$0S4jQ4_!uh$U!vb'Q4eQ3KQ1X!#Xy/!#Xv%!t[91!$%l&!$M6$!$L6&4k!#X_+<S4lOB!$Ki&Z!#Xd+!y$_!#gs$4dQ!#re'B!xmC4h!xe1O4O4O6!{h+Q4`O3S4m!~J&4\Q4]Q!{d@!$4_+4n!{d+oQ4aQ4n!{_j!{L0nO2S4p!{LJn!{L>nQ!{D%q!{D0n!{D&r!{D&s!{D>4iQ4qQ4r!zz`4j!tY$n!z@'n!z@+!yG}p!yGOs!yGBoO3!yD'ZQ19Q4[!#FG%!#S{+f0!yW;!#MM$dO!#Ot,u!#Ha'v!#9p1!sx-Q4t!#7S+!#7P&tO2Q4v!z9$uQ3s!z9tuO2S4w!z9Ju!z9>uQ1FQ3sO1S4xO2S4y!zA0uQ!#8&$z!zA&{!zAByQ4z!zAdu!td$U!u^'Q4xQ4b!#5[N4kQ3s!sZ$!sk%bO2O<S4|!{&{wQ4c!{&L{!{&84IQ4aQ2c!yBp!#oh'!y7B2c!y7=2cQ!y/%}!y//2c!y/&~!y/%50!y/B}Q4~!y/c!#uI$3_!y#&!x>|3b!x>$S51!xAI50!#4E>IQ4vO3Q4mg01TE!#3<'O1S52g01U?!s3$!#E~~!s/%YQ4PO3S53O3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<!#YC+!th~!s\'!#P4,!s8&!#Rs'`Q4KO3S5=O3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3g01UoS5KQ3r!s%%!$2M%5LQ!wY$VjS5M!sC&52Q52O4S5!uc&O1S5Og01WQS5P!sG$L!sd'QQ!s\%!sm$Q5NO4S5Rg01X>Q5QQ!s1$Y4S5S!sJ'NQ!s2%!t4$g01Yk!xx$!yT$3S5TQ5OO4S5UQ2ig01ZZS5VQ3rQ2iO2Q5<Q5JQ!u9%!t>'Q5OQ5UQ3tQ!sO%3tO2Q5;Q5I!sO94N!sO&4NO2Q5:Q5H!sO:U!sO'UO2Q59Q5G!sO:V!sO'VO2Q58Q5F!sO92l!sO&2lO2Q57Q5E!sx:G!sx'GO2Q56Q5D!sO:H!sO'HO2Q55Q5C!sO:W!sO'WO2Q54Q5B!sO:X!sO'XO2Q53Q5A!sO:Y!sO'YO2Q4PQ5@!ul:o!ul'oO2Q4OQ5?!sx:J!sx'JO2Q4MQ5>!sx:r!sx'rO2Q4LQ5=Q5P!z,%Q!yX$!#Gn$f0Q4KQ4K!s}'KO2O:O;!s$=Q4FQ4F!sU'FO2O9i2A5lemmapB012Af2!#A@&oQ!#Ss~!#Ss-!#31J!s/&I!sA'!#gx%f0Q!#go$!s$C!#Vg44v!u[~!u[^!#au+!#jT'o!u[&S5W!u^U2N!x;~!x;`vQ!uFE!#Y&,5Xg01[F!#Yl$[b!#Ig'NQ1IQ11Q2Y!s/&3s!s8'X!s/E!sS+!s\?4!s/4!swF!sA0LQ11!#z%DO!xS$YO3S5ZQ5X!#K@%5ZO2!#l9-Mg01]HQ5YO1O3g01^d!sA'5!$Xu$!#Al$z!#@I'6Q4Fg01`M!wO$NO2O6Q4If0O6Q4@f1O6O2i2B2ZH!sX$Bi2C2ZB!s2$Ci2D2ZA!s2$DQ4=g01`k!t<'4!#C#g!$tv-4<O2S5[!#FaE1Q!sS$!#Fa1!t]&!$Z0,26!$Y}25\!$1;+8Q1Ef1O2S5]!$1EB!$0lE!$p{+5^!$BMN5[Q!$BB'!$nb+!$0L@!u[$!$0%%1BO3S5_!#OG&<!$Ah$1!$Ah,12;f0Q1Gf5O2S5`!#FX16Q4;g01bMS5a!xJ+:!xJt:O2S5b!xJJ:!xJ=!x/-!w}E!wPRb!#Wa+!wPO!wC,:!$Q#$!wC2Q!w:79Q!w5-8!w5t8O2S5c!w5J8!w5~!w5>c!w5c8!w5L3~!w5-3}!w5s3}O2S5d!w5I3}!w5~!w5>d!w5b3}!w5M|!w5/{!w5t{O2S5e!w5J{!w5~!w5>e!w5c{!w5Mz!w5/y!w5tyO2S5f!w5Jy!w5~!w5>f!w5cy!#7bL?g01co!#7d'>!#7ds>O2S5g!#7dI>!w7~!w7>g!#7db>!w7MAg01eSS5h!#G+'c!w:m3!#?|I!#e'5!w/~1EQ!#c5%!v|U4~!vtH6Q!vo,45!{'t5O2S5i!{'J5!{'~!{'>i!#lW+!{'Y5Q4b!{'J3!w5/2!w5t2O2S5j!w5J2!w5~!w5>j!w5c2!w5M!$E9:S!$E9%S5kO1!wY-2S!wYs2SO2S5l!#3dIS!wY~!wY>l!wYb2S!wYL10!#Z\$g5S5mQ1!$So$!$Xx%Q3kQ!wW$!$SU&Q5mQ2OO1S5nO3e!#]X%5mQ2!u|$nO3eO7i2E2G!#WE$Ei2F2H'!s2$F!s+%i2G4LENZ!s4$Gi2H3LEN!s3$Ho").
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
