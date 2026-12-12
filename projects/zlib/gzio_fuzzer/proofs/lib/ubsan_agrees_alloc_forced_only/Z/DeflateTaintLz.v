(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintLz.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 2 of its 766 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DeflateTaintLz () := KReplay.lz_vm "#$:;I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00!t4l9!t4&Lz6rb_dst00I47Corelib7Numbers7BinNums1Z!tHn?!tH&TaintRel3INV00C56Stdlib6ZArith6BinInt1Z2leK!tg?1C!tgk>!tg/Lz<read_buf_lenC!ut{6iv_ain!wB,4Init5Logic3and00C!sA19Datatypes3sndC!x~u8!un'C!{8x;cs_avail_in!t0y7ds_strm!vr82eq!vq?fst!zH<3subI!s`;4bool!{,>3ltb!sC<8eqb_spec!t,<7reflect!t0?eq!tm>prod00K!sFA1!#4sx5cstrm00!x]y:set_window!t/l6ZIface7arr_upd!u/y9ds!u-z9arr_slice!u0y8cs_input!t,y=cset!#3'~ate:cs_next!t/|<!u;$out_revC4!}k&5Lists4List:rev_append!uY}!tN'!xuyset_strm!xu~_total!wl~set!xw~!#:,%wrap!#@T?2!sD=8positive03!y>|et_adler!t/l!#?5+;!t#$32!#6F|8cs!u4%!vbG2!uYv9crc!uW&!#=3;add!#84r6wrap64!vsy;cs!}1,!#Es7not!#?U<list!#>/z9ds_w_size!t-~_mask!ygG1!tS~_bits!t-y>!#?c'!vh~<ds_hash!t1~!t1+mask!t1~ash!wT~=!vG+hift!x`}lit_buf!wU}Cds_pending_buf!xg~:ds_sym_!#Aun!#Im-!#UKn!#>N3p!#Br{7ds_head!yZ}!xM-!t3y?ds_dyn_ltree_fc!t4~!t4+dl!t4~yn_d!uB~!uB,d!uB~!#4S$bl_!u@~!t21!u>{;!t2%count!};~eap!t+y8ds_depth!v=}strstar!v=z<ds_looka!#4W|9ds_inse!u9{=ds_high_wat!#MMm!t20:ds_opt_len!#j<=!#c6=p!#\Hm!ut4static!#;m|?ds_match_leng!{S{>!#<{%!t3~!|`+ategy!t0l!#@:&Z_FIXED!zA}!#>-%!wF~!#?7%o!#b-z<!#n1'outK!t1k!#tv71!#S278eq_ind_r!xls;!#F$%_updK!#oU:1!#3$;>pow_pos_nonneg!#p?74True!#n5=:pow!sf&K!#Ue@1I!#d4&9micromega:ZM!s1';!t#%!v4$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#Y7<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op203K!uOA1!sF<6option!t78!uQ35!t~E!v@G3!sJF7!unI!v`F4!y%<8B!t<&!sH6!|6-CZ!sT$Checker_sound!w5=bool01!sxA=!sx0!sR6!|-&4f!zq5!#3'$5False!#a#m!#T8-ge!#8fl!#f3+?slide!#Yl$loop!#57;6to_nat!#~r;4and!#}q<3leb!#:tlFillWinModel3shm!t$yC!v92!wH$!v=<of!v=$!#<Ez5iv_pl!t,|8iv_w!#]<|8set!#[4}!t,$!#M\o!|/,:!xt,".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma land_wmask v : 0 <= Z.land v 32767 <= 32767.
Proof. apply land_mask_range. lia. Qed.

Lemma update_hash_rel W C B bnd ms pm s1 s2 h c : REL W C B bnd ms pm s1 s2 -> update_hash s2 h c = update_hash s1 h c.
Proof. intros R. unfold update_hash. rel_fields R. reflexivity. Qed.

Lemma update_hash_range15 s h c : INV s -> 0 <= update_hash s h c < 32768.
Proof. intros I. unfold update_hash. rewrite (iv_hmask s I). pose proof (land_mask_range (Z.lxor (wrap32 (Z.shiftl h (ds_hash_shift s))) c) 32767). lia. Qed.

Lemma cv_mono (C C' : Z -> Prop) bnd bnd' v : cv C bnd v -> (forall p, C p -> C' p) -> bnd <= bnd' -> cv C' bnd' v.
Proof. intros [A Bq] HC Hb. split; [exact A|]. destruct Bq as [Bq|[B1 B2]]; [left; exact Bq|right; split; [lia|apply HC; exact B2]]. Qed.

Lemma INV_insert_string s str : INV s -> INV (fst (insert_string s str)).
Proof.
  intros I. unfold insert_string. cbn [fst].
  pose proof (update_hash_range15 s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) I) as Hh.
  set (h := update_hash s _ _) in *. clearbody h.
  destruct I; constructor; dsr; try assumption; try (rewrite ?arr_len_set; assumption).
Qed.

Lemma insert_string_rel W C B bnd ms pm s1 s2 str :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  0 <= str <= bnd -> str < 65536 -> W (str + 2) -> str + 2 < 65536 ->
  snd (insert_string s1 str) = snd (insert_string s2 str)
  /\ REL W (fun p => C p \/ p = Z.land str 32767) B bnd ms pm (fst (insert_string s1 str)) (fst (insert_string s2 str))
  /\ cv C bnd (snd (insert_string s1 str)).
Proof.
  intros R I1 I2 Hs H16 Hw Hw2. unfold insert_string. cbn [fst snd]. dsr.
  assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1))).
  { symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R)); [rewrite (iv_wl s1 I1); unfold MIN_MATCH; lia | unfold MIN_MATCH; replace (str + (3 - 1)) with (str + 2) by lia; exact Hw]. }
  rewrite EW. rewrite (update_hash_rel _ _ _ _ _ _ _ _ _ _ R). rel_fields R.
  set (h := update_hash s1 (ds_ins_h s1) _).
  assert (Hh : 0 <= h < 32768) by (unfold h; apply update_hash_range15; exact I1).
  dsr.
  assert (EH : arr_get (ds_head s2) h = arr_get (ds_head s1) h).
  { symmetry. apply (aeq_get _ _ _ _ (r_head _ _ _ _ _ _ _ _ R)); [rewrite (iv_hl s1 I1); lia | exact I]. }
  rewrite EH. set (mh := arr_get (ds_head s1) h). rewrite (iv_wmask s1 I1).
  split; [reflexivity|].
  pose proof (r_chain _ _ _ _ _ _ _ _ R) as [CH CP].
  assert (CVmh : cv C bnd mh) by (unfold mh; apply CH; exact Hh).
  refine (conj _ CVmh).
  assert (CVW : forall v, cv C bnd v -> cv (fun p => C p \/ p = Z.land str 32767) bnd v) by (intros v Hv; eapply cv_mono; [exact Hv|intros; left; assumption|lia]).
  eapply rel_set_head.
  - eapply rel_set_prev; [apply rel_set_ins_h; exact R | exact (aeq_set C _ _ (Z.land str 32767) mh (r_prev _ _ _ _ _ _ _ _ R)) |].
    split; dsr.
    + intros h' Hh'. apply CVW. apply CH. exact Hh'.
    + intros p [Cp| ->].
      * destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite arr_get_set. unfold arr_inb. rewrite (iv_pl s1 I1).
        destruct ((Z.land str 32767 =? p) && _); apply CVW; assumption.
      * pose proof (land_wmask str). split; [lia|]. rewrite arr_get_set_same by (rewrite (iv_pl s1 I1); lia). apply CVW. exact CVmh.
  - eapply aeq_mono; [apply aeq_set; exact (r_head _ _ _ _ _ _ _ _ R)|]. intros; left; exact I.
  - dsr. exact (aeq_set C _ _ (Z.land str 32767) mh (r_prev _ _ _ _ _ _ _ _ R)).
  - split; dsr.
    + intros h' Hh'. rewrite arr_get_set. unfold arr_inb. rewrite (iv_hl s1 I1).
      destruct ((h =? h') && _); [|apply CVW; apply CH; exact Hh'].
      unfold cv. rewrite wrap16_id by lia. pose proof (land_wmask str). split; [lia|]. right. split; [lia|]. right. reflexivity.
    + intros p [Cp| ->].
      * destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite arr_get_set. unfold arr_inb. rewrite (iv_pl s1 I1).
        destruct ((Z.land str 32767 =? p) && _); apply CVW; assumption.
      * pose proof (land_wmask str). split; [lia|]. rewrite arr_get_set_same by (rewrite (iv_pl s1 I1); lia). apply CVW. exact CVmh.
Qed.

Lemma read_buf_len s dst n : 0 <= n -> 0 <= cs_avail_in (ds_strm s) ->
  0 <= snd (read_buf s dst n) <= n /\ snd (read_buf s dst n) <= cs_avail_in (ds_strm s)
  /\ cs_avail_in (ds_strm (fst (read_buf s dst n))) = cs_avail_in (ds_strm s) - snd (read_buf s dst n).
Proof.
  intros Hn Ha. unfold read_buf, cs_emit. cbv zeta.
  set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
  assert (Hl : 0 <= len <= n /\ len <= cs_avail_in (ds_strm s)) by (unfold len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  destruct (Z.eqb_spec len 0); [cbn [fst snd]; lia|].
  destruct dst; dsr; destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)| |destruct (ds_wrap s =? 2)]; dsr; lia.
Qed.

Lemma INV_read_buf s dst n : INV s -> 0 <= n -> INV (fst (read_buf s dst n)).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintLz ()) [] "#&zMp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g001VS11g0032S12g003PS13f2O1g004oS14g005KS15f1O2g005if4f3f2f0g007Nf4f1O2O5g008nS16Q16Q14Q15g009IS17Q10Q!t#$9fS18!sb%O3S19O3S1:O2!sT$:f2O2O2!sc':g00;BS1;g00<dS1<f4O1O1S1=!tQ$>BS1>Q12Q1;Q1<g00>\S1?!t7%Q19O3O1!u5$?9S1@Q1=Q1:O2O3!t0+!tp&Q!tk'Q18f5f4f3O3S1AO3S1B!tf&Bf3!tf/B!t@%f5!t\%CO2Q!tW-Q!tR,A!tR%Q1@Q1CQ1B!tM%Q13!sJ-8f6f5f4O3O3O1f0!te97f6f5O!tg$D!tb&Df5!tb/!sS-!sU$O3S1EO3S1F!t{&8!t{%G!t{<E!t{-GQ1F!t{'!t-49f8f7O3S1HO3S1I!t-&9!t-%J!t-<H!t--JQ1IO2O3!v%3:f9f8!v%,!tF1;f:f9O3O3!t@&;O1O1!t=<8f<f;f:O3S1K!tH-!s`$<!s5%!t&+K!y+$3g00?VS1L!zg%@6S1Mf;!sY&=!uU%NO2f;Q1Nn010!s#$2!|Q%O!sZ&Sf0Q15!z]$A5S1P!tk%!s;%3g00AXS1Q!sJ&O2Q1Qf1!s2$Q1LQ!sT+2!sT$!xx7Lg00B5S1R!s7%O2S1Sf1g00BUS1T!s;%fBQ15O4S1UQ!sN$g00C5S1VQ1SQ11!s:%Q1VO2S1WfAQ!s]&Vg00DSS1XfCg00F4S1Y!uI%GLS1ZfCO1!~H$HlS1[!s?%JFS1\g00KeS1]Q1<fC!w%/C!vN%^!zd%S1_!}A$MIS1`Q1_O1f!tq$aO4O2Q1_O4!tV+fBg00NjS1bQ!s}%B!s}/B!s}%cf4!s}%dg00PMS1e!v=$[!s+$\Q1dO1Q1`!s-$f4O4S1fg00PlS1g!s:$!x]$4i203dsti213offn011!x;$21012101!t`'2g00RMS1h!w/$SlS1ig00UPS1j!w|$VQ1Qg00W3S1kf!#3x$XQS1lg00XoS1mO1O2S1ng00YTS1o!ve$[5S1pg00\TS1qf0O1!u2-!uk$D!uk/D!uk%rf6!uk%s!uT&sO1f6O4S1t!yc%!t[&Q!tV%Q!tQ$^3S1uQ!tT$1S1vO2S1wQ!tT&^XS1xQ!tO'!sk$f0!{@1!{N3yg00`5S1z!tO$y!tO$!tb${g00`RS1|Q1zg00aiS1}Q1{!sG&1!t&$6O4i221xi231si242stn2001122000121123124!tB01O3S1~!#5J%~f@!u`%!~w/LQ1Sf2!wt+fC!{e%20!{Q+!{`'WfB!y}+Q1XfDQ!{K$Q1ZfD!#3w$t!zN%s!zN/CQ1bQ1_Q!yz&aQ1g!{$$S2!y^&!yP=Q1hf1Q1iQ!yA,n!wC$Q1pQ!xg9E!xg/E!w|$22f7!w'$23!xg%23O1f7O4S24!xg/!xF%Q!xA,!sE%!xAB25Q!x<%25!s|$!t7$6Q!x7$Q1}Q26!s=&!x2%7O4!wzGQ1^!#7@;!ww$3!ww,D!ww&7!ww6C!ww0E!ww,E!ww$24!ww$23!ww/D!ww$s!ww't!ww$sO1S28!wwvF!ww/F!ww%9f8O2S2:O2S2;!wz&;O1f8O4S2<!wzA<!wzG=!wz'=!s|$!wz$>!wz->!s=&!wz%8!wzGS2?!#;m,r!|o,!s>$!#=B3!x3$!w;+2fE!x3&@!x36D!x30F!x3,F!x3%<!x3%;!x3/EQ1bQ23!x3&24Q1g!{^$S2A!x3vG!x3/G!x3%Bf9O2S2CO2S2D!x3&DO1f9O4S2E!x3AE!x3GF!x3'F!s|$!x3$G!x3-G!s=&!x3%9!}/IO1i252L3pB1125i262L2!s2$6i272L1!s2$7f1!#?Q%3Q15O3S2H!#?T,5!#6`%5!#6l,5!~/0r!y:'5O2O3fBpB0125!s+$6!s+$7!#@K6UO3S2I!sw%2I!#7q520!#3??27!z_:7!z_62@O3O!ud%5!uv%!up%ei281e!ts$8f0O1g00cKQ2HO1Q1fg00cdS2JQ12O1!z{$!u<5!{D40!#4Q?f2O4O2S2K!#4S>f1Q!#4J$S2L!{@50!{@O!#Kp&!zX9!sD%!zWCM!zW'M!#3d+N!zW-N!#3dFO3S2O!x[&OfB!x[4!vg51!#3,?f3!#3+Bf2Q!~{%S2P!vdc!#<G?f!#<FGQ!vd'Q!~=,R!vd-R!~=GO3Q22!#<8;!va42!va0G!va,G!va$!#;t%D!va/F!va$;!va&3Q1gQ2;!#GI$S2S!vfc5!vf@5!vfGT!vf'TO1f:!vf%U!vf-U!s=&!vf%:!vf9S2V!#3C+29!#3C,V!#:|6!vw43!vw0H!vw,H!vw$5!#Df$]Q1<fH!#9B-H!#9B$Wf:O2S2XO2S2Y!wD/G!wD$D!wD&!#;+$DO!#E/9!wAQ6!wA@6!wAGZ!wA'ZO1f;!wA%[!wA-[!s=&!wA%;!{%;!#7-6fB!u=$QQ1k!#Fr$l!#Kk$2S2\!u'$L!#6{'f9O2Q14f9fE!tQ%]Q14f:Q2WO2S2^!|&-LQ1Vf2Q1o!wQ&I!wQ/I!wQ%_f;O2S2`O2S2a!vM%!sD-b!#L>%2c!vX'!tp$!so$vO!t%$2aQ1xQ!sP%S2dO2S2eQ2a!vh?O1Q2`!yz&hQ1XfJ!yW,JO1f5f7!#8t$f!xB/f3!u@,J!u@/JO1O1f<O2S2gO2S2h!u=,!sA$S2i!#I?&j!u=0J!u=/h!u=$!sP+kQ2h!x|Al!x|'l!tL%O2!xy-!s:'!xy$!x_8!#]q+f8!x?%8fD!tJ%m!xM$Q2BO2S2n!x?&2XQ2X!vS$fI!vX&!v>+2j!tZ&!v+/!t^/!s>0!tb&fF!t$%g00dDS2ofg!z6&u!s%O!#SP$2pO1S2qO1S2r!s7%sO1!s$1S2tO1S2uO1S2vO3!tJ+edS2wfhO!#TO%gDS2xQ!s%J!tL%O1S2y!t=3!tE,z!t;-giS2{fi!u_%2yO1S2|!sE-iIS2}fj!u~+2u!si%~!sJ-jnS30fkO1Q!u=0lQS31flO1Q!t?0n4S32fmO1Q!t70oWS33fn!tV&x!vh-34O1S35!sR,11;S36fo!sR&tO1S37!sE-2`S38fpO1Q!tu/14JS39fq!t0/!vmD34!vd;!ti%:!t--5kS3;!}j&rO1O2!tM-Q!s@$g017CS3<fs!sE%v!sE48aS3=ft!sE;:?S3>fu!t'-6!sH2;dS3?fv!sH$!u]9q!u:3@!sn7=JS3A!sn&!sH9?0S3B!t84!z4&S3C!sZ7@VS3D!s|'!sH8B<S3E!s|0!s%&pO1S3F!t+'G!sb7C`S3H!t+'!sH8EDS3I!t+-rO1S3J!sP7FfS3K!uv0!sE0HDS3L!sE-O2!s$1!#4u$g01IcS3Mfw!t@%!s:&KES3Nfx!s:%!#ol'1LhS3Ofy!sQ'!s2%Q3M!s9%!sf&zQ3MfzO1Q3Nfz!xv'!sm0NHS3Pf{!sm+!s2$!sL$!tQ'!#8s%|!vk$!sb0OlS3Qf}O1O2g01QMS3RQ!s7%g01QiQ1v!vU$sO1S3SO2S3T!s|%!sh,RFS3Uf~!v7%RQ!s2%Q!sN5SjS3Vp+01@!tw+!s5'!#3p&xQ!#61&S3W!sf3UPS3Xp+01A!sf+!s5'Q!sT5W5S3Yp+01B!sT+!s5'g01XWS3Z!w|0YoS3[p+01C!sV%!xj%!s8$DO1!#kC%!~U&[PS3\p+01E!s@&pB1000!sr+]5S3]Q1<!sI&!vz&^XS3^!#>&$p+01!#L:+!s4$O1fpfrO4S3_O2!#>0&!#>$%!sG&!#>''!s6&O1S3`fwO2O2S3!#@E+!sD-bfr!u[%!#;^%!sA+fwO2S3cO!#;d/!sD0O1S3d!t%%efM!v-&2oQ3e!#8C%S3feQ3fefL!sC'w!sC&zO3S3geQ3gefK!sC'{!sC&|O3S3heQ3hefJ!sC'}!sC&~O3S3ieQ3iefI!wJ'0!tB/jeQ3jefH!sC'1!tB/keQ3kefG!sC'2!tB/leQ3le!#>-&Q33!sC%35O3S3meQ3mefE!sC'6!sC&7O3S3neQ3nefD!sC'8!t|/oeQ3oefC!sC'9!s`&:O3S3peQ3peg01`7S3q!#3T'!xb,O2!s5$>!#rn$2~O3i291zpB0129S3rfB!sX&3_!yZ$`US3sQ12fr!yN/O4O!#4{/Q1Z!tT$!#9%%S3teQ3tefA!sK03<!sK+!vy$ueQ3uef@!sK1=!sK1veQ3vef?!sK1>!t=1weQ3wef>!#6b1Q3?!sN'!#9V5Q3A!sD@B!sD+!#9<4Q3D!sD@E!sD+!#8r4Q3H!sD@I!sD+!#9+4Q3K!u&1!sA/L!sA/!#8z0O2S3xeQ3xef=!#7G%3M!sU$S3yO2S3zeQ3zef<!sC'N!sC&{O2S3|eQ3|ef;!#5E'Q3O!sF&}!#5A%}Q3y!t5%~eQ3~ef:Q!#9A%yQ3{!#99%S40eQ40ef9!sp-P!sp%4!#63%4!#9>&S42eQ42eg01b1S43Q1!#PV$2Q1Mp+01DQ3`O2!s0'!#JE144!#6Q&fwQ44O3S45eQ45g01bKQ1vQ3SO2S46Q3RQ15!#KU%!t^%S!#9L$15Q3TO2!#6g$!s+%S47!sK&1vO2S48g01c3S49g01cO!s|%f1O3pB0000i2:2Ha!|g$:S4:Q48Q49!t3'!t$/!sF$;p-!#SY$2!#8@$d3g01dSS4<O1Q2JQ4<O1g01e?S4=!sH%e]S4!uW$2O2f1Q!s=$Q!sC'f;S4?Q12O1f3!sA/Q!sY%3O2f3Q!sH&O4!s2/!s43g01fY!s4$g01g7S4@g01g[S4A!s;'hFS4Bg01heS4CQ4Cg01iES4Dg01ieS4EQ!sQ&Q4BQ!sG$Q!sB$jIS4F!t|%k4S4G!uq$!#H_%2S4Hg01kWS4IQ!sA&mO2S4J!t_$l>S4KO7g01l^S4LQ4CO1Q4@!t7:m!s?8Q!tg9Q!tb'md!tD$5O2S4MQ4IQ4HO4Q!tE&nG!sb7f5O6O7Q!t_Dnk!t_TQ!v-$oOQ4M!tT&O6!t7B!svB!uJ%!vy$!#G}$!#Fw%2!t-&!t+,!smDg0206!s4$JQ4HO3!tp'8!s$%g020Y!sj,DO2g021;f0f2Q43Q1Lg021mS4N!}i&Lg022Mf0f2O2Q4NO3dg0239!wU%f1O3O4i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!}C$>i2?4__x2!s4$?i2@4__x3!s4$@i2A4__p!sP%AS4O!}M/Q14f1f0!#C},!}2$4O2Q2Hg023X!#Bu-f!#o$'Q1@f4!#bE$!#3U-!s+212>!s+$?!s+$@!s+$AS4Pf0Q14f{p+01HO!#DP&JO1f{!#Bz+!#Vd$qfrfwf6O8i2B7__arith!uw$Bi2C6__sat4!s6$Ci2D!s6%5!s6$Di2E7heq_len!s7$E!u/';Q1!#=K$S4Q!}N%ReQ4Ref!#pj,3Q!sH&!#68%4S!#HZ%S4TeQ4Tef!$:E,3U!sS&U!sS&U!sS+VeQ4Vef5!sS-V!sS&W!#8j%W!#HF%S4XeQ4Xef4!sS-X!sS&Y!sS&Y!sS+ZeQ4Zef!$4;,3Y!sS&[!sS&[Q!#Hm$S4\eQ4\ef!#8^'[!sP&]O2S4^eQ4^e!#tg&Q4]!#Hv,Q3\!#H;+G!#H;/G!wd$sO4S4_O2S4`!#H>5G!#H>1!#xO$4afx!tf%b!#H>/!sD&cfsO!#H>2!sA$fxO2S4d!#H>4!sD+O1S4eO2O2!#Jq/S4feQ4fef!{+&Q3]Q!xi'geQ4geOOi2F7iv_aout!|6$Fi2G5iv_po!s5$Gi2H7iv_pend!s7$Hi2I8iv_stra!sX%Ii2J6iv_pvl!s6$Ji2K5iv_m!s5%Ki2L6!sW$!s6%Li2M5iv_o!s5%Mi2N6iv_ain!s6$Ni2O5iv_hw!s5$Oi2P5iv_s!sT%Pi2Q6iv_ins!s6$Qi2R7iv_look!s7$Ri2S!sV$!sF%Si2T5iv_!tJ&Ti2U5iv_b!s5%Ui2V!t:$!s5%Vi2W!uq$!s5%Wi2X5iv_w!s5%Xi2Y9iv_sym!v&'Yi2Z!up$b!t<%Zi2[6iv_l!s6&[i2\9iv_hshif!vK%\i2]8iv_hbit!sK%]i2^!s8$mas!u:%^i2_!s8$siz!#yN$_i2`6iv_ws!#IS$`i2a8iv_w!sl+ai2b!s8$!sl+bi2c!s8$!sl+cfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=!$@0$!$B-$!$D4$f3f2f1f0ONn1!#Bu&1N112c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F!ty$!#~802mQ!#fB'1;Q1oQ2Y!#ho+!#ow$4hf5O2S4i!{j$!#fe%!#j:%I!#j:+IO1f4f6!#pk$!#fw$c!#hS&c!#nQ&!#hS,c!#nN-!#hS6S4jeQ4je!#j-%F!#j-%S4k!#n22!$Jq$f:fF!t2%4f;Q2_O!#w0-!#n+%!#jX5O1Q2g!uJ/K!uJ,KO1f6f8O4O2S4l!#l^:K!#l^-KO1O1f=!#4;$m!#q{$!s>,!#}7$4nQ4m!#HY2o!vK&4o!sf'!vK,!s:+!#kx>2]Q!#po'2`Q2`O3S4pQ13fJ!uS&!u9+4n!#kY+!u#+S4q!#5^0!uB-1S4r!tI%!#Tt'2ofh!#UU&4s!s;'wfi!#UM&4t!s;'{fj!#UE&4u!s;'}!#hu$~O3S4v!#8i&0!#hs$!sz$w!s;'1!#hq$!sz$x!s;'2fn!sz+y!s;'3fo!#V9&4z!s;'6fp!#V1&4{!s;'8fq!tL+|!s;'9fr!#Uy&4}!s;'!#Tg%!#gO&!sX$~!sC03<!#gM,S50!sC1=!#gK&!sC$1!sC1>!#c?%!s}$52!#Q}3?!#c6%!#TF8!sC?B!sC'!#TD7!sC?E!sC'!#TB7!sC?I!sC'!#T@7!t|0!s@/L!s@-O!#T>253!#<P&M!#e~$S54!s8'N!#ef$S5!#AC-O!#ec%!#f6$z!#f6$!s9$O2S5!sM%zQ3Mf{!#f9${!wG'2S5!#C5-Pf|!sn+!s2$!#Sw&58Q!#C},f}!#J-$S5!#T\-Q!#eN,Q!#eN,S5:!#Ck-p!#eL'3R!s5,!sR+!#VH-Vp!#e8/!s5'!#CC&5<!#Ci-p!#e6/!s5'!sR+=!#Ch-p!#e2+4!s5,!#Cn&5>!sO'!#eI&O2S5!#\U'!s;$E!#e^/Q!#eY$F!#Af05@!sn'!#dg,!ss%AQ!#eU$!#Cu-4bQ1xQ!#C>'4dO2Q!#Be$S5B!#c}-5B!#36&5CeQ5C!#c}/!sC%zO3S5DeQ5D!#c}/!sC%|O3S5EeQ5E!#c}/!sC%!}K$FeQ5F!#c}/!tB-GeQ5G!#c}/!tB-HeQ5H!#c}/!tB-IeQ5I!#c}/!sC$35O3S5JeQ5J!#c}/!sC%7O3S5KeQ5K!#c}/!t|-LeQ5L!#c}/!s`%:O3S5MeQ5MeQ!#cx4G!zB%!#c]+4_O2Q!#cX$s!#Hk-O4O6S5N!}v01Z!t2$!#4t'OeQ5O!#c[5!sK'!vW$PeQ5P!#c[5!sK0QeQ5Q!#c[5!t=0ReQ5R!#c[8!sN&!#c[9!sD?B!sD+!#c[8!sD?E!sD+!#c[8!sD?I!sD+!#c[8!u&0!sA/L!sA/!#6C4SeQ5S!#c[/5BO1S5TO2S5UeQ5U!#c[/!sC%VO2S5WeQ5W!#c[2!sF%X!#3:$5XQ5!#4_%YeQ5Y!#c[+5TQ5V!#6['ZeQ5Z!#c[2!sp%!#Pm%5[!#6b'\eQ5\eQ!#cV4EQ4a!#cV$EQ4!$1?1S5]!#C{&fxQ5]O3S5^eQ5^Q46Q47Q4:Q4;Q4OQ!#V,&|p+01IO!#4w&KO1f|!#Pi+K!#V,'xf6O8!#Uz$!#Up$!#Uf$!#U[$S5_Q!#8_,!uI&`!#53$aeQ5a!#U^2!sH%b!#8E$5b!#8>'ceQ5c!#U^2!sS%d!sS&d!sS+eeQ5e!#U^2!sS%f!vm&f!#8@'geQ5g!#U^2!sS%h!sS&h!sS+ieQ5i!#U^2!sS%j!sS&j!#8n'keQ5k!#U^/!sP%lO2S5meQ5m!#U^+5l!#U^:H!#U^/HO1frftO4O2S5n!#U[5H!#U[1!#Ko$5of!#j{$5p!#HF'!sD+f!$^v%!#UX,!s>%yO2S5!#Fx1!sD0O1S5!#F{%!#:p/seQ5s!#UX/!xc'teQ5teOOpB0!#N5&G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!sb%P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#kD$b!s+$!#R$~!#R$~!#Ll/1;Q2eO!$<v/!$9D+k!#QK&k!$:x5k!$:xBS5ueQ5ue!t>&!#Mv:mQ4qO2Q!#MK,4sQ4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q4|Q4}Q4~Q50Q51Q52Q53Q54Q55Q56Q57Q58Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q!#At44b!#Ae0v!#Ae/v!#@I'weQ5w!#Ae0v!#@I'xeQ5x!#Ae0v!#@I'yeQ5y!#Ae0v!#?g'zeQ5z!#Ae0!tB,{eQ5{!#Ae0!tB,|eQ5|!#Ae0!tB,}eQ5}!#Ae0v!#Ae'~eQ5~!#Ae0v!#Ae&60eQ60!#Ae0!t|+61eQ61!#Ae0v!#Ae&62eQ62eQ!#@}5!#Ns,63eQ63!#@}6v!#@X+64eQ64!#@}6!sK/5eQ65!#@}6!t=/6eQ66!#@}9v!#@}?v!#@}?v!#@}?v!#@}?v!#@}?v!#@}?v!#@}?v!#@}<!$7X<S67eQ67!#@}0vO1S68O2S69eQ69!#@}0!sC$:O2S6;eQ6;!#@}3!sF$<!#;B$6<Q6!#Ze$6=eQ6=!#@}+68Q6:!#@}&6>eQ6>!#@}3!sp$?!sp&?!#@}&6@eQ6@eQ!#?02!sT$AO1O2S6BeQ6B!#?03!sH$C!#>[$6C!#>[&6DeQ6D!#?03!sS$E!sS&E!sS+FeQ6F!#?03!sS$G!tx&G!#>[&6HeQ6H!#?03!sS$!$`}%6I!sS+JeQ6J!#?03!sS$K!sS&K!#?0&6LeQ6L!#?00!sP$MO2S6NeQ6N!#?0+6M!#?04!#>h'5pQ5qO2Q!#=L66OeQ6O!#=L/!w#'PeQ6P!#=L~!#=L~!#=L~!#=L~!#=L1a!#=L:h!#=L&h!#=L5h!#=LC6QeQ6Qei2d1bn0112d01020101pB212d!s:7!zs,!$cN+!$Z1+Q2K!$Z20QQ1kQ2KO1S6R!$X0+Q1oQ23!#jq%23O1S6S!%4g&!s^'6R!$TW+3Q1xQ!sI+23!$TT=1S6!$^m&6T!$wu'6!$^m,6U!$wu2O3S6V!}0&VfCO!$A`&!uW7!$en41!$en$S6W!uq66WO1S6X!uq2;!uq';O1S6Y!$i$0QQ6X!uq,;!uq$!sI'2;!uqA!$]E&6Z!#ju'6!$]E,6[!$i-2O3Q29O!$e4:!un1!$d{12!$d{$S6\!un7\O1S6]!un2D!un'DO1S6^!$h20QQ6]!un,D!un$!sI'2D!unA_!un'_!$h8'6`!un-`!$h82S6a!$d<,B!xZ,!s>$!$d<3!v#1!$d'13!$d'$S6b!v#7bO1S6c!v#2!#sU&2YO1S6d!$gK0QQ6c!v#,Y!v#$!sI'2Y!v#Ae!v#'e!$gQ'6f!v#-f!$gQ2!$bz8S6geQ6g!#wn$1!$x~$QQ1k!%4P$!$c/'6h!#s{27!|I$f7!|T%S6iQ14f8!yz$S6j!y}-!$c/,!$f}2!$yw&O3O2S6k!#vx+!$$F$6l!%4i%6m!w0/!$z`$!vT&6k!vT$!sP+nQ6k!vW?O1Q2C!#6_&fH!#u&5b!wP$!ts$5!ts&H!ts,oQ4iO2S6p!t`0H!t`/oQ1xQ!#y+$O2S6qQ6o!x9Ar!x9'r!x9'!x6-r!x6/!$bKB6!w[%6!$t2$S6s!wi$Q2!s3$!#t>':Q2:!uy$fG!u~26p!tY&!uk'!t]3!s>0!$bJ&!#Jz&2of!$L@&!s8'wffO!$^t-Q2{fgO!$^o-Q2}!#vG$!$\P,0!#vD$!$[|,1!#vA$!sn,32!#v>$!sn,33fl!#M%%!s8'6fm!#Lv%!s8'8!#v5$!t:-9!#v2$:!#H111ZfpO!#K=&!s@03<fqO!#K|&!s@1=!$^l&!s@4>!#v>,!#I_3?!#v>%!#u<9!sC>B!sC'!#u<8!sC>E!sC'!#u<8!sC>I!sC'!#u<8!t|/!s@/L!s@-O!#Kx1!#Ec&M!#xz%!s5&N!$]v&!#KR+!$\n+!s2%Q!$]%&!s\&z!#u~%Q!$],'!$\C/Q3P!$],,!s2$Q!$\>5zO!$\>0Q3Q!#u~%!#u#${O!$[O3Q3U!#v/%!$[r$|!sI7V!$]#$!tK$!s2$!$[#2Q3X!#v8%14!s2&!sI5Yp!$\[/!s5'Q!$[@-!#fP%!#v/%!wN%!s8$B!#t[6CO!$[64!#tX+C!v+&3^Q1hp+01D!#bq,b!#bt+D!#bt1!%Bi$6ufu!tf%eQ12fp!#6Q$!sF+O3O2!$9i/!s<$fp!sY%!#c4,!s>%!sq&!#c10!sA,!#{+$6!#[:/6!#Yv'6weQ6!#[:06!#Yv'6xeQ6!#[:06!#Yv'6yeQ6!#[:06!#Y<+zeQ6!#[:0!tB-{eQ6!#[:0!tB-|eQ6!#[:0!tB-}eQ6!#[:06!#[:'6~eQ6!#[:06!#[:'70eQ7!#[:0!t|,71eQ7!#[:06!#[:'72eQ72efB!}r01Z!sI$!#Yz&73eQ7!#[966!#Zl,74eQ7!#[96!sK05eQ7!#[96!t=06eQ7!#[996!#[9?!sD?B!sD+!#[98!sD?E!sD+!#[98!sD?I!sD+!#[986!#[9<6!#[9=77eQ7!#[906vO1S78O2S79eQ7!#[90!sC%:O2S7;eQ7!#[93!sF%!#[9%7<Q7!#K%$7=eQ7!#[9,78Q7!#[9'7>eQ7!#[93!sp%!#[9%7!#[9'7@eQ7@!#u86BQ6u!#u8$BQ6u!#u817A!#4~&fuQ7AO3S7BeQ7B!#u8:yp+01FO!#5T&HO1fyQ5ofqfrfu!#u+>Q!#8^,!u:&CO1O2S7DeQ7D!#\w2!sH%!#\J%7!#\J'7FeQ7F!#\w2!sS%G!sS&G!sS+HeQ7H!#\w2!sS%!#\J%7!#\J'7JeQ7J!#\w2!sS%!#\J%7K!sS+LeQ7L!#\w2!sS%M!sS&M!#\w&7NeQ7N!#\w/!sP%OO2S7PeQ7P!#\w+7O!#\w3p+01E!#8p8E!#8p1!%Nr$7QfvO!#8p+q!#8p+E!#HF'7R!#8s/!s_&SfqO!#8v2!sA$fvO2S7T!#8y4!sD+O1S7U!|K$!#^^/7VeQ7V!#^^/!xf'WeQ7W!#^^~!#^^~!#^^~!#^^}6sQ!#K}'!$H-$!%<o3!%PX&!#?//!s9%!#YA$O1!#L]&Q1hfG!#LX&m!#N3&m!#VG&!#N3,m!#VD-!#S=77XeQ7X!$H'&D!#Of%S7Y!#S-%!$J82!#Rd%!#Ot5O!$J3-fI!#QH8a!ui&6!ui&I!|$,ZQ2dO2S7[Q7Z!#6+2\!u[&7\!$J`4!s:+!#Ph>6iQ!#T{'2CQ2CO3S7]Q13fH!u#27[!#PI+!tl$f;O2S7^!}:1!sA,O1S7_!tH%!#@T'2o!#P=$vO3S7`!s;'w!#P@$zO3S7a!s;'{!#PC$|O3S7b!s;'}!#PF$~O3S7c!#4B&0!#PI$!sz$d!s;'1!#PL$!sz$e!s;'2!$Gd$!sz$f!s;'3!#PR$5O3S7g!s;'6fn!#BK'h!s;'8fo!tL+i!s;'9!$Gd$:O3S7!vg'!#B4&!#PV&!sX$k!sC03<!#PY,S7l!sC1=!%0E,S7m!sC1>!$Gt&!s}$n!#Al4!#M{%!#P|9!sC>B!sC'!#P|8!sC>E!sC'!#P|8!sC>I!sC'!#P|8!t|/!s@/L!s@-O!#Ac3o!#8+&M!#Pp$S7p!s8'N!#P]$S7q!#AF-!%-a&4!s2&!$Gt'O2S7r!sM$z!%-^%!$G}'!#AK%s!#AD-!$H&,!s2$!#AD'tQ!#?V,f{!#N0$S7u!#?K-!#Pn,Q!#Pn,S7v!#?D-!#Pq%!#Q<$}!sL-w!#?=-!#Pt,V!#Pt,S7x!#?6-p!#Pw/!s5'!sR+y!#?5-p!$H-/!s5'!#?;'z!sO'!#Q<&O2S7!$P]'!%,x&!#QQ4D!#=61|!sn']!#PT/2S7}!#QW+!#?e,7RQ1xQ!#>h'7TO2Q!#>7$S7~!#P5-7~!#3+&80eQ80!#P5/!sC%zO3S81eQ81!#P5/!sC%|O3S82eQ82!#P5/!sC%~O3S83eQ83!#P5/!tB-4eQ84!#P5/!tB-5eQ85!#P5/!tB-6eQ86!#P5/!sC$35O3S87eQ87!#P5/!sC%7O3S88eQ88!#P5/!t|-9eQ89!#P5/!s`%:O3S8:eQ8:!#P557~!{`'3S8;eQ8;!#P55!sK'!un$<eQ8<!#P55!sK0=eQ8=!#P55!t=0>eQ8>!#P58!sN&!#P59!sD?B!sD+!#P58!sD?E!sD+!#P58!sD?I!sD+!#P58!u&0!sA/L!sA/!#5P38?eQ8?!#P5/7~O1S8@O2S8AeQ8A!#P5/!sC%BO2S8CeQ8C!#P52!sF%!&&E%8DQ8@!t5%EeQ8E!#P5+8@Q8B!#5h&8FeQ8F!#P52!sp%!$&N%8G!#5o&8HeQ8H!#P56CQ7Q!#P5$CQ7Q!#A/18IO!#P5&vQ8IO3S8JeQ8J!#P5:zp+01GO!#48&IO1fz!#Km+!#@B$qfrfv!$FG?8KQ!#7l,!uI&LO1O2S8MeQ8M!#PD2!sH%N!#7U$8N!#7Q&8OeQ8O!#PD2!sS%P!sS&P!sS+QeQ8Q!#PD2!sS%R!vm&R!#7Y&8SeQ8S!#PD2!sS%T!sS&T!sS+UeQ8U!#PD2!sS%!#|3%8V!#8/&8WeQ8W!#PD/!sP%XO2S8YeQ8Y!#PD+8X!#PD7F!#PD/3!#Fr&r!#Ow+!#I`'S8ZQ1xQ!%=`'3cO2Q!%=/$!#9#08[eQ8[!#O7/!wY'\eQ8\!#O7~!#O7~!#O7~!#O7~!#Jn,1;Q6nO!#w676q!#N\&q!#ui5q!#uiBS8]eQ8]e!t=&!#Kw9ZQ7^O2Q!#KL,7`Q7aQ7bQ7cQ7dQ7eQ7fQ7gQ7hQ7iQ7jQ7kQ7lQ7mQ7nQ7oQ7pQ7qQ7rQ7sQ7tQ7uQ7vQ7wQ7xQ7yQ7zQ7{Q7|Q!#@%67R!#?r/8^!#?r-8^!#>V'_eQ8_!#?r/!sC%zO3S8`eQ8`!#?r/!sC%|O3S8aeQ8a!#?r/!sC%~O3S8beQ8b!#?r/!tB-ceQ8c!#?r/!tB-deQ8d!#?r/!tB-eeQ8e!#?r/!sC$!#?r$feQ8f!#?r/!sC%7O3S8geQ8g!#?r/!t|-heQ8h!#?r/!s`%:O3S8ieQ8i!#?r58^!#>[,jeQ8j!#?r5!sK'!un$keQ8k!#?r5!sK0leQ8l!#?r5!t=0meQ8m!#?r8!sN&!#?r9!sD?B!sD+!#?r8!sD?E!sD+!#?r8!sD?I!sD+!#?r8!u&0!sA/L!sA/O!#?r3neQ8n!#?r/8^O1S8oO2S8peQ8p!#?r/!sC%qO2S8reQ8r!#?r2!sF%s!#:7%sQ8o!t5%teQ8t!#?r,oQ8q!#?r'ueQ8u!#?r2!sp%!%BK%8v!#?r'weQ!s&$!#=}0!sT%!$pj$8yeQ8y!#=}2!sH%z!#=P%z!#=P'{eQ8{!#=}2!sS%|!sS&|!sS+}eQ8}!#=}2!sS%!&7Y%8~!#=P&90eQ90!#=}2!sS$91!sS%9!#O,'92eQ92!#=}2!sS%3!sS&3!#=}&94eQ94!#=}/!sP%5O2S96eQ96!#=}+95!#=}?8Z!#=M<97eQ97!#=M0!w%%98eQ98!#=M~!#=M~!#=M~!#=M~!#=M1k!#=M9!%&c&6o!#=M5o!#=MC99eQ99e!$E8hfC!$<S/6h!#nL&!&?E%f0Q!&?<$S9:!#g_%9:O1S9;f0!u0%!$7G,C!$7G,9:Q1xQ!sM+9:!#KC,1!$7D/101S9<!v2&9<!%}\&S9=!v5,9=!s=&!$<W$5O4O3S9>!}/&>fAO!$'[&!uZ7D!$?/4!#h[$!$?'/L!$?'&LO1S9?f1!uV-7Y!sI'xQ!sA+2L!uJA@!uJ'@!&El'9A!uJ-A!&Eb2O3Q1rO!$DlDfE!uG02\!tk$P!u6'PO1S9B!$Iw2!%{]&!$A?&P!uB$!sM'2P!uBAC!uB'C!$I{'9D!uB-D!$I{2S9!&Tm,22!w_,!s>$!$D@=fF!wt6F!wt4S!ud'SO1S9F!$Ij/4k!sI'xQ!sA+2S!uXAG!uX'G!$Ib'9H!uX-H!$Ib4!}U9IeQ9Iei2e1r!}F$e01021112101i2f5bytes!}R$fi2g2n0pB012gf0O1i2h1nn10212d!s_-81112!%Iu$d!s+$ei2i3!%IW&i!~@7LQ1S!vZ$OQ!&<,$!w#&f=Q15O4!&,g5<!&,g/>!$Hb+>!&KP$!&@-0>!#zC,f>O1O1S9J!#Vy'f<Q9JO2!s,$!#Vs19K!vy%LO1!w4$LO1Q9KO4S9MO4O2Q9L!&-L-=!#{`'f=!t@&NQ1O!si%NQ!&Sl19N!s{&!s-$OO4Q1g!s3$!z0$!&-|-1!&C#c?!uw/?!uw%O!uw,=Q9OO2!s,$!uw3P!u4%Q!tz&QO1Q9PO4S9R!}g/!&CI3!sE%!&0//!{+6S!{+'S!s}%!t9$T!{,-T!s>'!#4r$9P!&CLHS9U!#6k%U!#uy&4!z,69K!z,2>!z,;=!z,0?!z,,?!z,$9R!x|%Q!x|/>Q1bQ9L!xe&9M!xM$L!xMx@!xM/@!xM%V!xM,>Q9VO2!s,$!xM3!#D^%X!xM&XO1Q9WO4S9Y!xMAY!xMG!$W7&9Z!s}%!t9$!$W8,9[!s>'!xM&W!&R|I9!&dU<!xJ+P!xJ2?!xJ;>!xJ0@!xJ,@!xJ%Y!xJ%X!xJ/?!xJ$Q!xJ'R!xJ$Q!xJxA!xJ/A!xJ%\!xJ,?Q9\O2!s,$!xJ3]!w7%^!xJ&^O1Q9]O4S9_!xJA_!xJG`!xJ'`!s}%!t9$a!xJ-a!s>'!xJ&]!&SLG9b!#<v+9O!#<v,b!#<v6!x[+W!x[2@!x[;?!x[0A!x[,A!x[%_!x[%^!x[/@!x[$X!x['Y!x[$X!x[x!&f'&c!xO,@Q1cO!uH$c!xO3c!w<%!&f+%!s-$9cO4S9e!xOAe!xOGf!xO'f!s}%!t9$g!xO-g!s>'!xO&c!&ShJ!#?m4e!#>S68!#MP$O3O3S9!%0a%9h!#7v68!#M|$O3!~yA8!#NM$O3S9i!y|:i!y|78!#O/$!&pf$!u36f5f1f0O3!#M{-!%f,$!v-$!ut%12!s/&i2j1!#R5$j!#NH$!sQ=pB212ji2k2H!%\^$ki2l1!#Rl$!%[-$h!s+$!#Br$3o").
Qed.

Lemma read_buf_window_rel W C B bnd ms pm s1 s2 off n :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> 0 <= n ->
  let r1 := read_buf s1 (RB_window off) n in let r2 := read_buf s2 (RB_window off) n in
  snd r1 = snd r2 /\ ds_strm (fst r1) = ds_strm (fst r2)
  /\ REL (fun i => W i \/ off <= i < off + snd r1) C B bnd ms pm (fst r1) (fst r2).
Proof.
  intros R I1 Hn. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  unfold read_buf, cs_emit. cbv zeta. dsr. rel_fields R.
  set (len := if n <? cs_avail_in (ds_strm s1) then n else cs_avail_in (ds_strm s1)).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - cbn [fst snd]. split; [reflexivity|]. split; [rel_fields R; reflexivity|].
    eapply rel_weaken; [exact R| intros i [Hi|Hi]; [exact Hi|lia] | auto | lia].
  - cbn [fst snd]. dsr. set (bytes := arr_slice _ _ len).
    pose proof (iv_ain s1 I1) as AIN.
    assert (Hlen : 0 <= len <= n) by (unfold len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s1))); lia).
    split; [reflexivity|]. split; [reflexivity|].
    assert (BL : zlength bytes = len) by (unfold bytes; rewrite arr_slice_length; lia).
    set (st' := cset_total_in _ _). clearbody st'.
    apply rel_set_strm. eapply rel_set_window; [exact R|].
    eapply aeq_mono; [apply aeq_upd; exact (r_win _ _ _ _ _ _ _ _ R)|]. intros i [Hi|Hi]; [left; exact Hi|right; rewrite BL; exact Hi].
Qed.

Lemma shm_eq v : 0 <= v < 65536 -> shm 32768 v = (if 32768 <=? v then v - 32768 else 0).
Proof. intros Hv. unfold shm, NIL. destruct (Z.leb_spec 32768 v); rewrite wrap16_id by lia; reflexivity. Qed.

Lemma land_sub_wsize v : 32768 <= v < 65536 -> Z.land (v - 32768) 32767 = Z.land v 32767.
Proof.
  intros Hv. change 32767 with (Z.ones 15). rewrite !Z.land_ones by lia. change (2 ^ 15) with 32768.
  replace v with ((v - 32768) + 1 * 32768) at 2 by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma cv_shm C bnd v : cv C bnd v -> cv C (bnd - 32768) (shm 32768 v).
Proof.
  intros [A Bq]. rewrite shm_eq by exact A. destruct (Z.leb_spec 32768 v).
  - split; [lia|]. destruct Bq as [->|[B1 B2]]; [lia|]. right. split; [lia|]. rewrite land_sub_wsize by lia. exact B2.
  - split; [lia|]. left. reflexivity.
Qed.

Lemma slide_hash_get_head s i : INV s ->
  arr_get (ds_head (slide_hash s)) i = if (0 <=? i) && (i <? 32768) then shm 32768 (arr_get (ds_head s) i) else arr_get (ds_head s) i.
Proof. intros I. unfold slide_hash. dsr. rewrite (iv_wsize s I), (iv_hsize s I). apply slide_hash_loop_get; [reflexivity|rewrite (iv_hl s I); lia]. Qed.
Lemma slide_hash_get_prev s i : INV s ->
  arr_get (ds_prev (slide_hash s)) i = if (0 <=? i) && (i <? 32768) then shm 32768 (arr_get (ds_prev s) i) else arr_get (ds_prev s) i.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateTaintLz ()) [] "##2jp%1p'2g0000g0032S1!s-$Pf1O1g01`7S11Q!s:$XQg00^3S12Q!s%Lg00XoO1!s$AS13!t0%>BS14!s1$245S15!s1%5MS16g0270S17f0!te$7CS18f3O1f0f0O4f2O3g00?VS19!s[%7PS1:g027nS1;g005KS1<f2O2g00@6S1=f2Q13O!s7$28KS1>Q13Q!tA$Q!t$&2O3S1?O2Q1?n010!s#$20000O3i201zpB0120g029eQ17Q13O1S1@Q18f2O1Q13f1Q13g01b1S1A!td%;OQ1@O1O2Q!vs$Q!uo'4oS1BQ13f0O2!s}'1d3g01dSS1CO1g00cdQ!s0%1f;Q1!u}%fY!s0'ieg01g[S1D!s8'hFg01heS1EQ1Eg01iES1Fg01jI!tB$1md!tP%O2S1Gg01kWQ1GO4g01l>O7g020YQ!st&Q1F!vF$1;f0f2Q1AQ19g021mS1HO2Q14!s6%2Mf0f2O2Q1HO3dg0239!t1$<f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q!v0$!to$f0i247__arith!sD$4g015k!ws&2O1!tm$;of2f0O2O6O7g00dDS1If2O1g02=N!sA'!t|$0!xX+g02?0g02@Of2Q16Q17g00jnS1J!s}$1g018a!x?%!s8$Q!sy%O4O2S1K!sX%!s:'1Q18Q1K!sK+!sR-O1f1O3Q!z\$Q1:Q1;!v5%2Q1=!y>$O!vV$!zC1!s\&S1LO2Q1L!zC1S1MO3S1NeQ!s&$!uK3An!ta%!tE%MO3ei251I!ys$5i261i!s1$6i271s!s1$7o").
Qed.

Lemma INV_slide_hash s : INV s -> INV (slide_hash s).
Proof.
  intros I. pose proof (fun i => slide_hash_get_head s i I) as GH. pose proof (fun i => slide_hash_get_prev s i I) as GP.
  unfold slide_hash in *. dsr. rewrite (iv_wsize s I), (iv_hsize s I) in *.
  pose proof (slide_hash_loop_len (Z.to_nat 32768) (ds_head s) 32768 32768) as LH.
  pose proof (slide_hash_loop_len (Z.to_nat 32768) (ds_prev s) 32768 32768) as LP.
  set (H' := slide_hash_loop (Z.to_nat 32768) (ds_head s) 32768 32768) in *. clearbody H'.
  set (P' := slide_hash_loop (Z.to_nat 32768) (ds_prev s) 32768 32768) in *. clearbody P'.
  destruct I; constructor; dsr; try assumption; try (rewrite ?LH, ?LP; assumption).
Qed.

Lemma slide_hash_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> REL W C B (bnd - 32768) ms pm (slide_hash s1) (slide_hash s2).
Proof.
  intros R I1 I2. pose proof (fun i => slide_hash_get_head s1 i I1) as GH1. pose proof (fun i => slide_hash_get_prev s1 i I1) as GP1.
  unfold slide_hash in *. dsr. rel_fields R. rewrite (iv_wsize s1 I1), (iv_hsize s1 I1) in *.
  pose proof (r_chain _ _ _ _ _ _ _ _ R) as [CH CP].
  pose proof (aeq_slide _ _ _ 32768 32768 (r_head _ _ _ _ _ _ _ _ R) ltac:(rewrite (iv_hl s1 I1); reflexivity) ltac:(lia)) as AH.
  pose proof (aeq_slide _ _ _ 32768 32768 (r_prev _ _ _ _ _ _ _ _ R) ltac:(rewrite (iv_pl s1 I1); reflexivity) ltac:(lia)) as AP.

  set (H1' := slide_hash_loop (Z.to_nat 32768) (ds_head s1) 32768 32768) in *. clearbody H1'.
  set (H2' := slide_hash_loop (Z.to_nat 32768) (ds_head s2) 32768 32768) in *. clearbody H2'.
  set (P1' := slide_hash_loop (Z.to_nat 32768) (ds_prev s1) 32768 32768) in *. clearbody P1'.
  set (P2' := slide_hash_loop (Z.to_nat 32768) (ds_prev s2) 32768 32768) in *. clearbody P2'.
  assert (CHh : forall h, 0 <= h < 32768 -> cv C (bnd - 32768) (arr_get H1' h)).
  { intros h Hh. rewrite (GH1 h). replace ((0 <=? h) && (h <? 32768)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    apply cv_shm. apply CH. exact Hh. }
  assert (CPp : forall p, C p -> 0 <= p < 32768 /\ cv C (bnd - 32768) (arr_get P1' p)).
  { intros p Cp. destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite (GP1 p).
    replace ((0 <=? p) && (p <? 32768)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    apply cv_shm. exact CVp. }
  eapply rel_set_prev; [eapply rel_set_head; [exact R | exact AH | dsr; exact (r_prev _ _ _ _ _ _ _ _ R) | ] | exact AP | ].
  - split; dsr; [|exact CP]. intros h Hh. eapply cv_mono; [apply CHh; exact Hh|auto|lia].
  - split; dsr; [exact CHh|exact CPp].
Qed.

Lemma fill_window_insert_step f s str :
  fill_window_insert (S f) s str =
  if negb (ds_insert s =? 0) then
    let s' := set_insert (fst (insert_string s str)) (ds_insert (fst (insert_string s str)) - 1) in
    if ds_lookahead s' + ds_insert s' <? MIN_MATCH then s' else fill_window_insert f s' (str + 1)
  else s.
Proof. reflexivity. Qed.

Lemma INV_fill_window_insert : forall f s str, INV s -> INV (fill_window_insert f s str).
Proof.
  induction f as [|f IH]; intros s str I; [exact I|]. rewrite fill_window_insert_step.
  destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|NZ]; cbn [negb]; [exact I|].
  pose proof (INV_insert_string s str I) as I'. pose proof (iv_ins _ I') as II.
  assert (Ei : ds_insert (fst (insert_string s str)) = ds_insert s) by (unfold insert_string; dsr; reflexivity).
  set (s' := fst (insert_string s str)) in *. clearbody s'.
  pose proof (INV_set_insert s' (ds_insert s' - 1) ltac:(rewrite Ei in *; lia) I') as I''.
  cbv zeta. destruct (_ <? _); [exact I''|apply IH; exact I''].
Qed.

Lemma fill_window_insert_rel : forall f W C B bnd ms pm s1 s2 str K,
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> str + ds_insert s1 = K -> 0 <= str -> K - 1 <= bnd -> K <= ds_strstart s1 ->
  (forall i, 0 <= i < K + ds_lookahead s1 -> W i) -> MIN_MATCH <= ds_lookahead s1 + ds_insert s1 ->
  exists C', (forall p, C p -> C' p)
    /\ REL W C' B bnd ms pm (fill_window_insert f s1 str) (fill_window_insert f s2 str).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 str K R I1 I2 HK Hs Kb Kss HW HL.
  - exists C. split; [auto|]. exact R.
  - rewrite !fill_window_insert_step.
    rel_fields R. destruct (Z.eqb_spec (ds_insert s1) 0) as [Z0|NZ]; cbn [negb].
    + exists C. split; [auto|]. exact R.
    + pose proof (iv_ins s1 I1) as II. pose proof (iv_sl s1 I1) as SL. unfold MIN_MATCH in HL.
      destruct (insert_string_rel W C B bnd ms pm s1 s2 str R I1 I2 ltac:(lia) ltac:(lia) ltac:(apply HW; lia) ltac:(lia)) as (_ & R1 & _).
      pose proof (INV_insert_string s1 str I1) as I1'. pose proof (INV_insert_string s2 str I2) as I2'.
      set (s1' := fst (insert_string s1 str)) in *. set (s2' := fst (insert_string s2 str)) in *.
      assert (E1 : ds_insert s1' = ds_insert s1 /\ ds_lookahead s1' = ds_lookahead s1 /\ ds_strstart s1' = ds_strstart s1) by (subst s1'; unfold insert_string; dsr; repeat split; reflexivity).
      assert (E2 : ds_insert s2' = ds_insert s1 /\ ds_strstart s2' = ds_strstart s1) by (subst s2'; unfold insert_string; dsr; rel_fields R; repeat split; reflexivity).
      clearbody s1' s2'. destruct E1 as (Ei & El & Es). destruct E2 as (Ei2 & Es2).
      cbv zeta. dsr. rel_fields R1. rewrite Ei, El.
      pose proof (rel_set_insert _ _ _ _ _ _ s1' s2' (ds_insert s1 - 1) R1) as R2.
      pose proof (INV_set_insert s1' (ds_insert s1 - 1) ltac:(lia) I1') as I1''.
      pose proof (INV_set_insert s2' (ds_insert s1 - 1) ltac:(lia) I2') as I2''.
      destruct (Z.ltb_spec (ds_lookahead s1 + (ds_insert s1 - 1)) MIN_MATCH).
      * exists (fun p => C p \/ p = Z.land str 32767). split; [auto|]. exact R2.
      * destruct (IH W _ B bnd ms pm _ _ (str + 1) K R2 I1'' I2'') as (C' & HC' & R3); try (dsr; rewrite ?Ei, ?El, ?Es; unfold MIN_MATCH in *; lia).
        { intros i Hi. apply HW. dsr. rewrite El in Hi. lia. }
        exists C'. split; [intros p Cp; apply HC'; left; exact Cp|]. exact R3.
Qed.

Lemma INV_fill_window_high s : INV s -> INV (fill_window_high s).
Proof.
  intros I. pose proof (iv_hw s I) as Hhw. pose proof (iv_sl s I) as Hsl. pose proof (iv_ss s I). pose proof (iv_look s I).
  unfold fill_window_high. rewrite (iv_wsz s I). cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) 65536) as [L1|L1]; [|exact I].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [L2|L2].
  - set (init := if WIN_INIT <? 65536 - (ds_strstart s + ds_lookahead s) then WIN_INIT else 65536 - (ds_strstart s + ds_lookahead s)).
    assert (Hi : 0 <= init <= 65536 - (ds_strstart s + ds_lookahead s)) by (unfold init, WIN_INIT, MAX_MATCH; destruct (Z.ltb_spec 258 (65536 - (ds_strstart s + ds_lookahead s))); lia).
    rewrite (wrap32_id init) by lia.
    pose proof (arr_len_fill (ds_window s) (ds_strstart s + ds_lookahead s) init 0) as L. rewrite (iv_wl s I) in L.
    set (a1 := arr_fill (ds_window s) _ init 0) in *. clearbody a1.
    apply INV_set_high_water; [dsr; lia|]. destruct I; constructor; dsr; assumption.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + WIN_INIT)) as [L3|L3]; [|exact I].
    set (init := if 65536 - ds_high_water s <? ds_strstart s + ds_lookahead s + WIN_INIT - ds_high_water s then 65536 - ds_high_water s else ds_strstart s + ds_lookahead s + WIN_INIT - ds_high_water s).
    assert (Hi : 0 <= init <= 65536 - ds_high_water s) by (unfold init, WIN_INIT, MAX_MATCH in *; destruct (Z.ltb_spec (65536 - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
    rewrite (wrap32_id init) by lia.
    pose proof (arr_len_fill (ds_window s) (ds_high_water s) init 0) as L. rewrite (iv_wl s I) in L.
    set (a1 := arr_fill (ds_window s) _ init 0) in *. clearbody a1.
    apply INV_set_high_water; [dsr; lia|]. destruct I; constructor; dsr; assumption.
Qed.

Lemma fill_window_high_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) ->
  exists W', (forall i, i < WHI (fill_window_high s1) -> W' i)
    /\ REL W' C B bnd ms pm (fill_window_high s1) (fill_window_high s2).
Proof.
  intros R I1 I2 HW.
  pose proof (iv_hw s1 I1) as Hhw. pose proof (iv_sl s1 I1) as Hsl. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1).
  unfold fill_window_high. rel_fields R. rewrite (iv_wsz s1 I1). cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s1) 65536) as [L1|L1].
  2:{ exists W. split; [exact HW|exact R]. }
  destruct (Z.ltb_spec (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) as [L2|L2].
  - set (init := if WIN_INIT <? 65536 - (ds_strstart s1 + ds_lookahead s1) then WIN_INIT else 65536 - (ds_strstart s1 + ds_lookahead s1)).
    assert (Hi : 0 <= init <= 65536 - (ds_strstart s1 + ds_lookahead s1)) by (unfold init, WIN_INIT, MAX_MATCH; destruct (Z.ltb_spec 258 (65536 - (ds_strstart s1 + ds_lookahead s1))); lia).
    rewrite (wrap32_id init) by lia.
    exists (fun i => W i \/ ds_strstart s1 + ds_lookahead s1 <= i < ds_strstart s1 + ds_lookahead s1 + init). split.
    + intros i Hiw. unfold WHI in *. dsr. destruct (Z_lt_le_dec i (ds_strstart s1 + ds_lookahead s1)); [left; apply HW; lia|right; lia].
    + apply rel_set_high_water.
      pose proof (aeq_fill W _ _ (ds_strstart s1 + ds_lookahead s1) init 0 (r_win _ _ _ _ _ _ _ _ R)) as AW.
      set (a1 := arr_fill (ds_window s1) _ init 0) in *. clearbody a1. set (a2 := arr_fill (ds_window s2) _ init 0) in *. clearbody a2.
      eapply rel_set_window; [exact R|exact AW].
  - destruct (Z.ltb_spec (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + WIN_INIT)) as [L3|L3].
    2:{ exists W. split; [exact HW|exact R]. }
    set (init := if 65536 - ds_high_water s1 <? ds_strstart s1 + ds_lookahead s1 + WIN_INIT - ds_high_water s1 then 65536 - ds_high_water s1 else ds_strstart s1 + ds_lookahead s1 + WIN_INIT - ds_high_water s1).
    assert (Hi : 0 <= init <= 65536 - ds_high_water s1) by (unfold init, WIN_INIT, MAX_MATCH in *; destruct (Z.ltb_spec (65536 - ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + 258 - ds_high_water s1)); lia).
    rewrite (wrap32_id init) by lia.
    exists (fun i => W i \/ ds_high_water s1 <= i < ds_high_water s1 + init). dsr. rel_fields R. split.
    + intros i Hiw. unfold WHI in *. dsr. destruct (Z_lt_le_dec i (ds_high_water s1)); [left; apply HW; lia|right; lia].
    + apply rel_set_high_water.
      pose proof (aeq_fill W _ _ (ds_high_water s1) init 0 (r_win _ _ _ _ _ _ _ _ R)) as AW.
      set (a1 := arr_fill (ds_window s1) _ init 0) in *. clearbody a1. set (a2 := arr_fill (ds_window s2) _ init 0) in *. clearbody a2.
      eapply rel_set_window; [exact R|exact AW].
Qed.

Definition fws (s : deflate_state) (wsize : Z) : deflate_state * Z :=
  let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
  if Z.leb (wsize + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s) then
    let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) wsize (wrap32 (wsize - more))) in
    let s := set_match_start s (wrap32 (ds_match_start s - wsize)) in
    let s := set_strstart s (ds_strstart s - wsize) in
    let s := set_block_start s (ds_block_start s - wsize) in
    let s := if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s in
    let s := slide_hash s in
    (s, wrap32 (more + wsize))
  else (s, more).

Definition fwr (s : deflate_state) (more : Z) : deflate_state * bool :=
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else
    let '(s, n) := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
    let s := set_lookahead s (ds_lookahead s + n) in
    let s :=
      if Z.leb MIN_MATCH (ds_lookahead s + ds_insert s) then
        let str := ds_strstart s - ds_insert s in
        let s := set_ins_h s (arr_get (ds_window s) str) in
        let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
        fill_window_insert (Z.to_nat (ds_insert s)) s str
      else s in
    (s, false).

Lemma fill_window_body_eq s w : fill_window_body s w = (let '(s1, more) := fws s w in fwr s1 more).
Proof. unfold fill_window_body, fws, fwr. destruct (Z.leb _ _); reflexivity. Qed.

Definition fws_s4 (s : deflate_state) (A : arr) (m : Z) : deflate_state :=
  set_block_start (set_strstart (set_match_start (set_window s A) m) (ds_strstart s - 32768)) (ds_block_start s - 32768).
Definition fws_pre (s : deflate_state) (A : arr) (m : Z) : deflate_state :=
  if ds_strstart s - 32768 <? ds_insert s then set_insert (fws_s4 s A m) (ds_strstart s - 32768) else fws_s4 s A m.

Lemma fws_pre_facts s A m : INV s -> arr_len A = 65536 -> 32768 <= ds_strstart s ->
  let s5 := fws_pre s A m in
  INV s5 /\ ds_strstart s5 = ds_strstart s - 32768 /\ ds_lookahead s5 = ds_lookahead s /\ ds_high_water s5 = ds_high_water s
  /\ ds_level s5 = ds_level s /\ ds_strm s5 = ds_strm s /\ ds_block_start s5 = ds_block_start s - 32768
  /\ ds_window s5 = A /\ ds_match_start s5 = m /\ ds_prev s5 = ds_prev s /\ ds_head s5 = ds_head s.
Proof.
  intros I LA SS. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I). pose proof (iv_ins s I).
  unfold fws_pre, fws_s4. dsr. destruct (Z.ltb_spec (ds_strstart s - 32768) (ds_insert s)); dsr;
      (split; [destruct I; constructor; dsr; first [assumption | lia] | repeat split; reflexivity]).
Qed.

Lemma fws_eq s : INV s -> fws s 32768 =
  if 65274 <=? ds_strstart s then
    (slide_hash (fws_pre s (arr_blit (ds_window s) 0 (ds_window s) 32768 (ds_strstart s + ds_lookahead s - 32768)) (wrap32 (ds_match_start s - 32768))),
     98304 - (ds_strstart s + ds_lookahead s))
  else (s, 65536 - (ds_strstart s + ds_lookahead s)).
Proof.
  intros I. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I).
  unfold fws. rewrite (iv_wsz s I), (iv_wsize s I). unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH.
  rewrite (wrap32_id (65536 - ds_lookahead s - ds_strstart s)) by lia.
  change (32768 + (32768 - (258 + 3 + 1))) with 65274.
  destruct (Z.leb_spec 65274 (ds_strstart s)) as [SL|SL]; [|f_equal; lia].
  rewrite (wrap32_id (32768 - _)) by lia. rewrite (wrap32_id (_ + 32768)) by lia.
  unfold fws_pre, fws_s4. dsr.
  replace (32768 - (65536 - ds_lookahead s - ds_strstart s)) with (ds_strstart s + ds_lookahead s - 32768) by lia.
  f_equal. lia.
Qed.

Lemma fws_facts s : INV s ->
  let s' := fst (fws s 32768) in let more := snd (fws s 32768) in
  INV s' /\ more = 65536 - (ds_strstart s' + ds_lookahead s') /\ ds_lookahead s' = ds_lookahead s
  /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s /\ ds_strm s' = ds_strm s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ (ds_strstart s' = ds_strstart s \/ (ds_strstart s' = ds_strstart s - 32768 /\ 65274 <= ds_strstart s)).
Proof.
  intros I. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I).
  rewrite (fws_eq s I). destruct (Z.leb_spec 65274 (ds_strstart s)) as [SL|SL]; cbv zeta; cbn [fst snd].
  2:{ split; [exact I|]. repeat split; try reflexivity; try lia. }
  set (A := arr_blit _ 0 _ 32768 _). assert (LA : arr_len A = 65536) by (unfold A; rewrite arr_len_blit; apply (iv_wl s I)). clearbody A.
  set (m := wrap32 _). clearbody m.
  destruct (fws_pre_facts s A m I LA ltac:(lia)) as (I5 & E1 & E2 & E3 & E4 & E5 & E6 & _).
  set (s5 := fws_pre s A m) in *. clearbody s5.
  split; [apply INV_slide_hash; exact I5|].
  unfold slide_hash. dsr. rewrite E1, E2, E3, E4, E5, E6. repeat split; try reflexivity; try lia.
Qed.

Lemma fws_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) ->
  snd (fws s1 32768) = snd (fws s2 32768)
  /\ REL W C B (bnd - (ds_strstart s1 - ds_strstart (fst (fws s1 32768)))) ms pm (fst (fws s1 32768)) (fst (fws s2 32768))
  /\ WHI (fst (fws s1 32768)) <= WHI s1.
Proof.
  intros R I1 I2 HW. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_hw s1 I1).
  rewrite (fws_eq s1 I1), (fws_eq s2 I2). rel_fields R.
  destruct (Z.leb_spec 65274 (ds_strstart s1)) as [SL|SL]; cbn [fst snd].
  2:{ split; [reflexivity|]. split; [|lia]. replace (bnd - (ds_strstart s1 - ds_strstart s1)) with bnd by lia. exact R. }
  split; [reflexivity|].
  pose proof (aeq_blit_self W (ds_window s1) (ds_window s2) 0 32768 (ds_strstart s1 + ds_lookahead s1 - 32768) (r_win _ _ _ _ _ _ _ _ R)
                ltac:(lia) ltac:(lia) ltac:(rewrite (iv_wl s1 I1); lia)) as AW.
  specialize (AW ltac:(intros k Hk; apply HW; unfold WHI; lia)).
  set (A1 := arr_blit (ds_window s1) 0 _ 32768 _) in *. assert (LA1 : arr_len A1 = 65536) by (unfold A1; rewrite arr_len_blit; apply (iv_wl s1 I1)). clearbody A1.
  set (A2 := arr_blit (ds_window s2) 0 _ 32768 _) in *. assert (LA2 : arr_len A2 = 65536) by (unfold A2; rewrite arr_len_blit; apply (iv_wl s2 I2)). clearbody A2.
  assert (R5 : REL W C B bnd ms pm (fws_pre s1 A1 (wrap32 (ds_match_start s1 - 32768))) (fws_pre s2 A2 (wrap32 (ds_match_start s2 - 32768)))).
  { unfold fws_pre, fws_s4. rel_fields R. destruct (Z.ltb_spec (ds_strstart s1 - 32768) (ds_insert s1)).
    all: try apply rel_set_insert; apply rel_set_block_start; apply rel_set_strstart.
    all: apply rel_set_match_start; [|intros Hms; rewrite (r_ms _ _ _ _ _ _ _ _ R Hms); reflexivity].
    all: eapply rel_set_window; [exact R|]; eapply aeq_mono; [exact AW|]; intros i Wi; left; exact Wi. }
  destruct (fws_pre_facts s1 A1 (wrap32 (ds_match_start s1 - 32768)) I1 LA1 ltac:(lia)) as (I51 & E1 & E2 & E3 & _).
  destruct (fws_pre_facts s2 A2 (wrap32 (ds_match_start s2 - 32768)) I2 LA2 ltac:(rel_fields R; lia)) as (I52 & _).
  set (s51 := fws_pre s1 A1 _) in *. clearbody s51. set (s52 := fws_pre s2 A2 _) in *. clearbody s52.
  pose proof (slide_hash_rel _ _ _ _ _ _ _ _ R5 I51 I52) as R6.
  assert (Ess : ds_strstart (slide_hash s51) = ds_strstart s1 - 32768) by (unfold slide_hash; dsr; exact E1).
  rewrite Ess. replace (bnd - (ds_strstart s1 - (ds_strstart s1 - 32768))) with (bnd - 32768) by lia.
  split; [exact R6|]. unfold WHI, slide_hash. dsr. rewrite E1, E2, E3. lia.
Qed.

Definition lzk (s : deflate_state) : Z * Z * Z * Z * Z * cstrm :=
  (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s, ds_strm s).

Lemma fill_window_insert_lzk : forall f s str, lzk (fill_window_insert f s str) = lzk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. rewrite fill_window_insert_step.
  destruct (negb _); [|reflexivity]. cbv zeta. destruct (_ <? _); [|rewrite IH]; unfold insert_string; reflexivity.
Qed.

Lemma fwr_facts s more : INV s -> more = 65536 - (ds_strstart s + ds_lookahead s) ->
  let s' := fst (fwr s more) in
  INV s' /\ ds_strstart s' = ds_strstart s /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' = ds_block_start s
  /\ ds_lookahead s <= ds_lookahead s' /\ ds_strstart s' + ds_lookahead s' <= 65536
  /\ 0 <= cs_avail_in (ds_strm s') /\ ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ (snd (fwr s more) = true <-> cs_avail_in (ds_strm s) = 0).
Proof.
  intros I Hm. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I). pose proof (iv_ain s I) as AIN.
  unfold fwr. destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; cbv zeta; cbn [fst snd].
  { split; [exact I|]. repeat split; try reflexivity; try lia. }
  pose proof (read_buf_len s (RB_window (ds_strstart s + ds_lookahead s)) more ltac:(lia) AIN) as (L1 & L2 & L3).
  pose proof (INV_read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more I ltac:(lia)) as I'.
  assert (Er : lzk (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more)) =
              (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s, ds_strm (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more)))).
  { unfold read_buf, lzk. destruct (_ =? 0); [reflexivity|]. dsr. reflexivity. }
  destruct (read_buf s _ more) as [s' n]. cbn [fst snd] in *.
  unfold lzk in Er.
  pose proof (f_equal (fun p => snd (fst p)) Er) as Ebs. pose proof (f_equal (fun p => snd (fst (fst p))) Er) as Elv.
  pose proof (f_equal (fun p => snd (fst (fst (fst p)))) Er) as Ehw. pose proof (f_equal (fun p => snd (fst (fst (fst (fst p))))) Er) as Elk.
  pose proof (f_equal (fun p => fst (fst (fst (fst (fst p))))) Er) as Ess. cbn [fst snd] in Ebs, Elv, Ehw, Elk, Ess. clear Er.
  pose proof (INV_set_lookahead s' (ds_lookahead s' + n) ltac:(lia) ltac:(lia) I') as I''.
  match goal with |- INV ?x /\ _ => set (s'' := x) end.
  assert (F : INV s'' /\ lzk s'' = lzk (set_lookahead s' (ds_lookahead s' + n))).
  { subst s''. match goal with |- context [if ?c then _ else _] => destruct c end; [|split; [exact I''|reflexivity]].
    rewrite fill_window_insert_lzk. split; [|reflexivity].
    apply INV_fill_window_insert. apply INV_set_ins_h, INV_set_ins_h. exact I''. }
  clearbody s''. destruct F as [F1 F2]. unfold lzk in F2.
  pose proof (f_equal (fun p => snd p) F2) as Est'. pose proof (f_equal (fun p => snd (fst p)) F2) as Ebs'.
  pose proof (f_equal (fun p => snd (fst (fst p))) F2) as Elv'. pose proof (f_equal (fun p => snd (fst (fst (fst p)))) F2) as Ehw'.
  pose proof (f_equal (fun p => snd (fst (fst (fst (fst p))))) F2) as Elk'. pose proof (f_equal (fun p => fst (fst (fst (fst (fst p))))) F2) as Ess'.
  cbn [fst snd] in Est', Ebs', Elv', Ehw', Elk', Ess'. clear F2.
  split; [exact F1|]. dsr. rewrite Est', Ebs', Elv', Ehw', Elk', Ess', Ebs, Elv, Ehw, Ess, Elk, L3.
  repeat split; try reflexivity; try lia.
Qed.

Lemma rel_bnd_up W C B bnd bnd' ms pm s1 s2 : REL W C B bnd ms pm s1 s2 -> bnd <= bnd' -> REL W C B bnd' ms pm s1 s2.
Proof.
  intros R Hb. eapply rel_rebnd; [exact R|]. destruct (r_chain _ _ _ _ _ _ _ _ R) as [CH CP]. split.
  - intros h Hh. eapply cv_mono; [apply CH; exact Hh|auto|exact Hb].
  - intros p Cp. destruct (CP p Cp) as [A X]. split; [exact A|]. eapply cv_mono; [exact X|auto|exact Hb].
Qed.

Definition lz5 (s : deflate_state) : Z * Z * Z * Z * Z :=
  (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s).
Lemma lz5_eqt s' a b c d e : lz5 s' = (a, b, c, d, e) ->
  ds_strstart s' = a /\ ds_lookahead s' = b /\ ds_high_water s' = c /\ ds_level s' = d /\ ds_block_start s' = e.
Proof.
  intros E. unfold lz5 in E.
  pose proof (f_equal (fun p => snd p) E). pose proof (f_equal (fun p => snd (fst p)) E).
  pose proof (f_equal (fun p => snd (fst (fst p))) E). pose proof (f_equal (fun p => snd (fst (fst (fst p)))) E).
  pose proof (f_equal (fun p => fst (fst (fst (fst p)))) E). cbn [fst snd] in *. repeat split; assumption.
Qed.
Lemma lz5_eq s s' : lz5 s' = lz5 s ->
  ds_strstart s' = ds_strstart s /\ ds_lookahead s' = ds_lookahead s /\ ds_high_water s' = ds_high_water s
  /\ ds_level s' = ds_level s /\ ds_block_start s' = ds_block_start s.
Proof.
  intros E. unfold lz5 in E.
  pose proof (f_equal (fun p => snd p) E). pose proof (f_equal (fun p => snd (fst p)) E).
  pose proof (f_equal (fun p => snd (fst (fst p))) E). pose proof (f_equal (fun p => snd (fst (fst (fst p)))) E).
  pose proof (f_equal (fun p => fst (fst (fst (fst p)))) E). cbn [fst snd] in *. repeat split; assumption.
Qed.
Lemma read_buf_lz5 s dst k : lz5 (fst (read_buf s dst k)) = lz5 s.
Proof. unfold read_buf, lz5. destruct (_ =? 0); [reflexivity|]. destruct dst; dsr; reflexivity. Qed.
Lemma read_buf_insert s dst k : ds_insert (fst (read_buf s dst k)) = ds_insert s.
Proof. unfold read_buf. destruct (_ =? 0); [reflexivity|]. destruct dst; dsr; reflexivity. Qed.

Lemma fill_window_insert_lz5 f s str : lz5 (fill_window_insert f s str) = lz5 s.
Proof.
  revert s str. induction f as [|f IH]; intros s str; [reflexivity|]. rewrite fill_window_insert_step.
  destruct (negb _); [|reflexivity]. cbv zeta. destruct (_ <? _); [|rewrite IH]; unfold insert_string; reflexivity.
Qed.

Lemma fwr_rel W C B bnd ms pm s1 s2 more :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) ->
  more = 65536 - (ds_strstart s1 + ds_lookahead s1) -> bnd <= ds_strstart s1 ->
  snd (fwr s1 more) = snd (fwr s2 more)
  /\ exists W' C', (forall p, C p -> C' p) /\ (forall i, i < WHI (fst (fwr s1 more)) -> W' i)
     /\ REL W' C' B (Z.max bnd (ds_strstart s1 - 1)) ms pm (fst (fwr s1 more)) (fst (fwr s2 more)).
Proof.
  intros R I1 I2 HW Hm Hb. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_ins s1 I1).
  pose proof (rel_bnd_up _ _ _ bnd (Z.max bnd (ds_strstart s1 - 1)) _ _ _ _ R ltac:(lia)) as R0.
  unfold fwr. rel_fields R.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0]; cbv zeta; cbn [fst snd].
  { split; [reflexivity|]. exists W, C. split; [auto|]. split; [exact HW|exact R0]. }
  destruct (read_buf_window_rel _ _ _ _ _ _ _ _ (ds_strstart s1 + ds_lookahead s1) more R0 I1 ltac:(lia)) as (En & Est & R1).
  pose proof (INV_read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more I1 ltac:(lia)) as I1'.
  pose proof (INV_read_buf s2 (RB_window (ds_strstart s1 + ds_lookahead s1)) more I2 ltac:(lia)) as I2'.
  pose proof (read_buf_len s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more ltac:(lia) (iv_ain s1 I1)) as (L1 & L2 & L3).
  pose proof (lz5_eq _ _ (read_buf_lz5 s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more)) as (Ess & Elk & Ehw & Elv & Ebs).
  pose proof (read_buf_insert s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as Eins.
  destruct (read_buf s1 _ more) as [s1' n]. destruct (read_buf s2 _ more) as [s2' n2]. cbn [fst snd] in *. subst n2.
  split; [reflexivity|].
  set (W' := fun i => W i \/ ds_strstart s1 + ds_lookahead s1 <= i < ds_strstart s1 + ds_lookahead s1 + n) in R1.
  assert (HW' : forall i, i < Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + n) -> W' i).
  { intros i Hi. subst W'. cbv beta. destruct (Z_lt_le_dec i (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1))); [left; apply HW; unfold WHI; lia|right; lia]. }
  pose proof (rel_set_lookahead _ _ _ _ _ _ _ _ (ds_lookahead s1' + n) R1) as R2.
  pose proof (INV_set_lookahead s1' (ds_lookahead s1' + n) ltac:(lia) ltac:(lia) I1') as I1''.
  pose proof (INV_set_lookahead s2' (ds_lookahead s1' + n) ltac:(lia) ltac:(rel_fields R1; lia) I2') as I2''.
  dsr. rel_fields R1. rewrite Elk, Ess, Eins in *.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s1 + n + ds_insert s1)) as [G|G].
  2:{ exists W', C. split; [auto|]. split; [unfold WHI; dsr; rewrite ?Ehw, ?Ess, ?Elk; intros i Hi; apply HW'; lia|exact R2]. }
  unfold MIN_MATCH in G.
  assert (EW0 : arr_get (ds_window s2') (ds_strstart s1 - ds_insert s1) = arr_get (ds_window s1') (ds_strstart s1 - ds_insert s1)).
  { symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R1)); [rewrite (iv_wl _ I1'); lia|]. apply HW'. lia. }
  assert (EW1 : arr_get (ds_window s2') (ds_strstart s1 - ds_insert s1 + 1) = arr_get (ds_window s1') (ds_strstart s1 - ds_insert s1 + 1)).
  { symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R1)); [rewrite (iv_wl _ I1'); lia|]. apply HW'. lia. }
  rewrite EW0, EW1.
  match goal with |- context [fill_window_insert _ (set_ins_h (set_ins_h ?a ?x) _) _] =>
    pose proof (rel_set_ins_h _ _ _ _ _ _ _ _ x R2) as R3;
    pose proof (INV_set_ins_h _ x I1'') as I13; pose proof (INV_set_ins_h _ x I2'') as I23 end.
  rewrite (update_hash_rel _ _ _ _ _ _ _ _ _ _ R3).
  match goal with |- context [fill_window_insert _ (set_ins_h (set_ins_h (set_lookahead s1' ?l) ?x) ?y) _] =>
    pose proof (rel_set_ins_h _ _ _ _ _ _ _ _ y R3) as R4;
    pose proof (INV_set_ins_h _ y I13) as I14; pose proof (INV_set_ins_h _ y I23) as I24 end.
  match goal with |- context [fill_window_insert ?f ?a (ds_strstart s1 - ds_insert s1)] =>
    destruct (fill_window_insert_rel f W' C B (Z.max bnd (ds_strstart s1 - 1)) ms pm _ _ (ds_strstart s1 - ds_insert s1) (ds_strstart s1) R4 I14 I24)
      as (C' & HC' & R5); try (dsr; unfold MIN_MATCH in *; lia);
    [dsr; intros i Hi; apply HW'; lia|];
    pose proof (lz5_eq _ _ (fill_window_insert_lz5 f a (ds_strstart s1 - ds_insert s1))) as (Fss & Flk & Fhw & Flv & Fbs)
  end.
  exists W', C'. split; [exact HC'|]. split; [|exact R5].
  unfold WHI. rewrite Fss, Flk, Fhw. dsr. rewrite ?Ehw. intros i Hi; apply HW'; lia.
Qed.

Lemma fill_window_body_facts s : INV s ->
  let s' := fst (fill_window_body s 32768) in
  INV s' /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ ds_strstart s' + ds_lookahead s' <= 65536.
Proof.
  intros I. rewrite fill_window_body_eq.
  pose proof (fws_facts s I) as (I1 & Em & Elk & Ehw & Elv & Est & Ebs & Ess).
  destruct (fws s 32768) as [s1 more]. cbn [fst snd] in *.
  pose proof (fwr_facts s1 more I1 Em) as (I2 & Ess2 & Ehw2 & Elv2 & Ebs2 & _ & SL & _).
  cbv zeta. set (s2 := fst (fwr s1 more)) in *. clearbody s2.
  split; [exact I2|]. rewrite Ehw2, Elv2, Ebs2, Ess2, Ehw, Elv. repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_body_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  snd (fill_window_body s1 32768) = snd (fill_window_body s2 32768)
  /\ exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fst (fill_window_body s1 32768)) -> W' i)
     /\ bnd' <= ds_strstart (fst (fill_window_body s1 32768))
     /\ REL W' C' B bnd' ms pm (fst (fill_window_body s1 32768)) (fst (fill_window_body s2 32768)).
Proof.
  intros R I1 I2 HW Hb. rewrite !fill_window_body_eq.
  pose proof (fws_facts s1 I1) as (I1' & Em & Elk & Ehw & Elv & Est & Ebs & Ess).
  pose proof (fws_facts s2 I2) as (I2' & _).
  pose proof (fws_rel _ _ _ _ _ _ _ _ R I1 I2 HW) as (Emore & R1 & WH1).
  destruct (fws s1 32768) as [s1' more]. destruct (fws s2 32768) as [s2' more2]. cbn [fst snd] in *. subst more2.
  assert (HW1 : forall i, i < WHI s1' -> W i) by (intros i Hi; apply HW; lia).
  assert (Hb1 : bnd - (ds_strstart s1 - ds_strstart s1') <= ds_strstart s1') by lia.
  pose proof (fwr_rel _ _ _ _ _ _ _ _ more R1 I1' I2' HW1 Em Hb1) as (Ebrk & W' & C' & HC' & HW' & R2).
  pose proof (fwr_facts s1' more I1' Em) as (_ & Ess2 & _).
  cbv zeta. split; [exact Ebrk|]. exists W', C', (Z.max (bnd - (ds_strstart s1 - ds_strstart s1')) (ds_strstart s1' - 1)).
  split; [exact HC'|]. split; [exact HW'|]. split; [rewrite Ess2; lia|exact R2].
Qed.

Lemma fill_window_loop_facts f : forall s, INV s ->
  let s' := fill_window_loop f s 32768 in
  INV s' /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s.
Proof.
  induction f as [|f IH]; intros s I; cbn [fill_window_loop].
  - split; [exact I|]. repeat split; reflexivity.
  - pose proof (fill_window_body_facts s I) as (I1 & Ehw & Elv & Ebs & _).
    destruct (fill_window_body s 32768) as [s1 brk]. cbn [fst] in *.
    destruct brk; [split; [exact I1|repeat split; assumption]|].
    destruct (_ && _); [|split; [exact I1|repeat split; assumption]].
    destruct (IH s1 I1) as (I2 & Ehw2 & Elv2 & Ebs2). cbv zeta. rewrite Ehw2, Elv2, Ebs2. split; [exact I2|repeat split; assumption].
Qed.

Lemma fill_window_loop_rel f : forall W C B bnd ms pm s1 s2,
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fill_window_loop f s1 32768) -> W' i)
     /\ bnd' <= ds_strstart (fill_window_loop f s1 32768)
     /\ REL W' C' B bnd' ms pm (fill_window_loop f s1 32768) (fill_window_loop f s2 32768).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 R I1 I2 HW Hb; cbn [fill_window_loop].
  - exists W, C, bnd. split; [auto|]. split; [exact HW|]. split; [exact Hb|exact R].
  - pose proof (fill_window_body_rel _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (Ebrk & W' & C' & bnd' & HC' & HW' & Hb' & R1).
    pose proof (fill_window_body_facts s1 I1) as (I1' & _). pose proof (fill_window_body_facts s2 I2) as (I2' & _).
    destruct (fill_window_body s1 32768) as [s1' brk]. destruct (fill_window_body s2 32768) as [s2' brk2]. cbn [fst snd] in *. subst brk2.
    destruct brk; [exists W', C', bnd'; split; [exact HC'|]; split; [exact HW'|]; split; [exact Hb'|exact R1]|].
    rel_fields R1. destruct (_ && _); [|exists W', C', bnd'; split; [exact HC'|]; split; [exact HW'|]; split; [exact Hb'|exact R1]].
    destruct (IH _ _ _ _ _ _ _ _ R1 I1' I2' HW' Hb') as (W'' & C'' & bnd'' & HC'' & HW'' & Hb'' & R2).
    exists W'', C'', bnd''. split; [intros p Cp; apply HC'', HC', Cp|]. split; [exact HW''|]. split; [exact Hb''|exact R2].
Qed.

Lemma fill_window_high_facts s : INV s ->
  let s' := fill_window_high s in
  INV s' /\ lz5 s' = (ds_strstart s, ds_lookahead s, ds_high_water s', ds_level s, ds_block_start s)
  /\ ds_high_water s <= ds_high_water s' /\ Z.min (ds_strstart s + ds_lookahead s + 258) 65536 <= ds_high_water s'.
Proof.
  intros I. split; [apply INV_fill_window_high; exact I|].
  pose proof (iv_hw s I) as Hhw. pose proof (iv_sl s I) as Hsl. pose proof (iv_ss s I). pose proof (iv_look s I).
  unfold fill_window_high, lz5. rewrite (iv_wsz s I). unfold WIN_INIT, MAX_MATCH.
  destruct (Z.ltb_spec (ds_high_water s) 65536) as [L1|L1]; [|dsr; repeat split; try reflexivity; lia].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [L2|L2]; dsr.
  - destruct (Z.ltb_spec 258 (65536 - (ds_strstart s + ds_lookahead s))); repeat split; try reflexivity; lia.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [L3|L3]; dsr; [|repeat split; try reflexivity; lia].
    destruct (Z.ltb_spec (65536 - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_facts s : INV s ->
  let s' := fill_window s in
  INV s' /\ ds_level s' = ds_level s /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ ds_high_water s <= ds_high_water s'
  /\ Z.min (ds_strstart s' + ds_lookahead s' + 258) 65536 <= ds_high_water s'.
Proof.
  intros I. unfold fill_window. rewrite (iv_wsize s I).
  pose proof (fill_window_loop_facts 263 s I) as (I1 & Ehw & Elv & Ebs).
  set (s1 := fill_window_loop 263 s 32768) in *. clearbody s1.
  pose proof (fill_window_high_facts s1 I1) as (I2 & E5 & Hhw & Hmin).
  apply lz5_eqt in E5. destruct E5 as (Ess2 & Elk2 & _ & Elv2 & Ebs2). cbv zeta.
  split; [exact I2|]. rewrite Elv2, Ebs2, Ess2, Elk2, Elv, Ebs. repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fill_window s1) -> W' i)
     /\ bnd' <= ds_strstart (fill_window s1)
     /\ REL W' C' B bnd' ms pm (fill_window s1) (fill_window s2).
Proof.
  intros R I1 I2 HW Hb. unfold fill_window. rel_fields R. rewrite (iv_wsize s1 I1).
  pose proof (fill_window_loop_rel 263 _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (W' & C' & bnd' & HC' & HW' & Hb' & R1).
  pose proof (fill_window_loop_facts 263 s1 I1) as (I1' & _). pose proof (fill_window_loop_facts 263 s2 I2) as (I2' & _).
  set (s1' := fill_window_loop 263 s1 32768) in *. clearbody s1'. set (s2' := fill_window_loop 263 s2 32768) in *. clearbody s2'.
  pose proof (fill_window_high_rel _ _ _ _ _ _ _ _ R1 I1' I2' HW') as (W'' & HW'' & R2).
  pose proof (fill_window_high_facts s1' I1') as (_ & E5 & _). apply lz5_eqt in E5. destruct E5 as (Ess & _).
  exists W'', C', bnd'. split; [exact HC'|]. split; [exact HW''|]. split; [rewrite Ess; exact Hb'|exact R2].
Qed.

Section LM.
  Variable w1 : arr.
Variable w2 : arr.

  Variable lim : Z.
  Hypothesis WEQ : forall i, 0 <= i <= lim -> arr_get w2 i = arr_get w1 i.

  Lemma lm_cmpk_rel k : forall scan mtch,
    0 <= scan -> 0 <= mtch -> scan + Z.of_nat k <= lim -> mtch + Z.of_nat k <= lim ->
    lm_cmpk k w2 scan mtch = lm_cmpk k w1 scan mtch
    /\ (let '(scan', mtch', ok) := lm_cmpk k w1 scan mtch in
        scan < scan' <= scan + Z.of_nat k /\ mtch' - mtch = scan' - scan /\ (ok = true -> scan' = scan + Z.of_nat k) \/ (k = 0%nat /\ scan' = scan /\ mtch' = mtch)).
  Proof.
    induction k as [|k IH]; intros scan mtch Hs Hm Ls Lm; cbn [lm_cmpk].
    - split; [reflexivity|]. right. repeat split; reflexivity.
    - rewrite !WEQ by lia. destruct (Z.eqb _ _).
      + destruct (IH (scan + 1) (mtch + 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [E F]. rewrite E. split; [reflexivity|].
        destruct (lm_cmpk k w1 (scan + 1) (mtch + 1)) as [[scan' mtch'] ok]. left.
        destruct F as [(F1 & F2 & F3)|(F1 & F2 & F3)]; [|subst; cbn; lia]. repeat split; try lia. intros Hok. rewrite (F3 Hok). lia.
      + split; [reflexivity|]. left. repeat split; try lia. all: intros X; discriminate X.
  Qed.

  Lemma lm_cmp_loop_rel f : forall scan mtch strend,
    0 <= scan < strend -> 0 <= mtch -> (strend - scan) mod 8 = 0 -> strend <= lim -> mtch + (strend - scan) <= lim ->
    lm_cmp_loop f w2 scan mtch strend = lm_cmp_loop f w1 scan mtch strend
    /\ scan <= lm_cmp_loop f w1 scan mtch strend <= strend.
  Proof.
    induction f as [|f IH]; intros scan mtch strend Hs Hm M8 Ls Lm; cbn [lm_cmp_loop]; [split; [reflexivity|lia]|].
    assert (D : scan + 8 <= strend) by (Z.to_euclidean_division_equations; lia).
    destruct (lm_cmpk_rel 8 scan mtch ltac:(lia) ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as [E F]. rewrite E.
    destruct (lm_cmpk 8 w1 scan mtch) as [[scan' mtch'] ok].
    destruct F as [(F1 & F2 & F3)|(F1 & _)]; [|discriminate F1].
    destruct ok; cbn [andb].
    - specialize (F3 eq_refl). cbn in F3. destruct (Z.ltb_spec scan' strend).
      + destruct (IH scan' mtch' strend ltac:(lia) ltac:(lia) ltac:(subst scan'; Z.to_euclidean_division_equations; lia) Ls ltac:(lia)) as [E2 B2].
        rewrite E2. split; [reflexivity|lia].
      + split; [reflexivity|lia].
    - split; [reflexivity|cbn in F1; lia].
  Qed.
End LM.

Definition lmb_out (r : deflate_state * Z * Z * Z * Z * Z * bool) : Z * Z * Z * Z * Z * bool :=
  let '(s, b, e1, e, c, ch, k) := r in (b, e1, e, c, ch, k).
Definition lmb_st (r : deflate_state * Z * Z * Z * Z * Z * bool) : deflate_state :=
  let '(s, b, e1, e, c, ch, k) := r in s.

Lemma window_eq_upto W C B bnd ms pm s1 s2 lim :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> (forall i, 0 <= i <= lim -> W i) -> lim < 65536 ->
  forall i, 0 <= i <= lim -> arr_get (ds_window s2) i = arr_get (ds_window s1) i.
Proof.
  intros R I1 HW Hl i Hi. symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R)); [rewrite (iv_wl s1 I1); lia|apply HW; lia].
Qed.

Lemma longest_match_body_rel W C B bnd ms pm s1 s2 cur chain best nice limit se1 se :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < 65536 ->
  bnd <= ds_strstart s1 -> 0 <= limit -> cv C bnd cur -> cur <> 0 -> 0 <= best <= 258 ->
  (MIN_MATCH <= best -> ms = true) ->
  let r1 := longest_match_body s1 cur chain best nice limit se1 se in
  let r2 := longest_match_body s2 cur chain best nice limit se1 se in
  lmb_out r1 = lmb_out r2
  /\ exists ms', (ms = true -> ms' = true)
     /\ REL W C B bnd ms' pm (lmb_st r1) (lmb_st r2)
     /\ ((lmb_st r1 = s1 /\ lmb_st r2 = s2) \/ (lmb_st r1 = set_match_start s1 cur /\ lmb_st r2 = set_match_start s2 cur))
     /\ (let '(best', e1', e', cur', ch', cont) := lmb_out r1 in
         0 <= best' <= 258 /\ (MIN_MATCH <= best' -> ms' = true) /\ (cont = true -> cv C bnd cur' /\ cur' <> 0)).
Proof.
  intros R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg.
  pose proof (iv_ss s1 I1) as SS0. destruct Hcv as [Rg [->|[Cle Cc]]]; [exfalso; exact (Hc0 eq_refl)|].
  pose proof (window_eq_upto _ _ _ _ _ _ _ _ (ds_strstart s1 + 258) R I1 HW Hss) as WE.
  assert (EP : arr_get (ds_prev s2) (Z.land cur 32767) = arr_get (ds_prev s1) (Z.land cur 32767)).
  { symmetry. pose proof (land_wmask cur). apply (aeq_get _ _ _ _ (r_prev _ _ _ _ _ _ _ _ R)); [rewrite (iv_pl s1 I1); lia|exact Cc]. }
  pose proof (r_chain _ _ _ _ _ _ _ _ R) as [CH CP]. destruct (CP _ Cc) as [_ CVn].
  pose proof (iv_wmask s1 I1) as M1. pose proof (iv_wmask s2 I2) as M2.
  unfold longest_match_body. rel_fields R. unfold MAX_MATCH.
  rewrite !(WE (cur + best)), !(WE (cur + best - 1)), !(WE cur), !(WE (cur + 1)), !(WE (ds_strstart s1)), !(WE (ds_strstart s1 + 1)) by lia.
  destruct (lm_cmp_loop_rel (ds_window s1) (ds_window s2) (ds_strstart s1 + 258) WE 33 (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258)
              ltac:(lia) ltac:(lia) ltac:(replace (ds_strstart s1 + 258 - (ds_strstart s1 + 2)) with 256 by lia; reflexivity) ltac:(lia) ltac:(lia)) as [EL BL].
  rewrite !EL. set (scan' := lm_cmp_loop 33 (ds_window s1) (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258)) in *. clearbody scan'.

  assert (TAIL : forall ms1 t1 t2 b e1 e,
    REL W C B bnd ms1 pm t1 t2 -> (ms = true -> ms1 = true) -> ds_prev t1 = ds_prev s1 -> ds_prev t2 = ds_prev s2 ->
    ds_w_mask t1 = 32767 -> ds_w_mask t2 = 32767 ->
    ((t1 = s1 /\ t2 = s2) \/ (t1 = set_match_start s1 cur /\ t2 = set_match_start s2 cur)) ->
    0 <= b <= 258 -> (MIN_MATCH <= b -> ms1 = true) ->
    let r1 := (let cur_match := arr_get (ds_prev t1) (Z.land cur (ds_w_mask t1)) in
               if limit <? cur_match then let chain_length := wrap32 (chain - 1) in
                 if negb (chain_length =? 0) then (t1, b, e1, e, cur_match, chain_length, true) else (t1, b, e1, e, cur_match, chain_length, false)
               else (t1, b, e1, e, cur_match, chain, false)) in
    let r2 := (let cur_match := arr_get (ds_prev t2) (Z.land cur (ds_w_mask t2)) in
               if limit <? cur_match then let chain_length := wrap32 (chain - 1) in
                 if negb (chain_length =? 0) then (t2, b, e1, e, cur_match, chain_length, true) else (t2, b, e1, e, cur_match, chain_length, false)
               else (t2, b, e1, e, cur_match, chain, false)) in
    lmb_out r1 = lmb_out r2 /\ exists ms', (ms = true -> ms' = true) /\ REL W C B bnd ms' pm (lmb_st r1) (lmb_st r2)
      /\ ((lmb_st r1 = s1 /\ lmb_st r2 = s2) \/ (lmb_st r1 = set_match_start s1 cur /\ lmb_st r2 = set_match_start s2 cur))
      /\ (let '(best', e1', e', cur', ch', cont) := lmb_out r1 in
          0 <= best' <= 258 /\ (MIN_MATCH <= best' -> ms' = true) /\ (cont = true -> cv C bnd cur' /\ cur' <> 0))).
  { intros ms1 t1 t2 b e1 e RT Hms P1 P2 W1 W2 HT Hb' Hg'. cbv zeta. rewrite P1, P2, W1, W2, EP.
    set (nx := arr_get (ds_prev s1) (Z.land cur 32767)) in *.
    destruct (Z.ltb_spec limit nx); [destruct (negb _)|]; cbn [lmb_out lmb_st];
      (split; [reflexivity|]); exists ms1; (split; [exact Hms|]); (split; [exact RT|]); (split; [exact HT|]);
      (split; [exact Hb'|]); (split; [exact Hg'|]); intros X; try discriminate X; split; [exact CVn|lia]. }
  match goal with |- context [if ?c then (s1, best, se1, se, false) else _] => destruct c eqn:Ec end.
  - cbv iota beta. apply (TAIL ms); auto; left; split; reflexivity.
  - destruct (Z.ltb_spec best (258 - (ds_strstart s1 + 258 - scan'))) as [LT|LT].
    + rewrite !(WE (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - scan')) - 1)), !(WE (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - scan')))) by lia.
      assert (R' : REL W C B bnd true pm (set_match_start s1 cur) (set_match_start s2 cur)).
      { eapply rel_flags; [apply rel_set_match_start; [exact R|reflexivity] | dsr; reflexivity | dsr; exact (r_pm _ _ _ _ _ _ _ _ R) | reflexivity | dsr; exact (r_g2 _ _ _ _ _ _ _ _ R) | reflexivity]. }
      destruct (Z.leb_spec nice (258 - (ds_strstart s1 + 258 - scan'))); cbv iota beta.
      * cbn [lmb_out lmb_st]. split; [reflexivity|]. exists true. split; [auto|]. split; [exact R'|]. split; [right; split; reflexivity|].
        split; [lia|]. split; [reflexivity|]. intros X; discriminate X.
      * apply (TAIL true); auto; try reflexivity; try lia.
    + cbv iota beta. apply (TAIL ms); auto; left; split; reflexivity.
Qed.

Lemma longest_match_loop_rel f : forall W C B bnd ms pm s1 s2 cur chain best nice limit se1 se,
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < 65536 ->
  bnd <= ds_strstart s1 -> 0 <= limit -> cv C bnd cur -> cur <> 0 -> 0 <= best <= 258 ->
  (MIN_MATCH <= best -> ms = true) ->
  let r1 := longest_match_loop f s1 cur chain best nice limit se1 se in
  let r2 := longest_match_loop f s2 cur chain best nice limit se1 se in
  snd r1 = snd r2
  /\ exists ms', (ms = true -> ms' = true) /\ REL W C B bnd ms' pm (fst r1) (fst r2)
     /\ INV (fst r1) /\ INV (fst r2) /\ lz5 (fst r1) = lz5 s1 /\ clean (fst r1) = clean s1
     /\ 0 <= snd r1 <= 258 /\ (MIN_MATCH <= snd r1 -> ms' = true).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 cur chain best nice limit se1 se R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg; cbn [longest_match_loop].
  - cbn [fst snd]. split; [reflexivity|]. exists ms. split; [auto|]. split; [exact R|]. split; [exact I1|]. split; [exact I2|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hbest|exact Hg].
  - pose proof (longest_match_body_rel _ _ _ _ _ _ _ _ cur chain best nice limit se1 se R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg) as BR.
    cbv zeta in BR. destruct BR as (Eo & ms' & Hms' & R' & ST & INVS).
    destruct (longest_match_body s1 cur chain best nice limit se1 se) as [[[[[[t1 b1] e11] e1'] c1] ch1] k1].
    destruct (longest_match_body s2 cur chain best nice limit se1 se) as [[[[[[t2 b2] e12] e2'] c2] ch2] k2].
    cbn [lmb_out lmb_st] in *. injection Eo; intros <- <- <- <- <- <-. destruct INVS as (Hb1 & Hg1 & Hk).
    assert (TF : INV t1 /\ INV t2 /\ lz5 t1 = lz5 s1 /\ clean t1 = clean s1 /\ ds_strstart t1 = ds_strstart s1).
    { destruct ST as [[-> ->]|[-> ->]]; [split; [exact I1|]; split; [exact I2|]; repeat split; reflexivity|].
      split; [apply INV_set_match_start; exact I1|]. split; [apply INV_set_match_start; exact I2|]. repeat split; reflexivity. }
    destruct TF as (J1 & J2 & L5 & CL & Ess).
    destruct k1.
    + destruct (Hk eq_refl) as [Hcv' Hc0'].
      destruct (IH W C B bnd ms' pm t1 t2 c1 ch1 b1 nice limit e11 e1' R' J1 J2 ltac:(rewrite Ess; exact HW) ltac:(rewrite Ess; exact Hss) ltac:(rewrite Ess; exact Hb) Hlim Hcv' Hc0' Hb1 Hg1)
        as (Eo2 & ms'' & Hms'' & R'' & K1 & K2 & L5' & CL' & Hb2 & Hg2).
      split; [exact Eo2|]. exists ms''. split; [auto|]. split; [exact R''|]. split; [exact K1|]. split; [exact K2|].
      split; [rewrite L5'; exact L5|]. split; [rewrite CL'; exact CL|]. split; [exact Hb2|exact Hg2].
    + cbn [fst snd]. split; [reflexivity|]. exists ms'. split; [exact Hms'|]. split; [exact R'|]. split; [exact J1|]. split; [exact J2|].
      split; [exact L5|]. split; [exact CL|]. split; [exact Hb1|exact Hg1].
Qed.

Lemma longest_match_rel W C B bnd ms pm s1 s2 cur :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < 65536 ->
  bnd <= ds_strstart s1 -> cv C bnd cur -> cur <> 0 -> 0 <= ds_prev_length s1 ->
  let r1 := longest_match s1 cur in let r2 := longest_match s2 cur in
  snd r1 = snd r2
  /\ exists ms', (ms = true -> ms' = true) /\ REL W C B bnd ms' pm (fst r1) (fst r2)
     /\ INV (fst r1) /\ INV (fst r2) /\ lz5 (fst r1) = lz5 s1 /\ clean (fst r1) = clean s1
     /\ 0 <= snd r1 <= 258 /\ (MIN_MATCH <= snd r1 -> ms' = true) /\ snd r1 <= ds_lookahead s1.
Proof.
  intros R I1 I2 HW Hss Hb Hcv Hc0 Hpl1.
  pose proof (iv_pvl s1 I1) as PL. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1).
  (* gzio K1: best_len may start at 0; the chain's first entry cur (1 <= cur <= bnd <= strstart) keeps
     window[strstart + prev_length - 1] in range *)
  assert (Hss1 : 1 <= ds_strstart s1) by (destruct Hcv as [Rg [E|[Cle _]]]; [exfalso; exact (Hc0 E) | lia]).
  pose proof (window_eq_upto _ _ _ _ _ _ _ _ (ds_strstart s1 + 258) R I1 HW Hss) as WE.
  unfold longest_match. rel_fields R. rewrite (iv_wsize s1 I1). unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL.
  rewrite !(WE (ds_strstart s1 + ds_prev_length s1 - 1)), !(WE (ds_strstart s1 + ds_prev_length s1)) by lia.
  set (limit := if 32768 - (258 + 3 + 1) <? ds_strstart s1 then ds_strstart s1 - (32768 - (258 + 3 + 1)) else 0).
  assert (Hlim : 0 <= limit) by (subst limit; destruct (Z.ltb_spec (32768 - (258 + 3 + 1)) (ds_strstart s1)); lia).
  clearbody limit.
  set (chain := if ds_good_match s1 <=? ds_prev_length s1 then Z.shiftr (ds_max_chain_length s1) 2 else ds_max_chain_length s1). clearbody chain.
  set (nice := if ds_lookahead s1 <? ds_nice_match s1 then ds_lookahead s1 else ds_nice_match s1). clearbody nice.
  pose proof (longest_match_loop_rel (Z.to_nat chain) _ _ _ _ _ _ _ _ cur chain (ds_prev_length s1) nice limit
                (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1 - 1)) (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1))
                R I1 I2 HW Hss Hb Hlim Hcv Hc0 ltac:(lia) ltac:(intros Hp; exact (r_g3 _ _ _ _ _ _ _ _ R (r_g2 _ _ _ _ _ _ _ _ R Hp)))) as LR.
  cbv zeta in LR. destruct LR as (Eo & ms' & Hms' & R' & J1 & J2 & L5 & CL & Hb' & Hg').
  destruct (longest_match_loop _ s1 _ _ _ _ _ _ _) as [t1 b1]. destruct (longest_match_loop _ s2 _ _ _ _ _ _ _) as [t2 b2].
  cbn [fst snd] in *. subst b2.
  pose proof (lz5_eq _ _ L5) as (_ & Elk & _). rel_fields R'. rewrite Elk.
  destruct (Z.leb_spec b1 (ds_lookahead s1)); cbn [fst snd].
  - split; [reflexivity|]. exists ms'. repeat (split; [assumption|]). lia.
  - split; [reflexivity|]. exists ms'. repeat (split; [assumption|]). split; [lia|]. split; [intros Hl; apply Hg'; unfold MIN_MATCH; lia|lia].
Qed.
