(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintLz.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 2 of its 766 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintLz () := KReplay.lz_vm "#$_]I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit1Z<DeflateState=d!s3%_state00!t&b9!t&&Lz6rb_dst00I47Corelib7Numbers7BinNums1Z!t>d?!t>&TaintRel3INV00C56Stdlib6ZArith6BinInt1Z2leK!t]?1C!t]a>!t]/Lz<read_buf_lenC!u`q6iv_ain!v|,4Init5Logic3and00C!sA19Datatypes3sndC!xVk8!uZ'C!zTn;cs_avail_in!s~o7ds_strm!vT82eq!vS?fst!yn<3subI!s`;4bool!zS>3ltb!sC<8eqb_spec!t,<7reflect!t0?eq!tm>prod00K!sFA1!#3{n5cstrm00!xIo:set_window!s}b6ZIface7arr_upd!tso9ds!trp9arr_slice!tto8cs_input!s{o=cset!~3x:cs_next!s}r<!u#$out_revC4!|i&5Lists4List:rev_append!uEs!tD'!xCoset_strm!xCutotal!wDx!xEv7ds_wrap!#>F?2!sD=8positive03!xdret_adler!s}b!#=1+;!su$32!#4tr8cs!tx%!vDG2!uEl9crc!uC&!#;/;add!#6Xh6wrap64!vUo;cs!|9,!#C=7not!#==<list!#;yp9ds_w_size!s|umask!y5G1!tIubits!s|o>!#=K'!vJt<ds_hash!t#}mask!t#x!w+s=!v%+hift!x-slit_buf!w,sCds_pending_buf!x5t:ds_sym_!#?Id!#FS-!#QCd!#<@3p!#@<q7ds_head!xvs!ws-!t%o?ds_dyn_ltree_fc!t&}dl!t&wd!u-~d!u-v=ds_bl_!u+v!t$/!u&q;!t$%count!|9vp!szo8ds_depth!uwsstrstar!uwp<ds_looka!#37r9ds_inse!t}q=ds_high_wat!#Icc!t$0:ds_opt_len!#d0=!#]\=p!#W>c!u`4static!#9ir?ds_match_leng!zeq>!#:m%!t%v!{h&ategy!s~b!#=f&Z_FIXED!y]s!#;n%!vvt!#<m%o!#\Jp<!#gU'outK!t#a!#mh71!#Nn78eq_ind_r!x:i;!#Bz%_updK!#ho:1!}t<>pow_pos_nonneg!#iY74True!#gO=:pow!sf&K!#Q?@1I!#^P&9micromega:ZM!s1';!t#%!v&$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#Ti<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op203K!uOA1!sF<6option!t78!uQ35!t~E!v@G3!sJF7!unI!v`F4!y%<8B!t<&!sH6!|6-CZ!sT$Checker_sound!w5=bool01!sxA=!sx0!sR6!|-&4f!zq5!#3'$5False!#\Yc!#Q$-ge!#8>b!#a=+?slide!#V&$loop!#4{;6to_nat!#wx;4and!#vw<3leb!#:BbFillWinModel3shm!svoC!u}2!w&$!v%<of!v%$!#;ap5iv_pl!s{r8iv_w!#Y>r8set!#WJs!s{$!#K:e!{A,:!xB,!$/>rREL!~0d!s{4WHI!yivss!s{r7iv_look!tzw!{es6iv_in!uxc!$3N1:rel_bnd_u!#6+<3max!$,\<max!$,\6!#En%or!$+n>lis!#CN8!#D^:!#?~D5Psatz06!sOK4!#=a=3Pol!#@R-!#x]53!t6K2!u|<3nat!sEC1!vBN!#ABF6!#@vH5!|}sr_clea!$:Or5!s{%!z?76eq_sym!t?r?!t?$_eq_fieldTK!#85j!$@i&!#uRpMIN_MATCH!s|o=set!#_Ck!ux,Bfill!#vS&!#_It9set_ins_h!u$l;updat!#=2$!#?'o!#bB$_h!#IlA2!$?Y9x!#6x3!$CI,1!#VE9x!$F#rC!$F#'!xB&rel!#MTD3!tSq<INV_!$D|i!t%26lz5_eq!t~r!$IT+z5!yjsleve!#n}o>ds_block_!#l/f!v%2?!v%+!~k&!#84:ind!#R1'!#@3%:!s,%_dec;Z_lt_le_d!#@836Specif7sum!$Gu$K!#@X:1!s@<2!#9WqArel_!#6_n!t/4INV!t/2!#Ch;le!$JFA8BoolSpec!#Jfs7aeq!#Uye!#>o3r_wi!#?lsiv_w!#Ikr=!xw'!#:Rf!t'4!xs'!t'g!}n2F!#=^4_r!#3~c!t3F!#60d!#402!#=v,!u9u3fwr".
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintLz ()) [] "#&zMp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g001LS11g002^S12g003<S13f2O1g004QS14g004mS15f1O2g005Kf4f3f2f0g006ff4f1O2O5g008<S16Q16Q14Q1!s7$WS17Q10Q!t#$94S18!sb%O3S19O3S1:O2!sT$:f2O2O2!sc':g00:FS1;g00;^S1<f4O1O1S1=!tQ$=2S1>Q12Q1;Q1<g00=LS1?!t7%Q19O3O1!u5$=iS1@Q1=Q1:O2O3!t0+!tp&Q!tk'Q18f5f4f3O3S1AO3S1B!tf&Bf3!tf/B!t@%f5!t\%CO2Q!tW-Q!tR,A!tR%Q1@Q1CQ1B!tM%Q13!sJ-8f6f5f4O3O3O1f0!te97f6f5O!tg$D!tb&Df5!tb/!sS-!sU$O3S1EO3S1F!t{&8!t{%G!t{<E!t{-GQ1F!t{'!t-49f8f7O3S1HO3S1I!t-&9!t-%J!t-<H!t--JQ1IO2O3!v%3:f9f8!v%,!tF1;f:f9O3O3!t@&;O1O1!t=<8f<f;f:O3S1K!tH-!s`$<!s5%!t&+K!y+$3g00>FS1L!zg%>fS1Mf;!sY&=!uU%NO2f;Q1Nn010!s#$2!|Q%O!sZ%?Cf0Q15!z]$?eS1P!tk%!s;%3g00@HS1Q!sJ&O2Q1Qf1!s2$Q1LQ!sT+2!sT$!xx7Lg00@eS1R!s7%O2S1Sf1g00AES1T!s;%fBQ15O4S1UQ!sN$g00AeS1VQ1SQ11!s:%Q1VO2S1WfAQ!s]&Vg00C9S1XfCg00DPS1Y!uI%E^S1ZfCO1!~H$G4S1[!s?%HDS1\g00IYS1]Q1<fC!w%/C!vN%^!zd%S1_!}A$K3S1`Q1_O1f!tq$aO4O2Q1_O4!tV+fBg00LJS1bQ!s}%B!s}/B!s}%cf4!s}%dg00McS1e!v=$[!s+$\Q1dO1Q1`!s-$f4O4S1fg00NBS1g!s:$!x]$4i203dsti213offn011!x;$21012101!t`'2g00OYS1h!w/$PnS1ig00RHS1j!w|$VQ1Qg00SaS1kf!#3x$U5S1lg00USS1mO1O2S1ng00V8S1o!ve$WOS1pg00XdS1qf0O1!u2-!uk$D!uk/D!uk%rf6!uk%s!uT&sO1f6O4S1t!yc%!t[&Q!tV%Q!tQ$Z9S1uQ!tT$1S1vO2S1wQ!tT&Z^S1xQ!tO'!sk$f0!{@1!{N3yg00\1S1z!tO$y!tO$!tb${g00\NS1|Q1zg00][S1}Q1{!sG&1!t&$6O4i221xi231si242stn2001122000121123124!tB01O3S1~!#5J%~f@!u`%!~w/LQ1Sf2!wt+fC!{e%20!{Q+!{`'WfB!y}+Q1XfDQ!{K$Q1ZfD!#3w$t!zN%s!zN/CQ1bQ1_Q!yz&aQ1g!{$$S2!y^&!yP=Q1hf1Q1iQ!yA,n!wC$Q1pQ!xg9E!xg/E!w|$22f7!w'$23!xg%23O1f7O4S24!xg/!xF%Q!xA,!sE%!xAB25Q!x<%25!s|$!t7$6Q!x7$Q1}Q26!s=&!x2%7O4!wzGQ1^!#7@;!ww$3!ww,D!ww&7!ww6C!ww0E!ww,E!ww$24!ww$23!ww/D!ww$s!ww't!ww$sO1S28!wwvF!ww/F!ww%9f8O2S2:O2S2;!wz&;O1f8O4S2<!wzA<!wzG=!wz'=!s|$!wz$>!wz->!s=&!wz%8!wzGS2?!#;m,r!|o,!s>$!#=B3!x3$!w;+2fE!x3&@!x36D!x30F!x3,F!x3%<!x3%;!x3/EQ1bQ23!x3&24Q1g!{^$S2A!x3vG!x3/G!x3%Bf9O2S2CO2S2D!x3&DO1f9O4S2E!x3AE!x3GF!x3'F!s|$!x3$G!x3-G!s=&!x3%9!}/IO1i252L3pB1125i262L2!s2$6i272L1!s2$7f1!#?Q%3Q15O3S2H!#?T,5!#6`%5!#6l,5!~/0r!y:'5O2O3fBpB0125!s+$6!s+$7!#@K6UO3S2I!sw%2I!#7q520!#3??27!z_:7!z_62@O3O!ud%5!uv%!up%ei281e!ts$8f0O1g00_3Q2HO1Q1fg00_LS2JQ12O1!z{$!u<5!{D40!#4Q?f2O4O2S2K!#4S>f1Q!#4J$S2L!{@50!{@O!#Kp&!zX9!sD%!zWCM!zW'M!#3d+N!zW-N!#3dFO3S2O!x[&OfB!x[4!vg51!#3,?f3!#3+Bf2Q!~{%S2P!vdc!#<G?f!#<FGQ!vd'Q!~=,R!vd-R!~=GO3Q22!#<8;!va42!va0G!va,G!va$!#;t%D!va/F!va$;!va&3Q1gQ2;!#GI$S2S!vfc5!vf@5!vfGT!vf'TO1f:!vf%U!vf-U!s=&!vf%:!vf9S2V!#3C+29!#3C,V!#:|6!vw43!vw0H!vw,H!vw$5!#Df$]Q1<fH!#9B-H!#9B$Wf:O2S2XO2S2Y!wD/G!wD$D!wD&!#;+$DO!#E/9!wAQ6!wA@6!wAGZ!wA'ZO1f;!wA%[!wA-[!s=&!wA%;!{%;!#7-6fB!u=$QQ1k!#Fr$l!#Kk$2S2\!u'$L!#6{'f9O2Q14f9fE!tQ%]Q14f:Q2WO2S2^!|&-LQ1Vf2Q1o!wQ&I!wQ/I!wQ%_f;O2S2`O2S2a!vM%!sD-b!#L>%2c!vX'!tp$!so$vO!t%$2aQ1xQ!sP%S2dO2S2eQ2a!vh?O1Q2`!yz&hQ1XfJ!yW,JO1f5f7!#8t$f!xB/f3!u@,J!u@/JO1O1f<O2S2gO2S2h!u=,!sA$S2i!#I?&j!u=0J!u=/h!u=$!sP+kQ2h!x|Al!x|'l!tL%O2!xy-!s:'!xy$!x_8!#]q+f8!x?%8fD!tJ%m!xM$Q2BO2S2n!x?&2XQ2X!vS$fI!vX&!v>+2j!tZ&!v+/!t^/!s>0!tb&fF!t$%g00_lS2ofg!z6&u!s%O!#SP$2pO1S2qO1S2r!s7%sO1!s$1S2tO1S2uO1S2vO3!tJ+aBS2wfhO!#TO%bXS2xQ!s%J!tL%O1S2y!t=3!tE,z!t;-c=S2{fi!u_%2yO1S2|!sE-dSS2}fj!u~+2u!si%~!sJ-enS30fkO1Q!u=0gGS31flO1Q!t?0h`S32fmO1Q!t70j9S33fn!tV&x!vh-34O1S35!sR-kSS36fo!sR&tO1S37!sE-lnS38fpO1Q!tu0nNS39fq!t0/!vmD34!vd;!ti%:!t--oeS3;!}j&rO1O2!tM-Q!s@$g0113S3<fs!sE%v!sE42GS3=ft!sE;3[S3>fu!t'-6!sH256S3?fv!sH$!u]9q!u:3@!sn76RS3A!sn&!sH97nS3B!t84!z4&S3C!sZ79JS3D!s|'!sH8:fS3E!s|0!s%&pO1S3F!t+'G!sb7<@S3H!t+'!sH8=ZS3I!t+-rO1S3J!sP7?2S3K!uv0!sE0@FS3L!sE-O2!s$1!#4u$g01A[S3Mfw!t@%!s:&C3S3Nfx!s:%!#ol'1DLS3Ofy!sQ'!s2%Q3M!s9%!sf&zQ3MfzO1Q3Nfz!xv'!sm0EbS3Pf{!sm+!s2$!sL$!tQ'!#8s%|!vk$!sb0G<S3Qf}O1O2g01HSS3RQ!s7%g01HoQ1v!vU$sO1S3SO2S3T!s|%!sh,ILS3Uf~!v7%RQ!s2%Q!sN5JfS3Vp+01@!tw+!s5'!#3p&xQ!#61&S3W!sf3LBS3Xp+01A!sf+!s5'Q!sT5M]S3Yp+01B!sT+!s5'g01O5S3Z!w|0PCS3[p+01C!sV%!xj%!s8$DO1!#kC%!~U%1QZS3\p+01E!s@&pB1000!sr+S5S3]Q1<!sI&!vz&TNS3^!#>&$p+01!#L:+!s4$O1fpfrO4S3_O2!#>0&!#>$%!sG&!#>''!s6&O1S3`fwO2O2S3!#@E+!sD-bfr!u[%!#;^%!sA+fwO2S3cO!#;d/!sD0O1S3d!t%%efM!v-&2oQ3e!#8C%S3feQ3fefL!sC'w!sC&zO3S3geQ3gefK!sC'{!sC&|O3S3heQ3hefJ!sC'}!sC&~O3S3ieQ3iefI!wJ'0!tB/jeQ3jefH!sC'1!tB/keQ3kefG!sC'2!tB/leQ3le!#>-&Q33!sC%35O3S3meQ3mefE!sC'6!sC&7O3S3neQ3nefD!sC'8!t|/oeQ3oefC!sC'9!s`&:O3S3peQ3peg01UcS3q!#3T'!xb,O2!s5$>!#rn$2~O3i291zpB0129S3rfB!sX&3_!yZ$VAS3sQ12fr!yN/O4O!#4{/Q1Z!tT$!#9%%S3teQ3tefA!sK03<!sK+!vy$ueQ3uef@!sK1=!sK1veQ3vef?!sK1>!t=1weQ3wef>!#6b1Q3?!sN'!#9V5Q3A!sD@B!sD+!#9<4Q3D!sD@E!sD+!#8r4Q3H!sD@I!sD+!#9+4Q3K!u&1!sA/L!sA/!#8z0O2S3xeQ3xef=!#7G%3M!sU$S3yO2S3zeQ3zef<!sC'N!sC&{O2S3|eQ3|ef;!#5E'Q3O!sF&}!#5A%}Q3y!t5%~eQ3~ef:Q!#9A%yQ3{!#99%S40eQ40ef9!sp-P!sp%4!#63%4!#9>&S42eQ42eg01WSS43Q1!#PV$2Q1Mp+01DQ3`O2!s0'!#JE144!#6Q&fwQ44O3S45eQ45g01WmQ1vQ3SO2S46Q3RQ15!#KU%!t^%S!#9L$15Q3TO2!#6g$!s+%S47!sK&1vO2S48g01XUS49g01Y1!s|%f1O3pB0000i2:2Ha!|g$:S4:Q48Q49!t3'!t$/!sF$;p-!#SY$2!#8@$YUg01Z5S4<O1Q2JQ4<O1g01ZaS4=!sH%[?S4!uW$2O2f1Q!s=$Q!sC+]S4?Q12O1f3!sA/Q!sY%3O2f3Q!sH&O4!s2/!s43g01\;!s4$g01\YS4@g01]=S4A!s;']hS4Bg01^GS4CQ4Cg01^gS4Dg01_GS4EQ!sQ&Q4BQ!sG$Q!sB%kS4F!t|%`VS4G!uq$!#H_%2S4Hg01a9S4IQ!sA&mO2S4J!t_$a`S4KO7g01b@S4LQ4CO1Q4@!t7:bb!s?7Q!tg9Q!tb'cF!tD$5O2S4MQ4IQ4HO4Q!tE&ci!sb7f5O6O7Q!t_DdM!t_TQ!v-$e1Q4M!tT&O6!t7B!svB!uJ%!vy$!#G}$!#Fw%2!t-&!t+,!smDg01eX!s4$JQ4HO3!tp'8!s$%g01f;!sj,DO2g01f]f0f2Q43Q1Lg01gOS4N!}i&!s6$of0f2O2Q4NO3dg01h!#p9$5f1O3O4i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!}C$>i2?4__x2!s4$?i2@4__x3!s4$@i2A4__p!sP%AS4O!}M/Q14f1f0!#C},!}2$4O2Q2Hg01i:!#Bu-f!#o$'Q1@f4!#bE$!#3U-!s+212>!s+$?!s+$@!s+$AS4Pf0Q14f{p+01HO!#DP&JO1f{!#Bz+!#Vd$qfrfwf6O8i2B7__arith!uw$Bi2C6__sat4!s6$Ci2D!s6%5!s6$Di2E7heq_len!s7$E!u/';Q1!#=K$S4Q!}N%ReQ4Ref!#pj,3Q!sH&!#68%4S!#HZ%S4TeQ4Tef!$:E,3U!sS&U!sS&U!sS+VeQ4Vef5!sS-V!sS&W!#8j%W!#HF%S4XeQ4Xef4!sS-X!sS&Y!sS&Y!sS+ZeQ4Zef!$4;,3Y!sS&[!sS&[Q!#Hm$S4\eQ4\ef!#8^'[!sP&]O2S4^eQ4^e!#tg&Q4]!#Hv,Q3\!#H;+G!#H;/G!wd$sO4S4_O2S4`!#H>5G!#H>1!#xO$4afx!tf%b!#H>/!sD&cfsO!#H>2!sA$fxO2S4d!#H>4!sD+O1S4eO2O2!#Jq/S4feQ4fef!{+&Q3]Q!xi'geQ4geOOi2F7iv_aout!|6$Fi2G5iv_po!s5$Gi2H7iv_pend!s7$Hi2I8iv_stra!sX%Ii2J6iv_pvl!s6$Ji2K5iv_m!s5%Ki2L6!sW$!s6%Li2M5iv_o!s5%Mi2N6iv_ain!s6$Ni2O5iv_hw!s5$Oi2P5iv_s!sT%Pi2Q6iv_ins!s6$Qi2R7iv_look!s7$Ri2S!sV$!sF%Si2T5iv_!tJ&Ti2U5iv_b!s5%Ui2V!t:$!s5%Vi2W!uq$!s5%Wi2X5iv_w!s5%Xi2Y9iv_sym!v&'Yi2Z!up$b!t<%Zi2[6iv_l!s6&[i2\9iv_hshif!vK%\i2]8iv_hbit!sK%]i2^!s8$mas!u:%^i2_!s8$siz!#yN$_i2`6iv_ws!#IS$`i2a8iv_w!sl+ai2b!s8$!sl+bi2c!s8$!sl+cfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=!$@0$!$B-$!$D4$f3f2f1f0ONn1!#Bu&1N112c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F!ty$!#~802mQ!#fB'1;Q1oQ2Y!#ho+!#ow$4hf5O2S4i!{j$!#fe%!#j:%I!#j:+IO1f4f6!#pk$!#fw$c!#hS&c!#nQ&!#hS,c!#nN-!#hS6S4jeQ4je!#j-%F!#j-%S4k!#n22!$Jq$f:fF!t2%4f;Q2_O!#w0-!#n+%!#jX5O1Q2g!uJ/K!uJ,KO1f6f8O4O2S4l!#l^:K!#l^-KO1O1f=!#4;$m!#q{$!s>,!#}7$4nQ4m!#HY2o!vK&4o!sf'!vK,!s:+!#kx>2]Q!#po'2`Q2`O3S4pQ13fJ!uS&!u9+4n!#kY+!u#+S4q!#5^0!uB-1S4r!tI%!#Tt'2ofh!#UU&4s!s;'wfi!#UM&4t!s;'{fj!#UE&4u!s;'}!#hu$~O3S4v!#8i&0!#hs$!sz$w!s;'1!#hq$!sz$x!s;'2fn!sz+y!s;'3fo!#V9&4z!s;'6fp!#V1&4{!s;'8fq!tL+|!s;'9fr!#Uy&4}!s;'!#Tg%!#gO&!sX$~!sC03<!#gM,S50!sC1=!#gK&!sC$1!sC1>!#c?%!s}$52!#Q}3?!#c6%!#TF8!sC?B!sC'!#TD7!sC?E!sC'!#TB7!sC?I!sC'!#T@7!t|0!s@/L!s@-O!#T>253!#<P&M!#e~$S54!s8'N!#ef$S5!#AC-O!#ec%!#f6$z!#f6$!s9$O2S5!sM%zQ3Mf{!#f9${!wG'2S5!#C5-Pf|!sn+!s2$!#Sw&58Q!#C},f}!#J-$S5!#T\-Q!#eN,Q!#eN,S5:!#Ck-p!#eL'3R!s5,!sR+!#VH-Vp!#e8/!s5'!#CC&5<!#Ci-p!#e6/!s5'!sR+=!#Ch-p!#e2+4!s5,!#Cn&5>!sO'!#eI&O2S5!#\U'!s;$E!#e^/Q!#eY$F!#Af05@!sn'!#dg,!ss%AQ!#eU$!#Cu-4bQ1xQ!#C>'4dO2Q!#Be$S5B!#c}-5B!#36&5CeQ5C!#c}/!sC%zO3S5DeQ5D!#c}/!sC%|O3S5EeQ5E!#c}/!sC%!}K$FeQ5F!#c}/!tB-GeQ5G!#c}/!tB-HeQ5H!#c}/!tB-IeQ5I!#c}/!sC$35O3S5JeQ5J!#c}/!sC%7O3S5KeQ5K!#c}/!t|-LeQ5L!#c}/!s`%:O3S5MeQ5MeQ!#cx4G!zB%!#c]+4_O2Q!#cX$s!#Hk-O4O6S5N!}v01Z!t2$!#4t'OeQ5O!#c[5!sK'!vW$PeQ5P!#c[5!sK0QeQ5Q!#c[5!t=0ReQ5R!#c[8!sN&!#c[9!sD?B!sD+!#c[8!sD?E!sD+!#c[8!sD?I!sD+!#c[8!u&0!sA/L!sA/!#6C4SeQ5S!#c[/5BO1S5TO2S5UeQ5U!#c[/!sC%VO2S5WeQ5W!#c[2!sF%X!#3:$5XQ5!#4_%YeQ5Y!#c[+5TQ5V!#6['ZeQ5Z!#c[2!sp%!#Pm%5[!#6b'\eQ5\eQ!#cV4EQ4a!#cV$EQ4!$1?1S5]!#C{&fxQ5]O3S5^eQ5^Q46Q47Q4:Q4;Q4OQ!#V,&|p+01IO!#4w&KO1f|!#Pi+K!#V,'xf6O8!#Uz$!#Up$!#Uf$!#U[$S5_Q!#8_,!uI&`!#53$aeQ5a!#U^2!sH%b!#8E$5b!#8>'ceQ5c!#U^2!sS%d!sS&d!sS+eeQ5e!#U^2!sS%f!vm&f!#8@'geQ5g!#U^2!sS%h!sS&h!sS+ieQ5i!#U^2!sS%j!sS&j!#8n'keQ5k!#U^/!sP%lO2S5meQ5m!#U^+5l!#U^:H!#U^/HO1frftO4O2S5n!#U[5H!#U[1!#Ko$5of!#j{$5p!#HF'!sD+f!$^v%!#UX,!s>%yO2S5!#Fx1!sD0O1S5!#F{%!#:p/seQ5s!#UX/!xc'teQ5teOOpB0!#N5&G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!sb%P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#kD$b!s+$!#R$~!#R$~!#Ll/1;Q2eO!$<v/!$9D+k!#QK&k!$:x5k!$:xBS5ueQ5ue!t>&!#Mv:mQ4qO2Q!#MK,4sQ4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q4|Q4}Q4~Q50Q51Q52Q53Q54Q55Q56Q57Q58Q59Q5:Q5;Q5<Q5=Q5>Q5?Q5@Q!#At44b!#Ae0v!#Ae/v!#@I'weQ5w!#Ae0v!#@I'xeQ5x!#Ae0v!#@I'yeQ5y!#Ae0v!#?g'zeQ5z!#Ae0!tB,{eQ5{!#Ae0!tB,|eQ5|!#Ae0!tB,}eQ5}!#Ae0v!#Ae'~eQ5~!#Ae0v!#Ae&60eQ60!#Ae0!t|+61eQ61!#Ae0v!#Ae&62eQ62eQ!#@}5!#Ns,63eQ63!#@}6v!#@X+64eQ64!#@}6!sK/5eQ65!#@}6!t=/6eQ66!#@}9v!#@}?v!#@}?v!#@}?v!#@}?v!#@}?v!#@}?v!#@}?v!#@}<!$7X<S67eQ67!#@}0vO1S68O2S69eQ69!#@}0!sC$:O2S6;eQ6;!#@}3!sF$<!#;B$6<Q6!#Ze$6=eQ6=!#@}+68Q6:!#@}&6>eQ6>!#@}3!sp$?!sp&?!#@}&6@eQ6@eQ!#?02!sT$AO1O2S6BeQ6B!#?03!sH$C!#>[$6C!#>[&6DeQ6D!#?03!sS$E!sS&E!sS+FeQ6F!#?03!sS$G!tx&G!#>[&6HeQ6H!#?03!sS$!$`}%6I!sS+JeQ6J!#?03!sS$K!sS&K!#?0&6LeQ6L!#?00!sP$MO2S6NeQ6N!#?0+6M!#?04!#>h'5pQ5qO2Q!#=L66OeQ6O!#=L/!w#'PeQ6P!#=L~!#=L~!#=L~!#=L~!#=L1a!#=L:h!#=L&h!#=L5h!#=LC6QeQ6Qei2d1bn0112d01020101pB212d!s:7!zs,!$cN+!$Z1+Q2K!$Z20QQ1kQ2KO1S6R!$X0+Q1oQ23!#jq%23O1S6S!%4g&!s^'6R!$TW+3Q1xQ!sI+23!$TT=1S6!$^m&6T!$wu'6!$^m,6U!$wu2O3S6V!}0&VfCO!$A`&!uW7!$en41!$en$S6W!uq66WO1S6X!uq2;!uq';O1S6Y!$i$0QQ6X!uq,;!uq$!sI'2;!uqA!$]E&6Z!#ju'6!$]E,6[!$i-2O3Q29O!$e4:!un1!$d{12!$d{$S6\!un7\O1S6]!un2D!un'DO1S6^!$h20QQ6]!un,D!un$!sI'2D!unA_!un'_!$h8'6`!un-`!$h82S6a!$d<,B!xZ,!s>$!$d<3!v#1!$d'13!$d'$S6b!v#7bO1S6c!v#2!#sU&2YO1S6d!$gK0QQ6c!v#,Y!v#$!sI'2Y!v#Ae!v#'e!$gQ'6f!v#-f!$gQ2!$bz8S6geQ6g!#wn$1!$x~$QQ1k!%4P$!$c/'6h!#s{27!|I$f7!|T%S6iQ14f8!yz$S6j!y}-!$c/,!$f}2!$yw&O3O2S6k!#vx+!$$F$6l!%4i%6m!w0/!$z`$!vT&6k!vT$!sP+nQ6k!vW?O1Q2C!#6_&fH!#u&5b!wP$!ts$5!ts&H!ts,oQ4iO2S6p!t`0H!t`/oQ1xQ!#y+$O2S6qQ6o!x9Ar!x9'r!x9'!x6-r!x6/!$bKB6!w[%6!$t2$S6s!wi$Q2!s3$!#t>':Q2:!uy$fG!u~26p!tY&!uk'!t]3!s>0!$bJ&!#Jz&2of!$L@&!s8'wffO!$^t-Q2{fgO!$^o-Q2}!#vG$!$\P,0!#vD$!$[|,1!#vA$!sn,32!#v>$!sn,33fl!#M%%!s8'6fm!#Lv%!s8'8!#v5$!t:-9!#v2$:!#H111ZfpO!#K=&!s@03<fqO!#K|&!s@1=!$^l&!s@4>!#v>,!#I_3?!#v>%!#u<9!sC>B!sC'!#u<8!sC>E!sC'!#u<8!sC>I!sC'!#u<8!t|/!s@/L!s@-O!#Kx1!#Ec&M!#xz%!s5&N!$]v&!#KR+!$\n+!s2%Q!$]%&!s\&z!#u~%Q!$],'!$\C/Q3P!$],,!s2$Q!$\>5zO!$\>0Q3Q!#u~%!#u#${O!$[O3Q3U!#v/%!$[r$|!sI7V!$]#$!tK$!s2$!$[#2Q3X!#v8%14!s2&!sI5Yp!$\[/!s5'Q!$[@-!#fP%!#v/%!wN%!s8$B!#t[6CO!$[64!#tX+C!v+&3^Q1hp+01D!#bq,b!#bt+D!#bt1!%Bi$6ufu!tf%eQ12fp!#6Q$!sF+O3O2!$9i/!s<$fp!sY%!#c4,!s>%!sq&!#c10!sA,!#{+$6!#[:/6!#Yv'6weQ6!#[:06!#Yv'6xeQ6!#[:06!#Yv'6yeQ6!#[:06!#Y<+zeQ6!#[:0!tB-{eQ6!#[:0!tB-|eQ6!#[:0!tB-}eQ6!#[:06!#[:'6~eQ6!#[:06!#[:'70eQ7!#[:0!t|,71eQ7!#[:06!#[:'72eQ72efB!}r01Z!sI$!#Yz&73eQ7!#[966!#Zl,74eQ7!#[96!sK05eQ7!#[96!t=06eQ7!#[996!#[9?!sD?B!sD+!#[98!sD?E!sD+!#[98!sD?I!sD+!#[986!#[9<6!#[9=77eQ7!#[906vO1S78O2S79eQ7!#[90!sC%:O2S7;eQ7!#[93!sF%!#[9%7<Q7!#K%$7=eQ7!#[9,78Q7!#[9'7>eQ7!#[93!sp%!#[9%7!#[9'7@eQ7@!#u86BQ6u!#u8$BQ6u!#u817A!#4~&fuQ7AO3S7BeQ7B!#u8:yp+01FO!#5T&HO1fyQ5ofqfrfu!#u+>Q!#8^,!u:&CO1O2S7DeQ7D!#\w2!sH%!#\J%7!#\J'7FeQ7F!#\w2!sS%G!sS&G!sS+HeQ7H!#\w2!sS%!#\J%7!#\J'7JeQ7J!#\w2!sS%!#\J%7K!sS+LeQ7L!#\w2!sS%M!sS&M!#\w&7NeQ7N!#\w/!sP%OO2S7PeQ7P!#\w+7O!#\w3p+01E!#8p8E!#8p1!%Nr$7QfvO!#8p+q!#8p+E!#HF'7R!#8s/!s_&SfqO!#8v2!sA$fvO2S7T!#8y4!sD+O1S7U!|K$!#^^/7VeQ7V!#^^/!xf'WeQ7W!#^^~!#^^~!#^^~!#^^}6sQ!#K}'!$H-$!%<o3!%PX&!#?//!s9%!#YA$O1!#L]&Q1hfG!#LX&m!#N3&m!#VG&!#N3,m!#VD-!#S=77XeQ7X!$H'&D!#Of%S7Y!#S-%!$J82!#Rd%!#Ot5O!$J3-fI!#QH8a!ui&6!ui&I!|$,ZQ2dO2S7[Q7Z!#6+2\!u[&7\!$J`4!s:+!#Ph>6iQ!#T{'2CQ2CO3S7]Q13fH!u#27[!#PI+!tl$f;O2S7^!}:1!sA,O1S7_!tH%!#@T'2o!#P=$vO3S7`!s;'w!#P@$zO3S7a!s;'{!#PC$|O3S7b!s;'}!#PF$~O3S7c!#4B&0!#PI$!sz$d!s;'1!#PL$!sz$e!s;'2!$Gd$!sz$f!s;'3!#PR$5O3S7g!s;'6fn!#BK'h!s;'8fo!tL+i!s;'9!$Gd$:O3S7!vg'!#B4&!#PV&!sX$k!sC03<!#PY,S7l!sC1=!%0E,S7m!sC1>!$Gt&!s}$n!#Al4!#M{%!#P|9!sC>B!sC'!#P|8!sC>E!sC'!#P|8!sC>I!sC'!#P|8!t|/!s@/L!s@-O!#Ac3o!#8+&M!#Pp$S7p!s8'N!#P]$S7q!#AF-!%-a&4!s2&!$Gt'O2S7r!sM$z!%-^%!$G}'!#AK%s!#AD-!$H&,!s2$!#AD'tQ!#?V,f{!#N0$S7u!#?K-!#Pn,Q!#Pn,S7v!#?D-!#Pq%!#Q<$}!sL-w!#?=-!#Pt,V!#Pt,S7x!#?6-p!#Pw/!s5'!sR+y!#?5-p!$H-/!s5'!#?;'z!sO'!#Q<&O2S7!$P]'!%,x&!#QQ4D!#=61|!sn']!#PT/2S7}!#QW+!#?e,7RQ1xQ!#>h'7TO2Q!#>7$S7~!#P5-7~!#3+&80eQ80!#P5/!sC%zO3S81eQ81!#P5/!sC%|O3S82eQ82!#P5/!sC%~O3S83eQ83!#P5/!tB-4eQ84!#P5/!tB-5eQ85!#P5/!tB-6eQ86!#P5/!sC$35O3S87eQ87!#P5/!sC%7O3S88eQ88!#P5/!t|-9eQ89!#P5/!s`%:O3S8:eQ8:!#P557~!{`'3S8;eQ8;!#P55!sK'!un$<eQ8<!#P55!sK0=eQ8=!#P55!t=0>eQ8>!#P58!sN&!#P59!sD?B!sD+!#P58!sD?E!sD+!#P58!sD?I!sD+!#P58!u&0!sA/L!sA/!#5P38?eQ8?!#P5/7~O1S8@O2S8AeQ8A!#P5/!sC%BO2S8CeQ8C!#P52!sF%!&&E%8DQ8@!t5%EeQ8E!#P5+8@Q8B!#5h&8FeQ8F!#P52!sp%!$&N%8G!#5o&8HeQ8H!#P56CQ7Q!#P5$CQ7Q!#A/18IO!#P5&vQ8IO3S8JeQ8J!#P5:zp+01GO!#48&IO1fz!#Km+!#@B$qfrfv!$FG?8KQ!#7l,!uI&LO1O2S8MeQ8M!#PD2!sH%N!#7U$8N!#7Q&8OeQ8O!#PD2!sS%P!sS&P!sS+QeQ8Q!#PD2!sS%R!vm&R!#7Y&8SeQ8S!#PD2!sS%T!sS&T!sS+UeQ8U!#PD2!sS%!#|3%8V!#8/&8WeQ8W!#PD/!sP%XO2S8YeQ8Y!#PD+8X!#PD7F!#PD/3!#Fr&r!#Ow+!#I`'S8ZQ1xQ!%=`'3cO2Q!%=/$!#9#08[eQ8[!#O7/!wY'\eQ8\!#O7~!#O7~!#O7~!#O7~!#Jn,1;Q6nO!#w676q!#N\&q!#ui5q!#uiBS8]eQ8]e!t=&!#Kw9ZQ7^O2Q!#KL,7`Q7aQ7bQ7cQ7dQ7eQ7fQ7gQ7hQ7iQ7jQ7kQ7lQ7mQ7nQ7oQ7pQ7qQ7rQ7sQ7tQ7uQ7vQ7wQ7xQ7yQ7zQ7{Q7|Q!#@%67R!#?r/8^!#?r-8^!#>V'_eQ8_!#?r/!sC%zO3S8`eQ8`!#?r/!sC%|O3S8aeQ8a!#?r/!sC%~O3S8beQ8b!#?r/!tB-ceQ8c!#?r/!tB-deQ8d!#?r/!tB-eeQ8e!#?r/!sC$!#?r$feQ8f!#?r/!sC%7O3S8geQ8g!#?r/!t|-heQ8h!#?r/!s`%:O3S8ieQ8i!#?r58^!#>[,jeQ8j!#?r5!sK'!un$keQ8k!#?r5!sK0leQ8l!#?r5!t=0meQ8m!#?r8!sN&!#?r9!sD?B!sD+!#?r8!sD?E!sD+!#?r8!sD?I!sD+!#?r8!u&0!sA/L!sA/O!#?r3neQ8n!#?r/8^O1S8oO2S8peQ8p!#?r/!sC%qO2S8reQ8r!#?r2!sF%s!#:7%sQ8o!t5%teQ8t!#?r,oQ8q!#?r'ueQ8u!#?r2!sp%!%BK%8v!#?r'weQ!s&$!#=}0!sT%!$pj$8yeQ8y!#=}2!sH%z!#=P%z!#=P'{eQ8{!#=}2!sS%|!sS&|!sS+}eQ8}!#=}2!sS%!&7Y%8~!#=P&90eQ90!#=}2!sS$91!sS%9!#O,'92eQ92!#=}2!sS%3!sS&3!#=}&94eQ94!#=}/!sP%5O2S96eQ96!#=}+95!#=}?8Z!#=M<97eQ97!#=M0!w%%98eQ98!#=M~!#=M~!#=M~!#=M~!#=M1k!#=M9!%&c&6o!#=M5o!#=MC99eQ99e!$E8hfC!$<S/6h!#nL&!&?E%f0Q!&?<$S9:!#g_%9:O1S9;f0!u0%!$7G,C!$7G,9:Q1xQ!sM+9:!#KC,1!$7D/101S9<!v2&9<!%}\&S9=!v5,9=!s=&!$<W$5O4O3S9>!}/&>fAO!$'[&!uZ7D!$?/4!#h[$!$?'/L!$?'&LO1S9?f1!uV-7Y!sI'xQ!sA+2L!uJA@!uJ'@!&El'9A!uJ-A!&Eb2O3Q1rO!$DlDfE!uG02\!tk$P!u6'PO1S9B!$Iw2!%{]&!$A?&P!uB$!sM'2P!uBAC!uB'C!$I{'9D!uB-D!$I{2S9!&Tm,22!w_,!s>$!$D@=fF!wt6F!wt4S!ud'SO1S9F!$Ij/4k!sI'xQ!sA+2S!uXAG!uX'G!$Ib'9H!uX-H!$Ib4!}U9IeQ9Iei2e1r!}F$e01021112101i2f5bytes!}R$fi2g2n0pB012gf0O1i2h1nn10212d!s_-81112!%Iu$d!s+$ei2i3!%IW&i!~@7LQ1S!vZ$OQ!&<,$!w#&f=Q15O4!&,g5<!&,g/>!$Hb+>!&KP$!&@-0>!#zC,f>O1O1S9J!#Vy'f<Q9JO2!s,$!#Vs19K!vy%LO1!w4$LO1Q9KO4S9MO4O2Q9L!&-L-=!#{`'f=!t@&NQ1O!si%NQ!&Sl19N!s{&!s-$OO4Q1g!s3$!z0$!&-|-1!&C#c?!uw/?!uw%O!uw,=Q9OO2!s,$!uw3P!u4%Q!tz&QO1Q9PO4S9R!}g/!&CI3!sE%!&0//!{+6S!{+'S!s}%!t9$T!{,-T!s>'!#4r$9P!&CLHS9U!#6k%U!#uy&4!z,69K!z,2>!z,;=!z,0?!z,,?!z,$9R!x|%Q!x|/>Q1bQ9L!xe&9M!xM$L!xMx@!xM/@!xM%V!xM,>Q9VO2!s,$!xM3!#D^%X!xM&XO1Q9WO4S9Y!xMAY!xMG!$W7&9Z!s}%!t9$!$W8,9[!s>'!xM&W!&R|I9!&dU<!xJ+P!xJ2?!xJ;>!xJ0@!xJ,@!xJ%Y!xJ%X!xJ/?!xJ$Q!xJ'R!xJ$Q!xJxA!xJ/A!xJ%\!xJ,?Q9\O2!s,$!xJ3]!w7%^!xJ&^O1Q9]O4S9_!xJA_!xJG`!xJ'`!s}%!t9$a!xJ-a!s>'!xJ&]!&SLG9b!#<v+9O!#<v,b!#<v6!x[+W!x[2@!x[;?!x[0A!x[,A!x[%_!x[%^!x[/@!x[$X!x['Y!x[$X!x[x!&f'&c!xO,@Q1cO!uH$c!xO3c!w<%!&f+%!s-$9cO4S9e!xOAe!xOGf!xO'f!s}%!t9$g!xO-g!s>'!xO&c!&ShJ!#?m4e!#>S68!#MP$O3O3S9!%0a%9h!#7v68!#M|$O3!~yA8!#NM$O3S9i!y|:i!y|78!#O/$!&pf$!u36f5f1f0O3!#M{-!%f,$!v-$!ut%12!s/&i2j1!#R5$j!#NH$!sQ=pB212ji2k2H!%\^$ki2l1!#Rl$!%[-$h!s+$!#Br$3o").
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
Proof. ltac2:(KReplay.run1z (kr_t_DeflateTaintLz ()) [] "##2jp%1p'2g0000g002^S10g003<f1O1g01UcS11Q!s:$U5g00Z9S12Q!s%Lg00USO1!s$AS13!t0%=2S14!s1$1iWS15!s1%jeS16g01l>S17f0!te$13S18f3O1f0f0O4f2O3g00>FS19!s[%l^S1:g01m<S1;g004mS1<f2O2g00>fS1=f2Q13O!s7$1mYS1>Q13Q!tA$Q!t$&2O3S1?O2Q1?n010!s#$20000O3i201zpB0120g01niQ17Q13O1S1@Q18f2O1Q13f1Q13g01WSS1A!td$20IQ1@O1O2Q!vs$Q!uo'4QS1BQ13f0O2!s}+YUg01Z5S1CO1g00_LQ!s0%1[]Q1!u}%\;!s0'_Gg01]=S1D!s8']hg01^GS1EQ1Eg01^gS1Fg01_k!v@%cF!tP%O2S1Gg01a9Q1GO4g01a`O7g01f;Q!st&Q1F!vF$f]f0f2Q1AQ19g01gOS1HO2Q14!s6&of0f2O2Q1HO3dg01h[!t1$<f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q!v0$!to$f0i247__arith!sD$4g00oe!ws&2O1O2g020if2f0O2O6O7g00_lS1If2O1g022>!sA'!t|$0!xX+g023Vg024kf2Q16Q17g00enS1J!s}$1g012G!x?%!s8$Q!sy%O4O2S1K!sX%!s:'1Q18Q1K!sK+!sR-O1f1O3Q!z\$Q1:Q1;!v5%2Q1=!y>$O!vV$!zC1!s\&S1LO2Q1L!zC1S1MO3S1NeQ!s&$!uK36@!ta%!tE%MO3ei251I!ys$5i261i!s1$6i271s!s1$7o").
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintLz ()) [] "#/$ip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g002^S10p-0pB1000Q!s2=g00>FS11Q11g0000S12Q12!s?$27TS13f8f7f6f5f4f3f2f1O8g003<S14f3O1Q!s,'0g01HSS15f0g028iS16f6O1O2f=f1O1!t>%i201ipB1120g00=2S17Q10f4g00=iS18g00U5S19g00Z9S1:Q!s%Og00USS1;O1O1S1<O1S1=O1!s$=S1>g00\1S1?g01A[S1@f6O1g01C3S1A!u4%O2O3g004QS1Bf:Q1@f7O1O2g02:<f8f4O2Q1Bg004mS1CQ1@f8!sE&;Qf9f5!sE$Q1CQ1Af9!s@&<hf:f6!s@&?Q1@f:O1Q1Af:O1O2Q1>!sL$>=f;f7O2g008<S1D!sn%g01DLS1Ef;!sR%BQ!s2%Q1@!s9%!sb$?SfBfAf@f?g02@lS1Ff?Q18Q1@f<O1Q19Q!vD$2S1GO2S1Hf>f=f<f;f9g02AIS1If?Q1G!sr$AkS1JQ1DQ15!s;&Q!w{$Q1HQ1GO3O2Q!tk&Gf?!sC-f?O3O2O2Q1Ff@!tK&=!tK/O2!zH%!sU$!zH%2BES1Kg01Z5S1Lg02BeS1Mg02CQS1N!sI%D:S1O!s1&c!s-%ED!uF+Pg02EbS1Q!s@%FKS1Rg02FjS1S!sH%TO3Q!sE$Q1SO2S1UO3S1Vg02GIS1WO2Q1KQ1LQ1MQ!t@$!sR'R!s%$S!yN%XO2S1YQ1VO3Q1WO2g01YUS1ZQ1LO1O3S1[!yK$_LS1\!s:$g01ZaS1]!sq$]!|;%[?S1^Q10f3O2S1_f2g01[]S1`Q10O1O4f1Q!s2+g01\;S1a!s5$g01\YS1bg01]=S1c!s;']hS1dg01^GS1eQ1eg01^gS1fg02H5S1gQ!sQ&Q1dQ!sG$Q1fg01bbS1h!sB:_GS1i!sB;kS1j!uA%`VS1k!uR$;O2S1lg02HYS1mg01eXS1n!sA$!sG%<O2S1og01cFS1p!s9$!zL,qO3S1r!ue$a`S1sO7Q!tM9Q!tH$!sz':!sg+tg01e1S1uQ1rO4Q1sO7O7Q!uU<ciS1v!sB7f5O6!tIBtQ1uQ1l!t4&S1wO7O7g01b@S1xQ1eO1!sgBlg01a9S1yQ1t!sl+zO8g01f;!s_,fO2S1{g01f]f0!y;$WSS1|Q11g01gOS1}O2S1~!}-$!s9$of0f!|k$}O3dg01h[!t=$Cf1O3O4S20i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__p!sP%7!~9/Q!#3I'0Q18f2!xc-21!#3;&f1Q21!#3W%f3!s:'f0O3S22!#36$Bf1f2O2!#9C$pB1124!s+$5!s+$6!s+$7f0Q1B!#3x%?!#5E/23fBO2!s>&f1fBf2O5i287__arith!ug$8i292z3!s2$9i2:2H!s2%:O;Q13!#6W$Q!#62+O8g02I@S24fC!#6t&!sB&:O9!u<$2g02JWS25f=O1Q25f<O1O3g02KlS26g00AeS27g00;^S28f>O1Q28f=O1g02LHS29Q27Q28!s|$0Q12Q1|!s8&0O1O2i2;1s!w:$;O6O4Q17!sD&!t<$!sv$O3g01UcS2:!sA&?O1Q27!wZ$!yN%08WS2;!t'$!#>I%@eS2<!s7%O2S2=g00@HS2>g00:FS2?Q28f@O1O1Q1CO2g00AES2@!sW%f@Q1}O4S2AQ!sj&0Q!sh$94S2Bf@g02MgS2C!#;F%@!#;F$@O1O2O1f>O3Q!sp'!s%$2g01m<S2Dg02O9S2E!s^$Ag02POS2Ff1!s6%f1O1f0O2O2S2GO1Q1EQ2GO1S2H!#;^%QiS2Ig01l>S2JQ1Eg02SES2KQ2KQ2Gg01iWS2L!#AK$E^S2M!sf$!ya%!s1%2HO2S2NO3O2S2Og02T[S2PQ!s1$V0S2QQ2OO1Q!sk$Q2M!s4%1?Q2N!#;?,3!se%R!v[$2RQ2NO3Q2Gn010!s#$20100g02WES2SO4S2Ti2<1xi2=1nn200112<00012112;12=!s_-001O3Q!x7-Q2=Q2>Q2?f0!wp&!vy+f?!wk$!wh/Q2Bf?Q!w^+!|L$Af?!w^/T!tPG!{D$WeS2U!#ED'12<!s20!sA>1DQ10fHf0O1f2!#Dk->1p!sI$>!sI%!#3V%6g00=LS2V!uk5Q28fCO1O1S2W!us$S2X!uv,C!zc&Y!uy3C!uy,C!uy%C!uy&A!uyLS2ZO1O2f3!u7,!#Fw$Q13f1f0fFQ1FfE!#4V%B!#4V-O2fDfCQ!uG;B!}'+S2[!uD,B!uD&\!uD3B!uD,!t5$A!sh$2O1f@!uDJS2]O3!t^8f2!yl4A!tV&^!tV3A!tV,A!tV%A!tV%S2_!tYLO3O8O2O2i2?2C'pB012?O2i2@2W!s4%@!sD%A1c!s5$AQ26!yA$!{4&@!#6]$9!s:'f>f1!tt$|!s8&0O1O!#:|$;S2`!#6O&!sB%>!sh%?O!|s$:!s<&@O1!s0$!#6J%!}48Q28!ud$1S2a!x%&bQ!vA8_f?!v%L!t94bQ!#6p0Q2Bf@!w=%f0!#6a-!t2MO3Q!}|_I!}|3!}w7!{Q<D!vQ%c!vQ&d!y|,D!y|&e!ue3D!y|,D!y|%D!uj&B!}rNf!}rAGQ1FfF!}r&C!}r2EfDQ2Z!uJ4XQ!}Q<f2!}L/A!{qR!{k'!{e/B1z!s5$B!{e'A!#<S&?!{e,!#@:$2!{e-A!{e1g!{e/A!#8]&@!{e/!}{$!{e9!#3;$!z`2[Q!~w@B!#=X%1!~oO!z`aJ!z``E!#73'!zZ,E!zZ&h!u_3E!u_,E!vj%EO1O2S2iO1S2jfCO3S2k!um:S2l!up4!zc@HQ1FfG!zc&D!zc2FfEQ2f!uM4dQ!#;T?DO1f2!|[R!zc;!z^%g00?CQ!#5k%g00?eS2m!z1&!s<%3Q2bO2Q2[!tr$!sB+W!sB%!#6t9f1Q2hQ!vP5!sM6!#3H6!wQ&n!wQ<o!zCrM!zC9S2p!zF@f4!z4,H!z4&q!uF3H!x-,H!z4%H!#<f&rfFO3S2s!u^<t!z1QKQ1FfJ!z1&G!z11S2ufIfH!u83!#Ia+fG!u8&v!u83G!u8,!s{$AfG!|F%wO1S2xfEO3S2y!u;<z!xt5!tR<F!tR&{!tR3FQ!t7%!t4<|!{_Kf1!{&'c!{&$S2}g02X?S2!#Tt%Q1}Q1}!yh_!yM3!x`%!w~?!wc%fGfF!u,7S30O2Q1~g02XZS31!t>030fKQ!s:2!{H5L!#6eF!xF%fN!tv7Lf0fJQ1FfI!yv&F!yv232!u7%fE!u9/fJQ2~Q10fK!tO$L!tOBF!tO$M!tO3S33Q13fKfJfIQ1FfH!tR&E!tR/S34O2S35!tS%fDO8S36O2!tK,0!ta$:!s+$>Q2~Q33Q36f?f8O4!s$'!#<76h!#4g-2e!#3t`!#3Y<2q!~>E!}{32v!|]/2{!{]=S37eQ37ei2C2A!v$%Cf0O1g00_3Q2}O1g02Y4!w&&!vd,Q2ifCf8fAQ1IfHQ34O2!#\=+!s6'!|^$35Q34!#h`,34fH!sC-fH!#h`%3!~5$!s%,[Q!#e}%!#er$Q!#em$!u%$8f1Q1_O4Q!#eR%Q1b!#`b8!#`y=g02ZVS3!#BR$t!#c;$g00bXS3!#c@'3;O3S3<Q1yQ!#dD%>O2S3=!#aO%Q!#b1'!tMUQ1lQ1uQ!#e\$3=Q3<O3!s}4!sf@!t_%CO2S3>!tp$!#c|&O8O8Q1{Q20!#b&$!#av$!#am$!xO$4!s+$5!s+$6S3?!w;-BQ1?!#`\$S3@!ue$!#a$&!|i$>Q1?f2f3O2S3AO2O3!#of$!#a4/!#a:7S3B!#LY$HO1!#;9%fFf=fAO5!#`m$!#`g$!#`a%=!|}'0!|o'0Q2k!|},0Q2n!|}$!sM%27Q28!{U'!sP%S3CO1!s<1nO3S3DO1O3Q13!uc$J!#5U$!zV&!#:h$F!#:h$F!xn%Ef0O2!}I&?Q3E!tO-BfFQ2CQ3EO1S3FfDO3S3GO3S3HO2!s$%!v~$0!|F-Q3CQ3D!}@%!uX,3H!s|0EQ!st'I!uY=!t8%J!uY23IO3S3K!uY1M!uY-2w!uF02w!tH-y!}=%!u/-KfJQ!#7d$Q3JQ3KO8!u,,!#5^-z!#5^/|!#BTcO!#IqP!#>P1J!#?|+J!x:%J!x:%LO1S3MfHO3S3N!#>n9!#6hBMQ1FfL!#9\%I!#;02O!vQ$!tg;I!tg,!s`$AfI!#Cw%3Pf!x>$Q!td<!s{<HQ!sc'R!uI=!#A$:0!|r4s!|r0BfGQ!#Ec$!zH>QO3S3S!zH3RO3S3T!zH1P!zH-3L!|h1L!tE,3N!zH4NfMQ!v|&3SQ3T!zH-!t]3NO3S3U!~Z3BfIQ!xj%O3S3V!tf1Q!~c4K!wf%K!yO%W!ty1W!v@0K!~c$WO1S3Xf!}6$Y!u54OfNQ1FfM!yN&J!yN1fLfKQ3UQ3VO8!|m7!x_-3Y!y8>;!{v;!tg%!y5=!}daS!}d`N!{{,N!w;%N!w;%ZO1S3[fLO3S3\!}dZQQ1FfP!w<&M!}d3]!w^$!tg;M!tg,!s`$AfM!}d'^fKO3S3_!}dULQ!sc'`!}dZ!#;12BfL!tw,L!tw%L!tw'afJ!}q$!{s4KQ!sB,!{p/T!}X/Z!{]1Z!}X-\!{I4RfQQ!vp10Q3_!v%,0Q3`O3O8g02[9S3bfNQ3[fLfJQ1IfQ!wi&N!wi/S3c!#E%-QQ!s6%!#^4$F!s6&S3dQ3c!#E3-cfQ!#E3+dfQ!$-m+R!t4&O!t41eO2S3f!sU$?Q!#@4&QO1Q1@fQO1fOfFfJ!#@475Q14!uV-\!w0$!uQ$!wX+!t:$AfO!wX'gfM!ui%RQ3e!uU/!s6'!u-%fQ3e!uK/efR!sC-fR!uK,S!uK&P!uK1hO2S3i!uK2R!uK%RO1fPfGfK!uKF!}X$3gfM!yB%g005KfP!uV,!tE$AfP!uV'jfNQ1IfSQ3h!uT/!s6'!u7%iQ3h!uT/hfS!sC-fS!uT,T!uT&QO!$3h2!uN/S!uN%SO1fQfHfL!uN7g006ffPfLO2O5!tG$!$6y%!#7s/PQ3jfNO3S3kO3S3lO2!to$lfNO2!t~,l!#bC%PO1O1S3m!u3+!s=$!y$-k!|n$1Q18Q3mQ3lO2!uQ'!tN:Q!vx,!ui$!zG$O2O1fOO3S3nO3S3o!tc&ofO!tc/o!tc&Q!tc%p!tc<n!tc-pQ3o!tc%!#9oA2BfR!tj,!y_$!yf$!xd%qfP!#9V=!sx<QQ!s`B!#:8aZ!#:8_U!uf,U!uf%U!wR&SO3S3r!#:2YXQ1FfW!{>&T!{>1fVfU!t^<T!t^,!s]$AfT!wF'sfRO3S3t!#:/TSQ!sc%!#:+W!{$7S!tt,!}M$!}T$!vT$Q!#BZ$u!z}&ufQ!z}-!#9Q+tO3S3v!{3&T!{3%w!{3<t!{3-wQ3v!{3-!s{/rO3S3x!s{&U!s{%y!s{<r!s{-yQ3x!#RF$!|-CV!up,V!up%V!wf'zfT!|-WUQ!s`B!|-b^!|-`Y!uf,Y!uf%Y!uf'{fWO3S3|!|1Z\Q1Ff[!|1&X!|12ZfY!ta<X!ta,!s]$AfX!ta'}fVO3S3~!|1UWQ!sc%!|1XB!|'0W!tn,W!tn%W!|'&U!x;%!z^$WO1O1!z[<~!z[,!sU%X!$3v$;!sG/2O3g02\TS40!vM,0Q3|O3S41g02]ifYQ!wn%!{B,0Q1@Q4!t'$!xB$!s@0A!s@&A!s@2g01EbS42!sE%42!sE42_DS43!sE&3!sE'!sB&`YS44!sB&4!sB%!#E,$!#:0+!td$!#?w-Z!vd,Z!t`%Z!vd&XO3O3S45!u8%Z!u855!sV,!s@-42!s@%42!s@43!s@&3!s@'!s=%4!s=&4!s=%!u#1!#3%<[!u0,[!tX%[!z^&46fY!#3%VZQ!s`B!#3%ac!#3%_^!uf,^!uf%^!wp&\O3S47!~~ZaQ1Ff`!~~&]!~~2_f^!t^<]!t^,!s]$Af]!wF'8f[O3S49!~~U\Q!sc%!#O7Y!{F5\!tt,\!tt%\!vT&Z!#O4%!s@%!{C2!si+49O3S4:!uW,!{Q2:!{Q%]!{Q5!s@$3!s@'!{Q+!s=$4!s=%!}R4!tG/7O3S4;!xX,!tG2;!tG%^!tG5!s@$3!s@'!tG+!s=$4!s=%!|pI_!vZ,_!tV%_!xP'<f]!|pW^Q!s`B!|pbg!|p`b!uf,b!uf%b!yB&`O3S4=!|pZeQ1Ffd!|p&a!|p2cfb!t^<a!t^,!s]$Afa!wF'>f_O3S4?!|pU`Q!sc%!|p^A!|p0`!tt,`!tt%`!vT&^!|p'!s9%!{#1!{O,?O3S4@!{5%a!{55!s@$3!s@'!{5+!s=$4!s=%!|T1!t'0=O3S4A!t'%b!t'5!s@$3!s@'!t'+!s=$4!s=%!|8Gc!uz,c!ug%c!wp'Bfa!|8WbQ!s`B!|8bk!|8`f!uf,f!uf%f!xb&dO3S4C!|8ZiQ1Ffh!|8&e!|82gff!t^<e!t^,!s]$Afe!wF'DfcO3S4E!|8UdQ!sc%!|8]!zH/!sw$!tt+d!tt%d!vT&b!|8&42!s9$!zc1!{3,EO3S4F!zq%e!zq2!s=$4!s=%!{t0!sg/CO3S4G!sg%f!sg2!s=$4!s='!{XCg!uB,g!uB%g!w8'Hfe!{XWfQ!s`B!{Xbo!{X`j!uf,j!uf%j!uf'IfhO3S4J!{[ZmQ1Ffl!{[&i!{[2kfj!ta<i!ta,!s]$Afi!ta'KfgO3S4L!{[UhQ!sc%!{[^3!{[0h!tt,h!tt%h!{[&f!{['3!s9$!zJ-!zo,L!sH%4!uQ$3g02b4fjQ!w9%!#:,&E!sV-J!#9g$E!wd$3Q2Bfk!tN,k!tN%k!tN&iO3!ut+O2S4M!v&,!t$%!#Om&f0O3S4N!#Q4/l!s},m!s}%m!s}&kO!#x/%!#mv2f1O3O1S4O!#mW2m!sr,n!sr%n!sr&lO!#ml3v!#v^3p!sZ%pO1O2S4P!#n#/4P!u<,3O!#m~2tfsQ1Ffr!z;&o!z;2qfp!u3,2O3S4Q!u-0n!u-,!sa$Afo!u-&m!u-$8!#it-!tM$1S4R!u2'!#^%+f4O3S4S!#]b$4Sfo!#=f$!#UE+f5O!#T~&r!#T~=f6!#T}2s!#T}/!sF$2!yO,!#JH+f7!#J%&t!zH-!#@w,f8!#@X&u!zi/!#8-+f9!#7g&v!sG/!{r,f:!{S'w!{S9f;!{R'x!tR/!{D,f<!{C'y!#7JDf=!#7$Ty!x>,z!uc%z!x>&x!#7={p+01C!#7@[f@!#6sXp+01AQ1Fp+01!$|g&|!{d2~f}!tB9!#HCU{!vx,!t5$Af|!vx&z!#6iUi2D4Eins!uI$Di2E3Eb!s3%Ei2F3Elv!s3$Fi2G3Ehw!s3$Gi2H3Elk!s3$Hi2I3Es!sZ%Ii2J2L3!s2$Ji2K2L2!s2$Ki2L2L1!s2$Li2M3I1'!s3$Mi2N2R!s?%Ni2O3Est!s3$Oi2P2En!s2$Pf!$q<$!$/<4!$Jd$!$td$!~W$T!#6W/oQ2CQ4PO1fn!#6G:!sj,2f1O4!#3^$U!#6T2p!w:,q!w:%q!w:&o!#6T4y!#6T3s!sZ%s!#6T$V!#6T0V!uF64f3O4S4W!#6d3wfvQ1Ffu!y~&r!y~2tfs!uP63f2!v<%X!uK0q!uK,!sn$Afr!uK&p!#6q4Q!t[$1S4Y!#6r4!t8,5f4!t8%Z!#7#%Zfr!#7#2!sT,6f5O4!#74'u!#e4>!sZ+7f6O4S4[!#7D2v!#eC0!sG$!#7E7!sq,8f7!x_%Q1@!#6G/!#QK/!sT'9f8!sT'A!#6T/!#Hg/!sT':f9!sT&42!#6a&!#@`4!sT';f:!sT'3fz!#@N9!sT+<f;!sT'4f{!#8-8!sT,=f<!u-'Ef|!#@X&|!xj,}!uI%}!xj&{O3Q!#@M<!s~,@f?!x'$4N!|eAAf@!t|'O!|4-p+01I!|73p+01!$r_$!s0&O2S4\!|=1\!tZ6CfB!z5%]!|=1p+01Gp+01F!#7F%!$r]%p+01!$r`1p+01D!tD$!u:6BfA!ub%QO8Q!#?\%!#;t1!sQ%1!s%$2Q2DQ!${{&Q2FfD!s1%fDO1fCO2O2S4^!wW$Q4^O1S4_!|2$2IQ2J!x3$KQ2KQ4^!$zu+!sU%8Q1@!s1%4_O2S4`O3O2S4aQ2PQ4aQ2QQ4a!${S-!s4$1?Q4`!u`-3!s[%b!|>$4bQ4`O3Q4^!$YC,100Q2S!}P%!#>L64!#=U}L!#=UQ!w=@G!w=&GO1fF!w=%c!w=&cO1S4d!w=8c!v_-c!w=,cO1Q4dO2S4e!v`%f!w=$f!w=$f!w=0f!w=&e!w=5g!w=%gQ4eO3Q4c!w=6S4h!#?XEJ!{8&I!{8,F!{85H!{h$!vNKF!vN&FO1fE!vN%i!vN&iO1S4j!vN8i!up-i!vN,iO1Q4jO2S4k!uq%l!vN$l!vN$l!vN0l!vN&k!vN5m!vN%mQ4kO3Q4i!ze:V!ze66!#ABUQ3I2!#@#$Q!#?y$!#?r$!#?l74]Q4T!#5R@DfC!#5R&U!#5R1L!#5R6F!#5R'!$Q\$4n!#5R0n!#5R5FfE!t2$!#5O3!#6a$!y=&H!y=,E!y=5!#5z%!u75EfD!#5O$XO8Q4Yg02cRS4o!tF$!uB$!#5_'SQ2SO3S4p!~`cP!~`H!z~8K!z~&KO1fJO2S4qO2S4r!{%&rO1S4s!{%8r!zK-r!{%,rO1Q4sO2S4t!zL%u!{%$u!{%$u!{%0u!{%&t!{%5!#@$$4vQ4tO3Q4r!{%1!~GDN!x0&M!x0,!$K,/S4wO2S4x!yk$p+01K!v;9J!v;&JO1fIO2S4yO2S4z!v;&zO1S4{!v;8z!u]-z!v;,zO1Q4{O2S4|!u^%}!v;$}!v;$}!v;0}!v;&|!v;5~!v;%~Q4|O3Q4z!v;1S50!uC98!uC&8!$uv%2S51!u@%51O1S52!u@75!tb-!sU%!u@$!s1$5!sj$!tc%54Q2PQ54Q2QQ54!u@/!s4$1?Q53!u@455!u@$55Q53O3Q51!xU2!#3y;R2n!s6%RQ2~Q!|Ne!$YZ9S56!|Q25!z:EM!z:&L!z:,!$Xi257!z2$!zU$!wr9I!wr&IO1fHO2S58O2S59!wu&9O1S5:!wu89!w?-9!wu,9O1Q5:O2S5;!w@%<!wu$<!wu$<!wu0<!wu&;!wu5=!wu%=Q5;O3Q59!z73>!uC97!uC&7!uC%O2S5?!u@&?O1S5@!u@8?!tb-?!u@,?O1Q5@O2S5A!tc%B!u@$B!u@$B!u@0B!u@&A!u@5C!u@%CQ5AO3Q5?!z7GQ1|!#7\$O2!#:1+N!#:16!$z`$!s0&O2S5D!#:1/5DfG!#9q0!zT-0!z,,FQ42!yU+?!t,,I!t,+I!zL$!$e9%S5Eg02cnf1!sa,J!sa&!#5Y+A!s0&!sX%FO2g02dUS5GQ15f1Q5F!#Q/$5Ff!sI$Q!s?%2!sy,K!sy/K!sy+!$[d$5!zk$I!sj&I!%Nb$!vG$R!%_$$!vG1L!se+L!se%Jf3!vG%3!vG$JfK!vG'f0!s=&!tV'LO1Q5JO2S5K!u;$e5p+01Sf4!t55M!t5+M!t5%L!%]j$5f4!t5$LfL!va'Mp+01Gf4Q1I!t6&MO1Q5LO2S5N!$O%'!sA2!#PY&F!sY4OQ5LO!$Bb+5L!sH,!s]+5O!s;-3!tU%P!ss,N!w6/N!u@+N!x1'!%ZY$!t|'O!yB2O!sW+O!yB$NO2S5RO2S5S!uD3OO1Q5R!uD5!s>'S5TQ5R!uD/R!sH,!uD,T!s;-!uD&U!ss,P!tn2P!tn+P!tn$O!sX%V!uK%p+01T!#6F+!$RW/S5WO2S5X!u=+!sS%5W!u8-!s9,S5YQ5W!u3/W!sC$!u-,Y!s6%!u%&Z!sd&U!tL,RO!#7l1!%Vr$!s%%!%^U$!$wJ1!$w@$!%]v&S5\!$wH^Q1lQ1m!%Y>,5]!$uq'5]!$u:H!t|'5f0f!wy$5!%Vj:f0f5f;f7O!%Un$8i2S2z6!s2$Si2T2H!s2%Ti2U2z!$V`$Ui2V2H!s2%Vi2W2z4!s2$Wi2X2H!s2%X!}'&6p!{k'eO2O3i2Y1l!tq$Y!#6N$BQ5Kf3!~6%Op!~6+5MQ5NQ5PQ!{\%5SQ5UQ!yC%5XQ5ZQ!wZ$!%Z30!s%2!%d#=!s%+XO1S5^O1S5_O1S5`O1S5aO1S5bO2S5c!sb'O!s+$P!sk&5aO2S5dO3S5e!t+05`O2S5fQ1UO3O3S5gO3S5hQ1!zT$i!t`<5b!{L%j!s?&!s|+5f!t#'_O2S5k!s|%lO!%e}$S5m!sy&!s/,!t34!s{,cQ5l!#fc$!sb$n!sY'!s/=1MQ5gQ!%gl6!s|,k!uc$S5o!t#+p!sS=!uN/!se+!v^/^O2S5qQ!}S$!s$&!s|&r!tk'r!ua3!t?+!s/,i!}\'!sm,!s$9!%&H2!s+/^Q10f5O2S5sf4!s;08O2S5tf8!~O,O4f2Q!%ia/!sp/!s>%f8!se&6O2S5uO4f3!t?67O2S5v!t&/!t61!%+&E!%j87!%g\9!%h_F3:Q1:Q!%+K&1S5w!zm%xQ1mQ!%+v$!%+|%lQ1tO3S5yQ1oO3S5z!%'_'!t4H3:Q1<O1S5{!t/%|Q1uQ!sk+!%ip;!t+A5zQ1yQ5x!tYH!tA&!sS'!tC%!%-jA!w5m!vp%5y!vTN1!wb+!we,}O1S5~!va$60!uF$y!vaby!vaN!tA&!vaP!svCyQ3;!%3Af3;!w#$|!%45goQ1y!wL'=O2S61!s}K!wIV!%4X%o!t1+!%rF8:O6S62!tQDg01dMS63!wTV1Q1uQ3>!xL'6S64!t;,!yr\!xM-!x-F!~p,O8!s$/!%7bLi2Z4__x!s:%Zi2[4__x!sB%[i2\4__x6!s4$\i2]4__x7!s4$]i2^4__x8!s4$^!s+$7!#?j?!$rg&5!#G1$!#Bk$f3O2S65!#Eg&f6Q65!#F-,65f!sB-f5O3S66O!#Mv$!su&6Q3@!sI+8Q3@!se-3@!&&l$!sB%!$0W%2Q1Bf9!#Lz&5f9!s8%7f!%,#&BQ1Cf8O2S67f=!se+:Q1CO3g01i:S68!#Dj$S69!#N4'!sg%S6:!sw%5f9Q1?Q6:f:!#M|$!#ED'!s+G!%uT6Z!s+$[!s+$\!s+$]!s+$^!s+$!%ur$fS!#I&$2f5f3!#KC%TO1!#{@$!s3&O1fSf;!#KF%TO1!#I_%TO1f4f6f7f:fMfNf~O@!$vA,S!#Fw$!#Fq$!#Fk$!#Fe$!#F_$O3!#FF+!#jh%;00021112Y!s'$!sN$;!xw%p+01!%0?-5H!#V$0HfJO!$$[01O1ei2_2Hi!s7$_!#V?'Q5E!#]X30g02eif1p+01Np+01MQ!#\j-fIf7Q58f3O:Q13!sM<Q59!#Ze$58O2O8g02gJS6;fJQ4y!#Nc%MQ4wO2S6<!#NL/!s<%!#li&xQ4w!zP-4w!sI$!sF-!s6%!#N?$6=!#N?%N!#N?+KO!#Oe-6>O2S6?!#If6!#E@1!#D}&5qQ1Y!#Dl'!#HG3!#IE&5fO3S6@!s[-!sF%T!#FS$6A!si-!#E#+!#DcC4O2S6Bf4!#CJ,!#DL,S6C!#DO+_!sL/O4!#PDcu!#:0%5}O2S6D!#6#%S6E!#;2`tQ1yQ!#;#'S6F!#;&}!#RT'6G!#;,:6O6S6H!#<XD!#::-b!t_[!vd+!%J}H!s[%!#BQ+!#:<U!#:4$!#9T$S6I!{[47Q10f0f!%Jd$f2!#7|$!#7j&3O2!#8N,6!%b5$!#7b+J!sM&6O2S6K!s3%Q1?f5!s8%L!#7ZE!#7N<7S6M!#79$!#py$O2!#7'+MO1O1S6N!#`,+fLQ!%8l$fCfFfGfwp+01CO:!#7$,!#6h%Q6<Q6=Q!~a9!~j;!#Tk&5d!~|,!~0%!~u:!sX6f!~y4Y!~y&O!#PQ+!~}G6Bf2Q5u!#P&35vf5!#3,,3!~kmt!~k-wO2S6P!#EuI!#32a3;!#G>+5{O2S6Q!#G>a!~b99O6S6R!tZH!#G\&!urF!#G9VQ!#G91!v]a9!sz$DQ6PO3S6SQ1yQ!%Y-io!%Y-/6S!%Y-Q!#U:'3<O3!te0!#HTZ!#5>,[!s+$\!s+$]!#5P&T!~J=7Q10f1!#GB$UQ6UQ1Bf4!#FK%f:Q1B!#5#$O2Q69!#F%%9f:O2!%Z8-9Q1!%Z8&:f;O2O!%Z5&?f7Q1?f8f9!#G`$>!#FG}7S6Vf!%\-$CfLO2Q!#5x-!#o;+p+01K!#6/'Q!%H'$fCfD!#68+Bp+01FO?!#6=4fE!%@+$4zO1Q6;f9Q4q!#CT%NQ6!v/$!#CQ,!s9'7!zG$?Q6>!#Kb->!sI$!sF-!s6%!#K&%Fp+01O!#CN+LO!#jg06W!s[$IQ!#8v&M!sL%!#8v,N!$EO$!#o`&fMQ!%LJ$fDfGfHfxp+01D!#8s724f3p+01P!tS%!ti%!t/%fKf9f5!&?f&Q25fKO1Q25f9!$C8$!&/z&!t~$!&Q7$!&/z'Lf:f0Q!&/b2:!sP%L!sf%!&/b&!wb$!%aD&0Q!#{S$!u<$O2S6X!yc+012B!wH&P!vL,!%N$/S6Y!w_2PQ!s9%!#oX,!s9%S6ZQ6Y!wl/Y!sC$!wl,Z!s6%!wl/Q!tF,N!wl3[!s[$TQ!zY-O!wj/P!wj-P!ze+P!ze%NfOQ!%FY$Q!%Fg$!za$IfJfzp+01Ep+01I!ze7Q!&Tc$f0O!#n0$:i2`3EQC!s3$`f4!%H1%F!z~$O2O1Q24f4!uB$!v&&Wp!#LE'!w}$6!x`/L!x`%:!x`/!|\&Af;!x`,AfMf;f0Q!&+]2!$}v%M!x`/!xK$Q10!$,lbW!$7<EFQ42!$&T3!yw$RO1fQO2S6\Q1E!%E4%!$&D+f!&B7%!&C]$FfRQ6\O2S6]!$%v'!%En$8Q!%Ex&!sj&S6^O3S6_O2S6`Q2PQ6`Q6_!s\2?Q6^!$&S2Q6^O3Q6]!$+c16!$GV%1@Q!s1%A!s-$!#RR$!$07?U!#wZ%!#U?$!u{9QO1fPO2S6bQ1E!%Iu%!u{-Q!u{1QQ6bO2S6!$Ed+!%JW$!u{$!s0$!sj&S6dO3S6eO2S6f!u{$fQ6e!s\2?Q6d!u{5dO3Q6!$EY2!u24f2!u,%gQ1E!&E1%!u,-?!u,1?Q6gO2S6h!tO,!$/W'!s0%!sj&S6iO3S6jO2S6k!u,$kQ6j!s\2?Q6i!u,5iO3Q6h!$/MF!#4v%!|Z&E!{r%Ef<!|Z,EfNf<!&?8/Ef!&6Q,!|o/!s^%!sl%!|o,E!%U`$!|odX!|o`SO1fRO2S6lQ1E!%Hg%2S6m!wn,!&^H$6n!wq,SQ6lO2S6o!w;,S!wq+!s0$!sp&S6pO3S6qO2S6r!wq$rQ6q!s\2?Q6p!#8j-sO3S6t!ww%pO3Q6o!|{3u!|{,u!|{&u!|{HVQ5[p+01T!}$$Q6a!v236\f!$>?,f2!z_/@!#3c%v!u6,@!ul+@!$?5$S6wO3S6xO2S6y!ug$yQ6x!sW2?Q6w!zZ5wO3Q6v!zZU!%\?%!&eI$!#=p'Of=f2!#=p3=!sP%O!#=p0P!zEhY!$>|96z!zHJTO1fSO2S6{Q1E!%R#%!#35,!%O^$6|!wW,TQ6{O2S6}!v~,T!wW+!s0$!sm&S6~O3S70O2S71Q2PQ71Q70!s\2?Q6~!w\/S7!%PF$6~O3Q6}!zB273!zB+!s1%A!s-$!zBFW!#@3%V!#@3+!{m$!#@3,74p+01U!zh$Q6u!vM&!}J%!}>/A!}>%75!uA,A!uw$f2!}9,76O3S77O2S78!ur$8Q77!sW2?Q76!zP476O3Q75!zPO!#>x%p!#Ar&!yk^!yMHf3!yH$79!yH2!y<179O2S7:Q!xo%;!u{$;Q70Q!xP/7:!xP3<!xP,<!xP&<!xPJ!x/0!#;]6RO2S7=!#6p-7>!xL3SQ7=O2S7?Q6qO2S7@!u/$@Q6qQ!#5u-7?!#<u7!sv5A!sv&A!xk16pO3S7BO2S7C!t0$CQ7B!sI2s!#4S&!t?$A!y%N4o!y%%!#3k&!#Fd$!#s6%P!vk$!&gk$Bf4!yP,fFO6!sQ&>!~|%!s?'O!sY%!s~,Q!s~/R!s~%Q!s~06!se&QO1fG!s~+Q!s~,!#B=%!s~1R!s~&3f;p+01X!xG6!wj$!t?$!x=$DO2!w,&DO2O!#vF$Bf8!t3&RO1fHO6Q13f:!sr$p!#:-4!u8&!sX-QO2S7E!t#%@Q7EO2O8!#7_'p!#3A&!#7bc\!#7b97F!#7bH!uG$O1fVO2S7GQ1E!%Wk%!#7e,W!#Ct0WQ7GO2S7H!z$,W!#4i$3!se+S7IO3S7JO2S7K!zY$KQ7J!sW2?Q7I!#4i4IO3Q7H!~03L!~0,!$HB$!s-$!~0F!$A>&Y!#7Z+V!#7Z2M!y=-!vB;VO1fUO2S7NQ1E!%aB%2S7O!vE,VO1O1S7P!vH,VQ7NO2S7Q!uo,V!#83,!sk$S7RO3S7SO2S7T!vH$TQ7S!sW2?Q7R!#BF,7U!vK'RO3Q7Q!#3L8!ti$!t]/D!t]&V!t+,DO1!sk$S7WO2S7X!tO$XQ7W!sI2!t?1V!#9OTE!{Xg!{:F7Gf3!z|,f3!zw+!zm5!x|&WO1f3O2S7YO3S7ZO2S7[!u}$[Q7Z!zp5Y!zp5Y!zp8\!zp,!%UN$!s-$!zpH!zO?7N!$^:%7]!#Fh3!z#5!{X,f!sZ$^O3S7_O2S7`!uZ$`Q7_!z&5!#SA,S7a!u]'^!z&>!tZ6!y|3!tI$bO2S7c!tI$cQ7b!sI2!t91!y|Ng02hk!}h3!#M5%!z:,O2S7dO2g02iMS7eQ1BQ2EQ7dO2Q15Q7dQ2EO!w0'7dO2O3!~f6!#Fi%!s|&!#@G&11Q!sw+!sT/UO1fT!sT+U!tR%f!t?&f!t?&!#8O`_!#8O:g!|;:f4!#4b'!z,$!#8+0Z!u3,ZO1fY!z&%!#U0,Z!yo/!s3$!sm+2S7iO3S7jO2S7k!xT$kQ7j!sb2?Q7!#U647iO3Q7!#U61S7l!|S,l!|S&l!|SH]!#8E%\!tz,Y!#8E-S7mO2S7np+01[!u6$!v;&3!v;0Y!#7z$o!v>,Y!v>,YO1fXO2S7pO2S7!#Rz,Y!vA/Y!vA+Y!tG%rO3S7sO2S7t!vA$tQ7s!sb2?Q7r!tz/uO3S7v!vG%rO3Q7q!}=7!u2%!t{/GQ!tj%w!t-,GO1!sj$S7xO2S7y!tQ$yQ7x!sI2!tA$z!tA-w!}EGf1!{k,7N!un&!#;-%{O2!#RW%!#7/;!sW&!#?%%|O3S7!#P0,EO1Q!s;%~g02j1S80f?!sm'!sF+g02kHS81f?!xn$!xO$!x{&Z!t;2!w#+82O2S83!wk$p+01XfWfEfAO9!#:]&>!s+$!$$[%!sl,X!u%+X!sn%!$:$$Q84!'$p$!#;J%!#jq$ZQ82!#jZ1!s9'7Q10Q83Q8!#LD$!t7%82!sI$!sF-!s6%!#jM-[!tZ2!uH,5O2S86!#39%-!$$$OfQ!$3%,S87!sP&87!$#6+S88!$#9?s!$#9-!$P7%3Q5uO4O4S89!$#&`!'9G&!$Nz+8:O2S8;Q1y!$Nx0o!$ND0!sS&<O2S8=O3Q1t!#yc'S8>!#ze_8=Q1yQ!$$\'S8?!$#>p8O6S8@!tRG!$EK'O7S8A!$#AwP!$GT28B!udZ!$%aB!$7I$!'<o+8CO7S8D!$$Ze1l!$T|$8E!#~s/S8F!$,>c!$$],8E!yx-G!t$,!$9>\n!u3'tO3S8H!t'+I!y2BHQ1m!$%R,!$%Tr7i2a4__p!#5I$a!#3{<BQ8:!#AY$f3f5O2S8J!$q_$S8KQ1Bf6!s;%LQ1Df8!$IC$4!sE%M!$%W%7!$8K18NQ1Df;!$&<$4O2S8OO2S8P!#{6%5!$&^$>O2S8Q!si&8Q1!$&B&6!$&,$O3S8!%Uo,18!$Iz%8S!#7x%S!si$O!$&Qv7!s+$a!#zs&!#B/-!#{,%YO2fY!#{/+Z!#{/,Z!#z}$X!s\,!#By+f3fSfTp!#z}&Np+01!$h[$!#{/6g00oeS8TQ!#=2'O2g02l]S8UfWfRO2O6f>Q7|!$qc+!#M'%1?!#<D-!#VQ&O2fVO2S8V!#;;,!s^-!s>%!#~t%!s>2S8WQ8V!#;R-V!sH,!#;W+W!s;-!#;\&!s9&X!th2X!th+X!th$WO2S8XO2S8Y!tP$Ip+01\Q7m!#=81!s9'!t?$7nQ7m!td-7m!sI$!sF-!s6%!#=8-]!#GS1!#=8+ZO2S8!$l]=!#=51q!$I]21YO3Q6AO3S8\!$>:38\!$=X3S8]!$IZ=5sf6!$IP8!$fv94Q!$fl&!$=r+S8^!$fFp!#;9B!#6m$!$f+16DO3Q61O3S8_!#5F'!#6rW8_Q!$aYL!tZ%!$aY/S8`!#?<`!#@a36D!uP$!#@I0a!$;1H!#8R%!#>^'!#8Fg!z{:JQ1Df6!#6m%2!#8?%0f3O2!#7I$b!~;/b!$[`,2f5!|N%S8c!#8|/4f5O2!#XJ%8dQ15Q18!&n:%8ef4O2!#6zXf0!#4E+!#ZQ&!#3;&!#ZV$!s0&O2f[!~6$!sR+f[!sD,f3!#7#%!sZ$!sd'!u'$9!#6i,!$Yf62O7!#x7'7~Q7}!$2#'!#Lh'!#4|%84!#3F-fO3S8g!sK,FO1Q!s;%hQ80f@!s_'!sA+Q81f!th$]!#50$86p+01Zp+01YfXfFfB!#L_:7u!#;L$7u!#LF5[Q85!#641!s9'!#7M$6Q8!$a?-8!sI%!sF-!s6%!#64$7n!#KzW!$L|-!$L3%!#5W$!#Ko/!#K@D!#I}D!#IPD!#HDD!#GVD!#FbD!#F#D!#EGg!#3}$8HQ1qO3S8i!#5aG8i!#ED~127!#E<A8KQ8LQ8MQ8NQ8PQ8QQ!#Cc/?Q8S!|X/j!{D%8j!#Cj~!#Cj6[!#Cj,ZO2fZ!#Cj+[!#Cj,[!#Cj$Y!s\,!#3i%[O1f4fTfUp+0!$E|%p!$DY&T!$?s7!#Ce'X!tI$8UfXfSO2O6f?Q8f!#C`+XO1Q8XO!#C@3!s>,!}r%YQ8X!~:/X!sN,!sK/!s;,!#C-1!#^,%!#6q'Y!uk+YO1O2fXO2S8kO2S8l!xJ$Ip+01]Q8Z!#3x1!s9'!t?%[Q8Z!td/Z!sI$!sF-!s6%!#C--^!#C-+!v~$!#r~+!#C$;!#B-,!#A-D!#>HD!#=]Ki!#=]~!#=]/8cQ!#<Y%?Q8!%]/,!#<]h]!xj2]!xj+]!t3$\!#<],]O1f\!sD,!#<]']!{r+]!$o[$!#<]O8hQ8g!$5f'7sQ1!#|~cb!#kU98m!sJ%!#kU-!#h8-]!#kM0]Q!#h5'!uq$!v%$!#>%'!ul$8!vU/!sj+2S8nO3S8oO2S8pQ2PQ8pQ8o!sb2?Q8n!#kJ0S8qO2S8rQ!se%s!wb&@Q!s1%A!s-$O!#k?9S8t!#kB,`!|a&_!tr,\!|a1S8up+01^!u'$!u}0\!#`1$v!v$,\!v$,\O1f[O2S8w!v'/\!v'/\!v'+\!v'%xO3S8yO2S8z!v'$zQ8y!sb2?Q8x!#8]-{O3S8|O3S8}O2S8~Q!sk$90Q2IQ!th/JQ8wO2S9!#vZ$92Q2PQ92f!ti-JO1Q8{!#oI%8x!%a{:!s-$!#{q&7v!zD`!y~%!wV2!w50!u?291Q!v>$93!u6$3Q8yf2!u#Hg02n2S94fA!t+-!#pa/7qQ7wQ7sf6!$wG$!sO=tQ2K!sR%!$wH%oOS95Q7hQ7jf8O3Q14Q7kO1Q95Q!%Uu+p!#;J%ZO2S96O2S9!$:},[!y-/[!y-+!&YZ$3S98f:!s~%2KQ97Q98!$T'$!wK$8}!~ife!$HlJ!{g/`!{g$99!y},`!ub,`O1f_O2S9:!{g/`!u_/`!u_+`!{4$9;O3S9<O2S9=!xO$=Q9<!sb2?Q9!%X;1S9>O2S9?Q!se%@!~l+!s1%A!s-$O!#w,Dc!~i&b!to,_!~i/S9AO2S9Bp+01a!u'$!v'0_!v'%C!v',_!v',_O1f^O2S9D!v'/_!v'/_!v'+_!t<%EO3S9FO2S9G!v'$GQ9F!sb2?Q9E!v'3HO2S9IQ9EO3Q2IQ!t_/MQ!tN$!s{%Jf2O2!sM$!~G@94fD!uh-!}T08z!}:$}f2!|A%!sO=~!zw$3Q8}O2O8Q95Q8pQ8q!$v?$4Q8r!|<&!tu$L!vV,^O1f]O2S9K!vV/^!vV/^!vV+^!vV%LO3S9MO2S9NQ2!$2q$Ff^Q!si$9M!s'$!sq2?Q9L!ve3O!tj'2KQ9NQ9OO2O1g030lQ9CfGp+01dp!yL$!y$09I!sW$JQ9H!v|$!xK,f2f1f!#DD&bQ!yc%P!#DG/!s<%!#>-%9BQ9A!#DG,9!v/$b!sF-!s6%!#W#$9Q!z|&c!|m2!#:g,9R!#DM9!%&z:kO3!$vj$9S!#v^$9T!sS&9T!#v^,9!sI$V!#`?@5!%&i99W!#v{56BO4O4S9X!#v{_!#oF%!%$\&!#]t_61Q1yQ8!#q1'9Y!#sLY!#Q}E!%'l+9Z!#vb:7O6S9[!$vMx8=!#v229\!#IeH!#T/'3;O3Q!+3U-!#SUe!#In7!#_n%1O3Q8OQ1DQ6Kf7O2Q6J!|5&1?Q18!#_w%6O2f4O3!#S#]!%:M%!~K%O2S9]fa!#Rf+b!#8Q$^Q1E!&cZ$E!s<&!}G&bO1fTf[f\p+01M!$pP&i2b3z2!%Z%$bi2c3H!s3&c!u9,9EQ1E!&g7$!#3X+O3e!sH2Q9IO1S9_!sL1S9`eQ!s&$PQ9QQ!~e3!%^L1!%^7E!#~LO4O6Q8C!zh-8I!xuN!xc/Df!+6/%0!#RI$!#uT&!%ux%!x3:7!#Wn1b!vc%!wa5p+01VO4!#NQ,b!wM'!se$9EO2S9aeQ!s&+!vm0!#6WD5fQ9S!$-%&9b!#6I&b!#pM<Y!%Y>%!sY&cQ9U!#af&!#6j/!#6C-_f5!#6>%!#oEp9[!~ZA!%-m%!#~2'qO3S9d!#o:`9dQ!%7e0!tOE!sS+!%,CF!#7l[9ZQ8@!t-F!#66I!u^%!#:H'!#6'gB!#bT=JQ1Df5!#6<%1Q18f!+F4-9!'B_-9ef!$7]'!|x$!#\w$!#6k'8!#6k%BQ18f!#lb,f5!#bz?!#6gC!s+$af0Q9]!#AT%e!#@h+!}n$!#@h+faQ9^!sI$f!#6i-2!#6i+;!~499AQ9BO2S9feQ!s&+!#5{7!s%$!#@r3!%D6-!#ya'1_!}3Hw!z[~Q!%B9F!z[/z!z1`!#=0322!%2+$!y],1C!#<p&!ya&5!$/@0!sV%!yJ[7!y>$!xu$Q!&yF&!xu+Y!xu,9!#8'9!#N?+@!#<S$e!s=3Q9I!|&%geQ9ge!u^$!uO'0O2S9h!%On'!#HK+9!%SJ%fHf1!#h}+!$|r&!sP'!$|w$!s0&O2f`O2S9iO!#iE3aO1Q!s>%!#>2$F!s>2S9jQ9i!}q/i!sH,!#JU+j!s;-!#iW1b!th2b!th+b!th$a!sU%!#L3&f!}G,cO!#S//kO!#ih0fQ!s9%!u/&!s9,S9lQ9k!u&/k!sC$!t},l!s6%!#iu-g!tF,dO!#LQ1m!#<{'!#w;9!#=+4!#w5&6@Q5oO3S9n!#<_'o!#=:&o!s\,9n!sC&!%nj&9p!%nj2!#Lx@!$,\,S9qf2!#3G17Q5vO4!%E=4u!%QD/7!%E=O!#>#O!$@6F!$-F1o!$-F%QO3S9!+WN&S9s!#>5ZrQ!%eo+:Q8<O1S9tO2S9u!#>HM!sS+O7S9vO!%F;Z62!t;Bl!%pS+1o!$-y,!v'$wO3S9!$05+!#Q:`Q!#P+1y!#Q:}!%Ii&S9z!#IP:;O6S9{O!%TrN5]O8S9|!#|Kk]!#@{-i2d4__p!sd%d!~dCJQ1Df7!#A:+?Q3Af5O2S9}!#4>-}!#:R,1!%ea+Df9Q15!s^$f3!$1i$6!#8;$O!%em%!s]$DQ67f<!sg+8!$CU19~!%fJ$6O!%Tb^!%Ei5!#At$!s+$d!#Qi$e!#6,$2Q6K!#9I+!&T6%!#8?'!',5$!s0&O2feO!#u++fO1fe!#RJ+f!#~2,!s]$!sg'f3f6f4f5f_f`p+01Q!#}r&i2e3z2!%>W$ei2f3H!s3&f!#<~-!#bW%!%dY,1DQ!#<L71AQ9!%6l%O2fI!#rF3:0eQ:0!#CW?10!#NC29b!%U_7!#\xa!$:z-5yQ8=!%Nw5!s}V!#]w$8!%PjJ!%a&[6GQ!#\ZG4!#L\H!v+23;!v++O8!#[nzBQ8:Q!%qg,3f4O3Q1Bf3!}_'!#CR$4O2f8O2Q9~Q!$=#'6Lf7O2!}Yf!#E}$Q9^!#V}-EfbO1fa!#BG+f;!#[k-!#L$9!$bU$9D!#[]'!#F2%!$kZ%AQ9IO1Q9_O2O2S:1eQ:1eOD!#riGf!#ri:3fH!#p8$dQ9R!t{$p+01aQ9@Q2IQ!#re-NQ9:O2Q9<O2Q9>O2Q9;!#m}$!wg$?!$lw@!tW+!'DN;3fI!tW%e!#D@%d!#D@+!'C91p+01c!tz$!#qc/aO1O1S:2!u%,aQ!#n3'aO1f`O2S:3!#n3-!t#$!t40!sp+2S:4O3S:5O2S:6Q2PQ:6Q:5!sb2?Q:4!#m|1:7O2Q:4!#q`$!t\/OQ!tK$:5O2Q!sK+!v_,!#x<bi!$+#9:!'|t$!#x?;d!vU%!xX-d!vU,dO1fcO2S:!#x?/d!vU/d!vU+d!vU%;O3S:<O2S:=!vU$=Q:<!sb2?Q:!#x?2:>O2Q!sb%!%G+%1@Q!s1%A!s-$O!#x<Dg!#Jy%!#;^$!u\0c!u\%@!u\,c!u\,cO1fbO2S:A!u\/c!u\/c!u\+c!u\%BO3S:CO2S:D!u\$DQ:C!sb2?Q:B!u\3EO2Q!sb%F!y6$!t_-QQ!tN$:CO2Q!sN-G!$nh90!xu3:8Q13fK!v%8:FQ!so%!yF,j!yF$3!}@7L!%z$$hQ9mp+01f!so$Q:?!u$$!y?-RQ!y-$:<O2Q!x-+O8!{0cm!$$FVh!xO%H!tl,h!xO,hO1fgO!$41/h!xL/h!xL+h!xL%IO3S:JO2S:K!xL$KQ:J!sb2?Q:!%1t3S:LQ!sb%MO1S:N!{,'!s4$O!{0$!s1$P!{3Fk!#5^%j!tu,g!#5^0S:Qp+01i!wr%!v'/g!v'%R!v',g!v',gO1ffO2S:S!v-/g!v-/g!v-+g!v-%TO3S:UO2S:V!v-$VQ:U!sb2?Q:T!{T3WO2Q!sb%X!yR$!t_-UQ!tN$:UO2Q!sN-Y!{T?+01l!y2$5!zt7O!%\d$kQ!v50:XQ:YO8Q40Q:LQ:Mg032QQ:HQ!wq&O!'Ia,:O!wt$!%at$!s<,P!x#$!s<3NQ42!s<443!xP$!s-$!sA&!s>%4!s>&4!s>&O!#Jv'!sa'1@!x10i!$<>0i!x-,iO1fh!{31i!x'/i!x'+i!x'%ZO3S:[O2S:\!x'$\Q:[!sb2?Q:Z!{35]Q!sb%^O1!v7$!'_J11AQ!sA%A!sA442!sA%42!sA53!sA&3!sA+!vA+^!vA&!'`&-!#3S`22!#3SVm!wC1m!wC,mO1fl!wC1m!wC/m!wC+m!wC%_O3S:`O2S:a!wC$aQ:`!sb2?Q:_!wC5bQ!sb%cO1S:d!#3P&!'X'$!s-$S:e!#3MD2!#`&&o!tr,lO!#B,3n!u$$!uz0l!#3J$f!u},l!u},lO1fkO2S:g!v$/l!v$/l!v$+l!v$%hO3S:iO2S:j!v$$jQ:i!sb2?Q:h!#3J2!t5$lQ!se%!tq$!tb/ZQ!tQ$:iO2Q:kO2!sN$!#3J<!|x7k!x[1k!u\,kO1fj!x[1k!uY/k!uY+k!uY%nO3S:oO2S:p!uY$pQ:o!sb2?Q:n!x[5qQ:n!'6S%Q:q!|u5!'LP$Q:l!|u5m!|u&l!|u5m!|u&l!|u2m!|u&l!|u-!#5/+e!t8$!'`91:d!t3$!'`O4!zP$43!sA+!t3+c!t3&!'`Q%!~$e6!~$V21!xK1q!xK+21O1fp!xK1q!xK-21!xK'!sj$2S:rO3S:sO2S:t!xK$tQ:s!sb2?Q:r!xK5uQ!sb%vO1S:w!~$'v!xA&vO!#FYE24!}}%23!to,0!}}42!s'$1!uw00!}}%x!uz,p!uz,0O1f!zm$y!u}/p!u}/0!u}+0!u}%zO3S:{O2S:|!u}$|Q:{!sb2?Q:z!}}3}O2S:~Q!se$;0!}}$!tb-^Q!tQ$:{O2Q:}O2!sN$!}}CA!}}0o!xX1o!}},oO1fn!xX1o!}}/o!}}+o!uY$;1O3S;2O2S;3Q2PQ;3Q;!sb3?Q;1!xX4;4Q;1!'@|%Q;4!}b4;0!}b&~!|U4!sA%3!sA+!|U'!s>%4!s>&!}`2w!ss$u!}J5v!ss&u!}J2v!ss&!s>$!}He:!}HW5!wn1u!zL,5O1ft!wn1u!zI/5!zI+5!wn%5O3S;6O2S;7!wn$7Q;6!sb2?Q;5!wn58Q!sb%9O!#Px&!s1%A!s-$!}EF8!}E&7!tl,4!}E56!tz$!ut04!}E$;:!uw,t!uw,4O1fsO2S;;!uz/t!uz/4!uz+4!uz%<O3S;=O2S;>!uz$>Q;=!sb2?Q;<!}E2;?O2S;@Q!se%!|W$!tb/bQ!tQ$;=O2Q;?O2!sN$!}EB!xU23!xU1s!u\,3O1!'LN%!tu+s!uY/3!uY+3!uY%BO3S;CO2S;D!uY$DQ;C!sb2?Q;B!xU5EQ;B!'Jm%Q;E!}&5!'t&$Q;@!}&2!'t'$!s>&!}$/43!y?%43Q;8!s[29!s[&!s>%!|hb>!|hW9!yr%F!w<,y!w<,9O1fxO2S;G!w?/y!w?/9!w?+!{k$S;HO3S;IO2S;J!w?$JQ;I!sb2?Q;H!yr3KO2S;LQ!se%MO1S;!#Rg&!s4%O!|w$!s1$!#RgE2<!|z&;!tx,8!|z5:!u-$!v-08!v-%Q!v-,x!v-,8O1fwO2S;R!v-/x!v-/8!v-+8!v-%SO3S;TO2S;U!v-$UQ;T!sb2?Q;S!v-3VO2S;WQ!se%X!|z$!tb-fQ!tQ$;TO2Q;VO2!sN$!|zC!%Nd/27!|z1w!u\,7O1fv!|z1w!uY/7!uY+7!uY%YO3S;ZO2S;[!uY$[Q;Z!sb2?Q;!%[K3S;\Q;Y!'T;%Q;\!|&2X!|&&W!s>$!+|t=!|&GA!|&W<!vA1|!vA,<O1f{!vA1|!vA/<!vA+<!vA%]O3S;^O2S;_!vA$_Q;^!sb2?Q;]!vA3Q!s_%!$]G%1@Q!s1%A!s-$!{mF?!{m&>!ti,;!{m5=!tw$!uq0;!{m%a!ut,{!ut,;O1fzO2S;b!uw/{!uw/;!uw+!t6$S;cO3S;dO2S;e!uw$eQ;d!sb2?Q;c!{m3fO2S;gQ!se%h!{m$!tb-iQ!tQ$;dO2Q;fO2!sN$!{m7fa!,'MCp+02@!y<K;hO1S;i!w['!'uy$!s<&j!w^&d!w^7b!w^%>!w^&=!vP,:!w^5<!v^$!w^0:!w^%k!uz,z!w^,:O1fyO2S;l!w^/z!w^/:!w^+:!w^%mO3S;nO2S;o!w^$oQ;n!sb2?Q;m!w^3pO2S;qQ!se%r!w^$!tb-hQ!tQ$;nO2Q;pO2!sN$!w^/fF!,-9$p+0!,T-$fH!w;Fr!{m,!'du$!s-$!w5&c!w53S;sQ13faf!w0'!s-$<!#:Y1!w81;!v8$Q;M!uH$!#;[,gQ;GO2Q;IO2Q;KO2Q;HO3O8S;tO2fBQ2~Q;sQ;t!%tZ'Q;LO!%vO$!u9,!yF$f1Q!y8=!v;$!&#>+!sk<!t/$gO1S;uf1!ssH42!ss6!$-l$;u!t9$gO!spK!vZ+!sr51@!~%$;b!sqB!xG0!zV+!sf$zO1!yT$!sf$b!$@~,!#3Z$!$,{+!s6%!#4?&O2!#4A$vO!$@~2!sN$!s>%!#Oi$F!s>2S;wQ;v!#C;'BQ;v!sH,!s]+;w!s;-!$@~02<!th2<!th+<!th$!#8y$1!'<`+2=!uf+!'Nq%!sU%=O1f|O2O2S;x!u?5=O1Q!s>%!u?1!s>'S;yQ;x!u?/x!sH,!u?,y!s;-!u?2>!te+~!te/>O1f}!wY%!u<%p+02B!|X,!,gr0;zO!$C</2BQ!s9%!u+&!s9,S;{Q;z!u#/z!sC$!tz,{!s6%!$C<,2!%b%+2@!}x1!#7{%!$7P;!s%%!$C<1jQ5gO!$C-%;|!sE&!s/+9c!sW7hO!&am9!'4M65o!#61$}!s[1!t$+!t18!%=A';}O!&b86!s$/!$DT7!$D?59Q5t!$D?;!sP2!&n|$9O2!sW$9!sQ'vf9!$D^-!$[as{!$AYA!%bw&9t!z$%~!$Dp+!sB+5}!sB$<0Q9wO3S<1!$\%`<1Q1yQ!$D_I!t_%!$D_,!$7?E!'2Sl9uQ1mQ!$G^'Q9!s'$vO7S<2!$8n_!$Eq$;~!$9bf<0Q1u!'-=-!$V[A!$ErZ!$EE<<O6!tF-!$Ds+!$Dwm^i2g4__x9!s4$g!s+$!%B^B!s%,J!$DE%7!$Cq%?f6Q8JO2S<3!#6&,<3f7!#6#&f8f7!#5{&!#6w%!'`H%?f3f4O2S<4f6O2S<!%PC,Q<!%K$-<!%a&%!sB%f8!su'5f2!&d\$!s?$9f5O3Q1Bf9!'+]0:O2f?!&e9%5!%a=$!#>5'!s+G!$EkN!''w$g!s+$!%DQ-p!&d$%2@!u-$!#:q%!'Zn%1@p!'{9&!#:t&B!$kq$B!#?R%3!sW/!sT'!sG$!$F''2!,mw%A!sN02BO1f5f8!'+m%yf{f|p+01mOB!$F/&h3z27!s3$hi2i3H!s3&i!$FB$!$F;C!+$h$fnO!&L1$!#G9,!#mX%1@!s1&A!s-$O!#G9:<6eQ<6eQ;Nf5O6Q;Pf9O6Q;Of=O6Q;sefA!#7}$O4i2j3Fb!,|'$ji2k3Flv!s3$k!$pF$n211100001012!s/$0!,O&%i2l3Fhw!s3$l!sSEm3Flk!s3$m!sSEn3Fs!tb%n!sS?!&ah$o2R!}b%oi2p3H!,oz%p!s_'0!t4:!s+$?!sL7!'u5$i2q1!wy%qi2r3I2!$rH$ri2s3I1!s3%si2t2R!s2%tQ!%8q&Q8|O3g0346!%/1CyQ8|f2O;O6i2u3I2!'SW$ui2v3I1!s3%vi2w2R!s2%wQ7zf0O6Q7xf1O6i2x3EW!#4o$xi2y3EW!v4%yi2z1G!uX$zf0O1Q15Q7{!&/y$!#YX[!&/[67h!zW+!s1%A!s-$O!#WYC!%;T7!#U%7?!#U%F1^!#U%J7!|Y,!s1%A!s-$!u$&B!u$7@!u$%!%[[0Q2FfX!#3k'1XO1fWO2S<7O2S<8Q2FfFQ<7O2!uJ/!sl%!#Rp&1]f0!#4$$^!u,E<8!u,+!s1%A!s-$!u,&A!~`59Q13!&'m/!&'I-Q7HQ2FfEQ7GO2O8S<:!#G|$!tc'!,ZF4<9Q<:!#P%-!%o6$0!tu-!#P%'YO1Q7p!vp;!sz$B!&H|/!sq4!t1&!%R_$f!stF!sa4!%oJ&@!s3'!wR$2O2f@!$jz-YO1Q8!$hL-!s>47Q10Q8lQ8!$hD-8k!sN,!sK/!s;,!$jH1!&7C%!t`+Z!#9U&!%ty$!&8Y$!u<$!th'[!u7/[O1Q96O2S<;!tz5[O1Q!s>%!#P=/!s>+S<<Q<;!#>A-;!sH,!s]+<<!s;-!u42\!tZ/\O1Q8wO!#P2-1`!#Nj'1!+sk/S<=O!$lH0`Q<=O!#P2/!s9&S<>Q<=!tt/=!sC$!to,>!s6%!$lH-a!tF,^O!#P22!s%:!#NB1kQ!%s$'S<?!sE&<?!'=TD_!$kP6u!#N76!'[S+5v!$kO0!$k]~!#JaF!%qsH!#N1+!'Uy$<@Q1uQ!$ht/!tQWx!#N/M!tA&!#N/N!#Lzg<@!#L-25]!#J`jQ1!#J4;Q!'Of%f2Q<4O2S<!%C,'f6Q<!%C+-<Af5O2Q!'OT41?Q<4f5O2S<!#Y^'f2Q<B!sc/B!$h{,2!$h{+5f!$]k$15!#Jt$!#IA^f0!'Mx'`O1f_!#5M%`O!#HL&`!#G|-!''l/!'McB!#Gc0!,2H$fNO6Q42!s1$LO6Q<9e!s&'f!,mx'!sX$zf0O1i2{1bn200212{!#D/$21100!#D=$i2|2b!xR%|!s+${!&by%fEO6Q!,G-%JO6i2}2R!xn%}i2~4I1''!s4$~i304I2!s4%3!&a#&!&`U$@f>!'%0-Q1Ef=!s71Af<!s7/!s+$`!$R_bT!$Zi9<C!#?[/!#8L%!#Dk$?Q!-7}$Q!-/E&!wA&;!&Zp3AQ2FfO!s1%fO!wU$2O2S<DO1Q1EQ<DO1S<E!y|$!#oU&!#kC%<D!#nM'!sM$!#8$$!s1%<EO2S<FO3O2S<GQ2PQ<GQ2QQ<GO!+'Y,!s4$1?Q<F!#yx3<HO1O1Q<HQ<FO3Q<D!&Lz1<!+%b$!#F->RQ6[p!'31+!uo8NQ6XO2S<J!ud&JO1S<K!ud8!$UH+!sM$!ud'JO1Q<KO2S<L!u/%M!ud$M!ud$M!ud0M!ud&L!ud5!'5g$<NQ<LO3Q<J!&VV7!u22<!w{&<!'4%$O2S<O!u=&OO1S<P!u=8O!t_-O!u=,OO1Q<PO2S<Q!t`%R!u=$R!u=$R!u=0!',%%<Q!u=5S!u=%SQ<QO3Q<O!&M;2S<TO!$%@5e!|1]!{k26Q!y/<!tI:!~F%!~Z%!~n&313HW!~_%!#8w$@O4f4f3O!+8M$!+Ql04!,{/0!+J;?!'aW$Af5O1!&=]%<U!wx&UO1S<V!wx8!$YQ+!sM$!wx'UO1Q<VO2S<W!wC%X!wx$X!wx$X!wx0!#H%%<W!wx5Y!wx%YQ<WO3Q<U!z72!+J;$!$4p^!+;z3!+M_45!t6+!~1C!']_1!sq6>!+L>4!wY@!+:'-6!wY%!&Zd$Q<ZO1S<[!wY8!$/k+!sM$!wY'ZO1Q<[O2S<\!v|%]!wY$]!wY$]!wY0!%nv%<\!wY5^!wY%^Q<\O3Q<Z!wY9!$2q7!{6$012Q!s+$N!s+$O!s+$P!s+$Ri323s2'pB0132!#Y@$i331d!'ca%>!#YE%3312B!-j>%^!%L_%>!sh$D!s+$E!s+$F!s+$!#W[$H!s+$I!s+$J!s+$K!s+$L!s+$M!t^:=i343s1!t^%4!#Zx'!tY5SfOfNfMfHfDfCf?f;f7!-qP%=!tk'2!tk2!st-0!#\<;G!sLHH!#]0GI!sL?2!sL'!v;&!tFHL!sxE2!x[$2!w%2!t~HP!sL=i351apB2135!#5I52l!#5I/o!#3#`!-1R=t!~qB!-1R6z!~Z0|!|8=S<_eQ<_!|?%Cf0O1i361rn10212{136!#E0$12q1112!y}%{!v2$6Q!-J0$!#D$-!-e5$!s7,!-bb$!#D93!vk4g035TS<`f=f;O2!vv/<`f<!s:%!$Do`fE!#_OE!w<-<`f@f>!tF$!wB@CQ1FfBQ23O2fAf@!sg0?f=!uC%!s:->!s:%!#4g;i372R!{>$37i382H2!s2$8i392H1!s2$9i3:2H!sJ%:i3;1H!s1$;i3<2HbpB013<i3=2Hm!s2$=i3>2HW!s2$>i3?2I!t>$3?i3@2I1!s2$@i3A1R!s1$Ai3B4mor!y$$3Bi3C2s!sW%Ci3D2s!sW%Di3E2p!t/%Ei3F2ms!s2$Fi3G3bnd!s3$Gi3H1B!s1$Hi3I1C!s1$Ii3J1!t]%Jo").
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
