(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ZApiOkC.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 12 of its 311 lines of code are new or changed and 10 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/ZApiOkC.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Prelim ZApi ZApiL ZHarnessL ZApiC ZHarnessC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeI1 RefDeflSafeI5b RefDeflSafeI6 DeflateTaintRel DeflateTaintCall DeflateTaintTop RefCompress2Spec RefDeflProgress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState Inftrees InflateFast InflateArms Inflate HarnessSmall ZApiInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefZApi RefInflateRel RefInflate_runA RefInflateSafeD RefInflateSafeS2 RefInflateEqS RefInflateEqU RefInflateEqB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFrameIn InflateCall BoundArith ZTaint ZTaintI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateStall InflateStallC InflateStallCS HarnessCompress ZApiInstC ZTaintC InflateCallsC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflStrategy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZApiOkC () := KReplay.lz_vm "#$CxI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec9ZHarnessC3c2L00C!t/n1Z9ZApiInstC6zinstC!uT,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!v3?1C!v3}7ZBC_MAXC:!v5o7ZApiOkC2C22CI!w9q@DeflateTaintCall5DCALL!t3q8!xF'4dz_s!wF~5c2_ds!yL82eq!zms<!vZ&State;ds_strategy!t5q;!t5'afe9zstrm_okP!wh~z!u6~bytes!u6s!}<3c2_rest!t1~6c2_ain!u;~7c2_slen!#5>;3add!woq6ZIface7zlength!uSt5ZApiC7ZC_UMAX!vZ~7c2_aout!t1~7c2_left!wHx<zs_total_!u;~!u;&orev!#6/19Datatypes3sum00!sE<6option!sH>4prod!#6vp!u:28c2_stepP!#<b}M!#?S=t!#9d75False!uov!|R%3DSC!w:=list!wZ?bool!#Aw=3eqb!sC=ltb!#B=?2!sD=8positive01!sKG3!tS=su!tS-!z181K!#>C:1C!s@78eq_ind_r!~/q!#FP+;zdc_d!#;P$!y+t6Prelim5ztake!|{~8c2_flush!t2~9c!~-$_ok!t3t4ZApi4Z_OKK!#5H?1K!uU}3c2L!#KJu!xp+drop!t+{!#>X'4!}O&5Lists4List:rev_append!v{A2K!#9EB1!sHD2!~y<8eqb_spec!#5U;7reflect!#5X>pow!#4PF!tU>lt!tUB8BoolSpec!tV>>pow_pos_nonneg!#9`74True!sj>:pow!sf&K!#9$@1I!xE'9micromega:ZM!s1';!t#%!ye$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#<2<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!}]=!ur%!t8J!sMJ3!vHF!u'F4!sIE3!sIE7!#@o=N02!yJ<8B!ty&!sH6!|W-CZ!sT$Checker_sou!#61=!#C3$1!sxA=!sx0!sR6!|O&4find!#A573not!~}B!}m7!~};2!xdD5Psatz06!sOK!zM=3nat!sEC1!u2N!}kG7!sJF!z#F5!#9x<mul!v9K!{[?3Pol!#H<>1Z03!#VCyfirst!#We=mi!sC=8min!#<,6!#I<%or!#8WG6!uPq!#Oy&C!#A<%_!uY&_m!#[Ou4ZApi8Z_FINISH!t,y:Z_NO_FLU!t/q!xr+!u5x!t++!u4-K!y<;1!s@<2!s@83and!#Hkp1Z?!#k$-TopA!#d1'!yW'!}7zc_strmK!t'w5ZCall!vHs!#^<'c_avai!#^<s!zW,zc_inp!t+s!#i_-8dcall_wf!u7s!y]$:DREL_factsI!u9|6dreach!#pDr=RefDeflSafeI12DDI!|}}Rel3INV!#{Op!#rW1=!#Zs%_stat!#a%q!uE55clea!#38x6zskipn!#5T~op?!vL'm!z}%C!#C>;sndI!u]w4ZRet!wms7!u]&9!uU+!#7{yr_str!t'y9zr_outp!#6sy;zr_consume!#tfx6wrap64!#Da+!#]4$7ListDef6Forall!}Wt!#4}%Progress@!xp'p!s7&!ubx5zr_rc!t%x4Z_OK!|+r!#:T$C8DREL_zdc!~7q!$$K'7dstream!xRs!#<d%4DREL!#4_<fst!#4_w5zstrm!$-;wS!$-/%<sg!#nZ&_!#D`q!wc5!#q786!#q7$!#50x!~x%_id!tI<sym!#uJ=e!#ug<6leb_le!y,<4and!sd>eqb_eq!#<b~!#K80skipn'!~=s!#Rw$?!#Rw&!#h=$!t4zB!t4'!#n/+!uE~gth!vSw!#}b,<dc!$'s}!t2%:!#yr+".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Ltac pz := change (@Prelim.zlength) with (@ZIface.zlength) in *; change (@Prelim.ztake) with (@zfirstn Z) in *; change (@Prelim.zdrop) with (@zskipn Z) in *.

Lemma zlength_nonneg' : forall A (l : list A), 0 <= zlength l.
Proof. intros A l. unfold zlength. lia. Qed.

Lemma zlength_zfirstn_min : forall (l : list Z) n, 0 <= n -> zlength (zfirstn n l) = Z.min n (zlength l).
Proof. intros l n Hn. unfold zfirstn, zlength. rewrite length_firstn. lia. Qed.

Lemma zlength_zskipn' : forall (l : list Z) n, 0 <= n <= zlength l -> zlength (zskipn n l) = zlength l - n.
Proof. intros l n Hn. unfold zskipn, zlength in *. rewrite length_skipn. lia. Qed.

Lemma zlength_rev_append : forall (l acc : list Z), zlength (rev_append l acc) = zlength l + zlength acc.
Proof.
  induction l as [|a l IH]; intros acc; [cbn; unfold zlength; cbn; lia|].
  cbn [rev_append]. rewrite IH. unfold zlength. cbn [length]. lia.
Qed.

(* gzio overlay: compress's progress proof needs strategy 0, which the gzio INV no longer carries, so the call invariant
   CI below carries it, kept by every deflate call (Z.DeflStrategy.sg_deflate_m). *)

Section C2.
  Local Abbreviation c2L := (ZHarnessC.c2L zinstC).

  Lemma dzC_scalars : forall level, 0 <= level <= 9 ->
    zs_total_in (dzC level) = 0 /\ zs_total_out (dzC level) = 0 /\ zstrm_okP (dzC level).
  Proof.
    intros level Hl. rewrite (dzC_of level Hl). unfold dinitC_zr.
    pose proof (dinitC_fields (fun _ => g0) level Hl) as F. cbv zeta in F.
    destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & AD).
    unfold zret_of_cs, zstrm_of_cs. cbn [zr_strm zs_total_in zs_total_out zs_adler zs_data_type].
    split; [exact TI|]. split; [exact TO|]. unfold zstrm_okP. cbn [zs_total_in zs_total_out zs_adler zs_data_type]. rewrite TI, TO, AD.
    assert (C : level = 0 \/ level = 1 \/ level = 2 \/ level = 3 \/ level = 4 \/ level = 5 \/ level = 6 \/ level = 7 \/ level = 8 \/ level = 9) by lia.
    destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn; unfold Z_UNKNOWN; lia.
  Qed.

  Definition CI (N : Z) (x : c2L) : Prop :=
    let ds := ZHarnessC.c2_ds zinstC x in
    (DCALL (dz_s ds) (dz_s ds) /\ ds_strategy (dz_s ds) = 0) /\ zstrm_okP (dz_z ds) /\ bytes_okP (ZHarnessC.c2_rest zinstC x)
    /\ 0 <= ZHarnessC.c2_ain zinstC x /\ 0 <= ZHarnessC.c2_slen zinstC x
    /\ ZHarnessC.c2_slen zinstC x + ZHarnessC.c2_ain zinstC x = zlength (ZHarnessC.c2_rest zinstC x)
    /\ zlength (ZHarnessC.c2_rest zinstC x) <= ZApiC.ZC_UMAX
    /\ 0 <= ZHarnessC.c2_aout zinstC x /\ 0 <= ZHarnessC.c2_left zinstC x
    /\ zs_total_out (dz_z ds) + ZHarnessC.c2_aout zinstC x + ZHarnessC.c2_left zinstC x = N
    /\ zs_total_out (dz_z ds) = zlength (ZHarnessC.c2_orev zinstC x)
    /\ 0 <= zs_total_out (dz_z ds).

  Definition CM (x : c2L) : Z :=
    ZHarnessC.c2_left zinstC x + ZHarnessC.c2_slen zinstC x + ZHarnessC.c2_ain zinstC x + ZHarnessC.c2_aout zinstC x.

  Lemma CI_init : forall N src level, 0 <= N <= ZHarnessC.ZBC_MAX -> zlength src <= ZHarnessC.ZBC_MAX -> bytes_okP src -> 0 <= level <= 9 ->
    CI N (ZHarnessC.c2_x0 zinstC N src level) /\ CM (ZHarnessC.c2_x0 zinstC N src level) = N + zlength src.
  Proof.
    intros N src level HN Hs Hb Hl. unfold CI, CM, ZHarnessC.c2_x0.
    cbn [ZHarnessC.c2_ds ZHarnessC.c2_rest ZHarnessC.c2_ain ZHarnessC.c2_slen ZHarnessC.c2_aout ZHarnessC.c2_left ZHarnessC.c2_orev ZApiC.dc_init zinstC].
    pz. destruct (dzC_scalars level Hl) as (TI & TO & ZOK). unfold zdc_init. cbn [dz_s dz_z]. rewrite TO.
    pose proof (zlength_nonneg' _ src). unfold ZHarnessC.ZBC_MAX, ZApiC.ZC_MAX, ZApiC.ZC_UMAX in *.
    split; [| lia].
    split; [rewrite (dsC_of level Hl); split; [exact (DCALL_initC _ _ level Hl)|];
            match goal with |- ds_strategy (dinitC_of ?g _) = 0 =>
              pose proof (dinitC_fields g level Hl) as F; cbv zeta in F; destruct F as (_ & _ & _ & ES & _); exact ES end|].
    split; [exact ZOK|]. split; [exact Hb|].
    repeat (split; [first [reflexivity | lia] |]). cbn. lia.
  Qed.

  Lemma c2_step : forall N x, 0 <= N <= ZHarnessC.ZBC_MAX -> CI N x ->
    match ZHarnessC.c2_stepP zinstC x with
    | inl x' => CI N x' /\ 0 <= CM x' < CM x
    | inr (Some (x', _)) => zs_total_out (dz_z (ZHarnessC.c2_ds zinstC x')) = zlength (ZHarnessC.c2_orev zinstC x')
                            /\ zs_total_out (dz_z (ZHarnessC.c2_ds zinstC x')) <= N
    | inr None => False
    end.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZApiOkC ()) [] "#/i1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000NS11g001oS12O1g003NS13g003iS14g004ES15f1O2S16Q14f1g004cO2O2g006FS17f2f1O2Q13Q!s_$7bS18g009GS19g00:cS1:Q12f2O2S1;O1S1<Q1<!sf$<DS1=Q!tX$<^S1>Q1<O1Q15O3!sw$g00>ES1?g00?iS1@Q!se%AO1!sC%AES1Bg00BiS1C!t1+D!sE$Q14Q15g00DLS1E!sC+F!tx&!sC&EnS1G!sC+H!sC&!ta&GQS1IQ1HQ1F!t|$GnS1JQ10Q1DO2S1KO3!sq'Kg00IKS1L!t+1JjS1M!t++N!sC1LMS1O!sC+P!tI-Q1IQ1Ig00N0S1QQ1AO1S1RQ!sg%PO2f3!tH&!sS%RQ!td$g00ORS1S!sy&O2O!t:&Q1R!s5$!s$4g00Q5S1TQ11Q!xl&QTS1Ug00R6S1V!s>'Q10O2S1WO1S1Xp-0g00RVS1YQ12f!wo%Q17f5f0!uW1T:S1Zf0O!yR$[g00UVS1\Q!s:%Q1Zf4O1!tW%Q1UQ1Wp-0f0Q!tE0!s9&!ua+QQ1@Q!yd%1O2O1O1S1]!uu%Q!up%!sx%3S1^!tV$]f8O2O2i201pi212x'i221zn2001120000120121122g00V2S1_i231on101123000210!sO$i241x!s^&4!s>'110123!tq&8Q19!tk&4O2O1S1`Q1`O2!u3'>Q1`!{D/!sX05!sX%aQ1a!sX0a!sX&!sV$?!uu,6!sV%b!{R&BQ!{g%6O2S1c!{g-Q!{b%!s>$d!wf-Q!{]%!s>$e!z:3eQ!sR%!vv%cO2S1f!{S,fQ!{N0Q!{I%!sp$g!s>0O!s>+h!{D4!x:$bO1S1iQ!s]%hO2f7!{?0i!xH06!{:1i!{:9Q!{5,Q!zk$Q!zf%7!zf+9!zf+[Q!zM08!zMN!yt'<O2O2!yd7Q1_!yZ5!yU9pB100!t#$!x~-7!xN%jQ1j!x~0!sF'8!{e%!y289!sb%k!y229O2S1l!y25!s>$m!y25!s>$n!x$3nQ!sR%!w`%lO2S1o!y2,o!y28!sp$p!y25!s>$q!y29kO1S1rQ!s]%qO2f:!y20r!y209!y21r!y2;!vF1:!vF%s!vF2:O2S1t!vF5!s>$u!vF5!s>$v!u<3vQ!sR%!tt%tO2S1w!vF,w!vF8!sp$x!vF5!s>$y!vF9sO1S1zQ!s]%yO2f;!vF0z!vF0:!vF1z!vD9!|P9;!tN&7f=!|P;<!|PV@O!|Pef0!xF0<!|&'!xC-=O2S1{!xC5!s>$|!xC5!s>$}!w93}Q!sR%!vq%{O2S1~!xC,~!xC8=O2S20!xC5!s>$1!xC9!u@'=!#;'%22Q!si$21O2f>!xO/22!xO0=!xO022!xO9!v6->O2S23!v65!s>$4!v65!s>$5!u+225Q!sR%!tX$23O2S26!v6+26!v68!sp$7!v65!s>$8!v6A>!v6'9Q!si$28O2f?!v609!v60>!v619!v47!{]9?!tX&7fA!{];@!{]VDO!{]i!x6'@O2!x35AO2S2:!x35!s>$;!x33;Q!sR%!vU%C!sO&O2S2<!x:,<!x:8!sw$=!x:5!s>$>!x:AA!x:'?Q!si$2>O2fB!x:0?!x:0A!x:1?!x:7!u~1BO2S2@!u~5!s>$A!u~3AQ!sR%!u~-B!u~%B!u~,B!u~8!sw$C!u~5!s>$D!u~AB!u~'EQ!si$2DO2fC!u~0E!u~0B!u~1EO!{8J!tn'7fE!{8;D!{8VHO!{8i!w~-D!x;2!w{$EO2S2F!w{3F!sY&!u|$!x&0!s8$S2G!x&,G!x&8!s~$H!x&5!s>$I!x&AE!x&'JQ!si$2IO2fF!x&0J!x&0E!x&1JO!{$=!uk$FO2S2K!uk3K!uk&F!uk4!s8$S2L!uk,L!uk8!s~$M!uk5!s>$N!ukAF!uk'OQ!si$2NO2fG!uk0O!uk0F!uk1OO!zmHG!zm+I!zm;H!zmVLO!zmo!wk$H!x$+!vP+!s>$!yS$E!s0&!wo2!s8$S2P!wo,P!wo8IO2S2Q!wo5!s>$R!woAI!wo'SQ!si$2RO2fJ!wo0S!wo0I!wo1SO!zZ5!uX1J!uX+J!uX4!s8$S2T!uX,T!uX8JO2S2U!uX5!s>$V!uXAJ!uX'WQ!si$2VO2fK!uX0W!uX0J!uX1WO!zGF!}5'7fM!zG;L!zGVPO!zGi!wX1L!wX+L!wX4L!us'!uv%!s@-M!sR%!wd6MO2S2X!wd5!s>$Y!wdAM!wd'ZQ!si$2YO2fN!wd0Z!wd0M!wd1ZO!z<3!u+1N!u+<NO2S2[!u+5!s>$\!u+AN!u+']Q!si$2\O2fO!u+0!#\i0N!u+1]O!yhDO!yh+Q!yh;P!yhVTO!#51k!w+-P!w+<QO2S2^!w+5!s>$_!w+AQ!w+'`Q!si$2_O2fR!w+0`!w+0Q!w+1`!y05!te'RO2S2a!te5!s>$b!teAR!te'cQ!si$2bO2fS!te0c!te0R!te1c!xiCS!xi+U!xi;T!xiVXO!#:tn!ve$T!vz2!vb$UO2S2d!vbAU!vb'e!sp&U!sp$2dO2fV!vi0e!vi0U!vi1e!xN6!tR$VO2S2f!tRAV!tR'g!tR&V!tR%fO2fW!tR0g!tR0V!tR1g!x;AW!x;+Y!x;;X!x;V\!x;p!vR$X!vg+!vO:Y!vO'h!vO&Y!sX%O!s2+fZ!vV0h!vV0Y!vV1h!x$-!t?:Z!t?'i!t?&Z!t?-!s2$f[!t?0!#g<0Z!t?1i!wm?!#8W&7f]!wm;\!wmV`O!#=Wq!v?1\!v?%!v<&\!v<-!s2$f]!v</!s_/]!vx'j!vP0]!vP1j!wg2!sg-^!sg'k!sg0^!sg1k!w7=!#8J&7fa!w7;`!w7Vd!w7p!ug-`!w1'!ud-`!ud0!sT/a!sT%O2!s6&bO2g00VOS2l!u2&CQ12fc!s=$WjS2mQ1!ul$EQ12fdO2S2n!t6$GQ12feO2!s3$!xT$f!s3&!xU$g!s3&!t]$hO2Q!so&g00XJS2o!#xJ$XjS2pf2Q15O2S2qQ!s>'YGS2rg00YdS2sg00ZBS2tQ!s%|g00ZgS2u!yO%v!v?$!s$ZS2wf1O2Q2wf1n010!s#$20100f2!s61!~v$o!s+$pf3!uy$g00[LS2xf2!s@'rQ2wf2!sv%!sf2O2!sx@6!vs&y!sq05!sq%5!s_1S2zf6!sr>7!sr&{Q2xf6!sw06!sw%!sd2S2|O2S2}!s|8!t`$2o!{1$V!s%'0!#}F$2~!s-%3!s6&31!sD+Q31!s_$~f0g00[iS3!yx%0!t^07!t^%7!t^233Q2xf7Q33O2S34O4S35Q!sg'f8f7O4S3!t{4!tH3Q2pf<!v&%37Q!tN8;O2S38!s0$!tQ39Q2xf;Q39O2S3:O4!tN,<f;O4!tK232Q!u{$Q32Q!v4$!sU,3f2O4f1O4f0O4S3;i253ai0i263sl!#3A-120125126i273ao0i283lf!sH11127128!t>>!uV%f0Q33f8!tt2!sA+4!w93O4!yV,:!vR&<!vI09!wq%9!vF3=f:!sq:3<Q2xf9Q3=O2S3>!sa3O4O3f!t?$9!t?&?!z%,!y`9!x39:O2S3@!s0$!tk3AQ2xf:Q3AO2S3BO4S3C!w_,;f:O4S3D!s[3E!v|7C!x0'!wU35126!wUD!tx&8!vb%!w]2S3FQ2xf8Q3FO2!v\'f0Q3A!zT5G!sF/B!ug5H!vt%g00\IS3IQ31!tj75Q3=O4Q3>O4O2Q!sM=f:O4f9O4O2i291bn0112901!t;$1pB2129Q!w|>!vh9D!vh80!vhDf9f8O4Q!uy$!u^'!u2=6!uYI6!uY,!uT00!uT%!uh8!z]:Q2y!xd-zQ2xf5Q2z!xA$!u:+6f5O4S3J!#4jC3<!ss,3=!u>$!sl,:f9!#404;!vn7!#3C8;O3g00\cS3K!v6:!t8'4f3O4!#4o&!um$!#Be3V!sc&!s@0O2S3L!#BE$!sx&Lf!vR/!s4'!s%$!#@['0O2S3M!#?c&O2S3N!sT%g00]AS3Og00^eS3Pf2fAO2fBf1g00`CS3Qf4O1O4!t\$!sg+!t5+!t/,!s9%2o!sz%agS3RQ12f8f7fHf1f0f2O7!sE%Q2pf4g00cLS3SO2S3Tg00dgS3U!u]-g00eFS3VQ12f1f6f:g00fgS3Wf0fGO2S3X!~8$f!uO$YQ2xf7g00hES3ZQ10f2O2S3[O2S3\g00ieS3]!s=$fBO3S3^O8S3_!wq$jDS3`!tF1jcS3aQ1W!wr$!#FH'Q3_f4O4O2O3!y6-000Q!sf3kES3bQ1WO1O3S3c!yd1i2:2p0i2;3ds'i2<8consumed!yf&:!yf';12<i2=2bs!#GS/112:12=i2>2rc!zB3012>i2?2aoi2@2lf!sz3?12@i2A2ai!sz6Ai2B2sl!sz6B!#I~%q!#I~:p!#I~Ut!#I~epB0120g00kgS3d!#B}%g00lIS3e!#JA$!s;%3Q2{O2Q2pf8!sJ$!zG$!sH'9!$6F+!#M'$oQ10f1!#8t7!#WX&!sO1!#8}5g!#NV/IQ3fQ!s:%If;!#<F$hO3Q1\Q3fg00llS3iQ2sg00mIS3jQ!#HR%3kQ2sQ3j!s%0!sB'lO1S3mO1S3nO1S3oO1S3pO2S3q!wS%O2f1!uY&:!uY$S3rg00mnS3s!#=t%g00nPS3tQ1\!s8&Q14f:Q2wO2Q3@O3Q38!vJ$!sH'<!sH%<!sH%!v$42wf>!v$3!$63/2xf>Q3uO2S3!$6323uQ!s:%If?f>!#Nu$\!s<$!uF0!tU$=O2S3wQ3IQ!#Hm-A!#@|%xQ2xf@!#>^/@!#>^$@!tk3yO2!s;5zO2!y1+3zO3S3{eS3|Q3{!t@3B!yd+!t8+A!t8%A!s{1fB!t33}!t3+;Q3}O3S3~eS40Q3~!t3&!#PN$xO2S41!sR+@Q41O3S42eS43Q42!sR'MQ12fyO2S44!sR+BQ44O3S45eS46Q45!sR'GQ12fzO2S47!sR+DQ47O3S48eS49Q48!sR'EQ12f{O2S4:!sR+FQ4:O3S4;eS4<Q4;g00o4S4=Q3kQ!z?$4>!~}$5Q3kO2S4?!xj&3pO2!s?'qO2!$A0$!s+%S4@!sK'!sY$Ag00o\S4Bg0108S4C!t&%f1O3pB0000i2C2Ha!~^$CS4DQ4AQ4B!si'!t'/!sF$E!uB$0g010\S4Fg011<S4GO1Q2mQ4GO1g011hS4H!sK%2FS4I!#9<&4Jf1g012dS4K!#<'$4S4Lg013BS4M!#Tz%13`S4Ng014DS4O!s;'4oS4Pg015NS4QQ4Qg015nS4Rg016NS4SQ!sQ&Q4PQ!sG$Q!sB$72S4T!tX%7]S4U!yr$wO2S4Vg018@S4Wg018gS4X!sA$uO2S4YO4g019JS4ZO7S4[Q3bQ4QO1Q4N!t57Q!tL9Q!tG$Q!t#%!#3q&2S4\g019jS4]Q!t]%!|v$4^O4Q!t=%_!t=a^g01:QS4`Q4\!sz+a!sz'g01;8S4b!t#WQ4`Q4V!sz+cQ!sm\g01;\S4d!s7$YQ4VO3S4e!t$+f!t$Wg01<?S4g!sz$VQ4eO3Q4]Q!s7&\Q4YO3S4h!t3+i!tvBVQ!y1$<bS4j!s7$!ws$!|a%kg01=ES4lQ3oO1O3S4m!s~&!s$&8O8O8g01=c!t1,RO2S4ng01>Ef0f2Q3IQ2og01?7S4o!~o%!s6%Wf!|<$Q4oO3dg01@C!y=%f1O3O4S4pi2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x1!~@$Gi2H4__x2!s4$H!~'%!#8X%0O2S4q!#4H%2!#;,$4r!~h%f3O2S4s!#9t,!|T$t!#:,/3!s<&u!#:,12wQ!s:%If4!so%v!#:0$2w!#:0,!#4s-!#3z,G!s+$Hf0fHfGf9f=fZO5i2I7__arith!u[$Ii2J6__sat!#Ln$Ji2K!s6%2!s6$Ki2L7heq_ain!s7$Li2M8heq_sle!s8%Mi2N!s8$aou!vX%Ni2O!s8$lef!s8%Oi2P6!sm%!s6$Pi2Q!s6$sl!s6$Qi2R1H!vy$R!#CW$4f=!v3&wQ!#;=$!#:6$!#9h$!#9B$!#8t$4<Q4;Q4>Q4@Q4DQ!#6g&Q4FQ!#6]-Q4LQ!#6&%!#3#XY!}~2x!#3vC!#4@b!t?$Y!t?+y!suD!#4]'!~g<y!#4'\Q!#3~+!~q$z!tg+{!s{Yg!su'z!#3y%!#3k+|!wREWQ!#3C'S4}!#3F-O8Q4nQ4!~3%D!~9%!~0%!~$%!}x14f!#:x&~Q!}k+2O2S5!#uO%f4O2S51Q13Q51!}m04!sA%!sS$!#pQ-If4Q52!}n%!se&4O3S55Q1\f4!}p$S56!}s>!}y=VfZO6!}p%!}f%!}\%!}Q%!}E%!}9%!},%!|{%!|q%!|l,n2112129000010211000!s'$i2S2b!#Xk$S!s+$9i2T1E!s`$Tf!#?7$@bS57Q3rO1!#E_2=!#=%$58Q2xf!#b=0<!#Eg$<!#EW159O2!s;5!#Cl+5Q5:O3S5;eQ5;!t=3>!#Fv4=O2S5<!s0$!s{3=!#J335>!t6+7Q5>O3S5?eQ5?!#Fy/tO2S5@!sO+<Q5@O3S5AeQ5A!#Fv/uO2S5B!sO+>Q5BO3S5CeQ5C!#Fs/vO2S5D!#Gs,5DO3S5EeQ5E!#Fp/wO2S5F!#Gp,5FO3S5GeQ5G!#5E-p-0!{2'!#E7%A;S5HQ4Gg01A[S5Ig01BGS5J!sD%C0S5K!s1&YS5LQ!s%-g01D8S5MO1O1S5NO1S5OO1S5PO1S5QO2S5RQ!sn$Q!si$Q5PO2S5S!s:1OO2S5T!s:1LQ!s{$2S5U!s9'MO2S5VO3S5WO3S5XO3O3g01DWS5YO2!#7e&O3!#7g+!}j$!s+0IQ10!|o%Zf4Q!#GC'f2!s2-1!sM&3O2S5[O4!#8TAg01ECS5\!#8pX]Q!#Eh'O6S5]!#8Pf!#G/$mO2S5!t&'!s}ag!s+,5^Q4YO3Q4\!#7&%!#IE$t!#HD&5_!t@Ka!sHD!#:^Db!wW;gS5`!sB7f6O6!ucA5_!#G^$F!z3$4k!#Ef%!#Wx4!s%BoO1S5a!{~%b!#yi=5cO2O3!#:7&5d!vX/!#=&Sa!#<Ga\O3S5eQ4]Q5!#JD'5fQ!#;u2!#;yJi2U4__x!#^1$Ui2V4__x4!s4$Vi2W4__p!#GS$W!#4B1!#4q%0!#GA$5gQ1_!#Sz%5hQ51!#Fo+1If5f2O2f3O2f4O3Q51!#<c$f9Q14f7g01FnQ3kQ!w,$2S5iO!#Zw+f6O2S5j!s6,7O2S5k!#=//6!s;%lQ5lO3Q1\f6!#<}%m!#<}C!#=17!s+$U!s+$V!s+$W!$5F&f|O2!$'t$fHO1O1f|fCfDf9fIfNfRfVfzO;!#=_]Tf0O1i2X1ri2Y1ei2Z1nn10212912X!#=m$12Y1112Z!#=a$!s+$X!#@U+!#K[%!v8$4vQ1If7f6O2O3Q!#@&&Q3d!#x}%Q3eQ3rQ3<!#cG$;!#>$%n!#cJ/<!#cJ9!#<j6oO!#`H6xf=Q5=O2!#=U4p!#M015oQ!s:%If>!#>5$q!tI+5o!$0N$f?!u;$57!s]&5p!to$O1!#[G%!tE%!#?$0>O2S5r!#az5f?!s61!yA'O!#cm2=!{K&sQ!#ch$=O2Q3tQ3wQ4wQ5<O3Q5r!#cU/?O2Q14f?!#cU<!#`V1S5t!sO0xfAQ5tO2S5!#PN25tQ!s:%IfBfA!$N1,5t!vA&C!vA2u!vA:w!#as2!uv7\!#cl&!#C01@!#C0%xf?!w30?!#DD$!vx4!s83S5v!#B`-vO3S5weS5xQ5!#eV03xQ3y!vM5y!#Bu-yO3S5zeS5{Q5z!#Cr/yO2S5|!sR+AQ5|O3S5}eS5~Q5}!#Cu/zO2S60!sR+CQ60O3S61eS62Q61!#Cx/{O2S63!sR+EQ63O3S64eS65Q64!#C{/|O2S66!sR+GQ66O3S67eS68Q67!#C~;5HQ4GQ5I!#BT&!#Bq%g01GKS69!s1%H4!s-&U!#=u&6:Q5TO3!#C20NO2S6;Q5VO3S6<O3O3Q!#Bp@Jf1Q5[O4S6=!#SiC[!#S<~10Q!#;5%!#@E&S6>!#S<e!#`A<!#_Y<i!#=RXVQ4`!u5,!u&;!#AD95O6S6?!uE,!#E3BW!#Wv+O8!#_k0!#>PH!#>H$!#>254qQ4r!#<e+2f3O2S6@!#=j&13Q!#^A14!#T3$6!$os3wQ!s:$54!#4k'!$:H$f7!#4R&w!#4:2!#=OQWf0!#5X+2xfJ!#70%!#5_%JQ10fLO2S6BfKfJf9f=fcfkO8!#=TLi2[!#^<$o!s6$[i2\!s6$l!#bi$\!#^70@!tN%!#55$!#4U$!#4/$!#3a$!#3;$!~mP!~_$Q6:Q5SO3S6C!~N'T!~C&D!~A=!~1F!}gD!}:F!#]r~Q!#]7=|!}\YY!}\0S6E!}_<!#PVVz!#PV1!up+6?!}]r!#9\$!%7'&!}d'1f2O2S6Ff3O3Q50Q!#^;-!#^#$55!}B%f4f6O2S6G!#>~&!|E%!#IV'f8!}Pd!~C$fJO2Q!}6&=fcfg!}6Q!}+%!|z3!#^E;!sO$!#^?%!#H;+Q57Q5s!#^5137Q3:!$'%36H!#=X'8Q6HO3S6IeQ6I!sa058Q59!#Fh36J!sa+:Q6JO3S6KeQ6K!#@8/uO2S6L!sO+=Q6LO3S6MeQ6M!#@5/vO2S6N!sO+?Q6NO3S6OeQ6O!#@2/wO2S6P!#A2,6PO3S6QeQ6Q!#@//xO2S6R!#A/-RO3S6SeQ6S!#kK5!#@%5TQ6<!#3v^!#YKbh!#>_/!#W~p!#U8l5!#?@;!#3sT_!#3I,!#>RFY!#>Re!xn-h!#>F-1!%Od%4s!#Q7%!#jr,f5O2S6T!#>>-f4!s;%UQ6U!#>?$!#3r&f5!#3q0!#3/%5!#>K\f0!#>'%HO2S6VfFfGf9f_fcfgO7!#3s]Tf0O1!#TJJ!v3&!%PB-If3f!#md%:f9O2S6!$g_&4f3!u%&;!#O-&4r!#N{&f4!v%3!t$$j!vc$!w'16!w'%XQ1If9f8O2S6YO3Q!#Xc$!$C[8!$BY%Q3OQ3Pf5f=O2f>f7Q!$BJVQ!$BE$;f=fD!$BE13TQ!$B1/Q!$B+&<f:Q3Wf0fC!#Ph$;f0!s/%=Q3[O2Q!$Ab&>O3O8S6ZO3!$@r0Q!$AU66Z!$AU:!$A81!$@w6!$@q6!$@k6!w@$7fs!$?o:r!$?oUvO!$boe1!}<&!xn$[!y=$[!y=,6YQ1If<!z$$3Q1\f9!$#i'!}w,9!#I4-6WQ1If=f<O2S6\!s[%:!s[&!ykG9!$I<%;Q3Qf8!ykZ?fA!$I23!yk<@f>Q!$Hc$?!ye'A!ye&^O8S6]!y\I]!y\~!y\2w!y\;v!y\VzO!$rMlf!%B|/6\Q1If@f?O2S6^!xy%=!xy+!sL'5qQ1IfAf@!yy'>!sI$!yBG=fEO2fFf?Q3Qf<!yBZCfEfL!yBKDfB!#4/$K!y?%C!yH'E!#4/0F!#4/$_!yQI_!yQ~!yQ2{!yQ;z!yQV~O!$oxm6^Q1IfCfBO2S6`!xy%A!xy&!#3p&!%G3-!%LQ'!sd-GfFO2S6a!#;p'@Q6V!#cq,f?!#cp/fA!#;s0!z2GAfIO2fJfCQ3Qf@!z2ZGfIfP!z2KHfF!z2%O!z%%G!z2'I!z21J!z2%b!z2Ib!z2~!z21p+01@!z5;~!z5Up+01C!z8g<!y_&!z0$cQ13Q!s+%!yh&`Q1IfJfIO2S6d!yh+C!#BZ%KO!#jb-!$Mf$!yo,D!yo3!zs'C!zs/1IfD!s8%IfKfJ!#kq+fDQ6B!t,/C!t,1E!t,/!ztGEfMO2fNfGQ3QfD!ztZKfMfT!ztKLfJ!zt%S!zk%K!zt'M!zt1N!zt%e!ztIe!zt~!zt5D!zt:!z@%!zwXG!#<\nE!#5X/aQ1IfNfM!y]-G!zk&O!zk1F!yd1H!yd1!z\-H!%L5$IfOfN!s}-H!s}&P!s}1G!s}1I!s},!zaGIfQO2fRfKQ3QfH!zaZOfQfX!zaKPfN!za%W!zX%O!za'Q!za1R!za%f!zaIf!za~!za5H!za>G!zaYKO!#=lndQ1IfQ!yA$!yU'K!yU&S!yU1J!yU1L!yU/!s^$L!s^&T!s^1K!s^1M!s^'!z3GMfUO2fVfOQ3QfL!z3ZSfUf\!z3KTfR!z3%[!z&%S!z3'U!z31V!z3%g!z3Ig!z3~!z35L!z3>K!z3YO!#5njfN!y<&V!y<1N!y<1P!y<'g01I3S6hQ10fPfX!#bs$!xi%!$@~%JPS6ifQ!s}&!%??%!$4L'fRO!$51$!$%73X!$%7'WQ!$%7-W!$%7$W!w`1O2!s83S6jO2S6k!t8&PQ6jO3S6leQ6l!t:3YQ!$FU3X!t5%X!s{1fY!t33mO2S6n!t3&RQ6mO3S6oeQ6oQ!tJ+T!tJ&peQ6pQ!sT+V!sT&qeQ6q!#hz-p+01RO2S6rO!#gZ&YQ6rO3S6seQ6s!#h}-p+01SO2S6t!sR+[Q6tO3S6ueQ6u!#i$-p+01TO2S6!$+I+]Q6vO3S6weQ6w!#i'-p+01UO2S6x!sR+_Q6xO3S6yeQ6yg01JmfY!xE&aO2S6zO2g01KOS6{!z^$\fYQ6!$jr'Q6i!s6&S6|fY!&/5'4Q6zfY!sL,|Q6zO3!y=$6if!%Uy%fb!yN'!#jM71!#jV:R!$'b,V!$&t+!#x92!#x'-!s8%;Q5WO3S6}O3S6~!s^>V!#k]3!t5$!$Gf7!$GE$f2!s624!$GS%6O2S70O4O4S71f!sb'5[f6!sG&5O2S72O4!$GvFKi!#i&8!#w`V\Q4W!$E|&vO2S7!$BJ&!$HjG!$fX'74O7!tOX73Q!$gI-!tDG!tq+O7!$I0h\!$j;,vO1O2S75!$f4/!$I;&!$wO+7!x?$7!s_-t!sA+8O2S79O3S7:!$J}g^Q4`Q75!w1+;!ujf79Q77O3S7<!vp0!t$+74!#|>YVi2]4__x5!s4$]i2^4__x6!s4$^Q!~45!#3V'1f!$u<+0f1!#3J+f4f!$v&+0f4!#3G%!#3Y$1If2f6O2Q1If3f4O2S7=O3Q5!#7E%Q6X!&99$!sc$4f5O3!#ofL!$E\,]!s+$^f0f!%aX%ffO2fdfef^f3f4fCfGf}O:!#o{$i2_!$fq$!#p3$_i2`!s6%!#}8$`i2a2z!$\c$ai2b2H!s2%b!#pOH!$F6+!%LD%!#=7$Q!#6u$g01LMfYfQf>O3O6!vD'!u%$0O2fQO3Q3QfQ!#C6%dfRQ!$Ef&!#;,&15O3Q2p!s@&O2Q2pfSQ!%&@3T!sO%6{!t2&!$B>%g01N7S7>g01OVS7?!#BT0S7@g01Q7S7AO!$`p,!s<$RUS7BO3!#?l$!u%&!|t$CO2S7DO!$DC-U!tK$S7Eg01T5S7F!so'>Q!t$2>Q!s{$7D!$A}'7AO2!#@#%!$$V'7EO1g01TOS7!$'A&7?!sq3?!sq$S7H!st$g01TiS7IQ!s6$!t&'BO2!#AT$fW!w?$\Q15f0O!$oL$2f7!t?$7Cf5O6O4!tT/!#uf,!#C@%!#uf5!w3+3QfRO1!to2!s;'!vc32O2S7JO2S7KO2O2e!sm+f0!sh1f0!vK&!#Z`$!sM+!t72f!t263O!#vP+0Q1\f2Q2sQ3nO1S7L!x%$!#DE&2!ss$S7M!vF%Q7A!vG$!#[L&0O2S7NQ1\f0Q!s`%i2c5flush!vK$c!#Cf2]!#Dz'\!#Ck/\!#Ck$\!#Dz3!s82S7OO2S7P!yp+7OO3S7QeQ7Q!t:3^!t:$S7R!t80]!t8%]!s~3Sf^!s93TO2S7U!t9&WQ7TO3S7VeQ7VQ!tP+Y!tP&WeQ7WQ!sT+[!sT&XeQ7X!#E$2WO2S7!#BG'f^Q7YO3S7ZeQ7Z!#E$2XO2S7[!sR+`Q7[O3S7\eQ7\!#E$2YO2S7]!sR+bQ7]O3S7^eQ7^!#E$2ZO2S7_!sR+dQ7_O3S7`eQ7`!#Ca/!$sO3!#Ab$!#A-+b!#;kZ!$\z+lO1S7aO2S7b!#?@G7bQ4W!sf&7LO2S7c!#?K'!#;H:!zs+Q7aO2Q1\Q7a!zr&f!$5J$Ii2d!#8I$!#81$d!s+$_!#87T!t7+A!t7&A!t7&ef3f0O!#<M$!$A#%3!|w,BO3S7d!}_04!}_%S7e!sP,3!sP&f!sP0!{P$gO2S7hQ!$,n%\f4Q!~,25!sb&i!~,'BQ!#5N&!sn&9!t>%!$\6$6Q1\f1!sk&S7k!#<j&!~8$!s\/8O2!$RW4a!~J+`!}80`!}8%`!~J4!s82S7lO2S7m!|x,lO3S7neQ7n!t:3b!#PF4a!t5%a!#PF1b!t33oO2S7p!}n,oO3S7qeQ7qQ!tJ+]!tJ&reQ7rQ!sT+_!sT&seQ7s!~D3[O2S7t!}D/tO3S7ueQ7u!~D3\O2S7v!}D/vO3S7weQ7w!~D3]O2S7!#Or+fQ7xO3S7yeQ7y!~D3^O2S7!%;S+hQ7zO3S7{eQ7{!~D~!~D0^!#JKH^Q4WQ!}~P!x`$!zD%!}~1!}tjB!}t&B!}t'i2e2_!#Ge$ef6!~$-1f0!#[;%!yp%12!s/&!~H,!sD-!$BJ,Q7kQ6{Q7MQ7e!s/$f!~C,AO3S7|O2f1Q7|Q!#@x&f4!}y&}!s6,AO3f0O3i2f1!#I_$f!#3b&7fQ7!&Z[%7}Q7D!t2$i!~k,AO3!~|-6!#?7%jQ!#C%&f8!#>{%!s3'AO3!%=Y%12e!t:&!ut50!ut@0!ut+6{Q7dQ7MO2Q7I!&Oj$f_O!&Ob&!#?K&X!wN$fX!$&P%S7~!sB$\Q7g!$i5$80Q1Bf5O1O2S81O!{`$FQ7IQ7~Q8!$F0&3QfUO!#Ka+3!s7'3S82eS83Q8!#4o07RQ2xf]Q7SO2!#>l384O2S85!sr&VQ84O3S86eS87Q86!#4K2_!#4K4^!#4K$!#?Y1f_!t638O2S89!t6&XQ88O3S8:eS8;Q8:Q!tP+Z!tP&<eS8=Q8<Q!sZ+\!sZ&>eS8?Q8>!#4T2XO2S8!$}y+_Q8@O3S8AeS8BQ8A!#4W2YO2S8C!sU+aQ8CO3S8DeS8EQ8D!#4Z2ZO2S8!$}\+cQ8FO3S8GeS8HQ8G!#4]2[O2S8I!sU+eQ8IO3S8JeS8KQ8J!#\a2!#4c3IQ10f!xt$!%4\D}!$FXh}!$DM$!#S~@!u[$\f0!zm&MQ16!#HJ-!{>%!#R=4f0fdfRf[O3!#5-$i2g7!%9d$!#Qb$gi2h!s7&!#Qc$h!#5DRi2i9heq_!#I$%212iQ7IQ!|_+!#M4%VQ10Q8M!#M,$Q!|:%!{P%!zF&!z2%!yv$!yM%!x|%!xS%!x&81!#ab=SQ!#`w+!#`['S8N!#`Z8Jf5Q5Z!%$y$!#`r53Q72O4S8Of5!%%M+!#`FC!#\xGY!#\Z+78!#4+$P!#\x43lO2S8QQ77O3!#\Pl8P!srg79!%=,/!#]Af7Q8Q!u{%79!s}4}!#]>Z!s+$]Q!yO21=!s+$If0f4O2Q6FO!$IS$4f!$dG$!sG&54f6O3Q56!#\<Xf0fa!#Ff%jO2fhfifbfGfKf}p+01BO!#UF$!#?\$g!}>Y!}1'gf4O6g01UDfVf^!t,%3O4!zo$13Q1?g01W4S8Rg01XQS8Sf5fX!#;|&3S8T!#<'2g01YnS8UQ8TO1S8V!#@a$8V!$?d-\!uS%g01[PS8W!sQ&XO!#4G$Q1BQ8!&5U'eg01\n!sI&YeQ8Yg01^QQ19f`O1f`p+01!&Ql$g01`1S8Z!sA&!te$g01aTS8[!s:2c3S8\!s:-=g01dWS8]g01fBS8^!sB+S8_Q8_O!#Wf,!t/%a!un'!t&%!s5,\!s5-=Q8]Q!ss%!%-I$8`Q8`!#c#&!#|R@f8fbf[f6!#|FW_fafh!#|FJ`f^g01gfS8aQ10f0fgO3Q2xf_!#|N&aQ7J!#|N,bO3O8S8!$;4H8!$;4~!$;44X!#|N=W!#|NX[O!#|Ng!yM%c!yM1d!yM1d!yM4!s8$S8cQ8c!yM'!sb'e!sb1e!sb4!s8$S8dQ8d!#jL$!z/B<fff_f:!z/Xcfefl!z/KdfbQ!z&'k!z&%c!z&'e!z&1f!z&%!$:BH8!$:B~!$:B4\!z&>[!z&Y_!z&j!y7$g!y71h!y74!s8$S8fQ8f!#p]&!sQ%i!sQ4!s8$S8gQ8gO3!y`D@fjfcf>!y`Xgfifp!y`Khff!y`+o!y`%g!y`'i!y`1j!y`%h!y`Ih!y`~!y`5`!y`>_!y`Yc!y`j!x~$k!x~4l!x~%iQ8iO3g01iBQ19fmO1Q8SfCffQ1@fm!#>`$jfAf9f=f?O6g01k0S8kQ8]g01kMS8lg01liS8m!se+jfAO3O3Q8lQ!#?f&nIS8nf0O!#?P1!#?''ofS8o!sF$2S8pO2Q14Q8pQ8UQ8SfDfgQ1@fn!t[%qO1S8r!#?o'!#@B'21ES8s!sj%!se$!s2$!#v@%8WQ8q!t+%t!sa+!#D7$QQ!th'g022fS8u!&H\%8R!sZ%1S8vQ8pO2O1O3g024BS8w!#D{&3Q!#o1&2sQ5b!xX%pB0129S8xQ!uK&!#?b%O!%`p$X!v5%Q8nQ!vg$Q8lQ!v]%nO1Q8qfBO3O3S8yO1S8z!vP7Q8oQ!sE%{O2S8|!uh&|Q!v75Q8s!sQ&}!sL&}Q!uz7zO1Q!uq%8vQ8|!ud%Q!u_%8xQ8{!#Aw+!#3AAEfofhfC!#3AWlfnfu!#3AJmfk!#3A't!#3A$l!#3A&n!#3A0o!#3A$~!#3AH~!#3A~!#3A3e!#3A=d!#3AXh!#3Ah!zb8p!#3$$FfiQ1@fpO1O3fDO3O3!~;9!zi$!sh1q!sh%GfjQ1@fq!~5$90fE!{\$91O1S92O2S93!zo%93Q8UQ9!~7$!{B5!sV%4!sQ&4!~N,!sW'!~K4!sY$!{T+!~G%!sS$1Q93!{^392!#JW-!uQDr!uQ%HfkQ1@fr!uQ%5fF!uQ%6O1S97O2S98!t~&8!uQ$5!uQ:!sV$9!sQ&9!uQ-5!uQ<6!uQ55!uQ%8!uQ47!#L5IIfsflfG!~/Xpfrfy!~/Kqfo!~/+x!~/%p!~/'r!~/1s!~/$9:!~/H9:!~/~!~/5i!~/>h!~/Yl!~/j!z~Ct!z~%JfmQ1@ft!z~%;fH!~>&2S9!&2%$Q9<!zx$;!zx9!s|2u!s|%KfnQ1@fu!s|%=fI!{|%>O1S9!%NQ$Q9?!{L-=!{L<>!{L5=!#4,$!uN'!s|%@!sf$!{\1@!#ND+!u%>v!u%%LfoQ1@fv!u%%AfJ!u%%BO1S9C!u%&C!u%-A!u%<B!u%5A!u%2!s|$D!u%6D!#OcGMfwfpfK!}]Xtfvf}!}]Kufs!}]+|!}]%t!}]'v!}]1w!}]%E!}]IE!}]~!}]5m!}]>l!}]X20!}]r!zV5x!zV%NfqQ1@fx!zV%FfL!}W%S9G!zS&G!zS-F!zS;!t&2y!t&%OfrQ1@fy!t&%HfM!{Z%I!{#5H!{#2IO1S9J!{#6J!$C2'!tL=z!tL%PfsQ1@fz!tL%KfN!tL%L!tL5K!tL2LO1S9M!tL6M!#RNEQf{ftfO!|KXxfzp+01B!|NKyfw!|N'p+01A!|Q%x!|Q'z!|Q1{!|Q%N!|QIN!|Q~!|Q421!|Q=20!|QY4O!&lWp!z#5|!z#%RfuQ1@f|!z#%OfP!z#%P!z#5O!z#2!'&~&!#M70!#<:3}!t6%SfvQ1@f}O1O3fQ!#<7%3g024cQ19f~!sL%TfwQ1@f~!t\%QfRQ7I!#Ti%~!tM%!uG%>!s8-5O3fBp+01iO4fJfNfQO!$`?%g026RS9R!ta3~O1Q9QfR!tT%g027mS9S!$C/+I!#3x4p+01@!tr%UfxQ1@!s7&O3fSO3S9TO3S9U!v>0U!xh'!$a[&29G!sp,fU!s/$fxfSp+01kfOfPO8Q9TQ1V!tG%O2S9!&iP'Vg02:fS9WQ10O2S9X!}Q'O2S9Y!y\%Q3OfV!|Y$fyfT!}z%!sO,p-0!}z%!sj$!s4&3g02<GS9Zg02=aS9[!tI%f6O3!'nX'=g02>>S9\!y[/f6O3S9]O1Q1@f1!xr$1!$GC+8sQ9]O1S9^!s>+!tT&f2!v:$!sC$_!$/D'4Q9R!s;$!#Uy+!}P31!}PNi2j3r_apB212jg02?[!w>&A!x0%Vfy!x0&A!z#%`fT!tZ'Q1>Q!u}'!xi,AO1Q!sL%!$f~$>!s>,!{f%!sO'B!t0%Wfz!t0&B!y:$UO3Q!x;%!t#%!#Pa0f0!#PE,!#Eo8f1!#EP&a!#:y%af}!#:k'!#;l2f2!#;M$b!sR&b!sw%f[!#49&!~u6f!~V$c!~V1!u:%G!~X2c!~XBf4!~<%!t6&!}7-f!$j^$!|{19^!t&&9_!|?/!zj$!{A'!vX,!s;&O2S9df6Q32!s6%!s/$!{S+!s4$W!~a%ACS9ef1!#]v&2!#^Q%O4!#],&4Q9R!s/%S9fi2k2s'i2l2zr!yr0012k12l!|cGQ9Z!yZ+f<!|Y/Q!|T2<O3S9g!|T>g!s;-!|Q1g!w$,!|N&g!|Nk!{p5f7!{^1K!{^&!#?6?!wz+9df8Q9f!vm;!#?NPp+01I!tR$p+01R!#?TIp+01Jp+01H!#?Z-QO3Q2x!sx$!#?]%!t#$!#?`/p!#},$O8S9!#k9H9!#k9~!#k932A!#?c=@!#?cX!'_Hfi2m3SGMpB112mi2n2DZ!s2$ni2o3PR!$+`$oi2p2BY!s2$pi2q3TOT!s3$qi2r3CON!s3$ri2s3OU!s@%si2t4ZOK'!s4$tf0!#6P7Q32!#66&f0O4!#6]C!sV,2f1!sV&2S9i!#6>%i!#8:$!#6m:!sd,3f2!sd%S9j!sb&!'3I%!'2Z%!#6z8!sg,4f3O4O3S9k!#7/6J!#7/1k!#BaB!s~+5!zR$!#7<9!sM,6f5!sM%Q!#AF<!sS+7f6O4S9lO3S9mO1S9n!ti-!s7$o!#7v0!#5o/Q9lO3Q9ef7Q8nf6!w7%p!#6#19mO1Q1@Q9p!#5s/Q8sf6O1Q9n!#5s2Q8o!s@%o!u_-!s8%R!st$!#5x+!#>-5!uQ+8f7!u~&!#5I'N!#5I&3Q9Zf9Q9ef9Q8n!'{B$S9q!u01f8!u/&q!u/48O1!s,&!u378!s,+!u7/8!u7$!s<%!u4'!#6y2!#5z1G!#6#'PQ9ef:Q8nf9!tz%rQ8sf9!t7%9O1!&sa,Q9R!s?$3SO2!#6G6Q9rp+01Hp+01F!#6H$!sr&p+01O!#6M'G!s<&!#6R'I!y1+!s=%!#6^&!s7&!{C%3O8S9s!#6cHs!ty&!#6h51!#6h3!#6++E!#6+=D!#6+X!'f<g1Q9Zf;Q9ef;Q8nf:O!#b/+!yh';!yh&ef<!s5&!~X&!ys/;!ys%;!ys9;!s,+!ys/;!ys%;!ys/!tF-<!tF+=!s5&!tF6<!tF%<!tF9<!s,+!tF/<!tF%<!tF'!{9DKp+01Mp+01TQ9ef>Q8nf=!{9%tQ8sf=!t5%=!{94=!{9@tp+01L!zA$!{9,=!zS%S!{9+K!s<&!{9+M!{9,=!{93!sd&!%E/$9u!{9Iu!ty&!{9RI!{9>H!{9Y!'f`j!yY'>!yY+?!s5&!yY6?!yY%?!yY9?!s,+!yY/?!yY%?!yY,!sw-@!sw%@!sw9@!s,+!sw/@!sw%!s<$!zPFOp+01Qp+01XQ9efBQ8nfA!zP%vQ8sfA!t3%A!zP4A!zP@vp+01P!yX$!zP,A!yj%W!zP+O!s<&!zP+Q!zP,A!zP3!sd&!%Dv$9w!zPIw!ty&!zPRM!zP>L!zPY!'fio8sfB!y2%B!y29C!s,+!y2/C!y2%CO!%&R+!s\0D!s,+!s\/D!s\%!s<&!yfBSp+01Up+01\Q9efFQ8nfE!yf%xQ8sfE!t1%E!yf4E!yf@!y4$T!xn$!yf,E!y$%[!yf+S!s<&!yf+U!yf,E!yf3!sd&!%DQ$9y!yfIy!ty&!yfRQ!yf>P!yfY!'fgj!xo0F!s,+!xo/G!xo%GO!#cv$BdS9zQ1!%,B&tO!%CP$!#Ju+fIO!$6z+IO1f0O!$5c&2fE!w;$fsO6!sY0H!sY-H!w`'!wv$K!wv$!#Je0`!#Je/!t>%O2S9{!wm%!u0$f0!sY0a!sY1J!zR%|!%+O'2g02C@Q9!''k&3Q!tR%!$ft+s!s:-3S9}eQ9}!$f+1p+01!$f/&!z?$^Q!$f7,!s7$O2!s0'!yC1!$hH$!%#,29~O2S:!uH&p+01WQ9~O3S:1eQ:1!tL6`!$gU3!tb$!tD+!$gK1!sY$!tB2:2O2S:3!tB,YQ:2O3S:4eQ:4Q!t\/[!t\&5eQ:5Q!sZ/]!sZ&6eQ:6!$g^12XO2S:!',T'!u,%:7O3S:8eQ:8!$g^12YO2S:9!sU/bQ:9O3S::eQ::!$g^12ZO2S:;!sU/dQ:;O3S:<eQ:<!$g^12[O2S:=!sU/fQ:=O3S:>eQ:>!$u@0=Q!'6R$5aO1S:?O2Q!'-^'!s4$!#P~$3iQ3k!s7$S:@!$es0!'-%%!'-Q$:?!'-Q+!zC$C!'-H/!sb012Cp-!%;Z31!$d27!&Jk$!&h#$QO1S:!#=h$:BQ!&?V+!sZ8:AO2S:C!%G^56}O!%FQ$!%Fd2Q!&gJ<5Zf7!$jv%7O2S:D!&gE4!sT-72f7!sC-3!s='0!s=/S:EO4O4S:F!$eZC!&2U<!%FdB`!$eq,!#U,$:G!%B1&:H!$cpg:G!%D>+!$f}%:I!$f}-5^!%Dz,l!sG%J!&cd+:K!$g,e:I!su+L!$o7N!$ik\!$iq&5^O3Q:J!ug%!&CS+:M!t3D!&7Y9!&NS89O6S:NQ!&g1G!vME!&fG+:O!sVA5eQ4WQ!'0S%kQ4lQ5a!|<$!%$-&O!&f}Q!$iD4!s+$^i2u4__x7!s4$u!s+$W!#3+;1!%0c$4f1f5O2S:!&?Z'Q5lQ6UO3S:QQ6[Q4s!s=&!&g<$4f7O2f8O2f!+He$f<Q!&fz/Q5l!#5O$5lQ:@O!&fHf!%Gj%!s+$u!s+$!&fZ'p+02b!#;r$fp+01gp+01ip+01j!sA$!#=x+W!#=Q$!#>>&nO1!#zR&Vp+0!$2=$op+024p+02`O>!w=$!$kP/i2v!$uy%!$km$vi2w!s7%2!%+\$w!s+$!$krS!tf%8nfIO1O1S:RfE!%HO':RQ9{O3g02D_S:SQ2og02E;S:T!#A`%!#@H$:UQ4o!xG-=Q2oQ:T!%&-$Q4oO3Q14!&>3$S:V!#cF&4!sF%S:W!sX,!+kH$4o!%L^&S:XQ:V!sF,3!'7@'!#~E'EX!sn%!'d2%!#>{$!#E]$000i2x1m!zJ$x!s+$ZS:Y!tx&:X!x<$x!s+$ZS:Zf0!uL&KO1!#BW/X!#BW,u!s:-3S:[eQ:[!#A15a!#BW-`!#A92`!#A9'`!#BW6!#A;3\O2S:]!#A;/\O3S:^eQ:^!tL6!%8S$S:_!tG3a!tG+!%8\1S:`!s_$!s<3aO2S:b!#BC-:aO3S:ceQ:cQ!tb/]!tb&deQ:dQ!sZ/_!sZ&eeQ:e!#B]2ZO2S:f!#B-1fO3S:geQ:g!#B]2[O2S:h!#B-1hO3S:ieQ:i!#B]2!vW$j!#B-1jO3S:keQ:k!#B]2]O2S:l!sU/hQ:lO3S:meQ:m!&Y^5!%'@2!%'6E!%&a;!#9/93O6!#9%-y!#7LG!#6x'3Q7N!#{x$6!#5C3!#4w%8sfW!#LT$e!#}f$WO1f>!%'2&!s+$!$x\_!sp&RO4!~#&4oQ:UO3Q9z!s4&2o!#Tz9g02F8S:nQ!s%$f0Q:TQ8sfL!t}%!yR$oO2Q:T!#6i+L!#4A$!{n$!xm$qO2Q2p!#5;%!$=I$!#NJ-!$'&$:p!#RV%!#U]-L!#U]?efM!sx'!}l$[p!}P$!#Uh'!ts&b!#Uh'Z!s<&!~v+\!tE$!#U\+!sX&]O3O8S:r!#U\G:r!tx&!#U\Q!$u$=2!$u$X2!$u$f!$c+$Q:S!#8?$!#74%p!%6o%:s!yR$YQ:Zf!w&/Z!#7U/Y!#7U,v!s:-3S:teQ:t!#6//:_!wS&aQ:`!x7%!#5q3uO2S:v!~s,ZQ:uO3S:weQ:w!#6}5c!#6}%x!#6}2b!#6}'!#6g3y!s_$!s<3zO2S:{!tH,\Q:zO3S:|eQ:|Q!tb/^!tb&}eQ:}Q!sZ/`!sZ&~eQ:~!#6}2[O2S;0!#5H-cQ;0O3S;1eQ;1!#6}2\O2S;2!sU/eQ;2O3S;3eQ;3!#6}2]O2S;4!sU/gQ;4O3S;5eQ;5!#6}2^O2S;6!sU/iQ;6O3S;7eQ;!&i]9!'HnU!#I-O4O6S;8!#HbAY!%l|/S;9!#7X,;9!#G~MWS;:!#G[,3f2Q14f0!+~M$!#Aj$!#FS-!#F50WS;;!#Er&Q8s!+=B$p+01f!s4&f?O4!#7|~:s!#7|GQ!#7w&Q4of0!#7f1!'=v$;<p!%OH%;=!#7f-M!#7f3!%$k$;<O2O2S;>!#7i1M!#7iAN!s{'!vF$\!~<%!#7i'M!#3e$c!#7i'[!s<&!#7i']!tH$!#7i+!sX&^O3O8S;?!#7iG;?!tx&!#7iQY!#7i=X!#7iX\!#7isq!#7X-!xD&!#7T/Z!#7T,w!s:-3S;@eQ;@!#7T0x!w>&bQ:y!wz%!#6H2;AO2S;B!#3J+[Q;AO3S;CeQ;C!#7T5d!#c+7c!#7Q'c!#c+4d!tB3DO2S;E!tB,]Q;DO3S;FeQ;FQ!t\/_!t\&GeQ;GQ!sZ/a!sZ&HeQ;H!#7N2\O2S;I!#Fv0;IO3S;JeQ;J!#7N2!|G$K!#Fv0;KO3S;LeQ;L!#7N2^O2S;M!#Fv0;MO3S;NeQ;N!#7N2_O2S;O!sU/jQ;OO3S;PeQ;P!#c+/;:Q!#4C,!~D+Y!~D%Q!x2%iQ;QfW!#4J~oQ:q!#4JSQ4oO2S;R!$?t$!#41&NO1O1S;S!#44/e!#l@0N!uU%TO2S;UO2S;V!#4F1N!#4F%S;W!#4I:O!t;'!vA$!%8B$!#4I+N!#3o$d!#4I'\!s<&!#4I'^Q;T!#4I-!sX&_!#4I$X!#4IHX!t{&!#4I6S;Y!#4L=Z!#4L=Y!#4L&S;Z!#4OP]!#4OOS;[!#4RE;>!#We52p!#We/=!$^6$1O3S;\!#Wh&!s;$1f0O!s[-!#Wh3;]Q;\!sF,!#Wh5FV!#Wh>!#Wc-!ts&;]!#W`-f0Q;SQ;Uf4!{]7;>!{]O;R!{Z&^!{Z%!zp-O!zp+_!zp;PQ8nfO!zp'^!zT&!zp'O!#Pr&!zp']!s<&!zp+_!|O,!s=$!z|/!sd&`!z|%`!z|I`!u/&!#<GQ[!zy>Z!#<GX^!#<Gl3d!#3G-!&$h'!s;-3Q;WO2Q;_!x/$!sF-P!sF'!xs9f1!xH;SQ8nfR!xH'a!ws%!xH+R!wb%h!xH+`!s<&!xH+!#d9,!s=$S;a!xK/R!#BF'S;bO8S;c!xNIcQ9R!sw$!xN7!x=+^!x=>]!x=YaO!$?Lg!w_+Q!w_&S;dfL!tm%!$Ic+fRO1Q;!tA$Q7I!uK'!wc,TQ8nfS!wc'b!wG&!wc'S!vz%iO3S;e!#RJ'!s?%O2S;f!s:&c!wi,!s@&gO2S;h!wl,S!#9i'S;iO8S;jO2S;!'Rw$!#=t$ZQ;jO1S;!#kK%;l!w+1S;m!u7$3Q18fTfTO2S;!&Dh%Q1>fTO!$gf$S;!'O=&?!uP'1S;p!s8$BQ;eO1S;q!tD,;!+47-!#3&$!$9p,!$HC$`!sL&!uX$;eO2S;r!$3q%4Q;r!+l|1;h!sx2!+k'8!tj,s!sY$!sP&!~M%!$<<,;s!tG'iO2S;tO!t6+s!z:%!s$/S;uO2S;v!xZ%;nQ;ofH!$,O%!$Ll'j!#?T$0Q5g!~s$!tB$T!vb&fKO6O4!sd$pQ;v!$k|$;qQ;ug02G6!y&/p+02LO3!t,&2x!tv%!yE%2!y:+Q1!$/x,!~-'8s!+lF$S;wO2S;x!vN0aO2S;y!wK3aQ!sR%z!#;x$3Q4~!s~3d!zC,!t+&{O2S;|O2S;}!t10cO2S;~!w\9T!w\$<0Q;|!w\%c!w\%_O3S<1!sZ,<!$2U%!{I,T!#:B'O!+^j+<0O2S<!wp4!w@%!wa'IQ;g!v],dO2!vV+!v:%!v,/;z!w20j!w2%!ug%<3O3S<!%]{$4Q<!'}i%<5!sj$!uy$!ul%!u>1!vp$!tqE!#F,'!yW%!~@$<6!tv6!tO%!tD5!w2-f!v}7!sJ+!$4_$;{!u\,e!{D$<7O3Q7N!tw9g02HfS<8Q!#45,!|9'g!{w&!tsQ!uk0!$Zc$!yh$<9!y28:!vr-9Q<7O3S<;!xt'9O2S<<O2S<=O2S<>O2S<?O2S<@O2S<AO2S<BO2!#R:/aO!#R:+~!s:-3S<CeS<DQ<!#QG6j!#au$<E!{{&iQ!#QR1i!#QR'i!#Q?1<F!#Mg%!s>3GO2S<H!tY%p!}w$<GO3S<IeS<JQ<I!tU6k!#Rv7j!tJ+j!#Rv4k!tE3KO2S<L!tE,dQ<KO3S<MeS<NQ<MQ!tb/f!tb&OeS<PQ<OQ!s`/h!s`&QeS<RQ<Q!#S#2cO2S<SO!#QJ,kQ<SO3S<TeS<UQ<T!#S&2dO2S<V!sX/mQ<VO3S<WeS<XQ<W!#S,2eO2S<Y!sX/oQ<YO3S<ZeS<[Q<Z!#S02fO2S<\!sX-21Q<\O3S<]eS<^Q<]!#c[~4RQ!#c@C\!++L/!#so-!&-PE!+'P'!uI$!$/a&!#cuO<`!#cu1:W!~S+2x!#cu$!#cw=<a!#cw-`!|~$!s/%p+01nfG!#VSlQ7IQ;yQ<BQ!}o%!|F%!{,&!zn%!zW$!z'%!yW%!y'%!xW4Q!#y0Xy!#xTMS<bQ10Q7N!#xG1S<c!$p|$mp!&Aw$!v=o<4Q<A!v=i!s%2!'W0:6;!'bU'!'WD+UO3!'W8$<d!$>`36}!%|=2<eO3S<f!$>:=70!'~T=8O!%|2bh!$;p+73Q5^O3S<g!%z#l5^Q73!$:<$8Q!s}4!%}tH!~G%\Q5_O!sq&!s9%8Q!s9%!~W'!$8P`Q!xf5!#=b&!#Z'%!'I4$!s:$6Xf4O3S<!'J5-Q2x!&X]$O!s1$5!s1$3!$7QR!|-$!$6H$5!#@N'26O2S<i!#3c-!|T+Sp+02M!'VH/!|Ye5Q<@!|Ye!#6[+<e!#9Dd4aQ;8!zSFx!yvI<_!&&S/!yUP!$>Y-3Q16f!#uv&!&$~%4Q2x!'gV$!'fX,!#9=:!$/-'!xI'!#9<'Q<ifGp+02IO5!xMo;}Q<?!#6$e<`Q!#;I,!#MS'`!#Jj$jO2Q<jp+020f^!#;Pq~Q<>!u7gbQ!#:0&op!#H]%!tun<:Q<=!#:0w10Q!#9'95Zf2Q:E!$O{,72!$Oi':D!$Oi-!&6?i5_!&32'!&6//j!$OZ&<kQ:G!&64i!$Ll0<kO3!t&$Q4]Q77!#9VV!u9%e!#9I%5_Q4\O3O3!&5U+7!#9Vi!s+$uQ!x:8!#9K%@Q1If!+1y$<lO!#RO01!'s6$O2f5!s@1Q6@Q2x!+Rz$!sD$2f6!#9mT!s+$u!#9s$2p+023p+02k!|$'20Q<j!#R''27!#X2$mp+01_p+02=!&6=nIQ<;Q<<!|Go!#B`'<d!'s']!$0TB!'ei7!$R=B!+\U,!#@\/!z&MS<n!ya2f0f2!#@:+FQ6@!y$-!xz2S<of0!#?P+1O2Q<jQ!xJ$29!#7]m!x<k!#?1P!'ipN:OO!+S>Q6!$U^$Q15Q6@!#=~<f!|L$<mf<p+028!$#Qm4!s$1!s<$RQ;sf9O6Q;tg02JLS<p!#j_/2O6Q;rg02L5p+01i!#eA%!#\&/`!#\&,}!s:-3S<qeS<rQ<q!#ZS5i!#\&%s!#\&%h!#Z^2h!#Z^'h!#ZK2t!#\&$!s>4uO2S<!$>i,aQ<uO3S<weS<xQ<!$@P0<EQ<Fp!#[e4S<yO2S<z!sm,cQ<yO3S<{eS<|Q<{Q!t2/e!t2&}eS<~Q<}Q!s`/g!s`%=0eS=1Q=0!#[R2bO2S=!$?L/jQ=2O3S=3eS=4Q=3!#[R2cO2S=5!sX/lQ=5O3S=6eS=7Q=6!#[R2dO2S=8!sX/nQ=8O3S=9eS=:Q=9!#[R2eO2S=!$l9-20Q=;O3S=<eS==Q=<!#?XA!&Nv3!'/y,8Of6!&NTO!&T7<!$@7D!&MI'!#?1g8PQ!',N&!'+hK!'+;a!'+,$!'0L+!sr+!v4<;9!+%a[!#RAC!&0=$4!&N:$!y6'Q<lQ!''Z&<!&nH'4!'tw$!$bu?!#R>H1lp!#Qu%!#?N$4!#9v+5!#Ll$_O1f!~$$Rp!$bF%2L!''r&!#66e3O6Q;ue!&NR,!-CO/Q;jO2S=>O1S=?Q=?!v6+1>Q=?O!-D,/?Q1@Q!sQ%@O!#o~$!-+=%!sl&!-LW$!#M;&E!s?,BO!#xE,!~:$!s?&!'YL1Q=CQ!sS%JQ10Q=AO2S=D!#y8'=D!,g66!sq&E!s?0O!s?,!,}R2!#nj$=@O1S=GQ!s^$=F!#yF5=!%on&1S!ss'!#t\,=G!#pk2!s$'eQ;k!$^~&3Q!#9,/h!#9,$=H!#9,%g!#9,2g!#9,'g!#7~1=I!#9,$!s>4JO1S=K!#:b,=KO3S=LeQ=L!#7X2^O2S=!$?#/fQ=MO3S=NeQ=N!#7U2_O2S=!$?#/hQ=OO3S=PeQ=P!#7R2`O2S=Q!#8^1QO3S=ReQ=R!#7O2aO2S=S!#8[1SO3S=TeQ=T!#YU1!$na<!s%'!#cB1:B!$z$,!+FV,!sM3!$zX-X!$zMR!$zH$8O2!#c@2!sD-:O2!#9'0!&a/2!sL$9O2!&a#-f3Q:D!#Qmd!++P$!#8N$QQ79!#QRL!$T'O<!+_~B8Q!+<1/!tNs=!tNC!&an$!#R@+!#fog_!+dv+!s7$:JQ5^!w$Ma!tRf77!+fO%!tR'<kQ73!tRM!&mID!yuC`!#V];8Q!#i;$d!tw&!z<$3S=U!tk'!t&@=U!zy,!uQ&g!$~=$<k!${\9!#W\fi2y4__x8!s4$yi2z4__x!+>U$zi2{5__x1!$Cr${!s+$Wi2|4__p!$&9$|!#4WG!$9&&f3!#?K$Q13f;!#?[$!%H^&f=Q14!+`0%!#=$&54Q3h!&gW%!#:j%f9f5O!+^U%!+'p$!+d?,!$&y'f7!,Vk$xf9!-Mh$Q2xf;!-Ub$S=!&e9%=V!sV,=f>O2f?O!-C,$!$}4L!#YxO!s+$y!s+$z!s+${!s+$W!s+$|!#eB4[O1O2S=!#zU+8s!s:%p!#m;%20p!#cd&mQ=W!#<g/n!#<g%X!#<_2m!#<_'m!#<G2Y!s_$!$ES1!tC%!t&/2!,9R%=Z!t&3o!t&+o!t&3[!s_$!t&2!se%=Z!#>[%oQ=[!uT%o!sO9X!sO&mQ=Y!sO%!u:2f8fBf!u=$Np!#E7&Zp+01^OC!#E7Qi!ym5!w#0f!u{&\!tb&e!v'3e!v'+e!v'3]!u3%!s>2Q=J!zh$!ud'HQ=Ip!#S>4!$;E'!sS0\Q=]!te$!sS2;g!{[%^!{[&^!$4-,O!$Z3+Q;4O2Q:lO2Q;KO2S=_!#C_$!uz5=FQ=CO2!#F4$=EO2S=`!t&&`Q!s]';me!#WX%oi2}2E!#3G$}f0!'IU$;dO1!$8K5!&_,$;aO2S=a!sC$!$7[+!$@+%!#cL$^O!$;,6a!$7z+!+pL$=b!sk/Q<6!$=v$4Q<6!sl37I!#G&&aQ=b!sL%=a!v;'!#Y5-_!#Y5,|!s:-3S=ceQ=!'G6&=JO2S=d!#Cq+`Q=JO3S=eeQ=e!#X$0sQ<tp!$5s5=fO2S=g!sj,bQ=fO3S=heQ=hQ!t+/d!t+&ieQ=iQ!sZ/f!sZ&jeQ=j!#GE2!w1$k!#Eh-iQ=kO3S=leQ=l!#GE2bO2S=m!sU/kQ=mO3S=neQ=n!#GE2cO2S=o!sU/mQ=oO3S=peQ=p!#GE2dO2S=q!sU/oQ=qO3S=reQ=r!#r<0nQ!#cb/1!t5$!#68&^!wj%!#iI&5O1O1p+027!#czn!$>L&R!$>L-aO2Q!#_%$!#]X$!#\o%~Q<}Q!#\A$!#[m$!#[A$!#Zm$!#ZA3!#<?;!#ZG,!%Bz[:NQ!%B=F!%A2D!%@]D!%?P-!#jIB!#GR-!#@jk!#@?$!#@-<3f7Q:PO2Q!%=&$!#?K&!#@8$!#qJ/4Q6Uf6!#Xm`!#>D,W!#>+4_!#>+$s!#=u+!#qT$!zw$!|-$jQ=s!{;,6O1O1f]p!$]g&bp+02<O<!{Gk!s+$RO!&[&&;bO2Q!#h<$!$Xc'2O6!$LG%R!t[$8!%Vm%!ve%!-'O+Q;c!-'P$S=t!#V`0!-<t$!#6l$t!#6l%O!'?]%}f!+PeK!$ap;;^Q4oO2Q!$g76;ZQ!$e\:eQ;V!'D'$!#k:$=!s3-:o!s3/!%>n&KO1O2!s?-!$l2B:U!%+s%J!vk%!-8E$:TQ3Z!x~&!%?h$=up!%2n$O2Q2pg02M[S=v!$YV%KQ8n!sN'wO2Q1IQ!sB$p!%;W%=u!#FK$Q!$d]-J!$yo>=wp+01Yp+01W!$ZH+J!$ci'!#@z%X!s<&O!$_,&ZQ9|!$^v-!sX&[O3O8S=x!$^sG=x!tm&!$lA7=y!$dF=V!$_/=!&AV'S=z!$_2PYO!$lAO={!yc;!%fMBXp!#E}&aQ=w!vz&!xr'7Q!uq7=zQ!t><i2~4TOT'!zI$~!s+$ri303_H1pB0130i313_H0!s3$1f!'IS0!sn$!t8%!}<$R!s+$e!sLCi325Estrm!s{$2!sUE33HD'!sS$3!sS=!vXDFp!&#M&OQ9qQ!&%m&!&%O$!%iq08!%&O?qp!&%B&E!{^,8!{+%N!{^+F!s<&!{^+H!#7f+!/$'%!{j,!sd&I!{j%|!{jI|!ty&!$m/Q!+=U=2!+=UX2!+=Uf!#7o$!%Km$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$l!s+$k!y,%i341!,vv&!y2&134122fAf=f9f5f4f3f2f1!$@t%!+5bCfWp+01BfzfU!&V~W~p+01A!xk$!&>SM@f}!&>P-G!&W+$~!$t{$!ya$A!&>M3B!yP%}!yPI}!&>M~!&>M37!z/>6!z/Y:!z/i2!z/$2!z/$2!z/2!#5BGr!sL+1!sL>s!sLHt!sL=i352MFpB213!'}2$ei364HINVpB0136!#6AD73HDD!sS$7!sSE82H!ta$38!sR?2!sR$93Hzc!th$9i3:4Hfl2!s4$:i3;5Hfl16!s5$;i3<3HFL!s3$!#EN$ci3=4Linp!s:$=i3>3!s3'>i3?3Ai!ub$3?i3@3Ai4!s3$@!u4EA3Ai3!sS$A!sSEB3Ai2!sS$B!sSEC3Ai!#;]$C!sS=i3D3Ao!t|%Di3E3Ao!t\%E!t/EF3Ao!t\%F!sSEG3Ao!t\%G!t\?H3H!,gO$3Hi3I3H!,0F$3I!|t$0Q1!-6U-{Q3!-6U'|Q2}!-5`-7f6!-5`3!si55nQ3CQ!->$2!-61Mf0O6i3J2ER!tu$!+sf$B!s+$A!s+$@!s+$?!#7a8!t[%L!uR7q!uR-!#_c&1L!%Ul$L!-KZ/000S=~Q2xf1Q=~!-9L02f1!u|00!u|8!-:>/!t;-5!t;%5!t;2>0Q2xf5Q>0!t;%J!#7=2!v\4A12B!v\3?12@Q1!-8T@!+I^12f;O2f<f1!+tY^8f7f!&k$K6!+tY&AO2Q3YQ3\!&jm'<O3O8S>1!#:aG>1!#:a~!#:a%!sb3?12@!sb6A!sb6!-5y&k!#;B9fj!#;?Tfn!#;<fi3K4orev!|m$Ki3L4!,s`&3Li3M4!,t$&3Mi3N4!,tH&3Ni3O3!,tg%3Oi3P4res!sO%Pi3Q2ds!s2$Q!}NTp!,0m%bO2S>!-X@$!|K8!,1e%!sM$3!|V$Q>!xk2S>4Q2xQ>3Q>4!}m0Q>2Q>3!}oGpQ2n!tR?GQ!-[4%>!~&%Q>!~'46!tR$5Q>6!tR12nQ>5!tR4!~:ug02O?Q12!~?$!-]M%h!z$%:!s2&!~O,5!~OY!sq&nO2!~WS!t_&!{1$!~_1!-^R%nO2!~g%7!~gI7!~g~!~gnd!~g;!&i0&2S>8!~jNg!#VoP>9!~m:!}f6Y!|v&Q>8Q!s^<i3R6Htout!#Uq$Ri3S5H!#3^$013S!#@MDT4Htot!sT$T!sTEU5H!#4U$013U!sUEV5H!#4v$013Vf!#HLAi3W3Hrl!sS$W!sSEX4Hsu!#Wb$X!sTEY5H!#6B$013Y!sUEZ4Hai!sT%Z!sTE[2HB!sR$[!sRE\3ZOK!sS$\!sSE]3Hsg!sS$]i3^2H!#JY$^!w?C!t#E_2HN!sr$_!s8$4i3`1!s7%`o").
Qed.

  Lemma c2_loop_nat : forall N n x, 0 <= N <= ZHarnessC.ZBC_MAX -> CI N x -> CM x < Z.of_nat n ->
    match ZHarnessL.iterNL n (ZHarnessC.c2_stepP zinstC) x with
    | inl _ => False
    | inr None => False
    | inr (Some (x', _)) => zs_total_out (dz_z (ZHarnessC.c2_ds zinstC x')) = zlength (ZHarnessC.c2_orev zinstC x')
                            /\ zs_total_out (dz_z (ZHarnessC.c2_ds zinstC x')) <= N
    end.
  Proof.
    intros N n. induction n as [|n IH]; intros x HN HX HM.
    { exfalso. unfold CM in HM. destruct HX as (_ & _ & _ & A1 & A2 & _ & _ & A3 & A4 & _). cbn in HM. lia. }
    cbn [ZHarnessL.iterNL]. pose proof (c2_step N x HN HX) as ST.
    destruct (ZHarnessC.c2_stepP zinstC x) as [x'|[[x' e]|]]; [| exact ST | exact ST].
    destruct ST as [HX' HM']. apply IH; [exact HN | exact HX' | lia].
  Qed.

  Theorem c2_total : forall N src level, 0 <= N <= ZHarnessC.ZBC_MAX -> Prelim.zlength src <= ZHarnessC.ZBC_MAX -> Forall (fun b => 0 <= b < 256) src ->
    0 <= level <= 9 -> ZHarnessC.c2_pure zinstC N src level <> None.
  Proof.
    intros N src level HN Hs Hb Hl. pz. unfold ZHarnessC.c2_pure, ZHarnessC.c2_loop. rewrite ZHarnessL.iterZL_nat.
    destruct (CI_init N src level HN Hs Hb Hl) as [HX0 HM0].
    assert (HM : CM (ZHarnessC.c2_x0 zinstC N src level) < Z.of_nat (Z.to_nat (ZHarnessC.C2_FUEL N (Prelim.zlength src)))).
    { rewrite HM0. unfold ZHarnessC.C2_FUEL. pz. pose proof (zlength_nonneg' _ src). rewrite Z2Nat.id by lia. lia. }
    pose proof (c2_loop_nat N _ _ HN HX0 HM) as L.
    destruct (ZHarnessL.iterNL _ _ _) as [x'|[[x' e]|]]; [destruct L | | destruct L].
    destruct L as [E1 E2]. cbn [ZApiC.dc_total_out zinstC]. pz. rewrite zlength_rev_append.
    replace (zs_total_out (dz_z (ZHarnessC.c2_ds zinstC x')) =? zlength (ZHarnessC.c2_orev zinstC x') + zlength (@nil Z)) with true
      by (symmetry; apply Z.eqb_eq; change (zlength (@nil Z)) with 0; lia).
    replace (zs_total_out (dz_z (ZHarnessC.c2_ds zinstC x')) <=? N) with true by (symmetry; apply Z.leb_le; exact E2).
    cbn [andb]. intros H; discriminate H.
  Qed.
End C2.

Section U2.
  Local Abbreviation u2L := (ZHarnessC.u2L zinstC).

  Definition UI (dlen : Z) (x : u2L) : Prop :=
    JC (ZHarnessC.u2_is zinstC x) /\ bytes_okP (ZHarnessC.u2_rest zinstC x)
    /\ 0 <= ZHarnessC.u2_ain zinstC x /\ 0 <= ZHarnessC.u2_len zinstC x
    /\ ZHarnessC.u2_len zinstC x + ZHarnessC.u2_ain zinstC x = zlength (ZHarnessC.u2_rest zinstC x)
    /\ zlength (ZHarnessC.u2_rest zinstC x) <= ZApiC.ZC_UMAX
    /\ 0 <= ZHarnessC.u2_aout zinstC x /\ 0 <= ZHarnessC.u2_left zinstC x
    /\ ZHarnessC.u2_aout zinstC x + ZHarnessC.u2_left zinstC x <= dlen.

  Definition UM (x : u2L) : Z :=
    ZHarnessC.u2_left zinstC x + ZHarnessC.u2_len zinstC x + ZHarnessC.u2_ain zinstC x + ZHarnessC.u2_aout zinstC x.

  Lemma UI_init : forall dlen src, 0 < dlen <= ZHarnessC.ZBC_MAX -> zlength src <= ZHarnessC.ZBC_MAX -> bytes_okP src ->
    UI dlen (ZHarnessC.u2_x0 zinstC dlen src) /\ UM (ZHarnessC.u2_x0 zinstC dlen src) = dlen + zlength src.
  Proof.
    intros dlen src Hd Hs Hb. unfold UI, UM, ZHarnessC.u2_x0.
    cbn [ZHarnessC.u2_is ZHarnessC.u2_rest ZHarnessC.u2_ain ZHarnessC.u2_len ZHarnessC.u2_aout ZHarnessC.u2_left ZApiC.ic_init zinstC]. pz.
    pose proof (zlength_nonneg' _ src). unfold ZHarnessC.ZBC_MAX, ZApiC.ZC_MAX, ZApiC.ZC_UMAX in *.
    split; [| lia]. split; [exact JC_init|]. split; [exact Hb|]. repeat split; lia.
  Qed.

  Lemma u2_step : forall dlen x ok, 0 < dlen <= ZHarnessC.ZBC_MAX -> UI dlen x ->
    match ZHarnessC.u2_stepP zinstC ok x with
    | inl x' => UI dlen x' /\ 0 <= UM x' < UM x
    | inr (Some _) => True
    | inr None => False
    end.
  Proof.
    intros dlen x ok Hd (HJ & HB & Hain & Hlen & Hsum & Hrl & Haout & Hleft & Hle).
    unfold ZHarnessC.u2_stepP, ZHarnessC.u2_refill. cbn [ZApiC.ic_inflate zinstC].
    set (is := ZHarnessC.u2_is zinstC x) in *. set (rest := ZHarnessC.u2_rest zinstC x) in *.
    set (ain := ZHarnessC.u2_ain zinstC x) in *. set (len := ZHarnessC.u2_len zinstC x) in *.
    set (aout := ZHarnessC.u2_aout zinstC x) in *. set (left := ZHarnessC.u2_left zinstC x) in *.
    unfold ZHarnessC.ZBC_MAX, ZApiC.ZC_MAX, ZApiC.ZC_UMAX in *.
    set (ao := if aout =? 0 then (if 4294967295 <? left then 4294967295 else left) else aout).
    set (lf := if aout =? 0 then left - (if 4294967295 <? left then 4294967295 else left) else left).
    set (ai := if ain =? 0 then (if 4294967295 <? len then 4294967295 else len) else ain).
    set (ln := if ain =? 0 then len - (if 4294967295 <? len then 4294967295 else len) else len).
    assert (ER : (let '(ao0, lf0) := if aout =? 0 then (if 4294967295 <? left then 4294967295 else left, left - (if 4294967295 <? left then 4294967295 else left)) else (aout, left) in
                  let '(ai0, ln0) := if ain =? 0 then (if 4294967295 <? len then 4294967295 else len, len - (if 4294967295 <? len then 4294967295 else len)) else (ain, len) in
                  (ao0, lf0, ai0, ln0)) = (ao, lf, ai, ln)).
    { subst ao lf ai ln. destruct (aout =? 0); destruct (ain =? 0); reflexivity. }
    rewrite ER. clear ER.
    assert (Hao : 0 <= ao /\ 0 <= lf /\ ao + lf = aout + left).
    { subst ao lf. destruct (Z.eqb_spec aout 0) as [E|E]; [| lia]. destruct (Z.ltb_spec 4294967295 left); lia. }
    assert (Hai : 0 <= ai /\ 0 <= ln /\ ai + ln = ain + len /\ ai <= zlength rest).
    { subst ai ln. destruct (Z.eqb_spec ain 0) as [E|E]; [| lia]. destruct (Z.ltb_spec 4294967295 len); lia. }
    destruct Hao as (Ao1 & Ao2 & Ao3). destruct Hai as (Ai1 & Ai2 & Ai3 & Ai4).
    pz.
    set (inp := zfirstn ai rest).
    assert (Linp : zlength inp = ai) by (subst inp; rewrite zlength_zfirstn_min by exact Ai1; lia).
    assert (Hz : ZC (mkZCall inp ao (iz_z is))).
    { unfold ZC. cbn [zc_avail_out zc_input]. split; [lia|]. split; [rewrite Linp; lia|]. subst inp. apply bytes_okP_zfirstn. exact HB. }
    pose proof (JC_facts is HJ) as (HI & HUS & HQ).
    pose proof (ic_call_facts is inp ao ok HJ Hz) as CF.
    pose proof (inflate_p_pure (wans ok) (iz_s is) (mkZCall inp ao (iz_z is)) Z_NO_FLUSH (INV_check _ HI)) as EP.
    pose proof (inflate_m_post Z_NO_FLUSH (iz_s is) (mkZCall inp ao (iz_z is)) (wans ok) _ HI Hz EP) as [P1 _].
    pose proof (inflate_m_post2 Z_NO_FLUSH (iz_s is) (mkZCall inp ao (iz_z is)) (wans ok) _ HI Hz EP) as [Q1 _].
    unfold zic_inflate in CF |- *.
    destruct (inflate_p (wans ok) (iz_s is) (mkZCall inp ao (iz_z is)) Z_NO_FLUSH) as [[s' zr] asked]. cbn [fst snd] in *.
    cbn [zc_avail_out zc_input zc_strm] in P1, Q1. rewrite Linp in Q1.
    destruct CF as (HJ' & _ & _ & _).
    unfold ZHarnessC.u_step_ok. pz.
    replace (zlength (zr_output zr) <=? ao) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
    destruct (Z.eqb_spec (zr_rc zr) ZApi.Z_OK) as [E0|E0].
    - destruct (Q1 E0) as (C1 & C2 & C3). cbn [negb orb].
      replace (0 <=? zr_consumed zr) with true by (symmetry; apply Z.leb_le; lia).
      replace (zr_consumed zr <=? ai) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
      split.
      + unfold UI. cbn [ZHarnessC.u2_is ZHarnessC.u2_rest ZHarnessC.u2_ain ZHarnessC.u2_len ZHarnessC.u2_aout ZHarnessC.u2_left]. pz.
        split; [exact HJ'|]. split; [apply bytes_okP_zskipn'; exact HB|].
        unfold ZApiC.ZC_UMAX. rewrite zlength_zskipn' by lia. repeat split; lia.
      + unfold UM. cbn [ZHarnessC.u2_ain ZHarnessC.u2_len ZHarnessC.u2_aout ZHarnessC.u2_left]. subst ao lf ai ln. fold aout left ain len. lia.
    - cbn [negb orb]. exact I.
  Qed.

  Lemma u2_loop_nat : forall dlen n x, 0 < dlen <= ZHarnessC.ZBC_MAX -> UI dlen x -> UM x < Z.of_nat n ->
    match ZHarnessL.iterNL n (ZHarnessC.u2_stepP zinstC true) x with
    | inl _ => False
    | inr None => False
    | inr (Some _) => True
    end.
  Proof.
    intros dlen n. induction n as [|n IH]; intros x Hd HX HM.
    { exfalso. unfold UM in HM. destruct HX as (_ & _ & A1 & A2 & _ & _ & A3 & A4 & _). cbn in HM. lia. }
    cbn [ZHarnessL.iterNL]. pose proof (u2_step dlen x true Hd HX) as ST.
    destruct (ZHarnessC.u2_stepP zinstC true x) as [x'|[[x' e]|]]; [| exact I | exact ST].
    destruct ST as [HX' HM']. apply IH; [exact Hd | exact HX' | lia].
  Qed.

  Theorem u2_total : forall dlen src, 0 < dlen <= ZHarnessC.ZBC_MAX -> Prelim.zlength src <= ZHarnessC.ZBC_MAX -> Forall (fun b => 0 <= b < 256) src ->
    ZHarnessC.u2_pure zinstC dlen src <> None.
  Proof.
    intros dlen src Hd Hs Hb. pz. unfold ZHarnessC.u2_pure, ZHarnessC.u2_loop. rewrite ZHarnessL.iterZL_nat.
    destruct (UI_init dlen src Hd Hs Hb) as [HX0 HM0].
    assert (HM : UM (ZHarnessC.u2_x0 zinstC dlen src) < Z.of_nat (Z.to_nat (ZHarnessC.U2_FUEL dlen (Prelim.zlength src)))).
    { rewrite HM0. unfold ZHarnessC.U2_FUEL. pz. pose proof (zlength_nonneg' _ src). rewrite Z2Nat.id by lia. lia. }
    pose proof (u2_loop_nat dlen _ _ Hd HX0 HM) as L.
    destruct (ZHarnessL.iterNL _ _ _) as [x'|[[x' e]|]]; [destruct L | intros H; discriminate H | destruct L].
  Qed.

  Lemma u2_iter_UI : forall dlen k y x, 0 < dlen <= ZHarnessC.ZBC_MAX -> UI dlen y ->
    ZHarnessL.iterNL k (ZHarnessC.u2_stepP zinstC true) y = inl x -> UI dlen x.
  Proof.
    intros dlen k. induction k as [|k IH]; intros y x Hd HY Hk.
    - cbn [ZHarnessL.iterNL] in Hk. injection Hk as <-. exact HY.
    - cbn [ZHarnessL.iterNL] in Hk. pose proof (u2_step dlen y true Hd HY) as ST.
      destruct (ZHarnessC.u2_stepP zinstC true y) as [y'|r]; [| destruct r; discriminate Hk].
      exact (IH y' x Hd (proj1 ST) Hk).
  Qed.

  Lemma u2_reach_UI : forall dlen src x, 0 < dlen <= ZHarnessC.ZBC_MAX -> Prelim.zlength src <= ZHarnessC.ZBC_MAX -> Forall (fun b => 0 <= b < 256) src ->
    ZHarnessC.u2_reach zinstC dlen src x -> UI dlen x.
  Proof.
    intros dlen src x Hd Hs Hb [k Hk]. pz.
    exact (u2_iter_UI dlen k _ x Hd (proj1 (UI_init dlen src Hd Hs Hb)) Hk).
  Qed.

  Theorem u2_nomem : forall dlen src x, 0 < dlen <= ZHarnessC.ZBC_MAX -> Prelim.zlength src <= ZHarnessC.ZBC_MAX -> Forall (fun b => 0 <= b < 256) src ->
    ZHarnessC.u2_reach zinstC dlen src x -> ZHarnessC.u2_wants zinstC x = true ->
    exists x', ZHarnessC.u2_stepP zinstC false x = inr (Some (x', ZApi.Z_MEM_ERROR)).
  Proof.
    intros dlen src x Hd Hs Hb HR HW.
    pose proof (u2_reach_UI dlen src x Hd Hs Hb HR) as HX.
    pose proof (u2_step dlen x false Hd HX) as ST.
    revert HW ST. unfold ZHarnessC.u2_wants, ZHarnessC.u2_inp, ZHarnessC.u2_ao, ZHarnessC.u2_stepP.
    cbn [ZApiC.ic_inflate ZApiC.ic_wants_window zinstC].
    destruct (ZHarnessC.u2_refill zinstC x) as [[[ao lf] ai] ln].
    unfold zic_wants_window, zic_inflate.
    intros HW. pose proof (inflate_p_refused_zr 6%N g0 (iz_s (ZHarnessC.u2_is zinstC x))
                             (mkZCall (Prelim.ztake ai (ZHarnessC.u2_rest zinstC x)) ao (iz_z (ZHarnessC.u2_is zinstC x))) Z_NO_FLUSH HW) as RZ.
    cbv zeta in RZ. destruct RZ as (_ & _ & _ & RC). change (wans false) with (@None (blk * (Z -> Z))).
    destruct (inflate_p None _ _ Z_NO_FLUSH) as [[s' zr] asked]. cbn [fst snd] in RC |- *.
    rewrite RC. intros ST.
    destruct (ZHarnessC.u_step_ok ai ao (zr_consumed zr) (zr_output zr) Z_MEM_ERROR); [| destruct ST].
    change (Z_MEM_ERROR =? ZApi.Z_OK) with false. cbv iota. eexists. reflexivity.
  Qed.
End U2.

Theorem zinstC_ok : ZHarnessC.zapiC_ok zinstC.
Proof.
  constructor.
  -   cbn [ZApiC.zc_dstate ZApiC.zc_dwin ZApiC.zc_dprev ZApiC.zc_dhead ZApiC.zc_dpend ZApiC.zc_isize ZApiC.zc_wsize zinstC].
    repeat constructor; lia.
  -   intros n Hn. cbn [ZApiC.zc_bound zinstC]. unfold ZHarnessC.ZBC_MAX in *. unfold ZApiC.ZC_MAX in *.
    unfold compressBound_m. pose proof (cbound_range n ltac:(lia)) as R. unfold cbound in R.
    assert (A : Z.shiftr n 12 <= 256) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_le_upper_bound; lia).
    assert (B : Z.shiftr n 14 <= 64) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_le_upper_bound; lia).
    assert (C : Z.shiftr n 25 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
    rewrite wrap64_id by lia. lia.
  -   exact c2_total.
  -   exact u2_total.
  -   intros dlen src x1 ok Hd Hs Hb. unfold ZHarnessC.ZBC_MAX in *. unfold ZApiC.ZC_MAX in *. apply u2_two_trips; [unfold ZApiC.ZC_UMAX; lia | unfold ZApiC.ZC_UMAX; lia | exact Hb].
  -   exact u2_nomem.
Qed.
