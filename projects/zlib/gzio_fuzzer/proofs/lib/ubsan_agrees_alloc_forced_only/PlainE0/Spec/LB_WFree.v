(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/LB_WFree.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 226 lines of code are new or changed and 3 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl KInv MI_Tree MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_WFree MI_WFree2 MI_WKill MI_WNtf MI_WNtf2 MI_Cnt MI_Sim KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Tables LB_Inv LB_Sum LB_Kernel LB_Embed LB_Bound LB_WNtf LB_XferF LB_Tree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LB_WFree () := KReplay.lz_vm "#$/$I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6MI_Inv6extras00!t&q!s>$6mstate!t&q4KInv4mled00I47Corelib4Init9Datatypes4list00C!vNu3blk!vIv5lhead!u$s!s>$4aptr!vH,7Numbers7BinNums1Z!vf/!sD4N!y0yregion!whx4INVL!y025Logic2eq!yJ>6opt!tb%35stdpp4base6lookupI!s:'gma!s'%00C4!s:%7n!vR%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!xjv9s_!w0%sK!umC1!{<wrkin!{<y6r_kindK!u'|3I:!t%h7PlainE0!t1%LB!za$SINV00!t0~2AQ00C!{k73iff!{H1delet!zU+8fin_maps:map_!sB1!zq$B!zq$partial_alter!||83a!xi$!sA8not!s?,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Transitive!t9??eq_proper_proxy!u}4B!}S%!v$&_Som!v,19!v,$fmap!s=0:!s=$empty!sU6o!sU9merg!t+8old!#3=5finmapK!wC<1!wC8:not_eq_sym!}Nv:set_shadow!#9-v!t$%!#3Xw8s!u-&!t&v;set!#70&!t,wdrop!t-&K!#;@:1C!#3u|7ncarved!z/88!}{$d_rC56Stdlib6ZArith6BinInt1Z3add!#CR<bool00!u4~=is_metakind_bC!tW;3snd!#<5;4prod01!uY=sub!sC=div!#A@u8frontier!uI=fst!#EIvPGSZ!vI,!#EI52!sD=8po!#7]$03!si@!{6|Sum4msumI!xZA0K!zpA1!sFB2!u6~<zsum_map_ext!#:q3;map_to_listC4!zR&5Lists4List2In!y'vBc_avail!|y$_area!#5av5s_ctx!|x,N!|x+Nat1N3eqb!tDwr_len!x?~;msum!#Bl&!#5`|6apages!#MT9x!#QVxcptr!#MI'decidable;prod_!#Mg%!#N$2Z!#N$;>!s]$!#N'3!#NI,Z!sD-!#6rt5bslo!#6Rv7s_slots!#9;;2l!tEw;m_sizeclass!vMv2MR!#8XF!#8}G1!x=yize!vvv>MMAP_THRESHOLD!}$9or!}$x=size_to_!xD%!yg=e!#@@<mul!#HRvm_maple!#9vv;round_up_pg!t,v2IB!#5svUNIT!#8?}3MIS!#Nfu4ghdr!#NdzgroupsK!u+{!#3Mv6cnt_of!x7w9LB_Tables2S_!y@~4stdg!u7~les:std_nested!t7~les7bighost!t4~les7std!#DE~Inv3nsc!#6%vslot_start'!#PJ+!#J@$7ListDef3map!#3@vmeta!#3@w7!#U;$!#K;v4optr!s~v5m_mem!#l%C2!tIv6m_next!#5bvx_idl!#B2v!#Pp0count!#m6|1!t%}2!v:y!#S~$!sK$shift!#Cc<powK!#od~INV!#bm~v2LR!zwv4gcnt!#7s~CAP!#8z~n63!#>^~NCAP!yL~2AQ01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma MIS_sub st BL c c0 : MIS st (bl_remove c0 BL) c <= MIS st BL c.
Proof.
  unfold MIS. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg (fun k0 : blk => match slotcls st (bslot k0) with Some c' => (c' =? c) && (size_to_class (bsize k0) =? c - 1) | None => false end) l).
  destruct (match slotcls st (bslot k) with Some c' => (c' =? c) && (size_to_class (bsize k) =? c - 1) | None => false end); lia.
Qed.
Lemma LR_sub BL c c0 : LR (bl_remove c0 BL) c <= LR BL c.
Proof.
  unfold LR. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg (fun k0 : blk => negb (isbig k0) && (size_to_class (bsize k0) =? c)) l). destruct (negb (isbig k) && _); lia.
Qed.
Lemma n63_sub BL c0 : n63 (bl_remove c0 BL) <= n63 BL.
Proof.
  unfold n63. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg isbig l). destruct (isbig k); lia.
Qed.

Lemma In_bl_remove k c0 BL : In k (bl_remove c0 BL) -> In k BL.
Proof. induction BL as [|k' l IH]; cbn; [tauto|]. destruct (aptr_eqb (bslot k') c0); cbn; tauto. Qed.

Lemma SINV_drop_orph X st L BL LS P rid r : INVL X st L BL LS -> s_regions st !! rid = Some r -> r_kind r = RKGroup ->
  SINV X st BL -> AQ st BL P -> SINV X (drop_region rid st) BL /\ AQ (drop_region rid st) BL P.
Proof.
  ltac2:(KReplay.run1z (kr_t_LB_WFree ()) [] "#$bPp%1p%2p%3p%4p'2g0000g001Lg002hg004@S10g004`S11O1g0067Q!s8$7RS12O1pB1!sZ%8jS13Q13!s7+9HS14g009fS15g00;Bf7f6f5f4f3O5g00<ZS16g00=4S17Q15!t,$=VS18Q14Q!sZ$=jS19Q!sm$>>S1:g00>WS1;Q15O4S1<g00?5S1=!sW$:Q!s?+>f2g00?NS1?f7O1O6g00@kS1@Q15f1O2S1AO3Q!tL$AMS1Bg00BhS1Cf2!tS$DBS1DO3g00E]S1Ef:f9f7!s6$G?S1Ff:f8f6O3!tu+H_S1GQ16Q!u>&Q!u9'Q1<Q1>f1g00I8S1H!s<$<g00ILS1I!sJ+g00IhS1J!u=1O4S1Kf8Q1?f=O1O5S1LO6Q!u:%0O2S1M!ta$JHS1Ng00JcS1O!tS$4f8f1O3O1!ta?!s}'6Q1MO3S1PO2S1QO2g00K<p-0Q1Gg00L6!sj>2Q!uH'Q1Kf9Q1?f>!tw%RO6Q!w%%NQ!tc+9f2O3O1S1S!szA!sl%!sg%S1TO2S1Uf0!sq$T!st,2f9!st%VO2S1WQ1Wg00Lg!u0$WO2O9i205lemmapB0120g00MS!t9$9!w,+!v^$N7!s6-Q!yb-!sD%N!sD0J!sD2f!s61O!sd2OUS1X!sg0:g00Ol!s905!wQ&f8f1f0O@g00PES1YQ1QQ1W!|^%!ut$P!ut,1f8O3O!{0$ZQ1U!sK'Q!sN$S!vG$N!w+>3Q1?f?!w+%!yf$2O2S1[O3S1\!t3,3f:!t3%f0!s;,;f4!yqB!uF$A!t'-4O2S1]O3Q1Y!s]>6Q1?fB!s]-5O2O3S1^!tJ,6f=O3O1f0g00P`S1_Q14f=f6f1O4O4i212A2!x\$1i222A1!s2$2!vt$2n20010!s#$12!s/&i231H!sK$3Q1Z!yx'V!zt0:f3!uf%\!u~%!u6<4Q1?f@!u6-3O2S1`O3!sr,5f<!sr%Y!s:,=f6!s:%^Q!uF%6f=f0O4f1O4!uB%!u<C!u7%O4O2Q!#44@Q1?g00Q@S1a!}p'!{r,g00R^S1bO4S1cQ!#4K%bQ1c!{[/Q1b!#4F$df8g00T:S1e!#4K$g00UVS1fQ1Lf=O2O2O1S1g!#3d%Q1ZO2e!tlHW5S1hf8f=O2S1iO1S1j!sk/S1kei242rq!ul$4i251!s1%5!st'kpB1124!s+$5g00XTS1lQ13g00XnS1mf<O1O2!tX$3Q1mQ1hf7f<O2O1Q!sC&3g00ZQS1n!s\%ZoS1og00[LS1p!s9%[lS1qg00]US1r!tG%g00^2S1s!s4%f8f7O4S1tO3S1uO1g00^RS1vg00^oS1wg00_LS1xf=g00`hS1y!u5'tO3Q1u!tR$aES1zO2g00b]S1{g00c;S1|O1!s:$c`S1}n!x|'2!#=Q%d>S1~!wv-5g00e^S20!t-%O2S21Q!u=$Q1qQ!u3'f0O3S22O1S23Q1vQ1wQ1xf>Q!te'!sF%4Q22O3Q1zO2Q1{Q!tX%Q!tS3i262kr!wZ$6S25Q1LO6S26O2S27!tE$!w?%!ts0Q!tc+!tN-Q!ze,cQ1df:Q1ef?O1O5Q1f!#9q/:!#4}&5S28f?O2O2Q!t|G1!|K&6Q1RO6S29f0O3i271z!s=$7Q1nQ1BQ1D!s+$!u-$29Q1o!v_'BQ1pf0g00f>S2:Q2:g00f^i281xn011280003!t;%!vt7Q!yD+9f8O4S2;O3!wY+Q2;O3!w4E!vgGf?Q!x&J!v+-O2O3i291!x8%9g00g>Q21!wpH9Q1e!#>I$!wp$Rf>!wYUS2<Q!}v$hfS2=!vO'<Q!#<>,!#Cs$2>Q1LO!up$!{L'g00iCS2?Q21f0Q!sd/2>Q28O5O!zE+!{p41O3S2@O1S2A!uV<;Q1ef@!zH7;!#8S&5f@!uj$!|P+!s~$BQ2@!uwE!w#'!tO,f@Q!sbG000O!#HO%f!v%&Q!u|$!z$,1f0O4!v13!u8/=!#<u&5!vE%l!vE/f1O1!tc'7Q12!#5d$iZS2Cg00k@S2DfCO1O!wQ+3Q13f!uG&g00lYf1f5O2!|C$m6S2Ef4O1!#3F2:1ai2;4rid0i2<4off0n200112:00012012;12<S2FQ2Ef1O1n1!||'210!sL$!vECS2GO2!xr2!uS6Q2CQ2D!xm3>Q1e!u]$!xm4>Q1?!s@%fCO2O2S2H!v+%!txZ100Q2GO3e!ty>xQ2Hf2f1!ynL!se2fC!sdF!yp$e!|C;!yu,2f1O4S2IO3S2JO1S2K!tu/!#5P+!sH%LQ2J!{uM!sq,fCQ!sbG!u'%i2=2H!#>b$=!#>s$!#>n$!#B/$i2>1pi2?1n!yy&>01012112?129!sP$8O5!#:S9<!#:{%MQ1oQ1}Q26O2O3S2NeQ2NeQ1Cf7O1f4O6!#93&MQ27!vf$!so2!#Iy&O6S2Og00nO!sF9f8f7f5O9!sx+!t`6gO6Q2O!wt-!#<XFhf9f>O2S2P!#8yRj!t=1g0106S2QQ1iO1Q2Q!uL$3S2ReQ2RQ1YQ1Ef?Q2Pf<O3Q1F!s0$f:O3!s>$f>f<Q1Ef@Q1hf:f?O2S2Sf=O3f4Q11Q2?Q11f0fJO3g011XS2T!}]$2Q2T!#3q$!#Ld+20!}x%O2S2UO1S2VQ18g0122S2WQ2UQ19Q12g013!#F\'3g013hS2XO4S2Yg014A!vX-3Q2Xg014bO6S2ZQ2UO4S2[Q1=!tN$YQ!s:+\g015@S2]f3O1g016YS2^fO!#J7&2U!|<$2Q13!#73$O2S2_O3Q1Ng0184S2`g018PS2ag019oS2bfOf1O2O1S2cQ1{g01;ES2dQ!s%'g01;jS2e!wp%1S2fO1S2gO1!s4%hO2Q1NQ!s}$<OS2if4!tf$=hS2jO2S2kg01?JS2l!x0+?dQ!sM%O1S2mQ2aQ2bfPf2O2S2nO1S2o!#</'2mQ1vQ2o!y@,O3O2O2!#QH&!sK%cQ1{Q2e!s%0!t|%!s$'S2p!uz'AES2qQ2j!tR'2S2r!ti+AaS2sg01B>S2tQ2nO1!t%$d!s%E!t>/S2u!s/'v!s</wO2g01CZ!~-$oQ!vJ+E9!s?$FO!wM%xO3!uX'O2O2i2@1i!{v$@O2i2A1m!s3$A!sJ'i2B!#K\%B!v+$qg01GgS2yfMfKf0O3!v<'f!tT%zO2i2C1c!sY$C!{I&1!w8%7g01IFS2{!#MX%2Q2{!{2%!zC'{O4S2|!zW1!s:$}f2g01J`S2~fP!zM+{g01L<S30Q1@Q12f1O2f!uL$S31O3Q2`!xm&Qf2O2O1Q!yf%O!xH'tQ2bfRf3!#MV$}O3O1Q2qQ2s!sA&Sf4O2S3!s`$wO2!vt$sg01MVS33Q32!v}$O0S34Q2a!s6$!#3t$!yE2!wl/35!yw,!s+/i2D2ai!vS$D!s+$Ai2E1b!s1$E!vd2Q!v_12|Q2}f2Q2~fQ!v8$!ur$16Q1pg01PQS36fRf2O2Q2:!ze$!#R&&!ux'Sf3O2S37!u{&S38!sd+R1S39!uS$7O1O1!sh$!}I%38Q!#4p:2V!tk'UQ2[Q2\f7Q2^fV!tk$!#35$!tL%!wb$V!~~%g01SZS3:!s<+6O!vn%!zl$!z]%!s-$>!}V,OQ38O1!st'!w|'T!w|%;!w|&g01U@S3<!u<$;!sy%!{e,!wP2!wD+!w?'!uJ$2qQ1}f0O2Q2`f0!y\$O2S3=!#4F$VfS3>fQf!xi'!}s2e!}v,S3?!xy,O1S3@!tO-!|<5!xV=S!xV1!vi'T!{M'pO3Q2?!#8r$XES3AQ2bfUf!x%$}!v1$YdS3BQ11Q2WQ2]fSO4!v4'!v&=!tk+!tqB4Q2~!x\&!}[$Q!}V+3O2!tq$2S3C!u2,!w|$Wf4!}=+!y[96Q2^fX!#:%63f2O!xb$DO3!}w$!v+$Y!sx'!}E'!wD'S3E!}97!u]$@!s+$>!uu8g01Z@S3F!uq&3F!uq+3F!#4u/3FO4S3G!#4u/!s:%Hf1g01[ZS3IfT!uA'3Ff0O2S3J!up$g01]5S3Kg01^Mf1!|$$_fS3LQ12O1O3S3MQ2l!#4t%!sM$`Hf2O1Q!sH+O1S3N!xn%f3g01abS3OfW!|Z'!#3{-F2mr!uV$F!ub%!#5U%!vQ&!z|%g!zn,PQ2Q!z;$2Q1oQ1mfS!tm$c<S3QQ2D!sA$1!#PI$!#H%$!#l1@V!#l1'!sP$BQ1C!ug&dbO3S3R!t]&3P!#Ct%2E!u`$!#Cd&!|g-S!yl%TQ1m!y:$!~759i2G3rid!s3$G!toIW!to<f=S3UO3S3V!#5T0!#33$!#?5$!xD%WQ2qf0g01gXS3XQ2DfZ!vD,!{g%Ef3O1!#9Q$i>S3YQ3Sf0O2!u^$S3ZO3S3[O2i2H1jpB012H!uU7!uN-!u=%!uT?3Q1?!tV$!#oQ&!sPA[!sP1!u~$3O1Q!uy%\Q3!#k?,7!#g:$S3]!#<X,Ef6O1Q2Ef5!z_%!}45S3^!zY1I2r2!uJ$Ii2J2r1!s2$Ji2K4rid!s@%Ki2L4rid!sB%L!wA-Q!w0%W!w0%!y]0!v}$!sF&XO!#=H'!#D-%!#={%Q3S!y`+Q3P!#8x+g01i[fYQ1hfSfXO2S3_fVf<!#IX-WO3!#;aA!#I;$2[Q2\Q!#H9$Q2^Q1hfWf\O2S3`!#;p,N!#@T'Q3`!#Gq%3aQ!#G@'kQ!#Fz&Q!#Fl&Q1hfXf]O2S3bf!{}$cO1S3d!#Fv13d!#Fv?3a!#9>$1NQ!#FA&!#<R%3c!#AG&!#D{2!#=?/A!#:{/Bef!#KO$qQ2yQ1hfTfYO2S3efWf0O3Q2z!sU$12Cef:!#;OJQ1hfVf[O2S3f!#;Y'S3g!vR0!#l>$3h!#D+6Q3b!#A3$i!#A3'jO1S3k!#D6-Q1hfYf^O2S3l!#?B$mO1S3n!uz$S3o!yI'3Q3mO1Q!#D<%!sJ$p!yW%!#C{9!#9\4ef9!ur,3g!ty$pQ36!u>&!#CH-3j!sD'!#C#$iO!#C#1j!#C#QQ1hf[f`O2S3q!#C17Q3q!z?%Q!#C,&Q3q!#C-E3k!yi'oQ3<Q!v3$!#BaKef8!sa$=Q2`Q3>Q1hfUfZO2S3rf!vz$!#Az1ef7!v`43Q3h!#AK,Q3AQ3iQ1}O2Q!#A;-[!#A;Def6Q!#A>OQ3b!zW%!#@~+3n!#@sAQ1hfZf_O2S3s!sc%!#@f-Q3q!#@g%!#@UVef5Q!#@?%!#@S53GQ3Hf1Q3IQ3r!tI%JO3Q!#?X$!#?:+Q3Of]!#?54!t0$!#?/%eQ1n!v<$mfXO1!~W'sQ3PQ2QQ3e!#?&%f0Q3QQ2D!s8$S3tO1S3u!#3P'!#o&$3Q2Q!sk3!#;e$oQ1mfYO1Q!sZ/f4!t0$_O1S3vfJO6Q1m!s5&wfKO6!tW,3v!sk%3w!tS'!sL$x!#8W$!u85!#>qFQ!#47%1MO3Q!#@O$3Tf4O!#=G;!u_'!t&Hr!t&+S3yQ3R!sI'N!s`Dl!#@X,!sT?2Q1?f_!#>,,!$-1+Z!$&-$!u9%S3z!tEEf^!tD-!$+++Y!so%!tTBQ!{c&1AO3S3{!#3R&{Q!$+KD!#<-$1[!tE/3f[!u6/fR!#dq$f1n211100001012!#aZ$0!#eA-S3|!t0&3z!wy$!#}4%S3}f0f4f3f2O3S3~!tfA4Q1?!|B$6Q!$&504fX!$/3%40!siA5!vp-]O3S41!$&{-!vs$S42!#GY5!sr$zO2Q!#GL$Q1m!xP$!$+@@7!vg-@Q15f!#gE$4!u1-8f\!tC%4f=f9f8f1f6O4i2M2_!$,o$M!s+$=!$++5!w-+212=!s+$3i2N2K!#ia$N!s^%!wL/Q!}s&!wP&y!|j+!~<$`!#Ih8!|p%e!s[-VQ3|Q3}Q3~Q!w5%41Q4!#;f1NQ!#I&%!#DS$Q3q!#H~46O1Q3Z!#;:'H!vk$43Q44f<!v%,!u{U!uu<!u9/!t|Ab!t|+3[!tm,!v;A!xf%!#JOB!w-%!}H&4!sTEb!sT-6Q!#JE$3]!sO'!#4bC1hf^fcO2!#4hNd!#4h7_!#4h/47!#4hEc!#4h7^!#4hH1hf_fd!u0'!uv$8!#4n%48!#4nEe!#4n7`!#4n/W!#4nJ!t,&47!#4k-f0f9f7f5!vsC9Q1?fb!~d-7O2!td/9f]!v1'!sm?:!vq-!sm$8!sm1:!vx%!#P?/9!#P?$8!#P?$!#4Z?<!vS-!t,$:!t,1=fa!t,%!z8Mdfi!z8Qj!z88e!z819!z8Fi!z88d!z8Lefj!z80:!z8':!z8Fk!z88f!z80]!z8S9!z82>!#v4&!t]?>Q1?fh!xB-<!xB1>fc!z8G?!vq-!sm$=!sm1?!vx%!z80?!z8%>!z8FA!vS-!t,$?!t,1Bfg!sj$FfDfCfBfAf7f1f>f=f<O!#}7$Mi2O2H!#7N$O!#8sAO!#8s,Mi2P2H!$AV$P!$AV>212P!#<P&Q2NE!sX$Qi2R2K!tD%Ri2S2K!sp%S!tV%!s|%!s+$I!s+$Ji2T2q!sV%Ti2U2q!sV%U!v+$!v/%5Q45Q46Q!#Zg0!xd$I!s+$J!s+$K!s+$L!#J?7!#Z\,3tO1S4;!#Z[<!#G4$!#Z\:f!#ZW2!t}$7f0Q!#I|+!t</xO!#[n8!tP$!#[e9!#L5&!t5/eO@i2V8qm_shift!tD$Vi2W7qm_dis!s7%Wi2X6qm_len!s6$Xi2Y6qm_brk!s6$Yi2Z8qm_pages!s8$Zi2[7!sX$a!sI%[i2\7qg_ho!sz&\i2]5qg_6!y5%]i2^8qg_small!s8$^i2_6qg_std!s6$_i2`6qg_map!s6$`i2a6qb_mi!tA%ai2b6qb_cl!s6%bf<f;f:f9f8!$Wr+f!$Hi$=n30!z:,=112b12a12`12_12^12]12\12[12Z12Y12X12W12VQ1F!~k%Q1FQ2Sf=f;O3f3Q!#UF%qg01k=S4<fCf1O2fAf1!#Cn/12C!sQ/l[S4=fF!#q>$og01n3S4>fB!#qO'uO1S4?!#Vq/12C!sc%oRS4@fCO1fAQ2p!x{'1mfFO1g0211S4AfB!z,%!zi%}fDf0!t^&12Cg022QQ1hfCfHO2S4B!~R$4!to+Q4<fH!u=$F!u=5e!uk-Q4=Q1hfEfJO2!uB&Q4>!uN&!u55ef!tx$4@fFO1fD!u3&!|l-H!|l'f0Q4AfE!tJ%!{s$1Q1mQ4BO1S4Cf;!{{%4CQ4AfD!sk$f0!uc,E!uc/eO8i2c4aq_!#3'$ci2d9aq_carve!yu%di2e6aq_big!s6$ei2f8aq_slot!yg%fi2g7aq_live!s7$g!yh-5!yh05112g12f12e12d12cO4i2h2A!#5/$hi2i2NC!s2$ii2j2RG!s2$ji2k3HAQ!t'$ki2l2S!#4|$li2m1K!s1$mi2n2H!$Cn$ni2o3INV!s3$o!s+$!#7J$Gi2p1!u`%pi2q2L!#5}$qi2r2BL!s2$ri2s1!s1%si2t2!}L&ti2u1X!s1$uo").
Qed.

Lemma SINV_X X X' st BL : x_idle X' = x_idle X -> SINV X st BL -> SINV X' st BL.
Proof. intros E S. destruct S. constructor; auto. rewrite E. auto. Qed.

Lemma AQ_sub st BL P c0 : AQ st BL P -> AQ st (bl_remove c0 BL) P.
Proof.
  intros A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  - intros c Hc. pose proof (LR_sub BL c c0). specialize (A1 c Hc). lia.
  - pose proof (n63_sub BL c0). lia.
Qed.

Lemma AQ_ctrl st st1 BL P : ctrl_eq st st1 -> AQ st BL P -> AQ st1 BL P.
Proof.
  intros CE A. destruct A as [A1 A2 A3 A4 A5]. constructor; auto.
  - intros c Hc. unfold gcnt, MR, get_meta_rec. rewrite (ce_groups _ _ CE), (ce_metas _ _ CE). apply A2. exact Hc.
  - unfold ncarved. rewrite (ce_metas _ _ CE). exact A4.
Qed.

Lemma mask_le0_zero x : 0 <= x -> (forall i, 0 <= i -> Z.testbit x i = true -> i <= 0) -> Z.testbit x 0 = false -> x = 0.
Proof.
  intros Hx Hb H0. apply Z.bits_inj_0. intros j.
  destruct (Z_lt_dec j 0) as [Hn|Hn]; [apply Z.testbit_neg_r; lia|].
  destruct (Z.testbit x j) eqn:E; [| reflexivity]. exfalso.
  pose proof (Hb j ltac:(lia) E). assert (j = 0) by lia. subst j. rewrite H0 in E. discriminate.
Qed.

Record SINVx (X : extras) (st : mstate) (BL : list blk) (ex : option aptr) : Prop := mkSINVx {
  sx_cls : forall k, In k BL -> exists m i, s_slots st !! bslot k = Some (m, i)
      /\ (m_sizeclass (MR st m) < 48 -> bsize k < MMAP_THRESHOLD
            /\ (size_to_class (bsize k) = m_sizeclass (MR st m) \/ size_to_class (bsize k) = m_sizeclass (MR st m) - 1))
      /\ (m_sizeclass (MR st m) = 63 -> MMAP_THRESHOLD <= bsize k /\ m_maplen (MR st m) * 4096 = round_up_pg (bsize k + IB + UNIT));
  sx_mis : forall c, MIS st BL c <= 13;
  sx_map : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) < 48 -> m_maplen (MR st m) <> 0 ->
      m_maplen (MR st m) * 4096 <= cnt_of (MR st m) * S_ (m_sizeclass (MR st m)) + 4111;
  sx_std : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> stdg st m = true ->
      (m_maplen (MR st m) = 0 <-> std_nested (m_sizeclass (MR st m)) = true)
      /\ (m_maplen (MR st m) = 0 -> exists p i, s_slots st !! b = Some (p, i) /\ m_sizeclass (MR st p) = bighost (m_sizeclass (MR st m)))
      /\ (m_maplen (MR st m) <> 0 -> m_maplen (MR st m) * 4096 = std_len (m_sizeclass (MR st m)));
  sx_small : forall c, 0 <= c < 48 -> nsc st c < 160;
  sx_63 : forall b m ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_sizeclass (MR st m) = 63 -> Some m <> ex ->
      In (slot_start' (MR st m) 0) (map bslot BL);
  sx_host : forall b m ai p i, s_groups st !! b = Some (mkGhdr (Some m) ai) -> m_maplen (MR st m) = 0 ->
      s_slots st !! b = Some (p, i) -> m_sizeclass (MR st p) <= 23;
  sx_leak : forall m mr, s_metas st !! m = Some mr -> m_mem mr = None -> m_next mr <> None \/ In m (x_idle X);
  sx_pages : 101 * apages st <= ncarved st + c_avail_meta_count (s_ctx st);
  sx_brk : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKBrk -> 101 * (r_len r / PGSZ - 2) <= ncarved st;
  sx_len : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKMeta ->
      exists j, 1 <= j <= c_meta_alloc_shift (s_ctx st) /\ r_len r = 2 ^ j * PGSZ;
  sx_dist : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 ->
      r_kind r1 = RKMeta -> r_kind r2 = RKMeta -> rid1 <> rid2 -> r_len r1 <> r_len r2;
  sx_shift : 1 <= c_meta_alloc_shift (s_ctx st) -> 101 * (2 ^ c_meta_alloc_shift (s_ctx st) - 1) <= 2 * ncarved st + 101
}.

Lemma SINVx_xfer X1 X2 st1 st2 L1 L2 BL LS1 LS2 P ex :
  INVL X1 st1 L1 BL LS1 -> INVL X2 st2 L2 BL LS2 -> x_idle X2 = x_idle X1 -> FFR st1 st2 -> AQ st1 BL P -> SINVx X1 st1 BL ex ->
  (forall b m ai, ex = Some m -> s_groups st2 !! b = Some (mkGhdr (Some m) ai) -> False) ->
  SINV X2 st2 BL /\ AQ st2 BL P /\ (forall c, 0 <= c < 48 -> gcnt st2 c <= gcnt st1 c) /\ ncarved st2 = ncarved st1.
Proof.
  intros I1 I2 ID F A S EX. destruct S.
  eapply (SINV_xfer X1 X2 st1 st2 L1 L2 BL LS1 LS2 P ex); eauto.
Qed.

Lemma bl_remove_map' c BL : map bslot (bl_remove c BL) = ap_remove c (map bslot BL).
Proof.
  induction BL as [|k BL IH]; cbn; [reflexivity|]. destruct (aptr_eqb (bslot k) c); [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.

Lemma SINVx_prefix X X' st st1 L BL LS c m i ex :
  INVL X st L BL LS -> ctrl_eq st st1 -> x_idle X' = x_idle X -> s_slots st !! c = Some (m, i) ->
  (m_sizeclass (MR st m) = 63 -> ex = Some m) ->
  SINV X st BL -> SINVx X' st1 (bl_remove c BL) ex.
Proof.
  intros INV CE ID Hs HEX S.
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE)).
  assert (NC : ncarved st1 = ncarved st) by (unfold ncarved; rewrite (ce_metas _ _ CE); reflexivity).
  assert (AP : apages st1 = apages st).
  { unfold apages, regions_l, frontier. rewrite (ce_regions _ _ CE), (ce_ctx _ _ CE). reflexivity. }
  assert (SCL : forall s, slotcls st1 s = slotcls st s) by (intros s; unfold slotcls, cls; rewrite (ce_slots _ _ CE); destruct (s_slots st !! s) as [[? ?]|]; [rewrite MR1|]; reflexivity).
  assert (STD : forall x, stdg st1 x = stdg st x) by (intros x; unfold stdg, cls; rewrite !MR1; reflexivity).
  destruct S. constructor; rewrite ?(ce_slots _ _ CE), ?(ce_groups _ _ CE), ?(ce_metas _ _ CE), ?(ce_regions _ _ CE), ?(ce_ctx _ _ CE), ?NC, ?AP, ?ID; auto.
  - intros k Hk. destruct (qb_cls k (In_bl_remove _ c _ Hk)) as (m0 & i0 & H0 & H1 & H2). exists m0, i0. rewrite !MR1. auto.
  - intros c'. etransitivity; [| apply (qb_mis c')]. etransitivity; [| apply (MIS_sub st BL c' c)]. apply Z.eq_le_incl. unfold MIS. apply zcount_ext. intros k _. rewrite SCL. reflexivity.
  - intros b m' ai Hg. rewrite !MR1. intros A1 A2. exact (qg_map _ _ _ Hg A1 A2).
  - intros b m' ai Hg. rewrite STD, !MR1. intros SG. destruct (qg_std _ _ _ Hg SG) as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [| exact Q3].
    intros Z0. destruct (Q2 Z0) as (p' & i' & Hs' & E'). exists p', i'. rewrite (MR1 p'). auto.
  - intros c' Hc'. replace (nsc st1 c') with (nsc st c'); [apply qg_small; exact Hc'|].
    unfold nsc, gmetas, groups_l, cls. rewrite (ce_groups _ _ CE). apply zsum_map_ext. intros mb _. rewrite STD, MR1. reflexivity.
  - intros b m' ai Hg C63 NE. rewrite !MR1 in C63 |- *. rewrite bl_remove_map'. apply in_ap_remove; [exact (qg_63 _ _ _ Hg C63)|].
    intros E. pose proof (is_total _ _ _ IS b m' 0 (ex_intro _ ai Hg) ltac:(pose proof (g_li _ _ _ _ _ _ (ig_ok _ _ _ IG _ _ _ Hg)); lia)) as T.
    rewrite E, Hs in T. assert (m' = m) by congruence. subst m'. apply NE. symmetry. apply HEX. exact C63.
  - intros b m' ai p' i' Hg. rewrite !MR1. intros Z0 Hs'. exact (qg_host _ _ _ _ _ Hg Z0 Hs').
Qed.

Lemma SINV_SINVx X st BL : SINV X st BL -> SINVx X st BL None.
Proof. intros S. destruct S. constructor; auto. intros b m ai Hg H63 _. eauto. Qed.

Section FREEQ.
Variables (st : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (P : Z -> Z) (c : cptr) (off n : Z) (B : Z).
Hypothesis INV : INVL x0 st L BL LS.
Hypothesis SI : SINV x0 st BL.
Hypothesis HAQ : AQ st BL P.
Hypothesis Hk : In ((c, off), n) BL.
Hypothesis HB : PHI P + R63 BL <= B + 3 * PGSZ.

Theorem free_fq :
  fqtree B L (free st (Some (aadd c (UNIT * off))))
        (fun L' st' => exists LS', INVL x0 st' L' (bl_remove c BL) LS' /\ SINV x0 st' (bl_remove c BL) /\ AQ st' (bl_remove c BL) P).
Proof.
  pose proof (free_INVL_closed st L BL LS c off n INV Hk) as FT.
  destruct (free_prefix st L BL LS c off n INV Hk) as (m & bm & i & FH & CE1 & STR1 & Hs & INV1 & Hm1 & Hi & Ec & NA & NF & SC & AGREE).
  cbn zeta in FH, INV1, Hm1, Hi, Ec, NA, NF, SC, AGREE.
  set (p := aadd c (UNIT * off)) in *. set (st1 := wr16 (aadd p (-2)) 0 (wr8 (aadd p (-3)) 255 st)) in *.
  unfold free in FT |- *. rewrite FH in FT |- *. cbn [sbind] in FT |- *.

  assert (LB0 : gm L + BB L <= B).
  { pose proof (regions_bound x0 st L BL LS P INV SI HAQ eq_refl) as R1. pose proof (ledger_bound x0 st L BL LS INV) as R2.
    unfold ORPH in R1. cbn [x_orph x0] in R1. lia. }
  assert (MR1 : forall x, MR st1 x = MR st x) by (intros; apply MR_ext; exact (ce_metas _ _ CE1)).
  assert (HAQ1 : AQ st1 (bl_remove c BL) P) by (apply (AQ_ctrl st st1); [exact CE1| apply AQ_sub; exact HAQ]).
  pose proof INV1 as (IR1 & IA1 & IM1 & IL1 & IG1 & IS1 & ISH1).
  destruct Hm1 as [ai Hg1].
  pose proof (ig_ok _ _ _ IG1 _ _ _ Hg1) as GO1.

  assert (GPOS : forall g, In g (ld_groups L) -> 0 <= snd g).
  { intros g Hg. apply (Permutation_in _ (ir_groups _ _ _ IR1)) in Hg. apply in_map_iff in Hg as ([rid r] & <- & Hin). cbn.
    apply filter_In in Hin as [Hin _]. apply mtl_in in Hin. pose proof (ir_shape _ _ _ IR1 _ _ Hin) as (_ & _ & L0 & _). lia. }

  pose proof (g_masks _ _ _ _ _ _ GO1) as (M1 & M2 & M3 & M4 & M5 & M6). pose proof (g_ai _ _ _ _ _ _ GO1) as AI.
  assert (C63 : m_sizeclass (MR st1 m) = 63 ->
            m_freed (MR st1 m) = 0 /\ m_avail (MR st1 m) = 0 /\ m_last_idx (MR st1 m) = 0 /\ i = 0 /\ okay_to_free st1 m = true).
  { intros H63. pose proof (g_sc _ _ _ _ _ _ GO1) as [[R48 _]|(_ & LI0 & ML & NL)]; [lia|].
    assert (Hi0 : i = 0) by lia. unfold tbit in NA, NF. rewrite Hi0 in NA, NF.
    assert (FZ : m_freed (MR st1 m) = 0) by (apply mask_le0_zero; [exact M2| intros j Hj Hb; pose proof (M4 j Hj Hb); lia| exact NF]).
    assert (AZ : m_avail (MR st1 m) = 0) by (apply mask_le0_zero; [exact M1| intros j Hj Hb; pose proof (M3 j Hj Hb); lia| exact NA]).
    split; [exact FZ|]. split; [exact AZ|]. split; [exact LI0|]. split; [exact Hi0|].
    unfold okay_to_free. change (get_meta_rec st1 m) with (MR st1 m). rewrite (g_freeable _ _ _ _ _ _ GO1), H63. reflexivity. }
  unfold free_tail in FT |- *. change (get_meta_rec st1 m) with (MR st1 m) in FT |- *.
  apply ftree_guard_inv in FT as [GC FT]. apply fqtree_guard; [exact GC|].
  destruct (negb ((m_freed (MR st1 m) =? 0) || (Z.lor (m_freed (MR st1 m)) (m_avail (MR st1 m)) + bit i =? mask_upto (m_last_idx (MR st1 m))))) eqn:BR.
  -
    cbn [fqtree ftree ret] in FT |- *. destruct FT as [LS' INV']. exists LS'. split; [exact INV'|].
    assert (N63 : m_sizeclass (MR st1 m) <> 63).
    { intros H63. destruct (C63 H63) as (FZ & _). apply Bool.negb_true_iff in BR. apply Bool.orb_false_iff in BR as [BR1 _]. apply Z.eqb_neq in BR1. exact (BR1 FZ). }
    assert (F : FFR st1 (upd_meta m (m_set_freed (m_freed (MR st1 m) + bit i)) st1)).
    { apply FFR_upd_meta; [exact (g_present _ _ _ _ _ _ GO1)| intros r; destruct r; reflexivity| intros r Hr; destruct r; exact Hr]. }
    destruct (SINVx_xfer (xpend x0 (Some c)) x0 st1 _ L L (bl_remove c BL) LS LS' P None INV1 INV' eq_refl F HAQ1
               (SINVx_prefix x0 (xpend x0 (Some c)) st st1 L BL LS c m i None INV CE1 eq_refl Hs ltac:(intros H63; exfalso; apply N63; rewrite MR1; exact H63) SI)
               ltac:(intros; discriminate)) as (S' & A' & _).
    split; [exact S'| exact A'].
  -
    set (K := fun (st2 : mstate) (mi : mapinfo) => match mi with
          | Some (base, len) => if negb (len =? 0) then SVis (EMunmap (conc st2 base) len) (fun ru : Z => if munmap_answer_ok ru then ret (drop_region (fst base) st2) else bad_answer (ret st1)) else ret st2
          | None => ret st2 end) in FT |- *.
    destruct (ntf_allQ mstate FUEL dec_hdr dec_hdr (dec_hdr_ok mstate) (dec_hdr_ok mstate) (xpend x0 (Some c)) st1 L (bl_remove c BL) LS m bm i K (ret st1)
                INV1 (ex_intro _ ai Hg1) Hi ltac:(cbn; rewrite Ec; reflexivity) eq_refl eq_refl ltac:(unfold FUEL; lia) ltac:(unfold FUEL; lia))
      as (st' & mi & LS' & EQ & _ & [RG SEC] & [F CASE] & POST).
    rewrite EQ in FT |- *.
    set (ex := if m_sizeclass (MR st1 m) =? 63 then Some m else None).
    assert (SX1 : SINVx (xpend x0 (Some c)) st1 (bl_remove c BL) ex).
    { apply (SINVx_prefix x0 (xpend x0 (Some c)) st st1 L BL LS c m i ex INV CE1 eq_refl Hs); [| exact SI].
      intros H63. unfold ex. rewrite MR1, H63. reflexivity. }

    assert (EXG : forall st2, FFR st1 st2 -> (forall X2 L2 LS2, INVL X2 st2 L2 (bl_remove c BL) LS2 ->
              (s_groups st2 !! bm = None \/ ((Z.lor (m_freed (MR st1 m)) (m_avail (MR st1 m)) + bit i =? mask_upto (m_last_idx (MR st1 m))) && okay_to_free st1 m) = false) ->
              forall b m0 ai0, ex = Some m0 -> s_groups st2 !! b = Some (mkGhdr (Some m0) ai0) -> False)).
    { intros st2 F2 X2 L2 LS2 INV2 CASE2 b m0 ai0 Hex Hb. unfold ex in Hex.
      destruct (Z.eqb_spec (m_sizeclass (MR st1 m)) 63) as [H63|]; [| discriminate]. assert (m0 = m) by congruence. subst m0.
      destruct (C63 H63) as (FZ & AZ & LI0 & Hi0 & OK).
      destruct CASE2 as [GONE|CF].
      - pose proof (im_hdr _ _ _ (proj1 (proj2 (proj2 INV2))) _ _ Hb) as (m' & Em & MEM & _). cbn in Em. assert (m' = m) by congruence. subst m'.
        destruct (ffr_meta _ _ F2 m) as [G|[Z2 _]]; [| rewrite MEM in Z2; discriminate].
        pose proof (im_hdr _ _ _ IM1 _ _ Hg1) as (m'' & Em'' & MEM1 & _). cbn in Em''. assert (m'' = m) by congruence. subst m''.
        unfold geom in G. rewrite MEM, MEM1 in G. assert (b = bm) by congruence. subst b. rewrite GONE in Hb. discriminate.
      - rewrite FZ, AZ, LI0, Hi0, OK in CF. cbn in CF. discriminate. }
    destruct mi as [[base len]|].
    + destruct POST as (r & Hb0 & Hr & Kr & Elen & Lpos & INV'). cbn [K] in FT |- *.
      replace (negb (len =? 0)) with true in FT |- * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
      cbn [ftree] in FT. destruct FT as [PRE FK].
      apply fqtree_vis; [reflexivity| reflexivity| exact PRE| |  |].
      * intros z Hz. etransitivity; [apply lbytes_event_post_munmap; exact GPOS| exact LB0].
      * intros a Ha. specialize (FK a). rewrite Ha in FK. cbn [answer_ok] in Ha. rewrite Ha in FK |- *.
        cbn [fqtree ftree ret] in FK |- *. destruct FK as [LS'' INV'']. exists LS''. split; [exact INV''|].
        destruct (SINVx_xfer (xpend x0 (Some c)) _ st1 st' L L (bl_remove c BL) LS LS' P ex INV1 INV' eq_refl F HAQ1 SX1
                   (EXG st' F _ L LS' INV' ltac:(destruct CASE as [G|[? _]]; [left; exact G| discriminate]))) as (S' & A' & _).
        destruct (SINV_drop_orph _ st' L (bl_remove c BL) LS' P (fst base) r INV' Hr Kr S' A') as [S'' A''].
        split; [| exact A'']. exact (SINV_X _ x0 _ _ eq_refl S'') || exact (SINV_X (xorph (xpend (xpend x0 (Some c)) None) (Some (fst base))) x0 _ _ eq_refl S'').
      * intros a Ha. specialize (FK a). rewrite Ha in FK. cbn [answer_ok] in Ha. rewrite Ha. exact I.
    + cbn [K fqtree ftree ret] in FT |- *. destruct FT as [LS'' INV'']. exists LS''. split; [exact INV''|].
      destruct (SINVx_xfer (xpend x0 (Some c)) _ st1 st' L L (bl_remove c BL) LS LS' P ex INV1 POST eq_refl F HAQ1 SX1
                 (EXG st' F _ L LS' POST ltac:(destruct CASE as [G|(_ & _ & G)]; [left; exact G| right; exact G]))) as (S' & A' & _).
      split; [exact S'| exact A'].
Qed.
End FREEQ.
