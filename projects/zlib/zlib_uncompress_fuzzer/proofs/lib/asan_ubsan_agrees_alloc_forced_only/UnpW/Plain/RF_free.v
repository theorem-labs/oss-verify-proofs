(* reloc-zl14c *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_enframe MallocBlocks MallocHINV MallocFacts_B MallocFacts_B_reach.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A MallocKit_B MallocKit_B2 MallocModel_B MallocKit_B3 MallocFacts_Bpres F_mm_syscalls F_ntf F_free_C F_free_K F_free.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B2 RMallocKit_B3 RF_get_meta RF_mm_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RF_free_A RF_free_B RF_free_C RF_ntf RF_free_K.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_free () := KReplay.lz_vm "#$?$I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00I47Corelib7Numbers7BinNums1N00!tX~!tX+region00I45stdpp9bitvector;definitions2bv00K!t{?2!sD=8positive!sKI3!v3,4Init9Datatypes6opt!t{&!tX<Z00C:!vUyUnpW5Plain:R!v\%Rep5rmrepC!wp~!wp&;drop_!wu%!v@25Logic2eq00C3!x5%4base6lookupI!s:'gma!s'%00C!x]&7n!v^%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!uw~!uw'9s!ut&sK!y7C1!|H~!|H'5rkind00!up~!up'6r_kindK!uK~!uK13!uKz3Lib5Frame5munch!x7<4list02!~h<4prod!#4@-!sF81!#4`=Z!#4;H1!xM~!xM-baseC56Stdlib6ZArith6BinInt1Z3add!#3g~!#3g&round_up_pg!t=~!t='5r_len!xpB1!v3<2le!zc~8RunConst4ATOP!#6m73a!~\$!#9b~!#9b2;r!#5W%_wf!tG~!tG59rmrep_ctx!tE~!tE5=!tE%globals!w1~!w17!tI$area!tG~!tG6<!uj&roup!tH~!tH=shadow!tH~!tH58rstatics!~L>t!#7r?!#3-<6modulo!#9@<bool!#=\~!#=\';ranges_free!xG~!xG7ef_reservedK!v#A1C!#5B7not!#EJ8or!vZ|!#C}&!u>+5lr_lo!#Ca~!#Ca%4area!y&~!y&,4aptr!#HA'decidable;prod_!#H_%!#Hx2Z!#Hx;>!s]$!#H{3!#IA,Z!sD-!uT~!uT&7s!#6?$!#Ku9x00C!zL;3fst!sC=snd!xu~!xu+ghdr!xu~!xu,8s!#8?&!|YzCommon7RunDraw:atop_rang!#47~!#474Br!#44&_disjoint!tN~!tN&=!tN&Kit_B2F!#;'$transport!sh%'!#HJ<p!#;R~!#;R&<!tr/8rrepfoo!v:~!v:9@rgr!#V`&_addr!#H/}3Mem2wa!#9d78eq_ind_r!#Q<~Frame7outsideK!#IW;1!|/~!|/54RCTX!t@~!t@56RMLOCK!#H&~!#H&4RNEED_LOCKS!tG~!tG&4PImg:RPAGE_SIZE!#=l~!#=l&conc!#:?~!#:?%7cellva!#F=~!#F=+9cell_rea!#W2~!#W2&:get!#KP&!#7A;subK!w'~!w'3!~i~!~i68RGOT_SSP!tD~!tD5:RSSP_GUARDI4!w>&9micromega:ZM!s1';!wS%!t^$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#LA;3nat!sEC1!u2N1I!#]D@!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!zzF3Op2!u38!sp23!sIE1K!w,A1!#olC!t}J3!x]<8B!v;&!sH6!|2-CZ!sT$Checker_sound!#B072eq01!srA=!sr0!sR6!{\&4find!#5q~!#5q4rarea_conc!#F475proj1!w9I!#9A~!#9A4;rgroup!u1%!#xn/delet!#U~'8fin_maps:map_!sB14gmapBgmap_partial_alter!sb4B!#x^$!se&_Som!sj19!sj$fmap!s=0:!s=$empty!sU6o!sU9merg!t+8old!#zH5finmap!wA~!wA&9RF_free_CErerrno_avoids_!#O>%!#X]75False00!#@};>pow_pos_nonneg!sk84Tru!sj?:pow!sf&!|i69SatDivModCZ_mod!sP&!sW'!s{;7div_mod!#C/<mul!sC=div!sC<=mod!uj$bound!sMAneg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w+=1!#QT}9LiaTuning9zify_done!#;4E6!#4G76!#SU$!sB87f_equal!s_<sym!|?~!|?3K:rconc_drop!#g|~!#g|-<!t@$!#XD$'!tC~!tC0;lr_lo!#a'$!#6A3@!#6A0eq!wd89False!xH%!y04;ZifyClasses7rew_iff!|M<4of_N!skB9not_morph!sOB5mkre!yf97iff!yg$!tW24Znat3N2Z7inj!tx7!sG+9i!#5U&!{tF7C!$:1?;bv_unsigned!#^#~Mem;wa!t9+!#D#D7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Definition rfree_end (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (LB' : list block) (m : mem) (errv : word) (s : PState)
    (st' : mstate) (s' : PState) : machine_state -> Prop :=
  fun ms' => s' = s /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (errno_addr tp) [C4 errv]
    /\ rmrep st' m'
    /\ rpres_except (fun a => rfree_fp st lo (bv_unsigned sp) a \/ DROPPED st st' a \/ 470796 <= a < 470800) m m'
    /\ (forall rid r', (s_regions st') !! rid = Some r' -> (s_regions st) !! rid = Some r')
    /\ (forall blk', In blk' LB' -> exists r', (s_regions st') !! (fst (blk_slot blk')) = Some r')
    /\ c_brk (ctx st') = c_brk (ctx st)
    /\ (forall brid boff, c_brk (ctx st) = BrkLive brid boff -> (s_regions st') !! brid = (s_regions st) !! brid).

Lemma rerrno_not_free_fp st m lo (sp : Z) a : rmrep st m -> ATOP <= lo -> 470796 <= a < 470800 -> ~ rfree_fp st lo sp a.
Proof.
  intros MR LO Ha. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG). atop_facts.
  intros [[A|[A|A]]|[A|A]].
  - lia.
  - unfold RCTX in A. lia.
  - destruct A as (rid & r & Hr & _ & Hin). destruct (WR _ _ Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (?&?&?&?). pose proof (lr_lo_ge r). lia.
  - destruct A as (b & gh & Hb & Hin). destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & _ & Sb0 & Sb1 & _).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (?&?&?&?). lia.
  - destruct A as (rid & r & v & Hr & _ & Hin & _). destruct (WR _ _ Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (?&?&?&?). lia.
Qed.

(* [comment removed for export] *)
Lemma rmrep_after_munmap st2 rid r2 m4 m5 (slo shi : Z) :
  rmrep (drop_region rid st2) m4 -> rmrep st2 m4 ->
  (s_regions st2) !! rid = Some r2 -> r_kind r2 = RKGroup ->
  munch [(slo, shi); (470796, 470800); (r_base r2, r_base r2 + round_up_pg (r_len r2))]%Z m4 m5 ->
  ATOP <= slo ->
  rmrep (drop_region rid st2) m5.
Proof.
  ltac2:(KReplay.run1z (kr_t_RF_free ()) [] "#/~Hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g001\S10g002:S11g003fS12g004IS13g004gS14Q!s%1g005LS15O1O1S16O1S17O1S18!s7%9O1S1:O1g0061S1;Q12Q13Q17O1O1O1pB1000S1<Q1<g006SS1=Q1=g0071S1>p,2rcg008dS1?f5f6O2f3O3Q!s@&f7f4O3g00:SS1@Q1;Q11!t9$:mS1AQ10Q!u=$;AS1BQ!uP$;US1Cg00;nS1DQ11O4S1Eg00<LS1F!sW$CQ!s?+Gf7g00<eS1Hf8O1O6g00>RS1IQ11f6O2S1JO3Q1@g00?4S1Kg00@_S1Lf7!tS$BIS1MO3S1Ng00D4g00E[S1Og00F;S1PQ!u`$O2S1Qg00F[S1R!s9%f5f4O4Q1OQ1QQ!s;'g00G;S1S!w;+GYS1TQ1T!wU1T!s%-4!sD-!s8%!wk&UO1S1V!wG%!s$1S1W!s51XQ!tA'!sp-!sJ2YO4S1Z!t~5H>S1[f8!v&$IhS1\Q!s5+JES1]g00L4S1^f!yA&_O2S1`O4g00M]S1aQ1QO1S1bO3O3O3f7f6!xZ$N=S1cg00NYS1d!xu$O!wT$f4!y,+<f9!sQ$PBS1eg00P]S1f!sA%=O2Q!s:$RVS1g!s:&f:O3!s<%TMS1h!s<%:!sP'VHS1i!sP4XAS1j!s7$2g00Z;S1k!s4%!s$'!t\'Q1?f=f>O2f:O3f0Q!tX'?!t-$Q!tS'@f=!t%$Q!tN'!tx%Q!tI'!sF,j!s2$2Q1k!s/%!s$'f1!t&+A!u2'\5S1l!s:%B!sv&0Q11Q!|<,Q!|7'Q1EQ1Gf1Q1HfDO1O6Q!{O%0O2S1m!um']kS1ng00^GS1oQ1[f1O1O2S1p!t&$@!xh%^eS1q!sC&!yW4!s%%9!yZ1rO1S1sO2Q1oO3S1t!st$cQ1oQ1^!t1%!s8'\!s~+]!sB'1S1uO2S1vQ!y#+O2S1w!}Q%_ES1xg00_eS1yg00aTS1z!sk+u!y?$cNS1{O3!vh'S1|!#4G$i201rpB1120i213rid!s3$1!vg-!vmB3Q1HfF!vm-!t,$}O3!sZ>2Q1HfG!sZ-!uE$~!tx%nS20!sb$0f5f3O3!|^$dGS21!v=,5!v=+!~P%22O2S23g00daS24f3!vo%!sU'3!sU+3!wV$2Q24!s`$2O2!#7G%25!s/%!v5'22r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vQ$P!u^$=O2S26g00fOS27!v#&27!v#%26Q27Q1Bg00h9S28g00ia!#7@&=g00j?S29O4S2:g00jX!#7[,=Q29g00k9O6S2!sx$4S2<Q1FQ28Q2:Q!s:+=f1g00kWS2>!{Q,27!{Q$2?!w-$mBS2@!wY$1!{@'!ws8g00m\S2!s:%=f3O3S2B!xb-mO3S2C!{5+g00n9S2D!sU/EO2S2F!{F,2EQ!{q%!wY$0!x0%G!{h&@Q1=Q1q!sK,o!~t%!y'&KQ1Lf0O1Q1MO3S2HO1S2IQ1cQ24!s=%!x_$0O1Q2E!#3@+O2S2JO2pB0120!xb'i262a!{c%6i271a!s1$7Q!x$$nVS2K!x$'K!x$,KQ1B!w4-KO4S2L!wH1!s:$Mf1g010@S2N!wH-K!wH%OO3Q!wC/!v^%2H!s+$!vG2SQ18O1S2PO2Q!vC%!v@-!s<$1o!~7'S2Q!u[582gh!uP$8i291b!s1$9O!#7h3BfCO2f?!#7h$!#6P%D!#6PMG!x}+Q!#3c&!#3^$!#3WWI!st%!#3MEJ!sP%~O3Q!}z1!}t%!}l%!}f%!}^,!}:&!}N62<Q2=f1Q2>!uH&2?!ws2!t^<Q!{~%I!{~-RQ!z55!z/%!z&+Q!y}:2LQ2Mf1Q2N!tW'!yL4RQ!x^5!xX%!xS1!x0JH!x0pJ!x0LK!x0|H!x0YJ!x0-S!x0hH!x0:S!x0F!}[/FfGO2fC!}[%!xBGJ!xBpM!xBLN!xB|K!xBYM!xB-T!xBhK!xB:T!xBH!w>PN!w>LO!w>|L!w>YN!w>-U!w>hL!w>:U!w>D!|X/JfKO2fG!|X/!wPGP!wPLQ!wP|O!wPYQ!wP-V!wPhO!wP:V!wPF!ubJP!ubYR!ub-W!ubhP!ub:W!ubB!z2/NfOO2fK!z2$!utHR!utYT!ut+!uqhS!uq9!tTCU!tT-!vA@g01!#EG%O!t#%c!#SY9!s%VT!s%:!sA>!s%/U!#Ts-!#U#/2X!sA;!s$MS2Y!#U#-!uo$!s5'!uy~!uy&TQ!u:gO2S2ZO2f:fRfQfJ!#Z`%nQ!#Y2$Q!#X#'!#K{&!s;%!#OA0!#XV'Q!#XV3!sR$]!sB'1S2[O2S2\!vU1@Q1xQ1yQ!#XD$QO1Q2[O3Q!#X?-!td0R!td7R!td<!sU$S2]!tg0R!tg+R!tg%^O2!td?RO1Q2^!td0!~y/TfUO2fQ!#:,$!tv'T!tv7U!tv<U!v\4U!ts+!{/$S2_O2S2`!tv?UO1Q2_!tv2!tP1V!tP<V!tP4V!tP+V!tP%a!vE1S2b!tP3VO1Q2a!tP-!vF/XfYO2fU!vF%!tb-X!tb<Y!tb4Y!tb+Y!tb%cO2S2d!v4?YO1Q2c!tb0!t1-Z!t14Z!t1+Z!t1%eO!y4@ZO1Q2e!t-+!uh/\f]O2fY!uh%!t@'\!t@4]!t@+]!t@%f!t@A]O1Q2f!t@-!sr-^!sr+^!sr%g!srA^O1Q2g!sr&!u2/`faO2f]!u2+!t+$`!t++`!#3G&h!t+?a!sV+a!t\%i!t8&g013]S2jQ1[fb!sK+b!sK%kf0!xw%!#am-bO1Q2kO2S2l!#6^3r!#5&+S2mO!#74$!#7&O!#9M$!#bo%nO1S2oO!#66<1S2p!tb&!yg'!ty%2lQ2p!tNQT!#[j%q!t<?r!t<<r!udTT!#u6'!t>=s!t>/!t;,s!vy]TQ16O1S2tO1S2u!tNAO1S2v!tP-!#4y+!y#/c!yM+c!sY%wO2S2xQ!xo'!wi%c!vS4x!wi+!vu%!sH8!vu&!v#%c!v#1x!v#+!tt%c!tt,!|O/effO2fb!#D`$!u--e!u-+e!uc$2!u$2e!t^3!s]%f!s]+f!s]%S2y!u@2f!u@4y!u@2f!u@1y!u@2f!u@/!tM1g!tM+g!tM'z!tM2g!tM4z!tM2g!tM1z!tM2!sE&!ve1ifjO2ff!ve4i!t_+i!ve'!t\0i!ve9j!s]+j!yL%{O2S2|!tw2j!tw1|!tw2j!tw,!t+1k!t++k!vD'}!t%2k!t%1}!t%2!sE'!ux-mfnO2fj!ux4m!t;+m!ux'!t80m!t80!sZ%n!sZ+n!sZ'!tM0n!sZ%g015]!tO+pfqO2fnfmfjQ1=!#<,'f0O2Q1nf0g017d!~t'!#6B%~!s6$9O1S30O2S3!s}$S32Q21g018AS33Q1?frfsO2S34f1!tC$:9S35Q!s5%O2fig01<:S36f2O1g01=\S37Q1=f2Q1=g01>:S38!#}r1fpfo!$$/+!#~82Q1[fsO!#n%&s!v++s!wu&39O4Q!#}l'0O2i2:1zpB012:Q21Q!u+%sftO2S3:f2O2Q35Q!s0&1eQ1nf3!#AZ/3;!y:$0!vT'Xf3!vT%3Q1Y!v2%<O1!sG-!td$!sK,3!#g0$!sq$=O2f0!tQ&tfuO2S3>f3!vW$?cS3?Q1nf4!#<}0!tI14!s|%4!tI+@O1S3A!tL0tO1!sN-\!s9&!vE&t!vE'B!sf%CO1S3D!yz&eQ1cg01@>S3E!si03E!#9%6TQ!$'m2S3FO2S3G!zt+!sx&B0S3H!sx1H!sx$6O1S3IO2S3J!sZ3CdS3K!sZ1K!sZ$5!u7%L!sW3E]S3M!sW1M!sW$7O1S3NO2S3O!sZ'2@Q28!s%$@Q27Q27!sl$!#Uf08!#Uf0Q1?fwfxO2S3!#Xf,!tK'GOS3QQ3Pf!tj$Rf6O2S3SQ1nf6!tX$RQ1s!#3x$!#T;%6O2i2;2ak!s4$;!te6KQ2K!te-K!te,!#Uw-Q3!#Xk,1eQ!tC2SQ2tO1S3T!tK08!s-&9!tE+10Q10!#V`+2@!||'!#Vi=f2Q1HQ1?fxfyO2S3U!#_[+!s]&KQ1L!$%?$MO3S3V!s>$!zf'1O1f7!wt%7Q1v!wa$1@g01I7S3Wg01JdS3Xg01LQS3YQ3Uf!#5-$N?S3Zf7!si&O!s;&\S3[f0O1!#MN&i2<1v!u[$<!#XM-0121!yM1PIS3\!yM1\Q!yE%]O!~s'cg01R?S3^!sO1^!sO&_!v|'!s$,Q1nf5!#3O0`f!}\'3Ef5!sI'!|<%S3ap-0p-0!w>'Og01T7S3bg01TcS3cg01UOS3d!#67$V8S3e!s1&aS3fQ3fg01W@S3g!}?%hO2S3iQ!sV$Q!sQ$Q3fQ!sD$2S3j!s9'gO2S3kO3O3S3lg01W_S3mO2Q1aQ3bO1O3S3ng01XKS3o!s8$g01XkS3p!tJ%YIS3qQ1=f!u9$rf1g01YgS3sQ1=O1O4S3tg01ZES3u!s8$g01ZcS3vg01[GS3w!s;'\2S3xg01\QS3yQ3yg01]1S3zg01]QS3{Q!sQ&Q3xQ!sG$Q!sB$^5S3|!sB7f4O6S3}g01^YS3~!se:_=S40!u?%_hS41!w?$5O2S42g01`KS43g01a2S44!sL%aUS45!sL$!$9m4T!#GR0!s>1!#GW2S46!s/'!#IA/S48O2S49Q!t5%3FO2O3S4:O4g01b8S4;O7O7g01bXS4<Q3yO1Q3v!uU7Q!vS9Q!v'9Q!u~$!tD&2Y!|a$c:S4=Q!v4&!#>V%2S4>O4Q4;O7Q!w@:5O6S4?O7Q!tn+!t@@2Q43Q!s{+S4@O8S4AO8g01ca!s_,zO2S4Bg01dCf0f2g01e5S4CQ1xQ1{O!#Qm%g01eOf0!#=a${O3dg01f;!u6$of1O3O4S4Di2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1pB012@i2A4__x!#3O$Ai2B4__p!sB%Bi2C4__p!sB%C!~+1ef!#BG$Q1\Q48!xF$S4E!#3e+Q2Yf2O2!#3d&2f3O2S4F!#f,$S4G!#f6,@!s+$A!s+$B!s+$Cf0Q2ZQ1cQ48!#6P$!$?_'7f1fVO6i2D7__arith!uL$Di2E1C!tw$E!$0}$!#fz&3H!#4H,!#=&0Q3K!sB-!#<m0Q3M!sB-!#<U_!#9=%!#<L+Q3QQ3Uf!z;$Hf7O2S4I!#9'%\Q4H!#<G5!#<AcU!#<A/!t=1!#<9~?fyf!{P$JO1S4K!#<<,!#<&58!w6%8!#<&+Q3WQ3XQ3YQ4J!#FX$Zf8!#;n,Q!#;i0!#;dCQ3\!xD-!#;T,Q3^!s?-!#;D5S4L!yj06!sS%6!yj&S4M!ym0!sE,!ym5!sB,!ym`4J!ym64J!ym%Nf8O2S4O!vn&\Q4N!ymv!tQ'!ym'!t=0!ym~1?fzf{O2S4PO1O6S4Q!ym?9!w6%9!ym8P!ym'9!ymb!xD,!ym2!s?,!ym4S4R!}?&!#B4+!#B1+H!#D{+!y{'S!#7'/3nQ!#@R%Q3tQ!#?w%!#<+R}!#:mG4!#<;+!#>h/TQ14Q!#>02TO2S4U!#>0&I!#>0$V!#;W%!#<6,4AO8Q4BQ4D!#:Y$!#:M$!#:D$!w&$@!s+$A!s+$B!s+$!#9|>T!t:$S4W!wF$!#9YLT!y8%!#9Y'9f1fXO6!#9N$!tD$!#9I2K!w`-!~>5!sB,!~>aP!~>7!#NN$4Xf9O2S4Y!{?&\Q4X!~>w!#NH0!t=1!~>~1?f{f|O2S4Z!#N@/!~;6:!w3%:!~;8Z!~;':!~;b!xA,!~;2!s?,!~;6[!yI0!#:|'!yI%S4\!yL0!sE,!yLaZ!yL7Z!yL%]f:O2S4^!vP&\Q4]!yLwZ!yL1!t=0!yL~1?f|f}O2S4_O1S4`!yOA;!w6%;!yO8_!yO';!yOb!xD,!yO2!s?,!yO2S4a!|t&!#Sp,4b!#8e+K!#:o+!y`'c!#8e~!#8eM!#PC-!s2+4Q46O1S4dO1S4e!#8x-O1S4fO2S4g!sj-!$XV$3S4h!#9#~!zL$f!#_d,4iO!#9+Pf!yX%!#9+';f1fZ!#9+?M!x#-!~Ba_!~B7_!~B%jf;O2S4k!{C&\Q4j!~Bw_!~B1!t=0!~B~1?f}f~O2S4lO1S4m!~BA<!w6%<!~B&S4n!~E1l!~E'<!~Eb!xG,!~E2!s?,!~E4o!y10!#:f'!y1%S4p!y4\l!y47l!y4%qf<O2S4r!v5&\Q4q!y4wl!y41!t=0!y4~1?f~p+01@O2S4s!#>yB=!w9%=!#8P7s!y1'=!y1b!xG,!y12!s?,!y10S4t!|Z&!#J26M!#:V+!y?'u!#J2~!#J2[!#8N$4d!#8>0O1S4vO2S4w!#J<&NO2S4xO3S4y!#8>~!z:$v!t=&zO!#89Pv!yA%!#89'=f1f\!#898!}gXs!}g7s!}g%{f=O2S4|!zh&\Q4{!}gws!}g1!t=0!}g~1?!}e$p+01AO2S4}O1S4~!}mA>!{g%>!}m8}!}m'>!}mb!|u,!}m2!s?,!}m150!xn\}!xn7}!xn$5!uf$S5!ui'\Q51!xn>S53!xq\}!xq0!t@1!xq~!xq%Ap+01BO2S54!#7]B?!wG%?!xn754!xn'?!xnb!#>y'!xn3!s?,!xn-S55!|@&!#I',56f0!y#X!uz&!y#154!y#%7f?O2S58!uz&\Q57!y#@9!tQX!w\%Bp+01CO2S5:!t`7:!t`%;f@O2S5<Q1nf@!t`$;!t`<S5=!u/&!vG/>f0!tnXDp+01EO2S5?!tn7?!tn%@f!yo$AQ1nfB!tn$@!tn6!tLJ2!tL,Ep+01FO2S5BO1S5C!tO5Bf!y2$DfC!yK%C!tL$D!tL4!sB&!v1/Ef0!tZD4!tZ,Gp+01HO2S5F!v$7Ff4O2S5GfE!tW%E!tW$G!tW-!t8A5!t8,Hp+01IO2S5HO1S5IO!$}c&!u,$J!tE0Hf5O2S5KfF!tE%F!tE$K!tE+Q1nfG!un1L!$M`%!tV97!tV,Jp+01KO2S5!$jj%!tS$3O2S5N!tS/!sT%Kp+01LO2S5Of8O2S5PfI!tN%I!tb$P!tb+g01fZ!$8v&!s\$p+01MO2S5Qf9f5g01hRS5R!%1r&Q5Q!v\&g!s6'!tm$!tR&!%2{$!s8%!sM%i!sM7j!s6+2Q1k!s3,!y>+!z%$3f!xJ$!$^4H!s5%=f:O3S5S!#6i+Mp+01NO2S5TO1S5U!$^T&!st&=!x$$T!#Eu$\Q!%$L&D!st/VO2S5W!w++1oQ!s9%X!s7'\Q5V!vp$Q2GO2S5Y!t+,1q!sB+1oO3S5ZQ1eQ2I!sH$!$Vi&0!x{%[!s]0!tY&!sa+!t8&!tp'!t7$!$Z%/S5]!v\%S5^!vi-!#8E%!vfS;O3S5_!vf,Np+01OO2S5`O1S5a!vf8`!#>n$!vf5!st$bO2S5c!vf0!s9$d!vf-b!vf/e!vf1b!vf/fQ!u\5Q1nfL!v11gf0!ujM=O3S5h!uj,Pp+01QO2S5iO1S5j!uj8i!#GU$!uj5!st$kO2S5l!uj0!s9$m!uj-k!uj/n!uj1k!uj/o!uj0!uKJ>O3S5p!uK,!|z$RO2S5qO1S5r!$7Y1!uK%q!#EN$\!#?=%!uK,!st$sO2S5t!uK0!s9$u!uK-s!u/&uO2S5v!uK1s!uK/wQ!$@r$3VO1S5x!sP$!%=E$tQ1w!ue,!ui%nfP!xO1y!#6@'!u|@@O3S5z!u|,Sp+01TO2S5{O1S5|O!%:k&3O2S5}!v-2!sZ%Tp+01UO2S5~!%@Q$!v=$4!v=/AO3S60O2S61!v=/!s9%2!v=,60!uy&]Q1^f4O1O1S63O2S64!vI0!sN+oO3S6!$tT$!%6I,4O!$<I%66O1S6!#</$!#3\&4!v?$68!sw0!u#&!#3\54O1Q!tQ%!#ec06:!wJ3!v74Up+01VO2S6;!%CN$!sw$5!v7/BO3S6<O2S6=!v70!s9$>!v7-<!{s&2O2S6?!v'1<!v'/@!v'35!v'+AO1S6B!v'0!#c}$6C!v'35!v'32!$It06D!z>3T!sF1E!$d:'!v,+Wp+01XO2S6F!%7'$!v,$7!v,/DO3S6GO2S6H!v,/!sF+EO3S6IO2S6J!v:-I!ty&_O2S6K!v:1I!v:/L!v:38!v:+MO1S6N!v:08!u@%O!v:38!y?4!$i3/S6P!y-4!u<1FO3S6QO2S6R!u<-Q!{a/9!{a%SO2S6T!uH1Q!uH/U!uH39!uH+VO1S6W!uH09!tn%X!uH39!{a99O1Q!tQ%!$rq/S6Z!xi1X!sD1[!$g;'!uh+HO3S6\O2S6!$no,!sD+IO3S6^!uu/<!uu%_!|e/1qQ!sK+!ur$`!ur3<!ur&O1S6a!uo0<!th%b!uo3<!uo9<O1Q6!yd$c!uQ1d!xF5!u>-JO3S6e!u>/=!u>%f!u>3e!u>/g!u>3=!u>-h!u>0=!tU%i!u>3=!u>9=O1Q6fO2S6j!u>1k!x,/!#Ad/!$j3'!uL+LO3S6l!uL/?!uL%m!uL2!sX+!z=$n!t_/!uV1@!uV-o!uV0@!tm%p!uV3@!uV/S6q!uY,!s@$!td$@!td%rO!$r&06!#LK3!t{1NO3S6t!t{=A!t{-u!t{0A!t-%v!t{3A!wS9A!tx+A!tx%w!tx3x!wZ,`!wZ3!u-4PO3S6y!u-=D!u-+!u'0D!t9%z!u'3D!w$1{!u-,D!u-+D!u-%|!u-3}!v~,!tP/E!tP9E!s[%~!tP3E!vU9E!tM+EO1O1!tJ270!vP'd!vP2!tX/G!tX9H!si%1!tX3H!v&072!t[,H!t[+H!v&$73O2S7!$]1/S75!z'+!t7'I!s?%6!t73I!ui9I!t4+I!ui%S7!$8'/S7!#~v%!$tQ/S79f!$}>,K!s:%:!tB3L!uS1;!tE,L!tE+L!uS%<!w33!%]s&!su-M!u99M!sr+M!sr%>O2S7!#[7/Q1nfl!{M;1[fO!t$9P!t$+P!t$%@O2S7A!tw1B!#lk,!s%/OQ3bQ3c!$UU3fQ3hO1S7CO1S7DO2S7E!sJ07CO2S7FQ3lO3S7GO3Q!$Ud17H!#q#+p!s^$!s+/qQ1=f!yA$If6Q!$U\+7Jf2!sJ05O2S7K!sJ1LO4f1!sv64O2S7M!sR1Nf6!sJ06O2S7O!sJ/O4O4S7P!#rrC!#rX?!#rR$1Q1=Q2tO2S7Q!$Rn&TQ2n!wI%RO3Q4=!$Qy,7SQ!$TIB!tCLoO2S7T!#s}&sO2S7U!t>%7R!$T6&!t;`!uD%7O2S7Vg01hmS7W!tQ&7QQ7TO3!uM+XQ!$VpY!$U~88O6S7Y!#vyL7VQ7U!t]+!#v5-@O8!s$%!#v;Fi2F4__x3!s4$Fi2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__x6!s4$I!s+$!|};cQ1\f3!{<%!$93$7[!s<&5!w}&\!zb%]!~Y%f4!sB$!s:%^O3S7_Q1ef9Q1nf3Q7\!#8;&4!sz%`!%EY1!%Ee0!#wt-F!s+$G!s+$H!s+$I!#x4$!#@~$!#Kj&22p+02!}`$af_O2S7bfpO2Q2^!#<g+_O3Q!%5R%7b!#3}+fpf1fBfJfVO;!$VK&J2R!$VL$Ji2K3_H!#Z-$Kf1f0O2n20010!s#$12!s/&i2L1H!sK$Li2M3_H!$Y:$M!sX=!sS'N3_H!s3%N!sSEO2_!t4%O!sR+1!sR;P3Sa!tT%P!sSEQ3Sa!s3%Q!sSER2Ca!s2$R!sRES3Hr!sS%S!sSET2!sR&T!sR%i2U1x!sW112U!w5$V1e!ws$Vi2W3Hin!s]$Wi2X3H!$nA%X!vmC!s+$6!td7!t3%!sL-;!sLB!$##8!#waI!#s6&!#wa&!#rz/!#wa}!#rt%!#wR=@!}k%@!#wR7!$yb%Zf@Q!#wR`!$1?'!#wR2!s?,!#wR-7c!w/\:!w/1!#uI/!w/=S7d!#{miCp+01DO2S7e!wACA!ur%A!wA77e!wA'A!wAb!$&k'!wA3!s?,!wA+S7fQ!#x9$!wAV!ug&!wA'!#7`$7e!#9Q$gfAO2S7h!ug&\Q7g!wU@i!xlY?!xl1!#yG/!t=;S7j!td&!#E|-k!#{7+!tKJ!xn%Fp+01GO2S7l!v,7!$=;$7m!#_K$nfD!v&$m!tk6!tIJ2!un$FO1S7n!t=45Ff!xD$o!#yL/7o!t=4!sB&!#Nc0!tHB4!uk,Ip!#ub$S7p!uk7p!#G6$qfG!tT%G!tT$!$>f-!t8A5!uZ$MO1S7r!#y>%K!vf%s!ud0M!#?`$tfH!t6%H!t6$t!t6+Q!#yC$!#LD3!tD97!tD$Q!#zY'K!#JD$u!tA0Tf8O2S7vfK!t,%K!tA$v!tA+g01iT!t>$Q5`f9f5Q!#z6-`!up&!#z6&`p+01L!t/&!#z6+L!sM&i!sM7j!s6+!#z6$!s3'!xO++01H!#z6O!#z%-Op+01PO2S7wO1S7x!#sU67wf:O2Q!#ye&!%yL$!#y`1!%yD'S7y!sc,!#y`$!%yJ'S7z!sa$[Q5]O2S7{!u<,!#5;+!u;K_Q!#uS;;O2Q!#w{&!t|&!#wv0!t|-|!t|1b!t|/}Q!tq7Q1nfN!y|3!t|C!#wh,Rp+01SO2S7~O1S80!w98~f=O2Q!#wL&!u;&!#wG0!u;,8!#Y<0!sB'!u;$82!u;2!twBpQ!#t#$!#v}3{f>O2Q!#va&!#;5$!#v\1!tD%uO2S83!t`1s!t`/!#sU$p!#vH1Q1nfR!}s8!tv8zQ1HQ6;!}t$!#ur9Vp+01WO2fAO2Q!#uS&66!s+$!#gi,60!tk%63O2S85!u/0!sB'!u/%!sa%8Q!#t,0!tH06FfBO2Q!#sX&6A!s+$!#sS0!x#%2O2S87!t<1<!t</8!sa$CQ!#rM-Q1nfV!#ZV7!ul+Yp+01ZO2S89fDO2Q!#r+&6M!s+$!#qr0!t=%_O2S8!#]C0!sB+!tY$;!sa$OQ!#pl-!s9$!xt$!#pX1!vk%SO2S8<!sz1Q!sz/=!sa$XQ!#o7+Q1nfZ!uS6KQ1Lf;O!#pj%8!vk+oQ6^O!x7/^!tJ&!uF$!#wN1^!tJ/@!tJ$bQ!#mj+!sz-e!sz0e!sz&fO2S8A!sz1e!sz/B!sz$iQ!#lN&Q1nf^!uD3!t0%l!t00n!t0&rO!#`o0!s?'!t,%C!t,$pQ!#jq&!sg-t!sg&w!sg3t!sg,!sd$vQ!#i]$Q1nfb!#AE/8D!#n:'6y!s\&]Q1^fCO1O1S8E!t%2!#T?'QO3S8F!t62zQ!#he$!sY9RO3!sV2~Q7!%I+%f!td1G!#kD7TO3S8H!sj171Q75!t@%76Q78Q1nf!#q-08If0Q7:Q7=!#Y#8!#a|,!#`1D!#_6g!#_''2PO2S8J!#_'Q!#^;[!#]xQ!$U=%TO2S8K!#^'d!s+$F!s+$G!s+$!#X\$!#]c?!#]P,2PO2f6O2S8LQ!#]7/!sD$!#D8'!#]5u0p+02!y`$Mf[O2S8Nfn!|6+N!|6%O!zd,[O3S8PQ1[fNO1Q8!#>p,fnf1f:fFfR!#]D&!ur$J!s+$K!#XAG!#]'EY3Sb!#\&$Y!syHN!#ZzB!s+$!#]KEZ2Cb!s2$Z!sRE[3Hr!sS%[!sSE\2!sR&\!#Zi>212V!sL$Wi2]2H!sX%]!uyH8!#\7G9!#\7M!#Zx]?!#V]BB!#61$B!#Zx7?!#V]&B!#V]a!$TZ'!#V]2!s?,!#V]+8Q!uneB!unC!$NH+!un6B!un'C!unUS8R!uq0!#^y'!uq3!s?,!uq&S8SQ!#VP$!uq_!#VP%!uq>!#VS+!#\@5!$oq'D!uqWT!w}bF!u2C!#WH+!w}6F!u2'E!u2SS8UQ5Ef!w;]p!u/C!#W{+!w;6p!u/'G!u/M!tvS3!w#$MO1S8V!tyA!#Xf+!$v+$8W!w,1Mf3!t|%H!t|+S8X!u#BQ!$U$$!t|K5!t|$Q!vtCJ!ty%J!x}8Qf5!tv%J!vtE!teJ6Q!$S-$!#P9,KQ1Lf2!#Jv'Y!tr02O1!#[:/!s9%!#>+%2!$+I%8Z!u25Tf6!u2%K!sZ&!u2<!t&&!#J@0!u=B8Q!#ZB$IQ11f4O2S8[!#R6-!u5+4O1fM!u5%MQ69!zw5wf8!tu%M!sU&!tu6!tYA9!#Yw%!tY$5O2S8\!#RS-!tY+5O1fN!tY%NQ23!vP5if9!tY%N!sU&!tY'1!tY'Q1nfO!#UrJf;Q!#YK$!tg$7O2S8]!#Ra-!tg+8O1fQ!t'%QQ1`!tg5{f<!tg%Q!sU&!tg'4!tg,!#Rc&!s|+9O1fR!s|%RQ6Y!s|5!#Zy$3ZfR!sU&!s|'5!s|%Q1nfS!uc2!#RS%!t2'<O1fU!sP%UQ6c!t246Ff@!t2%U!sU&!t2'8!t2'!st-=O1fV!st%VQ6j!st4!#VV$Xp+01YO2S8^fA!t'%V!sd&!t''9O1O3Q1nfW!wr3!t9'?O1fX!t9%X!|d&?O1Q6mO2S8_!tH:[p+01\O2fD!tE%YQ!$?T&!tE%<!tE%E!#:]%1!#_r@f1g01kMS8`!s<$Eg01ka!sG+g01l=S8!&d,'!&tG$O4S8bf2f3O5!#`<,!$:D%0f3f2!$:>$!#9a<f4!#5e%O!&?V%S8c!sj02f1!sjB1f3!tK&!vD%!#:t;!uP'Q8bf3f4!u&%~O3S8d!tJ%Q8d!tJ04!&iL$!s{>3f5!#6;%!u6'g01l]!sJ$B!vJ+O3S8eg01mA!s90fQ!&x7,O3S8gg01mX!s90hQ!w:-O3S8ig01n0!s90jg01nG!s90kg01n_!s90lQ1Cg01o6!s<0mQ11f3f2f1f0O@f1n21!#I4$1012!#I<$0i2^1ypB012^i2_1j!s1$_i2`1i!s1$`i2a1m!s1$aS8n!z008cpB112^!s+$_!s+$`!s+$aS8of0Q!$k;$^O1p+01]fFfBf:O!$XJ-0!s?&!wOBF!sp,!#59'BO2S8p!~5'!sv/^fG!svBG!sv&_!sv-CO2S8q!~$%]!#Y:0r!$B{+!t/$`fI!t/BJ!t/&b!t/-FO2S8sO3p+01JfKfG!&5q&!$A7'GO!%xw%1!#[D&!s;%!$GY01!&9t&!sU,c!#3\%!sR$]!sB'1S8tO2S8u!uD/!t&$!&7},GO1Q8tO!&<A+S8!#@%%eQ!$E>$72!tD0!$EY$8w!sA$5!su3HO1Q73!su+S8!#_a$!#_P$!u^'J!u^7K!u^<K!u^4K!u^+K!u^%yO2S8z!u^?KO1Q8y!tg-{!u\+;!t<0L!t<'7=!sj3LO1Q7<!sj&S8|!uQ%!#`=/!#XG%!u?9O!u?4O!u?+O!u?%}O!&=y?OO1Q8}!tP+~!u:'!t1+P!u4+B!sb3PO1Q7@!ux+Q8If0Q!&Gu1S!t^+S!t^$90O2S91!ta?SO1Q90O!&@P7T!su+T!su%2O2S93!su?TO1Q92!su&Q1nfn!#<D1!&F$4W!t4+W!t4%4!se&!#_=2!%8r-!$Fq37If4!$EK+f2!s2-!sU17M!sO0!s2-S95O4!$E~e7VQ7QO3S96!$Ef/!$C<p6O6!#d?F96!$De&9!#d+4!#d$WBS98!#cw3cQ1\!%p;%99f!{&%f5Q1nf1!$Bp$4O2S9:O2S9;O2Q!%p_&!#ccEBS9<!#lU%[fYO1frO2Q2!s4'!#b~,rf2fIO7!#bz,K!s+$J!#bzh!s+$N!sLH!#bM=i2b2a!#`~$bi2c2H!$>1$c!s^2!t+62!sL$2!tX+!s+$W!t^R!sL?c!sLH<!#bLBi2d2r!uL%d!sREe1!sQ%e!#b}J!#4M$3\!$9^+!#]~2!s?,!#]~&9=!s`0!#ba'!s`%S9>!sc,!sB,!sc$S9?!#ZF%!sc'!#`V'!sc'@!%FE~!%FEV!&%;-!s81!&LG?9AO2S9BQ4xO3S9C!%FS~Q1\Q9A!%FS$9D!x+$!%FSK9A!#_z$!~U+Ef1fd!%FS5!xA+!wx,!xA&E!%K?~!%K?Y!%nN$!%\T29FO2S9G!wZ&H!wZ~!wZ%F!wZ&I!wZRF!wZI!#3a,2!~E$!s'$!~i%!sF%1!sFC1!sFa0!sF~!sF;Q3?Q3AQ3DQ3@g01oO!vD$Q1?fvfwO2ftf5fpf0f1O7i2f3He!$PX$fQ3AeQ3CQ21Q3aQ4Lg021QS9Jf!{B+E!%wJ,GO2O2g021nQ2~Q30O2S9K!#I%%2~O!$gx$o!s?$!s<&31O2!#<t-S9L!sK&2~O2S9Mg022VS9Ng0232!s|%f1O3pB0000i2g2H!tx%gS9OQ9MQ9N!t3'!t$/!sF$Pg023VS9QQ1[fy!#H/'!#Ft$!s8$!s5,sO2S9R!s4'qQ1[f{!sX&S9S!u&1g024GS9TQ1[fz!s}'2!#IF's!$,]$9UO1S9V!s<'!sv&\g024hS9WQ1sg025ES9X!t;/O2Q9SO2O3!t9+5bS9Y!sI/!#M%&!ti$Z!#I?,!u+$|!u++[!sQ%9[!t#&!sx+6IS9\!sR/!sx$!u,$2S9!#IR$!s7%!sx$}!sx+^!vN%9^!sQ$!sx-70S9_!sR/Q9U!uo&!uU%~O!#LM,!s],VS9`!sE0!s]+!tI$p+01!$ui&S9a!s8,!sj-8<S9bg028XS9c!sZ4deQ9d!#Df0!$j:97!$s8$9e!s?'iQ3jO3!$iy'!s]1!$jV'7F!sM$S9f!$jK3O3S9g!#JZ8!#Ir$f3Q3rO4f3!s=21Q7IO4O4S9h!#8iZ!$fsE!'S8%2S9iQ!&=?+UO2S9j!#I4'k!sqA9j!#9Y+9i!&>',!'T='9lO2O3S9m!sy+nO7S9o!#K]Z!uO@9Q4=Q!u4+!u1H:!#:}4!t`9g02:GS9p!teU9m!v~$!$4,$!zT$q!tpH!sX&vO2S9r!uP$i!t{K!t#G!~L%sQ43!t#,!#=y+?O8S9tO8S9u!#NrU!$3b1eQ1c!&B6&nf2Q1\f0f!z9$!#vz$9w!#4t%48!&XG+!&@n%21Q1cQ99!&]>,f!#H/%x!#5`$!#Of$yf7!#9H&z!s/'{!#OVEBf0Q9JfA!#Uc$p+01B!zw%|!#3S%BO1f<f:fBf\O8!#?C$Q9Jei2h2H4!s6$hi2i2H3!s2$ii2j2H2!s2$ji2k2H1!s2$ki2l2H!#Mh$l!s+$Li2m6__sat!#@A$mi2n!s6%!#P\$ni2o!s6%!tD%o!#@a+Q21Q4MQ4R!v>%4SQ4[Q9J!#JP+H!%{x,!&Bd$9KQ9LQ9OQ9PQ!#;W${!#;W3{O1O2Q!#;L'9^!#;=0Q!#;8$!#9''!#:z-}O1Q1\Q9WQ1s!#8A%}!#:p,^!#:p+Q!#:k$!#8w+!#:`3!#8[&S9}!#:`%}!#:`/Q!#:[$!#9&+!#:P,9a!#:A%a!#:A/Q9_!#8i1!#:?1p+01A!#:B4Q9`!sC3!#:@4B!t~+~!s8,!sh,bQ!#:6'!sP+:0eQ:!#G7-=Q!#8y,!#8ED!#6>yU!#6>T!&9_5!#38e!~o,T!~o-!&9a$!~4OC!~4,DO1O1!wN&DO1f>f:fDf^!~1/!~'%!}}%!}w%!}q%!}k/!}a%!}W%!}M8\Q4a!}M&cQ4o!}M0K!%tu,L!}M:}!}M4}!}M2a!}M8~!}M6!{W+!}P0!{m/O2!sv$!}S1!|61!}V3!{t/S:1!}Y%:1!}Y6!|F1!}\/!#J9%9~!}\:B!}\=C!}\?C!}\=!%7_&S:2!s8,!}\8!sP,3eQ:3!}\~!}\Yg!}\Uh!}\~!&1U$!}\,i!}\TE!}\,F!}\-FO1f@f:fFf`!}\tpQ4t!}\&uQ50!}\0M!%nt,O!}\9!|00!}_'!s;&!}b0~!}b7!{~1!}e1B!}e8B!}e-~!}e7B!}e@!{}'S:!&[g$Q:4!}e:C!}e7:2!u\%:2!}e:D!}e=E!}e?E!}e=F!s^+!s5'!}b8!sM'S:5eQ:5!}b~!}bYw!}bUy!}b~!&&~$!}b,z!}bTG!}b,!%Ca$:6!wQ&HO1fBf:fHfb!}es53Q55!}e%59Q7c!}e%!$zt$5=!$x-%!%w[R!$|R&!%rZ%!$|>01!%w89!tH&!t7M!%u?81O2S:7fCO2S:8Q!%uB&:!%z:6Q!%vhM7!&:'6!$Ks$S:9!${n/:9!t:4!uR&!%vEC5I!uI5Hf4O2S::!%tj/::!t2-!s|A5!u5$!$J>$!%um07pf5O2S:;!${8/:!%{{+!#7b%!t%<7Q2>Q5!'WU$!%uC05Qf8O2S:<!$GH,\Q:<!t%+flf9f5f1!'R[K5S!$19%!'_q%!$:\%!$wg$!%r6$!%qx+!'te'5W!vC'!wS+!$wCO!tA%P!tA1d!s+$e!s+$f!tA5c!tA5!vg&!$v]Fp+01R!t>1m!s+$n!s+$o!t>5l!t>/!t0Bp!t0&S!$LG/!$uW$!%lz$!%ld$5x!t0&1O1Q5t!t--!y%-!t08z!t0&!&ko$!$u&&!$tX$!%ja$!%jK$67!t0&4O1Q61!u81!$sq$!%h3$!%gu$6B!sU&5O1Q6=!t]2cQ1oQ6!'{1%!%eV$!%e@$6N!s]&8O!'3_&8O1Q6I!t>2T!s+$U!s+$W!sY&9!sY+9O1Q6Q!tB5\Q6\!#<9%]Q1^f;O1!$1e&!%aQ$6a!sr&<!sr+<O1Q6^!tK0g!s+$h!sQ&=!sQ+=O1Q6eO!w>2!$o{$l!#>9+!sd$o!sd&@!sd+@O1Q6n!t5-u!sI&A!sI+AO1Q6t!t,,!%WW-CO!%WW+!s]$D!s]+DO1Q8F!s~%@Q10!%r&+R!$;T$fO3S:=g02:kS:>!sH0SO3S:?!s3$!$<[;!$?N&i!$<[,GO2S:@O3i2p1!%AY$pfBp+01gf0O6!ss=!sI$!sv&h!sv$8sO3Q:>!sV>h!tN1!sN'!t1+f0!tc&HO2S:AO3i2q1!#<F$q!sB'!tF$O2S:!ts$`!tq1:BQ:@O3g02;G!t-,1!s1,;!#4M$f0f0fIn10112q000!$,K+r1t!t>$rQ:A!t?,hO2S:Cg02;dS:D!t=,CQ:Af0O4!tT&1f!v,&!u~%!wd-VO3S:!$D>$!'@r+0p+01l!%0q$iO!'kg>1!vW&m!x#,p+01kO2!#8j-1?f!sr$nO2fYO2S:Ffk!#8s$kQ1\Q:F!#9v-i2s3Ha'pB112si2t2H!+,0$ti2u3MR!+5m$u!v&$1!u'-Q:E!tH&!u`'!#4a<!ut+WO3!u7&l!u71j!u73!sZ,X!{X%mO2fXO2S:Gfj!uB%j!uB$!&4H+Q37!st&l!tI$!t]-!t5'mO2!#8C%cQ1\Q8!&2&$Q1u!#uZ$8Y!}B+3!}B+3!%tj-]!$T}%9Ji2v3ALR!v<$vi2w2NK!s2$w!s+$P!s+$S!vT$T!tY8lO2S:HQ:H!t\+!t3+ZO3S:I!#5M,!x`'1S:J!#wT+KQ!&3w$n!#3N1p+01o!u5'!s3'!t'+\!u8%f!{5&!$rX$!'8;$w!s+$P!s+$SfLf3f4f@f8f7O:!s:$s!s+$!{}%u!w|$f!wa$dp+01bfMO9!#G8,S!s+%i2x1E!sX$xQ20Q:=O1S:KeQ:K!|$$!%,f,g!t_%2fSO2Q1!#k?+f!x\%fQ1\f!%~P$S:LO!#>7&:fJQ3Q!sa$fSO2S:Mg02<@S:N!s:$!t#$fS!}Q'!yv$:Mfe!sz%e!yX$M!yX,!ta'p+01ifT!tW1g!s[%gQ!tM00Q!$Jg+8HO2S:Og02>7S:P!sl&fGfC!tM/O!uI/Q:O!tM+g02?lS:Q!u0+`!#8N%=!xD&hO!#V]&hO1!{}%NQ:EfI!wS$!t=%!}L$bf3O7!#n<%77!sd&i!#~q'!y/'!'PT'!sE'1O2S:RQ24!%iD$!#o$'!uY%J!sU'fJ!zK%!w7$T!t,&j!t,4j!t,/j!t,'UQ24!$L>%!#=}&8z!sj&kO1O2!$0<$!%&[C!$Ef76Q7OO4f6Q7L!s,$!s?&Nf1Q3rO4!$EBkTO3S:V!#yq,4Q9l!uV%W!#t=2!t8W:WQ7W!#u15!u+^QQ!%dm'T!s}K!#V489kQ7YO7S:!%dDq9O6S:Y!#}KM6!%dD9!t-::O6S:Z!%,Z&!%,\gB012Ci2y4__p!%e,$y!z}?1!$I'%4O2!#P#$[!~>%f6f1O3S:\Q7!$Pl%!$I6$f9O2S:]Q1ef;Q!'G;$\Q1\f6f7O2S:^!#OS+=!#XT1!s+5!%-KI!s+$C!s+$yf0Q9J!~^,MO1Q:IO2S:_fl!#4q$l!~L,mO1Q:JO2S:`O2S:a!~1&mO1Q7>Q:I!sh&fl!sV,f1f4fAfgf5O!wA%!$:X$l!$?4$!#3P,k!#3P-!'\K&:bQ24!$X9$!w:@!$-{&7G!%r/2:c!#3T7!%pp$r!#3G-L!$R0'7Of3!%px0!#3Y_!$&>$!%72'S:d!~J`7RQ4=!$Q8+!}VZ7YQ9n!$SD\!uf@6!#b30:Y!t6-!}S%S:e!}To!}LH9v!}F%fQ1cf6Q1\!%n<%:gO2Q1ef8Q1nf4Q9!}F$hO!$Lj&:^f5O2f:O2f<!}1x!|p&:_!~H&!{|$!|M+lO2S:iQ24!}Q&!|q,:J!|t08!|r$=!|r3!$DL:212q!#CQ,s!s+%i2z2NE!s2$!'aJ$!#Dd%!$Rom!%n<C!s+$Q!sLHS!sLHT!$Rd>!%81'!#Fx$!%m<~!%m<;7dQ7f!#Bg$7iQ8Q!#ge-7j!#ge2!%cfJ!%5S$!%_E&!#fE0!%cf:!#ge/!t7G!%b#81O2S:j!%b#/:j!%c>bH!uF0!#fV'2O2S:k!#fV0k!%c;4!uO%!%c,C7r!t25M!#gb$l!%aa/:l!%bqQ!#eH$!%bd1O!#40$m!&\m/:!%fa+!#gb/!%bV;!+;Y$!%bL1`!#gb$nfL!t%%L!t%$n!t%+fm!#gbZQ!#e//!%`Q-7yQ7z!w?0!#gNUR!t,7d!t,$|Q7}!t,1!#g:QT!t&7mQ1eQ81Q82!x>5!st8p!#et/!%4G0!#g+$83Q84!x15!st8!#fj&W!#fj0!%\J,85Q86!th,!%[O-87Q88!t5-N!sA$J!sA$:Q8;!sZ+R!s9$<Q8=!sR'!&HQ$8?Q8@!sJ%8AQ8B!#en/l!%Ud%mO2Q8C!u;$!#]~,N!#QU$dO3S:o!%hz-!#UC$ep+01fO2S:pO2S:q!vs$!%i4%:pp+01!&^&&!%i4+c!wB&i!sM7j!s6+2Q1k!s3,!y$++01_O3Q!t9&l!t[/fp!#b%$!t-&0!#\+2!#_i4!s_&hp+01iO2S:r!yR-!+Vlc!t+&jp!#`h%1S:sO!+N:G!s`&kp!#\O&tO1S:u!zG'!+NMpQ!ul&2?!+GFN!uA%mO3S:v!+Hsf!tT+O!tT2:v!+a[H!{:%!y#&:r!xsK!vt%!x_pmp!#f2$O1S:w!x_Pnp+01o!s`%x!x\{t!x\Ww!x\+y!x\it!x\:y!+g9o!vv&l!w]$O2S:z!~?m!wh%!xJLop+020O2S:{!#9I+!xJsz!xJW!%wk&S:|!xJiz!xJ:|!+b7F!}~%!}nEx!}ns21p+022!}4%}!xJJ7aO1S:~!x>{{!x>W}!x>';0!x>i{!x>9;0!+gOq!vf%!|`K23p+024O2S;1!|`|8M!wHW~!wH+2!wHh!tT'!wH42!+c/D!|^/!{rM4p+025O2S;3!vz%!w\L5p+026!|T$;4!w\z!x_&!w\Q!t\%!w\$5!w\h!tT'!w\45!+gekQ!wE&!u`Q!wR+6p+027O2S;6!#;>'S;7!uti3!ut:7!+gwB!#TU$!utH6!ut_8p+029!zH%8!#8|&!uqg!t,%7!t2$O2S;9!v$9!ttI9p+02:O2!wg+!v]Bf0f`f\fX!t;M!s5%=faO!~?$!t}&!#S#0!$8#$!$#D'aO3S;!,AU$!#P6%;:!#P6$!,180!s<'1!,18'!u1,!tmSbO3Q!wn,!th;bO3S;;!th0;!th8;!th;!#VMH!te+dO!#5m,:p+02;!ws/!tv;dO3S;<!tv0<!tv8<!tv5!thJe!th/;p+02<!th'!%dv0!th1eO3S;=!th0!&#9$!$/f$!th,=!th3!#X5B!th+g!th/=p+02>!th&!#XI0!th2hO3S;>!th0>!#WD%3!th0>!th4!$6]1iO3!s0$!#:O;0!%XD-p+02@!#Z@$2AO1O5S;?O6Q1JO!#xZ$pf1p+02?fJO!$;G@2?!s}3?!s}&@O1O5O6Q8\!$;ZA2@Q!tK%!sG'!t=+f0Q8]!t`&qf0Q4<!s=$g02A!tB$8eQ8fQ8gQ8hQ8iQ8jQ8kQ8lQ1CQ8m!t1$!uW'!t_%>!uC1!su&!ul$!tp/!s>+;!s--p-0!#o@$9N!$;{4!tp$VQ9bQ8]f0O6Q9Jg02BBS;@!yX$O!$s`$Li2{4Hrb'!s4${!s+'012O!s+${!#lgBi2|3!se$012|!#lnBi2}3WG!sS%}!s+$!&%p'1!#mo>M!sLHN!sLH!&%C?!%E6'!$5w$oO1S;AeQ;A!$5w+:pfOO!$4:/dO2Q!&uf$\f0!&0B$;B!#5A':fF!$4s%ffOO2S;CQ!$5f$fp+01efO!$5f/;Cfc!su%!}1%C!#hp+!$5f-gfP!tR1!$6C'!tH0!$5f&CO1Q6yO2S;DQ!$5a$gfPfCf?!tH/D!u?/Q;D!tH-Q!t~+^O!$5\0fO!$5\&fO1O3Q:QfE!&[F$!sK&!&yE$!&y{$3p+01MQ:?fFp+01ip+01h!$FV$af4!$5{'!u&%FO!$57&F!$K-%!$6v'O!$510hO!$$_,hO1O1S;EO2S;FQ24!sd$2!$6;'8u!$7#2!$6a$G!$5Z/74!$6F-!$5ZU7J!$5M8!$%+&2!$%+m!$5Q$!&q=h7R!$5Au!&;''!$5AJ!$4z[!$4_Q!&:x8!$4Dv!s+$!$%n?:[Q:\Q8LQ!$3h2:^!#sP+!$3_~!$3_&J!$Ew-WO3S;GO2S;H!$K|/!}/%l!}//l!}/%IO2S;J!}d+lO1Q:SQ;G!t%&fk!sb,f1f5f:fff6!$3x/k!$3x&!$@+$H!$?m`M!$?m+!$3L4!%:|$!$3:e!$?On7V!srg9s!}%$Q!sr3!$2-$!{@~!{@5f!#8[$f6f4O!$Mv$o!%I0$!&CM%5Q9:!#H@'cQ1\f7f8!&Cw$f;!{\~!$22$!{6$;!+L}&!tO$!z_+k!{-$!{y$!{$/;I!{'04f>!{'9!$21C!$nt-s!s+-!$21$!#B`$!&COCi2~3Sb!s3%~!sSD303K!&B0$30!$0QG[!$1qG\!$1qM!&Bv~!&Bv;8RQ8S!#>E$8TQ9=!#XO%@Q10Q8U!#S/%!&;P\H!#OY6!{5%!&5Q$!$/]+!&5Q5H!&9G&FQ!&;PQ!#b8'!u+T!&9M5!&9042O2Q!&8zCO!&:{YO!vRC!$0z+!vR6O!&:u&I!vRK!#Vr'!tsI5!&93%!tn=!&8y+!tn6T!&:m&KQ!&:mmaO!&:m+!&:[5!$3I'!&:C6`!&:C&LQ!&:CB!vH%!&:5C5jO6Q!&:'=!&8P'!&:'55i!&:'&NQ!&:'\r!#T}&1!&9y7O!tO%O!&9y7q!&9y&OQ!&9y:!#Yb@f;!&jV$!&9a=!&8c'!&9a6~!&9a&RQ!&9aPS!s|%S!&9a66;!&9a&SQ!&9a8!uK$!&9S5!&8]+!&9S48^!&9S&VQ!&9SHW!st%W!&9S689!&9D&WQ!&9D6!w=%!st'?O1fY!st%YQ!&9#;\p+01]!&9#+ZQ!&9#68nQ!&1Q,_!&1Q$^!&1Q:^!&1QK!&0Y$!&1G8_!&1GK`!sl%q!uy'!sl/a!&1+Kc!sl%sO3!#Th%bp!&m4$Q1!#Th,bO!#Th&b!#Th&H!%9f$!#Th&H!sH$fH!#Th&IfM!$cd$ep+01d!$o=$!'>F$0fM!s?$O3S;KQ:DQ10f!#X3$f0O4!u;,ffNO3Q!#\q$5!~G$2i313HeqpB213!$iw$kQ20Q;KO1e!$df4dO!#UT2dO!#KK,d!#V%'!$dc1!$dH'e!sg4e!sg/!,:g'!$dE;fO!#KV>!$Wl9!$dB'5!&&M,;Lf5!s@'K!s@1MO4!sB+!#L7'!sH0!$dti!$UY$!#TH'S;O!#V>`T!#V>P!$cZ;!$al97O6S;P!$YB^!#UvE!$ZP'!#MM-Y!#Uie!#MIIcQ99f4O2S;Q!}C%!$It$S;!&vq%!&,?%;S!+\u$!#M\%4Q7^O2O2f;!#M?]!#Uo9!$Wp$!$q&';F!#_t-Q7>!sH+!#_x+f1f5fbf=O<!#U16!}3+f!}3/!,D=&;T!$b'D!|w:;Nf5!#U?$!|M+!%iB'!|y+!$ajQ!$a=d!#U+-S;U!z|Z;P!$a@{7V!$a@07Y!{b~!{bBv!+~{$!{_&4O3S;VQ1ef7Q!$`{+f6f5!$kX$!{UtnfgQ7?O!#U`,h!{b&!$`i%!{R+;E!{U04!{U9!#U[L!&4w'z!#S#>!&4w1!#U{$s!#UND22KkpB0132!#T,G!&4}i!s+$d!sLH!&4rK9>Q9?!#=p$9@Q9E!#D]-3\!%E3+!&50%!%S:7!'gX&S;W!xW$o!s>,O!%S=,!%Ol'J!sV+X!$+>,000S;Y!%SR+!'gE&S;Z!%SU2!sg$!%SU3!s}'O2Q;X!%SU+S;[!%SX+!tI,\!%S[8K!sG+]!uq$Q;!+lM&!st'^!%S^+!sS,_Q!%|P3p+01!'h=&S;`!{k%;`!%Ss/S;a!%Sv+!sS,b!%Sy5!'h9/!sd'c!%S|+!sF'S;d!%T#5!&Jg+!s5'!sk,e!%T&/!sP'S;feS;gQ;f!%T,~!%T,V9B!%T,S!&9:6!u&;!%xZbrO2!thIqQ!%xL99t!#8pW!%Uq99A!%Uq+!&;$%!%v|+!,Up'!%v|$Q!%vd&!#8JE!%V9%O!#?Y+!'nQ$;h!y`&PO1fJf:fQfj!%V9o!#4K%^!#4K,_!#4K3;WQ;YQ;ZQ;[Q;\Q;^Q;_Q;aQ;bQ;cQ;dQ;eQ!{D~!{D^G!{DU!&<|5!%\Kn9F!yX-!&<~$!%\KNOQ!y%4P!y%q!&=c~!&=c~!&=c`!sF$WQ3DeO4O4i332H!x5$33!|5$35Q!,[N$!#kT51!#a@>1Q1H!,UW&!$=h4[f0!-\j$Q1nf6Q5\O!$?2/!#jj'1eQ3!+3j'!sa%X!,=u+!,\X$O!,]x0uO1!sH-\!s9&!$-7%!,LZ$!t:%!s-$f!uIP!,A-$!uD:!&&5'!uD5!t/;4Q!st<!+t^'!st3Q1eQ4b!v23!sU+!v2'S;i!v50y!,<-/\!s9&!v5&y!v57!v+B4Q!,'_$!u6:!+et'!u6,!svA5Q!+y;24n!sZ%56!ud3!+s7+!xp7}!+sY/\!s9&!ua&}!ua7!tc<7Q4~!$B=7!#jl$!'6;'6!$do,!#ik%!sK$5!'l%-!#ih&eQ7k!uH3!'h3+!uH6p!&31%!sK,\!s<,Q9|!uE3N!tO,8!'6h/!#ih$!#eH0H!#eH$Gf>f:f6!#eH4Gf>!#clA>!sp,O!%X=&:O2!#eO6Hf?!ssB!$C`%1I!ss-;!%Qu&5L!vV3!%fw+!vV:H!'2Y/\!s<,Q:6!vV2!tw/JfA!twBB!tw&L!tw->O2O3fsfCf?!&pZ3?!#cm$e!#G{-f?O!#H^,!u-'oQ!+=w%!$&^&8_!&ho>!&}P%!-0h-!zG&p!s+$q!s~0@!s~'6s!so3@O1Q6r!so0!w;$g!w;3!%%M+!w;:M!#uO-!w;+!+4?'!s3&!}>5!vJ'B!vJ7C!vJ<C!vJ-!$AU+8!&Tq/!vV5!sJ&!ue36{!t&0D!vN+}!sg3DO1Q6|!sg-!vL$y!vL3P!v#%P!vL<QO1!sK-\!s<,!vL,Q!#4d9!v:'F!v:08vQ1eQ8wQ8x!u0$E!ta3T!t<%T!ta<UO1!sK-\!s<,!ta,U!ta7!vT'!#kp$8!vi$7=Q8|!tV$[!tV3!',Z+!tV:Y!'-#3!s<&!tV,Y!tV:!xv$NO1Q8O!xv28~Q!-2;$!&t/$!-2/07A!-%i1P!s|%!sH1!,~L/!sH8!,{t/!sH'!sE,s!sE&v!sE-O2!sm12\!tY2Q!t732\!tY2!sH8!tY0Q!tY02\!tY2Q!tY,!yZ$r!wy3!#Ww$f]!wy<^O1!sK-\!s<,!wy,^!wy6!#P\%1!ui2S!uG393!ui2T!sH7!ui0T!ui093!ui2T!ui1!v7&`!t52U!vx4`!t52U!vx1`!t52!sE&!si%1nfa!#4J0!w+1a!v_%a!w+<bO1!sK-\!s<,!w+,b!w+<!|&%WO1Q94O!--Z2W!u_3!sT%X!t%'fX!#m&&j!uw2X!uw0;j!uw2X!uw/!vC&d!si2Y!vb1d!si2Y!tj,!%b>$!v`=!%bb+!v`:fO1!$Sj,T!vE<[!uo+[!#z$&!u%0[!u%0!sZ%\!sZ+\!sZ'!u>0\!sZ&3?Q79!u03h!tc%h!#IA,k!u33iO1!sN,:R!sN'lO2Q98Q!&yV,^O1fiO2Q2g!s4&!&iK,if?fU!&yV&Q3?Q;kQ;lg02Ba!t>$!#AB&j!$i-$m!vb&@Q1=g02CHS;np!%bf%;nfaO1O3S;oO1S;pg02CfQ;mQ;og02DOQ1!#Ui$@Q10!sU$!sm%O!$v;$0g02E!$#z$=Q;nf1!sx%0O1O!$ut$!$@f$3g02E!%Kd%!$`?%^!s+$U!tU$Q!t],4C!sp%!s6&O2fa!tq&!sA+!t~$2O<O3fOO4Q!u%$F2S;q!-Cy$cQ1oQ;n!-=|$Q;qp!$M3&!s?&!s6&!#iC:n!#<~'!#i@,n!sV%!#i@220!sS&S;r!#i@0!#i=+o!sv'!#i:0!sa%!#i:2!sw+O2Q;r!&=i5!sG+!#i4721!t^+!u8$nQ;!+o|$!tk'!#i1'!sP+!#i-722!sn+t!v$%;t!&={8!sP+!#i$423O!#i$3!#h}'!sC,!#hz32!+ma+!s5'!&={6!sM+S;ueQ;u!#]N+1!&fM3!&f='7EQ!-#~$!&f=79eQ!&f/7!$,\@!$\,,S;v!'1F/1Q!'1<F!#h@W!%[t$!&aiH!&a^$7V!#izK!#{<\4!#ir'97!$S;e3!%m\&6O2S;w!$/01g02FUS;x!u:l!&d1%XO2!uB1!s[A!&|?$!sa%Y!#lk'O7O6!#~#XQ!{0/9!+zZ$cf3f1O2S;yQ9;O2Q9yQ3<Q9J!#kt7!#eh<Gf0Q2{Q!-F/&!|V$6O1fuf=fap+01Q!#9K'!#:v-!~c$nft!#:v'ei342H8pB2134i352H!s]$35i362H6!s2$6i372H5!s2$!s{%!#f`-!#fH/i385cstr0!sS$8i394cstr!s4$9i3:3NE!sA%:!$<3%ip+01aO!$<30i!uI'1i!$<3&^!$A~$!$<3&^!sH$f^!$<3&Pfcf_p!%@]&kfPp+01d!#:V%c!#8w$3S;z!$<3%dp+01m!$<30mfd!$<3'Sf0O1O2p!$<+'37Q20Q;z!$<+-!#?M$_O!#?M&_!$;''p!%x6&Q1cQ!%l2$_!#B30h!$`W+!#7=%JQ24f`!sg%!ww$:iQ:aO2!&2H$!t<'aO1Q2i!t3+mO!$2''!z&0!$2$=Lf2Q;M!'?f,!$2:$!$1p+!#5;B!$:jg!}H,!$1k[!~%A>!$9i:!#3kn!#3c$!+`h';{Q7Y!#34\!s+$!$250!xH8;QQ;R!$1q$1nf3Q:!%U-$:]!#3LU!s+$!$1l/f0Q!'GF$\!#A,-!#L>&o!#xg$!'Kk$!#F\$cO1fn!zP+oO1Q2w!s>+!sj,f1f5fZO:!uz$D!|b%f!$ha&`Q24!#D;$!$:5R!'Gx7!&|m';M!&%Gi42Q9iO3S;}!$rtO!$:3[!#=7F!'I8'!$CA/!{FQ!+->C!|V$;}!#;Qc!{CK1c!&y4$2!-:L%;!%1]%f5f3O2!$By2!$Z,$!{]kc!zl-n!#;o$nQ2x!{B$!-b+$!-b3$;|!{?24!{?7!$:@C!#<3%O4O!+h-$!'^c$k!$7V&!'_;,!sm&!sF%!s+$l!sLBl!s+$L!sL?212Li3;3RF!$:_$;!sY$!'K^210!%+h?!sL@N!sLH!%+h2!ts3!+,L$!$=Y81!$=Y=sp!$=,61!$=,G!sL9d!tx7!$<_C!sL2!#}j$!t8-!'='-!#YJ$2!#YJ>2!zW%2!#vu8rO1!'&e-!s9&!#@/%r!#\{2Q1eQ3;Q3=Q!-^d4qfp!-^d@tO1Q3B!-^L-4O2f0!#~j5!$#I'!u%8v!$#k-!u%%v!u%+v!u%1!t$3!-U6+!t$7w!-UX/\!s9&!t$&w!t$/!uv6uft!uvAxO!&F}&x!s{+x!s{&!v3-8!v3$!#~G1z!-0:/\!s9&!sk&z!th1?!s`+fx!#}h'f!+Nn$1!v/3!-&f+!#]N'~!sJ1[f{!-'6/\!s9&!tK&{!#b7%<0!sf&<1Q9NO2S<2O2!#7V/!'^63;vf1!#<|+!#<c`!#9m$w!#DSJ!sr?;w!#Oi0!#;oX;{Q4?!#;E&!'5D`nf!}Z%;yQ1eQ;Sf5!#:b<!$6K:1nf<fxO!'LM-<fyf6fr!'LO&Q3?Q;~Q<2f!yZ$!x5$f0Q9b!$TL&!{X4xfw!{XA{O1Q<0!{C/;O2ei3<2L3pB013<i3=2L2!s2$=!#9r'!#6Q9i3>2L!#Ms$>!#8Q<i3?3LOWpB213?g02G9Q1:Q!-l_$O2g02Gcf!%<a$!#[+$!zR,qQ1=f1O2!'AYv!%+5$!#VUNg02INQ!#W@'!'Lk$:!%5?,S<3!zY+<3!yzC!}7$2!~2'o!'cb$nf1Q!-pV$!yV/f!'|C$!%E/$DO2O!&oS%3!#f<$g!s+$7O6i3@2D4!s@$@i3A2D!xB%A!#?&1!$Rb5B2D!sx%B!sREC2D!xb%C!sR?!#@&$D2R!$:e$Di3E3RBC!s3$E!#=B1!t36F3RL!#<[$F!sSEG4RBAL!sT$G!sTEH3RB!t%%H!zs2!u76I5ATOPR!z{$Ii3J2WG!sa$Ji3K2WA!s2$!%H9Ci3L2DJ!sR$L!sREM2WR!sR$!%HkCi3N4Hre!#A]$N!uCC!sZ$Oi3O2W!wZ%!'g=BLi3P2LO!sR$Pi3Q2MU!s2$Qi3R2Kr!s2$!tx$2ti3S2M!u+%!&[U$ui3T3shi!s9$Ti3U3slo!s3$Ui3V2m5!s2$Vi3W2m!zp%W!s^$!$?X%i3X3st!zQ%Xo").
Qed.

(* [comment removed for export] *)
Lemma byte_zero_list (x : byte) : bv_unsigned x = 0 -> [x] = [b8 0].
Proof. intros Hx. f_equal. rewrite <- (definitions.Z_to_bv_bv_unsigned 8 x). rewrite Hx. reflexivity. Qed.

Lemma bytes4_range (x0 x1 x2 x3 : byte) :
  0 <= bv_unsigned x0 + 256 * bv_unsigned x1 + 65536 * bv_unsigned x2 + 16777216 * bv_unsigned x3 < 2^32.
Proof.
  pose proof (bv_unsigned_in_range 8 x0). pose proof (bv_unsigned_in_range 8 x1).
  pose proof (bv_unsigned_in_range 8 x2). pose proof (bv_unsigned_in_range 8 x3).
  unfold bv_modulus in *. cbn [Z.pow_pos Pos.iter Z.mul Pos.mul] in *. lia.
Qed.

Lemma le4_of_bytes (x0 x1 x2 x3 : byte) :
  le4 (wz (bv_unsigned x0 + 256 * bv_unsigned x1 + 65536 * bv_unsigned x2 + 16777216 * bv_unsigned x3)) = [x0; x1; x2; x3].
Proof.
  pose proof (bv_unsigned_in_range 8 x0). pose proof (bv_unsigned_in_range 8 x1).
  pose proof (bv_unsigned_in_range 8 x2). pose proof (bv_unsigned_in_range 8 x3).
  unfold bv_modulus in *. cbn [Z.pow_pos Pos.iter Z.mul Pos.mul] in *.
  rewrite le4_bytes by lia. unfold b8.
  (* [comment removed for export] *)
  f_equal; [|f_equal; [|f_equal; [|f_equal]]];
    (apply bv_eq; rewrite Z_to_bv_unsigned;
     match goal with |- bv_wrap 8 ?a = _ => change (bv_wrap 8 a) with (a mod 256)%Z end;
     Z.div_mod_to_equations; lia).
Qed.

Lemma shiftr5_ge v : 0 <= v < 256 -> 5 <= Z.shiftr v 5 -> 160 <= v.
Proof. intros Hv H. rewrite Z.shiftr_div_pow2 in H by lia. change (2^5) with 32 in H. Z.div_mod_to_equations. lia. Qed.
Lemma shiftr5_lt v : 0 <= v < 256 -> Z.shiftr v 5 < 5 -> v < 160.
Proof. intros Hv H. rewrite Z.shiftr_div_pow2 in H by lia. change (2^5) with 32 in H. Z.div_mod_to_equations. lia. Qed.
Lemma shiftr5_range v : 0 <= v < 256 -> 0 <= Z.shiftr v 5 < 8.
Proof. intros Hv. rewrite Z.shiftr_div_pow2 by lia. change (2^5) with 32. Z.div_mod_to_equations. lia. Qed.

Section FREE.
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (LB : list block) (lo : Z).
Hypothesis LO : ATOP <= lo.
Hypothesis TP : tp = Z_to_bv 64 RATP.

Theorem rlibc_free_implT : forall (ra sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (s : PState)
    (st : mstate) (blk : block) (off : Z) (errv : word),
  CINV st LB -> In blk LB -> 0 <= off -> blk_addr blk = conc st (blk_slot blk) + UNIT * off ->
  rmrep st m -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 8192 ->
  rw_cells psegs m (errno_addr tp) [C4 errv] ->
  a0 = Z_to_bv 64 (blk_addr blk) ->
  rimplT m (free st (Some (aadd (blk_slot blk) (UNIT * off)))) s
        (rfree_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st (lbrm LB blk) m errv s)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 rfree_entry) fc None m (seg_rom psegs)).
Proof using LO TP.
  intros until errv. intros C Hin Hoff HA MR MI ST SLO ERR A0.
  pose proof (ci_ticks _ _ C) as TK.
  pose proof (KINV_of_CINV _ _ C) as K0.
  pose proof (proj1 (List.Forall_forall _ _) (ci_blks _ _ C) blk Hin) as BK.
  pose proof (proj1 (List.Forall_forall _ _) (ci_bclr _ _ C) blk Hin) as BC.
  destruct BK as [(g & i & b & SL & HB & FB & I & NFR & (off' & O0 & OA & OS & OK & HK)) NG SZ].
  assert (off' = off) as ->.
  { rewrite HA in OA. unfold UNIT in OA. lia. }
  clear OA.
  set (c0 := blk_slot blk) in *. set (pf := aadd c0 (UNIT * off)) in *. set (LB' := lbrm LB blk) in *.
  pose proof (ci_gmetas _ _ C b g HB) as GO.
  destruct (go_region _ _ _ GO) as (r & Hr & Kr & B0 & B16 & SPAN & TOP).
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (Hres & WR & DJ & WA & WG).
  destruct (WR _ _ Hr) as (RB0 & RBAL & RL0 & RBC & RF).
  destruct BC as [(r0 & Hr0 & _ & A16 & AEND & AL & UNK) HD BB].
  rewrite <- FB, Hr in Hr0. assert (r0 = r) by congruence. subst r0.
  destruct (ki_slts _ _ _ K0 _ _ _ SL) as (GMg & Ec & _). fold c0 in Ec.
  destruct HK as (v3 & lo8 & hi & C3 & V31 & C2 & C1 & OFF). fold c0 in C3, C2, C1, OFF.
  cbn [aadd fst snd] in C3, C2, C1, OFF.
  (* [comment removed for export] *)
  assert (Fp : fst pf = fst b) by (unfold pf; cbn; symmetry; exact FB).
  assert (Cp : conc st pf = r_base r + snd pf) by (apply conc_region'; rewrite Fp; exact Hr).
  assert (Cc : conc st c0 = r_base r + snd c0) by (apply conc_region'; rewrite <- FB; exact Hr).
  assert (Sp : snd pf = snd c0 + 16 * off) by (unfold pf, UNIT; cbn; lia).
  assert (HAp : blk_addr blk = r_base r + snd pf) by (rewrite HA, Cc, Sp; unfold UNIT; lia).
  assert (Sc : snd c0 = snd b + 16 + get_stride (get_meta_rec st g) * i).
  { rewrite Ec. rewrite (slot_start'_mem _ b i (go_mem _ _ _ GO)). cbn. unfold UNIT. lia. }
  pose proof (go_stride _ _ _ GO) as [S16 SM]. pose proof (go_li _ _ _ GO) as LI.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  assert (ETP : bv_unsigned tp + -164 = 470796) by (rewrite TP; unfold RATP; rewrite unsigned_lit by lia; reflexivity).
  pose proof LO as LOv. atop_facts.
  (* [comment removed for export] *)
  assert (SIM : (get_stride (get_meta_rec st g) * i) mod 16 = 0).
  { unfold UNIT in SM. rewrite Z.mul_mod, SM, Z.mul_0_l by lia. reflexivity. }
  assert (SI0 : 0 <= get_stride (get_meta_rec st g) * i) by (apply Z.mul_nonneg_nonneg; unfold UNIT in S16; lia).
  assert (SIL : get_stride (get_meta_rec st g) * (i + 1) <= get_stride (get_meta_rec st g) * (m_last_idx (get_meta_rec st g) + 1)).
  { apply Z.mul_le_mono_nonneg_l; unfold UNIT in S16; lia. }
  unfold sstart_of in SPAN. rewrite (go_mem _ _ _ GO) in SPAN. cbn [default id snd] in SPAN.
  assert (P16m : snd pf mod 16 = 0).
  { rewrite Sp, Sc. set (si := get_stride (get_meta_rec st g) * i) in *. unfold UNIT, IB in *. clear - SIM B16 Hoff. Z.div_mod_to_equations. lia. }
  assert (PHI : snd pf + 16 <= round_up_pg (r_len r)).
  { rewrite Sp, Sc. set (si := get_stride (get_meta_rec st g) * i) in *. set (stq := get_stride (get_meta_rec st g)) in *.
    unfold UNIT, IB in *.
    assert (16 * off + 16 <= stq) by (clear - OS SZ SM Hoff S16; Z.div_mod_to_equations; lia).
    rewrite Z.mul_add_distr_l, Z.mul_1_r in SIL. fold si in SIL. lia. }
  assert (HAR : 0 <= r_base r + snd pf /\ r_base r + snd pf + 16 <= 2^64) by (atop_facts; pose proof (round_up_pg_ge (r_len r)); lia).
  assert (DRr : r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x94000 <= r_base r) by (apply (rreserved_disjoint1 _ _ RF); lia).
  (* [comment removed for export] *)
  clear SIM SM B16 RBAL AL. change (frozen (snd pf mod 16 = 0)) in P16m.
  assert (EB : aadd pf (- (UNIT * (lo8 + 256 * hi)) - UNIT) = b).
  { unfold aadd. apply injective_projections; cbn; [exact Fp| unfold UNIT in *; lia]. }
  destruct HB as [ai Hgh].
  (* [comment removed for export] *)
  assert (Cb : conc st b = r_base r + snd b) by (apply conc_region'; exact Hr).
  pose proof (shiftr5_range v3) as SR5.
  destruct (rmrep_shadow_read st m (fst c0) r (snd c0 + UNIT * off - 3) v3 MR ltac:(rewrite <- FB; exact Hr) Kr ltac:(unfold UNIT, IB in *; lia) C3) as [_ V3R].
  (* [comment removed for export] *)
  assert (RDB : forall q : aptr, fst q = fst b -> 0 <= snd q < round_up_pg (r_len r) ->
            exists x : byte, bytes_at psegs m (r_base r + snd q) [x] /\ rdv pans_mem m st q = bv_unsigned x).
  { intros q Fq Hq.
    assert (Hrq : s_regions st !! fst q = Some r) by (rewrite Fq; exact Hr).
    destruct (SH _ r Hr Kr) as [WRr _].
    assert (W1 : wr_at psegs m (r_base r + snd q) 1).
    { destruct WRr as (W0 & Wn & W). split; [lia|]. split; [pose proof (round_up_pg_ge (r_len r)); atop_facts; lia|].
      intros j Hj. replace (r_base r + snd q + j) with (r_base r + (snd q + j)) by lia. apply W. lia. }
    destruct (rwr_at_bytes_exist m _ 1 W1 ltac:(lia) ltac:(pose proof (round_up_pg_ge (r_len r)); lia)) as (bs & L & B).
    destruct bs as [|x [|]]; try discriminate. exists x. split; [exact B|].
    eapply (rrdv_cur m st m q r x MR Hrq Kr Hq); [intros; reflexivity| exact B]. }
  (* [comment removed for export] *)
  unfold free.
  eapply (rimplT_bind m (free_hdr st pf) _ s
           (fun r1 s' ms' => s' = s /\ r1 = Some (hdr_st st pf, g, i) /\
              rfhead_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 F fc lo st m (hdr_st st pf) g i (m_last_idx (get_meta_rec st g)) ms')).
  { unfold free_hdr, get_meta. apply rimplT_guard. intros _.
    apply rimplT_rd16. apply rimplT_rd8. cbv zeta. apply rimplT_rd8.
    rewrite (rdv_known m st (aadd pf (-4)) 0) by (cbn [aadd fst snd]; replace (snd pf + -4) with (snd c0 + UNIT * off - IB) by (unfold UNIT, IB in *; lia); exact OK).
    rewrite (rdv_known m st (aadd pf (-3)) v3) by (cbn [aadd fst snd]; replace (snd pf + -3) with (snd c0 + UNIT * off - 3) by (unfold UNIT in *; lia); exact C3).
    rewrite (rdv_known m st (aadd pf (-2)) lo8) by (cbn [aadd fst snd]; replace (snd pf + -2) with (snd c0 + UNIT * off - 2) by (unfold UNIT in *; lia); exact C2).
    rewrite (rdv_known m st (aadd (aadd pf (-2)) 1) hi) by (cbn [aadd fst snd]; replace (snd pf + -2 + 1) with (snd c0 + UNIT * off - 1) by (unfold UNIT in *; lia); exact C1).
    cbn [Z.eqb negb]. rewrite EB. unfold get_group. rewrite Hgh. cbn [g_meta].
    apply rimplT_guard; intros G11. apply rimplT_guard; intros G12. apply rimplT_guard; intros G13. apply rimplT_guard; intros G14.
    destruct (s_areas st !! area_of g) as [ar|] eqn:AR1; [| apply rimplT_guard; intros; discriminate].
    apply rimplT_guard; intros G15. apply rimplT_guard; intros G16. apply rimplT_guard; intros G17. cbv beta.
    unfold slot_start. rewrite (go_mem _ _ _ GO). cbv beta zeta.
    apply Z.eqb_eq in G15. apply Z.leb_le in G12. apply negb_true_iff in G13. apply negb_true_iff in G14.
    rewrite V31 in G12, G13, G14, G16.
    set (e := aadd (aadd b (UNIT + get_stride (get_meta_rec st g) * Z.land v3 31)) (get_stride (get_meta_rec st g) - IB)).
    assert (Fe : fst e = fst b) by reflexivity.
    assert (Se : snd e = snd b + 16 + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - 4).
    { unfold e. cbn [aadd snd]. rewrite V31. unfold UNIT, IB. lia. }
    (* [comment removed for export] *)
    pose proof (go_sc _ _ _ GO) as GSC.
    assert (WALK : forall r32 : Z,
      (160 <= v3 -> Z.shiftr v3 5 = 5 /\ 5 <= r32 < 2^32
          /\ bytes_at psegs m (conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB - 4) (le4 (wz r32))
          /\ bytes_at psegs m (conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB - 5) [b8 0]) ->
      (if 160 <=? v3 then r32 else Z.shiftr v3 5) <= conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB - (r_base r + snd pf) ->
      bytes_at psegs m (conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB - (if 160 <=? v3 then r32 else Z.shiftr v3 5)) [b8 0] ->
      bytes_at psegs m (conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB) [b8 0] ->
      evt psegs (fun ms' => s = s /\ Some (hdr_st st pf, g, i) = Some (hdr_st st pf, g, i) /\
                 rfhead_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 a0 F fc lo st m (hdr_st st pf) g i (m_last_idx (get_meta_rec st g)) ms')
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 rfree_entry) fc None m (seg_rom psegs))).
    { intros r32 BIG RSVLE RB0r RE0.
      eapply evt_mono.
      { eapply (rfree_head ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo st pf r g (mkGhdr (Some g) ai) ar v3 lo8 hi r32);
          first [exact MR | exact MI | exact TK | exact ST | exact LO | exact Kr | idtac].
        all: rewrite ?EB, ?V31.
        - lia.
        - rewrite Fp. exact Hr.
        - rewrite A0, HAp. apply unsigned_lit. lia.
        - exact P16m.
        - rewrite Sp, Sc. lia.
        - unfold pf in OFF |- *. cbn [aadd snd] in OFF |- *. lia.
        - exact PHI.
        - replace (snd pf - 4) with (snd c0 + UNIT * off - IB) by (unfold UNIT, IB in *; lia). unfold pf; cbn [aadd fst]. exact OK.
        - replace (snd pf - 3) with (snd c0 + UNIT * off - 3) by (unfold UNIT in *; lia). unfold pf; cbn [aadd fst]. exact C3.
        - replace (snd pf - 2) with (snd c0 + UNIT * off - 2) by (unfold UNIT in *; lia). unfold pf; cbn [aadd fst]. exact C2.
        - replace (snd pf - 1) with (snd c0 + UNIT * off - 1) by (unfold UNIT in *; lia). unfold pf; cbn [aadd fst]. exact C1.
        - exact Hgh.
        - reflexivity.
        - exact (go_slot _ _ _ GO).
        - destruct (go_slot _ _ _ GO) as (a & ara & k & Ha & Hk & ->). destruct (WA a ara Ha) as (rg0 & _ & A00 & _). cbn. unfold AREA_HDR, META_SIZE. lia.
        - exact (go_mem _ _ _ GO).
        - exact AR1.
        - exact G15.
        - exact (ci_ainit _ _ C _ _ AR1).    (* [comment removed for export] *)
        - exact (go_avail _ _ _ GO).
        - exact (go_freed _ _ _ GO).
        - exact (proj2 (proj2 (proj2 (ki_cx _ _ _ K0)))).
        - lia.
        - rewrite (go_freeable _ _ _ GO). lia.
        - clear - GSC; lia.
        - pose proof (go_maplen _ _ _ GO). lia.
        - exact G12.
        - exact G13.
        - exact G14.
        - intros Hsc. apply Z.ltb_lt in Hsc. rewrite Hsc in G16. apply andb_true_iff in G16. destruct G16 as [G16a G16b].
          apply Z.leb_le in G16a. apply Z.ltb_lt in G16b. lia.
        - intros Hsc. destruct (Z.ltb_spec (m_sizeclass (get_meta_rec st g)) 48); [lia|]. apply Z.eqb_eq in G16. exact G16.
        - intros Hml. destruct (Z.eqb_spec (m_maplen (get_meta_rec st g)) 0); [clear - OFF SZ AEND TOP HAp Hml; lia|]. cbn [negb] in G17. apply Z.leb_le in G17.
          unfold UNIT in G17.
          replace (m_maplen (get_meta_rec st g) * 4096) with (m_maplen (get_meta_rec st g) * 256 * 16) in G17 by lia.
          rewrite Z.div_mul in G17 by lia. lia.
        - lia.
        - exact S16.
        - rewrite Cb, Sp, Sc. unfold UNIT, IB in *. lia.
        - rewrite Cb. rewrite Z.mul_add_distr_l, Z.mul_1_r in SIL. unfold UNIT, IB in *. lia.
        - exact BIG.
        - exact RSVLE.
        - exact RB0r.
        - exact RE0.
        - intros b' gh' Hb' Fb'. specialize (HD b' gh' Hb' ltac:(rewrite Fb', Fp; exact FB)).
          rewrite (conc_region' st b' r) in HD by (rewrite Fb', Fp; exact Hr). unfold IB in HD.
          clear - HD HAp SZ. lia. (* [comment removed for export] *) }
      intros ms' FP. split; [reflexivity|]. split; [reflexivity|]. unfold hdr_st. rewrite <- V31. exact FP. }
    (* [comment removed for export] *)
    assert (EQE : forall k, r_base r + snd (aadd e (- k)) = conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB - k).
    { intros k. cbn [aadd snd]. rewrite Se, Cb. unfold UNIT, IB. lia. }
    assert (EQE0 : r_base r + snd e = conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB).
    { rewrite Se, Cb. unfold UNIT, IB. lia. }
    assert (ERNG : snd e + 1 <= round_up_pg (r_len r) /\ snd pf <= snd e /\ 16 <= snd e).
    { rewrite Se, Sp, Sc. rewrite Z.mul_add_distr_l, Z.mul_1_r in SIL. unfold UNIT, IB in *. lia. }
    assert (DIFF : snd e - snd pf = conc st b + UNIT + get_stride (get_meta_rec st g) * i + get_stride (get_meta_rec st g) - IB - (r_base r + snd pf)).
    { rewrite Se, Cb. unfold UNIT, IB. lia. }
    
    unfold get_nominal_size. apply rimplT_rd8. cbv zeta.
    rewrite (rdv_known m st (aadd pf (-3)) v3) by (cbn [aadd fst snd]; replace (snd pf + -3) with (snd c0 + UNIT * off - 3) by (unfold UNIT in *; lia); exact C3).
    apply rimplT_if; intros HR5.
    - (* [comment removed for export] *)
      apply Z.leb_le in HR5.
      apply rimplT_guard; intros G20. apply Z.eqb_eq in G20.
      apply rimplT_rd32. 
      destruct (RDB (aadd e (-4)) Fe ltac:(cbn [aadd snd]; lia)) as (x0 & BX0 & RX0). rewrite RX0. 
      destruct (RDB (aadd (aadd e (-4)) 1) Fe ltac:(cbn [aadd snd]; lia)) as (x1 & BX1 & RX1). rewrite RX1. 
      destruct (RDB (aadd (aadd e (-4)) 2) Fe ltac:(cbn [aadd snd]; lia)) as (x2 & BX2 & RX2). rewrite RX2.
      destruct (RDB (aadd (aadd e (-4)) 3) Fe ltac:(cbn [aadd snd]; lia)) as (x3 & BX3 & RX3). rewrite RX3.
      pose proof (bytes4_range x0 x1 x2 x3) as U32. pose proof (le4_of_bytes x0 x1 x2 x3) as LE4.
      set (r32 := bv_unsigned x0 + 256 * bv_unsigned x1 + 65536 * bv_unsigned x2 + 16777216 * bv_unsigned x3) in *.
      apply rimplT_guard; intros G21. apply Z.leb_le in G21.
      apply rimplT_rd8. destruct (RDB (aadd e (-5)) Fe ltac:(cbn [aadd snd]; lia)) as (x5 & BX5 & RX5). rewrite RX5.
      apply rimplT_guard; intros G25. apply Z.eqb_eq in G25.
      apply rimplT_guard; intros G22. apply Z.leb_le in G22.
      apply rimplT_rd8. destruct (RDB (aadd e (- r32)) Fe ltac:(cbn [aadd snd]; lia)) as (xc & BXc & RXc). rewrite RXc.
      apply rimplT_guard; intros G23. apply Z.eqb_eq in G23.
      apply rimplT_rd8. destruct (RDB e Fe ltac:(lia)) as (xe & BXe & RXe). rewrite RXe.
      apply rimplT_guard; intros G24. apply Z.eqb_eq in G24.
      apply rimplT_ret. rewrite V31.
      specialize (SR5 V3R). pose proof (shiftr5_ge v3 V3R HR5) as V160.
      assert (H160 : (160 <=? v3) = true) by (apply Z.leb_le; exact V160).
      
      apply (WALK r32).
      + intros _. split; [exact G20|]. split; [lia|]. split.
        * rewrite <- (EQE 4). rewrite LE4. change [x0; x1; x2; x3] with ([x0] ++ ([x1] ++ ([x2] ++ [x3]))).
          apply bytes_at_app. split; [exact BX0|]. apply bytes_at_app. split; [cbn [length Z.of_nat Pos.of_succ_nat]; cbn [aadd snd] in BX1 |- *; replace (r_base r + (snd e + -4) + 1) with (r_base r + (snd e + -4 + 1)) by lia; exact BX1|].
          apply bytes_at_app. split; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; cbn [aadd snd] in BX2, BX3 |- *.
          -- replace (r_base r + (snd e + -4) + 1 + 1) with (r_base r + (snd e + -4 + 2)) by lia. exact BX2.
          -- replace (r_base r + (snd e + -4) + 1 + 1 + 1) with (r_base r + (snd e + -4 + 3)) by lia. exact BX3.
        * rewrite <- (EQE 5), <- (byte_zero_list x5 G25). exact BX5.
      + rewrite H160, <- DIFF. exact G22.
      + rewrite H160, <- (EQE r32), <- (byte_zero_list xc G23). exact BXc.
      + rewrite <- EQE0, <- (byte_zero_list xe G24). exact BXe.
    - (* [comment removed for export] *)
      apply Z.leb_gt in HR5.
      apply rimplT_guard; intros G22. apply Z.leb_le in G22.
      apply rimplT_rd8. destruct (RDB (aadd e (- Z.shiftr v3 5)) Fe ltac:(cbn [aadd snd]; clear - SR5 V3R ERNG; lia)) as (xc & BXc & RXc). rewrite RXc.
      apply rimplT_guard; intros G23. apply Z.eqb_eq in G23.
      apply rimplT_rd8. destruct (RDB e Fe ltac:(lia)) as (xe & BXe & RXe). rewrite RXe.
      apply rimplT_guard; intros G24. apply Z.eqb_eq in G24.
      apply rimplT_ret. rewrite V31.
      specialize (SR5 V3R). pose proof (shiftr5_lt v3 V3R HR5) as V160.
      assert (H160 : (160 <=? v3) = false) by (apply Z.leb_gt; exact V160).
      
      apply (WALK 0).
      + intros H. exfalso. clear -H V160. lia.
      + rewrite H160, <- DIFF. exact G22.
      + rewrite H160, <- (EQE (Z.shiftr v3 5)), <- (byte_zero_list xc G23). exact BXc.
      + rewrite <- EQE0, <- (byte_zero_list xe G24). exact BXe. }

  intros r1 s' ms1 (-> & -> & FH). cbv beta iota.
  destruct FH as (x1 & x5 & x6 & x7 & junk & m1 & -> & PE1 & WM1 & MI1 & ST1 & FR1 & MR1).
  set (st1 := hdr_st st pf) in *.
  assert (TK1 : ticks_ok st1) by (unfold st1; apply ticks_ok_hdr_st; exact TK).
  assert (MSL1 : meta_slot st1 g) by (exact (go_slot _ _ _ GO)).
  assert (HK123 : forall k, 1 <= k <= 3 -> exists w, cell_read (get_shadow st (fst pf)) (snd pf - k) = Known w).
  { intros k Hk. unfold pf; cbn [aadd fst snd].
    assert (CS : k = 1 \/ k = 2 \/ k = 3) by lia.
    destruct CS as [-> |[-> | ->]];
      [exists hi; replace (snd c0 + UNIT * off - 1) with (snd c0 + UNIT * off - 1) by lia
      |exists lo8|exists v3];
      [rewrite <- C1 | rewrite <- C2 | rewrite <- C3]; f_equal; unfold UNIT; lia. }
  assert (FP1 : forall a, rfree_fp st1 lo (bv_unsigned sp - 48) a -> rfree_fp st lo (bv_unsigned sp) a).
  { intros a Ha. eapply (rfree_fp_hdr_st st pf lo (bv_unsigned sp) (bv_unsigned sp - 48) a TK HK123); [lia| exact Ha]. }
  assert (ERR1 : rw_cells psegs m1 (errno_addr tp) [C4 errv]).
  { eapply rpres_except_rw_cells; [exact PE1 | exact ERR |]. cbn [cells_size csize Nat.add]. intros a Ha.
    rewrite ETP in Ha. eapply rerrno_not_free_fp; [exact MR | exact LO | lia]. }
  assert (TF : Z.testbit (m_freed (get_meta_rec st g)) i = false).
  { destruct (Z.testbit (m_freed (get_meta_rec st g)) i) eqn:E; [exfalso; apply NFR; left; exact E| reflexivity]. }
  assert (TA : Z.testbit (m_avail (get_meta_rec st g)) i = false).
  { destruct (Z.testbit (m_avail (get_meta_rec st g)) i) eqn:E; [exfalso; apply NFR; right; exact E| reflexivity]. }
  (* [comment removed for export] *)
  assert (BLKR : forall stX blk', s_regions stX = s_regions st -> In blk' (lbrm LB blk) -> exists r', s_regions stX !! fst (blk_slot blk') = Some r').
  { intros stX blk' ERX Hb'. rewrite ERX. unfold lbrm in Hb'. apply In_filter_iff in Hb'. destruct Hb' as [Hb' _].
    destruct (proj1 (List.Forall_forall _ _) (ci_bclr _ _ C) blk' Hb') as [(r' & Hr' & _) _ _]. exists r'. exact Hr'. }
  unfold free_tail. cbv zeta. change (get_meta_rec st1 g) with (get_meta_rec st g).
  apply rimplT_guard. intros _.
  apply rimplT_if; intros HC.
  - (* [comment removed for export] *)
    apply negb_true_iff in HC. apply orb_false_iff in HC. destruct HC as [Hfz Hall]. apply Z.eqb_neq in Hfz. apply Z.eqb_neq in Hall.
    apply rimplT_ret.
    eapply evt_mono.
    { eapply (rfree_triv ra sp gp tp t0 t1 t2 s0 s1 a0 x5 x6 x7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 F fc m1 junk lo st st1 g i);
        first [exact MR1 | exact MI1 | exact MSL1 | exact TF | exact TA | exact Hfz | exact Hall | exact FR1 | exact ST1 | exact LO | reflexivity | idtac].
      all: try exact (go_freed _ _ _ GO). all: try exact (go_avail _ _ _ GO). all: change (get_meta_rec st1 g) with (get_meta_rec st g); lia. }
    intros ms' TPo. unfold rftriv_post in TPo.
    destruct TPo as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & m' & -> & PE' & WM' & MI' & ST' & MR').
    split; [reflexivity|]. do 16 eexists. split; [reflexivity|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply rpres_except_rw_cells; [exact PE' | exact ERR1 |]. cbn [cells_size csize Nat.add]. intros a Ha.
             rewrite ETP in Ha. eapply rerrno_not_free_fp; [exact MR | exact LO | lia]. }
    split; [exact MR'|].
    split. { eapply rpres_except_mono; [eapply rpres_except_trans; [exact PE1| exact PE']|]. intros a Ha. left. exact Ha. }
    split; [intros rid r' H; exact H|].
    split; [intros blk' Hb'; apply (BLKR _ blk' eq_refl Hb')|].
    split; reflexivity.
  - (* [comment removed for export] *)
    
    assert (HNT : m_freed (get_meta_rec st g) = 0 \/ Z.lor (m_freed (get_meta_rec st g)) (m_avail (get_meta_rec st g)) + bit i = mask_upto (m_last_idx (get_meta_rec st g))).
    { apply negb_false_iff in HC. apply orb_true_iff in HC. destruct HC as [HC|HC]; apply Z.eqb_eq in HC; auto. }
    eapply rimplT_evt.
    { eapply (rfree_tocall ra sp gp tp t0 t1 t2 s0 s1 a0 x5 x6 x7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 F fc m1 st1 g i);
        first [exact MR1 | exact MI1 | exact MSL1 | exact TF | exact TA | exact HNT | idtac].
      all: try exact (go_freed _ _ _ GO). all: try exact (go_avail _ _ _ GO). all: change (get_meta_rec st1 g) with (get_meta_rec st g); lia. }
    intros ms2 (y2 & y3 & y4 & y5 & y6 & y7 & ->).
    assert (HLB : forall b', In b' LB' -> In b' LB /\ blk_slot b' <> blk_slot blk).
    { intros b' Hb'. unfold LB', lbrm in Hb'. apply In_filter_iff in Hb'. destruct Hb' as [H1 H2]. split; [exact H1|].
      intros E. rewrite E, aptr_eqb_refl in H2. exact H2. }
    assert (K1 : KINV st1 LB' 0).
    { unfold st1. eapply (KINV_hdr_st st LB LB' 0 pf blk r C Hin); [| exact HLB | rewrite Fp, FB; reflexivity | rewrite Fp; exact Hr | symmetry; exact HAp | exact P16m].
      unfold LB', lbrm. apply (KINV_filter_slot st LB 0 (fun s => negb (aptr_eqb s (blk_slot blk)))). exact K0. }
    assert (L1 : LPRE st1 LB' 0 g b i).
    { unfold LB', lbrm. apply (LPRE_intro st1 LB 0 g b i blk); [exact (ki_slts _ _ _ K0) | exists ai; exact Hgh | exact SL | exact NFR | exact NG | pose proof (go_sc _ _ _ GO); change (get_meta_rec st1 g) with (get_meta_rec st g); lia]. }
    assert (Z1 : ZINV st1 []) by (unfold st1; apply ZINV_hdr_st; apply (ZINV_of_CINV _ _ C)).
    assert (OOK1 : oracle_ok m m1 st1).
    { unfold st1. apply oracle_ok_hdr_st; [exact TK|]. eapply (roracle_ok_pres m m m1 st lo (bv_unsigned sp) m); [apply oracle_ok_refl | exact MR | exact LO | exact PE1]. }
    change (wz (conc st g)) with (Z_to_bv 64 (conc st1 g)). change (Z_to_bv 64 (conc st g)) with (Z_to_bv 64 (conc st1 g)).
    eapply (rntf_implT gp tp s4 s5 s6 s7 s8 s9 s10 s11 F fc m LB' lo LO);
      [exact K1 | exact L1 | exact Z1 | exact MR1 | exact MI1 | exact OOK1 | rewrite unsigned_lit by lia; exact ST1 | rewrite unsigned_lit by lia; unfold FUEL; cbn [Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Pos.mul]; lia |].
    (* [comment removed for export] *)
    
    intros st2 mi ms3 NQ. unfold rntf_q in NQ.
    destruct NQ as (u0 & u1 & u2 & a0v & a1v & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & u14 & m3 & -> & MI3 & ST3 & MR3 & PE3 & [c3 KI3] & ZI3 & FR3 & RES3 & OOK3).
    rewrite unsigned_lit in ST3, PE3 by lia.
    replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) in PE3 by lia.
    replace (ret_pc (Z_to_bv 64 0x195c0)) with (Z_to_bv 64 0x195c0) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
    assert (PE13 : rpres_except (rfree_fp st lo (bv_unsigned sp)) m m3).
    { eapply rpres_except_trans; [exact PE1|]. eapply rpres_except_mono; [exact PE3| exact FP1]. }
    assert (FR3' : rw_cells psegs m3 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rpres_except_rw_cells; [exact PE3 | exact FR1 |]. cbn [cells_size csize Nat.add length]. intros a Ha Hfp.
      pose proof (rfree_fp_lt st1 m1 lo (bv_unsigned sp - 48) a MR1 LO ltac:(lia) Hfp). lia. }
    assert (ERR3 : rw_cells psegs m3 (errno_addr tp) [C4 errv]).
    { eapply rpres_except_rw_cells; [exact PE3 | exact ERR1 |]. cbn [cells_size csize Nat.add]. intros a Ha.
      rewrite ETP in Ha. eapply rerrno_not_free_fp; [exact MR1 | exact LO | lia]. }
    pose proof (nf_regions _ _ FR3) as ER3. change (s_regions st1) with (s_regions st) in ER3.
    pose proof (nf_brk _ _ FR3) as EB3. change (ctx st1) with (ctx st) in EB3.
    destruct mi as [[bm len]|].
    + (* [comment removed for export] *)
      cbv beta iota.
      destruct RES3 as (-> & -> & LEN & SND & (r2 & Hr2 & Kr2 & Lr2) & NOG).
      replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
      pose proof Hr2 as Hr2'. rewrite ER3 in Hr2'.
      destruct (WR _ _ Hr2') as (R2B0 & R2AL & R2L & R2C & R2F). atop_facts.
      assert (R2D : r_base r2 + round_up_pg (r_len r2) <= 0x10000 \/ 0x94000 <= r_base r2) by (apply (rreserved_disjoint1 _ _ R2F); lia).
      assert (CB2 : conc st2 bm = r_base r2) by (rewrite (conc_region' st2 bm r2 Hr2); lia).
      pose proof (round_up_pg_ge (r_len r2)) as RU2.
      eapply rimplT_evt.
      { eapply (rfree_tomunmap sp gp tp u0 u1 u2 s0 s1 u5 u6 u7 u8 u9 u10 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u11 u12 u13 u14 _ ra (wz (conc st2 bm)) _ _ F fc m3 junk lo len st2 errv);
          first [exact TP | exact MR3 | exact MI3 | exact LEN | exact FR3' | exact ERR3 | exact ST3 | exact LO | lia]. }
      intros ms4 FM. unfold rfmun_post in FM.
      destruct FM as (w0 & w1 & w2 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & m4 & -> & MU4 & WM4 & MI4 & ST4 & FR4 & ERR4 & MR4).
      eapply (rimplT_munmap m (conc st2 bm) len _ s).
      { eapply rmunmap_spec.
        - rewrite unsigned_lit by lia. exact ST4.
        - exact ERR4.
        - exact MI4.
        - unfold wz. reflexivity.
        - unfold wz. reflexivity.
        - lia.
        - rewrite Lr2, mmap_len_round. lia.
        - lia.
        - rewrite unsigned_lit by lia. lia.
        - rewrite ETP, unsigned_lit by lia. lia.
        - rewrite Lr2, mmap_len_round, unsigned_lit by lia. lia.
        - rewrite ETP, Lr2, mmap_len_round. clear - R2D CB2; lia.
        - rewrite TP; unfold RATP; rewrite unsigned_lit by lia. lia. }
      intros a ms5 MP. cbv beta. unfold rmunmap_post in MP.
      destruct MP as (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & m5 & -> & MU5 & _ & MI5 & ST5 & ERR5 & ERNG).
      rewrite (munmap_ok_range_val a ERNG).
      apply rimplT_ret.
      replace (ret_pc (Z_to_bv 64 0x195f0)) with (Z_to_bv 64 0x195f0) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
      rewrite unsigned_lit in MU5, ST5 by lia. rewrite Lr2, mmap_len_round, ETP in MU5.
      (* [comment removed for export] *)
      assert (AMC2 : amc (ctx st2) = amc (ctx st)) by (rewrite (nf_amc _ _ FR3); reflexivity).
      assert (MP2 : ci_mptrs st2) by (eapply (ci_mptrs_frame st st2 (ci_mp _ _ C) AMC2); [rewrite (nf_areas _ _ FR3); reflexivity| exact ER3]).
      assert (NOG' : forall b' gh, s_groups st2 !! b' = Some gh -> fst b' <> fst bm) by (intros b' gh Hb'; exact (NOG b' gh Hb')).
      pose proof (rptrs_in_norid st2 LB' c3 (fst bm) r2 m4 KI3 ZI3 MR4 Hr2 Kr2 NOG' MP2) as PTR.
      pose proof (rmrep_drop_region st2 (fst bm) PTR m4 MR4) as MRd4.
      assert (MRd5 : rmrep (drop_region (fst bm) st2) m5).
      { eapply (rmrep_after_munmap st2 (fst bm) r2 m4 m5); [exact MRd4 | exact MR4 | exact Hr2 | exact Kr2 | rewrite <- CB2; exact MU5 | lia]. }
      assert (FR5 : rw_cells psegs m5 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply rrw_cells_agree'; [exact FR4|]. cbn [cells_size csize Nat.add length]. intros x Hx. apply MU5. rewrite wa_unsigned by lia.
        rewrite ?ETP. cbn [outside]. repeat split; lia. }
      eapply evt_mono.
      { eapply (rfree_fin1 sp gp tp z0 z1 z2 s0 s1 (munmap_ret a) z3 z4 z5 z6 z7 z8 z9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z10 z11 z12 z13 _ ra (sx32 errv) (wz (conc st2 bm)) (wz len) (rg_errno a errv) F fc m5 junk lo (drop_region (fst bm) st2) errv);
          first [exact TP | exact MRd5 | exact MI5 | exact FR5 | apply le4_sx32 | exact ERR5 | exact ST5 | exact LO | lia]. }
      intros ms' FIN. unfold rffin_post in FIN.
      destruct FIN as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & v15 & m' & -> & MUf & WMf & MIf & STf & ERRf & MRf).
      split; [reflexivity|]. do 16 eexists. split; [reflexivity|].
      split; [exact MIf|]. split; [exact STf|]. split; [exact ERRf|]. split; [exact MRf|].
      split.
      { (* [comment removed for export] *)
        assert (DR : forall x, r_base r2 <= x < r_base r2 + round_up_pg (r_len r2) -> DROPPED st (drop_region (fst bm) st2) x).
        { intros x Hx. exists (fst bm), r2. split; [exact Hr2'|]. split; [| split; [exact Kr2| exact Hx]].
          cbn [drop_region s_regions set_shadow set_regions]. apply lookup_delete_eq. }
        eapply rpres_except_trans; [eapply rpres_except_mono; [exact PE13| intros x Hx; left; exact Hx]|].
        eapply rpres_except_trans; [eapply (rpres_except_of_munch_nw _ _ m3 m4 MU4)|].
        { intros x Hx NC. apply (outside_of_cover (fun a => rfree_fp st lo (bv_unsigned sp) a \/ DROPPED st (drop_region (fst bm) st2) a \/ 470796 <= a < 470800)); [| exact NC].
          cover_intervals ltac:(fun y Hy => left; apply rfree_fp_stack; lia). }
        eapply rpres_except_trans; [eapply (rpres_except_of_munch_nw _ _ m4 m5 MU5)|].
        { intros x Hx NC. apply (outside_of_cover (fun a => rfree_fp st lo (bv_unsigned sp) a \/ DROPPED st (drop_region (fst bm) st2) a \/ 470796 <= a < 470800)); [| exact NC].
          cover_intervals ltac:(fun y Hy => clear - SLO CB2 DR Hy; first [left; apply rfree_fp_stack; lia | right; right; lia | right; left; apply DR; lia]). }
        eapply (rpres_except_of_munch_nw _ _ m5 m' MUf).
        intros x Hx NC. apply (outside_of_cover (fun a => rfree_fp st lo (bv_unsigned sp) a \/ DROPPED st (drop_region (fst bm) st2) a \/ 470796 <= a < 470800)); [| exact NC].
        cover_intervals ltac:(fun y Hy => clear - SLO Hy; first [left; apply rfree_fp_stack; lia | right; right; lia]). }
      split.
      { intros rid r' H. cbn [drop_region s_regions set_shadow set_regions] in H. apply lookup_delete_Some in H. destruct H as [_ H]. rewrite <- ER3. exact H. }
      split.
      { intros blk' Hb'. pose proof (proj1 (List.Forall_forall _ _) (ki_blks _ _ _ KI3) blk' Hb') as BK'.
        destruct BK' as [(g' & i' & bb & SL' & HB' & FB' & _) _ _].
        destruct (go_region _ _ _ (ki_gmetas _ _ _ KI3 bb g' HB')) as (rr & Hrr & _).
        exists rr. cbn [drop_region s_regions set_shadow set_regions]. rewrite lookup_delete_ne; [rewrite <- FB'; exact Hrr|].
        intros E. destruct HB' as [ai' Hbb]. apply (NOG bb _ Hbb). rewrite E. exact FB'. }
      split; [exact EB3|].
      intros brid boff HB0. cbn [drop_region s_regions set_shadow set_regions ctx s_ctx].
      rewrite <- EB3 in HB0. destruct (ki_bk _ _ _ KI3 brid boff HB0) as (rb & Hrb & Krb).
      rewrite lookup_delete_ne; [rewrite ER3; reflexivity |].
      intros E. rewrite <- E, Hr2 in Hrb. assert (rb = r2) by congruence. subst rb. rewrite Kr2 in Krb. discriminate.
    + (* [comment removed for export] *)
      
      cbv beta iota. cbn in RES3. subst a1v.
      apply rimplT_ret.
      eapply evt_mono.
      { eapply (rfree_fin0 sp gp tp u0 u1 u2 s0 s1 u5 u6 u7 u8 u9 u10 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u11 u12 u13 u14 _ ra a0v _ _ F fc m3 junk lo st2 errv);
          first [exact TP | exact MR3 | exact MI3 | exact FR3' | exact ERR3 | exact ST3 | exact LO | lia]. }
      intros ms' FIN. unfold rffin_post in FIN.
      destruct FIN as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & v15 & m' & -> & MUf & WMf & MIf & STf & ERRf & MRf).
      split; [reflexivity|]. do 16 eexists. split; [reflexivity|].
      split; [exact MIf|]. split; [exact STf|]. split; [exact ERRf|]. split; [exact MRf|].
      split.
      { eapply rpres_except_trans; [eapply rpres_except_mono; [exact PE13| intros x Hx; left; exact Hx]|].
        eapply (rpres_except_of_munch_nw _ _ m3 m' MUf).
        intros x Hx NC. apply (outside_of_cover (fun a => rfree_fp st lo (bv_unsigned sp) a \/ DROPPED st st2 a \/ 470796 <= a < 470800)); [| exact NC].
        cover_intervals ltac:(fun y Hy => left; apply rfree_fp_stack; lia). }
      split; [intros rid r' H; rewrite <- ER3; exact H|].
      split; [intros blk' Hb'; apply (BLKR st2 blk' ER3 Hb')|].
      split; [exact EB3|].
      intros brid boff _. rewrite ER3. reflexivity.
Qed.
End FREE.
End CANSEC1.
