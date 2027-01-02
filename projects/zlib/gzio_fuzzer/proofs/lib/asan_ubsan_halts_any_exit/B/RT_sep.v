(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/B/RT_sep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 79 of its 727 lines of code are new or changed and 73 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_poison R_setshadow R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame RT_trans RT_facts0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_sep () := KReplay.lz_vm "#$Y`I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface=client_static!tG,4Init5Logic3and!tDr9in_ranges!uCqCLIENT_STATICC!uC8not!uAqR!t>+!s}d3Lib5Frame7outside!tyg6RT_rep4CS_W!xO82ex00C46Stdlib5Lists4List2In!sW29Datatypes4prod00K!sFA1C5!s}&6ZArith6BinInt1Z2le!sB>t!tw9or00!u9:q!tZ/!|E62!sD=8positive!sKI1!sKG3!v7=list!t8/!sF81!z|87f_equal!sC86eq_ind!x7+!vt&:!s,%_dec;Z_lt_le_de!~I36Specif7sumbool!~Ni6RT_sep;not_!{7&K!xF;1K!xF;1I!uH'9micromega:ZM!s1';!uV%!tq$!y44!vu30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!}$,!su35eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZ8!ut35!t~I3!sqF3!x:<8B!sJ&C!{'@CZ!sT$Checker_sou!xo?!}X%K!sFA1!t@A=!t@0C!{_<4find!#6X?!#4Y89False_!sc0!~70x!~Q:3a!z|%!#3-92!#8N75!t<$!#4do7geo_prb!#>ljstate5l_PRB!syp3lay!swp4l_SB!#=2;3add!sC=pow!sC<6modulo!tzktrans9reg_avoid!uyp2pr!tup<pclass!txv3l_T!{[n6geo_wf!{Zqrt!sys9layout_ok!s}p7regs!tzs7live!s{s6sec!twtquar!xktf!vot9budge!yjk<R_depot_defs8!s1%!ymr3dep!vsql_DNB!sysSS!syq7l_ACEIL!wlt3d_n!s{t5d_t!#Uql!uw%dep_inv!s{p8rt_coun!tyq6reg_wfI!yipregst!#\$l!s{$4reg0!#?I<of_natC!#J=;length!t`p2ca!svfA;R_sizeclass8MaxCountI35stdpp4base5NoDup00!uT<3ap!#3np4r_fl!#H>+!#[`$7ListDef6Forall00!yKp4ck!yJv_stI!#PAB!#^@79nth_error!z2=to_nat!#QIC1K!vFu1!#4^pca_init!#PgA2!vi<3na!x&s7r_muser!#6BpkUserCa!#=+qkUMap!#M2<mul!#3/r9ClassSize!u@qr_mfa!#9WpkFaCap!#Tk74Tru!#Tjh!v;07rz!s3$!s~t!w;$ID!s~s6needed!s}s?!y:+!#q%$!t-e!#ne+=disjoint_from!yGg;R_prim!#Bq$rinfo!s|s6RIS_of!s}s2!|?hA6Shadow4shad!tqtrb!#4L=ax!sC=div!sC=su!s}44Znat5Nat2Z9is_nonneg!sh<>pow_po!sND:pow!sJ'!#c649SatDivModCZ_mod!sP&!s,&K!#d;?!#mZ/!#i>D5Psatz06!sOK!#rK<3nat!sEC1!t5K5!sOK7!v+N!tL7!#oz+3!sD@!#mKE3!sIE7!#hL=N!wt8!sg25!ueN3!#C+u2C:!sze!#`/%4Comp8slot_geo!#=9pp_abeg!szsubeg!uws<live_in_slot!{\K4!y@>3Pol!#}o>1Z!zh8!#s55!$%$<6eq_dec!#p<78!#}R$_!#K,=divid!$%j<:mod_!sJ%!#t_E7!sn<<!sj%_mul!t\>!sL'trans!sL<8mul_comm!snDad!ur?7add_mo!#;Wg!y]&9geo_gra!#Y>q5l_PA!#`$sTCX!sysDTV!sysF!#avq>startup!wm%s!t&p8!sz$!#fgi6Layout?K_LOW_SHADOW_!#u?h!t%&@K_HIGH!t&'hi!v'kiface8SEGTOP_A!}7<Amul!#B-0!tOg9RT_facts07rta_sp0C4ELinuxProcessSemantics?!s<25State<sp_window_l!#;Qp7rtA!t^`hi!#?}D4!}7ssp!#SJg!#KI%3SHB!$8Z24Zdiv:Zminus_mod!$4\';setoid_ring<Ring_polynom!ub&!#_C+!sP/!$9Q%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3K!#XM<!ui9!sl0>mk_monpol_list!#NP<op!#\u=eq!#Ol<7quotrem!xFE3Mon00!sNFPol!xl:!sN2eq!sLE:norm!xg%!u:=div_mul!sG<5max!#?S>div_po!#@d>ax_spec!#Q;Bdiv!#63t!#H%+fram!$Loh!#AJ&sep_!s|$!#9Uo7fs!#_nj!#CD/apart!wJ6;ZifyClasses;rew_iff_rev!#HG2Peano2l!siC5mkre!yd4!#X0,6inj_l!#Dvq!uS&!#Un:fs!sC>snd!|+Bo!sG==mod_pos_b!$?&?:comparison!$?0=!sL/2!v?e3Lib9LiaTuning9zify_don!#L_F6!#Q9r4ac_T".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Definition live_iv (pn : Z * Z) : ivl := (fst pn, fst pn + snd pn).
Definition frame_iv (fk : Z * nat) : ivl := (fst fk, fst fk + fs_size (snd fk) - 8).
Definition fshad_iv (fk : Z * nat) : ivl := (shad (fst fk), shad (fst fk + fs_size (snd fk))).

Definition W_client (Σ : rtsA) (sp : Z) : list ivl :=
  [(sp, USTACK_TOP)] ++ CS_W ++ map live_iv (live Σ) ++ map frame_iv (frames Σ) ++ map fshad_iv (frames Σ).

Lemma not_outside : forall W lo hi x, In (lo, hi) W -> lo <= x < hi -> ~ outside W x.
Proof.
  induction W as [|[lo' hi'] W IH]; intros lo hi x Hin Hx Ho; [exact Hin|]. cbn in Hin, Ho. destruct Ho as [H1 H2].
  destruct Hin as [Hin|Hin]; [injection Hin as <- <-; exact (H1 Hx)| exact (IH _ _ _ Hin Hx H2)].
Qed.

Lemma outside_app_inv : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H; cbn in *; [split; [exact I | exact H]|].
  destruct H as [H1 H2]. destruct (IH _ _ H2) as [X Y]. split; [split; [exact H1 | exact X]| exact Y].
Qed.

Lemma outside_map_in : forall {X} (f : X -> ivl) l e x, In e l -> fst (f e) <= x < snd (f e) -> ~ outside (map f l) x.
Proof. intros X f l e x Hin Hx. apply (not_outside _ (fst (f e)) (snd (f e))); [|exact Hx]. apply in_map_iff. exists e. destruct (f e); split; reflexivity || exact Hin. Qed.

Ltac cs_pick lo hi := apply (not_outside CS_W lo hi); [unfold CS_W; repeat (first [left; reflexivity | right]) | lia].
Ltac rt_contra lo hi Hn := exfalso; apply Hn; exists lo, hi; split; [unfold RT_STATIC; repeat (first [left; reflexivity | right]) | lia].

Lemma client_static_cover : forall x, client_static x -> ~ outside CS_W x.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_sep ()) [] "#&_Xp%1p%2p%3p%4p'2g0000S10g000Nf0O1g001iS11g002DS12g003[S13f1O2g0056S14Q!s=$5OS15f1O2O1Q14g006fS16g008:S17f2O2O1f0Q12Q13f3O2Q!s_$Q15f4O2!t7$9JS18Q10!s%$!s/+!s@$dS19g00:;S1:!s?%O2S1;g00:[S1<!s9%f1f0O4S1=Q13O3S1>!sc%;;S1?f1f7!u$$;WS1@f7f0O2O2O2i202hipB0120O2i212lo!s4$1!tn$6Q17f6!u1$1!te2Q!t-$Q!t%$9O2Q1@f9!s|'!sv'!sV19Q1;Q!t{+2f0O4!tx$!sm&2f:!sm%:!sm1!tW,:!vb'!sv74!sv34f<!sv%<!sv'!s\65f1!s\15f=!s\%=!x:$2!tL,>!tL'!sh17f3!sh18f@!sh%@!xH$2g00<3S1Ag00<MS1B!sd/g00<gS1Cg00=ES1DQ!s%-g00=jS1EQ!s%&D!s/-!s%+!s5+Eg00>OS1FO1O1O1S1GO1S1H!s4'I!s/'J!s/%!s$1S1KQ1C!t$1!t=+E!s81I!s[,LO1S1MO1S1N!sv3OO4S1P!vD,9f5O4S1QO3!v^'Qg00?4S1R!v-/!tT1E!s%=!sG+HO1S1SO1!s$?S1T!t#7!u^;EQ!swEUO4S1VQ!u4?!wd+!u-5!sD;!s8%F!tKA!s$3S1W!tGX!s%+!y@$X!sy1YO1S1Z!s8/[!tD3\O4S1]!uy4\!x2C!tO/!w=2!tS+S1^!s/'_!tF1!tP/`O4S1ag00?TS1bQ1;O1S1cO3S1dO3S1eO3S1fO3!}y,B!#4x&!};%!z^-:f6O4S1gO3g00@4S1h!sH$0!s+$!#6q%Q10f0f0i221pi231zn2001122000120123123i241epB0124S1i!t20;f7O4S1jf0O6!tQ$0Q1Of7O3Q!t<=1!t27!t,'k!t,0<f8O4S1lf1!t,,Kf<O3!s3,=!uU%QS1m!s8%!s+$1Q1?f0fG!#4d$Gf;!#5N$!to'<!v`/IO2O1pB1000i252HxpB1125!#9%&1Q1?Q1KfF!sr%Ff:!sr1;O3Q!tJ&O!tJ+Q1KfI!sW%I!#7Q$!t>,JO2O1S1n!t5-!s\-H!s\%HQ1O!#6h%@mS1ofI!{w7!z#/J!yW%p!yj5q!sm$ATS1r!t_$Q1qO2!t=$q!us$2Q!s?%J!s?/J!u%/K!u%%sf0Q1@fKQ!sy&B4S1tQ17!w<$qfLg00CKS1uQ!#8`0!sE%O4S1vQ1v!#6,+v!#3rB!u[+!uK6w!sT7!s%+LO1S1xO1S1y!s_3zO4S1{!tII!sc4|!tD:EQ!t<%}!sW3~O4S20!t<I!sc321!uZ=MO1S22!sW33O4S24!t<H!sc55!t<:!#;O226O4S27!t4'!#9$'!#66L!#6v228O4S29!sf328!xR@!s{+Z!su1!t#/:O4S2;!t#4:!x5=!#7n1Y!sp'<!s}/=!s3/>O4S2?!w;@EQ!sY1@!#:|9!sT+!t<$S2AO1S2BO!uK2CO4S2D!#=?EEQ!sc%S2E!sf/F!tk4!sE0GO4S2H!uFB!sb,A!tm1O1S2I!xf7!xo/!#<#-DQ!#;_&!si/!#CZ1S2KO4S2L!{AI!sc4M!x^FDQ!#=-2S2!{a-S2OO4S2P!xVC!sY0QQ1`O4S2RQ1cO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3g00CeS2a!#6A$O2!#6N/7O3ep-!tg%bg00D?S2bO1g00DkS2cQ!s3&EKQ10f1O2S2dg00EiS2eQ1!#P&$FGS2fg00FkS2g!s;'GVS2hg00H5S2iQ2ig00HUS2jg00I5S2kQ!sQ&Q2hQ!sG$Q!sB%YS2l!#J2$JD!tc$FO2S2mg00JgS2ng00KNS2o!sA$qO2S2pO4g00L1S2qO7S2rg00LQS2sQ2iO1Q2f!t7:M3S2t!sB7Q!tj9Q!te$Q!tH&KO2g00MWS2uQ2mO4Q!tK%vg00N>!se7f3O6S2wO7Q!th+!tL:vQ2rO7O8O8g00Nb!sK,jO2S2xg00ODf0f2Q2ag00P6S2yg00PVS2z!#?K$!s6$Q6f0f2O2Q2zO3dg00Qb!vt%RAf1O3O4S2{i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__p!s4%:!yX'@f!w]%!#@++1O2f2!s7/!s3$@f2!sN$O2!#A}$!s++129!s+$:!#>w$MQ1OO2fMf1f4O4i2;7__arith!ta$;O6i2<1l!tR$<f0O!t2%qfKO2Q1ofLQ1w!#@:'!s3'?Q1wfL!#@S,M!s?/M!#@S-NO2O1S2|!tZ%N!sN$g00R_S2}!sL,O!sL%~fJg00S>S30!~G'!#UN4=Q15O3S31!#V4'Q!v,%Q!#V42!#D{&qQ!sv,!#Tg2Q1q!#UF$5!#S~&Q1qfP!sx%P!#V?2wg00SXS32!sl5Q1wO4S33!tl&4!ss,O!ss%O!ur$O2Q!#C1'33Q33!#3P'33!#5<3zQ1|O4S35!s@4~Q21O4S36!#<T33Q25O4S37!s@46Q1OO4S38!#>1528O4S3!#>K4:Q2:O4S3:!s@4>Q2@O4S3!#=~4CQ2FO4S3<!s@4GQ2IO4S3=!s@4KQ2MO4S3>!s@4OQ2QO4S3?!#7t$3@O3S3AO3S3BO3S3CO3S3DO3S3EO3S3FO3S3GO3S3HO3S3IO3S3JO3Q!#7`$33O2O3Q34e!t+$bQ2bO1Q!#7H%Q2dQ!#77%!#5I9!#5,AmQ2n!#53&wO2S3K!#5'&3LQ!#6K@!t$BpQ!#5z/3M!#5XB3MQ3L!#5X$Q2xQ2{!#4N$!#4B$!#49$!#41$!t{$@f0!}v,qf1!#3q+q!#3q,w!#3q8f0fPf1f4O3!#3V%4!s$$1O2i2=2l0!t6$=!#3_'wfN!#3_$OQ1z!#3F'!s3'?Q1z!~k$!s?'P!s?/P!#3_-QO2O1S3N!#3_$Q!sN&!#M/$wQ1zfRg00T3S3O!#M/&vQ1{!#=N+{Q2`O3!}C,1{!sE3_!yN+1{O2O3!sC/17O3!y[~!y[%zO2S3P!xd+Q!y[`3K!y[2R!y[DRQ3Q!y[Q!wr'w!y[/w!y[-z!y[<S!y[06i2>2l!#;`$>!yS+z!#89$ofRQ1|!y:+!s3'?Q1|fR!yS-S!s?/S!yS/T!yS%S!yS%T!sN%!#:/-U!sG%TfPQ!#:&7!#9t,W!uS%W!#9t8S3UQ1z!#9w?z!#9w3zfV!s{%Vf0O2S3V!#9z-|Q!#9u'35!#9d%W!s`,U!s`%U!uJ$O2Q!{f+33Q35!#9d+5Q3J!{f/35!sE3I!#66+5!{f&3W!{[~!{[%|O2S3X!zd+Y!{[aP!{[2Z!{[DZQ3Y!{[Q!yz'z!{[/z!{[-|!{[<V!{[%S3[!#6;4?2l!xb%?!{f+|fT!{f%UQ1~!{M+!s3'?Q1~!zw$!s?'V!s?/V!{f/W!{E%\!{f%W!sN&!#6;$|Q1~fXQ!#66-20!y/+20!#66$!sE,{!sE3_!ym/20!sE3^!ym+20!ym%!sE/!#6W~!#6W'~O2S3]!y'+^!yzaX!yz2_!yzD_Q3^!yzQ!x6'|!yz/|!yz-~!yz<Y!#6W2@2l!#fx$@!yo+~!#4t$ofXQ21!yV+!s3'?Q21fX!yo-Y!s?/Y!yo/Z!yo%`!yo%Z!sN%!#6W-[!sG%afV!#6WC]!uS%]!#6W:bQ1~!#6W?~!#6W3~f\!s{%\!#6W$c!#6W,21!#6W,6!#6W%d!s`,[!s`%[!uJ$!#6W26!#68+6!#6W$!sE,5!sE3I!#6v/6!sE3H!#6v+6!|/+3d!{|~!{|$21O2S3e!{,+f!{|a]!{|2g!{|DgQ3f!{|P!zC'1~!{|/~!{|,!wp%!{|8\!#6x&h!#6x4A2l4!t9$A!|/'21fZ!|/%[Q23!{n+!s3'?Q23!{@$!s?'\!s?/\!|//]!{f%i!|/%]!sN&tQ17Q21Q23f^!#6x04!#5s+4!#6x5!sE1_!sE/20!sE3^!#7?/4!sE3]!#7?+4!z6'!sG/!#7A~!#7A&23O2S3j!yL+k!zCae!zC2l!zCDlQ3k!zCQ!xW'1!zC-21!zC-3!zC<_!#7A2B2l!#tJ$B!z8+3!#5^$of^Q25!yw+!s3'?Q25f^!z8-_!s?/_!z8/`!z8%m!z8%`!sN%!#7A-a!sG%nf\!#7ACc!uS%c!#7A:oQ23!#7A>23!#7A223fb!s{%b!#7A$p!#7A-5!#7A,7!#7A%q!s`,a!s`%a!uJ$!#7A27!#6[+7!#7A5!sE1I!sE06!sE3H!#7`/7!sE3G!#7`+7!|P-3q!|E~!|E%5O2S3r!{N+s!|Eaj!|E2t!|EDtQ3s!|EQ!zd'3!|E/3!|E-5!|E<b!#7b&u!#7b4C2l6!t9$C!|P+5f`!|P%aQ26!|7+!s3'?Q26!{a$!s?'b!s?/b!|P/c!|/%v!|P%c!sN&!#7b$5Q26fd!#7b0!y3,27!#7b5!sE1!#7b3!sE1^!sE04!sE3]!#8%/7!sE3\!#8%+!zW-!sI/!#8'~!#8''6O2S3w!ym+x!zdar!zd2y!zdDyQ3x!zdQ!xx'5!zd/5!zd-6!zd<e!zd'z!#8-+D2l7!t1$D!z\+6fc!#7-1dO2O1f_!#7'Cf!tS%f!#im926!#7$?6!#7$36fe!sx%e!#im2O!#6},8!#6}%{!s],d!s]%d!$/d%!#6}08!#5x+8!#6}5!sE1!#6}3!sE1H!sE07!sE3G!#7D/8!sE3F!#7D+8!{k03{!#we+!{cp3w!za2|!{XD!#u$9w!#R<MOO2!t?+}!#v+D3|Q3}!{|G!s+$!#tU'!xh$0!{{$f!xm$1!xm'!y-+!#QT+O!|49!#tU+?Q1KfeO2!|D$LO4!#8#2!|C,i2E1s!$:'%E00021112<!s'$!s[$E!#8L+!sLDB!sLHA!sLH@!sLH?!sLH>!sLH=!sLH<!sLH5f<f0f1O7i2F1H!s9$F!s?&>f0f5O!#4e$Ff0O1!s]$!s0-i2G1!sl%G!#5+$!#3p$gQ!$A&$A!#;9&VQ1j!}G+1jQ1eO!$=g,DO!$LD%!sS+lO!$?w-i!s:$!#4m%f=f9O4S3~!$@Q-Uf9!sX0k!sX0>f:O4S40!$?|-Tf>O!$?|'Tf?O!$>S'T!#64&?f0!$>R+=!{F%!t='!sc$s!{7-!$?e1T!$>V'f<!s`1=!t8,U!t8+Q1T!#|d$@fK!$?e2LO!$@}$!$?b3T!$>2$@fJQ1!#a2%!#`U$TQ1UfK!#?w/1V!wE,V!#?w4!sE2!#?w2!sE2!#?w2!sE2]!sE07!sE3\!#7Q-1V!sE3[!#q1+V!#7Q-!sK/!#@@^!$-4\TO2!#7z/!#7>MU!#7>'O7S41!#7>'41!#?vG!x^'0!x^%0!x^+!s?'1O!#7-&U!#6m/!#?u$Lf1O2!#6U%6!~9-1!~9'!s:&@f0f7!~M?!~H5l!~%&!~H+]Q3~!wq+3~Q1dO!~H-F!~H1]Q40O!~H2]!}n,?f;O4S42!~H/\!$I6$!~H/!sX-@f<O4S43!~H/Wf@O!~H+WfA!}6,W!v{+f0!}5,?!}f/\!sc%!u6'MO!$KA'!~T7W!}H+f>!sl1!#3f,\!xA-W!$/X$@fM!~T&2|!~H7WfL!sM%LQ1\!~H/WQ1\fM!~H1]!|8,]!~H6!sE1!~H4!sE1!~H4!sE1!~H4!sE1\!tJ0V!sE3[O!~g/]!sE3Z!~g,]!~g1!sM/!~i~!~i>W!~i]\O2S44!~l-5!~l,5!~lNW!~l-\!~l/W!~l-\!~l6N!~l6@!~l6Bf0f9!~lP40!~M&!~l+aQ4!$@~+42Q1c!|\/H!~l1aQ4!xI$!~l/a!~:,Af=O4!~i/`!#<:$!~i/!sU-Bf>O4!~f/\fBO!~f+\fC!}H7f0!}G,A!}x/`!sc$2~!~Z=\!}Z+f@!s`1!#3x,`!x/-\!$8+'!#>02P!#>0:\!$/h$@fNQ1`!sZ%ofOQ28O!$/t+!s3%?Q28!$/t1!s?-PO2Q!$/e+!s?%!#3W$\Q28fR!#3W/29!x0+29!#Wr5!sE1!#Wr3!sE1!#Wr3!sE1!#3W2!sE2!#3W2!sE2[!sE0]!sE3ZO!#Xw-9!sE3Y!#Xw+9!#3v2!sO/!$I&0!#Y$|8O2S46!#O5&47!#PNZ!t??44!#Q\048Q!$GLF48Q47!#PFT@f!uM'9!{8,!$Ex1\!#YW,!sQ$:!#PL@@fS!{r$!$2c%4!#5//!$Ek'28!$2]+!|<-R!{{/!$2]0!s?-SO2Q!$2N+!s?$2}Q!$2?,3UQ28!#Yh?8!#Yh38fVO2Q!$1U/28!#Yb,9!#Yb$4;!sW,!$1U'28!ty$!{Q+33Q3!{2,39!#Yb5!sE1!#Yb3!sE1!#Yb3!sE1G!sE08!sE3F!|u/39!sE3E!#Z%+!|u2Q4;!#=`Y!|'F!{l@6!{l2<!{gD<!{gJ!t,$9!x/&1O2S4=!x?,2O2S4>Q!{I9Q!$274!sy$=!{:-!$21'2:!zy+!s3'?Q2:!$211!s?-!z;$!$1z'!s?%!#iD$8Q2:!$1z2;!#5V+;!#8P5!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1Z!t'09!sE3Y!zx/2;!sE3X!#8o+;!#8o4!sQ/!#jp~!#jp':O2S4?!zr+@!{iC!{<I@!#jCP!tS$AQ!{<%4>!#7_%!s<$BO!$3[<7!#{@+!sx$!$C-'2:!$3U,!{;,X!zz/!$3U1!s?,YO2Q!$3F,:!#7O%!$37+3bQ2:!#7O?:!#7O3:f\O2Q!$2M0:!#7O,:!#7O%C!sW,!$2M+:!#7O4:!#5d+:!#7O5!sE1!#7O3!sE1!#7O3!sE1!#7O3!sE1F!sE09!sE3E!{t/3:!sE3D!#7n+:!#N]34C!#7pZ@!#7p`?!#7p1D!{ZDD!{ZN4A!xP&1O2S4E!x`,2O2S4FQ!{Z9Q!$3/4!sy$?!{[-!$3%+>O!$3%,>!{B&>!$3%2!s?,!z\$!$2r+>!#7p+:Q2>!$2r2?!#4U+?!#7p5!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1Y!sE0;!sE3X!{A/2?!sE3W!#87+?!#876!sS/!#89~!#89'>O2S4G!{;+H!#89C!{]HH!#89P>O2Q!{Z%4F!#86%>O!$4M>!#832!$Db'2>!$4G,@O!$4G,@!{=&@!$4G2!s?,_O2Q!$48,@!#83%!$4%+3oQ2>!#83?>!#833>fbO2Q!$3?0@!#83,;!#83%I!sW,!$3?+@!#834!#>w+3;!#835!sE1!#833!sE1!#833!sE1!#833!sE1!#833!sE1E!sE0:!sE3D!|7/3;!sE3C!#8R+!#AH5Q4I!|$~!|$%@O2S4J!|$+K!#94`G!#941L!|UDLQ4K!|UQ!{0'>!$,,->!#RT,@!|c9Q!$4a4!t%$!$E?+@!$4[,CO!$4[,C!tA&C!$4[2!s?,!{e$!$4L+C!#9<+@Q2C!$4L2D!#5X+D!#9<5!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1X!sE0?!sE3W!|J/2D!sE3V!#9[+D!#9[8!sU/!#9]~!#9]'CO2S4M!{d+N!|[aJ!|[2O!|[DOQ4N!|[Q!{#'@!|[/@!|[-C!|[;z!#:9/!$GZ+C!$Ew$ofdQ2F!|:+!s3'?Q2Ffd!|S-e!s?/eO!#fC,f!#iS&@ff!sK%!$7O-g!sD$b!$7OCi!u@%i!$7O:C!#;/?C!#;/3Cfh!sx%h!$7O12F!#;5,<!#;5%P!s],g!s]%g!uA$!#;52<!#8d+<!#;55!sE1!#;53!sE1!#;53!sE1!#;53!sE1!#;53!sE1!#;53!sE1D!sE0;!sE3C!~0/3<!sE3B!#;T+<!#Uv74P!}y~!}y%FO2S4Q!}&+R!}yaM!}y2S!}yDSQ4R!}yQ!|M'C!}y/C!}y-F!#E;;h!$y38!t0$!$I:+F!$@|$ofgQ2G!}o+!s3'?Q2G!}D$!s?'h!s?/h!~0/i!~0,i!sK&!#;i$FQ2Gfj!#9_,vQ2H!#7d+H!#;i5!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1W!sE0D!sE3V!|~/2H!sE3U!#<0+H!#<0:!sW/!#<2~!#<2'GO2S4T!|@+U!}7aQ!}72V!}7DVQ4U!}7Q!{T'F!}7/F!}7-G!}7<k!$\s0!t$$!$Ke+G!#:\$ofjQ2I!|n+!s3'?Q2Ifj!}/-k!s?/k!}//l!}/,l!sK%!#<9-m!sD$h!#<9Co!uG%o!#<9:G!#<9?G!#<93Gfn!sx%n!#<92I!#<9,!%9%%4W!s],m!s]%m!uA$!#<92=!#9I+=!#<95!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1C!sE0<!sE3B!~X/3=!sE3A!#<X+=!#Z?94!%#U~!~I%IO2S4!%#U'4!%#U`4T!~I2!%#UC4ZQ4!%#UP!|n+G!~I/G!~I-I!~I<n!%6g:H2l!t6%H!~W+Ifl!~W%mQ2K!~>+!s3'?Q2K!}k$!s?'n!s?/n!~W/o!~W,o!sK&!#<`$IQ2Kfp!#:V,vQ2L!#8:+L!#<`5!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1V!sE0H!sE3U!}M/2L!sE3T!#=#+L!#=#<!sY/!#=%~!#=%'KO2S4[!|g+\!}^a!%'914]!}^D]Q4\!}^Q!{u'I!}^/I!}^-K!}^<q!$rv2I2l!$0U$I!}V+K!#;R$ofpQ2M!}=+!s3'?Q2Mfp!}V-q!s?/q!}V/r!}V,r!sK%!#=/-s!sD$n!#=/Cu!uM%u!#=/:K!#=/?K!#=/3Kft!sx%t!#=/2M!#=/,>!#=/%^!s],s!s]%s!uA$!#=/2>!zv+3>!#=/5!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1B!sE0=!sE3A!#3#-3>!sE3@!#=N+>!#^2;4^!~p~!~p%MO2S4_!}y+`!~pa[!~p2a!~pDaQ4`!~pQ!}7'K!~p/!%Z+,!zp%!~p8t!#=P:J3l1!%M:$J!~y+Mfr!~y%sQ2O!~`+!s3'?Q2O!~5$!s?'t!s?/t!~y/u!~y,u!sK&!#=Q$MQ2Ofv!#;G,vQ2P!#8b+P!#=Q5!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1U!sE0L!sE3T!}o/2P!sE3S!#=p+P!#=p>!s[/!#=r~!#=r'OO2S4b!}1+c!~$a_!~$2d!~$DdQ4c!~$Q!|>'M!~$/M!~$-O!~$<w!#=r2K3l1!%Q_$K!}x+O!#<>$ofvQ2Q!}_+!s3'?Q2Qfv!}x-w!s?/w!}x/x!}x,x!sK%!#=s-y!sD$t!#=sC{!uN%{!#=s:O!#=s?O!#=s3Ofz!sx%z!#=s2Q!#=s,?!#=s%e!s],y!s]%y!uA$!#=s2!$+-+3?!#=s5!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1A!sE0>!sE3@!#3I-3?!sE21c!#>:+?!#`<=4e!#3:~!s2$QO2S4f!~C+g!#3:`b!#3:1h!#3:ChQ4g!#3:P!}X'O!#3:-O!#3:,Q!#3:;z!#><:L3l1!|J%L!#3B'Qfx!#=?+QQ1`fy!x`,1vQ2R!#8/+R!#=?5!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1T!sE0P!sE3S!};/2R!sE2!};-2R!#=^@!s]0!$]H|4f!|M2i!}DD!$]=9!%-eN`!%-e+4j!$]EEiQ4j!%-eWQ!%-e2!$eL%!|}'!}x+!s?%!}x5!$]?+?Q1\fzO2!~0$[!$]?1!}y$!%'0CK!sLHJ!sLHI!sLHH!sLHD!sLH!%0f~!%0f~!%0f~!%0f@B!$qL5Df0f;!$qLP3Q1cO3g00TMQ1nf0n010!s#%i2M3Hin!sY$M!tc%1!sC'21100!s3%!sF01!sF11!sFk!$oQ$Mf1f0O2!v;$!sN%12!s/&!u}-!&[m$2i2N1x!sQ112N!sQ11!sw7!sL%i2O2H!us%O!tKNNo").
Qed.

Lemma W_client_cover : forall Σ sp x, aclient (live Σ) (frames Σ) sp x -> ~ outside (W_client Σ sp) x.
Proof.
  intros Σ sp x H Ho. unfold W_client in Ho.
  apply outside_app_inv in Ho as [H1 Ho]. apply outside_app_inv in Ho as [H2 Ho]. apply outside_app_inv in Ho as [H3 Ho].
  apply outside_app_inv in Ho as [H4 H5].
  destruct H as [H|[H|[H|[H|H]]]].
  - cbn in H1. exact (proj1 H1 H).
  - exact (client_static_cover x H H2).
  - destruct H as (p & n & Hin & Hx). exact (outside_map_in live_iv _ (p, n) x Hin ltac:(cbn; lia) H3).
  - destruct H as (f & k & Hin & Hx). exact (outside_map_in frame_iv _ (f, k) x Hin ltac:(cbn; lia) H4).
  - destruct H as (f & k & Hin & Hx). exact (outside_map_in fshad_iv _ (f, k) x Hin ltac:(cbn; lia) H5).
Qed.

Lemma munch_client : forall Σ sp (m m' : mem),
  (forall a : word, ~ aclient (live Σ) (frames Σ) sp (bv_unsigned a) -> m' a = m a) -> munch (W_client Σ sp) m m'.
Proof. intros Σ sp m m' H x Hx. apply H. intros Hc. exact (W_client_cover Σ sp _ Hc Hx). Qed.

Lemma dsj_map : forall {X} (f : X -> ivl) l a n, Forall (fun e => a + n <= fst (f e) \/ snd (f e) <= a) l -> disjoint_from (map f l) a n.
Proof.
  intros X f l a n H. induction l as [|e l IH]; [exact I|]. apply Forall_cons_iff in H as [H1 H2]. cbn [map disjoint_from].
  cbv beta in H1. revert H1. destruct (f e) as [lo hi]. cbn. intros H1. split; [exact H1 | exact (IH H2)].
Qed.

Lemma avoid_client_intro : forall Σ sp a n, a + n <= sp -> disjoint_from CS_W a n ->
  Forall (fun pn => a + n <= fst pn \/ fst pn + snd pn <= a) (live Σ) ->
  Forall (fun fk => a + n <= fst fk \/ fst fk + fs_size (snd fk) - 8 <= a) (frames Σ) ->
  Forall (fun fk => a + n <= shad (fst fk) \/ shad (fst fk + fs_size (snd fk)) <= a) (frames Σ) ->
  disjoint_from (W_client Σ sp) a n.
Proof.
  intros Σ sp a n H1 H2 H3 H4 H5. unfold W_client.
  apply dsj_app; [cbn; split; [left; exact H1 | exact I]|]. apply dsj_app; [exact H2|].
  apply dsj_app; [apply dsj_map; exact H3|]. apply dsj_app; apply dsj_map; assumption.
Qed.

Lemma dsj_CS_out : forall a n, a + n <= 0x10000 \/ SEGTOP_A <= a -> disjoint_from CS_W a n.
Proof. intros a n H. unfold SEGTOP_A in H. cbn. repeat split; lia. Qed.

Section Geo.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).

Lemma geo_wf : rt_wf Σ.
Proof. exact (ART_wf Σ m HA). Qed.
Lemma geo_layout : layout_ok L.
Proof. exact (proj1 geo_wf). Qed.

Lemma geo_grant : forall b n, In (b, n) (startup_grants L) -> grant_ok L b n.
Proof.
  intros b n Hin. pose proof geo_layout as HL. unfold layout_ok in HL.
  destruct HL as (_ & _ & _ & _ & G1 & _ & _ & G2 & G3 & G4 & G5 & G6 & G7 & G8 & _).
  unfold startup_grants in Hin. destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; injection E as <- <-; assumption.
Qed.

Lemma geo_apart : forall i j g1 g2, (i < j)%nat -> nth_error (startup_grants L) i = Some g1 -> nth_error (startup_grants L) j = Some g2 ->
  apart (fst g1) (snd g1) (fst g2) (snd g2).
Proof. pose proof geo_layout as HL. unfold layout_ok in HL. repeat match type of HL with _ /\ ?R => destruct HL as [_ HL] end. exact HL. Qed.

Lemma geo_prb : l_PRB L <= SB /\ SB + 2 ^ 37 + 4096 <= l_PRB L + 0x2000011000 /\ SB mod 2 ^ 16 = 0.
Proof.
  pose proof geo_layout as HL. unfold layout_ok in HL. destruct HL as (_ & _ & _ & _ & _ & Hsb & Hsb2 & _). lia.
Qed.

Lemma geo_live : forall p n, In (p, n) (live Σ) ->
  (exists c i, 1 <= c <= 31 /\ nth_error (r_st (pr Σ c)) i = Some (CkAlloc n)
     /\ p = p_ubeg SB c i n /\ p_abeg SB c i + 16 <= p /\ p + n <= p_abeg SB c i + ClassSize c
     /\ rb SB c <= p_abeg SB c i /\ p_abeg SB c i + ClassSize c <= rb SB c + kUserCap /\ 0 <= n)
  \/ (exists s, In s (sec Σ) /\ s_quar s = false /\ s_n s = n /\ p = s_ubeg s /\ s_mb s + 6144 + n <= s_mb s + smsz n /\ 0 <= n).
Proof.
  intros p n Hin. pose proof geo_wf as (_ & HR & HV & HS & _). destruct HV as (_ & _ & HVin & _).
  destruct (HVin p n Hin) as [(c & i & Hc & Hn & ->)|(s & Hs & Hq & <- & ->)].
  - left. exists c, i. split; [exact Hc|]. split; [exact Hn|]. split; [reflexivity|].
    destruct HR as (HR & _). pose proof (HR c Hc) as (W1 & _ & W3 & _ & _ & _ & _ & _ & _ & W10 & _).
    pose proof (nth_error_In _ _ Hn) as Hi. pose proof (proj1 (Forall_forall _ _) W10 _ Hi) as (Hn0 & Hfit & _). cbv beta iota in Hn0, Hfit.
    pose proof (proj1 (nth_error_Some (r_st (pr Σ c)) i) ltac:(rewrite Hn; discriminate)) as Hlt.
    pose proof (ClassSize_pos c Hc) as Hcs. unfold p_ubeg, p_abeg, rb, kUserCap in *.
    assert (Hm : Z.of_nat i * ClassSize c + ClassSize c <= ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).
    { replace (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) with (Z.of_nat (length (r_st (pr Σ c))) * ClassSize c) by ring.
      replace (Z.of_nat i * ClassSize c + ClassSize c) with ((Z.of_nat i + 1) * ClassSize c) by ring.
      apply Z.mul_le_mono_nonneg_r; lia. }
    assert (Hx : 0 <= Z.of_nat i * ClassSize c) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Hrz : 16 <= rz_size n) by (unfold rz_size; pose proof (Z.pow_pos_nonneg 2 (rz_log n) ltac:(lia) ltac:(unfold rz_log; repeat destruct (_ <=? _); lia)); lia).
    repeat split; lia.
  - right. exists s. destruct HS as (_ & _ & _ & HSF & _). pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (Hsn & _).
    pose proof (smsz_room (s_n s) ltac:(lia)) as Hroom. unfold s_ubeg. repeat split; try assumption; try reflexivity; lia.
Qed.

End Geo.

Section Sep.
Variables (Σ : rtsA) (m : mem) (sp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hsp : rtA_sp0 Σ - STACK_WIN <= sp.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation W := (W_client Σ sp).

Lemma sep_frame : forall f k, In (f, k) (frames Σ) -> l_FSB L + 0x9000 <= f /\ f + fs_size k <= l_FSB L + 0xb09000 /\ 0 < fs_size k.
Proof.
  intros f k Hin. destruct (rta_frame_in Σ m f k HA Hin) as (Hk & H1 & H2). split; [exact H1|]. split; [exact H2|].
  unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma sep_fshad : forall f k, In (f, k) (frames Σ) -> SHB <= shad f /\ shad (f + fs_size k) <= K_HIGH_SHADOW_hi.
Proof.
  intros f k Hin. destruct (sep_frame f k Hin) as (X1 & X2 & X3).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  pose proof (rta_sp0_range Σ m HA) as (R1 & R2).
  unfold shad, SHB, K_HIGH_SHADOW_hi, l_ACEIL, rtA_sp0, USTACK_TOP, STACK_WIN in *. split; lia.
Qed.

Lemma sep_fshad_app : forall a n, (a + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= a) ->
  Forall (fun fk => a + n <= shad (fst fk) \/ shad (fst fk + fs_size (snd fk)) <= a) (frames Σ).
Proof.
  intros a n H. apply Forall_forall. intros [f k] Hin. cbn [fst snd]. destruct (sep_fshad f k Hin) as [X Y].
  unfold K_LOW_SHADOW_lo, SHB in *. lia.
Qed.

Lemma sep_stack : forall a n, a + n <= l_ACEIL L -> a + n <= sp.
Proof. intros a n H. unfold l_ACEIL, rtA_sp0 in *. lia. Qed.

Lemma ac_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from CS_W a n -> disjoint_from W a n.
Proof.
  intros a n H1 H2 H3.
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & _ & _ & _ & G5).
  pose proof (rta_sp0_range Σ m HA) as (R1 & R2).
  apply avoid_client_intro.
  - apply sep_stack. unfold l_ACEIL, rtA_sp0 in *. lia.
  - exact H3.
  - apply Forall_forall. intros [p n'] Hin'. cbn [fst snd]. pose proof (rta_live_range Σ m p n' HA Hin') as (L1 & L2 & L3). lia.
  - apply Forall_forall. intros [f k] Hin'. cbn [fst snd]. destruct (sep_frame f k Hin') as (X & Y & _). lia.
  - apply sep_fshad_app. left. unfold SEGTOP_A, K_LOW_SHADOW_lo in *. lia.
Qed.

Lemma ac_grant : forall b gn a n, In (b, gn) (startup_grants L) -> apart b gn (l_PRB L) 0x2000011000 -> apart b gn (l_FSB L) 0xb09000 ->
  b <= a -> a + n <= b + gn -> disjoint_from W a n.
Proof.
  intros b gn a n Hin HP HF H1 H2. pose proof (geo_grant Σ m HA b gn Hin) as (G1 & G2 & G3 & G4 & G5).
  pose proof (geo_prb Σ m HA) as (P1 & P2 & P3).
  apply avoid_client_intro; [apply sep_stack; lia | apply dsj_CS_out; unfold SEGTOP_A in *; lia | | | apply sep_fshad_app; lia].
  - apply Forall_forall. intros [p n'] Hin'. cbn [fst snd].
    destruct (geo_live Σ m HA p n' Hin') as [(c & i & Hc & _ & _ & X1 & X2 & X3 & X4 & X5)|(s & Hs & _ & Hn' & -> & X1 & X5)].
    + unfold rb, apart, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
    + pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
      pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & _ & _ & HG). pose proof (proj1 (Forall_forall _ _) HG (b, gn) Hin) as Ha.
      cbn [fst snd] in Ha. unfold apart, s_ubeg in *. rewrite <- Hn' in X1. lia.
  - apply Forall_forall. intros [f k] Hin'. cbn [fst snd]. destruct (sep_frame f k Hin') as (X & Y & _). unfold apart in HF. lia.
Qed.

Lemma ac_shad : forall lo hi a n, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= lo -> hi <= 2 ^ 47 -> shad lo <= a -> a + n <= shad hi ->
  (forall f k, In (f, k) (frames Σ) -> hi <= f \/ f + fs_size k <= lo) -> disjoint_from W a n.
Proof.
  intros lo hi a n M1 M2 H0 H47 H1 H2 H7.
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  pose proof (rta_sp0_win Σ m HA) as W0.
  apply avoid_client_intro.
  - unfold shad, SHB, rtA_sp0, STACK_WIN in *. lia.
  - apply dsj_CS_out. right. unfold shad, SHB, SEGTOP_A in *. lia.
  - apply Forall_forall. intros [p n'] Hin'. cbn [fst snd]. pose proof (rta_live_shreg Σ m p n' HA Hin') as Hs.
    unfold shad, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
  - apply Forall_forall. intros [f k] Hin'. cbn [fst snd]. destruct (sep_frame f k Hin') as (X1 & X2 & X3).
    unfold shad, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in *. lia.
  - apply Forall_forall. intros [f k] Hin'. cbn [fst snd]. destruct (H7 f k Hin') as [Y|Y]; [left | right]; unfold shad in *; lia.
Qed.

Lemma ac_prb : forall a n, l_PRB L <= a -> a + n <= l_PRB L + 0x2000011000 ->
  (forall c i n', 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n') ->
     a + n <= p_ubeg SB c i n' \/ p_ubeg SB c i n' + n' <= a) -> disjoint_from W a n.
Proof.
  intros a n H1 H2 HL. pose proof (geo_grant Σ m HA (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  apply avoid_client_intro; [apply sep_stack; lia | apply dsj_CS_out; unfold SEGTOP_A in *; lia | | | apply sep_fshad_app; lia].
  - apply Forall_forall. intros [p n'] Hin'. cbn [fst snd].
    destruct (geo_live Σ m HA p n' Hin') as [(c & i & Hc & Hn' & -> & _)|(s & Hs & _ & Hn' & -> & X1 & X5)]; [exact (HL c i n' Hc Hn')|].
    pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
    pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & Ha & _). unfold apart, s_ubeg in *. rewrite <- Hn' in X1. lia.
  - apply Forall_forall. intros [f k] Hin'. cbn [fst snd]. destruct (sep_frame f k Hin') as (X & Y & _).
    pose proof (geo_apart Σ m HA 0 5 _ _ ltac:(lia) eq_refl eq_refl) as Ha. cbn [fst snd] in Ha. unfold apart in Ha. lia.
Qed.

Lemma ac_secmap : forall k0 s0 a n, nth_error (sec Σ) k0 = Some s0 -> s_mb s0 <= a -> a + n <= s_mb s0 + smsz (s_n s0) ->
  (s_quar s0 = false -> a + n <= s_ubeg s0 \/ s_ubeg s0 + s_n s0 <= a) -> disjoint_from W a n.
Proof.
  intros k0 s0 a n Hk0 H1 H2 HU. pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & HSP & _).
  pose proof (proj1 (Forall_forall _ _) HSF s0 (nth_error_In _ _ Hk0)) as (_ & (G1 & G2 & G3 & G4 & G5) & Hp & Hf & _).
  apply avoid_client_intro; [apply sep_stack; lia | apply dsj_CS_out; unfold SEGTOP_A in *; lia | | | apply sep_fshad_app; lia].
  - apply Forall_forall. intros [p n'] Hin'. cbn [fst snd].
    destruct (geo_live Σ m HA p n' Hin') as [(c & i & Hc & _ & _ & X1 & X2 & X3 & X4 & X5)|(s & Hs & Hq & Hn' & -> & X1 & X5)].
    + pose proof (geo_prb Σ m HA) as (P1 & P2 & P3). unfold rb, apart, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
    + destruct (In_nth_error _ _ Hs) as (k & Hk). destruct (Nat.eq_dec k k0) as [->|Hne].
      * rewrite Hk0 in Hk. injection Hk as <-. rewrite <- Hn'. exact (HU Hq).
      * pose proof (HSP k k0 s s0 Hk Hk0 Hne) as Ha. unfold apart, s_ubeg in *. rewrite <- Hn' in X1. lia.
  - apply Forall_forall. intros [f k] Hin'. cbn [fst snd]. destruct (sep_frame f k Hin') as (X & Y & _). unfold apart in Hf. lia.
Qed.

Lemma ac_fsb : forall a n, l_FSB L <= a -> a + n <= l_FSB L + 0xb09000 ->
  (forall f k, In (f, k) (frames Σ) -> a + n <= f \/ f + fs_size k - 8 <= a) -> disjoint_from W a n.
Proof.
  intros a n H1 H2 H3.
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  apply avoid_client_intro.
  - apply sep_stack. lia.
  - apply dsj_CS_out. right. lia.
  - apply Forall_forall. intros [p n'] Hin'. cbn [fst snd].
    destruct (geo_live Σ m HA p n' Hin') as [(c & i & Hc & _ & _ & X1 & X2 & X3 & X4 & X5)|(s & Hs & _ & Hn' & -> & X1 & X5)].
    + pose proof (geo_prb Σ m HA) as (P1 & P2 & P3).
      pose proof (geo_apart Σ m HA 0 5 (l_PRB L, 0x2000011000) (l_FSB L, 0xb09000) ltac:(lia) eq_refl eq_refl) as Ha. cbn [fst snd] in Ha.
      unfold rb, apart, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
    + pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
      pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & _ & Ha & _). unfold apart, s_ubeg in *. rewrite <- Hn' in X1. lia.
  - apply Forall_forall. intros [f k] Hin'. cbn [fst snd]. exact (H3 f k Hin').
  - apply sep_fshad_app. destruct G4 as [G4|G4]; [left | right]; lia.
Qed.

End Sep.

Section Comp.
Variables (Σ : rtsA) (m : mem) (W : list ivl).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).

Hypothesis R_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from CS_W a n -> disjoint_from W a n.
Hypothesis R_grant : forall b gn a n, In (b, gn) (startup_grants L) -> apart b gn (l_PRB L) 0x2000011000 -> apart b gn (l_FSB L) 0xb09000 ->
  b <= a -> a + n <= b + gn -> disjoint_from W a n.
Hypothesis R_shad : forall lo hi a n, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= lo -> hi <= 2 ^ 47 -> shad lo <= a -> a + n <= shad hi ->
  (forall f k, In (f, k) (frames Σ) -> hi <= f \/ f + fs_size k <= lo) ->
  (hi <= l_FSB L \/ l_FSB L + 0xb09000 <= lo) -> disjoint_from W a n.
Hypothesis R_prb : forall a n, l_PRB L <= a -> a + n <= l_PRB L + 0x2000011000 ->
  (forall c i n', 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n') ->
     a + n <= p_ubeg SB c i n' \/ p_ubeg SB c i n' + n' <= a) -> disjoint_from W a n.
Hypothesis R_secmap : forall k0 s0 a n, nth_error (sec Σ) k0 = Some s0 -> s_mb s0 <= a -> a + n <= s_mb s0 + smsz (s_n s0) ->
  (s_quar s0 = false -> a + n <= s_ubeg s0 \/ s_ubeg s0 + s_n s0 <= a) -> disjoint_from W a n.

Lemma slot_geo : forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st ->
  rb SB c <= p_abeg SB c i /\ p_abeg SB c i + ClassSize c <= rb SB c + r_muser (pr Σ c) /\ r_muser (pr Σ c) <= kUserCap
  /\ 32 <= ClassSize c /\ ClassSize c mod 32 = 0.
Proof.
  intros c i st Hc Hn. pose proof (geo_wf Σ m HA) as (_ & HR & _). destruct HR as (HR & _).
  pose proof (HR c Hc) as (W1 & _ & W3 & _). pose proof (ClassSize_range c Hc) as (Hcs & Hm).
  pose proof (proj1 (nth_error_Some (r_st (pr Σ c)) i) ltac:(rewrite Hn; discriminate)) as Hlt.
  unfold p_abeg, rb in *.
  assert (Hx : Z.of_nat i * ClassSize c + ClassSize c <= ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).
  { replace (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) with (Z.of_nat (length (r_st (pr Σ c))) * ClassSize c) by ring.
    replace (Z.of_nat i * ClassSize c + ClassSize c) with ((Z.of_nat i + 1) * ClassSize c) by ring.
    apply Z.mul_le_mono_nonneg_r; lia. }
  assert (0 <= Z.of_nat i * ClassSize c) by (apply Z.mul_nonneg_nonneg; lia). repeat split; lia.
Qed.

Lemma slot_apart : forall c i c' i' st st', 1 <= c <= 31 -> 1 <= c' <= 31 -> nth_error (r_st (pr Σ c)) i = Some st ->
  nth_error (r_st (pr Σ c')) i' = Some st' -> (c <> c' \/ i <> i') ->
  p_abeg SB c i + ClassSize c <= p_abeg SB c' i' \/ p_abeg SB c' i' + ClassSize c' <= p_abeg SB c i.
Proof.
  intros c i c' i' st st' Hc Hc' Hn Hn' Hne.
  pose proof (slot_geo c i st Hc Hn) as (A1 & A2 & A3 & _). pose proof (slot_geo c' i' st' Hc' Hn') as (B1 & B2 & B3 & _).
  destruct (Z.eq_dec c c') as [<-|Hcc].
  - destruct Hne as [Hne|Hne]; [lia|]. unfold p_abeg. pose proof (ClassSize_range c Hc) as (Hcs & _).
    destruct (Nat.lt_ge_cases i i') as [Hl|Hl].
    + left. assert (Z.of_nat i * ClassSize c + ClassSize c <= Z.of_nat i' * ClassSize c).
      { replace (Z.of_nat i * ClassSize c + ClassSize c) with ((Z.of_nat i + 1) * ClassSize c) by ring. apply Z.mul_le_mono_nonneg_r; lia. }
      lia.
    + right. assert (Z.of_nat i' * ClassSize c + ClassSize c <= Z.of_nat i * ClassSize c).
      { replace (Z.of_nat i' * ClassSize c + ClassSize c) with ((Z.of_nat i' + 1) * ClassSize c) by ring. apply Z.mul_le_mono_nonneg_r; lia. }
      lia.
  - unfold rb, kUserCap in *. lia.
Qed.

Lemma live_in_slot : forall c i n', 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n') ->
  p_abeg SB c i + rz_size n' = p_ubeg SB c i n' /\ 16 <= rz_size n' /\ rz_size n' + n' <= ClassSize c /\ 0 <= n'.
Proof.
  intros c i n' Hc Hn. pose proof (geo_wf Σ m HA) as (_ & HR & _). destruct HR as (HR & _).
  pose proof (HR c Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10 & _).
  pose proof (proj1 (Forall_forall _ _) W10 _ (nth_error_In _ _ Hn)) as (Hn0 & Hfit & _). cbv beta iota in Hn0, Hfit.
  split; [reflexivity|]. split; [|lia].
  unfold rz_size. pose proof (Z.pow_pos_nonneg 2 (rz_log n') ltac:(lia) ltac:(unfold rz_log; repeat destruct (_ <=? _); lia)). lia.
Qed.

Lemma ac_slot : forall c i st a n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> p_abeg SB c i <= a ->
  a + n <= p_abeg SB c i + ClassSize c ->
  (forall n', st = CkAlloc n' -> a + n <= p_ubeg SB c i n') -> disjoint_from W a n.
Proof.
  intros c i st a n Hc Hn H1 H2 HU. pose proof (slot_geo c i st Hc Hn) as (S1 & S2 & S3 & _).
  pose proof (geo_prb Σ m HA) as (P1 & P2 & P3).
  apply R_prb; [unfold rb in *; lia | unfold rb, kUserCap in *; assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia; lia|].
  intros c' i' n' Hc' Hn'. destruct (Z.eq_dec c c') as [<-|Hne]; [destruct (Nat.eq_dec i i') as [<-|Hne]|].
  - rewrite Hn in Hn'. injection Hn' as ->. left. exact (HU n' eq_refl).
  - destruct (slot_apart c i c i' st (CkAlloc n') Hc Hc' Hn Hn' (or_intror Hne)) as [X|X];
      pose proof (live_in_slot c i' n' Hc' Hn') as (Y1 & Y2 & Y3 & _); lia.
  - destruct (slot_apart c i c' i' st (CkAlloc n') Hc Hc' Hn Hn' (or_introl Hne)) as [X|X];
      pose proof (live_in_slot c' i' n' Hc' Hn') as (Y1 & Y2 & Y3 & _); lia.
Qed.

Fixpoint dsjb (V : list ivl) (a n : Z) : bool :=
  match V with [] => true | (lo, hi) :: V' => ((a + n <=? lo) || (hi <=? a)) && dsjb V' a n end.
Lemma dsjb_sound : forall V a n, dsjb V a n = true -> disjoint_from V a n.
Proof.
  induction V as [|[lo hi] V IH]; intros a n H; [exact I|]. cbn [dsjb] in H. apply andb_prop in H as [H1 H2].
  split; [|exact (IH _ _ H2)]. apply orb_prop in H1 as [X|X]; [left; apply Z.leb_le; exact X | right; apply Z.leb_le; exact X].
Qed.
Definition img_ok (r : Z * Z) : bool := ((0x10000 <=? fst r) && (fst r + snd r <=? SEGTOP_A) && dsjb CS_W (fst r) (snd r))%bool.
Lemma ac_lits : forall l, forallb img_ok l = true -> dsjl W l.
Proof.
  intros l H. apply Forall_forall. intros [a n] Hin. pose proof (proj1 (forallb_forall _ _) H _ Hin) as X. unfold img_ok in X.
  cbn [fst snd] in *. apply andb_prop in X as [X X3]. apply andb_prop in X as [X1 X2]. apply Z.leb_le in X1, X2.
  exact (R_img a n X1 X2 (dsjb_sound _ _ _ X3)).
Qed.

Lemma ac_T : forall a n, l_T L <= a -> a + n <= l_T L + 4096 -> disjoint_from W a n.
Proof.
  intros a n H1 H2. apply (R_grant (l_T L) 4096); [unfold startup_grants; right; right; left; reflexivity | | | exact H1 | exact H2].
  - pose proof (geo_apart Σ m HA 0 2 _ _ ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
  - pose proof (geo_apart Σ m HA 2 5 _ _ ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. exact X.
Qed.
Lemma ac_TCX : forall a n, l_TCX L <= a -> a + n <= l_TCX L + 0x10000 -> disjoint_from W a n.
Proof.
  intros a n H1 H2. apply (R_grant (l_TCX L) 0x10000); [unfold startup_grants; right; right; right; left; reflexivity | | | exact H1 | exact H2].
  - pose proof (geo_apart Σ m HA 0 3 (l_PRB L, 0x2000011000) (l_TCX L, 0x10000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
  - pose proof (geo_apart Σ m HA 3 5 (l_TCX L, 0x10000) (l_FSB L, 0xb09000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
Qed.
Lemma ac_DTV : forall a n, l_DTV L <= a -> a + n <= l_DTV L + 4096 -> disjoint_from W a n.
Proof.
  intros a n H1 H2. apply (R_grant (l_DTV L) 4096); [unfold startup_grants; right; right; right; right; left; reflexivity | | | exact H1 | exact H2].
  - pose proof (geo_apart Σ m HA 0 4 _ _ ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
  - pose proof (geo_apart Σ m HA 4 5 _ _ ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. exact X.
Qed.
Lemma ac_PAB : forall a n, l_PAB L <= a -> a + n <= l_PAB L + 0x800000 -> disjoint_from W a n.
Proof.
  intros a n H1 H2. apply (R_grant (l_PAB L) 0x800000); [unfold startup_grants; right; left; reflexivity | | | exact H1 | exact H2].
  - pose proof (geo_apart Σ m HA 0 1 (l_PRB L, 0x2000011000) (l_PAB L, 0x800000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
  - pose proof (geo_apart Σ m HA 1 5 (l_PAB L, 0x800000) (l_FSB L, 0xb09000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
Qed.
Lemma ac_DNB : forall a n, l_DNB L <= a -> a + n <= l_DNB L + 0x100000 -> disjoint_from W a n.
Proof.
  intros a n H1 H2. apply (R_grant (l_DNB L) 0x100000); [unfold startup_grants; right; right; right; right; right; right; left; reflexivity | | | exact H1 | exact H2].
  - pose proof (geo_apart Σ m HA 0 6 (l_PRB L, 0x2000011000) (l_DNB L, 0x100000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
  - pose proof (geo_apart Σ m HA 5 6 (l_FSB L, 0xb09000) (l_DNB L, 0x100000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
Qed.
Lemma ac_SSB : forall a n, l_SSB L <= a -> a + n <= l_SSB L + 0x800000 -> disjoint_from W a n.
Proof.
  intros a n H1 H2. apply (R_grant (l_SSB L) 0x800000); [unfold startup_grants; right; right; right; right; right; right; right; left; reflexivity | | | exact H1 | exact H2].
  - pose proof (geo_apart Σ m HA 0 7 (l_PRB L, 0x2000011000) (l_SSB L, 0x800000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
  - pose proof (geo_apart Σ m HA 5 7 (l_FSB L, 0xb09000) (l_SSB L, 0x800000) ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in *. lia.
Qed.

Lemma av_consts : consts_avoid W L.
Proof.
  unfold consts_avoid, consts_rngs. unfold_consts.
  repeat (apply Forall_cons; [cbn [fst snd];
    first [ apply R_img; [lia | unfold SEGTOP_A; lia | apply dsjb_sound; vm_compute; reflexivity] | apply ac_T; lia | apply ac_TCX; lia ] |]).
  apply Forall_nil.
Qed.

Lemma av_reg : forall c, 1 <= c <= 31 -> reg_avoid W SB c (pr Σ c) /\ pclass_avoid W (l_T L) c.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_sep ()) [] "#/fIp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g001iS11g00;;S12g00<gS13g00>OS14O1f0O2S15Q12f0Q!s?$=jS16Q!s%,4O1O1S17O1S18O1S19O1S1:O2S1;O2S1<g00Tjp,2Σp,1mp,2HAO3Q11Q!t>$V=g00WPS1=!sI$!ss%>g00XaQ!s:0?O2S1@!s^+Z3S1AQ1AQ1?g00ZPS1B!tn&ES1C!te+DQ13!tu$C!s+'!sB,EO1S1FO1S1GO1S1HO1S1IO2S1JO2!s]$C!s%@!se$KO1S1LO1S1M!s{%NO1!s$'S1OO1S1PO2!tv$>!szF!s%%6!s2:!s%2!t+$Q!t8%RO1S1S!s2%T!s,%U!tX,!s$=S1VO2S1WO2S1Xg00<MS1YQ!y0$ZmS1ZQ1?Q1BQ!vf&!u_$[O2S1\O2S1]g00RAS1^O3S1_O2S1`O2!wh$@Q1`Q!yn$[MS1ap,1WQ1?f3g00\dS1b!xF$f3O2S1cO4g00^4S1dp,1Wg00_N!xh1ef3O3O!z?$!s~&Q1XQ1_!s/$!t&+7Q!s}'7O2O4Q!su%Q1ef7!sd'XQ1_g00`_!zL3g00b1!t@&!u,%cD!tR1f!s=%d[S1g!sO0f0!s50gE!s50hY!s50in!s50kA!s50lXg00n2S1h!s=&g00oC!tV1ig010V!s:1jg011i!s:1kO4!s{%;WS1lQ1Ag013>Q!t%+O1Q1DO2Q1\!wx&!sJ&4S!sJ13!~H-9!yM+2!y&-!ze/!|g&mO1S1nO1S1oO1O2!t0$g015j!t&/g017?!s4'2!s$3S1pO2S1q!xR1<!xR+<O2S1r!xU0<!xU'fQ!s^&!wp,p!sn1@!sn+@!yB2@!sk'!sb30Q1<g018US1sf1!sf+1O2S1tO2pB1000i201cpB1120S1u!s^%g00<3S1vQ1lf0!vP$4!v`%lQ1:f0!v=%Yg019iQ1tg01;>O3!su%!sp%!tM+!#5R&1<PS1wg01=0S1x!t1$1=PS1y!ta-zO2!w%$>`f!ww&1g01@9S1{!sW%@NS1|!s~$zg01@kS1}Q1tO1O3O2g01B=S1~!sE$!tN%1Q12Q1^f0O2S20!uB&wQ1xg01B^S21g01D2S22!v8+2O2O1S23O2!xr'Yg01EDS24Q2!xn%EfS25Q21Q23g01FDS26f0O1O!s4$dS27Q!s~$GFO2S28O3O2i211ipB0121Q1zO3O2!wA'!vJ-Yg00P6S29g01HZ!|Z+1IoO3S2:!uI$Yg00DkS2;Q10O1Q!vZ'0O2g00?TS2<!s?$!wP$120!t2%!x?'1JOS2=!v3'!x@%f!w'$2f1Q1:!ue&Q!u`&Q!u['f1O3Q28O3g009dS2>!tY$wf2O1Q!wS&!tV&3O2Q1}Q1c!wW$!x},!u_'1!ue&!uD'Q2;!t9&!wG,0O2O1Q2<!s?$!u?1!|t+2?!|#1D!sd+D!|#2D!|#$1Q1uQ2?f1fGfFO2Q1sfG!sY+G!~I&!yD+g01JnS2!||,HO2S2AO1S2B!vL$Q2Bg01LCS2C!sb+Y!uH$Z!sA%MYS2DO2Q1^!#>q+1NlS2Eg01OIS2FfHO1!zH%!w&$2Q!t-%G!z5%S2HQ!t:%1Q1lQ2BQ1AQ2HQ!s^%!t~6PcS2I!sj&J!tr&Jg01R6S2K!tr5JQ!tm2Q2E!y$$EO1S2L!tg&10Q1}!s{&M!tg%Q!t+%1Q!}F$Q2M!s4&!}&1!|x0!uV&!vj'IO2S2NO1S2O!|q-!z23OQ!|b'!z7$O2!|K&2M!u$&~!sM$1Q21p-0f0g01SJS2P!sB$5!v8'Ag01SfS2Qf0!#DA%2RQ2FfJ!#3a$YQ10fJg01U>g01VV!t?$1S2S!}W%S2TQ2TQ2Pi222sti231nn0112200040010123!s'$00!tm$2Q2GO3!vl$H!#9`&:O2S2UO!#8w3!vV&!{$+IQ2N!zw0I!#7x&!xS&Q!zN-J!#4R$V!xW&VQ!zF7!sU,KO2S2WO1S2X!xf72FfK!zK3!sT$Y!zK'ZQ2X!zK,X!zK$Z!s^&!zK3Q2I!se&[!tm&[Q!zA7[!tY8!z92!sn$\!z9'[!z90\!z9TLO2S2]O1S2^!v_%_!z<:^!z<;\!z<9Q!z72!y|%M!y|-MQ!yl,`Q2`Q2P!yaCY!ya&ZQ!yV>!x\-!uP%a!xP:LO1Q2_O2S2bQ2a!x;,a!x;$b!sI&!x;8!s~$c!x;&c!x;8c!x;G!sn$d!x;'c!x;0d!x;TMO2S2eO1S2f!#3N=f!x8;d!x8ON!x8-N!x8-gQ2g!x8F^!x8&b!x88!t8$!~f+MQ2e!~f0M!~f'!~76N!#;q$!x_8O!~12!sZ'OO2S2hO1S2i!~='j!yU$!s:$k!y0,k!y0$j!sr&!y08!sY$l!y0&l!y08l!y0G!sn$m!y0'l!y00m!y0TPO2S2nO1S2o!~E%p!y3:o!y3;m!y3OQ!y3-Q!y3-qQ2q!y3Fi!y3&j!y3=!xA'PO1Q2pO2S2r!wx$!uZ$s!wx,s!wx$r!sQ&!wx8!sY$t!wx&t!wx8t!wxG!sn$u!wx't!wx0u!wxTQO2S2vO1S2w!~&>w!wu;u!wuOR!wu-R!wu-xQ2x!wuFo!wu&r!wu6!t6$!~$+QQ2v!~$0Q!~$'!x>'R!}Y:RO2S2y!u~$!v}$@Q!s4%!xV'!~_,SO2S2zO1!xg$!sz$S!#=`2zO1S2{!~I'|!sJ&!y38!sQ$}!y3&}!y38}!y3G!sn$~!u4'}!y30~!y3TTO2S30O1S3!v/$S32!y6931!y6;~!y6OU!y6-U!y6,33Q33!y6F{!y6&|!y6;!x-$30!wz/TO1Q3!t3$4!s5&!we7!uz%5!we%35!we735!weF!sn%6!we&!sw%!we'36!weTUO2S37O1S38!}r=38!wb:36!wbOV!wb-V!wb-9Q39!wbE31!wb%34!wb4!t4$!}p+UQ37!}p0U!}p'!}30VO2S3:!x7/V!}323:!}{,!u4&!xF5!su'WO2S3;O1S3<!xR&<!xR8<!xRG!sn$=!xR'<!xR0=!xRTXO2S3>O1S3?!}9%@!xU:?!xU;=!xUOY!xU-Y!xU-AQ3A!}9F2!uu&B!}A&!wa$W!wa/3B!w\'!xv7!}&/!uk$C!wV&C!wV8C!wVG!sn$D!wV'C!wV0D!wVTYO2S3EO1S3F!}&>F!wS;D!wSOZ!wS-Z!wS-GQ3G!}&F?!wK/XO1Q3@!w>4!t>$!}4+YQ3E!}40YO!#Rh2!|C,Z!zN%H!wh&H!#:S7!sU,[O2S3IO1S3J!w|G!sP$K!w|'!#XH/3K!w|T\O2S3LO1S3M!u+%N!x#:M!x#;K!x#O]!x#-]!x#-OQ3O!|TI!uu$P!x//[!|T0P!|T8!wB3!ui%Q!w6G!sP$R!w6'Q!w60R!w6T]O2S3SO1S3T!|4>T!w3;R!w3O^!w3-^!w3-UQ3U!|4FM!w'/\O1Q3N!vv2!t<$!|2+]Q3S!|20]O!#P42!{[,^O!#P4:!wE1!sV'_O2S3VO1S3W!xO'IQ3!#<j%!wV+W!wVT`O2S3XO1S3Y!wV>Y!wV;W!wVOa!wV-a!wV-ZQ3Z!{cI!uw$[!w^/_!{c0[!{c6g01Wmf`f_O!#9@-3Q1MO1S3\Q2Ff`!tg%2!s2&!sD$!zb$]!v-'!x-&!sE%3\!w|&!sx/!sp%a!sp-aO1Q!sh6a!sh/!yX1b!w]+b!#jP1b!#6m/!t:%c!t:-c!t:9d!t:/g00SXS3^!t?-e!t?+eO2S3_O4S3`!tE-eO3S3aQ3^g01YMS3bp,1Wg01ZgS3cg01\=Q1?O1S3d!sg%e!$#}08!#~X'3f!ub%!sh+]TS3g!tQ$O2S3h!{4$_O1S3iO3S3j!sO,^gS3k!#g\$`7S3l!sZ&!xm&e!#Cc2_O1O2S3mO1S3nO2S3oO!#tk$aJS3p!#k^$agS3qg01bDS3rQ2@!s\$Q3oO!y-%KO1S3s!yS$3S3tO2p,5R_prbQ3eQ3fg01baS3uQ!t3%v!ye$^Q!t<%wg01cFS3xQ1DQ1IO2S3yQ1lQ1^Q1DO2S3z!sU&1IO2!s?'J!#s~,000S3{!sK'!sY$|Q2Pg01cnS3}!s}%f1O3pB0000i242Ha!|0$4S3~Q!sS$!sd'!s~/124S40g01dRS41!#GX-hO2S42O1S43Q2DO2S44!sg&4!{G$!#=t$!s?$5!t$'!#^//jO2S46O1S47!sN$!uD248Q41Q1?Q1\O2S49!sj'?!t'+!s?%:!s4']O2S4;!sj1<Q!vq&[O2S4=Q!vf,[!vf,!sm$>!s_1?!v1&!vY&[!vY,!vS&4@!sH&4:!vK1AQ41Q2Ffl!|R&S4B!v''!s;$!u5+!sC%C!v:-Ffn!s[&!v&3D!s{$!#8U+mO2S4EO1S4F!w&&G!wC'FO2Q!w80!s\,oO2S4HO1S4I!w88Jp-0!s%+!#8Y&!s%,g00?4S4Kg00D?S4Lg01eCS4Mg01eoS4N!#z6$fXS4O!s1%gAS4PQ4Pg01g`S4!$2E$4RO2S4SQ!sV'h?S4T!s1&hS4U!t:$3Q1NO1S4VO2Q!st$Q4PQ!sg$2S4WO3!s;'QO2S4XO3S4YO3g01iQS4ZO2Q2<Q4L!#9n$;!s0$g01j=S4[!s\$!s+,g00EKS4\Q10f5O2S4]f6g01j[S4^!#|k$4f2!sW'!sL$6O2S4_f6Q!sG+S4`O4f1!sL04O2S4af3!sL,O4S4bg00EiS4c!s:$g00FGS4dg00FkS4e!s;'GVS4fg00H5S4gQ4gg00HUS4hg00M3S4iQ!sQ&Q4fQ!sG$Q!sB$I5S4j!sB;YS4k!ue%KNS4lQ10!z=&mg00MWS4ng00JDS4o!wE$KO2S4pO4g00L1S4qO7S4rg00N>S4s!t27f8O6S4tO7S4ug00LQS4vQ4gO1Q4d!sV7Q!u=9Q!u89Q!u3$Q!u-%1^O2S4wQ4nQ!t|&nO2S4xO4Q!tw%yQ!tr:9O6S4zO7S4{Q!tmw!tb/!}W$|!tb+}!tb;:O6S4~O7S50!tbD!tK@!tE%4O2S51!tV-!$5#%2S52!t['53Q!wc}!$2y&S54!tT-6!s<+5!tT&!v-;;O6S56O7S57!tt,!tF?!ud$g01k9S58!s7$!s+%2g01k\S59!tk-DO2S5:g01l?S5;Q1HO1O3S5<O3g01l]S5=!sS,4VO2S5>Q55O3O3!u+&O8!s$'g00Nb!te,hO2S5?g00ODf0f2g00CeS5@Q29g00PVS5AO2S5BQ1Y!s9%Q6f0f2O2Q5AO3dg00Qb!tp$^f1O3O4S5Ci254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#H=$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__p!sz%>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%A!#9<@!#Eb'f4O2f6O2S5D!#H+&^!s6%Ef8O2S5F!s=,5O2S5Gf:O2S5HQ12f3f!{Q$I!#Hf,4O1f6O2f=O2S5JQ12f5Q1AQ1Af6Q1J!#D%$4Vf7!#IU$!#;@-!s+8128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q12fo!$+]$5KQ12Q2@Q4HO1S5LQ2CO2S5MQ12Q4IQ2KO2S5N!sJ$Ffo!#H\%S5O!sC$!s8%5LfoQ1?Q1>f;fDfTfjfnO?i2B7__arith!xp$Bi2C7__sat33!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$Ei2F!s7&6!s7$Fi2G!s7&7!s7$Gi2H!s7&8!s7$Hi2I!s7&9!s7$Ii2J!s7%40!s7$Ji2K4cstr!s4$!ut$1>Q3eO2eQ3vQ3wQ3yQ3{Q3~Q40Q44Q48Q49Q4<Q4=Q4?Q4@Q4AQ4BQ4DQ4GQ!#?zBQ4KQ4Lg01m@S5P!#?;$Q4SQ4XO3S5QQ4M!s:'XQ4SO3Q4ZO2S5R!#>b6Q4bQ!#=2%!#5p;u!#6:C!#9RC!#88a!#5</1Q5<O3S5S!#59&PO2S5TO3S5UQ4n!sM'5!sE'VO2S5VO3S5W!#7/'!#8ZW56!ttB2Q4n!tD'!{o$X!#9v'YO!#8&J!ua/SQ!#7E$5>Q52O3O3!t+&3fO2O3!uc$W!#7M3Q5?Q5C!#6B$!#66$!#6,$!#5}$!#5u$!#5m$!#5e$!#5]$!#5U$!#5M$!#5E$!#5=$!#55G5DQ5FQ5H!{`$AQ1Af3!#4,$!$SK%f5!wM$O2Q11f=!#4U%!$BM%!sX&!sL&!#4b+6!sE$3f!sg%7!x6&Z!#4t~!#zz$!#6V&oO2S5[Q5MQ5NQ!#4L1Q1>foQ1?!#4L%ffnO?!#4A$!#46$!#4'$!#3x$!#3m$!#3b$!#3W$!#3L$!#3A$!#39,A!#S;$O2Q1WO2eQ10Q2!xm$!#8>0!vT%f2!v`&S5\!#\t422Q1c!sR$3Q!$H]&mlS5]!$Jt$O3S5^g01o@f4f3Q5]f2O1f1f0O5S5_!#:L&lQ1?!#9i$`g020YS5a!s8$f3O3S5b!x<$!u/&5bQ2Ff!$M7%AQ5`!#RS-4O2O1S5c!xo&Q12Q5cQ2!#m[&!#ZB&4!#^1+!#P$%4!#\/0!s$%S5d!to05O2S5eQ!tj%5f4O3S5fO2S5g!tm-fQ2Ff5!tm+e!tm/5!tm%h!tm/h!tm55!tm45!tm5S5iQ1v!x<'cQ3dflO2S5j!xF$g021mS5kQ1?f6!tz$4S5l!{k+5l!w4%mQ5jO2!$&I&!u\%7O2!uY&7f6O3O2S5n!uV-!s@$8f7O3Q2Ff8!u_'!sb%8!$&b$!uf'8!uf%o!uf/o!uf58!uf48!uf7p!tT39f8!tT%9!tT19!tT19!tT%q!sl%r!tW'q!tW59!tW49!tW3S5s!w=3pO2S5t!|]%!w8%:!ti$4S5u!w8,u!#BT$vQ5t!w8,!uA+;f:!uA%;!uA1;!uA1;!#g4&S5w!u0&2@Q1rO1!uC5<!uC4<!uC5x!sl-!t2&=!#iz$CO2S5y!sx0=!sx4=!sx1S5z!v;3tO2S5{!v;/>f=f<O4S5|!v;,|f<O2S5}Q5{!v;,!tb-?!tb-~!tb0@!tb4@!tb260g023AfAf@f!tL$O5S6!#gF$!s\%!wJ'Af@O3Q2Qf?!sz$!t|%!s\$O4!#lz'1[!sH,!zM+!s8%f?!$$K$AO!#\t'!u/$!z}%62!tA6BfA!tA%@!tA-B!tX$4O3S6!tD1@!tD4@O1f@!tD%B!tD-@O2S64!tE%5!wX3yO2S66!wX/C!tV$4S67!wX+67fAO2S68Q66!wX'!u11DfC!u1%B!u1-DfCfB!u1%9!u10C!u14CO1fC!u1%E!u1-C!vM':!sf0DO1O2S6;!si0DO1fD!si%F!si-DO2S6<O2S6=!ur3}O2S6>!ur/GfFfEO4S6?!ur,?fEO2S6@Q6>!}a-!tV$!t6$S6A!tV0GO1fG!tV%I!tV-GO2S6BO2S6C!sU0HO1fH!sU%J!su%D!sX&HO2S6E!u'2p+01!sl$F!u-/KfJfIO4S6G!u-,GfIO2S6HQ6F!#3i/2QfJO1fJ!tB%L!tB%I!tB&KO2S6Jg00T3S6K!tG3!v#$L!tG/NfMfLO4S6M!tG,MfLO2S6NQ6!s-$OQ3u!#u&3!st+P!tN%QO!v1%^Q1wQ6!$C`$!#L&-!#h$$3\O2S6RQ3zQ4C!#gx&B!s@,S!#e;16T!#h$/3\!#h$36U!#kU/!sh0!sF$VQ!#kP/p+01JO2S6WO1S6!$U+&!sb%XO2S6YQ!#kH8p+01LO2O1S6Z!#g65!#NU61Q2Fp+01N!#4q'!s}$!s;+O2Q!#iH0p+01P!#iK7!#iH0p+01OO2S6[O1S6\!u;0\!#iH;p+01QO2S6]O1S6^!u;6!#H{;4KQ4LQ5PQ4X!#P30!#h<'!s%%RO1S6_O1S6`O1S6aO2S6b!#PV%!#PS8!#h22!#g9%3O2S6cf4!#g_,6df4!sJ'af2!s@/e!#gy$!s7'!#QNC!#`@9!#_K86O6S6f!#_>EQ!#Nt+6g!#P:[4r!tW;7O6S6h!t#]yQ4t!sd]!#fKKC!$~c,6iO2S6j!v5+kQ4zO7S6l!#R1O!#R$$1Q!#b}$5:Q5;Q1MO1O3S6mO3S6nQ6m!#R4%<!t:+o!#R5_!#R%O1f4Q1;!#;X'3\!z~%pf6O2S6qQ11Q5Gf8!#;y+^f4O2S6rf:!#6t'2Ef4Q6SO2S6s!s-$Q!#4V$t!#QfW!#QZ;2@Q!~^%u!%$'K!s%V7O1S6vO1!s$[S6w!v7%6^!#a+$6x!u3$F!#4r$!#a/$!vW$!#R9%ZO!sR%!sG+6ufZfWf\fefuO<!#ShXi2L!#`<%1!s7$Li2M!s7&2!s7$M!#T2/2EfN!x$%!x,+!#<$:FO2S6y!#<$$z!#<$/z!#<$36RQ6TQ6UQ!#:i6!v:${O1S6|!#zy$6}!#8W&|!#8W2!s_0M!$51'!#<a2~!#:i>O!#:i6O!#:i9Q!#}k&70!#:lBPO2S71O1S72!#:l-72!#:l?RO2S73O1S74!#:lN!s%;!#;+$!#:~+!#:{1PQ6aO1S75O1S76O1S77O1S78O2S79!sZ077O2S7:!#}L&24^S7;!s1%5GS7<!s1&hS7=!#rJ&7>!sb'6O2S7?O3S7@!s{15O2S7A!s:&6bQ4YO3!s$'Q!#}_8!#<N6!#<T,9O2S7Bf<!#<%+!#<`-!#}b+!sY-;O2S7C!sY0!s2-!#}q-!sa4:O2S7D!#~K-!sm03!sY6<O2S7Ef7!sM-5!sA&!w=$FO4O4!#>/E!#9[J!#:a%!t&$GQ6mO3S7H!#9S4!#hae!#x:+!#KJ$7IQ5!#ep%!sA,K!sA%J!tEtLO2S7KQ7IO3g026FS7LQ51!t5g!t/&GO2S7M!#iL+6wO2S7N!u?m7KQ7J!w]&!#io-5Q7HO3Q7M!#y}'!#A#wm!wo-FO2S7O!#?^&7P!#CF:>O6O7S7Q!#B`~!yP'mO1S7RO2S7S!tg+T!tg;?!tg%U!tg~!tg%7O2S7V!t_+W!t_;@!t_%X!t_w!$&I/EO2S7YO!$&D@AO6!#q:Q1!~&$S7Z!z]65<O3!#qS+7Y!$%g7!#qHfi2N4__x!sR%Ni2O4__x!sZ%Oi2P4__x!sb%Pi2Q5__x1!#SZ$Qi2R!s5$!$$Y$Ri2S!s5$!$$Z$S!#GDT!s%;!#Ak&7!#Fu$7[!#An,!sC$f<f2O2!#9-$\!#]G'f:f=O2f!w#$]Q12f=!#3d%^!s\+=O!t&$1Af6Q2Ef;!t/&_O2f>O2O2S7`!#Hy+:O2fAO2S7a!#Hl+<O2S7bfCO2S7c!s=,;O2S7df!yL$e!s='!#EX%;O2f!#Z['f9!u+%f!tU&;!#tN-<O!$&2H!#IlT!#tT-N!s+$O!s+$P!s+$Q!s+$R!s+$S!#JD?p+01RQ1!#Kc%2@Q!#BC$gQ!#He&74Q2K!sD&F!#Bh$!#Hb%2QfYO1Q2@Q3IO1Q!$XH%!#bB$[fZO3f[!sd$!s\+7g!t<&?fY!#]&%[fZfYO4f<f>fFfKfOf]fffv!#E%$I!#IBX!#I7$!#I+-i2T1!sI%TQ6OeO3i2U2_H!{4$Ui2V2Y!$0~$Vf1f0O2n200100!$RT$!s/$0!|>%Ti2W2Y!|+%W!sREX2Y!|g%X!sR?212T!tX'Y2S!tX%Y!t+EZ2S!tX%Z!sRE[2S!tX%[!sR+1!tX9i2\3Hn'!sS$\i2]3Hc!s3%]i2^2!s?&^i2_2i!s2%_i2`2!sJ&`O5Q3^Q3jQ3t!$Nc+hQ3i!$-a5!#L[1!$Ks%S7h!#Iy%47!#LD;flO2S7iO1S7j!#LG67k!#LG:!$J#'S7l!t$&!s;%!#LD3fp!$JQ87m!t|$!$I_$S7n!t|'I!$J=<qO2S7oO1S7p!t|8q!#6OA!#Ks2!$IZ%Q4T!s+$!$IP'!#T]F!%UO%S7r!#T3/7s!s/'t!#E_$uQ4WO3S7vQ4XO3O3S7w!#K?;!$2<~!$2<M!$B^D!$A2O!#=d02!#=_&5Q6mO3O3Q7N!#=d5!$/~~!$/~B5IQ!$=527[O2Q6wO!$=-~!$=-%q!#9;/!{T$x!#xF$7yQ12Q7p!#9>,fq!$=$&7z!s@$!s8%7xfq!$=$%=fFfVflfp!$/Z_!#8T/!}R$>Q3h!$;y8!#4>-7hQ!#3J77lQ7mQ7nQ!}j>!#j_-!$;V0S7{!#T\7!#ie04!#Sj8\Q10f2O2S7|!sI1!#iyZrQ6f!#h0^!#hn^}!#hn_zQ!#k;/!#f}$S7}!#g$~!#g$,Q!#D{$2O2f4O2Q11Q6rf!%+B&2Q1^f3O2!#g%%f:Q12f3!$:#&!#falS7~!$9@0qO2Q!|x+13Q7sO1S80O2Q!|q4!|k&p!#d[Z!|i:AQ2Efe!#dEEf!%D{%S81!#d?-81O1S82!#dBJfkO2S83O1S8!#aI$S8!#<m&84!#>y44EO1S86!#<o687!#>m;o!#>m&88!#>m+o!#>m6q!#>m889!$b@1pO2S8:O1S8;!u+&<!u+';!#?%<rO2S8=O1S8>!u88?!#>{J!#b4'!#bH$6_O2S8!#b\'W!$IV$8A!#bGKaf2Q4]!#4W-`!$`+0!#`?k52!#`4$8B!#ra58C!#3SY7P!#v%~4nQ!$Z8'S8D!ucB5!#_'+80O!$\F&O7S8E!tnC!#ve-!w-W!$LC,7YQ5VO3S8F!u/+G!#XaO!s+/1Q8BO3S8HQ7NO3Q55O3S8IQ4nQ!t,+!#Asu!#W@;!#4T&1!#4T2!#7|'6O2f7!#7|&Q12f4!wR%!#8+,7O2S8J!#wv,1Af4!$KQ,5Z!s@-!$K9$2Ef6!#W@$8K!#Bp%!t4%Af8!$K|%!#B~p!#xP'!#3;$!$Xm$!s9$Ffr!#To'!s2%8LQ1>Q8>frQ1?f<f>fGfWfiO=!#8lj!s+$T!v1&3hQ3iO!$KE35\Q5^Q5_Q!$HH$5gQ!$Fd/gQ1?flO2S8MQ2IQ7iO1O2Q!$FV&5mQ8MO!$5O$5nQ!$D^$5rQ!$C8/!si$pO2S8N!#6i$!$C&&5vQ8N!sd'wQ!$AP$5yQ!$@a/!sd$tO2S8O!#7>-!s8$PO1S8QO2Q!$@g&5}Q8O!sx'~Q60Q61Q!$>E$63Q!$=//!s~$yO2S8R!s~/!s8$SO1S8TO2Q!$=5&68Q8R!s~&69Q!$;p$6;Q!$;5/!sx$}O2S8U!sx/!s8$VO1S8WO2Q!$;;&6@Q8U!sx'AQ!$:N$6DQ!$:&/gQ1?p!$:&%8X!#w?1!s;$YO1S8ZO2Q!$:3&6HQ8X!s~'IQ6Jg026mp+01EfNO2g00ATS8[!#`x$!s='3S8\g0056S8]Q8\!xQ$!sJ/FfOO3S8^Q8]Q8^O1!tq,!&'t&Q2Ep+01G!|z$!|w&S8_!u%2GO2S8`O1S8a!$:{'PfOfNO4S8b!}s+8bfNO2Q8_O!$A=,!sf$fPO3S8cg00@QS8d!s=&HQ1!%w0$!$S/6tO1fR!$S/&Q5]!%Wx$!%/`$!u1'f!#4@$S8e!$NG'2fSO!$~4&!$B^&3fT!$JP$3!v@$!ur-f3!sg&f!$J[%cO!%2`%2Q5c!#`a%!$CS05fV!$CS$!%NQ$!v'%5fVfU!$Fy$!#60$QfVO1fV!#3:$6!tE%!wB:P!wB&S8!#az$S8h!#}r$!t%%7fXfWO4S8i!w-,ifWO2Q8h!#5]%12V!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]pB012`!#eq0!wM$!t#$!wW&!%vm:!$'%/IO2S8jO1fQ!wg/P!wg5p+01J!uV+k!va%!s;$fR!wm3p+01KfS!wp$!s2$!ws3!s;$!ss+lQ6|!wq'6Z!wq7p+01MfU!wt%T!wt,!s>&fT!ww1UO1fUO2!$?%/!$Cl'!tU2O!tU+m!wz&n!$>\$!t/+OfWfVO4S8o!w},o!y#$8n!#I[16[!#IR$p!#IR/pO!$-kOTO2O1S8q!$+P-8q!$-e?V!sY%r!$BPQX!$-e6XO!$-e8Z!$BPIY!tZ%s!u50s!$-_?[O2S8tO1S8u!$-_>!#@d6!#Ia:?!#Ij26b!s8';!s+$!$,_&6`O2S8vO3!#`{%!#ItP!s1%!#Ih$f9Q!$'0$S8w!$+N2_f9!$+26\Q10!#B2$xf5Q7BO4S8y!#JXi7G!$&I'!#}M'!#GO`!$&9,6vO2S8zQ7O!$$'7!#K|$7Y!#af%S8{Q7V!$$9L!tT?7V!uH$!$&Bm8zQ7GO3Q!$+KO!#Mh;56O7S8|!sg[!$$L;<O6S8}!th]!$#l;=O6S8~!#~9J!#~'-8{!#g/-S90!#}ll!s+$N!s+$O!s+$P!#LS/B012@!~vH12Q1Af8f1O2f!%ca%!s6$6!#:/&f3Q6s!sC%!sE$f6!#9w0f:f;O2S91f3!$^M'3\f9!$~S%92Q11Q7df?O!#M=,:O2S93fA!t?+7!#^R$!t?$9Q2Ef:!#9m&94!#hsJ!#M#T!#{c4!#_4/!#M?+tO1S95!#{>'8uQ80!s1%!#8J$[!#{>,b!#{/&!s?$fcO3Q8u!sN-95!s0$Q1?fb!#<3+[fcfbO4f<!$bl$fffop+01@OC!#N$jO!#zf%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]fQf0fNfMfIfEfAf<f4O=i2a1e!sE$af0O1Q8]Q8cO1g00@mp+01HfQ!#Hb%l!s5,12fQ!s4$!yT$!sC+IfR!sC%R!s4$O!#Da08k!#?P$96Q2IQ6W!#ET,SfRfQO4S9!$bs+97!t8$9!$bp'!t0$JfSO2g00CKS98!t%-l!t%&9!t%${!t%-TfSfRO4S9!z[$;!t+':!ty$99O2S9<!#@[0!sd$S9=O1S9>!#=R&wQ9=!s>%?!#@aA71O1S9@!#`x$9A!sg&9@!#>I17g!#`d69B!#@G>T!#by&9!#@5&!s>+!#@J7V!#c#89D!#@M4UO2S9EO1S9!%FD%9!%FD&9F!#@S?WO2S9HO1S9!%FG79J!#@SS!#{&$7uQ7:O3S9K!#@j>5QO3S9L!#@NF!#@+4!s+$7B!$EJ/9Q8x!#@9$]!#?wd2g00JgS9M!$<j+6iO1S9NO2S9!#@+g!%+E%[O2Q4nQ!$D;n8z!$Az$7LQ!$;K,!s}d51!#A]%9O!#|E&4nQ8z!t0J!#?ID!#dhD!#>j<!#?P0!uC?!#cX$!v7+!#>A~!#>A/!#>8Dlf1!#=}$2Q1[f9!#=j'7ff5!#P<&f3Q2Ef9!#V9$9P!$<5$Q!#=k$8JQ12f7!#d2,93f@!#7>'!#=c$7Q2Ef8!#Yj-f9!sl%!#=f~!#=f2!#=`'!#4/$Q!#8S%R!#=X+W!$#[&9SQ2Qf^!$9d'`f_O3S9Tf`!sP-9Q!#9'%`f_f^O4S9UQ9I!sD$Q1?f<fGfKfXfbfkf{OB!#=Xli2b1l!xO$bf0O1Q12fSp!$nI$Q6KQ9;Q9<Q9>Q!#9r=9AQ!#9279CQ9DQ9GQ9J!#DgH!s%'!#7;1!#7,5!#P_&7AO3!#P|28v!#Pf,!$W#T7D!$VuI7E!$Vk1!#QA$!#888C!$V\=!#Q6e8z!~q0!#6&e7M!#R&+K!s}nGQ7M!#O`R!#M4?J!#QSr7GQ7K!#Sj=8z!$6R'J!#SgK!$ScD!$RDD!$Q,,!#O_2!#8FwQ!s+$R!s+$!$Mt6!~2P12f7f3O2Q7\Q7]Q7^Q7`Q7aQ7cQ7e!#8h%8!#9%$AQ1Af:Q7_!$8\L!#8,l!$KRAf0Q!#82$9I!#No$!#8'+2@Q3X!$Jx$`O1Q9Tf`Q9I!#81/!#7u'^Q9Uf<fCfKfPfT!#7|%G!#7|l!#7w+i2c1sn200112c01021112b!s'$!sS$ci2d3Hn!#NE$df0O1!sS3a1112!%P[$c!#q]5EO2S9VQ2IQ6PO1S9WO2Q!%':&6NQ9VO2O2!t,%U!s+$!$K}20!$Iw2!s+$W!sLHX!sL?!$Kq+!s+$Y!sxHZ!sLH!$K_2!tF9!#RY%!s+$^!s+$_!s+$`O5Q3o!$k2$7MS9XQ10Q2EQ82Q2Fff!#l%$!%~7+f0Q3sO2Q1^O3S9Yi2e1z!sn$e!|j&8]!sR%f0!sJ&ZO1S9[Q1!&'<+f2!&fT$^O3g027kS9\f2f3O2S9]!#ME&^Q9\f!%Gs%!s]'3!s5%!s|$_!sO'`Q9]!sI,4!&fa$^!&fZ&g028Kf2!v@$3S9af0!vk00!vk+000i2f1b!uB$fi2g1!%t9$gS9!%^E$0Q9[Q9`!~2-f!s+$gS9cf!vP$!&#z6g!%?b%1S9dQ2Ffg!#lz$sQ5@!w-&!s;%Q9dO2S9e!ue'f1Q9eO3S9feQ9f!#TF/4!$8O$9g!#m{-9gO1S9h!#m~185Q!$7G788Q89Q8<Q8?!#?s&!#?q+!#>K$!#>@&g028oS9!$1zV!%Ri$sO2S9jQ7LQ4w!#JC&6S9k!#8r:!x:&3s!xW&lg00TMS9m!x_'nf!{=%BS9o!s/$!#4MRKi2h9heq_ause!%[Z$hg029SQ3sQ!wm+!xc,11Q9^Q9`Q9_Q9\!%`u$!t[%Q9af1!yg=!yb%!y]'p!y]-^!y]7qf0Q2FfhO1Q3\!y70hO1Q9hO2S9r!y7+2Q9rO3S9seS9tQ9s!$>l7iO2S9u!yF%vO1S9w!yI-!s7$xO2S9y!%^?01Q!$Ur%!sS&7j!$VM<nO2S9zO1S9{!#t+M!$Ux'!sz&!s8%!$>X4r!#s{;!$Uf%!tp'p!$>><!z?$|O1S9}!tp7!{fBQ!{aXm!{V4~!{VC\!{V%:0Q!{Q+:1!{Q'!{NY!{A%f3O4Q9\!%Iq%hO1O2g02:9S:2Q3s!s=&iO1g00S>S:3!ze&!te+2E!#8B%S:4!#=c%eQ2L!z_-LQ!&,:%4f0O5i2i4Hm3!%+&$i!s+$TO4O!%fo$T!{8&fO1Q82!tX%_!s7/O6Q9YeQ9YQ9bQ9cf0!#}D'fh!#TU$:5!#6@$!{\%9wQ9yQ41f4!tr&6!$9s$Q1^!s7&7!y++f6!s9&8!#`'1:9!{g3!$Fl%!sa&86!yu25L!{SOq!{S4q!{S7s!{S<!$F8%!t\'>!t\28Q!t\7!#5tYL!yR/g02;AQ3sQ1?Q:5Q9pQ9qf0!&/$$!#4P/iO1Q9xO2S::!#4P'3Q::O3S:;eS:<Q:;!#:d06O1O2S:=O1S:!#h+,!s7%?O2S:@Q41f5!wy&AQ5GQ!x:/7!z3&!x71B!x73!#4E%!s^&9{O2S:C!#4{28:O1S:D!xBOr!xB4r!xB7t!xB<!#4<%!tg'}!#4o<uO2S:EO1S:F!#4o~!#4o-!%>B/!#WQ$!#5#0!#4|A1!#4|&G!#4|'!#4y_!zS0f_!#5#$1\!&68$!#4v$!s4$Q!#4m11\Q!#4c,13Q1QO1S:H!zz,:H!#4k1j2P!#J~$j!s+$T!sy32Efi!$F|$!#5e-Efh!'6z,6Q6vO1S:IO1S:JO2S:KO2!#4_/:6Q!#3{1!#pO1!#3h%S:L!y&&5LO2S:M!#pJ0x!#n%6:N!zt&!%Ot$:JO2!&8s+!s4$!%Oy$:K!y`2!%Ok-:J!%Ok2!%Oh/!sb0124!|06u!#q[&:O!|3,u!|37w!#qU8:P!#qU0fvO2S:!x/$R!v;&S!t]'R!|M=xO2S:TO1S:U!vL8V!xD$!|S3\Q10f1O2S:W!#^K+!|A?6nQ7L!$Sv&!%Gr6:IO1O3O3Q9j!#ZH+!#Xw?!z300!z3%2E!s3%!yh$!zx$!'3H$8f0fxO!%Ax$!#Td_i2k!%B\%!{m%ki2l!s7&!#=Y$li2m!s7&!u&%m!s+$!}S&O4O5!#>&'!#NU&!%en%g!u%&!~z&XeQ:X!#=}'2@Q9uO1S:YQ3sQ!#9#$:>Q:@Q:AQ!#7~4!sx%nO2S:Z!s{&!xx%ZO2!#8v-!sO&pO2S:[!#9%5!#8/&1Q:!}r%!y@$!#8#+:!y~$]!s4'!{6$^!t+,8L!s:$!sz3!{s4s!#8}3s!{p7u!#>A<Q!#>A/Q!{V2!{x&!#>An!$Q8-h!#>9'47Q:!#>90jO1Q!#=G$_!#>9'4Q:_O3S:`eS:aQ:`!#>9/83!#>9$bO1S:c!u:'wQ!s7%dO2S:eQ41!#C4'fQ5E!#>9/8!#>97g!y99oO2S:h!y90h!y98qO2S:i!y9@7xQ!y1-7xO2S:jQ!x~/2@Q9|O1S:k!y-I!#>^&S:!$|B,t!y17v!#5{9m!zz$!$$;%:!$|B&:!&GY=wO2S:oO1S:!$|B7:q!#M&xlQ10!v]%!#?1O:!#?1$!#?-n!{@0fK!#?4$:\!%%m$!#?4$:\Q84!#>92:!#?43RO1S:r!#?4,r!#?41n2W!#Lw$n!s+$T!#5q443!#5j+p,6R_shadQ!%tz'iO2S:sf3O2S:tQ1AQ:sQ:YO2S:uQ3kQ:tO1S:vQ3pQ1^Q3qQ3rQ:Y!sU%w!|N&!ze$yQ!#`h$1ZQ1AQ1ZQ:s!sE&zQ1Zf!tS%S:{!#7I'0Q9!$5P$eS:|!sc'^!v',!so$f!#_[$!sc&}!#8--!vD&!s_:Q!'Kz$!sU3S:~!vk&1^O2S;0Q:{f2O6Q:zf1O6!u-$t!s[$g02;gS;1Q:s!u3$!#9$D9{!tu%;2Q:C!~^0:D!#3W6;3Q:LQ:N!|n$!#91$S;!&Uf&:[!#3J7rO2S;5!st86!#Ji5:lQ:mQ:nQ:q!#7Rfk!{>/S;7O4O6!xe0!xZ$Q:Y!uC&8!wG'!xOBQ4!#N'&!xM=:~Q;0Q;8f0!wt1u!sY%!wo$!tH%Q!tg%g02<H!$5T$!'[7&Q1>Q1VQ98!'On$:;S;9!t,$0O2S;:g00:[S;;!s9%!sS%O4S;<Q;<O3Q2>Q;:Q;<Q4K!s/$!sN&g02=]!'Y{-Q13Q7rO1S;=O4!sS2Q1eQ1P!s=4g02?0!sj03]!sK7@!'[\/!sp:A!'[m0;!'b^U!'b[07RO1S;?O1!s$IS;@O4S;A!uq4i!tW$UO1!v56jQ!vL$2<Q;:!#FE$!s$/Q5@!wB%O2!wO-g02B!'^=0;BO3eO6S;Cg02DE!sB,!x;&3S;!&G^$!%ta$>O2S;E!#mP-!sN$P!#Dp&;!&Gt'WQ1kO2S;G!s7$!#ru$Wg02E!'Hr$g02G6!sv$O!$B%'W!%cd&g02HR!sC&O2S;HO2S;IO2S;J!~='!#73&!t2$Kf5O2S;LO2f0Q;EQ;Jg02IhQ!%;$%!#lt-9z!#lk%;M!#Ai/nO1Q;MO2S;N!#Ai'8Q;NO3S;OeS;PQ;!%x]04HO1O2S;QO1S;R!te'wQ!s7%SO2S;TQ41f:!~8&UQ93!#Ai/<!#4B/S;V!s/'W!#5}2:k!sj&X!#5A&!ul$Y!#5D/2@Q:EO1S;Z!#5B7[Q!$CI$8PO1S;!%v8$S;!#Gk&;!%v;3@Q:!u?$!%v+6S;_!#CS+uO2S;`!to&a!sv'`!#727wO2S;b!tn8c!#Zu;y!#Bn&;d!sv&!s;%!#Bn4{!#Bn8;e!#Qk1zO2S;fO1S;!$F#$S;!%BD&;g!#C&<|O2S;iO1S;!%BD7;k!$$y%!#C02!#Qd-!$=KO!#iFB4n!$/J-!$Ua83!%TqL!$}w%!sx'S;l!$+dG>!$'h&!$SN&0O!#yB%2Q1^f!|2$m!vH+!$&U&>!$:~%Ff|O!$wf+|O1fHO!#RC$!#D|d!#<j/Q!}x%;RQ;TQ;UQ!|t2;XQ;[Q;]Q;_Q;aQ!zM8;dQ;eQ;hQ;k!xVY;!%$e+!v{E!t1$0Q!vZ1f!&{m0;i!#4{$f<O!#FQ$!vSrO!#B:%f8O2S;neQ;n!#63/oO1Q!#5A$o!#63'9Q;oO3S;peQ;p!#Ps0:!#60$q!#{l-;!#k>%1f;Q3sf2O3Q;V!#_l>;!#m[$!}g'^!#3o12@Q:TO1S;r!#3m5!#5Z%:oO1S;!$iE/;!$iE3@Q8SO1S;t!#hQ7!#5T&xO2S;u!t`0u!#5Q7z!#[b&!#Q~7!#5K3|!#WC3|!#5H6~!#5r'vO2S;w!ts38W!#WI/WO!$RM>@O2S;xO1S;y!uj6!%>A<!s%-!$RM8:Q!&/2$!s:-!%Ne$!uX$7:!sB+!%rW'7AQ7wO!$l&X8xf5!%Dc8!s+%_f8!$l#57F!s=/!$AgGy!$>K`5!#b{+7OQ4xO3S;z!$?Mf4wQ9M!$C3M!%8Y<~!sd]TQ56!sd\6kQ!$j7G!$C??Y!#;g1!tXX!x1A4!t1$!&oY';{Q!$k=L!#<]%!$W6$H!%8Z$;!&r%&!$B\~!%i:[5E!#y<'2Ef6f7!%#7$lQ!&jX$!#>@+8O2S;}f!&26%7df!'Iu&2Q1^f9O2S;~!$j|$2f9!%JJ-!%I3%8O2fB!#4d'!$C6$8Q!$Tz&!#4E1!s+I!$C5T!%gI>@!%U4-;xO1S<0!%9J';y!%gI1@!#@p&;y!#=T0x!#KQ%<1!sP-<0Q1>fI!t5&?f>f?fBfKfTfdfzf~O!#=m$!#>#jl!s+$!#mE/!s+$T!wC,:Z!x?$<!$BE+i2o2G!%dp$o!$@7BQ;CQ!#PP$;EQ!#N}%AQ;K!%K\$!#wF-16!#S=$<3O1S<4O1S<5O2S<6!#O<+!sm$FQ;!&I&$AQ:hQ5LO2Q!sJ'!sA%1Q;GQ;!&dH&!#<m$sO2S<7Q:k!sT-GQ;Hg02JS!#XA0!$rr%1!#Q>$Kig02LdS<8!#S:&2S<9Q12Q!s8+g02N9O2S<:O2S<;!#Rx+!sH+!'1~%^O3S<!'Rw%<;Q<<!v+'uQ;r!tg,<;!sG$9Q<:!sJ,!u=%|O2S<=!z4$iO1S<>!s\&!{N%f0!s\,!#C,,!yp+!u2$!}-$!}}$IQ<?O3S<@eQ<@!&6o:AO2S<A!um%B!#C?-<BO1S<C!$@,141fM!#AD,fM!#AC0fO!#A;6!$n#48`O1S<D!#B6-<D!#Cp48jO1S<E!#Cp<!u?-HO2S<FO1S<G!#AJ-<G!#AJ1!&LI%!#C-F!%3;-L!$xL&<H!u+0H!u+2!sZ/N!sZ+I!#SF$<JO2S<K!u?4!x1$M!#DA2!s;&O!$p,6O!#td;!#Cz0N!#4/$L!v10L!v12!&9Q%!#D>I!%`e4!#B4$!#Bf'6ef4Q6c!%`<^!#RxD!&&L+<M!%`i_!#=ZD!&/%+<N!%a>0!%_kpS<OQ!%]~1p!&>@$Q12Q9@!%zC+2!#9x1P!#9x&7!s8/9@!s0$f[fdft!yK%!%^Aj!#9S;!u2$A!{f&@!$%v$6!%Q-'!#4c1AO1Q<CO2S<P!#4c'JQ<PO3S<QeQ<Q!#Pm0Y!#4T$R!#4T/!'q2$!#4Q1N!#4Q-N!#4Q1P!#4QB!$1:$<5!$1:-!s4$!#dR$!#76+!sb&!$1:-<5!$1:?!sb0124Q41Q6X!t|%6!#`~06!#`v6Q6}Q!&E^:8m!#4G-8m!#4G=Q!#4G'S!#4G%T!#3O5!yq,!#4D2P!#4D9R!#4D;!&YL%!sW&6^!#Q_?SO2S<UO1S<V!#4G8Q1!s%=!&F&:78O1S<WO2!#Q9&!&Ep&!&Ee&Q4SQ!%aA$!$leWF!$kh/!$le=B!%>W/9!#R%=8x!%?&2!$}od7M!#QM,VQ4pO3S<X!#M[I!%bVE!tJ@KQ!''T+!&SjQ7t!#p],<Y!#pt7<ZO1S<[!%b&'!t{`8FQ4ng02O4S<\!u4'!u1$;=O2!&A{b<M!vIBV!vI,3]O2S<]!#PI&!tA\N!#TaH!#W{A9M!#R3%<X!%ChO!tc9!%gLH!$qU'O7S<^!zdD!%f?I;|Q4n!$>-/<4O1!&?[y!s+$!%%R6!$ofA!#tW%2Ef4f5!%TP,8e!#<F,12f9Q<!+@k%!'?P$VO2Q3rf:!zl%2Q11Q;}Q12f8!'_P'1Q7df>O2Q1lf8!#=L$!%A1$!#T4$!sY$~!t&%!$pU$!tI&!%fE$!'3R-;!'2i$<_!sJ+94f;!#L&/!s+V!%&@[!#Ay$<VQ2KO2f\g02OW!#~d/<V!#TW/<U!#TW$!#:d%S!#{c$2@!s?$S<`!s;$Q1?fAfBfDfMf^fgfkfwp+01J!%@]k!#B2/i2p!$C7%!yz%pi2q!s7&!'AJ$q!s+$!#U%4!#PX%p!#fn$Q<0!wL&!#U1'r2X!&;O$ri2s2X!#U=$s!$ntB!$p6Bi2t3_H!ss%ti2u2G!$-,$u!s_'11!t#9i2v3_H!s3%v!#Vk>!$pJ'U!#W9C!$3^@;2Q!$3-';4Q!$2DC!#riA!#4l?1!#c&0!$JYD2f0f!&aJ$!#rl$3kQ1AQ;bfAO2O1!$JKf!s+$!#v90!$2p$:x!#3w'!~D%Q3q!#W@+jO2S<af4O2S<!#}x$g02PjS<cO2f0!~e$!sV&<aQ47O2S<d!#Ef$<c!$L`$012e!wau!s%%!$A43!#BI$|f1Q6cO4S<e!wwJ!%'H$ZQ!#>1$55!'Ck&7L!%=Z,5O3S<f!xCH!s+$!#8c%Q!#7|0!#6I%!$Qi$<gQ3r!$vc$!#6Q$!&4l$<h!$P:&!#5`-f0Q;sfAQ;b!#|:y!tn+:tQ:wO2Q:uO3Q8d!s<&<bQ3rQ47f4!t|%!yL4;L!xi,!$@p%84f5O2S<!$H|&!sP%!$hu&<j!sR$S<k!$:E2!$A2&<a!sP&lQ!$@C+!$@tB!$bh%<m!$;MD:}f3O6Q<lf2!$;M$!{L&S<nQ;1Q<af4Q3sQ!$M1$:cQ:eQ:fQ!$L045!uq&:M!#N</7x!#O46!$Qy$2DO2Q:]!$gF0!$h|81Q!$L]%!sP&:i!#OL1<!$e:6!|T7OQ:PQ:SQ:V!$@UsO4O6!wR&<n!$J$%!x;'3r!uT$!$EU%<oQ!wb,!x;;3rf0Q:8!$F#J3r!$F#9Q;0Q<mf4O6Q<o!xT+!vm%S<pg02R9!ze$Q3sO3!u9,p!u9&!$jg&!#5h&m!&$d$S<qQ3sQ9of2!$qk%sQ<qO2!sW+3rQ5Lf9O2S<r!sP&3!sP,rO2g009JS<s!u7$!|Z-:if;O2S<t!$L1/!|x1<!$H%$!|x/7x!s]%!$$D$!#7@/tQ<u!v7'!#7=$f!}u1<7f=O!$dU$Q!t_23rQ;Zf?O2S<v!t_>1AQ;`!sM%w!ti1<v!t_5wQ<v!t_24!tA1sfA!t_'!%-f&!~5+!#:O0<k!uw&;tfCO2S<y!t>3f0Q<y!t=1!y`02Ef1!t%&z!t%0!sg%2E!$X-&<!$K^%<|!uT%<j!uL0{!z=,!t402<Q;9g02RYS<}!#9y$!s-&O2S<~!#:^$!s-$4KQ10f6!s-&2Q!+pR'!#W0$1!%'l$SCg02T2S=0f0f1g02TaS=!+pf$2UKS=2!s1%V5S=!$Rt$4O2S=4Q!s4&!'k['=5O3g02V_Q!%++&=6O3S=7Q!si$Q!sz$Q=4Q=6O3!s4'5!s4$O3S=8g02WIS=9Q!'h%+2We!t2$^!#cP&Q1AQ2EQ3rg02XVS=:g02Y3S=;g02YPS=<f1O:Q2;Q;9Q;9!u/%Z!${>$ZY!vB&!uk$[A!tM$;g02[gS==!t5:Q=:Q=;Q=<Q=0f0Q=7O<Q!sSL8O<O4i2w3lm!'i^$w!'j@$O7i2x7fv_lis!'ih$xi2y8hyp!s8,y!yM&2EQ1Af5f1!#48'AQ<xQ<zO2O3S=>eQ=>!#<A%!sQ%6f2O2S=?!wH&@!z@9!#8-$!|h12E!$Uc%!sa&AO2Q!#<82f6!sv2f0!#<a$=BQ!sW$!t0'Q1A!%A`%!t71S=C!sx2!#>82f7!sO&D!{f$!sV3Q=?!sW0=D!t4$=B!sM+!$91-y!$Hf18!+Ux$!zm$EO!#gT&CQ=EO3S=FeS=GQ=F!#gW/;f!sU%HO1S=!'CM%Q1wQ=!$Hh$=JQ41f!#sc$S=!%~j$^fE!#gT1G!#3K%!#<>-S=L!#>52!%0,,~O2O1S=!#u}$S=N!sr&=MO2S=O!#u92<AO1S=!#hb6S=QQ41Q<0!$EZ$=!$Jb&<0!$:%5YO!'-27=SQ!$:%&!#k7$2S=T!tg&U!tg'T!$:/6p+01CO!$:26S=V!$:5:p+01E!$9i&=W!sy&!s>+!#gZ7G!$Hc8=X!#t{%6yO1S=Y!u{&Z!u''Y!#gh4<FO1S=!+q{$S=!tQ$]!sz1!#>h$!#JP7!#J@S55!#J5-<f!#JH$!#J2e<g!%A&$AQ<hf1!$s4+!#Ix0f@Q<cfD!#Iwy3qQ=@!xj$g02\TS=_Q=?Q3sQ!|t%=IQ=JQ=KQ!{o2=NQ=QQ=RQ=SQ=UQ!y?8=WQ=XQ=ZQ=^!$_#t=`O3O6!#5j%!#5e&!#JX$Q=_!s8$Q!sJ&<|Q=_f6!s8-1AQ<{Q=aO2f0O!wx%TQ3rQ;rfB!s:%Q1AQ;u!s4$4O6i2z2E!#YB$zi2{2q!s2%{!#WF$i2|1x!&m|012|000i2}2E!#Xx$}i2~2q!s2%~!&nV6!sX%!tY$z!t_%!s+$}!s2-!s>%}Q<d!u+-:yg02]5Q1^Q:xg02]TQ:w!$eID!#T-Q!$8a;!#q:'9L!#pVG!$##%!#p7'a!$C$-S=b!#p$36c!sH/f5!sC']!s_1c!%o-eQ7LQ!$BVL!$Ab;6hO7S=d!sg[TQ4tO7S=e!#l,_;z!$A&f;lQ4z!$@UP!#YE%1!#5{-!#jvg!%[XIY!%Mv$2E!%Q'$O3Q6qQ5FQ12Q2Ef5f6O!s>$Q!&b|$;!#Sf'3r!sC%!#i<E!#h|B!&&f5;s!$>S':!&l^/w!$'V&:p!#A;/:o!#@H$fO1S=g!sP&fAQ;sf=fCfLfTf\!&Q?k!#8`0!#`Gp!$zLB!yiC9MQ9j!#<[A!$'5%!#8R$h!$yzk!#X92!#V$+1AQ:vQ:yO2Q3kQ:uO1O3S=ieQ=i!#[~-g02^5Q!$xI'7jf6!#I0'jO!$ic$!$jn&!s7%!#Rk$p!s7'S=kQ=j!+T-'2Q=jQ1^!sO+=kQ1!'nv%!$yZ/86f7!#CW'!#Mw$^WQ3rQ9{f8O2S=l!#;n$!#B?%l!#DD-!$zD%Df:!#DA7Q41f9!u9&mQ;~!#Gh/;!#Dr7n!#Gh28!#^w$S=o!sa&8LO2S=p!#Eq/;\!ss8qQ!$i|$!#D$$rQ;!'bJ0;!'b66S=s!#GB'ftO2S=t!uv0t!#G<6fvO2S=u!uy8!$ZH9x!#G6'!$o'$^!s;&!$ZK4z!#G09w!v=$T!uT&x!v='T!$hY<{O2S=yO1S=z!s\&!s8$|!s~1}Q!#G4G!$'oVZQ7L!&fJ+!#8xH!&>f%!s['!#8eN!#881!#Gi$!%~-&1f2!#8+$!#7Q:!#pu'!xQ%!vI$~Q2@Q!va$>0O2O1f=!sJ&=~fE!s7$A!%+F%B!#3Rc!#xA&303z!+;<$30i313H!s3&!#rS$!#x910Q2=Q2>!#Xz$Q2=O2!$xI%2=f1f0O4g02_H!#{9&3g02`\!$L60!%dQ%6!$Sc&AQ!$zvJG!$0L6O1O1S>1O2S>2!#L/$!s}&f2g02b1S>3!,R^&!t8$;@O2S>4O!$;]&!sE'O!sb,>!#=''!so%3Q>3f!+ci$!s_1!+f9'!%m4&:ZQ9{!&yh&!sb$4Q>3!&[I%<!t2$!#<q$>2!$WA,1Af6Q>3!+,-%!t115!t1'!sP'7Q>3!&Z{%!sP1!&[71;5Q8L!&{$&!s`$8Q>3f7!v%+5!'@F&!$C@%Af9Q>3!+'s%!t%19O!#^P$cFS>5!x<1Q4QQ6aQ;<Q;A!#Y?/u!#Y?1:EO!#Y?&>6O!#Y?&?Q>6O3S>7eQ>7g02d[S>8g02eFS>9!t&%O2S>:!$}~&3!'Lx$>;O2S><g02e^!&hi%>9!t=$lg02fCQ4QQ1^Q;0Q6aQ>;!tg&>;O2O<S>=!#ZM/:!+Xf$>>!$B~->>O1S>?!$lp$A!#7G,!#g=$!#9],C!#7;6!#ZD4;fO1S>@!#89->@!#pS2>!#;&8Q>0!$?l->!#Z#6VO1S>A!#qs9<=!tF/<=!#9Y7~!#<Q9!#Yi<A!$BB6AO!#Yf8C!$BB;8Z!uT/8Z!$BB?DO!'cm8!#Caf!$:U$!y<$!#CiA><!%m0'>!#Cak!#8#%hQ5@Q24Q;:O1S>CQ25Q;:Q;BQ4QO3O2S>DQ5@Q!s?/6a!s?%EO:g02feg02h8S>F!#::%;<O3g02hUS>G!s9-Q!sG,AO3Q!sB,AO3O4S>H!~,0vO1Q>?O2S>I!}s+@Q>IO3S>JeQ>JQ3uQ=f!|R+=gO!$LM3!$Y-%6<!|O0F!z47!$Yq1>!}9/Q>!}:2Q<0!|G:=M!yq%=O!yi0=P!|78!$YBBC!$KE&>K!t]0KO!$Ky<E!&<_&!to9!|&%D!|W7D!|W:F!|W<9!$vT/9!$vT28a!ul7!$Tk8!&s#%<D!&Sp+a!$Tk1G!#P;&8a!s8-<D!s0$fRf[fk!t}%!$Tk~!$Tk0fv!%k~$>L!$Tk8fwO1!zX$S>M!{++AQ>MO3S>NeQ>N!#8h0T!#8h$O!#8h/!'p'$!#b]/KQ=L!zq0!#bo-!ymDD!ym+P!ym0P!ym>F!ym>!#cp,g02i2S>Q!xj'!&%i'Q2D!#Nl$1S>R!#O#&[!vd%Q2DQ3qQ!#iH%O2Q=\!#g4%!&$t$iSS>S!sE%Q5@g02j:g02j`O2S>T!#=?%2DO2eS>U!$i'$=]Q1lQ=\!sw+9g02kFS>VQ2IQ8j!#7x%S>WeQ>WQ>Q!yg&J!{~'8]Q:0O1S>X!u5'!sF$K!#vJ+\Q3q!s<-!|/%!|C,!s:'S>Y!uB,Q>S!sE0Q!u5+3\!u5$Z!+>U+^Q>YO2Q1lQ>Y!t+'=9Q>V!sh&L!t/+[eQ>[Q>Q!wv0M!wv/Q8]Q9lO1S>!'^C&<I!u>'sQ3qQ!$eN%O2Q<J!t}1!s@$Q>TQ=heS>]!tn%<KQ1lQ<J!s['!tf%!$YN%S>^eQ>^!t_$!+x\%>_!vo$GO!%@|'?!tM&1!ve$!sN&O2Q1]!tM,S>`Q>S!%qG%>TQ4>eO3S>aQ11Q4;!vW$]!s^&S>b!tS&!tA+ceS>dQ>cQ>QQ<`!zK%!z8+8q!z80!&sW%!x-%!s3&S>e!v$1!s>$Q!yx'!wi&e!wi&e!z$,!wi$@Q9E!y{+feQ>fQ>QQ8!%0Z$Q!wM+9Q!wM09Q!vp'1Z!s3'S>g!tV1!s>$Q!wQ'!tV&g!tV&g!wY1!$lh0XO2O!$'~%>heQ>hQ>Qfb!ta1fc!t`/fc!t_,!s2&S>i!t^0!s=$!t]3i!t]&i!t]0f!$@w$S>jeQ>j!&?zN!s%4!&[U:!%/{%!'|f3!s%5<WO1S>k!#O8+!|-$mO1S>nO1S>oO1S>p!#76$q!sx&>kO2S>r!$^5$!%1;313Q<!$eQ$>sQ>q!%1C+!&Ls$<!s+$=!$Z?$2S>t!s{'pO2!sv27u!sB'nO2S>uO3S>v!sH:mO2O3S>w!sE38@!ts;!#RVD!s%4<Z!#Rh:!s$02!+f2%!tq+!&OE%S>xO!&ON1!x/<!uL%oO2S>y!u8+!ut<l!ut%z!sE3!%5~37uQ8vO3Q7v!ta'{!$cD5!$cF@!#qt%4Q7C!+$j9>O2S>|f9!s5&BO2O4f6!sI0@O2S>}fB!%5z0!+%'==O2!%6P-S>~!#rq/!+%'6?O2S?0f:!sM-7!sG0AO2!+&S0!#sFG!s=99k!#^5H!%7N%!$J;$!&`l$j!+=H+9NO1S?!'0%$!'|i,O8!#qrC!tda8H!td<<!#pO$!&PK,!t\]~!#sKIx!t\34m!t\&;?!t\%G!t\N7T!#vD_6j!$iy+4xQ7SO3S?!$gZJ!$iyCg02l`S?3!tfU!$,q%V!'Jo$?4Q4nQ7I!tf+!saFI!$hp&@O2S?5O3S?6!${s/!$f}b!t5%YQ4|O3S?7Q4nQ?6!#z+J!u7N>!|@%!&\Bk!$o\$!%o$'!sraJ!sr0S?8!suaG!tiQ!%%h[!,3b'!}bD4nQ!$n,d!#[nB!+LF-6iO1S?9!$qo,!%WT8DO!$o#n?2Q4x!'3iiO!x3P!$o&D!u;AU!}/$4!u0hV!$,%g{!wy;E!wy0!#5mV!$q]$!~f+S?:!sVA!#4E$!%G_'6!&11+!$r26!s$9!$rHu!&cT/i325__x13pB0132i33!s5$4!s5$3i34!s5$5!s5$4i35!s5$6!s5$5i36!s5$!t[$36i37!s5$!td$3!tp%!&v0L!s%=9n!#MP%3!#MP'fB!+2F$S?;!#M@'!sM'Q1Af2Q8fO2S?<Q!sG-:!#R{%f;!#Va'!sn'!sJ+7b!sJ&9Q2E!+3m$!$u?+K!#\r+S?!'Ti+f<Q1VO2f!#`7&AfDQ;@O2!#qD$Q12Q91Q1AfE!#;T%>!sN+FQ>1O2!$2D$!tD$F!%BY$??Q!s%%!#OW$3\!t&&fD!$v1,6BfOO2Q1lf@!#^j%FfGO2fF!sG$!sc+1^!%Kh%fB!$v;3A!$v;0G!,&g'2fHf!-AX&!%L\+DO2fVO!'2n/fDQ2Ef!#dA&S?@fF!+5{/GfH!t&$Q?@fIO!+5k`!s+e!$wnZ!&j%332!s+$3!s+$4!s+$5!s+$6!s+$7!sP$!&{f-p+01]!%NJ+!#og/]O2S?AO1S?B!#eg$3qQ2@Q!s9%!#t;$!$Zn%!#\k']!w7+D!sF+!#]L$]!#_G&;>Q1ZQ!sf'1ZQ!sQ'!#_$'!sQ+?B!#w~/?AO!$y{-]O1!sp&!#hY$>ffQ>3faO1fbQ?C!uP&?f6f?fBfSfTfUfVfXf\fcfdfgfhfqfuf}p+01Bp+01Tp+01Xp+01\OXpB212B!'W;0!u['\!u[+E!#Y^1\!#ym$fa!y~+aQ>3!,au&AQ?Efe!z'%ei383H20pB2138i393H19!s3$9i3:3H18!s3$:i3;3H17!s3$;i3<3H16!s3$<i3=3H15!s3$=i3>3H14!s3$>i3?3H1!$&8$?i3@3H12!s3$@i3A3H11!s3$Ai3B3H1!tP%Bi3C2H!tO%Ci3D2H!tN%Di3E2H!tM%Ei3F2H!tL%Fi3G2H!tK%Gi3H2H!tJ%Hi3I2H!tI%Ii3J2H!tH%Ji3K2H!tG%Ki3L2H!tF%!#k;$!#kqw!s+$T!x0,=uQ;^!#5S$!#5u'>3!,%\+=uf@!wb&!sa$!,Fb$Ui3M1YpB013M!$}?'!$~@9i3N1X!sQ$N!$|oAgi3O3Hin!sS$Oi3P1k!s1$Pi3Q1f!s1$QQ!$%6?!$?S$>8Q>:Q><Q>=!$?_k!#y\u>DQ>EO:Q>H!$r|/!#wZ1!&@O$Q;n!#wZ/!%~;$!#wZ@!$sA%Q:j!#o+/!%~3%!#~E5!%Nk%=p!$;K0\!#wRQ>LO2S?!#yL$!sm&?F!#pY9fx!#wEB!&OX'!sc&!s8%!$;K4y!#w<;!&O2%!sT&:U!#w<1;g!#w<Hfz!sj%>!%L~+;g!$HK-z!#w6&;g!s5'>@fzfFfOf_fy!#w,~!#w,2j!%Lo=fkO1Q:dO2S?GO!#@X&5Q?GO3S?HeQ?H!#w&/!'rb$S?I!#w&-?I!#w&4mQ=n!#w&0oQ=qQ=rQ=s!#w&@fw!#91'J!yL0J!yL;y!#v|>vQ=wQ=xQ=}Q>Q!xM'!#oR+=zQ!#vd/z!#ni'{!#mo0!s@$!#oG'=|Q1lQ={!#o?0!&'9%S?KeQ?K!#v7$f}!zp'!#v+,f~!#v%3!%vc'O2Q;v!#ul2!sD&Q!#uZ&;wQ1lQ;v!#uR6!,6P&S?LeQ?L!#uR2A!#uR/!#p{'!sI/B!wH+MQ!#q8-?M!#np&1Z!s3'S?N!t{1!s>$!#oY1?NO2Q1lQ?N!sg'!u#%!$'@%S?OeQ?OQ>_Q>`Q>aQ>bQ!#tM+D!wy2<G!wy0!%_O%!tc%!s3&S?P!tc1!s>$!#tM1?P!tc&P!x41<E!sj&QeQ?QQ>Q!%Rz'!vK+6|!v606|!v6-!s3&S?R!tQ1!s>$!v63R!tQ&R!v61!%S|%S?SeQ?SQ>QfV!tP1fW!tO/fW!tN,!s2&S?T!#t70W!tL6T!tL&T!tL0f!ud%S?UeQ?U!#OdY!#t1@>yQ!#s/5>sQ!#o<,!#rw$>tQ>u!#oP+zQ!#p;+!#p97>wQ>{!#nxQ!s+$7Ef7Q>}!%S;$!s8$>|f@!%Ru/!#o:&7Bf6Q7C!#nX5!#n<$!s1$?0!sd2!%~A'D!s?1O!#mq~!#mqD?9O1!#l8l!#mnd16Q1n!ta'K!#ms~!#ms0!#_b$!#ms71o!t\$8z!t\O!&'=`4|!$gWO!%X`D!#m`\6j!#m`%V!#jg1!saE7YQ!#mU$WQ4nQ!,3-'!uFE!#j'bK!#knl8z!#jwf7P!z<D!#jMg!'q}<B!#iko;!'w$$!w#g4p!#ik~!#ik9V!u0g6j!#ik~hfC!#ikF!#i>CW!#i>/4|!#i>Q!#i:~!'Mh&32!s+$!#i=$!#i4$!,w&$!#hP`!#hJ6@!'v=%?X!#hJ4?<Q!s=-!#h@':!#Hx'!sd'!#h@+d!sJ&8Q2Ef;f!&Wm$!#h,'<_!'O1$2!$Z,$;@!#gV$!#M~'C!#gX%YQ!s%%!#gX'!'wf$fA!#gX-<fKO2Q1lf>!#O=%CfDO2!,T0$!sc&64Q12f@!#gQ3?!#gQ0D!#gQ,E!'b7$!#gQ/BO2!'sM$!#gQ,B!t@$!#J6'Z!tJ$E!t3%?!t`$?Z!#i4$!#gK~!#gK7!#g?~5p!#g36Q!#g3$6xQ3qQ6!&G~%3qQ!%tv%!#fO+!,;h&Q1Z!sN+<TQ70Q6^!#f5/6]!#f5/Q!#f5$6u!#f5'ZQ;>Q6u!tL&!#f/2WfXf[f\fefifqf!sL$Hp+01Lp+01PO!%'i$!#f$,8g!'ue$;!#o5%>4!s<%fYO!#`l+!,{+$!,zy$3:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$!#cw~!#cw-<d!uw/<b!up+24O<i3R3HmupB213Ri3S3Hrb!s3$Si3T3Ha!s@%Ti3U5!'ID'3UO4O4Q3`eg02mD!|I%Q1!-H_0?!$=h'S?[!'&v$!sE,o!s@'\!#i{$Q?\!,~gt!+iH9!%/f+6c!#LH,=bf5Q!%/&$S?]!#KrB!%,rD!%,SD!+XfE!#<9<!&FXK!+s651!$2V%?[O2!,1|'!s9&\O2S?^!%_o%S?_!#J$'!#;mc!&FgR1Q6pf5O2S?`Q!,Q0$7O2S?a!s@$rf9O2S?b!#7y14!#zH&2f4!#7x%4Q!z='?\!+3K$S?c!#7c?!%,rO!s+$Af0Q5K!,{p8foQ1e!,{m%n!%,E_K!|1~1Q!{Z~!{Zg4~Q!-+rR?_Q?^O!'lI-1Q5T!%5h3!{9~!{92?`Q?aQ!zs$f;!zb&!-+3-?c!}6$!zt%1P!#?JA!zeZ[!ze~!ze%O4Q3aeO!#v3$ii3V3HcspB013V!%u/B!sY$Ui3W2W!$16$W!%tSBi3X2W!$1q$X!sREY2W!#HF$Y!sREZ2W!#Hx$Z!%v#Gn!sxE[2W1!sx$!'gwHUi3\2HR!sX$\!t+Bv!sLH!%wyI!sL$ji3]2P!#Kx$]!#{5D^2P!uR%^!t+Ci3_2Hc!sR$!'j?$0o").
Qed.

Lemma mod8_of : forall z k, 0 < k -> z mod k = 0 -> (8 | k) -> z mod 8 = 0.
Proof. intros z k Hk H D. apply Z.mod_divide; [lia|]. apply Z.mod_divide in H; [|lia]. exact (Z.divide_trans _ _ _ D H). Qed.

Lemma abeg_mod8 : forall c i, 1 <= c <= 31 -> p_abeg SB c i mod 8 = 0.
Proof.
  intros c i Hc. pose proof (geo_prb Σ m HA) as (_ & _ & P3). pose proof (ClassSize_range c Hc) as (_ & Hm).
  unfold p_abeg. apply Z.mod_divide; [lia|]. apply Z.divide_add_r; [apply Z.divide_add_r|].
  - apply Z.mod_divide in P3; [|lia]. apply (Z.divide_trans 8 (2 ^ 16)); [exists 8192; reflexivity | exact P3].
  - exists (c * 2 ^ 29). lia.
  - apply Z.divide_mul_r. apply Z.mod_divide in Hm; [|lia]. apply (Z.divide_trans 8 32); [exists 4; reflexivity | exact Hm].
Qed.

Lemma ac_slot_shad : forall c i st a n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st ->
  shad (p_abeg SB c i) <= a -> a + n <= shad (p_abeg SB c i) + ClassSize c / 8 -> disjoint_from W a n.
Proof.
  intros c i st a n Hc Hn H1 H2. pose proof (slot_geo c i st Hc Hn) as (S1 & S2 & S3 & S4 & S5).
  pose proof (abeg_mod8 c i Hc) as M1. pose proof (geo_prb Σ m HA) as (P1 & P2 & P3).
  pose proof (geo_grant Σ m HA (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (G1 & _ & G3 & _).
  assert (M2 : ClassSize c mod 8 = 0) by (apply (mod8_of _ 32 ltac:(lia) S5); exists 4; reflexivity).
  assert (E : shad (p_abeg SB c i + ClassSize c) = shad (p_abeg SB c i) + ClassSize c / 8).
  { unfold shad. apply Z.mod_divide in M1, M2; try (clear; lia). destruct M1 as [q1 E1]. destruct M2 as [q2 E2].
    rewrite E1, E2. replace (q1 * 8 + q2 * 8) with ((q1 + q2) * 8) by ring. rewrite !Z.div_mul by lia. lia. }
  apply (R_shad (p_abeg SB c i) (p_abeg SB c i + ClassSize c)); [exact M1 | rewrite Z.add_mod, M1, M2 by lia; reflexivity | | | exact H1 | rewrite E; exact H2 | |].
  - unfold rb in S1. lia.
  - pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _). unfold l_ACEIL, rtA_sp0, sp_window_hi, STACK_WIN, rb, kUserCap in *.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - intros f k Hin. destruct (sep_frame Σ m HA f k Hin) as (X & Y & _).
    pose proof (geo_apart Σ m HA 0 5 _ _ ltac:(lia) eq_refl eq_refl) as Ha. cbn [fst snd] in Ha. unfold apart, rb, kUserCap in *.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - pose proof (geo_apart Σ m HA 0 5 _ _ ltac:(lia) eq_refl eq_refl) as Ha. cbn [fst snd] in Ha. unfold apart, rb, kUserCap in *.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
Qed.

Lemma rz_facts : forall n, rz_size n mod 16 = 0 /\ 16 <= rz_size n.
Proof.
  intros n. unfold rz_size. pose proof (Z.pow_pos_nonneg 2 (rz_log n) ltac:(lia) ltac:(unfold rz_log; repeat destruct (_ <=? _); lia)).
  split; [rewrite Z.mul_comm; apply Z.mod_mul; lia | lia].
Qed.

Lemma slot_room : forall c n, 1 <= c <= 31 -> 0 <= n -> rz_size n + n <= ClassSize c ->
  rz_size n + ru8 n <= ClassSize c /\ rz_size n + 16 <= ClassSize c.
Proof.
  intros c n Hc Hn H. pose proof (ClassSize_range c Hc) as (Hcs & Hm). pose proof (rz_facts n) as (R1 & R2).
  assert (Hd : exists k, ClassSize c - rz_size n = 16 * k).
  { exists ((ClassSize c - rz_size n) / 16). pose proof (Z.div_mod (ClassSize c - rz_size n) 16 ltac:(lia)) as D.
    assert ((ClassSize c - rz_size n) mod 16 = 0); [|lia]. rewrite Zminus_mod. rewrite R1.
    replace (ClassSize c mod 16) with 0; [reflexivity|]. symmetry. (apply Z.mod_divide; [lia|]; apply Z.mod_divide in Hm; [|lia]; apply (Z.divide_trans 16 32); [exists 2; reflexivity | exact Hm]). }
  destruct Hd as [k Hk]. unfold ru8. split.
  - assert (8 * ((n + 7) / 8) <= 16 * k); [|lia]. assert ((n + 7) / 8 < 2 * k + 1); [|lia]. apply Z.div_lt_upper_bound; lia.
  - destruct (Z_le_dec n 0) as [Hz|Hz].
    + assert (n = 0) by lia. subst n. unfold rz_size, rz_log in *. cbn in *. lia.
    + lia.
Qed.

Lemma ushadow_len : forall n, 0 <= n -> Z.of_nat (length (ushadow n)) = ru8 n / 8.
Proof.
  intros n Hn. unfold ushadow, ru8. rewrite length_app, repeat_length. replace (8 * ((n + 7) / 8) / 8) with ((n + 7) / 8) by (rewrite Z.mul_comm, Z.div_mul; lia).
  destruct (Z.eqb_spec (n mod 8) 0) as [E|E]; cbn [length].
  - pose proof (Z.div_mod n 8 ltac:(lia)) as D. rewrite E in D. rewrite Nat.add_0_r, Z2Nat.id by (apply Z.div_pos; lia).
    replace (n + 7) with ((n / 8) * 8 + 7) by lia. rewrite Z.div_add_l by lia. change (7 / 8) with 0. lia.
  - pose proof (Z.div_mod n 8 ltac:(lia)) as D. pose proof (Z.mod_pos_bound n 8 ltac:(lia)) as B.
    rewrite Nat2Z.inj_add, Z2Nat.id by (apply Z.div_pos; lia). cbn [Z.of_nat Pos.of_succ_nat].
    replace (n + 7) with ((n / 8 + 1) * 8 + (n mod 8 - 1)) by lia. rewrite Z.div_add_l by lia. rewrite (Z.div_small (n mod 8 - 1) 8) by lia. lia.
Qed.

Lemma av_pchunk : forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk_avoid W SB c i st.
Proof.
  intros c i st Hc Hn. unfold pchunk_avoid. pose proof (slot_geo c i st Hc Hn) as (S1 & S2 & S3 & S4 & S5).
  assert (Hfit : forall n, st = CkAlloc n \/ st = CkQuar n -> rz_size n + n <= ClassSize c /\ 0 <= n).
  { intros n Hs. pose proof (geo_wf Σ m HA) as (_ & HR & _). destruct HR as (HR & _).
    pose proof (HR c Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10 & _).
    pose proof (proj1 (Forall_forall _ _) W10 _ (nth_error_In _ _ Hn)) as X. destruct Hs as [->| ->]; cbv beta iota in X; lia. }
  pose proof (abeg_mod8 c i Hc) as M1. apply Z.mod_divide in M1; [|lia]. destruct M1 as [a0 E1].
  apply Z.mod_divide in S5; [|lia]. destruct S5 as [s1 E4].
  assert (ES : ClassSize c / 8 = 4 * s1) by (rewrite E4; replace (s1 * 32) with ((4 * s1) * 8) by ring; apply Z.div_mul; lia).
  assert (EA : shad (p_abeg SB c i) = a0 + SHB) by (unfold shad; rewrite E1, Z.div_mul by lia; reflexivity).
  destruct st as [|n|n|].
  - apply (ac_slot_shad c i CkIdle); [exact Hc | exact Hn | lia | lia].
  - destruct (Hfit n (or_introl eq_refl)) as (F1 & F2). destruct (slot_room c n Hc F2 F1) as (R1 & R2). pose proof (rz_facts n) as (R3 & R4).
    pose proof (ushadow_len n F2) as U. rewrite length_app, Nat2Z.inj_add, farun_len, U.
    apply Z.mod_divide in R3; [|lia]. destruct R3 as [r1 E2]. set (u0 := (n + 7) / 8). assert (E3 : ru8 n = u0 * 8) by (unfold ru8, u0; ring).
    assert (ER : rz_size n / 8 = 2 * r1) by (rewrite E2; replace (r1 * 16) with ((2 * r1) * 8) by ring; apply Z.div_mul; lia).
    assert (EU : ru8 n / 8 = u0) by (rewrite E3; apply Z.div_mul; lia).
    split; [apply (ac_slot c i (CkAlloc n)); [exact Hc | exact Hn | lia | lia | intros n' E; injection E as <-; unfold p_ubeg; lia]|].
    split; [intros Hr; apply (ac_slot c i (CkAlloc n)); [exact Hc | exact Hn | lia | lia | intros n' E; injection E as <-; unfold p_ubeg; lia]|].
    split; [apply (ac_slot_shad c i (CkAlloc n)); [exact Hc | exact Hn | lia | rewrite ER, EU, ES, EA; lia]|].
    assert (EB : shad (p_abeg SB c i + rz_size n + ru8 n) = a0 + 2 * r1 + u0 + SHB).
    { unfold shad. rewrite E1, E2, E3. replace (a0 * 8 + r1 * 16 + u0 * 8) with ((a0 + 2 * r1 + u0) * 8) by ring. rewrite Z.div_mul by lia. reflexivity. }
    assert (EC : (ClassSize c - rz_size n - ru8 n) / 8 = 4 * s1 - 2 * r1 - u0).
    { rewrite E4, E2, E3. replace (s1 * 32 - r1 * 16 - u0 * 8) with ((4 * s1 - 2 * r1 - u0) * 8) by ring. apply Z.div_mul. lia. }
    apply (ac_slot_shad c i (CkAlloc n)); [exact Hc | exact Hn | rewrite EB, EA; lia | rewrite EB, EC, ES, EA; lia].
  - destruct (Hfit n (or_intror eq_refl)) as (F1 & F2). destruct (slot_room c n Hc F2 F1) as (R1 & R2). pose proof (rz_facts n) as (R3 & R4).
    rewrite !length_app, !Nat2Z.inj_add, !farun_len, fdrun_len.
    apply Z.mod_divide in R3; [|lia]. destruct R3 as [r1 E2]. set (u0 := (n + 7) / 8). assert (E3 : ru8 n = u0 * 8) by (unfold ru8, u0; ring).
    assert (ER : rz_size n / 8 = 2 * r1) by (rewrite E2; replace (r1 * 16) with ((2 * r1) * 8) by ring; apply Z.div_mul; lia).
    assert (EU : ru8 n / 8 = u0) by (rewrite E3; apply Z.div_mul; lia).
    assert (EC : (ClassSize c - rz_size n - ru8 n) / 8 = 4 * s1 - 2 * r1 - u0).
    { rewrite E4, E2, E3. replace (s1 * 32 - r1 * 16 - u0 * 8) with ((4 * s1 - 2 * r1 - u0) * 8) by ring. apply Z.div_mul. lia. }
    split; [apply (ac_slot c i (CkQuar n)); [exact Hc | exact Hn | lia | lia | intros n' E; discriminate E]|].
    split; [intros Hr; apply (ac_slot c i (CkQuar n)); [exact Hc | exact Hn | lia | lia | intros n' E; discriminate E]|].
    apply (ac_slot_shad c i (CkQuar n)); [exact Hc | exact Hn | lia | rewrite ER, EU, EC, ES, EA; lia].
  - apply (ac_slot_shad c i CkBatch); [exact Hc | exact Hn | lia | lia].
Qed.

Lemma map_geo : forall k s, nth_error (sec Σ) k = Some s ->
  64513 <= s_n s <= 0x8000000 /\ grant_ok L (s_mb s) (smsz (s_n s)) /\ apart (s_mb s) (smsz (s_n s)) (l_FSB L) 0xb09000
  /\ smsz (s_n s) mod 4096 = 0 /\ 6144 + ru8 (s_n s) <= smsz (s_n s).
Proof.
  intros k s Hk. pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
  pose proof (proj1 (Forall_forall _ _) HSF s (nth_error_In _ _ Hk)) as (Hn & G & _ & Hf & _).
  split; [exact Hn|]. split; [exact G|]. split; [exact Hf|]. split.
  - unfold smsz, pg_up. rewrite Z.add_mod by lia. rewrite Z.mod_mul by lia. reflexivity.
  - unfold smsz, pg_up, needed, rounded, ru8. rewrite (rz_size_big (s_n s)) by lia. rewrite Z.max_l by lia. rewrite Z.max_l by lia.
    assert (8 * ((s_n s + 7) / 8) + 2048 + 2048 <= (8 * ((s_n s + 7) / 8) + 2048 + 2048 + 4095) / 4096 * 4096); [|lia].
    pose proof (Z.mod_pos_bound (8 * ((s_n s + 7) / 8) + 2048 + 2048 + 4095) 4096 ltac:(lia)).
    pose proof (Z.div_mod (8 * ((s_n s + 7) / 8) + 2048 + 2048 + 4095) 4096 ltac:(lia)). lia.
Qed.

Lemma ac_map_shad : forall k s a n, nth_error (sec Σ) k = Some s ->
  shad (s_mb s) <= a -> a + n <= shad (s_mb s) + smsz (s_n s) / 8 -> disjoint_from W a n.
Proof.
  intros k s a n Hk H1 H2. destruct (map_geo k s Hk) as (Hn & (G1 & G2 & G3 & G4 & G5) & Hf & M2 & _).
  assert (M1 : s_mb s mod 8 = 0) by (apply (mod8_of _ 4096 ltac:(lia) G2); exists 512; reflexivity).
  assert (M3 : smsz (s_n s) mod 8 = 0) by (apply (mod8_of _ 4096 ltac:(lia) M2); exists 512; reflexivity).
  assert (E : shad (s_mb s + smsz (s_n s)) = shad (s_mb s) + smsz (s_n s) / 8).
  { unfold shad. apply Z.mod_divide in M1, M3; try (clear; lia). destruct M1 as [q1 E1]. destruct M3 as [q2 E2].
    rewrite E1, E2. replace (q1 * 8 + q2 * 8) with ((q1 + q2) * 8) by ring. rewrite !Z.div_mul by lia. lia. }
  apply (R_shad (s_mb s) (s_mb s + smsz (s_n s))); [exact M1 | rewrite Z.add_mod, M1, M3 by lia; reflexivity | lia | | exact H1 | rewrite E; exact H2 | |].
  - pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _). unfold l_ACEIL, rtA_sp0, sp_window_hi, STACK_WIN in *. lia.
  - intros f k' Hin. destruct (sep_frame Σ m HA f k' Hin) as (X & Y & _). unfold apart in Hf. lia.
  - unfold apart in Hf. lia.
Qed.

Lemma av_schunk : forall k s, nth_error (sec Σ) k = Some s -> schunk_avoid W s.
Proof.
  intros k s Hk. unfold schunk_avoid. destruct (map_geo k s Hk) as (Hn & (G1 & G2 & G3 & G4 & G5) & Hf & M2 & Hroom).
  assert (M1 : s_mb s mod 8 = 0) by (apply (mod8_of _ 4096 ltac:(lia) G2); exists 512; reflexivity).
  apply Z.mod_divide in M1; [|lia]. destruct M1 as [a0 E1]. apply Z.mod_divide in M2; [|lia]. destruct M2 as [q E2].
  set (u0 := (s_n s + 7) / 8). assert (E3 : ru8 (s_n s) = u0 * 8) by (unfold ru8, u0; ring).
  assert (Hu0 : 0 <= u0) by (apply Z.div_pos; lia).
  assert (EA : shad (s_mb s) = a0 + SHB) by (unfold shad; rewrite E1, Z.div_mul by lia; reflexivity).
  assert (EM : smsz (s_n s) / 8 = 512 * q) by (rewrite E2; replace (q * 4096) with ((512 * q) * 8) by ring; apply Z.div_mul; lia).
  assert (EU : ru8 (s_n s) / 8 = u0) by (rewrite E3; apply Z.div_mul; lia).
  assert (Eb : shad (s_mb s + 4096 + 2048) = a0 + 768 + SHB).
  { unfold shad. rewrite E1. replace (a0 * 8 + 4096 + 2048) with ((a0 + 768) * 8) by ring. rewrite Z.div_mul by lia. reflexivity. }
  assert (Ec : shad (s_mb s + 4096 + 2048 + ru8 (s_n s)) = a0 + 768 + u0 + SHB).
  { unfold shad. rewrite E1, E3. replace (a0 * 8 + 4096 + 2048 + u0 * 8) with ((a0 + 768 + u0) * 8) by ring. rewrite Z.div_mul by lia. reflexivity. }
  assert (Ed : (smsz (s_n s) - 4096 - 2048 - ru8 (s_n s)) / 8 = 512 * q - 768 - u0).
  { rewrite E2, E3. replace (q * 4096 - 4096 - 2048 - u0 * 8) with ((512 * q - 768 - u0) * 8) by ring. apply Z.div_mul. lia. }
  unfold s_ubeg in *.
  split; [apply (R_secmap k s); [exact Hk | lia | lia | intros _; unfold s_ubeg; lia]|].
  split; [apply (R_secmap k s); [exact Hk | lia | lia | intros _; unfold s_ubeg; lia]|].
  split; [apply (R_secmap k s); [exact Hk | lia | destruct (s_quar s); lia | intros Hq; rewrite Hq; unfold s_ubeg; lia]|].
  split; [apply (ac_map_shad k s); [exact Hk | lia | rewrite EM, EA; change ((4096 + 2048) / 8) with 768; lia]|].
  split; [apply (ac_map_shad k s); [exact Hk | rewrite Eb, EA; lia |]|].
  - destruct (s_quar s); [rewrite fdrun_len, EU | rewrite (ushadow_len (s_n s) ltac:(lia)), EU]; rewrite Eb, EM, EA; lia.
  - apply (ac_map_shad k s); [exact Hk | rewrite Ec, EA; lia | rewrite Ec, Ed, EM, EA; lia].
Qed.

Lemma av_sec : sec_avoid W Σ.
Proof.
  split; [apply ac_lits; vm_compute; reflexivity|]. pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & Hn & _).
  apply ac_PAB; lia.
Qed.

Lemma av_quar : quar_avoid W Σ.
Proof.
  split; [unfold qcacheT; apply ac_T; lia|]. split; [apply ac_lits; vm_compute; reflexivity|].
  pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & HQ & _). destruct HQ as (_ & _ & HB & _).
  apply Forall_forall. intros b Hb. destruct (proj1 (Forall_forall _ _) HB b Hb) as (i & Hi & ->).
  apply (ac_slot 24 i CkBatch); [lia | exact Hi | lia | change (ClassSize 24) with 8192; lia | intros n' E; discriminate E].
Qed.

Lemma av_dep : dep_avoid W L.
Proof. split; [apply ac_lits; vm_compute; reflexivity|]. split; [apply ac_DNB | apply ac_SSB]; lia. Qed.

Lemma av_ia : dsjl W ia_lits.
Proof. apply ac_lits. vm_compute. reflexivity. Qed.

Lemma av_static_shad : Forall (fun r => disjoint_from W (shad (fst r)) (shad (snd r - 1) + 1 - shad (fst r))) CS_ACC.
Proof.
  apply Forall_forall. intros r Hr.
  assert (Hlh : 0x10000 <= fst r /\ fst r < snd r /\ snd r <= 0x6265f8) by (unfold CS_ACC in Hr; repeat (destruct Hr as [Hr|Hr]; [subst r; cbn; lia|]); destruct Hr).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (_ & _ & _ & _ & G5).
  apply (R_shad 0x10000 SEGTOP_A); [reflexivity | reflexivity | lia | unfold SEGTOP_A; lia | | | |].
  - unfold shad. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
  - unfold shad, SEGTOP_A. lia.
  - intros f k Hin. destruct (sep_frame Σ m HA f k Hin) as (X & Y & _). unfold SEGTOP_A in *. lia.
  - unfold SEGTOP_A in *. lia.
Qed.

Lemma av_shadow : shadow_avoid W L.
Proof.
  split; [|exact av_static_shad].
  pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & X3). pose proof (rta_sp0_range Σ m HA) as (Y1 & Y2).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  assert (M1 : l_ACEIL L mod 8 = 0) by (unfold l_ACEIL, rtA_sp0, STACK_WIN in *; lia).
  apply (R_shad (l_ACEIL L) (2 ^ 47)).
  - exact M1.
  - reflexivity.
  - unfold l_ACEIL, rtA_sp0, SEGTOP_A, STACK_WIN in *. lia.
  - lia.
  - lia.
  - unfold shad. unfold l_ACEIL, rtA_sp0, STACK_WIN, USTACK_TOP in *. lia.
  - intros f k Hin. right. destruct (sep_frame Σ m HA f k Hin) as (S1 & S2 & S3). lia.
  - right. lia.
Qed.

Definition art_avoid_but_fs (W' : list ivl) (Σ' : rtsA) : Prop :=
  consts_avoid W' (lay Σ')
  /\ (forall c, 1 <= c <= 31 -> reg_avoid W' (l_SB (lay Σ')) c (pr Σ' c) /\ pclass_avoid W' (l_T (lay Σ')) c)
  /\ (forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ' c)) i = Some st -> pchunk_avoid W' (l_SB (lay Σ')) c i st)
  /\ (forall k s, nth_error (sec Σ') k = Some s -> schunk_avoid W' s)
  /\ sec_avoid W' Σ' /\ quar_avoid W' Σ' /\ dep_avoid W' (lay Σ') /\ dsjl W' ia_lits /\ shadow_avoid W' (lay Σ').

Theorem art_avoid_gen : art_avoid_but_fs W Σ.
Proof.
  split; [exact av_consts|]. split; [exact av_reg|]. split; [exact av_pchunk|]. split; [exact av_schunk|].
  split; [exact av_sec|]. split; [exact av_quar|]. split; [exact av_dep|]. split; [exact av_ia | exact av_shadow].
Qed.

End Comp.

Section CompFs.
Variables (Σ : rtsA) (m : mem) (W : list ivl).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).
Hypothesis R_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from CS_W a n -> disjoint_from W a n.
Hypothesis R_grant : forall b gn a n, In (b, gn) (startup_grants L) -> apart b gn (l_PRB L) 0x2000011000 -> apart b gn (l_FSB L) 0xb09000 ->
  b <= a -> a + n <= b + gn -> disjoint_from W a n.
Hypothesis R_shad : forall lo hi a n, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= lo -> hi <= 2 ^ 47 -> shad lo <= a -> a + n <= shad hi ->
  (forall f k, In (f, k) (frames Σ) -> hi <= f \/ f + fs_size k <= lo) -> disjoint_from W a n.
Hypothesis R_fsb : forall a n, l_FSB L <= a -> a + n <= l_FSB L + 0xb09000 ->
  (forall f k, In (f, k) (frames Σ) -> a + n <= f \/ f + fs_size k - 8 <= a) -> disjoint_from W a n.

#[local] Notation ac_T := (ac_T Σ m W HA R_grant).
#[local] Notation ac_DTV := (ac_DTV Σ m W HA R_grant).
#[local] Notation ac_lits := (ac_lits W R_img).

Lemma frame_apart : forall FSB c p c' p', (c = 0 \/ c = 2 \/ c = 1) -> (c' = 0 \/ c' = 2 \/ c' = 1) -> 0 <= p < NF c -> 0 <= p' < NF c' ->
  (c <> c' \/ p <> p') -> frame_addr FSB c p + fsz c <= frame_addr FSB c' p' \/ frame_addr FSB c' p' + fsz c' <= frame_addr FSB c p.
Proof.
  intros FSB c p c' p' Hc Hc' Hp Hp' Hne. unfold frame_addr, NF, fsz in *.
  destruct Hc as [ -> | [ -> | -> ] ]; destruct Hc' as [ -> | [ -> | -> ] ]; cbn in *; lia.
Qed.

Lemma fs_size_fsz : forall k, fs_size k = fsz (Z.of_nat k).
Proof. intros k. unfold fs_size, fsz. rewrite Z.shiftl_mul_pow2 by lia. ring. Qed.

Lemma nth_indep_Z : forall (l : list Z) n d d', (n < length l)%nat -> nth n l d = nth n l d'.
Proof. intros l n d d' H. apply nth_indep. exact H. Qed.

Lemma av_fs_cls : forall k, (k = 0 \/ k = 2 \/ k = 1)%nat -> fs_cls_avoid W (l_FSB L) (Z.of_nat k) (fs_of Σ k).
Proof.
  intros k Hk. pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (F0 & F2 & F4 & HFr & _).
  assert (Hwf : flags_ok (Z.of_nat k) (fss_flags (fs_of Σ k))) by (destruct Hk as [ -> | [ -> | -> ] ]; [exact (proj1 F0) | exact (proj1 F2) | exact (proj1 F4)]).
  destruct Hwf as [Hlen _].
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1) by (destruct Hk as [ -> | [ -> | -> ] ]; cbn; lia).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  assert (HFB : forall a n, l_FSB L <= a -> a + n <= l_FSB L + 0x9000 -> disjoint_from W a n).
  { intros a n H1 H2. apply R_fsb; [lia | lia|]. intros f k' Hin. destruct (sep_frame Σ m HA f k' Hin) as (X & _). left. lia. }
  unfold fs_cls_avoid. split; [apply HFB; destruct Hc as [ -> | [ -> | -> ] ]; lia|]. split.
  - apply HFB; [unfold fl_base, flags_off; destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia|].
    rewrite Hlen. unfold fl_base, flags_off, NF. destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia.
  - intros p Hp Hfl.
    assert (Hap : forall f k', In (f, k') (frames Σ) ->
              frame_addr (l_FSB L) (Z.of_nat k) p + fsz (Z.of_nat k) <= f \/ f + fs_size k' <= frame_addr (l_FSB L) (Z.of_nat k) p).
    { intros f k' Hin. destruct (proj1 (Forall_forall _ _) HFr (f, k') Hin) as (Hk' & p' & Hp' & Hf & Hb). cbn [fst snd] in *.
      rewrite fs_size_fsz, Hf.
      assert (Hne : Z.of_nat k <> Z.of_nat k' \/ p <> p').
      { destruct (Z.eq_dec (Z.of_nat k) (Z.of_nat k')) as [E|E]; [right|left; exact E]. intros ->. apply Nat2Z.inj in E. subst k'.
        rewrite (nth_indep_Z _ _ 0 1) in Hb by (apply Nat2Z.inj_lt; rewrite Hlen, Z2Nat.id by lia; lia). congruence. }
      assert (Hc' : Z.of_nat k' = 0 \/ Z.of_nat k' = 2 \/ Z.of_nat k' = 1) by (destruct Hk' as [ -> | [ -> | -> ] ]; cbn; lia).
      exact (frame_apart _ _ _ _ _ Hc Hc' Hp Hp' Hne). }
    pose proof (frame_addr_range (l_FSB L) (Z.of_nat k) p Hc Hp) as (R1 & R2). unfold kFakeStackSize in R2.
    split.
    + apply R_fsb; [lia | lia|]. intros f k' Hin. destruct (Hap f k' Hin) as [X|X]; [left; exact X | right; lia].
    + assert (M1 : frame_addr (l_FSB L) (Z.of_nat k) p mod 8 = 0).
      { unfold frame_addr, fsz. apply (mod8_of _ 64 ltac:(lia)); [|exists 8; reflexivity].
        apply Z.mod_divide in G2; [|lia]. apply Z.mod_divide; [lia|]. destruct G2 as [q Hq]. rewrite Hq.
        destruct Hc as [E|[E|E]]; rewrite E; cbn; [exists (q * 64 + 576 + p) | exists (q * 64 + 576 + 2 * 2 ^ 14 + 4 * p) | exists (q * 64 + 576 + 1 * 2 ^ 14 + 2 * p)]; lia. }
      assert (M2 : fsz (Z.of_nat k) mod 8 = 0) by (unfold fsz; destruct Hc as [ -> | [ -> | -> ] ]; reflexivity).
      apply Z.mod_divide in M1; [|lia]. destruct M1 as [a0 E1]. apply Z.mod_divide in M2; [|lia]. destruct M2 as [b0 E2].
      apply (R_shad (frame_addr (l_FSB L) (Z.of_nat k) p) (frame_addr (l_FSB L) (Z.of_nat k) p + fsz (Z.of_nat k)));
        [rewrite E1; apply Z.mod_mul; lia | rewrite E1, E2, <- Z.mul_add_distr_r; apply Z.mod_mul; lia | lia | | lia | | exact Hap].
      * pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _). unfold l_ACEIL, rtA_sp0, sp_window_hi, STACK_WIN in *. lia.
      * unfold shad. rewrite E1, E2, <- Z.mul_add_distr_r, !Z.div_mul by lia. lia.
Qed.

Lemma av_fs : fs_avoid W Σ.
Proof.
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & _).
  unfold fs_avoid. split.
  { apply R_fsb; [lia | lia|]. intros f k' Hin. destruct (sep_frame Σ m HA f k' Hin) as (X & _). left. lia. }
  split; [exact (av_fs_cls 0%nat ltac:(lia))|]. split; [exact (av_fs_cls 2%nat ltac:(lia))|]. split; [exact (av_fs_cls 1%nat ltac:(lia))|].
  split; [apply ac_lits; vm_compute; reflexivity|]. split; [apply ac_DTV; lia|]. split; [apply ac_T; lia|].
  pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (_ & _ & _ & HFr & HND & _).
  apply Forall_forall. intros [f k] Hin. cbn [fst snd].
  destruct (proj1 (Forall_forall _ _) HFr (f, k) Hin) as (Hk & p & Hp & Hf & _). cbn [fst snd] in *.
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1) by (destruct Hk as [ -> | [ -> | -> ] ]; cbn; lia).
  pose proof (frame_addr_range (l_FSB L) (Z.of_nat k) p Hc Hp) as (R1 & R2). unfold kFakeStackSize in R2. rewrite fs_size_fsz, Hf.
  assert (Hfz : 8 <= fsz (Z.of_nat k)) by (unfold fsz; destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia).
  apply R_fsb; [lia | lia|]. intros f' k' Hin'.
  destruct (proj1 (Forall_forall _ _) HFr (f', k') Hin') as (Hk' & p' & Hp' & Hf' & _). cbn [fst snd] in *.
  assert (Hc' : Z.of_nat k' = 0 \/ Z.of_nat k' = 2 \/ Z.of_nat k' = 1) by (destruct Hk' as [ -> | [ -> | -> ] ]; cbn; lia).
  rewrite fs_size_fsz, Hf'.
  destruct (Z.eq_dec (Z.of_nat k) (Z.of_nat k')) as [Ek|Ek]; [destruct (Z.eq_dec p p') as [Ep|Ep]|].
  - right. rewrite <- Ek, <- Ep. lia.
  - destruct (frame_apart (l_FSB L) _ _ _ _ Hc Hc' Hp Hp' (or_intror Ep)) as [X|X]; [left | right]; rewrite <- Ek in *; lia.
  - destruct (frame_apart (l_FSB L) _ _ _ _ Hc Hc' Hp Hp' (or_introl Ek)) as [X|X]; [left | right]; lia.
Qed.

End CompFs.

Theorem art_avoid_client : forall Σ m sp, ART_A Σ m -> rtA_sp0 Σ - STACK_WIN <= sp -> art_avoid (W_client Σ sp) Σ.
Proof.
  intros Σ m sp HA Hsp.
  destruct (art_avoid_gen Σ m (W_client Σ sp) HA (ac_img Σ m sp HA Hsp) (ac_grant Σ m sp HA Hsp)
              (fun lo hi a n H1 H2 H3 H4 H5 H6 H7 _ => ac_shad Σ m sp HA Hsp lo hi a n H1 H2 H3 H4 H5 H6 H7)
              (ac_prb Σ m sp HA Hsp) (ac_secmap Σ m sp HA Hsp)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  pose proof (av_fs Σ m (W_client Σ sp) HA (ac_img Σ m sp HA Hsp) (ac_grant Σ m sp HA Hsp) (ac_shad Σ m sp HA Hsp) (ac_fsb Σ m sp HA Hsp)) as A10.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
  split; [exact A7|]. split; [exact A10|]. split; [exact A8 | exact A9].
Qed.

Theorem ART_client_frame : forall Σ (m m' : mem) (sp : Z), ART_A Σ m -> rtA_sp0 Σ - STACK_WIN <= sp ->
  (forall a : word, ~ aclient (live Σ) (frames Σ) sp (bv_unsigned a) -> m' a = m a) -> wmono bsegs m m' -> ART_A Σ m'.
Proof.
  intros Σ m m' sp HA Hsp H WM. apply (ART_transport (W_client Σ sp) Σ m m' HA (munch_client Σ sp m m' H) WM).
  exact (art_avoid_client Σ m sp HA Hsp).
Qed.
