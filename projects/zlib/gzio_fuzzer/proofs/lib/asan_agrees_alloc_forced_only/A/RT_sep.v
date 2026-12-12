(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/A/RT_sep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 78 of its 729 lines of code are new or changed and 71 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_sep.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface R_sizeclass R_cache_defs R_prim_defs R_thread R_m2s
  R_poison R_setshadow R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame
  RT_trans RT_facts0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_sep () := KReplay.lz_vm "#$]TI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface=client_static!tK,4Init5Logic3and!tHv9in_ranges!uKuCLIENT_STATICC!uK8not!uIuR!tB+!t%h3Lib5Frame7outside!u%k6RT_rep4CS_W!xc82ex00C46Stdlib5Lists4List2In!sW29Datatypes4prod00K!sFA1C5!s}&6ZArith6BinInt1Z2le!sB>t!tw9or00!u9:q!tZ/!|]62!sD=8positive!sKI1!sKG3!v7=list!t8/!sF81!{087f_equal!sC86eq_ind!x7+!vt&:!s,%_dec;Z_lt_le_de!~]36Specif7sumbool!~bm6RT_sep;not_!{?&K!xJ;1K!xJ;1I!uL'9micromega:ZM!s1';!uZ%!tu$!y84!vy30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!}+,!su35eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZ8!ut35!t~I3!sqF3!x:<8B!sJ&C!{'@CZ!sT$Checker_sou!xo?!}\%K!sFA1!t@A=!t@0C!{_<4find!#6\?!#4]89False_!sc0!~70x!~Q:3a!z|%!#3-92!#8R75!t<$!#4hs7geo_prb!#?$nstate5l_PRB!s}t3lay!s{t4l_SB!#=F;3add!sC=pow!sC<6modulo!t~otrans9reg_avoid!v%t2pr!t}t<pclass!u$z3l_T!{{r6geo_wf!{zurt!s}w9layout_ok!t%t7regs!u&w7live!t#w6sec!u#xquar!y'xf!w#x9budge!z-o<R_depot_defs8!s1%!z1v3dep!w'ul_DNB!s}wSS!s}u7l_ACEIL!x$x3d_n!t#x5d_t!#W1p!v'%dep_inv!t#t8rt_coun!u%u6reg_wfI!z,tregst!#]Xp!t#$4reg0!#@U<of_natC!#KY;length!tdt2ca!szk;R_sizeclass8MaxCountI35stdpp4base5NoDup00!u\<3ap!#4Ft4r_fl!#If+!#]4$7ListDef6Forall00!y_t4ck!y^z_stI!#QqB!#_t79nth_error!zF=to_nat!#RyC1K!vNy1!#52tca_init!#RGA2!vq<3na!x6w7r_muser!#6rtkUserCa!#=xukUMap!#Nf<mul!#3Sv9ClassSize!uHur_mfa!#:;tkFaCap!#Vc74Tru!#Vbm!vG/7rz!s3$!t&x!wK$ID!t&w6needed!t%w?!yR+!#sE$!t2i!#py+=disjoint_from!u8nprim!#Cy$rinfo!t$w6RIS_of!t%w2!|cm6Shadow4shad!tyxrb!#5$=ax!sC=div!sC=su!s}44Znat5Nat2Z9is_nonneg!#db59SatDivModCZ_mod!sP&!sW'!tA;>pow_pos!sNC:pow!sJ&K!#f[?!#oz/!#k^D5Psatz06!sOK!#to<3nat!sEC1!t5K5!sOK7!v+N!tL7!#rB+3!sD@!#okE3!sIE7!#jl=N!wt8!sg25!ueN3!#Cty2C:!#3'iRT_sep4Comp8slot_geo!#=mtp_abeg!s~wubeg!v'w<live_in_slot!{pK4!yT>3Pol!$$O>1Z!z|8!#ui5!$'`<6eq_dec!#rp78!$$2$_!#L1=divid!$+J<:mod_!sJ%!#w;E7!sn<<!sj%_mul!t\>!sL'trans!sL<8mul_comm!snDad!ur?7add_mo!#;ok!ya&9geo_gra!#Zfu5l_PA!#alwTCX!s}wDTV!s}wF!#cju>startup!x%%s!t-t8!s~$!#hom6Layout?K_LOW_SHADOW_!#x'l!t,&@K_HIGH!t-'hi!v7oiface8SEGTOP_A!}_<Amul!#C^1!tSj9RT_facts07rta_sp0C4ELinuxProcessSemantics?!s<25State<sp_window_l!#<1t7rtA!tb`hi!#@iD4!}Wwsp!$+Fl!#LA$3SHB!$;r24Zdiv:Zminus_mod!$7p';setoid_ring<Ring_polynom!uj&!#a#+!sP/!$<i%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3K!#Yi<!ui9!sl0>mk_monpol_list!#OD<op!#^E=eq!#P`<7quotrem!xFE3Mon00!sNFPol!xl:!sN2eq!sLE:norm!xg%!u:=div_mul!sG<5max!#@3>div_po!#AD>ax_spec!#R{Bdiv!#6Cx!#Hi+fram!$PCl!#B-&sep_!t$$!#9qs7fs!#a:o!#D0-apart!wZ6;ZifyClasses;rew_iff_rev!#I72Peano2l!siC5mkre!yt4!#Y4,6inj_l!#Ebu!uW&!#Vv:fs!sC>snd!|@Bo!sG==mod_pos_b!$BR?:comparison!$BX=!sL/2!vCi3Lib9LiaTuning9zify_don!#MWF6!#R5v4ac_T".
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
  ltac2:(KReplay.run1z (kr_t_RT_sep ()) [] "#&_Sp%1p%2p%3p%4p'2g0000S10g000Nf0O1g001mS11g002HS12g003cS13f1O2g005BS14Q!s=$5[S15f1O2O1Q14g0076S16g008NS17f2O2O1f0Q12Q13f3O2Q!s_$Q15f4O2!t7$9bS18Q10!s%$!s/+1g00:<S19g00:SS1:!s?%O2S1;g00;3S1<!s9%f1f0O4S1=Q13O3S1>!sc%;SS1?f1f7!u$$;oS1@f7f0O2O2O2i202hipB0120O2i212lo!s4$1!tn$6Q17f6!u1$1!te2Q!t-$Q!t%$9O2Q1@f9!s|'!sv'!sV19Q1;Q!t{+2f0O4!tx$!sm&2f:!sm%:!sm1!tW,:!vb'!sv74!sv34f<!sv%<!sv'!s\65f1!s\15f=!s\%=!x:$2!tL,>!tL'!sh17f3!sh18f@!sh%@!xH$2g00<KS1Ag00<eS1B!sd/g00=?S1Cg00=]S1DQ!s%1g00>BS1EQ!s%&DQ!s23!sR+Eg00>gS1FO1O1O1S1GO1S1H!s2%I!s;'J!s/%!s$3S1KQ1CQ!tN4!t=-EQ1JO1S1LO1S1MO1S1N!sl5OO4S1P!v:,9f5O4S1QO3!vT'Qg00?LS1R!u|/!tJ1!ua2!s//D!s8-G!tC'SO1!s$=S1T!t+:!uY8!srBUO4S1VQ!u4?D!u47!tF5E!s%1DQ!x#'!s$KS1W!tGX!s%%H!sm,X!sz/Y!s/'Z!t<3[O4S1\!uq4[!v|7E!tD1!s85!zN+]O1S1^!t:1!tF1_O4S1`g00?lS1aQ1;O1S1bO3S1cO3S1dO3S1eO3!}],B!#4\&!|w%!zL-:f6O4S1fO3g00@LS1g!sH$0!s+$!#6U%Q10f0f0i221pi231zn2001122000120123123i241epB0124S1h!t20;f7O4S1if0O6!tQ$0Q1Of7O3Q!t<=1!t27!t,'j!t,0<f8O4S1kf1!t,,Kf<O3!s3,=!uU%iS1l!s8%!s+$1Q1?f0fG!#4H$Gf;!#52$!to'<!v`/IO2O1pB1000i252HxpB1125!#8e&1Q1?Q1KfF!sr%Ff:!sr1;O3Q!tJ&O!tJ+Q1KfI!sW%I!#75$!t>,JO2O1S1m!t5-!s\-H!s\%HQ1O!#6L%AES1nfI!#4`6!y{/LO1S1o!yj7p!sm%lS1q!t_$Q1pO2!t=$p!us$2Q!s?%J!s?/J!u%/K!u%%rf0Q1@fKQ!sy&BLS1sQ17!w<$pfLg00CgS1tQ!#8D0!sE%O4S1uQ1u!#5s+u!#3`B!u^/oO1S1v!uS5w!~u=!sT6xO4S1y!tFLDQ!#8J$zO1S1{!ss3|!wY:!sO4}O4S1~!tDIEQ!t<$20!sk221!t<9!sO52O4S23!uZLNO1S24!sk35!t<:!sO46O4S27!t<'!#8{'!#69L!#6y228O4S29!sf328!wm@EQ!#7s&!su3:O4S2;!su4:!wF=!#7d1!s;%!#9-%S2<!t/3=!s3/>O4S2?!wC@EQ!sY1@!{$:!s81!tF,S2AO1S2BO!tV2CO4S2D!#=DEEQ!sc%S2E!sf/F!tu4!sE0GO4S2H!uPB!sb,A!tm1O1S2I!xp7!s/8DQ1]!sd3!#CR1S2KO4S2L!{NFEQ!sc5M!xmF!tZ%!#=E3S2!#D9,S2OO4S2P!x`C!sY0QQ1_O4S2RQ1bO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3g00DAS2a!#6X$O2!#6e/7O3ep-!tg%ag00D[S2bO1g00EGS2cQ!s3'gQ10f1O2S2dg00FES2eQ1!#O}$FcS2fg00GGS2g!s;'H2S2hg00HQS2iQ2ig00I1S2jg00IQS2kQ!sQ&Q2hQ!sG$Q!sB$J5S2l!#J,$J`!tc$FO2S2mg00KCS2ng00KjS2o!sA$pO2S2pO4g00LMS2qO7S2rg00LmS2sQ2iO1Q2f!t7:MOS2t!sB7Q!tj9Q!te$Q!tH&KO2g00N3S2uQ2mO4Q!tK%vg00NZ!se7f3O6S2wO7Q!th+!tL:vQ2rO7O8O8g00O>!sK,jO2S2xg00O`f0f2Q2ag00PRS2yg00Q2S2z!#?b$!s6%Rf0f2O2Q2zO3dg00R>!vt%R]f1O3O4S2{i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__p!s4%:!yX'@f!w]%!#@C+1O2f2!s7/!s3$@f2!sN$O2!#B<$!s++129!s+$:!#?6$MQ1OO2fMf1f4O4i2;7__arith!ta$;O6i2<1l!tR$<f0O!t2%pfKO2Q1nfLQ1w!#@Q'!s3'?Q1wfL!#@j,M!s?/M!#@j-NO2O1S2|!tZ%N!sN$g00S;S2}!sL,O!sL%~fJg00SZS30!~G'!#UI4=Q15O3S31!#V/'Q!v,%Q!#V/2!#E:&pQ!sv,!#Tb2Q1p!#UA$5!#Sy&Q1pfP!sx%P!#V:2wg00T4S32!sl5Q1wO4S33!tl&4!ss,O!ss%O!ur$O2Q!#CH'33Q33!#3P'3!#?;4xQ1|O4S35!s@4}Q21O4S36!#<h32Q25O4S37!s@46Q1OO4S38!#>;528O4S3!#>U4:Q2:O4S3:!s@4>Q2@O4S3!#>:4CQ2FO4S3<!s@4GQ2IO4S3=!s@4KQ2MO4S3>!s@4OQ2QO4S3?!#7t$3@O3S3AO3S3BO3S3CO3S3DO3S3EO3S3FO3S3GO3S3HO3S3IO3S3JO3Q!#7`$33O2O3Q34e!t+$aQ2bO1Q!#7H%Q2dQ!#77%!#5I9!#5,AmQ2n!#53&wO2S3K!#5'&3LQ!#6K@!t$BpQ!#5z/3M!#5XB3MQ3L!#5X$Q2xQ2{!#4N$!#4B$!#49$!#41$!t{$@f0!}v,pf1!#3q+p!#3q,w!#3q8f0fPf1f4O3!#3V%4!s$$1O2i2=2l0!t6$=!#3_'wfN!#3_$OQ1x!#3F'!s3'?Q1x!~k$!s?'P!s?/P!#3_-QO2O1S3N!#3_$Q!sN&!#MF$wQ1xfRg00TOS3O!#MF&uQ1y!#=N+yQ2`O3!}C,1y!sE3_!yN+1yO2O3!sC/17O3!y[~!y[%xO2S3P!xd+Q!y[`3K!y[2R!y[DRQ3Q!y[Q!wr'w!y[/w!y[-x!y[<S!y[06i2>2l!#;`$>!yS+x!#89$nfRQ1|!y:+!s3'?Q1|fR!yS-S!s?/S!yS/T!yS%S!yS%T!sN%!#:/-U!sG%TfPQ!#:&7!#9t,W!uS%W!#9t8S3UQ1x!#9w?x!#9w3xfV!s{%Vf0O2S3V!#9z-|Q!#9u'35!#9d%W!s`,U!s`%U!uJ$O2Q!{f+33Q35!#9d+5Q3J!{f/35!sE3I!#66+5!{f&3W!{[~!{[%|O2S3X!zd+Y!{[aP!{[2Z!{[DZQ3Y!{[Q!yz'x!{[/x!{[-|!{[<V!{[%S3[!#6;4?2l!xb%?!{f+|fT!{f%UQ1}!{M+!s3'?Q1}!zw$!s?'V!s?/V!{f/W!{E%\!{f%W!sN&!#6;$|Q1}fXQ!#66/~!#5R+~!#66$!sE,y!sE3_!#6U/~!sE3^!#6U+~!ym%!sE/!#6W~!#6W'}O2S3]!y'+^!yzaX!yz2_!yzD_Q3^!yzQ!x6'|!yz/|!yz-}!yz<Y!#6W2@2l!#g7$@!yo+}!#4t$nfXQ21!yV+!s3'?Q21fX!yo-Y!s?/Y!yo/Z!yo%`!yo%Z!sN%!#6W-[!sG%afV!#6WC]!uS%]!#6W:bQ1}!#6W?}!#6W3}f\!s{%\!#6W$c!#6W,21!#6W,6!#6W%d!s`,[!s`%[!uJ$!#6W26!#68+6!#6W$!sE,5!sE3I!#6v/6!sE3H!#6v+6!|/+3d!{|~!{|$21O2S3e!{,+f!{|a]!{|2g!{|DgQ3f!{|P!zC'1}!{|/}!{|,!wp%!{|8\!#6x&h!#6x4A2l4!t9$A!|/'21fZ!|/%[Q2!{n,!s3'?Q22!{@$!s?'\!s?/\!|//]!{f%i!|/%]!sN&sQ17Q21Q22f^!#6x/2!#5s+23!#6x4!sE2_!sE0~!sE3^!z6/23!sE3]!z6+23!z6'!sG/!#7A~!#7A&22O2S3j!yL+k!zCae!zC2l!zCDlQ3k!zCQ!xW'1!zC-21!zC-2!zC<_!#7A2B2l!#ta$B!z8+2!#5^$nf^Q25!yw+!s3'?Q25f^!z8-_!s?/_!z8/`!z8%m!z8%`!sN%!#7A-a!sG%nf\!#7ACc!uS%c!#7A:oQ22!#7A>22!#7A222fb!s{%b!#7A$p!#7A-5!#7A,7!#7A%q!s`,a!s`%a!uJ$!#7A27!#6[+7!#7A5!sE1I!sE06!sE3H!#7`/7!sE3G!#7`+7!|P-3q!|E~!|E%5O2S3r!{N+s!|Eaj!|E2t!|EDtQ3s!|EQ!zd'2!|E/2!|E-5!|E<b!#7b&u!#7b4C2l6!t9$C!|P+5f`!|P%aQ26!|7+!s3'?Q26!{a$!s?'b!s?/b!|P/c!|/%v!|P%c!sN&!#7b$5Q26fd!#7b0!y3,27!#7b5!sE1!#7b3!sE1^!sE/23!sE3]!#8%/7!sE3\!#8%+!zW-!sI/!#8'~!#8''6O2S3w!ym+x!zdar!zd2y!zdDyQ3x!zdQ!xx'5!zd/5!zd-6!zd<e!zd'z!#8-+D2l7!t1$D!z\+6fc!#7-1dO2O1f_!#7'Cf!tS%f!#im926!#7$?6!#7$36fe!sx%e!#im2O!#6},8!#6}%{!s],d!s]%d!$/{%!#6}08!#5x+8!#6}5!sE1!#6}3!sE1H!sE07!sE3G!#7D/8!sE3F!#7D+8!{k03{!#we+!{cp3w!za2|!{XD!#u$9w!#R<MOO2!t?+}!#v+D3|Q3}!{|G!s+$!#tU'!xh$0!{{$f!xm$1!xm'!y-+!|4+!s?%!|45!#tU+?Q1KfeO2!|D$LO4!#8#2!|C,i2E1s!$:B%E00021112<!s'$!s[$E!#8L+!sLDB!sLHA!sLH@!sLH?!sLH>!sLH=!sLH<!sLH5f<f0f1O7i2F1H!s9$F!s?&>f0f5O!#4e$Ff0O1!s]$!s0-i2G1!sl%G!#5+$!#3p$fQ!$AA$A!#:r&VQ1i!}G+1iQ1dO!$=~,DO!$L?%!sS+kO!$@6-h!s:$!#4m%f=f9O4S3~!$@h-Uf9!sX0j!sX0>f:O4S40!$@;-Tf>O!$@;'Tf?O!$>j'T!#64&?f0!$>i+=!{F%!t='!sc$r!{7-!$?|1T!$>m'f<!s`1=!t8,U!t8+Q1T!#|d$@fK!$?|2LO!$A<$!$?y3T!$>I$@fJQ1!#a2%!#`U$TQ1UfK!#?w/1V!wE,V!#`U5!sE1!#?w2!sE2!#?w2!sE2]!sE07!sE3\!#7Q-1V!sE3[!#aZ+V!#7Q-!sK/!#@@^!$-4\TO2!#7z/!#7>MU!#7>'O7S41!#7>'41!#?vG!x^'0!x^%0!x^+!s?'1O!#7-&U!#6m/!#?u$Lf1O2!#6U%6!~9-1!~9'!s:&@f0f7!~M?!~H5k!~%&!~H+\Q3!#fr+3~Q1cO!~H-F!~H1\Q40O!~H2\!}n,?f;O4S42!~H/[!$IM$!~H/!sX-@f<O4S43!~H/Wf@O!~H+WfA!}6,W!v{+f0!}5,?!}f/[!sc%!u6'MO!$KX'!~T7W!}H+f>!sl1!#3f,[!xA-W!$/X$@fM!~T&2|!~H7WfL!sM%LQ1[!~H/WQ1[fM!~H1\!|8,\!~H6!sE1!~H4!sE1!~H4!sE1!~H4!sE1\!t'0V!sE3[O!~g/\!sE3Z!~g,\!~g1!sM/!~i~!~i>W!~i][O2S44!~l-5!~l,5!~lNW!~l-[!~l/W!~l-[!~l6N!~l6@!~l6Bf0f9!~lP40!~M&!~l+`Q4!$@~+42Q1b!|\/H!~l1`Q4!xI$!~l/`!~:,Af=O4!~i/_!#<:$!~i/!sU-Bf>O4!~f/[fBO!~f+[fC!}H7f0!}G,A!}x/_!sc$2~!~Z=[!}Z+f@!s`1!#3x,_!x/-[!$8+'!#>02P!#>0:[!$/h$@fNQ1_!sZ%nfOQ28O!$/t+!s3%?Q28!$/t1!s?-PO2Q!$/e+!s?%!#3W$[Q28fR!#3W/29!x0+29!#Wr5!sE1!#Wr3!sE1!#Wr3!sE1!#3W2!sE2!#3W2!sE2[!sE0\!sE3ZO!#Xw-9!sE3Y!#Xw+9!#3v2!sO/!$I&0!#Y$|8O2S46!#O5&47!#PNZ!t??44!#Q\048Q!$GLF48Q47!#PFT@f!uM'9!{8,!$Ex1[!#YW,!sQ$:!#PL@@fS!{r$!$2c%4!#5//!$Ek'28!$2]+!|<-R!{{/!$2]0!s?-SO2Q!$2N+!s?$2}Q!$2?,3UQ28!#Yh?8!#Yh38fVO2Q!$1U/28!#Yb,9!#Yb$4;!sW,!$1U'28!ty$!{Q+33Q3!{2,39!#Yb5!sE1!#Yb3!sE1!#Yb3!sE1G!sE08!sE3F!|u/39!sE3E!#Z%+!|u2Q4;!#=`Y!|'F!{l@6!{l2<!{gD<!{gJ!t,$9!x/&1O2S4=!x?,2O2S4>Q!{I9Q!$274!sy$=!{:-!$21'2:!zy+!s3'?Q2:!$211!s?-!z;$!$1z'!s?%!#iD$8Q2:!$1z12;!#5V+;!#8P5!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1Z!t'09!sE3Y!zx/2;!sE3X!#8o+;!#8o4!sQ/!#jp~!#jp':O2S4?!zr+@!{iC!{<I@!#jCP!tS$AQ!{<%4>!#7_%!s<$BO!$3[<7!#{@+!sx$!$C-'2:!$3U,!{;,X!zz/!$3U1!s?,YO2Q!$3F,:!#7O%!$37+3bQ2:!#7O?:!#7O3:f\O2Q!$2M0:!#7O,:!#7O%C!sW,!$2M+:!#7O4:!#5d+:!#7O5!sE1!#7O3!sE1!#7O3!sE1!#7O3!sE1F!sE09!sE3E!{t/3:!sE3D!#7n+:!#N]34C!#7pZ@!#7p`?!#7p1D!{ZDD!{ZN4A!xP&1O2S4E!x`,2O2S4FQ!{Z9Q!$3/4!sy$?!{[-!$3%+>O!$3%,>!{B&>!$3%2!s?,!z\$!$2r+>!#7p+:Q2>!$2r2?!#4U+?!#7p5!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1Y!sE0;!sE3X!{A/2?!sE3W!#87+?!#876!sS/!#89~!#89'>O2S4G!{;+H!#89C!{]HH!#89P>O2Q!{Z%4F!#86%>O!$4M>!#832!$Db'2>!$4G,@O!$4G,@!{=&@!$4G2!s?,_O2Q!$48,@!#83%!$4%+3oQ2>!#83?>!#833>fbO2Q!$3?0@!#83,;!#83%I!sW,!$3?+@!#834!#>w+3;!#835!sE1!#833!sE1!#833!sE1!#833!sE1!#833!sE1E!sE0:!sE3D!|7/3;!sE3C!#8R+!#AH5Q4I!|$~!|$%@O2S4J!|$+K!#94`G!#941L!|UDLQ4K!|UQ!{0'>!$,,->!#RT,@!|c9Q!$4a4!t%$!$E?+@!$4[,CO!$4[,C!tA&C!$4[2!s?,!{e$!$4L+C!#9<+@Q2C!$4L2D!#5X+D!#9<5!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1X!sE0?!sE3W!|J/2D!sE3V!#9[+D!#9[8!sU/!#9]~!#9]'CO2S4M!{d+N!|[aJ!|[2O!|[DOQ4N!|[Q!{#'@!|[/@!|[-C!|[;z!#:9/!$GZ+C!$Ew$nfdQ2F!|:+!s3'?Q2Ffd!|S-e!s?/eO!#fC,f!#iS&@ff!sK%!$7O-g!sD$b!$7OCi!u@%i!$7O:C!#;/?C!#;/3Cfh!sx%h!$7O12F!#;5,<!#;5%P!s],g!s]%g!uA$!#;52<!#8d+<!#;55!sE1!#;53!sE1!#;53!sE1!#;53!sE1!#;53!sE1!#;53!sE1D!sE0;!sE3C!~0/3<!sE3B!#;T+<!#Uv74P!}y~!}y%FO2S4Q!}&+R!}yaM!}y2S!}yDSQ4R!}yQ!|M'C!}y/C!}y-F!#E;;h!$y38!t0$!$I:+F!$@|$nfgQ2G!}o+!s3'?Q2G!}D$!s?'h!s?/h!~0/i!~0,i!sK&!#;i$FQ2Gfj!#9_,uQ2H!#7d+H!#;i5!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1W!sE0D!sE3V!|~/2H!sE3U!#<0+H!#<0:!sW/!#<2~!#<2'GO2S4T!|@+U!}7aQ!}72V!}7DVQ4U!}7Q!{T'F!}7/F!}7-G!}7<k!$\s0!t$$!$Ke+G!#:\$nfjQ2I!|n+!s3'?Q2Ifj!}/-k!s?/k!}//l!}/,l!sK%!#<9-m!sD$h!#<9Co!uG%o!#<9:G!#<9?G!#<93Gfn!sx%n!#<92I!#<9,!%9%%4W!s],m!s]%m!uA$!#<92=!#9I+=!#<95!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1C!sE0<!sE3B!~X/3=!sE3A!#<X+=!#Z?94!%#U~!~I%IO2S4!%#U'4!%#U`4T!~I2!%#UC4ZQ4!%#UP!|n+G!~I/G!~I-I!~I<n!%6g:H2l!t6%H!~W+Ifl!~W%mQ2K!~>+!s3'?Q2K!}k$!s?'n!s?/n!~W/o!~W,o!sK&!#<`$IQ2Kfp!#:V,uQ2L!#8:+L!#<`5!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1V!sE0H!sE3U!}M/2L!sE3T!#=#+L!#=#<!sY/!#=%~!#=%'KO2S4[!|g+\!}^a!%'914]!}^D]Q4\!}^Q!{u'I!}^/I!}^-K!}^<q!$rv2I2l!$0U$I!}V+K!#;R$nfpQ2M!}=+!s3'?Q2Mfp!}V-q!s?/q!}V/r!}V,r!sK%!#=/-s!sD$n!#=/Cu!uM%u!#=/:K!#=/?K!#=/3Kft!sx%t!#=/2M!#=/,>!#=/%^!s],s!s]%s!uA$!#=/2>!zv+3>!#=/5!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1B!sE0=!sE3A!#3#-3>!sE3@!#=N+>!#^2;4^!~p~!~p%MO2S4_!}y+`!~pa[!~p2a!~pDaQ4`!~pQ!}7'K!~p/!%Z+,!zp%!~p8t!#=P:J3l1!%M:$J!~y+Mfr!~y%sQ2O!~`+!s3'?Q2O!~5$!s?'t!s?/t!~y/u!~y,u!sK&!#=Q$MQ2Ofv!#;G,uQ2P!#8b+P!#=Q5!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1U!sE0L!sE3T!}o/2P!sE3S!#=p+P!#=p>!s[/!#=r~!#=r'OO2S4b!}1+c!~$a_!~$2d!~$DdQ4c!~$Q!|>'M!~$/M!~$-O!~$<w!#=r2K3l1!%Q_$K!}x+O!#<>$nfvQ2Q!}_+!s3'?Q2Qfv!}x-w!s?/w!}x/x!}x,x!sK%!#=s-y!sD$t!#=sC{!uN%{!#=s:O!#=s?O!#=s3Ofz!sx%z!#=s2Q!#=s,?!#=s%e!s],y!s]%y!uA$!#=s2!$+-+3?!#=s5!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1A!sE0>!sE3@!#3I-3?!sE21b!#>:+?!#`<=4e!#3:~!s2$QO2S4f!~C+g!#3:`b!#3:1h!#3:ChQ4g!#3:P!}X'O!#3:-O!#3:,Q!#3:;z!#><:L3l1!|J%L!#3B'Qf!%cP+2QQ1_fy!x`,1uQ2R!#8/+R!#=?5!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1T!sE0P!sE3S!};/2R!sE2!};-2R!#=^@!s]0!$]H|4f!|M2i!}DD!$]=9!%-eN_!%-e+4j!$]EEiQ4j!%-eWQ!%-e2!$eL%!|}'!}x+!s?%!}x5!$]?+?Q1[fzO2!~0$[!$]?1!}y$!%'0CK!sLHJ!sLHI!sLHH!sLHD!sLH!%0f~!%0f~!%0f~!%0f@B!$qL5Df0f;!$qLP3Q1bO3g00TiQ1mf0n010!s#%i2M3Hin!sY$M!tc%1!sC'21100!s3%!sF01!sF11!sFk!$oQ$Mf1f0O2!v;$!sN%12!s/&!u}-!&[h$2i2N1x!sQ112N!sQ11!sw7!sL%i2O2H!us%O!tKNNo").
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
  ltac2:(KReplay.run1z (kr_t_RT_sep ()) [] "#/cap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g001mS11g00;SS12g00=?S13g00>gS14O1f0O2S15Q12f0Q!s?%BS16Q!s%,4O1O1S17O1S18O1S19O1S1:O2S1;O2S1<g00UFp,2Σp,1mp,2HAO3Q11Q!t>$V]g00X4S1=!sI$!ss%>g00YIQ!s:0?O2S1@!s^+Z_S1AQ1AQ1?g00[<S1B!tn%=]S1C!te+DQ13!tu$C!s+'!sB,EO1S1FO1S1GO1S1HO1S1IO2S1JO2!s]$C!s%@!se$KO1S1LO1S1M!s{%NO1!s$'S1OO1S1PO2!tv$>!szF!s%%6!s2:!s%2!t+$Q!t8%RO1S1S!s2%T!s,%U!tX,!s$=S1VO2S1WO2S1Xg00<eS1YQ!y0$[YS1ZQ1?Q1BQ!vf&!u_$[O2S1\O2S1]g00R]S1^O3S1_O2S1`O2!wh$@Q1`Q!yn$\9S1ap,1WQ1?f3g00]TS1b!xF$f3O2S1cO4g00^hS1dp,1Wg00`F!xh1ef3O3O!z?$!s~&Q1XQ1_!s/$!t&+7Q!s}'7O2O4Q!su%Q1ef7!sd'XQ1_g00a[!zL3g00c1!t@&!u,%dH!tR1f!s=%ecS1g!sO0g<!s50hU!s50im!s50kF!s50l]!s50n8g00oVS1h!s=&g010k!tV1ig012B!s:1jg013Y!s:1kO4!s{%;oS1lQ1Ag0152Q!t%+O1Q1DO2Q1\!wx&!sJ&6K!sJ13!~H-9!yM+2!y&-!ze/!|g&mO1S1nO1S1oO1O2!t0$g017f!t&/g019?!s4'2!s$3S1pO2S1q!xR1<!xR+<O2S1r!xU0<!xU'fQ!s^&!wp,p!sn1@!sn+@!yB2@!sk'!sb30Q1<g01:YS1sf1!sf+1O2S1tO2pB1000i201cpB1120S1u!s^%g00<KS1vQ1lf0!vP$4!v`%lQ1:f0!v=%Yg01<1Q1tg01=JO3!su%!sp%!tM+!#5R&1>`S1wg01?@S1x!t1$1?`S1y!ta-zO2!w%$A4f!ww&1g01BQS1{!sW%BfS1|!s~$zg01CCS1}Q1tO1O3O2g01DYS1~!sE$!tN%1Q12Q1^f0O2S20!uB&wQ1xg01E:S21g01FRS22!v8+2O2O1S23O2!xr'Yg01GhS24Q2!xn%HJS25Q21Q23g01HhS26f0O1O3g01IHS27Q!s~$IjO2S28O3O2i211ipB0121Q1zO3O2!wA'!vJ-Yg00PRS29g01KB!|Z,L[O3S2:!uI$Yg00EGS2;Q10O1Q!vZ'0O2g00?lS2<!s?$!wP$120!t2%!x?'1M;S2=!v3'!x@%f!w'$2f1Q1:!ue&Q!u`&Q!u['f1O3Q28O3g00:<S2>!tY$wf2O1Q!wS&!tV&3O2Q1}Q1c!wW$!x},!u_'1!ue&!uD'Q2;!t9&!wG,0O2O1Q2<!s?$!u?1!|t+2?!|#1D!sd+D!|#2D!|#$1Q1uQ2?f1fGfFO2Q1sfG!sY+G!~I&!yD+g01MZS2!||,HO2S2AO1S2B!vL$Q2Bg01O3S2C!sb+Y!uH$Z!sA%PMS2DO2Q1^!#>q+1QdS2Eg01RAS2FfHO1!zH%!w&$2Q!t-%G!z5%S2HQ!t:%1Q1lQ2BQ1AQ2HQ!s^%!t~6S_S2I!sj&J!tr&Jg01U6S2K!tr5JQ!tm2Q2E!y$$EO1S2L!tg&10Q1}!s{&M!tg%Q!t+%1Q!}F$Q2M!s4&!}&1!|x0!uV&!vj'IO2S2NO1S2O!|q-!z23OQ!|b'!z7$O2!|K&2M!u$&~!sM$1Q21p-0f0g01VNS2P!sB$5!v8'Ag01VjS2Qf0!#DA%2RQ2FfJ!#3a$YQ10fJg01XFg01Yb!t?$1S2S!}W%S2TQ2TQ2Pi222sti231nn0112200040010123!s'$00!tm$2Q2GO3!vl$H!#9`&:O2S2UO!#8w3!vV&!{$+IQ2N!zw0I!#7x&!xS&Q!zN-J!#4R$V!xW&VQ!zF7!sU,KO2S2WO1S2X!xf72FfK!zK3!sT$Y!zK'ZQ2X!zK,X!zK$Z!s^&!zK3Q2I!se&[!tm&[Q!zA7[!tY8!z92!sn$\!z9'[!z90\!z9TLO2S2]O1S2^!v_%_!z<:^!z<;\!z<9Q!z72!y|%M!y|-MQ!yl,`Q2`Q2P!yaCY!ya&ZQ!yV>!x\-!uP%a!xP:LO1Q2_O2S2bQ2a!x;,a!x;$b!sI&!x;8!s~$c!x;&c!x;8c!x;G!sn$d!x;'c!x;0d!x;TMO2S2eO1S2f!#3N=f!x8;d!x8ON!x8-N!x8-gQ2g!x8F^!x8&b!x88!t8$!~f+MQ2e!~f0M!~f'!~76N!#;q$!x_8O!~12!sZ'OO2S2hO1S2i!~='j!yU$!s:$k!y0,k!y0$j!sr&!y08!sY$l!y0&l!y08l!y0G!sn$m!y0'l!y00m!y0TPO2S2nO1S2o!~E%p!y3:o!y3;m!y3OQ!y3-Q!y3-qQ2q!y3Fi!y3&j!y3=!xA'PO1Q2pO2S2r!wx$!uZ$s!wx,s!wx$r!sQ&!wx8!sY$t!wx&t!wx8t!wxG!sn$u!wx't!wx0u!wxTQO2S2vO1S2w!~&>w!wu;u!wuOR!wu-R!wu-xQ2x!wuFo!wu&r!wu6!t6$!~$+QQ2v!~$0Q!~$'!x>'R!}Y:RO2S2y!u~$!v}$@Q!s4%!xV'!~_,SO2S2zO1!xg$!sz$S!#=`2zO1S2{!~I'|!sJ&!y38!sQ$}!y3&}!y38}!y3G!sn$~!u4'}!y30~!y3TTO2S30O1S3!v/$S32!y6931!y6;~!y6OU!y6-U!y6,33Q33!y6F{!y6&|!y6;!x-$30!wz/TO1Q3!t3$4!s5&!we7!uz%5!we%35!we735!weF!sn%6!we&!sw%!we'36!weTUO2S37O1S38!}r=38!wb:36!wbOV!wb-V!wb-9Q39!wbE31!wb%34!wb4!t4$!}p+UQ37!}p0U!}p'!}30VO2S3:!x7/V!}323:!}{,!u4&!xF5!su'WO2S3;O1S3<!xR&<!xR8<!xRG!sn$=!xR'<!xR0=!xRTXO2S3>O1S3?!}9%@!xU:?!xU;=!xUOY!xU-Y!xU-AQ3A!}9F2!uu&B!}A&!wa$W!wa/3B!w\'!xv7!}&/!uk$C!wV&C!wV8C!wVG!sn$D!wV'C!wV0D!wVTYO2S3EO1S3F!}&>F!wS;D!wSOZ!wS-Z!wS-GQ3G!}&F?!wK/XO1Q3@!w>4!t>$!}4+YQ3E!}40YO!#Rh2!|C,Z!zN%H!wh&H!#:S7!sU,[O2S3IO1S3J!w|G!sP$K!w|'!#XH/3K!w|T\O2S3LO1S3M!u+%N!x#:M!x#;K!x#O]!x#-]!x#-OQ3O!|TI!uu$P!x//[!|T0P!|T8!wB3!ui%Q!w6G!sP$R!w6'Q!w60R!w6T]O2S3SO1S3T!|4>T!w3;R!w3O^!w3-^!w3-UQ3U!|4FM!w'/\O1Q3N!vv2!t<$!|2+]Q3S!|20]O!#P42!{[,^O!#P4:!wE1!sV'_O2S3VO1S3W!xO'IQ3!#<j%!wV+W!wVT`O2S3XO1S3Y!wV>Y!wV;W!wVOa!wV-a!wV-ZQ3Z!{cI!uw$[!w^/_!{c0[!{c6g01[=f`f_O!#9@-3Q1MO1S3\Q2Ff`!tg%2!s2&!sD$!zb$]!v-'!x-&!sE%3\!w|&!sx/!sp%a!sp-aO1Q!sh6a!sh/!yX1b!w]+b!#jP1b!#6m/!t:%c!t:-c!t:9d!t:/g00T4S3^!t?-e!t?+eO2S3_O4S3`!tE-eO3S3aQ3^g01\aS3bp,1Wg01^?S3cg01_YQ1?O1S3d!sg%e!$#}08!#~X'3f!ub%!sh+a4S3g!tQ$O2S3h!{4$_O1S3iO3S3j!sO,bKS3k!#g\$c_S3l!sZ&!xm&e!#Cc2_O1O2S3mO1S3nO2S3oO!#tk$e6S3p!#k^$eSS3qg01f0S3rQ2@!s\$Q3oO!y-%KO1S3s!yS$3S3tO2p,5R_prbQ3eQ3fg01fMS3uQ!t3%v!ye$^Q!t<%wg01g2S3x!#Ej-fO2S3yO1S3z!~P$S3{!s['z!x0%1^!s?&|!s4&!#\A0hO2S3}O1S3~!sN$!#tV,000S40Q3xQ2Ffg!x]&S4!#=+'!s;$!t3+!sC%2!t3-Ffi!s[&!s{33g01gcS44Q1DQ1IO2S45Q1l!s_$DO2S46!sm'IO2!s?'J!sl37!sK'!sY$8Q2Pg01hKS49!s}%f1O3pB0000i242Ha!~K$4S4:Q!sS$!sd'!s~/!sF$;Q3xQ1?Q1!uH$<!sN'?!ua+!s?%=!s4']O2S4>!tj1?Q!uS&[O2S4@Q!uH,[!uH,!sm$A!s_1B!tk&!u;&[!u;,!u5'C!sH'=!u,1D!wp$!#8U+mO2S4EO1S4F!xp%4G!tR&4FO2Q!x~0!s\,oO2S4HO1S4I!x~8Jp-0!s%+!#8Y&!s%,g00?LS4Kg00D[S4Lg01hoS4Mg01i[S4N!#z6$jDS4O!s1&mS4PQ4Pg01kLS4!$2E$4RO2S4SQ!sV'kkS4T!s1%lTS4U!t:$3Q1NO1S4VO2Q!st$Q4PQ!sg$2S4WO3!s;'QO2S4XO3S4YO3g01m=S4ZO2Q2<Q4L!#9n$;!s0$g01miS4[!s\$!s+,g00EgS4\Q10f5O2S4]f6g01nGS4^!#|k$4f2!sW'!sL$6O2S4_f6Q!sG+S4`O4f1!sL04O2S4af3!sL,O4S4bg00FES4c!s:$g00FcS4dg00GGS4e!s;'H2S4fg00HQS4gQ4gg00I1S4hg00MOS4iQ!sQ&Q4fQ!sG$Q!sB$IQS4j!sB:J5S4k!ue%KjS4lQ10!~2&mg00N3S4ng00J`S4o!wE$KO2S4pO4g00LMS4qO7S4rg00NZS4s!t27f8O6S4tO7S4ug00LmS4vQ4gO1Q4d!sV7Q!u=9Q!u89Q!u3$Q!u-%1^O2S4wQ4nQ!t|&nO2S4xO4Q!tw%yQ!tr:9O6S4zO7S4{Q!tmw!tb/!}W$|!tb+}!tb;:O6S4~O7S50!tbD!tK@!tE%4O2S51!tV-!$5#%2S52!t['53Q!wc}!$2y&S54!tT-6!s<+5!tT&!v-;;O6S56O7S57!tt,!tF?!ud$g01neS58!s7$!s+%2g01oHS59!tk-DO2S5:g01okS5;Q1HO1O3S5<O3g020IS5=!sS,4VO2S5>Q55O3O3!u+&O8!s$'g00O>!te,hO2S5?g00O`f0f2g00DAS5@Q29g00Q2S5AO2S5BQ1Y!s9&Rf0f2O2Q5AO3dg00R!$0V$^f1O3O4S5Ci254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#H=$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__p!sz%>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%A!#9<@!#Eb'f4O2f6O2S5D!#H+&^!s6%Ef8O2S5F!s=,5O2S5Gf:O2S5HQ12f3f!{Q$I!#Hf,4O1f6O2f=O2S5JQ12f5Q1AQ1Af6Q1J!#D%$4Vf7!#IU$!#;@-!s+8128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q12fo!$+]$5KQ12Q2@Q4HO1S5LQ2CO2S5MQ12Q4IQ2KO2S5N!sJ$Ffo!#H\%S5O!sC$!s8%5LfoQ1?Q1>f;fDfTfjfnO?i2B7__arith!xp$Bi2C7__sat33!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$Ei2F!s7&6!s7$Fi2G!s7&7!s7$Gi2H!s7&8!s7$Hi2I!s7&9!s7$Ii2J!s7%40!s7$Ji2K4cstr!s4$!ut$1>Q3eO2eQ3vQ3wQ3{Q40Q41Q43Q45Q47Q4:Q4;Q4<Q4?Q4@Q4BQ4CQ4DQ4GQ!#?zBQ4KQ4Lg020lS5P!#?;$Q4SQ4XO3S5QQ4M!s:'XQ4SO3Q4ZO2S5R!#>b6Q4bQ!#=2%!#5p;u!#6:C!#9RC!#88a!#5</1Q5<O3S5S!#59&PO2S5TO3S5UQ4n!sM'5!sE'VO2S5VO3S5W!#7/'!#8ZW56!ttB2Q4n!tD'!{o$X!#9v'YO!#8&J!ua/SQ!#7E$5>Q52O3O3!t+&3fO2O3!uc$W!#7M3Q5?Q5C!#6B$!#66$!#6,$!#5}$!#5u$!#5m$!#5e$!#5]$!#5U$!#5M$!#5E$!#5=$!#55G5DQ5FQ5H!{`$AQ1Af3!#4,$!$SK%f5!wM$O2Q11f=!#4U%!$BM%!sX&!sL&!#4b+6!sE$3f!sg%7!x6&Z!#4t~!#zz$!#6V&oO2S5[Q5MQ5NQ!#4L1Q1>foQ1?!#4L%ffnO?!#4A$!#46$!#4'$!#3x$!#3m$!#3b$!#3W$!#3L$!#3A$!#39,A!#S;$O2Q1WO2eQ10Q2!xm$!#8>0!vT%f2!v`&S5\!#\t422Q1c!sR$3Q!$H]%21XS5]!$Jt$O3S5^g0230f4f3Q5]f2O1f1f0O5S5_!#:L&lQ1?!#9i$`g024MS5a!s8$f3O3S5b!x<$!u/&5bQ2Ff!$M7%AQ5`!#TA-4O2O1S5c!xo&Q12Q5cQ2!#m[&!#ZB&4!#^1+!#Su%4!#\/0!s$%S5d!to05O2S5eQ!tj%5f4O3S5fO2S5g!tm-fQ2Ff5!tm+e!tm/5!tm%h!tm/h!tm55!tm45!tm5S5iQ1v!x<'cQ3dflO2S5j!xF$g025eS5kQ1?f6!tz$4S5l!{k+5l!w4%mQ5jO2!$&I&!u\%7O2!uY&7f6O3O2S5n!uV-!s@$8f7O3Q2Ff8!u_'!sb%8!$&b$!uf'8!uf%o!uf/o!uf58!uf48!uf7p!tT39f8!tT%9!tT19!tT19!tT%q!sl%r!tW'q!tW59!tW49!tW3S5s!w=3pO2S5t!|]%!w8%:!ti$4S5u!w8,u!#BT$vQ5t!w8,!uA+;f:!uA%;!uA1;!uA1;!#g4&S5w!u0&2@Q1rO1!uC5<!uC4<!uC5x!sl-!t2&=!#iz$CO2S5y!sx0=!sx4=!sx1S5z!v;3tO2S5{!v;/>f=f<O4S5|!v;,|f<O2S5}Q5{!v;,!tb-?!tb-~!tb0@!tb4@!tb260g027=fAf@f!tL$O5S6!#gF$!s\%!wJ'Af@O3Q2Qf?!sz$!t|%!s\$O4!#lz'1[!sH,!zM+!s8%f?!$$K$AO!#`i'!u/$!z}%62!tA6BfA!tA%@!tA-B!tX$4O3S6!tD1@!tD4@O1f@!tD%B!tD-@O2S64!tE%5!wX3yO2S66!wX/C!tV$4S67!wX+67fAO2S68Q66!wX'!u11DfC!u1%B!u1-DfCfB!u1%9!u10C!u14CO1fC!u1%E!u1-CO2S6!#9d$6;!si0DO1O2S6<!sl0DO1fD!sl%F!sl-DO2S6=O2S6>!uu3}O2S6?!uu/GfFfEO4S6@!uu,@fEO2S6AQ6?!}d-!tV$!t6$S6B!tV0GO1fG!tV%I!tV-GO2S6!uI$D!sU0HO1fH!sU%J!su%E!sX&HO2S6F!u'2p+01BO2S6G!u-/KfJfIO4S6H!u-,HfIO2S6IQ6G!#3l/2QfJO1fJ!tB%L!tB%J!tB&KO2S6Kg00TOS6L!tG3!v#$M!tG/NfMfLO4S6N!tG,NfLO2S6OQ6MO2S6PQ3u!#u,3!st+!#bH$6RO!v1%^Q1wQ6!$>l$!#kj/p+01FO2S6SO1S6T!#w?%!sX$6T!#e_2!s\0H!#wo'!#CL0!#kY$p+01G!#3,'!sh$!s;+O2Q!#kQ0p+01I!#kT7!#Mv04Q1D!#a,$6UQ46!sl$!#h{$B!s@,V!#g;16W!#i'/3\!#i'36X!#k:/!sh0!sF$Y!#OA5!#iE/p+01OO2S6ZO1S6[!vd0[!#iE;p+01QO2S6\O1S6]!vj6!#Hx;4KQ4LQ5PQ4X!#P00!#h9'!s%%RO1S6^O1S6_O1S6`O2S6a!#PS%!#PP8!#h/2!#g6%3O2S6bf4!#g\,6cf4!sJ'af2!s@/d!#gv$!s7'!#QKC!#`=9!#_H86O6S6e!#_;EQ!#Nq+6f!#P7[4r!tW;7O6S6g!t#]yQ4t!sd]!#fHKC!$~`,6hO2S6i!v5+jQ4zO7S6k!#R-O!#Q}$1Q!#bz$5:Q5;Q1MO1O3S6lO3S6mQ6l!#R1%<!t:+n!#R2_!#Q~O1f4Q1;!#;U'3\!z~%of6O2S6pQ11Q5Gf8!#;v+^f4O2S6qf:!#6n'2Ef4!~j$S6r!s-$Q1JO2S6s!#QcW!#QW;2@Q!~^%t!%$$K!s%V7O1S6uO1!s$[S6v!v7%6]!#a%$6w!u3$F!#4r$!#a+$!vW$!#R6%ZO!sR%!sG+6tfZfWf\fefuO<!#SeXi2L!#`9%1!s7$Li2M!s7&2!s7$M!#T//2EfN!x$%!x,+!#;z/6S!#;k$x!#;k/x!#;k8GO2S6yO1S6z!#8,/z!#;k?IO2S6{O1S6|!#;q?H!#;q6H!#;q9J!#;qD6UQ6WQ6XQ!#:ZHPO2S6}O1S6!$&F$S70!uV'~!#:]?RO2S71O1S72!#}#673!#jiB!s%4!#:x$!#:r+!#:o1PQ6`O1S74O1S75O1S76O1S77O2S78!sZ076O2S79!#}=&28^S7:!s1%9GS7;!s1&hS7<!#r;&7=!sb'5O2S7>O3S7?!s{14O2S7@!s:&6aQ4YO3!s$'Q!#}P8!#<B6!#<H,9O2S7Af<!#;u+!#<T-!#}S+!sY-;O2S7B!sY0!s2-!#}b-!sa4:O2S7C!#~<-!sm03!sY6<O2S7Df7!sM-5!sA&8O2S7EO4O4!#={E!#9OJ!#:U%!t&$FQ6lO3S7G!#9G4!#hRe!#x'+!#K8$7HQ5!#ea%!sA,K!sA%I!tEtLO2S7JQ7HO3g02:FS7KQ51!t5g!t/&GO2S7L!#i=+6vO2S7M!u?m7JQ7I!w]&!#i`-5Q7GO3Q7L!#yn'!#@swm!wo-FO2S7N!#?R&7O!#C::>O6O7S7P!#BT~!yP'mO1S7QO2S7R!tg+S!tg;?!tg%T!tg~!tg%7O2S7U!t_+V!t_;@!t_%W!t_w!$&:/EO2S7!#Hx&!t\;AO6!#q'Q1!~&$S7Y!z]65<O3!#qD+7X!$%X7!#q9fi2N4__x!sR%Ni2O4__x!sZ%Oi2P4__x!sb%Pi2Q5__x1!#QK$Qi2R!s5$!$$J$Ri2S!s5$!$$K$S!#G8T!s%;!#A_&7!#Fi$7Z!#Ab,!sC$f<f2O2!#9-$[!#]8'f:f=O2f!w#$\Q12f=!#3d%]!s\+=O!t&$1Af6Q2Ef;!t/&^O2f>O2O2S7!#nZ'\f:O2fAO2S7`!#H`+<O2S7afCO2S7b!s=,;O2S7cf!yL$!#mS&!#EL&;O2fG!u0+9!u+%e!tU&;!#t?-<O!$%{H!#I`T!#tE-N!s+$O!s+$P!s+$Q!s+$R!s+$S!#J8?p+01RQ1!#KW%2@Q!#BF$fQ!#HY&72Q2K!sD&F!#Bk$!#HV%2QfYO1Q2@Q3IO1Q!$X9%!#b3$[fZO3f[!sd$!s\+7f!t<&?fY!#\p%[fZfYO4f<f>fFfKfOf]fffv!#IE$I!#I6X!#I'$!#Hx-i2T1!sI%TQ6PeO3i2U2_H!{4$Ui2V2Y!$0o$Vf1f0O2n200100!$RE$!s/$0!|>%Ti2W2Y!|+%W!sREX2Y!|g%X!sR?212T!tX'Y2S!tX%Y!t+EZ2S!tX%Z!sRE[2S!tX%[!sR+1!tX9i2\3Hn'!sS$\i2]3Hc!s3%]i2^2!s?&^i2_2i!s2%_i2`2!sJ&`O5Q3^Q3jQ3t!$NT+hQ3i!$-RA!#JgC!$Gp%S7g!#JB%4I!$HN<qO2S7hO1S7i!#JM7j!#4oA!#J;2!$Gk%Q4T!s+$!$Ga'!#RqF!%S`%S7k!#RG/7l!s/'m!#D#$nQ4WO3S7oQ4XO3O3S7p!#I_;!$0M~!$0MM!$@oD!$?CO!#<+02!#<#&5Q6lO3O3Q7M!#<+5!$-7~!$-7B5IQ!$;F27ZO2Q6vO!$;?~!$;?%q!#7[/!{T$!#{O$S7rQ12Q7i!#7^,fq!$;9&7s!s@$!s8%7qfq!$;9%=fFfVflfp!$,k_!#6t/!}R$>Q3h!$:2D!~^A7gQ!}j>!#hs-!$9g0S7t!#R|7!#gy04!#R28\Q10f2O2S7u!sI1!#h5ZrQ6e!#fD^!#g&^}!#g&_zQ!#iO/!#e9$S7v!#e<~!#e<,!#CC%2O2f4O2Q11Q6qf!%&S&2Q1^f3O2!#e=%f:Q12f3!$88&!#dulS7w!$7Q0qO2Q!|x+13Q7lO1S7xO2Q!|q4!|k&p!#boZ!|i:AQ2Efe!#bY>3y!#9S$y!#bY-7yO1S7z!#b\2fgO2S7{O1S7|!#bY-7|!#bY;fiO2S7}O1S7~!#bV;fh!#bS2fh!#bP5fj!#bMofpO2S80O1S8!#y4$S8!t='81!#>x<rO2S83O1S84!#>x685!#>rJ!#`K'!#`_$6^O2S86!s:'W!$G^$87!#`^Kaf2Q4]!#4N-`!$^40!#^Vk52!#^K$88!#pl589!#3JY7O!#t4~4nQ!$X@'S8:!ucB5!#]B+7xO!$ZN&O7S8;!tnC!#tp-!w-W!$JK,7XQ5VO3S8!v{,=!#VxO!s+/1Q88O3S8>Q7MO3Q55O3S8?Q4nQ!t,+!#Aju!#UW;!#4K&1!#4K2!#7s'6O2f7!#7s&Q12f4!wR%!#7{,7O2S8@!#v%,1Af4!$IY,5Z!s@-!$IA$2Ef6!#UW$8A!#Bg%!t4%Af8!$J+%!#Bup!#v['!#3;$B!$<k%2Q2Ffr!#S-'!s2%8BQ1>Q84frQ1?f<f>fGfWfiO=!#8cj!s+$T!v1&3hQ3iO!$IM35\Q5^Q5_Q!$FP$5gQ!$Dl/gQ1?flO2S8C!#5m-!s8$DO1O2Q!$Dj&5mQ8CO!$3`$5nQ!$Br$5rQ!$AL/!su$pO2S8E!#6u$!$A>&5vQ8E!sd'wQ!$?d$5yQ!$>u/!sd$tO2S8F!t[/!s8$GO1S8HO2Q!$>{&5}Q8F!sx'~Q60Q61Q!$<Y$63Q!$;C/!s~$yO2S8I!s~/!s8$JO1S8KO2Q!$;I&68Q8I!s~&69Q!$:%$6<Q!$9F/!sx$}O2S8L!sx/!s8$MO1S8NO2Q!$9L&6AQ8L!sx'BQ!$8_$6EQ!$8;/gQ1?p!$8;%8O!#ue1!s;$P!wU$!$8A&6IQ8O!s{'JQ6Kg02:mp+01EfNO2g00AlS8Q!#_@$!s='3S8Rg005BS8SQ8!$6u$!sJ/FfOO3S8TQ8SQ8TO1!tn,!&&,&Q2Ep+01G!}'$O2S8U!#`/$8VQ2IQ6yO1S8W!$8}'PfOfNO4S8X!}p+8XfNO2Q8VO!$?B,!sy$fPO3S8Yg00@iS8Z!s=&HQ1!%u5$!$Q46tO1fR!$Q4&Q5]!%U}$!%,e$!t}'f!#4=$S8[!$LL'2fS!%+Z$!sL$!s:%3fT!$HU$3!v4$!uf-f3!uc&Q2@!%q'$!$VQ%5c!#^r%!$AU05fV!$AU$!%LS$!v$%5fVfU!$D{$!#6&$QfVO1fV!#34$6!tB%!w3:P!w3+\!w3&]!#|-$!t%%7fXfWO4S8^!w',^fWO2Q8]!#5W%12V!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]pB012`!#d&0!wJ$!t#$!wT&!%to:2Q6{O1fQ!wU/P!wU5p+01J!uG+_!vR%!s;$fR!w[3p+01KfS!w^$!s2$!wa3!s;$!ss+`!$%[1KO2S8aO1S8b!wy'!sG1LO2S8cO1S8d!x87p+01MfU!x;%T!x;,!s>&fT!x>1UO1fUO!#d,&!%cT$!$B2'!u'2O!yi'!x>%e!$<}$!t++OfWfVO4S8f!xA,f!yC$8e!$,C2ZO1O2S8g!#Ih-8!%,:$!#Ie$6}O1S8h!#IY-8h!#G817f!$+u?Q!$+u6QO!$+u8S!$+usYO2S8iO1S8j!u<0j!$+r?[O2S8kO1S8l!$@Q>!#@]6!#IZ:>!#Ic26a!s8':!s+$!$'o&6_O2S8mO3!#`k%!#ImP!s1%!#Ia$f9Q!$%@$S8n!$&^2_f9!$&B6\Q10!#B'$of5Q7AO4S8p!#JQi7F!$$Y'!#{]'!#GH`!$$I,6uO2S8qQ7N!#~;7!#Ku$7X!#aV%S8rQ7U!#~IL!tT?7U!uH$!$$Rm8qQ7FO3Q!$&[O!#Ma;56O7S8s!sg[!#~\;<O6S8!#Ne\!#}|<=O6S8u!#|IJ!#|;-8r!#fw-S8v!#{|l!s+$N!s+$O!s+$P!#LL/B012@!~vH12Q1Af8f1O2f!%ab%!s6$6!#:=&f3Q6rO2S8wf5!#9r%f6!#9Z0f:f;O2S8xf3!$\Q'3\f9!$|W%8yQ11Q7cf?O!#M9,:O2S8zfA!tB+7!#^E$!tB$9Q2Ef:!#;U'{!#hfJ!#L{T!#yv4!#_#/!#M;+kO1S8|!#yQ'8lQ7x!#<x%F!#7J$!#yQ+b!#yB&!s?$fcO3Q8l!sN-8|!s0$Q1?fb!#;q+[fcfbO4f<!$`p$fffop+01@OC!#M|jO!#xy%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]fQf0fNfMfIfEfAf<f4O=i2a1e!sE$af0O1Q8SQ8YO1g00AEp+01HfQ!#HU%l!s5,12fQp!$Wt%!sC-IfR!sC%R!s4$O!#Dc08_!#?6%}!#;Q1!&-I$8!#Db+SfRfQO4S90!#?G'90!tV%}O!#Hg%!t?$JfSO2g00CgS91!t8-`!t8%92Q2IQ8aO1S93!t++TfSfRO4S94O2S95!t/'4!u3$92O2S96!#@S/8aO1O2S97O1S98!#=g&wQ97!s>%9Q3xQ8d!#`f$9:!#>>&dO2S9;!$Fe=N!un$9!%fK$S9=O2S9!%Db09?!#@t+M!#@G%S9@Q!#@w-M!#@w9O!#@w7S9A!#@z^U!u%%B!u%&C!tC&9B!#@z?WO2S9DO1S9E!#cM69F!#@zS!#{A$7nQ79O3S9G!#A9>5QO3S9H!#@uF!#@S4!s+$7A!$D%/9Q8o!#@`$]!#@Fd2g00KCS9I!$;I+6hO1S9JO2S9K!#>1f!%&m%[O2Q4nQ!$Brn8q!$@Y$7KQ!$:&,!s}d51!#B+%9K!#|\&4nQ8q!t0J!#?pD!#e0D!#?9<!#?w0!uC?!#cx$!v7+!#>h~!#>h/!#>_Dlf1!#>L$2Q1[f9!#>6'7ef5!#PC&f3Q2Ef9!#WE$9L!$:l$Q!#>7$8@Q12f7!#dR,8zf!$nd+!#>/$7Q2Ef8!#PY-f9!sl%!#>2~!#>22!#>+'!#4/$M!#8h%N!#=|+W!$#r&9OQ2Qf^!$8C'`f_O3S9Pf`!sP-9M!#9=%`f_f^O4S9QQ9E!sD$Q1?f<fGfKfXfbfkf{OB!#=|li2b1l!xO$bf0O1Q12fS!#<'%Q6LQ95Q96Q98Q99Q9:Q9?Q9@Q!#8:O9CQ!#7/&!$VtY!#7,5!#Q-&7@O3!#QK28m!#Q5,!$U^T7C!$UTI7D!$UJ1!#Qh$!#888B!$U;=!#Q]e8q!~q0!#6&e7L!#RQ+J!s}nFQ7L!#P/R!#M[?I!#Qzr7FQ7J!#T9=8q!$6i'I!#T6K!$RBD!$P{D!$Od,!#P-2!#8FwQ!s+$R!s+$!$LS6!~2P12f7f3O2Q7[Q7\Q7]Q7_Q7`Q7bQ7d!#8h%8!#9%$AQ1Af:Q7^!$8sL!#8,l!$J1Af0Q!#82$9E!#O;$!#8'+2@Q3X!$IW$`O1Q9Pf`Q9E!#81/!#7u'^Q9Qf<fCfKfPfT!#7|%G!#7|l!#7w+i2c1sn200112c01021112b!s'$!sS$ci2d3Hn!#Ni$df0O1!sS3a1112!%O'$c!#qq5EO2S9RQ2IQ6QO1S9SO2Q!%%_&6OQ9RO2O2!t,%U!s+$!$J\20!$HV2!s+$W!sLHX!sL?!$JP+!s+$Y!sxHZ!sLH!$J>2!tF9!#R}%!s+$^!s+$_!s+$`O5Q3o!$ii$;MS9TQ10Q2EQ7zQ2Fff!#l^$!%|_+f0Q3sO2Q1^O3S9Ui2e1z!sn$e!|j&8S!sR%f0!sJ&VO1S9WQ1!&%d+f2!&d|$^O3g02;kS9Xf2f3O2S9Y!#ME&ZQ9Xf!%FC%!s]'3!s5%!s|$[!sO'\Q9Y!sI,4!&e1$^!&e&&g02<Kf2!v@$3S9]f0!vk00!vk+000i2f1b!uB$fi2g1!%pF$gS9^!uP&9WQ9\!~2-f!s+$gS9_f!vP$!%v3-7{O!&Bd$9`Q!%s7'3sQ5@!v}&!%sa%9`O2S9a!u\'f1Q9aO3S9beQ9b!$8f0}!#T7$c!#m|-9cO1S9d!#n#$!$7w%!sD&7~!$8R<kO2S9eO1S9!#n3<!$8''!#T7'fj!#T45fl!%0lE!#Bf382Q85!#A>&!#A<+!#?n$!#?c&g02<oS9g!#<&T!%R\%sO2S9hQ7KQ4w!#Kf&6S9i!#:=:!y]&3s!yz&jg00TiS9k!z&'lf!|`%BS9m!s/$!#5pRKi2h9heq_ause!%[M$hg02=SQ3sQ!yA+!z-,11Q9ZQ9\Q9[Q9X!%`h$!w#&9]f1!{2=!{,%!{$'n!{$-Z!{$7of0!$>5+!zc0hO1Q9dO2S9p!zc+2Q9pO3S9qeS9rQ9q!zf07!zf&sO1S9t!zi-!s7$uO2S9v!$@T1jO2S9wO1S9x!#Yj%y!s^&9x!{'58DO1S9z!#Y[7{!zz&k!#\6'|!z},k!z}7m!#\09}!{$B3xQ!$WP%!|~'i!$@1<!zG$~O1S:0!|~7!{nBQ!{iXm!{^3:1!{^C\!{^%:2Q!{Y+:3!{Y'!{VY!{I%f3O4Q9X!%Il%hO1O2g02>9S:4Q3s!s=&iO1g00SZS:5!zm&!te+2E!#9m%S:6!#?6%eQ2L!zg-LQ!&,5%4f0O5i2i4Hm3!%+$$i!s+$TO4O!%fj$T!{@&fO1Q7z!tX%_!s7/O6Q9UeQ9UQ9^Q9_f0!#~v'fh!#V$$:7!#7t$!{d%9tQ9vQ9yQ9{Q9|Q9}Q3xf6!t~&8Q5!%DL%!s7&9!y8+f8!u'&!z80::!z8E!$Fh%!sp&84!z828H!y|7!#4aYL!x7/g02?AQ3sQ1?Q:7Q9nQ9of0!&+c$!#3=/iO1Q!~K$:;!#3='3Q:;O3S:<eS:=Q:<!#3=/9wO1O2S:>O1S:?!#3=+!s7%@O2S:AQ3xQ!#:P%S:B!#3%&f!#3%44EO1S:C!#3%6:!#fo$!#:V+S:E!#3%+l!#3%6n!#3%8:FQ3xf7!xE&GQ8@Q!xK/9!xK8H!xKE!#3&%S:I!ss&:0!#3`<!w%$JO1S:K!ud8L!#3cw!%=4/!#Wp$!#3s0!#3pA1!#3p&M!#3p'!#3m_!zb0f_!#3s$1\!&4&$!#3j$!s4$Q!#3a11\Q!#3W,13Q1QO1S:N!{1,:N!#3_1j2P!#KE$j!s+$T!sy32Efi!$Gc$!#4Y-Efh!'5i,6Q6uO1S:OO1S:PO2S:QO2!#3S;:8Q!~r2!#]z54Q1DQ:PO2!&60+!s4$!%L3$:Q!#B|2!%K},:P!%K}2!%Kz/!sb0!sC$!$Tn;vO2S:RO1S:S!#4N-:S!z~=xO2S:TO1S:U!#4b61!#;c5\Q10f1O2S:V!#]=+!zl?6mQ7K!$S0&!%E76:OO1O3O3Q9h!#Y:+!#Wi?!x^00!x^%2E!s3%!x;$!yK$!'0b$8f0fxO!%?=$!#SV_i2k!%?y%!z@%ki2l!s7&!#:x$li2m!s7&!u&%!#8@$!{~&O4O5!#;I'!#MG&!%c0%g!u%&!}M&WeQ:W!#;D'7~Q3sQ!#7Y$:?Q:A!zW<!zK%!#Cc$80O1S:X!{W$!xO$Y!y#,XO2S:Z!s4'YO2S:[!#:],B!s:$!zq3!z5-:IQ:LQ3x!u4&tO2S:\!u7&!sz%\O2!#74-!sO&!z_$]!#7?5!#;c`!$O2-h!#;['9xQ:Y!#;[/jO1Q!#:i$^!#;['4Q:!w9$_eS:`Q:_!#;[0e!#;[$aO1S:b!uD'wQ!s7%cO2S:dQ:EQ:FQ:GQ!#9S73xQ7qQ!wC-7qO2S:eQ!w8/2@Q!#Eu$f!w@C3x!#?D&S:!$w}&8H!~>2!~]&!#:&2h!wx,uO2S:i!#<%%j!w{'i!w{8wO2S:k!#<<7l!#GaxlQ10!vQ%!#:tO:Y!|M$!#:qn!yp0fK!#:w$:Y!#M-$!#:w$:YQ9f!#9|2:Y!#:w2RO1S:m!#:w,m!#:w1n2W!#GV$n!s+$T!#315~!#3&+p,6R_shadQ!%oT'iO2S:nf3O2S:oQ1AQ:nQ7~O2S:pQ3kQ:oO1S:qQ3pQ1^Q3qQ3rQ7~!sU%r!xx&!s'$tQ!#\r$1ZQ1A!ye$n!sE&uQ1Zf3!s3&v!#4a'0Q9!$28$eS:w!sc'^!v',!so$f!#[e$!sc&x!#5F-!vD&!s_:Q!'FT$!sU3S:y!vk&1^O2S:zQ:vf2O6Q:uf1O6!u-$o!s[$g02?gS:{Q:n!u3$!#6H/:BQ:D!}y<3xQ:X!u%&|Q:Z!|+08B!{z8}!#E+5:gQ:hQ:jQ:l!#5@fk!zT/S:~O4O6!w{0!wp$!#9-$O2S;!v]+!weBQ9x!uI&!wc=:yQ:zQ;0f0!w21p!t0&{!z5%!w-$!tg$g02@H!$0t$!'U#&Q1>Q1VQ91!'I^$:SS;!#Yj%O2S;2g00;3S;3!s9%!sS%O4S;4Q;4O3Q2>Q;2Q;4Q4K!s/$!sN&g02Aa!'Sk-Q13Q7kO1S;5O!sS3Q1eQ1PO!sj6C8!sj03]!sK7DO!t71!sp8Ef!'UI/;6!%-~K6!s/4!s%$7QO1S;7O1!s$IS;8O4S;9!uq4i!tW$UO1!v56jQ!vL$2<Q;2!#Bs$!s$/Q5@!wB%O2!wO-g02G=!ub1:O3eO6S;;g02H]!sB,!x;&3S;!%t8$!%lQ$>O2S;=!#hp-!sN$P!#AF&;>!$CE&WQ1kO2S;!'M,$!#n=$Wg02J!$bX$g02KV!sv$O!$=m'W!%]W&g02M6!sC&O2S;@O2S;AO2S;!#R%&!#6I'!t2$Cf5O2S;DO2f0Q;=Q;Bg02NP!#QH&!&g`6nO2S;E!#hH%;F!#?c/nO1Q;FO2S;G!#?c'8Q;GO3S;HeS;IQ;H!#?c/4HO1O2S;JO1S;K!#?c+!s7%LO2S;M!#4P%2DO2S;NQ:Z!#W-0B!#>F6;O!#T0%q!#T0&;!#K2&!s;%!#T04s!#T08;QQ3xf<!#3l%RQ7a!#T0/>!#5v/S;S!s/'T!#6c22@Q:!uL$U!sr&V!sl&;U!#?y1!#c<,wO2S;WO1S;X!#7/6;!$>j98!#TW$S;!#F~&8K!#M5<{O2S;[!%uc7S;\!#B-+zO2S;!#FW$S;^!u3']!#B-7|O2S;_!u%8`!#|/%!#B42!#N$-!$8YO!#c%B4n!$&X-!$Q>83!%N^L!$yM%!sx'S;a!$#rG>!#~v&!$O$&0O!#tP%2Q1^f!{l$b!vH+!#}c&>!$64%Ff|!$Lq'!s2$fHO!#N_$!#D$d!#<X/Q!}Z%;KQ;MQ;NQ;OQ;PQ;QQ;RQ!{:2;VQ!z>8;ZQ;\Q;^Q;`!xVY;a!wP+!v{E!t1$0Q!vZ1f!&uK8!zT$!$k`$1f<O!#Ea$!v_rO4!x@&8O2S;deQ;d!#5y/oO1Q!#5/$e!#5y'9Q;eO3S;feQ;f!$L`00!#5v$g!#w7-;!$f5'7q!#XR$:e!#M20!#vp=r!#vp3r!#5d6t!#vp83xf=Q3sf4O3Q;S!#[w;!#5E%TO1S;h!#BF%!#35$hO2S;i!#5E:zO2S;jO1S;!#NJ6!$M-;;cO1S;l!#[V-;l!#5G<~O2S;mO1S;n!#5}%oO2S;p!vL3!#4y$}O2S;q!u;0q!#5J6p+01@O2S;r!u16!%9|<!s%-!$Mq89Q!&%%$!s:-!%JH$!x4$79!sB+!%lZ'7@Q7pO!$guX8of5!%@F8!s+%_f8!$gr57E!s=/!$=3Gy!$9o`5!#_U+7NQ4xO3S;s!$:qf4wQ9I!$>WM!%4E<~!sd]SQ56!sd\6jQ!$f&G!$>c?X!#;}1!tXX!x1A4!t1$!&iM';tQ!$g0L!#<s%!$RZ$!&fc$S;u!#Y;&!$>$~!%c=Z5E!#tP'2Ef6f7!${8$lQ!&dL$!#>V+8O2S;vf!&+,%7cf!'Ci&2Q1^f9O2S;w!$fl$2f9!%F,-!%Dn%8O2fB!#4Z'!$>Z$8Q!$PF&!#4E1!s+I!$>YT!%aL>@!%Po-!$]3,@O2S;xO1S;y!%5E+IQ!s9%z!%ac1@!#AE&;z!#>%/;x!#K`&{!sP-;yQ1>fI!tL&?f>f?fBfKfTfdfzf~O!#>6$!#>Hjl!s+$!#j6/!s+$T!wZ,!#9Q$nO2S;|!x`%}!$>2'i2o2G!%_<$o!$;|BQ;;Q!#Pu$;=Q!#OJ%AQ;C!#zP$!#rl-16Q7!&}W$;~O1S<0O2S<1!#O^+!sj$>Q;A!sj&!tp%oO2Q5LO2Q!sQ'!sH%1Q;?Q;@!sQ0sO2S<2Q:f!sT-?Q;@g02O;!#Xj0!$o/%1!#Qg$PUg02QPS<3!#Sc&2S<4Q12Q!s8+g02RiO2S<5O2S<6!#SI+!sH+!''B%^O3S<!%>>%<6Q<7!tq0xO2S<8Q;h!tq,<6!sQ$4Q<5!sT,;_Q2@!#?<$<9!sR&!{s%f0!sR,!#C\,!y~+{O2S<!{D$!~J$IQ<:O3S<;eQ<;!&F/:AO2S<<!um%=!#Cn-<=O1S<>O!%'$&8PO1S<?!#@u-<?O2!$iO=DO2S<@O1S<A!#D@;p+01CO!%'?5CO!$iF8E!$<;D3xfO!#Ah,fO!#Ag0fQ!#PT$<BO2S<C!sm0!#Du16|!#BX-6|!#BX18b!#DVN!v8-MO2S<DO1S<E!vn0E!vn2!&FL%!vW5!%0u-N!$vK&<F!t|/<F!t|3\!#DIN!%\S4!#B?$!#Bq'6df4Q6b!%\&^!#SAD!%|Z+<G!%\W_!#=eD!&%7+<H!%]+0!%[YpS<IQ!%Yl1p!&8T$Q12Q8h!$y~'6~!#9l1P!#9l&6~!s8-8h!s0$f[fdftp+01O!%Z/k!#9G;!u2$A!z>&@!#~[$6!%L}'!#4I1AO1Q<>O2S<J!#4I'JQ<JO3S<KeQ<K!#Q&0P!#4:$L!#4:/LO!%89+!|V-CO2S<MO1S<N!|V0N!#4F46QO1S<O!#47?D!#476D!#479F!#47GP!#47-P!#471R!#3E6!$-y/4Q1DQ<0!$-s-!s4$!#fU$!#8h+!tK'!$-s,<0!$-s?!sb0124Q!$z[$!t|$9;!#3?/9<!#5=H70Q73!#4L2Q!#4L'!v%/Q<!v&2!sZ0S!$mD&!#4^7Q1!s%=!&@O:77O1S<QO2!#Q[&!&@=&!&@2&Q4SQ!%]O$!$hSWE!$gV/!$hS=A!%:l/9!#RK=8o!%;?2!$y]d7L!#Qo,UQ4pO3S<R!#M}I!%^dE!tJ@JQ!&}j+!&N'Q7m!#q',<S!#qB7<TO1S<U!%^8'!t{`8<Q4ng02SdS<V!u4'!u1$;5O2!&<Hb<G!vIBU!vI,3]O2S<!'$&'!tA\H!#U'H!#XEA9I!#RU%<R!%?}O!tc9!%cZH!$mC'O7S<X!zdD!%bMI;uQ4n!$;&/;~O1!&:$y!s+$!$}@6!$kTA!#tq%2Ef4f5!%Ps,8[!#<],12f9Q<U!#6Y%Af6Q1VO2Q3rf:!zl%2Q11Q;vQ12f8!'Yf'1Q7cf>O2Q1lf8!#=c$!%=C$!#TV$!sY$w!t&%!$lC$!tI&!%bS$!',h-;!',#$<!$6?&AQ8{f;!#L#/!s+V!$~-[!#nr%!#H>/SO2S<ZO1S<!+>@$f\g02TG!$#I/<[!#Ty/<Z!#Ty$!#>+%S!#|H$2@!s?$!#:C$1?fAfBfDfMf^fgfkfwp+01J!%='k!#B]/i2p!$@G%!z6%pi2q!s7&!';t$q!s+$!#UH4AQ;rQ;y!wV&!#U<'r2X!&5~$ri2s2X!#UH$s!$jlB!$l-Bi2t3_H!ss%ti2u2G!$-]$u!s_'11!t#9i2v3_H!s3%v!#Vv>!$lB'U!#WDC!$3LL:|Q!$2tC!#sSA!#4v?1!#cV0!$G_D2f0f0!|L$!#sV$3kQ1AQ:kfAO2O1!$GQf!s+$!#v{0!$3H$:s!#4%'!~N%Q3q!#Wk+jO2S<\f4O2S<!#||$g02U^S<^O2f0!~o$!sV&<\Q9xO2S<!#|w$Q<^!$If$012e!wau!s%%!$@z3!#BS$uf1Q6bO4S<`!wwJ!%#@$YQ!#>;$55!'>3&7K!%9R,5O3S<a!xCH!s+$!#8m%Q!#8-0!#6S%!$No$<bQ3r!$r[$!#6[$!&0{$<c!$M@&!#5j-f0Q;XfAQ:k!#||y!tn+:oQ:rO2Q:pO3Q8Z!s<&<]Q3rQ9xf4!t|%!yL4;D!xi,!$@^%9ff5O2S<!#K0$!yF'!$cB&<e!sR$S<f!$:u2!$@x&<!#Wk$S<gQ!$@1+!$@bB5!sZ&h!$;}D:xf3O6Q<gf2!$;}$!{L&S<iQ:{Q<\f!$E%$`Q:_Q:bQ:dQ3xQ!$k2%S<!$Hw&9!&hh5;EO1S<k!$-g6<l!#{f%!$k2&S<m!sb&!s;%!#{i4o!$2O8<nQ3x!$de%Q;d!#P}/:!#O,7!$2F07!#yb%:e!#N\/:f!#OiH3xQ!$_M%!sb&:!$1q5;WO1S<o!#T99!$Q4%!sf'!$1X2<!$g96!$C9sO4O!#ff&<i!$Kz%!zG'3rQ1ZQ9!v0%S<pQ!yn,!zG;3r!zG%6!{\'!zD<!s\1!$H$9Q:zQ<hf4O6Q<p!zg+!|a%S<qg02W1!|x$Q3sO3!u@,q!u@&!$hb&!#7{&m!&#7$S<rQ3sQ9mf2!$nK%sQ<rO2!sW+3rQ5Lf9O2S<s!sP&3!sP,sO2g009bS<t!u7$!~m-!t5%qO2f;O2S<u!$N9/!#3:0<u!ud%!#3:,7q!s]%v!v\'!#9Z+uQ<!$LT'!#9W$f!#470<2f=O!$bH$Q!tf23rQ;Uf?O2S<w!t_>1AQ:i!sM%x!ti1<w!t_5xQ<w!t_24!tA1XfA!t_'!%+x&!#4O'y!u21f!uw&2@Q8JO1S<zfCO2S<{!tF3f0Q<{!tE1!yo02Ef1!t1&|!t10!sg%2E!$qC&<}!s-&~!u\%<e!uT0}!zL,!t402<Q;1g02WQS=0!#<C$!s-&O2S=1!#=$$!s-$4KQ10f6!s-&2Q!+m<'!#Y\$1!%$c$X;g02XjS=2f0f1g02YYS=3!$I'$ZCS=4!s1&mS=!$U+$4O2S=6Q!s4&!'hE'=7O3g02[WQ!%${&=8O3S=9Q!si$Q!sz$Q=6Q=8O3!s4'7!s4$O3S=:g02\AS=;Q!'dk+2\]!t2$^!#f;&Q1AQ2EQ3rg02]NS=<g02]kS==g02^HS=>f1O:Q2;Q;1Q;!+od$2^iO2g02_Q!vB&!uk$`9!tM$=g02`_S=?!t5:Q=<Q==Q=>Q=2f0Q=9O<Q!sSL:O<O4i2w3lm!'fH$w!'g&$O7i2x7fv_lis!'fR$xi2y8hyp!s8,y!yM&2EQ1Af5f1!#4G'AQ<yQ<|O2O3S=@eQ=@!#>c%!sQ%6f2O2S=A!wH&B!z@9!$s,$!|p12E!$Ws%!sa&CO2Q!#>Z2f6!sv2f0!#?'$=DQ!sW$!t0'Q1A!%?z%!t71S=E!sx2!#@Z2f7!sO&F!{f$!sV3Q=A!sW0=F!t4$=D!sM+!$<1-y!$K`18J!xp%O2S=!$K>+CQ=GO3S=HeS=IQ=!$K>0;j!sU%JO1S=!$K>,=!'Ac$=L!#jH%;[O1S=M!#@&$=N!sO&=MO!%+`4M!$Gh8=!$KP&|!#@#&=!$KP,|!#@#6~!#@#8=QQ3xfG!x7&RQ6C!#@&/I!#5%%!sZ1S!$KM5<<O1S=T!so&U!uK'T!#>f2N!sx8V!#@C89!$ef$S=W!sh&9!$qH28W!v>8XQ!$<Y&!#m&$2S=Y!ti&!$L+&=Y!$<_:HO!#iY6S=[!y_$!#L@7!#L0S55!#K}-<a!#L8$!#Kze<b!%>j$AQ<cf1!$r&+!#Kh0f@Q<^fD!#Kgy3qQ=!$`r$g02aLS=\Q=AQ3sQ!|B%=KQ=LQ=NQ=OQ=PQ=QQ=RQ!yk2=UQ!y'8=WQ=XQ=ZQ=[!$aGt=]O3O6!#58%!#53&!%-}$Q=\!s8$Q!sJ&<~Q=\f6!s8-1AQ<}Q=!#Sw$!wx%TQ3rQ;hfB!s:%!sI$8!s4$4O6i2z2E!#[2$zi2{2q!s2%{!#Y6$i2|1x!&jC012|000i2}2E!#Zh$}i2~2q!s2%~!&ju6!sX%!tY$z!t_%!s+$}!s2-!s>%}Q<_!u+-:tg02amQ1^Q:sg02bLQ:r!$g#P!#UvE!$:};!#s4'9H!#rPG!$%8%!#r1'a!$ED-S=_!#qz36b!sH/f5!sC']!s_1`!%lneQ7KQ!$DrL!$C~;6gO7S=a!sg[SQ4tO7S=b!#n#_;s!$CFf;aQ4z!$BqP!#[5%1!#5{-!#lpg!%Y@IY!%Kg$2E!%Nk$O3Q6pQ5FQ12Q2Ef5f6O!s>$Q!&`{$;!#S+'3r!sC%!#k6E!#jvB!&$r5;X!$@`'<o!&j]-w!$,g&<o!$@U0W!#?n$cO1S=d!sP&fAQ;Xf=fCfLfTf\!&OGk!#8`0!#b7p!$|&B!yiC9IQ9h!#<[A!$'R%!#8R$e!${Xk!#Wu2!#U]+1AQ:qQ:tO2Q3kQ:pO1O3S=feQ=f!#]n-g02bmQ!$z#'9zf6!#HV'gO!$l'$!$m6&!s7%!#RA$p!s7'S=hQ=g!+P>'2Q=gQ1!%']'Q=hQ1!'k-%!${8/:Cf7!#AN'!sx$xQ!#^t%!{T&<k!#Bz1!$j~%!#\:4!#^f,Q!#F4'o!#F46q!#F47g02cO!tc$Xf:O2S=!%&o$!#C_&!%&l/!u4%8Bf<!#C\7Q3xf;!v]&jQ7c!#F|/=!#D57k!#F|58GO1S=l!so&!#a[&=lO!$kK3:RO1S=n!t$8o!#`I9!%8p$S=p!sp&:UO!#`L4jO1S=q!#G47r!#G4'fyO2S=s!vM0s!#G-6f{O2S=t!vP7!#G'G!$,`VYQ7K!&dI+!#8oH!&<l%!s['!#8\N!#8/1!#G`$!%{e&1f2!#7{$!#7H:!#r\'=tQ=MO2O1f=!s8+fE!s7$A!%,a%B!#37c!#yd&303z!+71$30i313H!s3&!#t$$!#y\10Q2=Q2>!#X,$Q2=O!$zN&2=f1f0O4g02d@!#|Y&3g02eX!$Mj0!%av%6!$Ud&AQ!$|{JG!$2'6O1O1S=uO2S=v!#Kl$!s}&f2g02g1S=w!,NS&!t8$;8O2S=xO!$;_&!sE'O!sb,=vf3!so/3Q=wf!+_^$!s_1!+b-'!%jY&;|Q<k!&wL&!sb$4Q=w!&Y9%;!&9@'!t1$5!t1/6Q=w!+${%!t115!t1'!sP'7Q=w!&Xn%!sP1!&Y&1!}$%rO2S=yQ8B!&xn&!sj$8Q=wf7!v3'=y!'<T&!$E@%Af9Q=w!+#r%!t319O!%Vl$hJS=z!xF1Q4QQ6`Q;4Q;9!#XT/u!#XT1:!#XT,{O!#XT&?Q={O3S=|eQ=|g02icS=}g02jNS=~!t&%O2S>0!%$5&3!'I-$>1O2S>2g02jf!&f`%=~!t=$lg02kKQ4QQ1^Q:zQ6`Q>1!tg&>1O2O<S>3!#Yb/:R!tc$>4!$D~->4O1S>5O2Q3xQ;X!#:;-;X!#611<z!#:;<x!#:;3x!#:;6z!$o5;C!#6_$6:!#9E/E!#6L6!#9B1<9!#7B-<9!#974;mO1!so8!$QV9<<O1S>6!v'/>6!#964<!#\Y8!#Y>/BO2S>7!to/>7!#Y;:D!#<]8!#CAe!$</$!y,$!#CIA>2!%i,'>!+EA$!#CAe!#7z%hQ5@Q24Q;2O1S>9Q25Q;2Q;:Q4QO3O2S>:Q5@Q!s?/6`!s?%;O:g02kmg02mDS><!#9{%;4O3g02maS>=!s9-Q!sG,9O3Q!sB,9O3O4S>>!}v0vO1Q>5O2S>?!}d+@Q>?O3S>@eQ>@Q3uQ=!%pX+=!%pP%;!&_I%;i!y-0;k!|3=y!|34y!|37{!$MfG!$X1-f!$X01fH!y_7!$Zq1;y!zU/;y!#bU2?!|AP@O1S>A!|A0A!|A56S!|A<!$Le-E!$MA&>B!|I0B!tr28U!tr7!$VU8!'NO%6z!&QU+W!$VU1G!#Ol&8W!s8-6z!s0$fRf[fk!#dJ$!$VU~!$VU0fv!$VR=fwO1!zN$S>C!zz+AQ>CO3S>DeQ>D!#8O0T!#8O$E!#8O/!+0b$3x!#8,&!sA&<!$'~2!#kD%!{?8z!{?4z!{?7|!{?E!#c]$!zh/!#c]@!yO2F!yO+!$a8/>!$a82!sZ/H!sZ+!#lB%>HO2S>I!tr/g02n>S>J!z0'Q8SQ9jO1S>K!#G1%>G!ww%Q3sQ3qQ!sr&O2Q>H!#gx%!sm&_S>L!sE%Q5@g02oFg02olO2S>MQ=eeS>N!$k^$>IQ1lQ>!~%'Q=;g030RS>O!u50I!$Uy-S>PeQ>PQ>JQ8!%}x%!&&B&Q2D!#Q]$1S>!&xR%Q93!u'&2DQ3qQ93!xQ&Q1Z!s3'S>R!u6,Q>L!s>%Q>M!#@8%2DO2eS>S!+;>+^Q>RO2!u2$R!sv'=;Q>OQ2IQ8c!~_&S>TeQ>TQ>JQ!+re&>UQ8SQ:MO!%B:'?!tm&1\Q3q!sN'O2Q1]!tb,S>VQ>L!%mm%>MQ4AeO3S>WQ11Q4>!tt$]!s^&S>X!tX&!tA+YeS>ZQ>Y!vP$!%/I%!xB+6t!xB06!#OB$S>[!v@%!s6+\!v@1!s>$Q!x5'!v1&\!v1&\!x=,Q>OQ7!$0K%>]eQ>]Q>Jf\!tS1f]!tR/f!%]#&Q1Z!s2&S>^!tM0!s=$!tL3^!tL&^!tL0f!#ZK%>_eQ>_Q>J!#5L%V!~,'8SQ:2O1S>`!yZ'!sF$W!#}-+!w_$!s<,!~<%Q!$aQ'!s:'S>a!vB1!sE/!yc,3\!yc$b!u20a!u2&a!t+'!yc&!sh$X!t/+ceQ>c!u:$@Q8i!y|&Q!{Q+!$d]0!,:A$>d!{e0>d!{e-!s3&S>e!u/1!s>$Q!{V2e!tq&e!{V18!'A_$S>feQ>f!&>rN!s%4!&ZM:!%3O%!'z=3!s%5<QO1S>g!#Pc'>hO1S>iO1S>jO1S>kO1S>l!#8p$m!sx&>gO2S>n!$a?$!%4g313Q<!+$J$>oQ>m!%4o+!&Kk$;!s+$<!$]I$2S>p!s{'lO2!sv27n!sB'jO2S>qO3S>r!sH:iO2O3S>s!sE386!ts;!#T%D!s%4<T!#T;:!s$02!+cR%!tq+!&N=%S>tO!&NF1!x/<!uL%kO2S>u!u8+!ut<h!ut%v!sE3!%9R37nQ8mO3Q7o!ta'w!$fN5!$fPE!#s2&B!%p\%AO2O4f4Q7B!'~U9>O2S>xf9!s5&B!sV$6!%:'>!sc-=O2!%9y-S>y!#sr+!sG$@O2S>zfB!sv0!'~n6?O2S>{f:!#td,7Q7D!%:uI!s=9:1!#q:Ix!$M6,!+#4$m!+:f+9JO1S>|!{l$7F!#qU,!#r}C!s=99i!tdI!%<[%!td-9h!+<L,C!&dV$>!&6R$>~!'|%0!tl~!tl%8>!tl=6Q1nO!'2z$!&Q1,!taE7S!#wd_6i!$m;+4xQ7RO3S?0!#wrI!$m;Cg0320S?1!tfU!$/9%U!'J?$?!&hT$H!tf+!saFH!$l2&8O2S?3O3S?4!%#L/!$j?b!t5%XQ4|O3S?5Q4nQ?4!#{LJ!u7N=uO!&ZK&!&[Jg!$rv$!%q~'!sraI!sr0S?6!suaF!tiQ!%,A[!,1:'!#5;C4nQ!$qGd!#]VB!+'%'>}!$u%,!%[F8DO!$r9n?0Q4x!'38iN!x'P!$r<D!u;AU!}#$!$xOg!$w%$!$-Act!wy;E!wy0!#5eV!$to$!~^+S?!zwB!#4=$!%K;'6i!#9H+!$uD5!s$9!$uZu!&bT/i325__x13pB0132i33!s5$4!s5$3i34!s5$5!s5$4i35!s5$6!s5$5i36!s5$!t[$36i37!s5$!td$3!tp%!&u0L!s%=:3!#QX%9!#Os'fBO2f<!#MG,9l!sJ&4!#Q|'!sJ$?O2S?8!sM4Q8wQ!s=-7a!t0+2E!+1B$!$xG+A!#^R+S?9!#rx'f<Q1VO2f!#]`&AfDQ;8!te&!#a,$xQ1AfE!#;B%!'\,'fFQ=u!$Z6$!tD&F!%E^$?;Q!s%%!#OV$3\!t&&fD!$y9,6CfOO2Q1lf@!#`G%FfGO2fF!sG$!sc+1^!%O:%fB!$yC3A!$yC0G!,$,'2fHf!->v&!%P-+DO2f!uw$!'20+fDQ2Ef!#dk'?<fF!+3P/GfH!t&$Q?<fIO!+3@`!s+e!$zvZ!&hw332!s+$3!s+$4!s+$5!s+$6!s+$7!sP$!&z\-p+01]!%Qt+!${g/]O2S?=O1S?>!#gD$!#X-']!#Xd&3qQ2@Q!sK%!#jC$Q!$[\$!#_z']!wI+@!sF%;6Q1ZQ!sT'1ZQ!s?'!#Xx'!t++?>!#yE/?=O!$|l-]O1!sp&!#f&$>ffQ=wfaO1fbQ??!uP&?f6f<fEfSfTfUfVfXf\fcfdfgfhfqfuf}p+01Bp+01Tp+01Xp+01\OXpB212B!'VW0!uI'\!uI+A!#YB1\!#{4$fa!y~+aQ=w!,_;&AQ?Afe!z'%ei383H20pB2138i393H19!s3$9i3:3H18!s3$:i3;3H17!s3$;i3<3H16!s3$<i3=3H15!s3$=i3>3H14!s3$>i3?3H1!$'a$?i3@3H12!s3$@i3A3H11!s3$Ai3B3H1!tP%Bi3C2H!tO%Ci3D2H!tN%Di3E2H!tM%Ei3F2H!tL%Fi3G2H!tK%Gi3H2H!tJ%Hi3I2H!tI%Ii3J2H!tH%Ji3K2H!tG%Ki3L2H!tF%!#lp$!#mNw!s+$T!x0,:]Q=n!#5S$!#5u'=w!+~z+:]f@!wb&!sa$!,D$$Ui3M1YpB013M!%$='!%%>9i3N1X!sQ$N!%#mAgi3O3Hin!sS$Oi3P1k!s1$Pi3Q1f!s1$QQ!$&U?!$@a$=}Q>0Q>2Q>3!$@mk!#{2u>:Q>;O:Q>>!$uz/<jQ<lQ<mQ<n!#wx2!$tD$Q8z!#wq/!%Da7!#wq1!$tC%!s[&:f!#oT1;!#u}7!#wq7!$t;%!sb&<o!#rc18K!#wdAfx!#3-'!#wa/?B!#q89fz!sW+C!tt7!#ws4f!,dc%;k!#wp'=q!$H[-z!#wm&=q!s5';kfzfFfOf_fy!#wd~!#wd2j!#wd>kO1Q:cO2S?!w8$YQ10f5Q?DO3S?EeQ?E!%O50!,$e$?F!#wd-?F!#wd&!&\p%!xq'C!x#25L!#wd<n!#wd3n!#wd6p!#wdEjQ=k!#wd0mQ!$BB7=pQ!$AZ$!xv+y!xv+G!yO0G!yO;{!sW+!#uy$S?IO2S?J!tl0>JQ!yn&!#r5+?HQ!#r5-?!#v`'?I!#lZ0!s@$!#pY'?JQ1lQ?I!#pQ/!t],|!#w-/?KeQ?KQ>JQ8N!#nH1;nQ!#n4-!%z[%O2Q;o!tM1!s@$!#n%';pQ1lQ;o!#my0;!%&N%?LeQ?LQ>UQ>VQ>WQ>XQ!#u-'<A!uw2<O!uw0<O!uI'1Z!s3'S?M!t[1!s>$!#s]1?MO2!v2$M!v216!$hb%?NeQ?NQ>J!%Tk&!#u''Q!tO/!%a}%O2Q<B!#ty0Q!tB/<CQ1lQ<B!t:0!%UP%S?OeQ?O!#tq+!+ms&Q!#ti1K!#ti7K!#ti5!s:'S?P!#ti6!sE%Q!#tZ0?!&^E%?P!#tZ6L!sx+QeQ?Q!#tZ%<D!#tZ39<!y80!'QG%O2Q9=!tY1!s@$!y8+9>Q1lQ9=!y812@Q6Z!#|c&?ReQ?R!#O]Y!#t2@>uQ!#s05>oQ!#o=,!#rx$>pQ>q!#oQ+vQ!#p<+!#p:7>sQ>w!#nyV7Df7Q>z!%VF9!'PS$!s1$>{f;!#mg-!#na3!#nE$!si+!#n-0>x!#m|/@!sp1!#n%~!#\G'!#n%1>~O3Q8q!#mq~!#mqK;7!#k~T!t\b!#ma77HO3Q7J!tTO!&-Z`4|!$hXO!%[[D!#mA\6i!#mA%S!#jH1!saE7XQ!#m6$TQ4nQ!,0B'!uFE!#idbJ!#kOl8q!#jXf7O!}@D!#j-g!'q5<B!#iTo;sQ7N!#iTh4p!#iT~!#iT9S!u0g6i!#iT~hfC!#iTF!#i#CT!#i#/4|!#i#Q!#h{~!'LQ&32!s+$!#h~$!#hu$!,t;$!#h9`!#h3'8!#C='f@!#e|$!#h3?@!+qV$S?U!#h38!s=,7c!t0+2Ef;!#i5$Q!#gx'<Y!'Mr$2!$[?$;8!tK&!%3e+!#gK$VQ!s%%!#gK'!'vs$fA!#gK-=fKO2Q1lf>!#P-%CfDO2f!-x7$!sc%64Q12f@!#gD3?!#gD0D!#gD,E!'`x$!#gD/BO2!'rZ$!#gD,B!t@$!#ML'W!tJ$E!t3%?:Q1AQ?W!#i#$!#g>~!#g>7!#g2~5p!#f~6Q!#f~$6w!#I|+!+3}'>[Q3qQ!%ve&>\Q1Z!s4+!#J>'!sT+6]!#f//6\!#f//Q!#f/$6!-kH&>fZQ;6Q6t!tS&!#f%2WfXf[f\fefifqfup+01Hp+01Lp+01PO!%+q$!#ez,8\!+6]$;!'ge%=x!s<%fYO!#`f+!,xD$!,x9$3:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$!#cq~!#cq-<_!uw/<]!up+24O<i3R3HmupB213Ri3S3Hrb!s3$Si3T3Ha!s@%Ti3U5!'Fi'3UO4O4Q3`eg032T!|P%Q1!-Ew0>|!$=`&S?X!'&t$!sE,o!s@'Y!#iu$Q?Y!,|#t!+hO9!%0n+6b!#L:,=_f5Q!%02$S?Z!#K_B!%-zD!%-[D!+WvE!#<@<!&MO/!#>O?!+r=41!$2>%?XO2!,/K'!s9&YO2S?[!%bg%S?\!#J/'!#;tc!&J3R1Q6of5O2S?]Q!,NK$7O2S?^!s@$qf9O2S?_!#8$14!#zB&2!#;6$1Af4Q!z='?Y!+2_$S?`!#7j?!%-zO!s+$Af0Q5K!,y08foQ1e!,y,%n!%-M_K!|1~1Q!{Z~!{Zg4~Q!-&2R?\Q?[O!'k9-1Q5T!%6p3!{9~!{92?]Q?^Q!zs$f;!zb&!-%K-?`!}6$!zt%1P!#?QA!zeZ[!ze~!ze%O4Q3aeO!#v,$ii3V3HcspB013V!%x#B!sY$Ui3W2W!$0~$W!%wKBi3X2W!$1a$X!sREY2W!#HM$Y!sREZ2W!#I#$Z!%xwGn!sxE[2W1!sx$!'fgHUi3\2HR!sX$\!t+Bv!sLH!%zqI!sL$ji3]2P!#L#$]!#{/D^2P!uR%^!t+Ci3_2Hc!sR$!'i/$0o").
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
  assert (Hlh : 0x10000 <= fst r /\ fst r < snd r /\ snd r <= 0x623cf8) by (unfold CS_ACC in Hr; repeat (destruct Hr as [Hr|Hr]; [subst r; cbn; lia|]); destruct Hr).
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
  (forall a : word, ~ aclient (live Σ) (frames Σ) sp (bv_unsigned a) -> m' a = m a) -> wmono asegs m m' -> ART_A Σ m'.
Proof.
  intros Σ m m' sp HA Hsp H WM. apply (ART_transport (W_client Σ sp) Σ m m' HA (munch_client Σ sp m m' H) WM).
  exact (art_avoid_client Σ m sp HA Hsp).
Qed.
