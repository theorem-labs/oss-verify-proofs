(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/B/RT_sep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 79 of its 727 lines of code are new or changed and 73 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_sep.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_poison R_setshadow R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame RT_trans RT_facts0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_sep () := KReplay.lz_vm "#$cBI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface=client_static!tQ,4Init5Logic3and!tN|9in_ranges!uW{CLIENT_STATICC!uW8not!uU{R!tH+!t/n3Lib5Frame7outside!u5q6RT_rep4CS_W!y%82ex00C46Stdlib5Lists4List2In!sW29Datatypes4prod00K!sFA1C5!s}&6ZArith6BinInt1Z2le!sB>t!tw9or00!u9:q!tZ/!}%62!sD=8positive!sKI1!sKG3!v7=list!t8/!sF81!{B87f_equal!sC86eq_ind!x7+!vt&:!s,%_dec;Z_lt_le_de!~{36Specif7sumbool!#3$r6RT_sep;not_!{K&K!xP;1K!xP;1I!uR'9micromega:ZM!s1';!u`%!t{$!y>4!w#30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!}2,!su35eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZ8!ut35!t~I3!sqF3!x:<8B!sJ&C!{'@CZ!sT$Checker_sou!xo?!}b%K!sFA1!t@A=!t@0C!{_<4find!#6b?!#4c89False_!sc0!~70x!~Q:3a!z|%!#3-92!#8X75!t<$!#4ny7geo_prb!#?Ftstate5l_PRB!t'z3lay!t%z4l_SB!#=d;3add!sC=pow!sC<6modulo!u+utrans9reg_avoid!v5z2pr!u1z<pclass!u4~te3l_T!|Sx6geo_wf!|R{rt!t'}9layout_ok!t/z7regs!u6}7live!t,}6sec!u3~quar!yO~f!w?~9budge!zXu<R_depot_defs8!s1%!z[|3dep!wC{l_DNB!t'}SS!t'{7l_ACEIL!xF~3d_n!t,~5d_t!#Y%v!v=%dep_inv!t,z8rt_coun!u5{6reg_wfI!zWzregst!#_tv!t,$4reg0!#B;<of_natC!#MW;length!tjz2ca!t$pA;R_sizeclass8MaxCountI35stdpp4base5NoDup00!uh<3ap!#56z4r_fl!#Kv+!#_J$7ListDef6Forall00!y}z4ck!y|~4r_stI!#T5B!#b>79nth_error!zd=to_nat!#U=C1K!vZ~01!#5tzca_init!#ToA2!v}<3na!xH}7r_muser!#7bzkUserCa!#?:{kUMap!#Q0<mul!#41|9ClassSize!uT{r_mfa!#;=zkFaCap!#YW74Tru!#YVr!vY07rz!s3$!t0~!wc$ID!t0}6needed!t/}?!yv+!#vo$!t8o!#t?+=disjoint_from!z'q;R_prim!#EY$rinfo!t-}6RIS_of!t/}2!}ArA6Shadow4shad!u,~rb!#5v=ax!sC=div!sC=su!s}44Znat5Nat2Z9is_nonneg!sh<>pow_po!sND:pow!sJ'!#i-49SatDivModCZ_mod!sP&!s,&K!#j3?!#sR/!#o6D5Psatz06!sOK!#xM<3nat!sEC1!t5K5!sOK7!v+N!tL7!#ur+3!sD@!#sCE3!sIE7!#nD=N!wt8!sg25!ueN3!#E0~02C:!t+o!#e9%4Comp8slot_geo!#>czp_abeg!t+}ubeg!v=}<live_in_slot!|6K4!yr>3Pol!$+K>1Z!{B8!#y_5!$/\<6eq_dec!#vf78!$+-$_!#Mc=divid!$0F<:mod_!sJ%!#{1E7!sn<<!sj%_mul!t\>!sL'trans!sL<8mul_comm!snDad!ur?7add_mo!#<;q!yg&9geo_gra!#\v{5l_PA!#dN}TCX!t'}DTV!t'}F!#fX{>startup!xG%s!t4z8!t+$!#k{s6Layout?K_LOW_SHADOW_!#|9r!t3&@K_HIGH!t4'hi!vIuiface8SEGTOP_A!~C<Amul!#Cl0!tYq9RT_facts07rta_sp0C4ELinuxProcessSemantics?!s<25State<sp_window_l!#=,z7rtA!th`hi!#AwD4!~/}sp!#VZq!#Ma%3SHB!$@j24Zdiv:Zminus_mod!$<b';setoid_ring<Ring_polynom!uv&!#cU+!sP/!$Aa%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3K!#[g<!ui9!sl0>mk_monpol_list!#P^<op!#`U=eq!#Qz<7quotrem!xFE3Mon00!sNFPol!xl:!sN2eq!sLE:norm!xg%!u:=div_mul!sG<5max!#A/>div_po!#B@>ax_spec!#SIBdiv!#6[~!#Iq+fram!$UYr!#C0&sep_!t-$!#:Cy7fs!#cDt!#E>/apart!wr6;ZifyClasses;rew_iff_rev!#JK2Peano2l!siC5mkre!z44!#Zf,6inj_l!#Fp{!u]&!#XV:fs!sC>snd!|^Bo!sG==mod_pos_b!$Gb?:comparison!$Gh=!sL/2!vIo3Lib9LiaTuning9zify_don!#NwF6!#S[|4ac_T".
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
  ltac2:(KReplay.run1z (kr_t_RT_sep ()) [] "#&_Xp%1p%2p%3p%4p'2g0000S10g000Nf0O1g0023S1!s-$NS12g003oS13f1O2g005TS14Q!s=$5mS15f1O2O1Q14g007NS16g008lS17f2O2O1f0Q12Q13f3O2Q!s_$Q15f4O2!t7$:FS18Q10!s%$!s/+!s@$`S19g00;7S1:!s?%O2S1;g00;WS1<!s9%f1f0O4S1=Q13O3S1>!sc%<7S1?f1f7!u$$<SS1@f7f0O2O2O2i202hipB0120O2i212lo!s4$1!tn$6Q17f6!u1$1!te2Q!t-$Q!t%$9O2Q1@f9!s|'!sv'!sV19Q1;Q!t{+2f0O4!tx$!sm&2f:!sm%:!sm1!tW,:!vb'!sv74!sv34f<!sv%<!sv'!s\65f1!s\15f=!s\%=!x:$2!tL,>!tL'!sh17f3!sh18f@!sh%@!xH$!w;$oS1Ag00=IS1B!sd/g00=cS1Cg00>AS1DQ!s%-g00>fS1EQ!s%&D!s/-!s%+!s5+Eg00?KS1FO1O1O1S1GO1S1H!s4'I!s/'J!s/%!s$1S1KQ1C!t$1!t=+E!s81I!s[,LO1S1MO1S1N!sv3OO4S1P!vD,9f5O4S1QO3!v^'Qg00@0S1R!v-/!tT1E!s%=!sG+HO1S1SO1!s$?S1T!t#7!u^;EQ!swEUO4S1VQ!u4?!wd+!u-5!sD;!s8%F!tKA!s$3S1W!tGX!s%+!y@$X!sy1YO1S1Z!s8/[!tD3\O4S1]!uy4\!x2C!tO/!w=2!tS+S1^!s/'_!tF1!tP/`O4S1ag00@PS1bQ1;O1S1cO3S1dO3S1eO3S1fO3!}y,B!#4x&!};%!z^-:f6O4S1gO3g00A0S1h!sH$0!s+$!#6q%Q10f0f0i221pi231zn2001122000120123123i241epB0124S1i!t20;f7O4S1jf0O6!tQ$0Q1Of7O3Q!t<=1!t27!t,'k!t,0<f8O4S1lf1!t,,Kf<O3!s3,=!uU%MS1m!s8%!s+$1Q1?f0fG!#4d$Gf;!#5N$!to'<!v`/IO2O1pB1000i252HxpB1125!#9%&1Q1?Q1KfF!sr%Ff:!sr1;O3Q!tJ&O!tJ+Q1KfI!sW%I!#7Q$!t>,JO2O1S1n!t5-!s\-H!s\%HQ1O!#6h%AiS1ofI!{w7!z#/J!yW%p!yj5q!sm$BPS1r!t_$Q1qO2!t=$q!us$2Q!s?%J!s?/J!u%/K!u%%sf0Q1@fKQ!sy&C0S1tQ17!w<$qfLg00DQS1uQ!#8`0!sE%O4S1vQ1v!#6,+v!#3rB!u[+!uK6w!sT7!s%+LO1S1xO1S1y!s_3zO4S1{!tII!sc4|!tD:EQ!t<%}!sW3~O4S20!t<I!sc321!uZ=MO1S22!sW33O4S24!t<H!sc55!t<:!#;O226O4S27!t4'!#9$'!#66L!#6v228O4S29!sf328!xR@!s{+Z!su1!t#/:O4S2;!t#4:!x5=!#7n1Y!sp'<!s}/=!s3/>O4S2?!w;@EQ!sY1@!#:|9!sT+!t<$S2AO1S2BO!uK2CO4S2D!#=?EEQ!sc%S2E!sf/F!tk4!sE0GO4S2H!uFB!sb,A!tm1O1S2I!xf7!xo/!#<#-DQ!#;_&!si/!#CZ1S2KO4S2L!{AI!sc4M!x^FDQ!#=-2S2!{a-S2OO4S2P!xVC!sY0QQ1`O4S2RQ1cO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3g00DkS2a!#6A$O2!#6N/7O3ep-!tg%bg00EES2bO1g00F1S2cQ!s3'QQ10f1O2S2dg00FoS2eQ1!#P&$GMS2fg00H1S2g!s;'H\S2hg00I;S2iQ2ig00I[S2jg00J;S2kQ!sQ&Q2hQ!sG$Q!sB%_S2l!#J2$KJ!tc$FO2S2mg00KmS2ng00LTS2o!sA$qO2S2pO4g00M7S2qO7S2rg00MWS2sQ2iO1Q2f!t7:N9S2t!sB7Q!tj9Q!te$Q!tH&KO2g00N]S2uQ2mO4Q!tK%vg00OD!se7f3O6S2wO7Q!th+!tL:vQ2rO7O8O8g00Oh!sK,jO2S2xg00PJf0f2Q2ag00Q<S2yg00Q\S2z!#?K$!s6$R<f0f2O2Q2zO3dg00Rh!vt%SGf1O3O4S2{i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__p!s4%:!yX'@f!w]%!#@++1O2f2!s7/!s3$@f2!sN$O2!#A}$!s++129!s+$:!#>w$MQ1OO2fMf1f4O4i2;7__arith!ta$;O6i2<1l!tR$<f0O!t2%qfKO2Q1ofLQ1w!#@:'!s3'?Q1wfL!#@S,M!s?/M!#@S-NO2O1S2|!tZ%N!sN$g00SeS2}!sL,O!sL%~fJg00TDS30!~G'!#UN4=Q15O3S31!#V4'Q!v,%Q!#V42!#D{&qQ!sv,!#Tg2Q1q!#UF$5!#S~&Q1qfP!sx%P!#V?2wg00T^S32!sl5Q1wO4S33!tl&4!ss,O!ss%O!ur$O2Q!#C1'33Q33!#3P'33!#5<3zQ1|O4S35!s@4~Q21O4S36!#<T33Q25O4S37!s@46Q1OO4S38!#>1528O4S3!#>K4:Q2:O4S3:!s@4>Q2@O4S3!#=~4CQ2FO4S3<!s@4GQ2IO4S3=!s@4KQ2MO4S3>!s@4OQ2QO4S3?!#7t$3@O3S3AO3S3BO3S3CO3S3DO3S3EO3S3FO3S3GO3S3HO3S3IO3S3JO3Q!#7`$33O2O3Q34e!t+$bQ2bO1Q!#7H%Q2dQ!#77%!#5I9!#5,AmQ2n!#53&wO2S3K!#5'&3LQ!#6K@!t$BpQ!#5z/3M!#5XB3MQ3L!#5X$Q2xQ2{!#4N$!#4B$!#49$!#41$!t{$@f0!}v,qf1!#3q+q!#3q,w!#3q8f0fPf1f4O3!#3V%4!s$$1O2i2=2l0!t6$=!#3_'wfN!#3_$OQ1z!#3F'!s3'?Q1z!~k$!s?'P!s?/P!#3_-QO2O1S3N!#3_$Q!sN&!#M/$wQ1zfRg00U9S3O!#M/&vQ1{!#=N+{Q2`O3!}C,1{!sE3_!yN+1{O2O3!sC/17O3!y[~!y[%zO2S3P!xd+Q!y[`3K!y[2R!y[DRQ3Q!y[Q!wr'w!y[/w!y[-z!y[<S!y[06i2>2l!#;`$>!yS+z!#89$ofRQ1|!y:+!s3'?Q1|fR!yS-S!s?/S!yS/T!yS%S!yS%T!sN%!#:/-U!sG%TfPQ!#:&7!#9t,W!uS%W!#9t8S3UQ1z!#9w?z!#9w3zfV!s{%Vf0O2S3V!#9z-|Q!#9u'35!#9d%W!s`,U!s`%U!uJ$O2Q!{f+33Q35!#9d+5Q3J!{f/35!sE3I!#66+5!{f&3W!{[~!{[%|O2S3X!zd+Y!{[aP!{[2Z!{[DZQ3Y!{[Q!yz'z!{[/z!{[-|!{[<V!{[%S3[!#6;4?2l!xb%?!{f+|fT!{f%UQ1~!{M+!s3'?Q1~!zw$!s?'V!s?/V!{f/W!{E%\!{f%W!sN&!#6;$|Q1~fXQ!#66-20!y/+20!#66$!sE,{!sE3_!ym/20!sE3^!ym+20!ym%!sE/!#6W~!#6W'~O2S3]!y'+^!yzaX!yz2_!yzD_Q3^!yzQ!x6'|!yz/|!yz-~!yz<Y!#6W2@2l!#fx$@!yo+~!#4t$ofXQ21!yV+!s3'?Q21fX!yo-Y!s?/Y!yo/Z!yo%`!yo%Z!sN%!#6W-[!sG%afV!#6WC]!uS%]!#6W:bQ1~!#6W?~!#6W3~f\!s{%\!#6W$c!#6W,21!#6W,6!#6W%d!s`,[!s`%[!uJ$!#6W26!#68+6!#6W$!sE,5!sE3I!#6v/6!sE3H!#6v+6!|/+3d!{|~!{|$21O2S3e!{,+f!{|a]!{|2g!{|DgQ3f!{|P!zC'1~!{|/~!{|,!wp%!{|8\!#6x&h!#6x4A2l4!t9$A!|/'21fZ!|/%[Q23!{n+!s3'?Q23!{@$!s?'\!s?/\!|//]!{f%i!|/%]!sN&tQ17Q21Q23f^!#6x04!#5s+4!#6x5!sE1_!sE/20!sE3^!#7?/4!sE3]!#7?+4!z6'!sG/!#7A~!#7A&23O2S3j!yL+k!zCae!zC2l!zCDlQ3k!zCQ!xW'1!zC-21!zC-3!zC<_!#7A2B2l!#tJ$B!z8+3!#5^$of^Q25!yw+!s3'?Q25f^!z8-_!s?/_!z8/`!z8%m!z8%`!sN%!#7A-a!sG%nf\!#7ACc!uS%c!#7A:oQ23!#7A>23!#7A223fb!s{%b!#7A$p!#7A-5!#7A,7!#7A%q!s`,a!s`%a!uJ$!#7A27!#6[+7!#7A5!sE1I!sE06!sE3H!#7`/7!sE3G!#7`+7!|P-3q!|E~!|E%5O2S3r!{N+s!|Eaj!|E2t!|EDtQ3s!|EQ!zd'3!|E/3!|E-5!|E<b!#7b&u!#7b4C2l6!t9$C!|P+5f`!|P%aQ26!|7+!s3'?Q26!{a$!s?'b!s?/b!|P/c!|/%v!|P%c!sN&!#7b$5Q26fd!#7b0!y3,27!#7b5!sE1!#7b3!sE1^!sE04!sE3]!#8%/7!sE3\!#8%+!zW-!sI/!#8'~!#8''6O2S3w!ym+x!zdar!zd2y!zdDyQ3x!zdQ!xx'5!zd/5!zd-6!zd<e!zd'z!#8-+D2l7!t1$D!z\+6fc!#7-1dO2O1f_!#7'Cf!tS%f!#im926!#7$?6!#7$36fe!sx%e!#im2O!#6},8!#6}%{!s],d!s]%d!$/d%!#6}08!#5x+8!#6}5!sE1!#6}3!sE1H!sE07!sE3G!#7D/8!sE3F!#7D+8!{k03{!#we+!{cp3w!za2|!{XD!#u$9w!#R<MOO2!t?+}!#v+D3|Q3}!{|G!s+$!#tU'!xh$0!{{$f!xm$1!xm'!y-+!#QT+O!|49!#tU+?Q1KfeO2!|D$LO4!#8#2!|C,i2E1s!$:'%E00021112<!s'$!s[$E!#8L+!sLDB!sLHA!sLH@!sLH?!sLH>!sLH=!sLH<!sLH5f<f0f1O7i2F1H!s9$F!s?&>f0f5O!#4e$Ff0O1!s]$!s0-i2G1!sl%G!#5+$!#3p$gQ!$A&$A!#;9&VQ1j!}G+1jQ1eO!$=g,DO!$LD%!sS+lO!$?w-i!s:$!#4m%f=f9O4S3~!$@Q-Uf9!sX0k!sX0>f:O4S40!$?|-Tf>O!$?|'Tf?O!$>S'T!#64&?f0!$>R+=!{F%!t='!sc$s!{7-!$?e1T!$>V'f<!s`1=!t8,U!t8+Q1T!#|d$@fK!$?e2LO!$@}$!$?b3T!$>2$@fJQ1!#a2%!#`U$TQ1UfK!#?w/1V!wE,V!#?w4!sE2!#?w2!sE2!#?w2!sE2]!sE07!sE3\!#7Q-1V!sE3[!#q1+V!#7Q-!sK/!#@@^!$-4\TO2!#7z/!#7>MU!#7>'O7S41!#7>'41!#?vG!x^'0!x^%0!x^+!s?'1O!#7-&U!#6m/!#?u$Lf1O2!#6U%6!~9-1!~9'!s:&@f0f7!~M?!~H5l!~%&!~H+]Q3~!wq+3~Q1dO!~H-F!~H1]Q40O!~H2]!}n,?f;O4S42!~H/\!$I6$!~H/!sX-@f<O4S43!~H/Wf@O!~H+WfA!}6,W!v{+f0!}5,?!}f/\!sc%!u6'MO!$KA'!~T7W!}H+f>!sl1!#3f,\!xA-W!$/X$@fM!~T&2|!~H7WfL!sM%LQ1\!~H/WQ1\fM!~H1]!|8,]!~H6!sE1!~H4!sE1!~H4!sE1!~H4!sE1\!tJ0V!sE3[O!~g/]!sE3Z!~g,]!~g1!sM/!~i~!~i>W!~i]\O2S44!~l-5!~l,5!~lNW!~l-\!~l/W!~l-\!~l6N!~l6@!~l6Bf0f9!~lP40!~M&!~l+aQ4!$@~+42Q1c!|\/H!~l1aQ4!xI$!~l/a!~:,Af=O4!~i/`!#<:$!~i/!sU-Bf>O4!~f/\fBO!~f+\fC!}H7f0!}G,A!}x/`!sc$2~!~Z=\!}Z+f@!s`1!#3x,`!x/-\!$8+'!#>02P!#>0:\!$/h$@fNQ1`!sZ%ofOQ28O!$/t+!s3%?Q28!$/t1!s?-PO2Q!$/e+!s?%!#3W$\Q28fR!#3W/29!x0+29!#Wr5!sE1!#Wr3!sE1!#Wr3!sE1!#3W2!sE2!#3W2!sE2[!sE0]!sE3ZO!#Xw-9!sE3Y!#Xw+9!#3v2!sO/!$I&0!#Y$|8O2S46!#O5&47!#PNZ!t??44!#Q\048Q!$GLF48Q47!#PFT@f!uM'9!{8,!$Ex1\!#YW,!sQ$:!#PL@@fS!{r$!$2c%4!#5//!$Ek'28!$2]+!|<-R!{{/!$2]0!s?-SO2Q!$2N+!s?$2}Q!$2?,3UQ28!#Yh?8!#Yh38fVO2Q!$1U/28!#Yb,9!#Yb$4;!sW,!$1U'28!ty$!{Q+33Q3!{2,39!#Yb5!sE1!#Yb3!sE1!#Yb3!sE1G!sE08!sE3F!|u/39!sE3E!#Z%+!|u2Q4;!#=`Y!|'F!{l@6!{l2<!{gD<!{gJ!t,$9!x/&1O2S4=!x?,2O2S4>Q!{I9Q!$274!sy$=!{:-!$21'2:!zy+!s3'?Q2:!$211!s?-!z;$!$1z'!s?%!#iD$8Q2:!$1z2;!#5V+;!#8P5!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1!#8P3!sE1Z!t'09!sE3Y!zx/2;!sE3X!#8o+;!#8o4!sQ/!#jp~!#jp':O2S4?!zr+@!{iC!{<I@!#jCP!tS$AQ!{<%4>!#7_%!s<$BO!$3[<7!#{@+!sx$!$C-'2:!$3U,!{;,X!zz/!$3U1!s?,YO2Q!$3F,:!#7O%!$37+3bQ2:!#7O?:!#7O3:f\O2Q!$2M0:!#7O,:!#7O%C!sW,!$2M+:!#7O4:!#5d+:!#7O5!sE1!#7O3!sE1!#7O3!sE1!#7O3!sE1F!sE09!sE3E!{t/3:!sE3D!#7n+:!#N]34C!#7pZ@!#7p`?!#7p1D!{ZDD!{ZN4A!xP&1O2S4E!x`,2O2S4FQ!{Z9Q!$3/4!sy$?!{[-!$3%+>O!$3%,>!{B&>!$3%2!s?,!z\$!$2r+>!#7p+:Q2>!$2r2?!#4U+?!#7p5!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1!#7p3!sE1Y!sE0;!sE3X!{A/2?!sE3W!#87+?!#876!sS/!#89~!#89'>O2S4G!{;+H!#89C!{]HH!#89P>O2Q!{Z%4F!#86%>O!$4M>!#832!$Db'2>!$4G,@O!$4G,@!{=&@!$4G2!s?,_O2Q!$48,@!#83%!$4%+3oQ2>!#83?>!#833>fbO2Q!$3?0@!#83,;!#83%I!sW,!$3?+@!#834!#>w+3;!#835!sE1!#833!sE1!#833!sE1!#833!sE1!#833!sE1E!sE0:!sE3D!|7/3;!sE3C!#8R+!#AH5Q4I!|$~!|$%@O2S4J!|$+K!#94`G!#941L!|UDLQ4K!|UQ!{0'>!$,,->!#RT,@!|c9Q!$4a4!t%$!$E?+@!$4[,CO!$4[,C!tA&C!$4[2!s?,!{e$!$4L+C!#9<+@Q2C!$4L2D!#5X+D!#9<5!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1!#9<3!sE1X!sE0?!sE3W!|J/2D!sE3V!#9[+D!#9[8!sU/!#9]~!#9]'CO2S4M!{d+N!|[aJ!|[2O!|[DOQ4N!|[Q!{#'@!|[/@!|[-C!|[;z!#:9/!$GZ+C!$Ew$ofdQ2F!|:+!s3'?Q2Ffd!|S-e!s?/eO!#fC,f!#iS&@ff!sK%!$7O-g!sD$b!$7OCi!u@%i!$7O:C!#;/?C!#;/3Cfh!sx%h!$7O12F!#;5,<!#;5%P!s],g!s]%g!uA$!#;52<!#8d+<!#;55!sE1!#;53!sE1!#;53!sE1!#;53!sE1!#;53!sE1!#;53!sE1D!sE0;!sE3C!~0/3<!sE3B!#;T+<!#Uv74P!}y~!}y%FO2S4Q!}&+R!}yaM!}y2S!}yDSQ4R!}yQ!|M'C!}y/C!}y-F!#E;;h!$y38!t0$!$I:+F!$@|$ofgQ2G!}o+!s3'?Q2G!}D$!s?'h!s?/h!~0/i!~0,i!sK&!#;i$FQ2Gfj!#9_,vQ2H!#7d+H!#;i5!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1!#;i3!sE1W!sE0D!sE3V!|~/2H!sE3U!#<0+H!#<0:!sW/!#<2~!#<2'GO2S4T!|@+U!}7aQ!}72V!}7DVQ4U!}7Q!{T'F!}7/F!}7-G!}7<k!$\s0!t$$!$Ke+G!#:\$ofjQ2I!|n+!s3'?Q2Ifj!}/-k!s?/k!}//l!}/,l!sK%!#<9-m!sD$h!#<9Co!uG%o!#<9:G!#<9?G!#<93Gfn!sx%n!#<92I!#<9,!%9%%4W!s],m!s]%m!uA$!#<92=!#9I+=!#<95!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1!#<93!sE1C!sE0<!sE3B!~X/3=!sE3A!#<X+=!#Z?94!%#U~!~I%IO2S4!%#U'4!%#U`4T!~I2!%#UC4ZQ4!%#UP!|n+G!~I/G!~I-I!~I<n!%6g:H2l!t6%H!~W+Ifl!~W%mQ2K!~>+!s3'?Q2K!}k$!s?'n!s?/n!~W/o!~W,o!sK&!#<`$IQ2Kfp!#:V,vQ2L!#8:+L!#<`5!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1!#<`3!sE1V!sE0H!sE3U!}M/2L!sE3T!#=#+L!#=#<!sY/!#=%~!#=%'KO2S4[!|g+\!}^a!%'914]!}^D]Q4\!}^Q!{u'I!}^/I!}^-K!}^<q!$rv2I2l!$0U$I!}V+K!#;R$ofpQ2M!}=+!s3'?Q2Mfp!}V-q!s?/q!}V/r!}V,r!sK%!#=/-s!sD$n!#=/Cu!uM%u!#=/:K!#=/?K!#=/3Kft!sx%t!#=/2M!#=/,>!#=/%^!s],s!s]%s!uA$!#=/2>!zv+3>!#=/5!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1!#=/3!sE1B!sE0=!sE3A!#3#-3>!sE3@!#=N+>!#^2;4^!~p~!~p%MO2S4_!}y+`!~pa[!~p2a!~pDaQ4`!~pQ!}7'K!~p/!%Z+,!zp%!~p8t!#=P:J3l1!%M:$J!~y+Mfr!~y%sQ2O!~`+!s3'?Q2O!~5$!s?'t!s?/t!~y/u!~y,u!sK&!#=Q$MQ2Ofv!#;G,vQ2P!#8b+P!#=Q5!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1!#=Q3!sE1U!sE0L!sE3T!}o/2P!sE3S!#=p+P!#=p>!s[/!#=r~!#=r'OO2S4b!}1+c!~$a_!~$2d!~$DdQ4c!~$Q!|>'M!~$/M!~$-O!~$<w!#=r2K3l1!%Q_$K!}x+O!#<>$ofvQ2Q!}_+!s3'?Q2Qfv!}x-w!s?/w!}x/x!}x,x!sK%!#=s-y!sD$t!#=sC{!uN%{!#=s:O!#=s?O!#=s3Ofz!sx%z!#=s2Q!#=s,?!#=s%e!s],y!s]%y!uA$!#=s2!$+-+3?!#=s5!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1!#=s3!sE1A!sE0>!sE3@!#3I-3?!sE21c!#>:+?!#`<=4e!#3:~!s2$QO2S4f!~C+g!#3:`b!#3:1h!#3:ChQ4g!#3:P!}X'O!#3:-O!#3:,Q!#3:;z!#><:L3l1!|J%L!#3B'Qfx!#=?+QQ1`fy!x`,1vQ2R!#8/+R!#=?5!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1!#=?3!sE1T!sE0P!sE3S!};/2R!sE2!};-2R!#=^@!s]0!$]H|4f!|M2i!}DD!$]=9!%-eN`!%-e+4j!$]EEiQ4j!%-eWQ!%-e2!$eL%!|}'!}x+!s?%!}x5!$]?+?Q1\fzO2!~0$[!$]?1!}y$!%'0CK!sLHJ!sLHI!sLHH!sLHD!sLH!%0f~!%0f~!%0f~!%0f@B!$qL5Df0f;!$qLP3Q1cO3g00USQ1nf0n010!s#%i2M3Hin!sY$M!tc%1!sC'21100!s3%!sF01!sF11!sFk!$oQ$Mf1f0O2!v;$!sN%12!s/&!u}-!&[m$2i2N1x!sQ112N!sQ11!sw7!sL%i2O2H!us%O!tKNNo").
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
  ltac2:(KReplay.run1z (kr_t_RT_sep ()) [] "#/dLp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g0023S11g00<7S12g00=cS13g00?KS14O1f0O2S15Q12f0Q!s?$>fS16Q!s%,4O1O1S17O1S18O1S19O1S1:O2S1;O2S1<g00V0p,2Σp,1mp,2HAO3Q11Q!t>$WMg00XjS1=!sI$!ss%>g00ZEQ!s:0?O2S1@!s^+[aS1AQ1AQ1?g00\>S1B!tn&AS1C!te+DQ13!tu$C!s+'!sB,EO1S1FO1S1GO1S1HO1S1IO2S1JO2!s]$C!s%@!se$KO1S1LO1S1M!s{%NO1!s$'S1OO1S1PO2!tv$>!szF!s%%6!s2:!s%2!t+$Q!t8%RO1S1S!s2%T!s,%U!tX,!s$=S1VO2S1WO2S1Xg00=IS1YQ!y0$\[S1ZQ1?Q1BQ!vf&!u_$[O2S1\O2S1]g00SGS1^O3S1_O2S1`O2!wh$@Q1`Q!yn$];S1ap,1WQ1?f3g00^\S1b!xF$f3O2S1cO4g00`6S1dp,1Wg00aZ!xh1ef3O3O!z?$!s~&Q1XQ1_!s/$!t&+7Q!s}'7O2O4Q!su%Q1ef7!sd'XQ1_g00c5!zL3g00dQ!t@&!u,%en!tR1f!s=%gOS1g!sO0hn!s50jM!s50kk!s50mJ!s50n!sq010Hg011lS1h!s=&g013G!tV1ig014d!s:1jg016A!s:1kO4!t2%<SS1lQ1Ag017`Q!t%+O1Q1DO2Q1\!wx&!sJ&9?!sJ13!~H-9!yM+2!y&-!ze/!|g&mO1S1nO1S1oO1O2!t0$g01:!tN0g01<?!s4'2!s$3S1pO2S1q!xR1<!xR+<O2S1r!xU0<!xU'fQ!s^&!v},p!sn1@!sn+@!yB2@!sk'!sb30Q1<g01=_S1sf1!sf+1O2S1tO2pB1000i201cpB1120S1u!s^%g00<oS1vQ1lf0!vP$4!v`%lQ1:f0!v=%Yg01?=Q1tg01@\O3!su%!sp%!tM+!#5R&1B8S1wg01BXS1x!t1$1C8S1y!ta-zO2!w%$DRf!ww&1g01F5S1{!sW%FJS1|!s~$zg01FgS1}Q1tO1O3O2g01HCS1~!sE$!tN%1Q12Q1^f0O2S20!uB&wQ1xg01HdS21g01JBS22!v8+2O2O1S23O2!xr'Yg01K^S24Q2!xn%L@S25Q21Q23g01L^S26f0O1O3g01M>S27Q!s~$M`O2S28O3O2i211ipB0121Q1zO3O2!wA'!vJ-Yg00Q<S29g01O>!|Z,P]O3S2:!uI$Yg00F1S2;Q10O1Q!vZ'0O2g00@PS2<!s?$!wP$120!t2%!x?'1Q=S2=!v3'!x@%f!w'$2f1Q1:!ue&Q!u`&Q!u['f1O3Q28O3g00:`S2>!tY$wf2O1Q!wS&!tV&3O2Q1}Q1c!wW$!x},!u_'1!ue&!uD'Q2;!t9&!wG,0O2O1Q2<!s?$!u?1!|t+2?!|#1D!sd+D!|#2D!|#$1Q1uQ2?f1fGfFO2Q1sfG!sY+G!~I&!yD+g01Q\S2!||,HO2S2AO1S2B!vL$Q2Bg01S;S2C!sb+Y!uH$Z!sA%T[S2DO2Q1^!#>q+1V8S2Eg01VUS2FfHO1!zH%!w&$2Q!t-%G!z5%S2HQ!t:%1Q1lQ2BQ1AQ2HQ!s^%!t~6X9S2I!sj&J!tr&Jg01YVS2K!tr5JQ!tm2Q2E!y$$EO1S2L!tg&10Q1}!s{&M!tg%Q!t+%1Q!}F$Q2M!s4&!}&1!|x0!uV&!vj'IO2S2NO1S2O!|q-!z23OQ!|b'!z7$O2!|K&2M!u$&~!sM$1Q21p-0f0g01[4S2P!sB$5!v8'Ag01[PS2Qf0!#DA%2RQ2FfJ!#3a$YQ10fJg01]2g01^T!t?$1S2S!}W%S2TQ2TQ2Pi222sti231nn0112200040010123!s'$00!tm$2Q2GO3!vl$H!#9`&:O2S2UO!#8w3!vV&!{$+IQ2N!zw0I!#7x&!xS&Q!zN-J!#4R$V!xW&VQ!zF7!sU,KO2S2WO1S2X!xf72FfK!zK3!sT$Y!zK'ZQ2X!zK,X!zK$Z!s^&!zK3Q2I!se&[!tm&[Q!zA7[!tY8!z92!sn$\!z9'[!z90\!z9TLO2S2]O1S2^!v_%_!z<:^!z<;\!z<9Q!z72!y|%M!y|-MQ!yl,`Q2`Q2P!yaCY!ya&ZQ!yV>!x\-!uP%a!xP:LO1Q2_O2S2bQ2a!x;,a!x;$b!sI&!x;8!s~$c!x;&c!x;8c!x;G!sn$d!x;'c!x;0d!x;TMO2S2eO1S2f!#3N=f!x8;d!x8ON!x8-N!x8-gQ2g!x8F^!x8&b!x88!t8$!~f+MQ2e!~f0M!~f'!~76N!#;q$!x_8O!~12!sZ'OO2S2hO1S2i!~='j!yU$!s:$k!y0,k!y0$j!sr&!y08!sY$l!y0&l!y08l!y0G!sn$m!y0'l!y00m!y0TPO2S2nO1S2o!~E%p!y3:o!y3;m!y3OQ!y3-Q!y3-qQ2q!y3Fi!y3&j!y3=!xA'PO1Q2pO2S2r!wx$!uZ$s!wx,s!wx$r!sQ&!wx8!sY$t!wx&t!wx8t!wxG!sn$u!wx't!wx0u!wxTQO2S2vO1S2w!~&>w!wu;u!wuOR!wu-R!wu-xQ2x!wuFo!wu&r!wu6!t6$!~$+QQ2v!~$0Q!~$'!x>'R!}Y:RO2S2y!u~$!v}$@Q!s4%!xV'!~_,SO2S2zO1!xg$!sz$S!#=`2zO1S2{!~I'|!sJ&!y38!sQ$}!y3&}!y38}!y3G!sn$~!u4'}!y30~!y3TTO2S30O1S3!v/$S32!y6931!y6;~!y6OU!y6-U!y6,33Q33!y6F{!y6&|!y6;!x-$30!wz/TO1Q3!t3$4!s5&!we7!uz%5!we%35!we735!weF!sn%6!we&!sw%!we'36!weTUO2S37O1S38!}r=38!wb:36!wbOV!wb-V!wb-9Q39!wbE31!wb%34!wb4!t4$!}p+UQ37!}p0U!}p'!}30VO2S3:!x7/V!}323:!}{,!u4&!xF5!su'WO2S3;O1S3<!xR&<!xR8<!xRG!sn$=!xR'<!xR0=!xRTXO2S3>O1S3?!}9%@!xU:?!xU;=!xUOY!xU-Y!xU-AQ3A!}9F2!uu&B!}A&!wa$W!wa/3B!w\'!xv7!}&/!uk$C!wV&C!wV8C!wVG!sn$D!wV'C!wV0D!wVTYO2S3EO1S3F!}&>F!wS;D!wSOZ!wS-Z!wS-GQ3G!}&F?!wK/XO1Q3@!w>4!t>$!}4+YQ3E!}40YO!#Rh2!|C,Z!zN%H!wh&H!#:S7!sU,[O2S3IO1S3J!w|G!sP$K!w|'!#XH/3K!w|T\O2S3LO1S3M!u+%N!x#:M!x#;K!x#O]!x#-]!x#-OQ3O!|TI!uu$P!x//[!|T0P!|T8!wB3!ui%Q!w6G!sP$R!w6'Q!w60R!w6T]O2S3SO1S3T!|4>T!w3;R!w3O^!w3-^!w3-UQ3U!|4FM!w'/\O1Q3N!vv2!t<$!|2+]Q3S!|20]O!#P42!{[,^O!#P4:!wE1!sV'_O2S3VO1S3W!xO'IQ3!#<j%!wV+W!wVT`O2S3XO1S3Y!wV>Y!wV;W!wVOa!wV-a!wV-ZQ3Z!{cI!uw$[!w^/_!{c0[!{c6g01`5f`f_O!#9@-3Q1MO1S3\Q2Ff`!tg%2!s2&!sD$!zb$]!v-'!x-&!sE%3\!w|&!sx/!sp%a!sp-aO1Q!sh6a!sh/!yX1b!w]+b!#jP1b!#6m/!t:%c!t:-c!t:9d!t:/g00T^S3^!t?-e!t?+eO2S3_O4S3`!tE-eO3S3aQ3^g01a_S3bp,1Wg01cCS3cg01dcQ1?O1S3d!sg%e!$#}08!#~X'3f!ub%!sh+fDS3g!tQ$O2S3h!{4$_O1S3iO3S3j!sO,gaS3k!#g\$i;S3l!sZ&!xm&e!#Cc2_O1O2S3mO1S3nO2S3oO!#tk$jXS3p!#k^$k5S3qg01kRS3rQ2@!s\$Q3oO!y-%KO1S3s!yS$3S3tO2p,5R_prbQ3eQ3fg01koS3uQ!t3%v!ye$^Q!t<%wg01lTS3xQ1DQ1IO2S3yQ1lQ1^Q1DO2S3z!sU&1IO2!s?'J!#s~,000S3{!sK'!sY$|Q2Pg01m<S3}!s}%f1O3pB0000i242Ha!|0$4S3~Q!sS$!sd'!s~/124S40g01m`S41Q2Ffh!y2&S42!sW&!s;%O!s5'!sC%3!st'!yg$j!s[&!u$244Q41!#55-iO2S45O1S46Q2DO2S47!sn&46!t/+!s?%8!t/-!sg,kO2S49O1S4:!sN$!t?3;Q41Q1?Q1!ts$<!sj'?!t'+!s?%=!s4']O2S4>!sj1?Q!wn&[O2S4@Q!wc,[!wc,!sm$A!s_1B!w-&!wV&[!wV,!wP&4C!sH&4=!wH1D!vF$!#Ku+mO2S4EO1S4F!v,&G!vF'FO2Q!v;0!s\,oO2S4HO1S4I!v;8Jp-0!s%+!#8Y&!s%,g00@0S4Kg00EES4Lg01nQS4Mg01o=S4N!#z6$ofS4O!s1$20OS4PQ4Pg020nS4!$2E$4RO2S4SQ!sV&21MS4T!s1%26S4U!t:$3Q1NO1S4VO2Q!st$Q4PQ!sg$2S4WO3!s;'QO2S4XO3S4YO3g022_S4ZO2Q2<Q4L!#9n$;!s0$g023KS4[!s\$!s+,g00FQS4\Q10f5O2S4]f6g023iS4^!#|k$4f2!sW'!sL$6O2S4_f6Q!sG+S4`O4f1!sL04O2S4af3!sL,O4S4bg00FoS4c!s:$g00GMS4dg00H1S4e!s;'H\S4fg00I;S4gQ4gg00I[S4hg00N9S4iQ!sQ&Q4fQ!sG$Q!sB$J;S4j!sB;_S4k!ue%LTS4lQ10!}]&mg00N]S4ng00KJS4o!wE$KO2S4pO4g00M7S4qO7S4rg00ODS4s!t27f8O6S4tO7S4ug00MWS4vQ4gO1Q4d!sV7Q!u=9Q!u89Q!u3$Q!u-%1^O2S4wQ4nQ!t|&nO2S4xO4Q!tw%yQ!tr:9O6S4zO7S4{Q!tmw!tb/!}W$|!tb+}!tb;:O6S4~O7S50!tbD!tK@!tE%4O2S51!tV-!$5#%2S52!t['53Q!wc}!$2y&S54!tT-6!s<+5!tT&!v-;;O6S56O7S57!tt,!tF?!ud$g024GS58!s7$!s+%2g024jS59!tk-DO2S5:g025MS5;Q1HO1O3S5<O3g025kS5=!sS,4VO2S5>Q55O3O3!u+&O8!s$'g00Oh!te,hO2S5?g00PJf0f2g00DkS5@Q29g00Q\S5AO2S5BQ1Y!s9%R<f0f2O2Q5AO3dg00Rh!tp$^f1O3O4S5Ci254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#H=$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__p!sz%>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%A!#9<@!#Eb'f4O2f6O2S5D!#H+&^!s6%Ef8O2S5F!s=,5O2S5Gf:O2S5HQ12f3f!{Q$I!#Hf,4O1f6O2f=O2S5JQ12f5Q1AQ1Af6Q1J!#D%$4Vf7!#IU$!#;@-!s+8128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q12fo!$+]$5KQ12Q4IQ2CO2S5LQ12Q2IQ4HO1S5MQ2KO2S5N!s<$Ffo!#H\%S5OQ5M!s8'4IfoQ1?Q1>f;fDfTfjfnO?i2B7__arith!xp$Bi2C7__sat33!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$Ei2F!s7&6!s7$Fi2G!s7&7!s7$Gi2H!s7&8!s7$Hi2I!s7&9!s7$Ii2J!s7%40!s7$Ji2K4cstr!s4$!ut$1>Q3eO2eQ3vQ3wQ3yQ3{Q3~Q40Q42Q44Q47Q4;Q4<Q4?Q4@Q4BQ4CQ4DQ4GQ!#?zBQ4KQ4Lg026NS5P!#?;$Q4SQ4XO3S5QQ4M!s:'XQ4SO3Q4ZO2S5R!#>b6Q4bQ!#=2%!#5p;u!#6:C!#9RC!#88a!#5</1Q5<O3S5S!#59&PO2S5TO3S5UQ4n!sM'5!sE'VO2S5VO3S5W!#7/'!#8ZW56!ttB2Q4n!tD'!{o$X!#9v'YO!#8&J!ua/SQ!#7E$5>Q52O3O3!t+&3fO2O3!uc$W!#7M3Q5?Q5C!#6B$!#66$!#6,$!#5}$!#5u$!#5m$!#5e$!#5]$!#5U$!#5M$!#5E$!#5=$!#55G5DQ5FQ5H!{`$AQ1Af3!#4,$!$SK%f5!wM$O2Q11f=!#4U%!$BM%!sX&!sL&!#4b+6!sE$3f!sg%7!x6&Z!#4t~!#zz$!#6V&oO2S5[Q5LQ5NQ!#4L1Q1>foQ1?!#4L%ffnO?!#4A$!#46$!#4'$!#3x$!#3m$!#3b$!#3W$!#3L$!#3A$!#39,A!#S;$O2Q1WO2eQ10Q2!xm$!#8>0!vT%f2!v`&S5\!#\t422Q1c!sR$3Q!$H]%27:S5]!$Jt$O3S5^g028Xf4f3Q5]f2O1f1f0O5S5_!#:L&lQ1?!#9i$`g02:;S5a!s8$f3O3S5b!x<$!u/&5bQ2Ff!$M7%AQ5`!#NA-4O2O1S5c!xo&Q12Q5cQ2!#m[&!#ZB&4!#^1+!#SH%4!#\/0!s$%S5d!to05O2S5eQ!tj%5f4O3S5fO2S5g!tm-fQ2Ff5!tm+e!tm/5!tm%h!tm/h!tm55!tm45!tm5S5iQ1v!x<'cQ3dflO2S5j!xF$g02;YS5kQ1?f6!tz$4S5l!{k+5l!w4%mQ5jO2!$&I&!u\%7O2!uY&7f6O3O2S5n!uV-!s@$8f7O3Q2Ff8!u_'!sb%8!$&b$!uf'8!uf%o!uf/o!uf58!uf48!uf7p!tT39f8!tT%9!tT19!tT19!tT%q!sl%r!tW'q!tW59!tW49!tW3S5s!w=3pO2S5t!|]%!w8%:!ti$4S5u!w8,u!#BT$vQ5t!w8,!uA+;f:!uA%;!uA1;!uA1;!#g4&S5w!u0&2@Q1rO1!uC5<!uC4<!uC5x!sl-!t2&=!#iz$CO2S5y!sx0=!sx4=!sx1S5z!v;3tO2S5{!v;/>f=f<O4S5|!v;,|f<O2S5}Q5{!v;,!tb-?!tb-~!tb0@!tb4@!tb260g02=7fAf@f!tL$O5S6!#gF$!s\%!wJ'Af@O3Q2Qf?!sz$!t|%!s\$O4!#lz'1[!sH,!zM+!s8%f?!$$K$AO!#`<'!u/$!z}%62!tA6BfA!tA%@!tA-B!tX$4O3S6!tD1@!tD4@O1f@!tD%B!tD-@O2S64!tE%5!wX3yO2S66!wX/C!tV$4S67!wX+67fAO2S68Q66!wX'!u11DfC!u1%B!u1-DfCfB!u1%9!u10C!u14CO1fC!u1%E!u1-C!vM':!sf0DO1O2S6;!si0DO1fD!si%F!si-DO2S6<O2S6=!ur3}O2S6>!ur/GfFfEO4S6?!ur,?fEO2S6@Q6>!}a-!tV$!t6$S6A!tV0GO1fG!tV%I!tV-GO2S6BO2S6C!sU0HO1fH!sU%J!su%D!sX&HO2S6E!u'2p+01!sl$F!u-/KfJfIO4S6G!u-,GfIO2S6HQ6F!#3i/2QfJO1fJ!tB%L!tB%I!tB&KO2S6Jg00U9S6K!tG3!v#$L!tG/NfMfLO4S6M!tG,MfLO2S6NQ6!s-$OQ3u!#u&3!st+P!tN%QO!v1%^Q1wQ6!$C`$!#L&-!#g'$3\O2S6RQ3zQ43!#f{&B!s@,S!#e;16T!#g'/3\!#g'36U!#kU/!sh0!sF$VQ41Q2Fp+01J!#3Q'!sR$!s;+O2Q!#kH0p+01L!#kK7!#kH0p+01!w7$WO1S6!$Uy&!tW%X!#h$2!s\0M!#z8'!t-3!#O>4!#iB-p+01OO2S6YO1S6Z!t@0Z!#iB;p+01QO2S6[O1S6\!#i{$6]!#G81!#Hx:4KQ4LQ5PQ4X!#P00!#h9'!s%%RO1S6^O1S6_O1S6`O2S6a!#PS%!#PP8!#h/2!#g6%3O2S6bf4!#g\,6cf4!sJ'af2!s@/d!#gv$!s7'!#QKC!#`=9!#_H86O6S6e!#_;EQ!#Nq+6f!#P7[4r!tW;7O6S6g!t#]yQ4t!sd]!#fHKC!$~`,6hO2S6i!v5+jQ4zO7S6k!#R-O!#Q}$1Q!#bz$5:Q5;Q1MO1O3S6lO3S6mQ6l!#R1%<!t:+n!#R2_!#Q~O1f4Q1;!#;U'3\!z~%of6O2S6pQ11Q5Gf8!#;v+^f4O2S6qf:!#6q'2Ef4Q6SO2S6r!s-$Q1JO2S6s!#QcW!#QW;6\!%#xK!s%V7O1S6tO1!s$[S6!#H-%2IQ!#4X$v!#a%$6w!s<$F!#4u$!#a+$!vW$!#R6%ZO2Q6v!sG-6\fZfWf\fefuO<!#SeXi2L!#`9%1!s7$Li2M!s7&2!s7$M!#T//2EfN!x$%!x,+!#;}:FO2S6x!#;}$y!#;}/y!#;}36RQ6TQ6UQ!#:f-K!$#;&6z!#:i/K!#:i9M!$#686{!#:l4LO2S6|O1S6!$Qf$S6~!#9U&}!#:o?NO2S70!#:r7S71!#:uFPO2S72O1S73!#:u-73!#:u?RO2S74O1S75!tI6!#j{B!s%4!#;2$!#;++!#;%1PQ6`O1S76O1S77O1S78O1S79O2S7:!sZ078O2S7;!#}O'>^S7<!s1%?GS7=!s1&hS7>!#rM&7?!sb'7O2S7@O3S7A!s{16O2S7B!s:&6aQ4YO3!s$'Q!#}b8!#<T6!#<Z,!u1$Cf<!#</+!#<f-!#}e+!sY-;O2S7D!sY0!s2-!#}t-!sa4:O2S7E!#~N-!sm03!sY6<O2S7Ff7!sM-5!sA&!w%$GO4O4!#>5E!#9aJ!#:g%!t&$HQ6lO3S7I!#9Y4!#hde!#x=+!#KM$7JQ5!#es%!sA,!~2$S7K!tEtLO2S7LQ7JO3g02@FS7MQ51!t5g!t/&GO2S7N!#iO+6uO2S7O!u?m7LQ7K!w]&!#ir-5Q7IO3Q7N!#z$'!#A,wm!wo-FO2S7P!#?d&7Q!#CL:>O6O7S7R!#Bf~!yP'mO1S7SO2S7T!tg+U!tg;?!tg%V!tg~!tg%7O2S7!#n9&S7X!t_;@!t_%Y!t_w!$&L/EO2S7ZO!$&G@AO6!#q=Q1!~&$S7[!z]65<O3!#qV+7Z!$%j7!#qKfi2N4__x!sR%Ni2O4__x!sZ%Oi2P4__x!sb%Pi2Q5__x1!#S]$Qi2R!s5$!$$\$Ri2S!s5$!$$]$S!#GJT!s%;!#Aq&7!#F{$7\!#At,!sC$f<f2O2!#9-$]!#]J'f:f=O2f!w#$^Q12f=!#3d%_!s\+=O!t&$1Af6Q2Ef;!t/&`O2f>O2O2S7a!#I#+:O2fAO2S7b!#Hr+<O2S7cfCO2S7d!s=,;O2S7ef!yL$f!s='!#E^%;O2f!#Z^'f9!u+%g!tU&;!#tQ-<O!$&5H!#IrT!#tW-N!s+$O!s+$P!s+$Q!s+$R!s+$S!#JJ?p+01RQ1!#Ki%75Q!#Hk,!#BN$hQ2K!s9&F!#Bh$!#Hh%2QfYO1Q2@Q3IO1Q!$XK%!#bE$[fZO3f[Q7h!s\-75!t<&?fY!#],%[fZfYO4f<f>fFfKfOf]fffv!#IW$I!#IHX!#I=$!#I2-i2T1!sI%TQ6OeO3i2U2_H!{4$Ui2V2Y!$1%$Vf1f0O2n200100!$RW$!s/$0!|>%Ti2W2Y!|+%W!sREX2Y!|g%X!sR?212T!tX'Y2S!tX%Y!t+EZ2S!tX%Z!sRE[2S!tX%[!sR+1!tX9i2\3Hn'!sS$\i2]3Hc!s3%]i2^2!s?&^i2_2i!s2%_i2`2!sJ&`O5Q3^Q3jQ3t!$Nf+hQ3i!$-d5!#La3!$L>'S7i!#I}%!s;%!#L[3fl!#LX87jQ41Q!$Kk%S7k!sZ&4:!#LA44EO1S7l!#L57m!#L58!$IV%S7n!s~'IO2S7o!$J7:qO2S7pO1S7q!t58r!#6FA!#Kj2!$IT%Q4T!s+$!$IJ'!#TbF!%UI%S7s!#T8/7!#Tu%S7u!#EV$vQ4WO3S7wQ4XO3O3S7x!#K6;!$26~!$26M!$BXD!$A+O!#=[02!#=V&5Q6lO3O3Q7O!#=[5!$/x~!$/xB5IQ!$=/27\O2Q6uO!$=$~!$=$%q!#92+!#}0$S7y!#95&!{b$z!#95,fq!$<z&7{Q7z!s8'7qfq!$<z%=fFfVflfp!$/T_!#8K/!}R$>Q3h!$;s8!#45-7iQ7jQ7kQ!~a87nQ!}j>!#j\-!$;P0S7|!#TS7!#ib04!#Sa8\Q10f2O2S7}!sI1!#ivZrQ6e!#h,^!#hk^}!#hk_zQ!#k8/!#fz$S7~!#f}~!#f},Q!#Dr$2O2f4!#fc$6qf!%+<&2Q1^f3O2!#f~%f:Q12f3!$9y&!#f^lS80!$9:0qO2Q!}$%7zQ13Q7tO1S81O2Q!|q4!|k&p!#dXZ!|i:AQ2Efe!#dBEf!%Du%S82!#d<-82O1S83!#d?Bfk!#>\&84!#>\+k!#>\6m!#>\885!$dF1lO2S86O1S87!#=p$8!#=_&87!#d3;fnO2S89O1S8!$d;78;!#d3BfpO2S8<O1S8=!tF&>!tF'=!$bF<rO2S8?O1S8@!tF8A!#?/J!#b7'!#bK$6^O2S8!s:+W!$I\$8C!#bJKaf2Q4]!#4c-`!$`20!#`Bk52!#`7$8D!#rj58E!#3_Y7Q!#v2~4nQ!$Z>'S8F!ucB5!#_-+81O!$\L&O7S8G!tnC!#vn-!w-W!$LI,7ZQ5VO3S8H!u/+I!#XdO!s+/1Q8DO3S8JQ7OO3Q55O3S8KQ4nQ!t,+!#B#u!#WC;!#4`&1!#4`2!#80'6O2f7!#80&Q12f4!wR%!#88,7O2S8L!#x#,1Af4!$KW,5Z!s@-!$K?$2Ef6!#WC$8M!#B|%!t4%Af8!$L&%!#C2p!#8v$8@!$>a%2Q2Ffr!#Tj'!s2%8@Q1>Q2IQ!#3_$NfrQ1?f<f>fGfWfiO=!#8xj!s+$T!v1&3hQ3iO!$KK35\Q5^Q5_Q!$HN$5gQ!$Fj/gQ1?!#7Y$O!#7F$!$FW&5mQ8OO!$5P$5nQ!$D_$5rQ!$C9/!sd$pO2S8P!uf$<O1S8QO2Q!$C3&5vQ8P!sl'wQ!$AY$5yQ!$@j/!sl$tO2S8R!#8a-!s8$SO1S8TO2Q!$@p&5}Q8R!sx'~Q60Q61Q!$>N$63Q!$=8/!s~$yO2S8U!s~/!s8$!%,,$!$=;&68Q8U!s{&69Q!$;v$6;Q!$;;/!su$}O2S8W!su/!s8$X!su%!$;>%6@Q8W!su'AQ!$:Q$6DQ!$:,/gQ1?p!$:,%8Y!#x_1!s;$ZO1S8[O2Q!$:6&6HQ8Y!s~'IQ6Jg02@mp+01EfNO2g00BPS8\!#`x$!s='3S8]g005TS8^Q8!%6\$!sJ/FfOO3S8_Q8^Q8_O1!tq,!&'w&Q2Ep+01G!|w$O2S8`!#ag$8a!u+2GO2S8bO1S8c!$;%'PfOfNO4S8d!}s+8dfNO2Q8aO!$AC,!sf$fPO3S8eg00AMS8f!s=&HQ1!%w6$!$S56tO1fR!$S5&Q5]!%W~$!%/f$!u4'f!#4@$S8g!$NM'2fS!%-[$!sL$!s:%3fT!$JV$3!vC$!uu-f3!ur&Q2@!%s+$!$XR%5c!#`i%!$CV05fV!$CV$!%NT$!v$%5fVfU!$F|$!#6,$QfVO1fV!#3?$6!tB%!wB:P!wB+h!wB&iQ2IQ72O1S8j!t1+7fXfWO4S8k!w3,kfWO2Q8i!#5b%12V!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]pB012`!#ey0!wR$!t#$!w\&!%vx:!$'7/IO2S8lO1fQ!wl/P!wl5p+01J!u^+m!vi%!s;$fR!wr3p+01KfS!wu$p!$'C'!vS2K!ss+nQ2@Q6WO1S8!$SF%!x8$6|O1S8p!x17p+01MfU!x4%T!x4,!s>&fT!x71UO1fUO!#fK&!%eN$!$D/'!te2O!te+q!x:&rQ2IQ6Y!t41OfWfVO4S8s!x:,s!yD$8r!#J%1!sa%S8t!#Ix/tO!$/6GT!$Bv6TO!$/38V!$BvIUO2S8uO1S8v!$,e-8v!$/,?WO2S8wO1S8x!$B|YYO!{x$y!tC0y!$/&?[O2S8zO1S8{!$/&>!#A+6!#J%:@!#J226a!s8'<!s+$!$-&&6_O2S8|O3!#aO%!#J<P!s1%!#J0$f9Q!$'S$S8}!$+q2_f9!$+U6\Q10!#BR$~f5Q7CO4S90!#Jxi7H!$&l'!#}p'!#Go`!$&\,6tO2S91Q7P!$$N7!#LD$7Z!#b:%S92Q7W!$$\L!tT?7W!uH$!$&em91Q7HO3Q!$+nO!#N0;56O7S9!%%kZ!$$o<<O6S94!th]!$$7;=O6S95!#~\J!#~N-92!#g[-S96!#~7l!s+$N!s+$O!s+$P!#Ls/B012@!~vH12Q1Af8f1O2f!%d/%!s6$6!#:J&f3Q6rO2S97f5!#:6%f6!#:,0f:f;O2S98f3!$^v'3\f9!$~|%99Q11Q7ef?O!#M`,:O2S9:fA!tB+7!#_%$!tB$9Q2Ef:!#9{&9;!#iJJ!#MJT!#|14!#_c/!#Mb%{!#{d-8zO1S9<Q81!s9&F!#7J$!#{d+b!#{U&!s?$fcO3Q9<!sN-8{!s0$Q1?fb!#<<+[fcfbO4f<!$c=$fffop+01@OC!#NKjO!#{4%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]fQf0fNfMfIfEfAf<f4O=i2a1e!sE$af0O1Q8^Q8eO1g00Aip+01HfQ!#I0%l!s5,12fQ!s4$!yT$!sC+IfR!sC%R!s4$O!#E/08m!#?^$9=!#<n1JO2S9>!#F1,SfRfQO4S9!$`_+9?!tG$9=O!#I3%!t?$JfSO2g00DQS9@!t8-n!t8&A!$Z1$!s|%TfSfRO4S9BO2S9C!t#'B!u'$9AO2S9D!#@n0WO1O2S9EO1S9F!#=_&wQ9E!s>%G!#@tDP!#cn&9!${4$^!s>,!#@w7R!#ct89IQ41Q6!#@c$S9J!s]&6!#@f@SO2S9KO1S9L!#bC69M!#@i;8uO1S9N!t=&O!t/&9N!#@`48wO1S9P!t-8Q!#@QS!#{T$7vQ7;O3S9R!#@h>5QO3S9S!#@LF!#@&4!s+$7C!$Ek/9Q8~!#@7$]!#?ud2g00KmS9T!$=3+6hO1S9UO2S9V!#=`f!%+i%[O2Q4nQ!$D\n91!$BC$7MQ!$;l,!s}d51!#A[%9V!#|o&4nQ9!#?fJ!#?GD!#e-D!#>h<!#?N0!uC?!#cv$!v7+!#>?~!#>?/!#>6Dlf1f!%Ts&[f9!#=e'7gf5!#PE&f3Q2Ef9!#W@$9W!$<V$Q!#=f$8LQ12f7!#dP,9:f@!#7&'!#=^$7Q2Ef8!#W?&6uO2f9!sl%!#=a~!#=a2!#=[$9P!#87%X!#=K+W!$#}&9YQ2Qf^!$9}'`f_O3S9Zf`!sP-9P!#8l%`f_f^O4S9[Q8x!sD$Q1?f<fGfKfXfbfkf{OB!#=Kli2b1l!xG$bf0O1Q12fS!#;R%Q6KQ9CQ9DQ9FQ!#9[=9HQ9IQ9JQ!#7o79OQ!#7#&!$XVY!#6}5!#PU&7BO3!#Pr28|!#P\,!$W@T7E!$W6I7F!$W+1!#Q7$!#808D!$Vu=!#Q+e91!~i0!#5ze7N!#Qx+L!s}nHQ7N!#OVR!#M&?K!#QIr7HQ7L!#S`=91!$6t'K!#S]K!$S|D!$R]D!$QF,!#OU2!#8>wQ!s+$R!s+$!$N56!~2P12f7f3O2Q7]Q7^Q7_Q7aQ7bQ7dQ7f!#8`%8!#8y$AQ1Af:Q7`!$8~L!#7}l!$KkAf0Q!#82$8x!#Nb$!#8'+2@Q3X!$K9$`O1Q9Zf`Q8x!#81/!#7u'^Q9[f<fCfKfPfT!#7|%G!#7|l!#7w+i2c1sn200112c01021112b!s'$!sS$ci2d3Hn!#N8$df0O1!sS3a1112!%Pw$c!#qv5EO2S9\Q2IQ6PO1S9]O2Q!%'V&6NQ9\O2O2!t,%U!s+$!$L>20!$J82!s+$W!sLHX!sL?!$L2+!s+$Y!sxHZ!sLH!$Kx2!tF9!#RL%!s+$^!s+$_!s+$`O5Q3o!$kK$AMS9^Q10Q2EQ83Q2Fff!#l:$!%~S+f0Q3sO2Q1^O3S9_i2e1z!sn$e!|j&8^!sR%f0!sJ&`O1S9!$Va$!sj'2!&fp$^O3g02AkS9bf2f3O2S9c!#M=&dQ9bf!%H7%!s]'3!s5%!s|$e!sO'fQ9c!sI,4!&f}$^!&fv&g02BKf2!v@$3S9gf0!vk00!vk+000i2f1b!uB$fi2g1!%tU$gS9!%^a$0Q9aQ9f!~2-f!s+$gS9if!vP$!&$>6g!%?~%1S9jQ2Ffg!#lv$sQ5@!w-&!s;%Q9jO2S9k!ue'f1Q9kO3S9leQ9l!$8z7hO2S9m!#S{$n!#n'-9nO1S9o!#n-184Q85Q88Q!$6}78>Q8A!#@#&!#?}+!#>W$!#>L&g02BoS9p!#:kT!%S9%sO2S9qQ7MQ4w!#JG&6S9r!#8~:!xF&3s!xc&sg00USS9t!xk'uf!{I%BS9v!s/$!#4YRKi2h9heq_ause!%\&$hg02CSQ3sQ!wy+!xo,11Q9dQ9fQ9eQ9b!%aE$!t[%Q9gf1!ys=!yn%!yi'w!yi-d!yi7xf0Q!%{;'!yC0hO1Q9oO2S9y!yC+2Q9yO3S9zeS9{Q9z!yF045!y:%|O1S9}!y=-!s7$~O2S:0!%^[01Q!$V?,!sW&!s8%!$?04n!#t3;!$V9%!sT&7l!#Xu15M!#s]K!$Ut%!sp'qO2S:1!$>C:sO2S:2O1S:3!t/7!{IBQ!{DXm!{93:4!{9C\!{9%:5Q!{4+:6!{4'!{1Y!z|%f3O4Q9b!%I|%hO1O2g02D9S:7Q3s!s=&iO1g00TDS:8!zH&!te+2E!#81%S:9!#=R%eQ2L!zB-LQ!&,E%4f0O5i2i4Hm3!%+8$i!s+$TO4O!%fz$T!zs&fO1Q83!tX%_!s7/O6Q9_eQ9_Q9hQ9if0!#}4'fh!#T<$::!#6/$!{?%9}Q:0Q41f4!tr&;!$9x$Q1^!s7&!&&:'Zf6!s9&=!#_j1:>!{V6m!{V4m!{V7o!{V<!$Fk%!sT&8!$_828Q!{VL!$F=%!sp'@O2S:?!#bB3SO1S:!$Fg6Q!#5bYL!y]/g02EAQ3sQ1?Q::Q9wQ9xf0!&-A$!#4>/iO1Q!#3L$A!#4>'3Q:AO3S:BeS:CQ:B!#:^7jO2S:!%L,$:EO1S:!#gs,!s7%GO2S:HQ41f5!x8&IQ5GQ!xQ/7!zJ&!xN1J!xN6!#4W&S:K!xQ,n!xQ7p!#h=8:LQ41!#4e&S:M!sZ&5M!xW27z!#fv6:N!xZ9:!%1Y/:3O2S:O!#52:uO2S:PO1S:Q!#52~!#52-!%>k/!#W[$!#5B0!#5?A1!#5?&R!#5?'!#5<_!zc0f_!#5B$1\!&5a$!#59$!s4$Q!#5011\Q!#4~,13Q1QO1S:S!{2,:S!#5-1j2P!#K0$j!s+$T!sy32Efi!$GD$!#6$-Efh!'7H,6Q6tO1S:TO1S:UO2S:VO2!#4z/:;Q!#4>1!$U/4!#3{&S:W!zz,o!zz7q!zz:XQ41!#41&S:Y!#3a&Q!#4S2N!zz8Z!zz&!%Q1$:UO2!&93+!s4$!%Q6$:V!zO2!%Q$-:U!%Q$2!%P}/!sb0124!$Us=vO2S:[O1S:!%N>%:]!sk'!vB$^!|M;xO2S:_O1S:`!u]8a!xD$!|S3\Q10f1O2S:!$l=,!|A?6mQ7M!$T>&!%HC6:TO1O3O3Q9q!#ZR+!#Y%?!z300!z3%2E!s3%!yh$!zx$!'3n$8f0fxO!%BI$!#Tn_i2k!%C,%!{m%ki2l!s7&!#=t$li2m!s7&!u&%m!s+$!}S&O4O5!#>E'!#N_&!%f<%g!u%&!~z&ceQ:c!#>@'2@Q45O1S:dQ3sQ!#97$:FQ:HQ:IQ!#8&1:KQ:LQ:MQ!#6^+1Q7q!}2$!}&$eO2Q:!#M3&:eO2S:f!y3,:3!s:$!#='2!z91!u%%tO2S:g!#9~%h!sw'gO2!#:--!sR&!z`$i!#:97j!#=4`!$P;-h!#=+'2@Q:DO1S:kQ:e!#=4/jO1Q!#<6$l!#=4'4Q:lO3S:meS:nQ:m!#JL09!#=$$oO1S:p!uO'wQ!s7%qO2S:rQ41!#B:'sQ5E!#=$/8!um8t!w|1WQ:XQ:YQ!#3`'!#A+$!wt%?Q!wi0@!wiLuO2S:u!tg&v!wi'u!wi8wO2S:w!tz8x!#JCxlQ10!uX%!#</O:e!|3$!#<+n!y[0fK!#<2$:eQ:k!#<2':e!}=$9O1S:y!#;?2:e!#<:2RO1S:z!#<:,z!#<:1n2W!#J@$n!s+$T!~w52@Q9mO1!~u,p,6R_shadQ!%rS'iO2S:{f3O2S:|Q1AQ:{Q:dO2S:}Q3kQ:|O1S:~Q3pQ1^Q3qQ3rQ:d!sU$;!#LB%;1O2S;2Q!#]}$1ZQ1A!y{${!sE&3Q1Zf3!s3&4!#4T'0Q9`!ue%S;5!sc'^!v0,!so$f!#\p$!sc&6!#59-!vI&!s_:Q!'IS$!sU3S;7!vp&1^O2S;8Q;4f2O6Q;3f1O6!u-$|!s[$g02EgS;9Q:{!u3$!#63A!$-M%9O1S;:!t}&;!|/&;:!|=28=!|37;<!}{7!}K-:hQ:jQ41Q!#F%%S;!&QR&:Q!$l0<wO2S;>O1S;?!#=86;@!#6<fk!{e/S;AO4O6!y#0!xt$Q:d!v9&B!wa'!xiBQ:k!vI&!xg=;7Q;8Q;Bf0!x61}!t0&9!{9%Q3sQ!tg%g02FH!$4'$!'Y&&Q1>Q1VQ9@!'Ma$;7S;C!t,$0O2S;Dg00;WS;E!s9%!sS%O4S;FQ;FO3Q2>Q;DQ;FQ4K!s/$!sN&g02Gg!'Wn-Q13Q7sO1S;GO4!sS2Q1eQ1P!s=4g02ID!sj03]!sK7Ja!t71!sp8L>!'YL/;H!%1@K6!s/4!s%$7SO1S;IO1!s$IS;JO4S;K!uq4i!tW$UO1!v56jQ!vL$2<Q;D!#Cj$!s$/Q5@!wB%O2!wO-g02M[!ub1LO3eO6S;Mg02O!'\L,!x;&3S;NQ11!%rT&>O2S;O!#k#-!sN$P!#B=&;P!$D{&WQ1kO2S;Q!s7$!#;h$Wg02PaO2Q12g02RF!sv$O!$?K'W!%aZ&g02Sl!sC&O2S;RO2S;SO2S;T!~%'!#7M&!t2$Uf5O2S;VO2f0Q;OQ;Tg02UL!#T9&!#jK-89!#jB%;W!#@K/nO1Q;WO2S;X!#@K'8Q;XO3S;YeS;ZQ;Y!#@K0HO1O2S;[O1S;\!#@K+!s7%]O2S;^Q41f!#5K&_Q9:!#@K/<!#5B/S;`!s/'a!#6?2:!#8s&bQ:O!#6//:Q!#6/7c!#O2%t!#O2&;d!sZ&!s;%!#O24v!#O28;e!sp$IQ:PO1S;f!#6]%g!#7g&f!$@M4!#6Q$h!#6Q7i!#W>8!x8%yO2S;j!u`&!%>'&;j!#B07{O2S;l!ur8m!#O$1zO2S;nO1S;o!u4&!#E@&;oO2S;q!#8n:|O2S;rO1S;s!uC8t!#~@%!#CG2:b!%2'Z!#fvA4n!$+i-!$Rv83!%RQL!${T%!sx'S;u!$&'G>!$%/&!$P`&0O!#va%2Q1^f!{z$v!vH+!$#t&>!$8=$2Ff|O!$uK+|O1fHO!#OX$!#E;d!#<Z/Q!}h%;\Q;^Q;_Q!|d2;bQ;cQ;dQ;eQ;gQ!zX8;kQ;mQ;pQ;t!xVY;!%Ah+!v{E!t1$0Q!vZ1f!&yP0;r!#4k$f<O!#F`$!vSrO!%1B%f8O2S;weQ;w!#5{/oO1Q!#51$x!#5{'9Q;xO3S;yeQ;y!#5x/8<!#5x$z!#y#-;z!#4,$1f;Q3sf2O3Q;`!#]%>:\!#@=$:^!#5P0`!~\6!#5M%w!#j}3w!#5J6yO!$hb=:_O1S;{!#d_-;{!#5D5nO1S;|!#dP6!#5A=|O2S;!#Be%!t&&}!#5>7~!#Ye&!tq5@Q8XO1S;~!tq0~O2S<0!$i+=@O2S<1O1S<2!u'6!%;w<!s%-!$OY8;Q!&+e$!s:-!%LC$!wP$7;!sB+!%p+'7BQ7xO!$i4X8~f5!%BA8!s+%_f8!$i157G!s=/!$>{Gy!$;_`5!#`,+7PQ4xO3S<!$gxg4wQ9T!$@GM!%6'<~!sd]UQ56!sd\6jQ!$gAG!$@S?Z!#;\1!tXX!x1A4!t1$!&m1'<4Q!$hGL!#<R%8!zq$J!%6+$<!%96&!$?p~!%fg[5E!#vV'2Ef6f7!$|\$lQ!&h0$!#>5+8O2S<6f!&/i%7ef!'GM&2Q1^f9O2S<7!$h'$2f9!%H$-!%Fi%8O2fB!#4g'!$@J$8Q!$R-&!#4E1!s+I!$@IT!%dv>@!%Rj'<2!%6t+IQ!#6<$8!%dv1@!#@e&<8!#=I/<1!#K6%<9!sP-<2Q1>fI!t5&?f>f?fBfKfTfdfzf~O!#=b$!#=tjl!s+$!#jO/!s+$!#Mc3nO2S<:!xI%;!$?c'i2o2G!%bO$o!$=UBQ;MQ!#P?$;OQ!#Nl%AQ;UQ:yO!++|-6Q16!#S+$<<O1S<=O1S<>O2S<?!#O'+!sm$PQ;S!sm&!ts%oO2Q4IO2Q!sQ'!sH%1Q;QQ;R!sQ0sO2S<@Q:3!sT-QQ;Rg02V7!#X70!$p2%1!#Q4$WWg02XRS<A!#S0&2S<B!xz$!s8'g02Z!s=$CO2S<D!#Rn+!sH+!'-j%^O3S<E!{f%<DQ<E!tq0xO2S<FQ:`!tq,<D!sQ$BQ<C!sT,;}Q;s!sJ&!{W%f0!sJ,!#C',!yy+!}9$GO!#C-&IQ<GO3S<HeQ<H!&4S:AO2S<I!ue%J!#C=-<JO1S<K!$=>141fM!#@T,fM!#@S0fO!#@K6!#yi2@Q8bO1S<L!#AF-<L!#AF12@Q8lO1S<M!#C~;p+01H!#D%2!s;&O!$kr6J!#D/>!t<%N!#B<-<!$j]2!&Is%!#D#F!%1?-M!$vB&<O!uj0O!#d=2q!#D'<70O1S<P!tm0P!$+L23!#CiN!%]n4!#A_$!#B9'6df4Q6b!%]E^!#R@D!&#L+<Q!%]r_!#=,D!&+%+<R!%^G0!%\tpS<SQ!%[/1p!&;@$Q12Q73!$ze'8j!#9K1P!#9K&8j!s8-73!s0$f[fdftp+01O!%[Jk!#8~;!u2$A!z~&@!$;4$<T!#~[$1JO2!#402AO1Q<KO2S<U!#40'JQ<UO3S<VeQ<V!#P80Z!#3y$W!#3y/W!}m$!#3v1N!#3v-N!#3v1P!#3vB!$,'$<>!$,'-!s4$!#ce$!#6[+!sb&!$,'-<>!$,'?!sb012!'BT$@Q9>O1S<X!~F0X!~F3p!u-8zQ6{Q6~Q!&B#:8h!s|/8h!s|2!#3x-R!$l\&!#3V8!&Us%!sb&6\!#pC49KO1S<Y!#3V8Q1!s%=!&B9:79O1S<ZO2!#Os&!&B#&!&At&Q4SQ!%]M$!$h[WG!$g^/!$h[=C!%:C/9!#Pc=8~!%:n2!$y]d7N!#P/,WQ4pO3S<[!#L=I!%^bE!tJ@LQ!'#f+!&P/Q7u!#n|,<\!#o;7<]O1S<^!%^6'!t{`8H!'9z$ZlS<_!u4'!u1$;GO2!&>2b<Q!vIBW!vI,3]O2S<`!#O'&!tA\R!#SCH!#V]A9T!#Pm%<[!%?TO!tc9!%cXH!$mK'O7S<a!zdD!%bKI<!t&$!$9r-<=O1!&;jy!s+$!$}@6!$k\A!#rv%2Ef4f5!%PW,8g!#;R,12f9Q<^!#6O%Af6Q1VO2Q3rf:!zl%!#J&$6Q12f8!'[b'1Q7ef!#:&$f8!#<[$!%<r$!#Rn$!sY$7!t&%!$lK$!tI&!%bQ$!'/d-;!'-{$<b!sJ+9;f;!#J[/!s+V!$~-[!$~$%LQ2KO2f\g02[O!#}'/9L!#S9/9!+@t$!#II&S!#z&$<Y!s3$Q1?fAfBfDfMf^fgfkfw!#IA$!xw%!#A9qi2p!$>s%!yr%pi2q!s7&!'=T$q!s+$!#S[4!#OE%p!#eH$Q<2!wD&!#SY'r2X!&7V$ri2s2X!#Se$s!$jbB!$k|Bi2t3_H!ss%ti2u2G!$+D$u!s_'11!t#9i2v3_H!s3%v!#U;>!$l8'U!#UaC!$27@;;Q!$1OI;=Q;!#E4$!#q8=!#4d?1!#a\0!$F=D2f0f0!|:$!#q;$3kQ1AQ:wfAO2O1!$F/f!s+$!#t`0!$1/$;1!#3o'!~<%Q3q!#V,+jO2S<cf4O2S<!$2R$g02\lS<eO2f0!~]$!sV&<cQ:kO2S<f!#DT$<e!$HD$012e!wau!s%%!$?r3!#BA$}f1Q6bO4S<g!wwJ!%#6$[Q!#>%$55!'?u&7M!%9@,5O3S<h!xCH!s+$!#8[%Q!#7t0!#6A%!$MM$<iQ3r!$rQ$!#6I$!&0|$<j!$Kv&!#5X-f0Q;?fAQ:w!#zay!tn+:|Q;0O2Q:}O3Q8f!s<&<dQ3rQ:kf4!t|%!yL4;V!xi,!$?I&yf5O2S<!$8L'!sP$!$dt&<l!sR$S<m!$8\2!$?c&<c!sP&nQ!$>t+!$?MB!$^P%<o!$9dE6f3O6Q<nf2!$9d$!{L&S<pQ;9Q<cf4Q3sQ!$J&$:pQ:rQ:sQ!$I%1!&B|$!t8$7o!#M&/7!#YH;!$_1+!sT&!s8%!#y+4r!#[{;!$_3%!sT&7z!#x|4:2O1S<q!#[{H:vQ:xQ:]Q:a!$?0sO4O6!wn&<p!$I&%!xW'3rQ1ZQ:y!w>&rQ!w~,!xW;3rf0Q:=!$DtJ3r!$Dt9Q;8Q<of4O6Q<r!xp+!zj%S<sg02^E!{%$Q3sO3!u9,!$vr$!$fw+!#6+&m!%}+$S<tQ3sQ9vf2!$n-%sQ<tO2!sW+3rQ4I!#nr$u!sP&3!sP,uO2g00:FS<v!u7$!|v-!t5%qO2f;O2S<w!$K2/!}C1<w!}C47q!s]%x!}C0!~9$wQ<x!v>'!#7`$f!~@1<@f=O!$`\$Q!tf23rQ:Qf?O2S<y!t_>1AQ:u!sM%z!ti1<y!t_5zQ<y!t_24!tA0;?fA!t_'!%&w&!~X+{!u21m!uw&2@Q8VO1S<|fCO2S<}!tF3f0Q<}!tE1!yo02Ef!$ND$S<~!t10!sg%2E!$UR&=!#58%=1!u\%<l!uT/=0!zL,!t402<Q;Cg02^eS=2!#:L$!s-&O2S=3!#;1$!s-$4KQ10f6!s-&2Q!+m/'!#WS$1!%#y$_Og02`>S=4f0f1g02`mS=5!$Ds$aWS=6!s1%bAS=7!u@$4O2S=8Q!s4&!'h8'=9O3g02bkQ!%$9&=:O3S=;Q!si$Q!sz$Q=8Q=:O3!s4'9!s4$O3S=<g02cUS==Q!'d^+2d!#?_$^!#c&&Q1AQ2EQ3rg02dbS=>g02e?S=?g02e\S=@f1O:Q2;Q;CQ;C!u/%f=O2g02f!#=p$O2!uk$gM!tM$?g02h3S=A!t5:Q=>Q=?Q=@Q=4f0Q=;O<Q!sSL<O<O4i2w3lm!'f;$w!'fu$O7i2x7fv_lis!'fE$xi2y8hyp!s8,y!yM&2EQ1Af5f1!#4G'AQ<{Q<~O2O3S=BeQ=B!#<l%!sQ%6f2O2S=C!wH&D!z@9!$rU$!|p12E!$Tg%!sa&EO2Q!#<c2f6!sv2f0!#=4$=FQ!sW$!t0'Q1A!%=y%!t71S=G!sx2!#>c2f7!sO&H!{f$!sV3Q=C!sW0=H!t4$=F!sM+!$8'-y!$GP2!+HN$!zm$IO!#g'&CQ=IO3S=JeS=KQ=J!#g-/;n!sU%LO1S=!$tc&1wQ=!'@=$=NQ41fE!vR&!%]'%fE!#g'1G!#3K%!#<M-S=P!$VT5!$C0&~O2S=QO1S=R!t&&!#yh$^Q=R!#t54<I!$[@%!t13T!#t5+!'KE&S=U!#?5'!s>&!#t87B!$Ge8=!#ux$I!tB$S=W!$EW$=X!tl'WO!%a4>C!'>l9S=Y!$9S=p!%?A%=Z!v&&[!t<'Z!$9Y6p!&0M$!v/8\!w-&6xO1S=]!u4&^!sv']O!%{e>HO2O1S=_!s\&`O2S=a!t-1b!zV$!#K@7!#K0S55!#J}-<h!#K8$!#Jze<i!%=`$AQ<jf1!$o`+!#Jh0f@Q<efD!#Jgy3qQ=D!wi$g02h`S=cQ=CQ3sQ!}9%=MQ=NQ=OQ!|42=SQ=TQ=UQ=VQ=XQ!yM8=[Q=\Q=^Q=b!$^-t=dO3O6!#6/%!#6&&e!#58$=c!s8$Q!sJ&=1Q=cf6!s8-1AQ=0Q=!#Rw$!wx%TQ3rQ:`fB!s:%!w[$F!s4$4O6i2z2E!#Z2$zi2{2q!s2%{!#X6$i2|1x!&js012|000i2}2E!#Yh$}i2~2q!s2%~!&kM6!sX%!tY$z!t_%!s+$}!s2-!s>%}Q<f!u+-;2g02iAQ1^Q;1g02i`Q;0!$djD!#TvQ!$8';!#qz'9S!#q>G!#p1$!#pw+a!$BJ-S=f!#ph36b!sH/f5!sC']!s_1g!%k\eQ7MQ<!#jDa7QQ6gO7S=h!sg[UQ4tO7S=i!#lm_<3!$@Lf;uQ4z!$?wP!#Z5%1!#5{-!#k^g!%X6IY!%JT$2E!%Ma$O3Q6pQ5FQ12Q2Ef5f6O!s>$Q!&_|$;!#TB'3r!sC%!#i|E!#idB!&#75;?!$=}';!&{m-!$P^$]O!s=$!$T=/>!#@e$jO1S=k!sP&fAQ;?f=fCfLfTf\!&N3k!#8`0!#a7p!$yzB!yiC9TQ9q!#<[A!$'%%!#8R$l!$yPk!#Xe2!#VT+1AQ:~Q;2O2Q3kQ:}O1O3S=meQ=m!#\n-g02jAQ!$wj'2@Q86!+/L$!tz&nO!$ho$!$iz&!s7%!#S=$p!s7'S=oQ=n!+Q,'2Q=nQ1^!sO+=oQ1!'ku%!$y$/4Ff7!#B['!#NA$jcQ3rQ;!$Bd$=!$,0$!#BP&p!#CH-!sh%8=f:!#CE7Q41f9!u9&qQ<7!#H2/;!#Cv7r!#H228@!sg&sQ:?!$Yu0@!sh8t!#_r%s!#Gf'u!sZ&!s;%!#_u4u!#G`9v!tN$T!#Dl%w!sZ&8T!#_{5[!#GL9x!#GL8<F!vr/<F!$Yo7z!vr;Q<!$[3$S=y!sh'|!#G-;f{!#G'$!#b7$S={O2S=|!tt1}Q!#G'G!$+NV[Q7M!&c5+!#8oH!&;1%!$QZ+!#Gc\<if!#|O'!%^]$f3!vn-!#kT4!#q\$;lQ=zO2O1f=!s8+fE!s7$A!%'Q%B!#37c!#xn&303z!+7s$30i313H!s3&!#s$$!#xf10Q2=Q2>!#X|$Q2=O2!$w5%2=f1f0O4g02kT!#{^&3g02m2!$K+0!%`l%6!$Rj&AQ!$ybJG!$0q6O1O1S=~O2S>!+@y$!s}'f2g02nQS>1!,O=&!t8$;JO2S>!sO$lQ1^Q!sE'O!sb,>0f3!so/3Q>1f!+`H$!s_1!+bp'!%iO&<:Q;:!&vM&!sb$4Q>1!&Wz%<;O!'o3'>0!$VH,1Af6Q>1!+%e%!t115O!&f#/Af7Q>1!&WW%!sP1!&Wk1!}z%rO2S>3Q8@!&wo&!sj$8Q>1f7!v3'>3!'=+&!$B~%Af9Q>1!+$\%!t319O1O2g0300S>4!xF1Q4QQ6`Q;FQ;K!#YK/u!#YK1:!&V~$1O2S>!u{$YQ10f?Q>5O3S>6eQ>6g031OS>7g032:S>8!t&%O2S>9!$|t&3!'I^$>:O2S>;g032R!&eL%>!$V|$lg0337Q4QQ1^Q;8Q6`Q>:!tg&>:O2O<S><!#ZY/:[!tc%=!$Ba->=O1S>>O2Q41fA!#65,!#gQ$!#9G,C!#6+6!#9D1;o!sh%;q!#6o/;s!#6h92Ff{!#r23{!#9;6}!$O/>;rO1S>?!#r:->?!#9=4=QO!'qQL!#Y1'AO2S>@!#9G->@!#Y]:C!#9J;2@Q8ZO1S>A!tt0A!#YW?DO2S>B!u'9!#CWe!$;3$!yC$!#C_A>;!%iP'>!sF%!#CWe!#88%hQ5@Q24Q;DO1S>DQ25Q;DQ;LQ4QO3O2S>EQ5@Q!s?/6`!s?%FO:g033Yg0356S>G!#:9%;FO3g035SS>H!s9-Q!sG,KO3Q!sB,KO3O4S>I!~40vO1Q>>O2S>J!}z+@Q>JO3S>KeQ>KQ3uQ=j!|Y+=kO!$L73!#Zn$Q6<!|V0F!y87!$Y$1;~!sa%<0!y~0<!yt<Ff~!|V4~O!#cP8A!|Y<<8!z[/<8!z[28[!|LL!$K`-D!$XZ&>!$[F/>L!$L<=F!$L<@2@!%|@$>M!|\0!%^:2<!&G:6Q!$TZ8!&on%<L!$TZ+c!$TZ1G!$TZ'c!s8-<L!s0$fRf[fk!u2$!$TZ~!$TZ1fv!$?{$!$TT7fwO1!zW$S>N!{'+AQ>NO3S>OeQ>!++/0:!+qt$>P!#8n/!&L4$!#bR/OQ=P!zp0!#bdF!y'2E!y'+Q!y'0Q!$S?2!$~C7=^Q=bg0360S>R!xU'!%~&'Q2D!#NJ$1S>S!#N]&_!vO%Q2DQ3qQ!#i'%O2Q=`!#fo%000g036QS>T!sE%Q5@g0378g037^O2S>U!#=3%2DO2eS>V!$gw$=aQ1lQ=!%Zb&Q==g038DS>WQ<!%et%>XeQ>XQ>RQ8m!ud%8^Q9sO1S>Y!tn&8n!tn&3sQ3qQ8n!um&!uz$!s3%S>Z!ty,Q>T!s>%Q>UQ=leS>[!+:Z+^Q>ZO2Q1lQ>Z!sn'==Q>W!wI0L!|r/S>\eQ>\Q>RQ!+r6&>]Q8^Q:RO!%=`'?!tr&1\Q3q!sN'O2Q1]!tg,S>^Q>T!%k`%>UQ4AeO3S>_Q11Q4>!v`$]!s^&S>`!te'!tA'aeS>bQ>a!vJ$j!xE%!x2+6v!x20!&S1%!vB%!&S>&>c!vB1!s>$Q!wr'!v;&c!v;&c!wz,Q>WQ7!%:1$S>deQ>dQ>R!$Eu,3\!w|%:5O1S>!$'0&!sF%T!#{<+!v7$!s<,!#6e$!#6y+!s:'S>f!tu1!sE/Q!z#+3\!z#$g!u30f!u3&f!t+'!u3%!sh%U!t/+heQ>h!u:$!#?9/VO2!#ur%Q!z:+9P!z:09P!z:-!s3&S>i!u#1!s>$Q!z32i!ti&i!z31!tP1X!tP+S>jeQ>jQ>Rfb!ta1fc!t`/fc!t_,!s2&S>k!t^0!s=$!t]3k!t]&k!t]0f!$9e%>leQ>l!&<UN!s%4!&X$:!%/B%!'yZ3!s%5<ZO1S>m!#OP'>nO1S>oO1S>pO1S>qO1S>r!#7>$s!sx&>mO2S>t!$^r$!%0Z313Q<\!sW%uQ>s!%0b+!&IN$!$\u$>!$Z|$2S>v!s{'rO2!sv27!sB+pO2S>wO3S>x!sH:oO2O3S>y!sE38B!ts;!#RnD!s%4<]!#S$:!s$02!+c%%!tq+!&Kx%S>zO!&L%1!x/<!uL%qO2S>{!u8+!ut<n!ut%|!sE3!%5E37vQ8|O3Q7w!ta'}!$d%5!$d'@!#qq%4Q7D!'}^9>O2S>~f9!s5&BO2O4f6!sI0@O2S?0fB!%5A0!'}w==O2S?1f8!s5&A!sz$5!%6?5!s[/?O2S?2f:!sM-7Q7F!%6VI!s=99r!#]|H!%6V%!$Ji$!&J{$q!+:'+9UO1S?!#nW$!'yF,O8!#qXC!s=9:4!#qSIx!td34m!'x%,C!&aw$?4O!'-A$7H!tie!vOK8J!vO<;I!t\%K!t\N7U!#v7_6i!$jT+4xQ7TO3S?5!#vEI!$jTCg039hS?6!tfU!$,d%W!'GV$?7Q4nQ7J!tf+!saFJ!$iK&JO2S?8O3S?9!${]/!$gXb!t5%ZQ4|O3S?:Q4nQ?9!#ywJ!u7N=~O!&Wl&!&Xkg!$p7$!%nI'!sraK!sr0S?;!suaH!tiQ!%%R[!,0O'!#3MC4nQ!$n`d!#[kB!+&+'?4!$rB,!%VV8DO!$oRn?5Q4x!'0$iP!x'P!$oUD!u;AU!}#$7!u0hW!$+lf<4!wy;E!wy0!#5eV!$r0$!~^+S?<!sVA!#4=$!%Fl'6i!#9H+!$r]5!s$9!$rsu!&_u/i325__x13pB0132i33!s5$4!s5$3i34!s5$5!s5$4i35!s5$6!s5$5i36!s5$!t[$36i37!s5$!td$3!tp%!&rIL!s%=9u!#M>%3!#M>'fBO2S?=f>!#M-,:!$%_%f:!#QV'fB!'1T$!sJ+!sq'Q97Q1AQ?=f?!sD-7!&W3%!'1P$<!s`%!#\l%8M!#\e+S?>!#qR'f<Q1VO2f!#`#&AfDQ;JO2!#q=$Q12Q98Q1AfE!#;I%!'+/'fFQ=~!$Y_$!tD&F!%AR$?@Q!s%%!#OB$3\!t&&fD!$vY,6BfOO2Q1lf@!#^Z%FfGO2fF!sG$!sc+1^!%Jr%fB!$vc3A!$vc0G!,#I'2fHf!->:&!%Kf+DO2fVO!'/#/fDQ2Ef!#]s'?AfF!+2Z/GfH!t&$Q?AfIO!+2J`!s+e!$x>Z!&fG332!s+$3!s+$4!s+$5!s+$6!s+$7!sP$!&w|-p+01]!%MT'!$LC0]O2S?BO1S?!,m4$Q3qQ2@Q!s9%!#jr%!#Y\']!#Z:&!$[,$!#]s']!wI+!$P[$Q;HQ1ZQ!sf'1ZQ!s?'!#Z;'!sq+?C!#ww/?BO!$zK-]O1!sp&!#hI$>ffQ>1faO1fbQ?D!uP&?f6f9fBfSfTfUfVfXf\fcfdfgfhfqfuf}p+01Bp+01Tp+01Xp+01\OXpB212B!'Sr0!uI'\!uI+F!#YI1\!#yf$fa!y~+aQ>1!,^W&AQ?Ffe!z'%ei383H20pB2138i393H19!s3$9i3:3H18!s3$:i3;3H17!s3$;i3<3H16!s3$<i3=3H15!s3$=i3>3H14!s3$>i3?3H1!$&;$?i3@3H12!s3$@i3A3H11!s3$Ai3B3H1!tP%Bi3C2H!tO%Ci3D2H!tN%Di3E2H!tM%Ei3F2H!tL%Fi3G2H!tK%Gi3H2H!tJ%Hi3I2H!tI%Ii3J2H!tH%Ji3K2H!tG%Ki3L2H!tF%!#k'$!#kaw!s+$T!x0,:iQ:\!#5S$!#5u'>1!+~>+:if@!wb&!sa$!,CD$Ui3M1YpB013M!$}o'!$~p9i3N1X!sQ$N!$}GAgi3O3Hin!sS$Oi3P1k!s1$Pi3Q1f!s1$QQ!$%/?!$?;$>7Q>9Q>;Q><!$?Gk!#yNu>EQ>FO:Q>I!$sT/!#wL1!&=x$Q;w!#wL/!%}&$!#wL@!$sq%Q:1!$;?03!sb7!#wL$r!#wL3r!$$|6t!#wI<!&as/<q!#uH1!%|n%!#wINfw!#3^'!$_>$!st&?G!#wF9fy!#wC@!&KU%!s_&:`!tq3o!#w;Hfz!sj%;o!#w8';|!$HB-z!#w5&;|!s5';ofzfFfOf_fy!#w+~!#w+2j!#w+>kO1Q:qO2S?HO!#@g&5Q?HO3S?IeQ?I!%LW06O1O2S?!%YR/?J!#w+4qQ=r!#w+0sQ=tQ=uQ=vQ=wQ!$@k:!x5+x!xf+K!xf0K!xf;z!xf>=yQ=}Q>R!xM'!#ql+=zQ!#vx/!&\>&Q={!#mi0!s@$!#qa'=|Q1lQ={!#qY0!&&G%S?LeQ?LQ>R!tl,}!tl/!#oC+!sF+~!ue+MQ!#oU-?!%[u&Q1Z!s3'S?N!tj1!s>$!#mv1?NO2Q1lQ?N!sg'!#vb-<T!#vX&?OeQ?OQ>]Q>^Q>_Q>`Q!#u:'2IQ!$1W'!vQ,9]!vQ09]!#u?,!s3&S?P!#qG1]!#u?4?P!tp&P!vd12IQ6x!tD&S?QeQ?Q!#uD+G!#4Q&!#u<1H!#u<7H!#u<5!s:'S?RO!#u<5!sE%Q!#u,0?R!ty&R!#u,6I!sx+SeQ?SQ>RQ!%S7&!#|0+o!xE08o!xE-!s3&S?T!t_1!s>$!xE3T!tX&T!xE1!%T1%S?UeQ?UQ>RfV!tP1fW!tO/fW!tN,!s2&S?V!tM0!s=$!tL3V!tL&V!tL0f!ud%S?WeQ?W!#PJY!#t]@>{Q!#s[5>uQ!#oh,!#sK$>vQ>w!#o|+|Q!#pg+!#pe7>yQ>}!#oLQ!s+$7Ff7Q?0!%TL$!s8$>~f@!%T-/!#of&7Cf6Q7D!#o+;!#nz$!$b^-!#nx37Ef@!sT'2!t51!#nn~!#nnG!#m$+K!#nk~!#nk0!#^w$!#nk7<<!t\$91!#n^~!#n^K1o!v:%L!t\O!&'=`4|!$h5O!%Y~D!#nK\6i!#nK%X!#kR1!saE7ZQ!#n@$YQ4nQ!,0a'!uFE!#jnbL!#lYl91!#kbf7!%Z}BP!#k8h!'o/<B!#j^o<3Q7P!#j^h4p!#j^~!#j^9X!u0g6i!#j^~hfC!#j^F!#j1CY!#j1/4|!#j1Q!#j,~!'J|&32!s+$!#j0$!#j#$!,tZ$!#iC`!#i=6@O2S?Z!#hq/!#i='9!#EW'f@!#gv%!#i=:Z!#j#/7!#FI%!%_~$;!s`%Q!#i&'<b!'LL$2!$Z{$;J!#hS$!#Nl'C!#hU%[Q!s%%!#hU'!'tt$fA!#hU-<fKO2Q1lf>!#P'%CfDO2!,Qg$!sc&64Q12f@!#hN3?!#hN0D!#hN,E!'_J$!#hN/BO2!'p[$!#hN,B!t@$!#LY'\!tJ$E!t3%??!v9$\!#j1$!#hH~!#hH7!#h<~5p!#h06Q!#h0$6wQ3qQ6!&I\%!#L%'Q!#ga9Q!v\+]!sX%1Z!sc+1ZQ!s<-!sn26v!#g^/6[!#g^/QO1Q6]Q1>fZQ;HQ6\!tp&!#gP2WfXf[f\fefifqfup+01Hp+01Lp+01PO!%+r$!#gI,8h!,:i$;!-Sx%>!s<&fYO!#b5+!,y/$!,x|$3:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$!#e@~!#e@-<f!uw/<d!up+24O<i3R3HmupB213Ri3S3Hrb!s3$Si3T3Ha!s@%Ti3U5!'Fw'3UO4O4Q3`eg03:L!|m%Q1!-Fb0?3!$>t&S?^!'$S$!sE,o!s@'_!#kD$Q?_!,|jt!+gQ9!%0o+6b!#M$,=ff5Q!%03$S?`!#L@B!%-{D!%-\D!+VcE!#<d<!&JV/!#>s?!+q?41!$3l%?^O2!,/|'!s9&_O2S?a!%ah%S?b!#JS'!#<@c!&G:R1Q6of5O2S?cQ!,O6$7O2S?d!s@$qf9O2S?e!#8E14!#{i&2f4!#8D%4Q!z='?_!+0}$S?f!#8/?!%-{O!s+$Af0Q5K!,ys8foQ1e!,yp%n!%-N_K!|1~1Q!{Z~!{Zg4~Q!-&uR?bQ?aO!'j0-1Q5T!%6q3!{9~!{92?cQ?dQ!zs$f;!zb&!-&6-?f!}6$!zt%1P!#?nA!zeZ[!ze~!ze%O4Q3aeO!#wT$ii3V3HcspB013V!%w$B!sY$Ui3W2W!$2T$W!%vLBi3X2W!$37$X!sREY2W!#Hq$Y!sREZ2W!#IK$Z!%wxGn!sxE[2W1!sx$!'e^HUi3\2HR!sX$\!t+Bv!sLH!%yrI!sL$ji3]2P!#LK$]!#|VD^2P!uR%^!t+Ci3_2Hc!sR$!'g~$0o").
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
