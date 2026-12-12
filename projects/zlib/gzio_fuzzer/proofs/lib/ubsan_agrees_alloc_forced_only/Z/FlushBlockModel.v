(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FlushBlockModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ScanModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_FlushBlockModel () := KReplay.lz_vm "#$>FI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00!t4y7tree_id00!u|,7Numbers7BinNums1Z!sD/!u{$5Logic2eq00C!tfk5Trees@build_!te$loop4K!tH;1K!w~@1C56Stdlib6ZArith6BinInt1Z3lebK!ud?2!sD=8positive!sKI3C!w|x;ds_heap_len!wFr:pqdownheap!t$r8!u$$set!v2y7set_Dad!u+r9depth!u,}8set_Freq!t,y<set!yA%max!t1~!t1$!zLo!vC1SMALLEST!zQxget!#32<sub!}z~!w_'!tM<add!tMy4Freq!#;@;4bool!#8&s!|Z&getC!#7{68eq_ind_rC:!tEj?FlushBlockModel4Keep:k_!#48'!t7~!t7,len!t7~eep<k_!#7\,!uJ~!uJ,max!t7~!t7%!#5p'!t7~ep;k_!#81+!t8~ep9!uI%Dad!#@H@2!#B1~oop!#AP<6to_na!#;0{d_elems!#BZ?1!tKy9HEAP_SIZE!tL@3!#5h<prod!#Fl~!wa$!xis9gen_codes!t#r:gen_bit!#EWt!v133!#;c<div!#@a}max!vY$K!y%A1!#3;~ep7k!y/&!#39;fs!#<=86!#<=$!tm~!tm,1!#8[~ep:k!wT+!uE~!uE,3!t4~!t4,4!#>T~ep<k_!}[-!#<2~p;!t9%!#3ow!~m,!#XPk!u:35keeps00K!#G5@1!#8k;6option00!#4Z<eq!#Jfy<cs_data_type!t1y7ds_strm!t+l6ZIface9Z_UNKNOWN!#?Xzet!u/q!t,0>cset!wBv!#;N%detec!t-}=!|g%bl!|j$K!yOy!#b<&1!t-~_id02!#`{=t!}/z8ds_level!#=1<orb!#H:<shiftr!|bs6wrap64!uiy=!~g$atic_len!#d/F!#IEy:ds_opt!#\`|;!#5I$ategy!wis7Z_FIXED!yN<4negb!~Mr9bi_windu!#fUr:init_block!uG=andb!#<LA!#Lir?tr_stored!tk&!t,q>compress!t+x9send_bits!#3FAl!{ey<STATIC_TREES!t1y?!#3O&tree_fc!t4~!t4+dl!t4~ic_d!uB~!uB,d!uBs!{8&!z2$al!#>O$s!u:y9DYN!yl~e=ds_l!#P;+!t2|d!t2~!xZ$ds_dyn!|+~!|+$!t40!|+|!t4&d!uB~!uB,!|++!#Xb67f_equa!u_z;set!#?}s!#8_&can!#Hx~!#Hx&!#_U=mu!#3yrB!#KJ/_loop!w`y8BL_COD!#3|m!#VB2<k_!#WP+!t4|;k_!xw+!t3|9k!{'t!t13Ak_!#B}z!vQ7!#B''!t3{@k_!#D>y!t86!#=>y!{86!#IQ,!we~!#K`z>tr_flush!u9~odel6tfb_X0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Keep.
Context {A : Type} (g : deflate_state -> A).

Variables wb wi : bool.

Record keeps : Prop := {
  k_tree_fc : forall s t a, g (set_tree_fc s t a) = g s;
  k_tree_dl : forall s t a, g (set_tree_dl s t a) = g s;
  k_heap : forall s a, g (set_heap s a) = g s;
  k_heap_len : forall s v, g (set_heap_len s v) = g s;
  k_heap_max : forall s v, g (set_heap_max s v) = g s;
  k_depth : forall s a, g (set_depth s a) = g s;
  k_bl_count : forall s a, g (set_bl_count s a) = g s;
  k_max_code : forall s t v, g (set_max_code s t v) = g s;
  k_opt_len : forall s v, g (set_opt_len s v) = g s;
  k_static_len : forall s v, g (set_static_len s v) = g s;
  k_sym_next : wi = true -> forall s v, g (set_sym_next s v) = g s;
  k_matches : wi = true -> forall s v, g (set_matches s v) = g s;
  k_bi_buf : wb = true -> forall s v, g (set_bi_buf s v) = g s;
  k_bi_valid : wb = true -> forall s v, g (set_bi_valid s v) = g s;
  k_pending : wb = true -> forall s v, g (set_pending s v) = g s;
  k_pending_buf : wb = true -> forall s a, g (set_pending_buf s a) = g s }.

Hypothesis K : keeps.

Local Ltac kr := rewrite ?(k_tree_fc K), ?(k_tree_dl K), ?(k_heap K), ?(k_heap_len K), ?(k_heap_max K), ?(k_depth K),
  ?(k_bl_count K), ?(k_max_code K), ?(k_opt_len K), ?(k_static_len K), ?(k_sym_next K), ?(k_matches K),
  ?(k_bi_buf K), ?(k_bi_valid K), ?(k_pending K), ?(k_pending_buf K).

Lemma k_heap_set : forall s i v, g (heap_set s i v) = g s.
Proof. intros. unfold heap_set. apply (k_heap K). Qed.
Lemma k_depth_set : forall s i v, g (depth_set s i v) = g s.
Proof. intros. unfold depth_set. apply (k_depth K). Qed.
Lemma k_bl_count_set : forall s i v, g (bl_count_set s i v) = g s.
Proof. intros. unfold bl_count_set. apply (k_bl_count K). Qed.
Lemma k_set_Freq : forall s t n v, g (set_Freq s t n v) = g s.
Proof. intros. unfold set_Freq. apply (k_tree_fc K). Qed.
Lemma k_set_Len : forall s t n v, g (set_Len s t n v) = g s.
Proof. intros. unfold set_Len, set_Dad. apply (k_tree_dl K). Qed.
Lemma k_set_Dad : forall s t n v, g (set_Dad s t n v) = g s.
Proof. intros. unfold set_Dad. apply (k_tree_dl K). Qed.
Lemma k_put_byte (WB : wb = true) : forall s c, g (put_byte s c) = g s.
Proof. intros. unfold put_byte. rewrite (k_pending K WB), (k_pending_buf K WB). reflexivity. Qed.
Lemma k_put_short (WB : wb = true) : forall s w, g (put_short s w) = g s.
Proof. intros. unfold put_short. rewrite !(k_put_byte WB). reflexivity. Qed.
Lemma k_send_bits (WB : wb = true) : forall s v l, g (send_bits s v l) = g s.
Proof.
  intros. unfold send_bits. destruct (Buf_size - l <? ds_bi_valid s).
  - rewrite (k_bi_valid K WB), (k_bi_buf K WB), (k_put_short WB), (k_bi_buf K WB). reflexivity.
  - rewrite (k_bi_valid K WB), (k_bi_buf K WB). reflexivity.
Qed.
Lemma k_sbs_run (WB : wb = true) : forall cs s, g (sbs_run s cs) = g s.
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply (k_send_bits WB). Qed.
Lemma k_bi_windup (WB : wb = true) : forall s, g (bi_windup s) = g s.
Proof.
  intros. unfold bi_windup. rewrite (k_bi_valid K WB), (k_bi_buf K WB).
  destruct (8 <? ds_bi_valid s); [apply (k_put_short WB)|]. destruct (0 <? ds_bi_valid s); [apply (k_put_byte WB) | reflexivity].
Qed.
Lemma k_bi_flush (WB : wb = true) : forall s, g (bi_flush s) = g s.
Proof.
  intros. unfold bi_flush. destruct (ds_bi_valid s =? 16).
  - rewrite (k_bi_valid K WB), (k_bi_buf K WB). apply (k_put_short WB).
  - destruct (8 <=? ds_bi_valid s); [|reflexivity]. rewrite (k_bi_valid K WB), (k_bi_buf K WB). apply (k_put_byte WB).
Qed.

Lemma k_pqdownheap : forall s t k, g (pqdownheap s t k) = g s.
Proof. intros. rewrite pqdownheap_shape. apply (k_heap K). Qed.

Lemma k_loop1 : forall f s t e n mc, g (fst (build_tree_loop1 f s t e n mc)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [build_tree_loop1]; [reflexivity|].
  destruct (n <? e); [|reflexivity]. destruct (negb (Freq s t n =? 0)).
  - rewrite IH. rewrite k_depth_set, k_heap_set, (k_heap_len K). reflexivity.
  - rewrite IH. apply k_set_Len.
Qed.
Lemma k_loop2 : forall f s t mc, g (fst (build_tree_loop2 f s t mc)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [build_tree_loop2]; [reflexivity|].
  destruct (ds_heap_len s <? 2); [|reflexivity].
  destruct (if mc <? 2 then (mc + 1, mc + 1) else (0, mc)) as [node mc'].
  rewrite IH. destruct (stree_has t); rewrite ?(k_static_len K), (k_opt_len K), k_depth_set, k_set_Freq, k_heap_set, (k_heap_len K); reflexivity.
Qed.
Lemma k_loop3 : forall f s t n, g (build_tree_loop3 f s t n) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [build_tree_loop3]; [reflexivity|].
  destruct (1 <=? n); [|reflexivity]. rewrite IH. apply k_pqdownheap.
Qed.
Lemma k_loop4 : forall f s t node, g (build_tree_loop4 f s t node) = g s.
Proof.
  ltac2:(KReplay.run1z (kr_t_FlushBlockModel ()) [] "##A_p%1p%2p'2g0000S10g000OQ!s-$10S11g002VS12g0046S13g004TS14p,1Ap,1gg004nS15f3f2f1f0O4O1p,1gf2O1O3i204nodepB1120i211t!s1$1i221s!s1$2S16i231fpB0123Q11Q12Q!t7$6NS17!t7'!sw$2Q!tH,Q15g006h!tF7e!ss$0!s+$1!s+$2Q10Q16!t,/7GS18g007dS19g008Bg008gS1:O1O1g009LS1;g00:nS1<g00<HS1=g00=`S1>Q1>g00?>S1?g00@WS1@Q!sD$B6S1AQ1=Q1AQ!s]$CYS1BQ1=f2g00E<S1Cg00F[S1Df2Q1;!uO%O3S1Eg00H3S1FQ1;Q1EO1Q19Q!t\$2O2f1Q1CO3S1GQ1Fg00HPS1HQ1G!sL1S1IQ1HQ1IO1Q!t-%CO2S1JO3S1KQ1F!sC$K!sZ3L!s=$L!sZ$Q1G!s[&MO3S1Nf1f0g00J2S1Og00JOS1PQ1Nf1Q1JO3Q!s3+MO3O2O4S1Qf0Q!sQ$KjS1RQ13Q!w+$LJS1SQ1QQ1MO2S1TQ!s4&JO2S1UO2Q1UQ1Tn010!s#$2010!tt/3!t2$f0O4!tH$f0O4Q1Cf0!s?%CO3!y4%R!s%$!y:-RQ11f0Q15f6Q1<!w]$>!s%$?Q!ww$Q!wr-Q!wm%4Q1CQ1Df4Q1;f4!wc'VQ!w^&V!w^23!w^&W!v}'W!v}3X!s=$X!wY%4!v|&YO3S1Z!sZ'Z!sZ3[!s=$[!wY&W!s[&\O3S1]f3f2Q1O!wB$]f3Q1Y!wO&!s3$\!wO'^!sL&!wJ&!w7$^Q1\O2S1_!s4'YO2S1`O2Q1`Q1_!wE>3Q1\f2O4!t>$f2!wE%!s?&!uv$af3Q1Of2!s\-4Q1a!sy1!}[&4O1O3!yn$McS1b!wu,!whI3!wh&3Q1;f!xh$S1cO3S1d!wk'd!vn/S1eO2S1f!{u%3S1g!w='g!sM1hO2S1i!s@$iO1S1j!t3&!wB$kO3S1l!s`'l!s`1mO2S1n!s@$nO1S1o!w}$g!sa&pO3S1qf!}z$!w}%qf2Q1k!w}&!s3$pO3O2S1rO4S1s!sO&!x$/sQ1pO2S1t!s4'kO2S1uO2Q1uQ1t!x$;S1vO3S1w!t1$f1O4S1x!tJ$!s2%yQ1Cf1O3S1z!v<+{O1S1|p,1A!|X&f0!w{,i241apB0124S1}Q!x&/zO1S1~Q!s<2yO1S20!s<3xO1S21!s<3wO1S22!s<3sO1S23!s<3qO1S24!s<3nO1S25!s<3lO1S26!s<3iO1S27!s<3gO1S28!s<3fO1S29!s<3dO1S2:!s<1f3O!uN%7!s8/O2Q2:g00NAS2;!z~&cO3O6Q29g00Ojp,1KQ1dQ1e!s<%8g00QSS2<Q!zv+O6Q27g00S>S2=!sV%gQ1h!s?%6Q2;Q1iQ1j!yn$O6Q25Q!sM'lQ1m!s:%4!sM$nQ1o!z0%6Q23g00TgQ!z^'rO4O6Q22g00VPQ!zI%v!sP%1g00X:S2>Q!yf-O6Q20Q2>Q!yn-O6Q1~!t8$!yv'O6Q1|Q2<Q!y~+O6S2?!ve%5f5Q1{f2Q1Of!zy/2@O4O1f4!sC%2@!tT%?i251bn0112501!{V%pB2125!#>[3Ybf4O1!#>_Ii262IH!s2$6!#?r$f0O4!s0%o").
Qed.
Lemma k_gb1 : forall f s t mc b ml h ov, g (fst (gen_bitlen_loop1 f s t mc b ml h ov)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop1]; [reflexivity|].
  destruct (h <? HEAP_SIZE); [|reflexivity].
  destruct (if ml <? Len s t (Dad s t (heap_get s h)) + 1 then (ml, ov + 1) else (Len s t (Dad s t (heap_get s h)) + 1, ov)) as [bits ov'].
  destruct (mc <? heap_get s h).
  - rewrite IH. apply k_set_Len.
  - rewrite IH. destruct (stree_has t); rewrite ?(k_static_len K), (k_opt_len K), k_bl_count_set, k_set_Len; reflexivity.
Qed.
Lemma k_gb2 : forall f s ml ov, g (gen_bitlen_loop2 f s ml ov) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop2]; [reflexivity|].
  destruct (0 <? ov - 2); rewrite ?IH, !k_bl_count_set; reflexivity.
Qed.
Lemma k_gb3i : forall f s t mc bits n h, g (fst (gen_bitlen_loop3i f s t mc bits n h)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop3i]; [reflexivity|].
  destruct (negb (n =? 0)); [|reflexivity]. destruct (mc <? heap_get s (h - 1)); [apply IH|].
  rewrite IH. destruct (negb (Len s t (heap_get s (h - 1)) =? bits)); [|reflexivity].
  rewrite k_set_Len, (k_opt_len K). reflexivity.
Qed.
Lemma k_gb3 : forall f s t mc bits h, g (gen_bitlen_loop3 f s t mc bits h) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop3]; [reflexivity|].
  destruct (negb (bits =? 0)); [|reflexivity].
  destruct (gen_bitlen_loop3i 574 s t mc bits (bl_count_get s bits) h) as [s' h'] eqn:E.
  rewrite IH. pose proof (k_gb3i 574 s t mc bits (bl_count_get s bits) h) as H. rewrite E in H. exact H.
Qed.
Lemma k_gen_bitlen : forall s t, g (gen_bitlen s t) = g s.
Proof.
  intros. unfold gen_bitlen.
  destruct (gen_bitlen_loop1 573 _ t _ _ _ _ 0) as [s1 ov] eqn:E1.
  match type of E1 with gen_bitlen_loop1 ?f ?s0 ?t' ?mc ?b ?ml ?h ?o = _ => pose proof (k_gb1 f s0 t' mc b ml h o) as H1 end.
  rewrite E1 in H1. cbn [fst] in H1.
  destruct (ov =? 0).
  - rewrite H1. rewrite k_set_Len, (k_bl_count K). reflexivity.
  - rewrite k_gb3, k_gb2, H1, k_set_Len, (k_bl_count K). reflexivity.
Qed.
Lemma k_gc2 : forall f s t nc mc n, g (gen_codes_loop2 f s t nc mc n) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_codes_loop2]; [reflexivity|].
  destruct (n <=? mc); [|reflexivity]. destruct (Len s t n =? 0); [apply IH|].
  rewrite IH. unfold set_Code. apply k_set_Freq.
Qed.
Lemma k_gen_codes : forall s t mc, g (gen_codes s t mc) = g s.
Proof. intros. unfold gen_codes. apply k_gc2. Qed.

Lemma k_build_tree : forall s t, g (build_tree s t) = g s.
Proof.
  ltac2:(KReplay.run1z (kr_t_FlushBlockModel ()) [] "##d]p%1p'2g0010S10g002Vg00ZAS11g00[aS12g00\AS13f0O1O1g00B6S14g00CYS15f1g00]`S16O2g00^>S17O2f0Q!sW%Q16g00_^S18g008gS19O1O6g00`<S1:Q!tB$46S1;O2S1<g006NS1=Q1<f0O2S1>g004TS1?Q1<Q11Q12Q13f1O1O1Q14Q15f2Q16O2Q!tD$1!sC&Q16Q18Q!t:%f0O3Q!t9$Q1;Q!sp23!sp-4!sp-3!sC&!sp6?p,1Ap,1g!s{-0f1!s4/g00`\S1@g00YbS1AQ1Ag006hO1O1S1Bf1f6f0O4g00b<S1Cg00cUS1Dg00<HS1EQ!v}$4nS1FQ!sc$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%jBO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$SS1Gg00doS1HQ12g00fOS1Ig009LS1Jg00flS1Kf1f8f0O3S1LO1g007dS1Mg008B!#IZ$1S1NO2S1OO1Q1Lf8Q1OO4f8Q13f8O1O4S1Pg00H3S1Qg00HPS1RQ1PO1Q1M!sg%2O2S1SQ1RQ1S!t0$F[S1TQ1Sg00E<S1UO2O3f8O2!tV%i201xi211si228max_coden2001120000121!s%$2!s:7O1p,1gf5O1O3i232E1pB1123f1!#L\86O!#L\+7!#L\,6!sC&!#L\/g00hOS1V!sq%f1f0O4S1WO3Q1@Q1Bf2f7f1O4!t/$>!t8'!s@$3f8f2O4!#N77!sG$5f:f4!sG'!#Mf;CQ1DQ1E!t~$FQ1GQ!xH$Q1IQ1JQ!x9$=!x9%XO1Q!w}%YO1Q1Xf=Q1YO4f=Q13f=!w}%ZQ1Q!w\$Z!ws3[!s=$[O1Q1TQ1[Q!wi&=O2!t-%!w?><!w?%42E2!w?$4!w?3!ud$8f=f7O4Q1WO3g00McS1\!uj,!uY@2f>f1O3S1]!uY+^O1S1_Q1]f>Q1^O4S1`f>Q13f>!u_%a!u_'a!u_/S1bO2S1c!s@$cO1S1d!ue$c!ue$S1eO3S1ff>O2S1gO1S1hp,1A!wc&f0!ud$@!ud%51apB0125S1iQ!u@/fO1S1jQ!s<2!t;$k!s<3aO1S1l!s<3`O1S1m!s<3]O1S1n!s<1f2O1Q1ig00hoQ1Bf9f>f8O4!yd-g00jUS1o!wW'@!sM-O3!x/&9O1!wZ$k2S1p!wx,:f?f9!{A&!z]-!sr&f0O3O1S1q!si$;!v4%61p!v4$6f0Q!|B+3f2O4S1rf1O6!sp7Q1r!tY+:O1O3!uX/;!s?$!wJ2BO1O3!wE%g00kN!~7&@!#4i$s!~:&A!~:,S1tf@!sI&!~=0!t^91Q1sQ!sY;!tz'Q1t!t{%p!#3d/A!#3d,B!tP/ufA!sF&!tP2!v}'Q!vj%!sb&C!sb$S1v!se$O1S1w!uj&!v{0<f;O4S1xf:!uC;x!u#,u!v|-Q1w!vw5D!vw,S1y!z>0vO1S1zQ!s<0fCO1!s8$=!s8/O2Q1zg00Ojp,1K!u?%3O6Q1wg00S>S1{p,1KQ!uP%3O6!s^$=O1f0O6i272H1pB2127!s+&,1gf4!sD'82H2!s>$8!s+%Q1ng00m4!t8$!#3-$4O6Q1mg00n]Q!#3%-O6Q1lg010CQ1GQ!#36/O6Q1kQ!tf'aQ1b!u#%jg00NA!~~$dQ1e!s;%hg011iQ!#3-$!u4%Q1CQ1g!#4T$O1g013T!s6,6!vn$4i292mc!s2$9i2:2s2!s2$:f1f0O2i2;1di2<1z!#6g%601!#6g$;12<f0O!v2%4!s+$!sx%3i2=3mc1!s3$=i2>2s!s2%>!sy%!so@3!so%!#30/15!s`&!}B&1O1O3ei2?1t!s~$?!s+$1o").
Qed.

Lemma k_scan_loop : forall f s t mc n p q c mx mn, g (scan_tree_loop f s t mc n p q c mx mn) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [scan_tree_loop]; [reflexivity|].
  destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? Len s t (n + 1))); [apply IH|].
  destruct (tree_counts q (Len s t (n + 1))) as [mx' mn'].
  rewrite IH.
  repeat first [ rewrite k_set_Freq | match goal with |- g (if ?c then _ else _) = _ => destruct c end ]; reflexivity.
Qed.
Lemma k_scan_tree : forall s t mc, g (scan_tree s t mc) = g s.
Proof.
  intros. unfold scan_tree. destruct (if Len s t 0 =? 0 then (138, 3) else (7, 4)) as [mx mn].
  rewrite k_scan_loop. apply k_set_Len.
Qed.

Lemma k_send_rep (WB : wb = true) : forall k s c cnt, g (send_tree_rep k s c cnt) = g s.
Proof.
  induction k as [|k IH]; intros; cbn [send_tree_rep]; [reflexivity|].
  destruct (negb (cnt - 1 =? 0)); rewrite ?IH; unfold send_dcode; apply (k_send_bits WB).
Qed.
Lemma k_send_loop (WB : wb = true) : forall f s t mc n p q c mx mn, g (send_tree_loop f s t mc n p q c mx mn) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [send_tree_loop]; [reflexivity|].
  destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? Len s t (n + 1))); [apply IH|].
  destruct (tree_counts q (Len s t (n + 1))) as [mx' mn'] eqn:ET.
  rewrite IH.
  destruct (c + 1 <? mn); [apply (k_send_rep WB)|].
  destruct (negb (q =? 0)).
  - destruct (negb (q =? p)); cbv beta iota zeta; unfold send_dcode; rewrite !(k_send_bits WB); reflexivity.
  - destruct (c + 1 <=? 10); unfold send_dcode; rewrite !(k_send_bits WB); reflexivity.
Qed.
Lemma k_send_tree (WB : wb = true) : forall s t mc, g (send_tree s t mc) = g s.
Proof.
  intros. unfold send_tree. destruct (if Len s t 0 =? 0 then (138, 3) else (7, 4)) as [mx mn]. apply (k_send_loop WB).
Qed.

Lemma k_send_all_loop (WB : wb = true) : forall f s bc r, g (send_all_trees_loop f s bc r) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [send_all_trees_loop]; [reflexivity|].
  destruct (r <? bc); [|reflexivity]. rewrite IH. apply (k_send_bits WB).
Qed.
Lemma k_send_all_trees (WB : wb = true) : forall s a b c, g (send_all_trees s a b c) = g s.
Proof. intros. unfold send_all_trees. rewrite !(k_send_tree WB), (k_send_all_loop WB), !(k_send_bits WB). reflexivity. Qed.

Lemma k_cb_loop (WB : wb = true) : forall f s lfc ldl dfc ddl sx, g (compress_block_loop f s lfc ldl dfc ddl sx) = g s.
Proof.
  induction f as [|f IH]; intros; [reflexivity|].
  rewrite cb_loop_S. cbv zeta.
  match goal with |- g (if ?c then _ else _) = _ => destruct c end; rewrite ?IH; apply (k_sbs_run WB).
Qed.
Lemma k_compress_block (WB : wb = true) : forall s lfc ldl dfc ddl, g (compress_block s lfc ldl dfc ddl) = g s.
Proof.
  intros. unfold compress_block, send_code. rewrite (k_send_bits WB).
  destruct (negb (ds_sym_next s =? 0)); [apply (k_cb_loop WB) | reflexivity].
Qed.

Lemma k_init_block (WI : wi = true) : forall s, g (init_block s) = g s.
Proof.
  intros. unfold init_block.
  rewrite (k_matches K WI), (k_sym_next K WI), (k_static_len K), (k_opt_len K), k_set_Freq.
  change (set_bl_tree_fc ?s ?a) with (set_tree_fc s TB a). rewrite (k_tree_fc K).
  change (set_dyn_dtree_fc ?s ?a) with (set_tree_fc s TD a). rewrite (k_tree_fc K).
  change (set_dyn_ltree_fc ?s ?a) with (set_tree_fc s TL a). apply (k_tree_fc K).
Qed.

Lemma k_tr_stored_block (WB : wb = true) : forall s buf len last, g (tr_stored_block s buf len last) = g s.
Proof.
  intros. unfold tr_stored_block. rewrite (k_pending K WB).
  destruct (negb (len =? 0)); [destruct buf|]; rewrite ?(k_pending_buf K WB), !(k_put_short WB), (k_bi_windup WB), (k_send_bits WB); reflexivity.
Qed.
End Keep.

Local Ltac keeps_tac := constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.

Lemma keeps_strm : keeps ds_strm true true.                 Proof. keeps_tac. Qed.
Lemma keeps_window : keeps ds_window true true.             Proof. keeps_tac. Qed.

Lemma keeps_lit_bufsize : keeps ds_lit_bufsize true true.   Proof. keeps_tac. Qed.
Lemma keeps_w_size : keeps ds_w_size true true.             Proof. keeps_tac. Qed.
Lemma keeps_sym_next : keeps ds_sym_next true false.
Proof. constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Definition bits4 (s : deflate_state) : Z * Z * Z * Z :=
  (ds_bi_valid s, ds_bi_buf s, ds_pending s, arr_len (ds_pending_buf s)).
Lemma keeps_bits4 : keeps bits4 false true.
Proof. constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma bits4_set_strm : forall s c, bits4 (set_strm s c) = bits4 s.
Proof. intros. destruct s; reflexivity. Qed.
Lemma bits4_set_opt_len : forall s v, bits4 (set_opt_len s v) = bits4 s.
Proof. intros. destruct s; reflexivity. Qed.
Lemma BINV_bits4 : forall PBL s s', bits4 s' = bits4 s -> BINV PBL s -> BINV PBL s'.
Proof. intros PBL s s' E H. unfold BINV in *. unfold bits4 in E. injection E as E1 E2 E3 E4. rewrite E1, E2, E3. exact H. Qed.

Definition trees8 (s : deflate_state) :=
  (ds_dyn_ltree_fc s, ds_dyn_ltree_dl s, ds_dyn_dtree_fc s, ds_dyn_dtree_dl s, ds_bl_tree_fc s, ds_bl_tree_dl s,
   ds_l_max_code s, ds_d_max_code s).
Lemma trees8_upd4 : forall s A P B V, trees8 (upd4 s A P B V) = trees8 s.
Proof. intros. destruct s; reflexivity. Qed.
Lemma trees8_send_bits : forall s v l, trees8 (send_bits s v l) = trees8 s.
Proof. intros. rewrite send_bits_shape. apply trees8_upd4. Qed.
Lemma trees8_sbs_run : forall cs s, trees8 (sbs_run s cs) = trees8 s.
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply trees8_send_bits. Qed.

Definition tfb_X0 (s : deflate_state) : deflate_state :=
  if (0 <? ds_level s) && (cs_data_type (ds_strm s) =? Z_UNKNOWN)
  then set_strm s (cset_data_type (ds_strm s) (detect_data_type s)) else s.

Lemma k_tr_flush_block : forall {A} (g : deflate_state -> A), keeps g true true ->
  forall s buf len last, g (tr_flush_block s buf len last) = g (tfb_X0 s).
Proof.
  ltac2:(KReplay.run1z (kr_t_FlushBlockModel ()) [] "#$?Vp%1p%2p%3p%4p'2p200g0010S10f1pB1000g016Xf1f0g0189S11Q11O4Q1!s6$YS12g0046S13O1Q13Q13g00KjS1!sI&9;S15g019XS16g01;;S17f3O1O1g01<YS18O2g01>3S19f3g01?RS1:Q!sK%g01A7S1;!sW$2O2f3n010!s#$20000!t2$06NS1<Q10f0O!t\$TS1=!s5$Q!tT$Q15Q16Q17f4O1O1Q18O2Q19f4Q!t6%4O1Q1;!sC$2O2f4!t11O3g01BWS1>g015>S1?Q1?f1g01D4S1@!u3$ETS1AO2O1S1Bg00`<S1C!tG$3O2S1DQ1<Q1Df0O2Q1=Q1DQ1>Q!sm%2Q1@O2Q!sc%f0O3Q!s_'!sP34!sP5=f<f;!sW$C!sQ$!t;$E!sb$!up%CQ!s5$O2S1Fg01G4S1Gg00]`S1Hg01GQS1If9O1O2S1J!tH-Ff1g00hOS1K!sh%Q1K!t0%!s/$0Q13f1!t0$3g01I0S1Lg007GS1Mg01IMS1Ng01ImS1Og00J2S1PQ1Pg01KDS1Qf!xi$07dS1Rg01LhS1Sg008gS1TO1O1S1UO2Q1RQ1S!s%$!s;$O1S1VO2O1Q1UO2S1WQ1NQ1OQ!t$'MMS1Xf1!sF&Q!sR0YO2Q!zB$NnS1Z!tM%1PPS1[O2O2Q1WQ1Y!xb24Q1WO4f0O4S1\i201xi211si22;max_blindexn20011!sX$121!s%$2Q!vR>9!u$%f7!uT%g008BS1]!uY-^!y[%_O4Q!s'%HO!zM/100!x[+Q10f1!w{-0!wY&0g01QhS1`Q15f<Q1H!sy%ag01RFS1bg01S_S1c!sS+U9S1dQ1M!tk&=!tk$]Q!tf0e!sk%f!{&%2!t?$4f>Q11g01UWS1gi233bufi241zn10112300021012400S1h!|7$V7S1if1f>f=f<O4!}V+f2f0O2S1jg01WVS1kg01Y4S1lf1!xN%ZMS1mg01Zm!tm$T!zs%nf<O2S1oQ1U!}]$\PS1pg01^6S1qg01_\S1rg01aBS1sO5Q!s~$bhS1tQ!t%&Q!s|$dF!s|/u!s|%v!s|$S1w!tP%efS1xQ1wO1!sR,!s@%gJS1y!s@5f4!s{/zO4S1{g01hnS1|Q1{!zD$jTS1}!s3'l:S1~!s3'm`S20!s3$O5!z[01!s41O1S21O1Q2!s>/101i252p0i268opt_lenb!zl&5!zl-6i271pi28;static!sN/7!sN'5128!{P37122O1f;!x/'dQ1J!#6e+9!#6e'!#6g$9!#6g%9!#6g$9!#6g%9!}'21O3i292E5pB1129f1!#5`87!#5`-!#4?,f0O4!xt$oF!sV$0g00jUS22!#70&!sR+g01ocS23Q1?g021ES24Q24!t,&8!t,,S25Q1@Q1xQ25O1O3S26Q1AQ1yQ26O1O3g022^S27O2S28!#4<'!s%'XQ28O1g024>S29Q1U!yD$24[S2:g00YbS2;Q!s%Rg006h!}K%!s$?S2<Q28g00H3g026=!zG-2=O3S2>!s8,!wk%^!s'+!~I$O2Q2>O4S2?!w#,2f1O4S2@f0O6!wZ$0Q!vz'Q2?O3!s4-@O3O3g00k!s8$!w/$Q!w&/9!w&$S2A!w,&B!w,'BO1S2CO3S2D!w0'DO1S2EO3S2FQ!w1%G!w17GO1Q!w+'Q2:Q2<Q2GQ2=O3!uaBS2HO2S2I!u2$=fAf@f0O1f@f:!zO%:2s5pB01!w{$McS2Jf@f?!t?$S2Kf@!s[%0!sW,;1a!sV$;S2LQ!sT'FO1S2MQ!s8-!uN$N!s8/!us$O!s8/AO1S2P!s8,!|P$2LQ1<!s4'O2Q2Pg027\S2Q!s[$11Q11f>!w&%7O6Q2OQ!sA1Q!w>%!sB$Ng029BS2R!sG1!wW$2CO8O6Q2MQ!sE3!wc$2E!sE%K!t,4!wo$7O6f?Q2I!{i$:g!sH1GQ2H!sH$3!yd&!uF$3O1!uL&3Q1GQ1HQ1If>!#6M$!#8z$=fCfB!#@g'Q!#@v%Ff0!#<e>6!#@9$Q1LQ1M!#>v-Q1Qf6!#>q62S!sM1X!sM:TO2Q15Q1Z!sF%!#?6$2SQ2T!#510S2UO4Q2SO4f5O4!tz?@!#<t%>Q!#>J%2VO4Q!s'$!#>JVQ!#>E$C!#>E%Q1bQ!#>8&Q!#>3-D!{s&!#=v0E!ww$g!#=e4O2Q1if1fEfDfC!#=]+jQ1k!#<G+nfCO2Q1UO3Q1pQ1qQ1rQ!#<t%Q!#<o-u!sN+S2W!s8$xQ2W!#<;1!~i$!s;2zO4S2XQ1|Q2XO1Q1}!s-&~!s-%20!s-$!#<,DYO1Q2Y!#<,0!#;s6!#;_MB!w&+f!#KE,@O!#;^&S2ZO2Q19f@!#;a%@!#;a$@!#4U$S2[f@!#;d4f0Q1a!{q,DfC!t5%f0!xG<?!xG&!{i?7!{B8\!{i3!sM9]!{i+7!{i-\Q2]!{i3^!yq/@!yqA7!~n$>O4S2_!#DS'!s}$^O2S2`!z#&7!z#&>!z#B!sN%u!sN+S2a!z#'a!z#7!s;3f6!#9;,4S2b!z3$b!z3&b!z3&b!z3&b!z3GcO1Q2c!z31O1!x@'!yJ,AO!#Qi-A!yE&A!yE%A!#B$%A!w23dO1S2e!yH$2J!#62$!y47>!y4'2U!wc/?!wc=S2fQ1if6f?f>f=!#I8,Q2S!sl&!w`$6!w`&=!w`B!sN%u!sN+S2g!w`'g!w`7!s;3f5!w`1h!w`$h!w`&h!w`&h!w`&h!w`CS2iO1S2jO1S2kfC!|t%0Q2eO3!#=j&l!vp'2iO1Q2lQ2f!}I,EfD!}I,if8fAf@f?!vE/!}228!|c8m!}e02m!}A3!s\9n!}A+8!}A-mQ2n!#3Q1!wk'8!wk&?O2S2!#M[$S2p!wq1S2q!wt,!sW%u!sW%r!sW&s!ww's!wb/S2t!wz'!s>2u!#Ra+!s8&vO4S2w!x$$wO1S2x!x'$!s1$y!x-$!s1$z!x1$!s1${O5S2|!|qA!wP'!|Y,B!|Y0B!|Y&B!|Y%B!|Y&B!|Y3}O1S2~!|Y'DfCf7!t'%=fEf0Q2~!y1+3!sH+=O1Q!s4$Q10Q2d!tT$!y3$f0O1!sY$i2<2s0!s_$<Q1<fDQ2eO2f=f<O6!t1&3O6fCQ2_O1g02<JS31!#8@$1Q11fBQ1<!uV$1O2S32!#6/':O6Q2`!zO,FfE!zO,!xc$9!xc&@O2S33!}S@!sQ%u!sQ%4!x]%35!x]&35!}V6!s;4f8!}V036Q1|Q36!}V%!s-%~!s-%20!s-$!}V3O1!u8'!x7,C!x70C!x7&C!x7%C!x7&C!#<-2S37!x4'EfDQ2pO1S38fE!vE%0Q37!x8,9!sL&!|X$!s4,>!s4'!xF$}!xF&FfE!xF$!sg+!x@$EQ2~O2f>f=O6!so%f4O6S3:Q38g02>5S3;!#36$!x?$CQ32f8Q!}=%9O6fDQ2q!xi$?ZS3<!sP2Q!}]2;O6!uN+wO1S3=!u+,!}7$S3>Q!uL43:Q3>Q!tU8r!tU&Q3=g02ADS3?!tQ4sQ2tQ2uQ2vO:!u#%|O1Q!tz6wQ2xQ2yQ2zQ2{O;O6i2=1bn0112=01!#;B$pB212=!s:7Q2kg02BnS3@!#:h$!t$$A!t$$iO7O6S3AfBQ1bQ2jO1!vQ$DTS3B!sS4jO7O6Q3A!t381=fBfA!z$'a!#B/6f!#7</!#7o15!#7963C!#7`2!sM9D!#7`'5!#7`+3CQ3D!#4<13EO2Q1hO2Q1if5!#_,3!sZ$E!#8-'5Q!#^Y%!~?;5Q!#]|&3F!~5'F!~57!s;2zO4S3G!~%$G!~%&G!~%&G!~%&G!#A;E3HO1Q3H!#A;2S3I!wP,!~R'?!#Gb+3JQ19f?!~U&?!~U%?!~U%S3Kf?!vS3LO1O3e!xQ$Q!t&/dQ11Q3JO2Q!s\5!sY%!~H%3L!~H%Q!#Ws70!#[w,3M!#Wp%3MO1O3S3N!#Wm%3NO1O3!#Wg$3O!#Wg53O!#Wg43O!#WgFO2f6!#l}$!#:;&Cf1!#SJ$!#?w,!#Op%?!#OpB@!#JO'!s5'!#Q>$3PO!#DP,A!#DP=3QQ1ifB!#A143PQ!sl%!z[$B!#5B%!z[<B!#44%3S3R!z['R!z[7!s;5H!#?D,3SO4S3T!zk$T!zk&T!zk&T!zk&T!#DFC3UO1S3VO1S3WQ3V!zq3fDfB!#[D$>2H!#cF$>!#cL$!#8_&!yS9!yq$!yT,X!yT'X!yT%Y!yT'Y!yT-Z!yT7Z!yT6Z!yTJ5!yA%CfBf6!#Qr,2ZQ!#Q=8!ya&>!ya+!#?S7!yv:A!yv1A!yv+[!yv/B!#P,@C!yu%O4S3\!yv-[Q3[O2S3]!yy&CQ!#@oACQ!#@e'^!yy'^!yy7!s;1!yi%_!yi$_!yi&_!yi&_!yi&_!#5VF`O1Q3`!yc4EfC!#UE%!#=X%!z7%a!#@:'!sH'!#@=&b!sO+UO1Q3bQ3Q!w\,GfF!w\,ifD!v\%!#KZ/!wQ$B!wQ+cQ3c!}^+D!uz$nf!z_$d!vL&e!#JC13f!vs,!sW%u!sW%g!sW&h!v}'h!vh/S3i!w$'!s>2j!w'&k!w'$kO1S3l!w-$!s1$m!w1$!s1$n!w4$!s1$oO5S3p!w:AfFfD!vz,F!vg%fF!vF%0!sD'!vv%Q1<!sH'O2fEQ3\O1Q31!{M%1Q11fDQ32!zK+:O6Q3]!w>,HfG!w>,!vi$E!vi&BO!#Rs@!sN%u!sN+S3q!v]'q!z\7q!z\6r!vW$r!z\&r!z\&r!z\&r!#H77GfE!v:,GfFQ3eO1S3sfG!uF%0!sH'!z6't!sO&fDO1Q3tQ1<!s4'O2S3uQ3sQ3;!z?%!vN$EQ32fDQ!y]%9O6fFQ3f!#Db$!sK1Q!yx2!#F^%!tb$!xZ$vQ!tK+!yR$S3wQ!t]43uQ3w!tP9g!#F^'vQ3?!tL4hQ3iQ!zC%:!tu%p!tu9kQ3lQ3mQ3nQ3oO;O6!#FTA0!#EG'3aQ3@!#GQ23U!#FO$xfDQ3WO1Q3B!sI4V!#FE$x!t87!w_$>!s+$9f;f:f2f1O8!#F[IO!#~=%!~d&yO!#EA+?!#EA5yQ!sI%!{A$?!#EAB?!#EA+z!{3'z!{37z!{36{!{3${!{3&{!{3&{!{3&!#{jF3|O1Q3|!#EA4}fAf?!#DN-}!#DN/g!#DN?!wI92!wI$2!#>;&9i2?2mb!s2$?!#sP$f1f0O2i2@1d!#g{'1!#gg$@124f0O1!sg'2127Q1=f8f7!#o^4!#p4+5!}%%~!$1<-Q1BQ1\!$,{R!#8]&3!xw'40O4Q!s'$!#n@]8!#ENB9!#n@7:!#>F@1f:f9f8!#n@<8O!#n@H!sN'S4!s8%xQ41!z[6!s;3zO4S42Q1|Q4!uR$}!s-&~!s-%20!s-$!z[D43O1Q43!z[1!#n@a7!w&,3~!#M]+5O!$&y05!#M\%5O1Q1;!y]%O2f5!{S6i2A2E0!zP$A!s+$<Q1=f6f5g02F9f3f2!$&b%1!s9$GW!$=<$!s`$B4last!{c$Bi2C3len!s3$C!s+$!#9F$1i2D1K!s1$Di2E1g!s1$Ei2F1A!s1$Fo").
Qed.

Lemma set_strm_strm : forall s c, ds_strm (set_strm s c) = c.
Proof. intros s c. destruct s; reflexivity. Qed.

Lemma tr_flush_block_strm : forall s buf len last,
  ds_strm (tr_flush_block s buf len last) =
    if (0 <? ds_level s) && (cs_data_type (ds_strm s) =? Z_UNKNOWN)
    then cset_data_type (ds_strm s) (detect_data_type s) else ds_strm s.
Proof.
  intros. rewrite (k_tr_flush_block ds_strm keeps_strm). unfold tfb_X0.
  destruct (_ && _); [apply set_strm_strm | reflexivity].
Qed.

Fixpoint bl_calls (s : deflate_state) (r : Z) (n : nat) : list (Z * Z) :=
  match n with
  | O => []
  | S n' => (Len s TB (arr_get bl_order_a r), 3) :: bl_calls s (r + 1) n'
  end.

Lemma bl_calls_ext : forall s s' r n, (forall c, Len s' TB c = Len s TB c) -> bl_calls s' r n = bl_calls s r n.
Proof. intros s s' r n H. revert r. induction n; intros; cbn; [reflexivity|]. rewrite H, IHn. reflexivity. Qed.

Lemma send_all_loop_fuel : forall f s bc r, (Z.to_nat (bc - r) <= f)%nat ->
  send_all_trees_loop f s bc r = sbs_run s (bl_calls s r (Z.to_nat (bc - r))).
Proof.
  induction f as [|f IH]; intros s bc r Hf.
  - replace (Z.to_nat (bc - r)) with 0%nat by lia. reflexivity.
  - cbn [send_all_trees_loop]. destruct (Z.ltb_spec r bc).
    + replace (Z.to_nat (bc - r)) with (S (Z.to_nat (bc - (r + 1)))) by lia. cbn [bl_calls sbs_run].
      rewrite IH by lia. rewrite (bl_calls_ext s (send_bits s (Len s TB (arr_get bl_order_a r)) 3)) by (intros; apply sb_Len).
      reflexivity.
    + replace (Z.to_nat (bc - r)) with 0%nat by lia. reflexivity.
Qed.

Definition sat_calls (s : deflate_state) (lcodes dcodes blcodes : Z) : list (Z * Z) :=
  [(lcodes - 257, 5); (dcodes - 1, 5); (blcodes - 4, 4)] ++ bl_calls s 0 (Z.to_nat blcodes).

Lemma send_all_trees_eq : forall s lc dc bc, 0 <= bc <= 19 ->
  send_all_trees s lc dc bc =
    send_tree (send_tree (sbs_run s (sat_calls s lc dc bc)) TL (lc - 1)) TD (dc - 1).
Proof.
  intros s lc dc bc Hbc. unfold send_all_trees, sat_calls. cbv zeta.
  rewrite send_all_loop_fuel by lia. replace (bc - 0) with bc by lia.
  rewrite sbs_run_app. cbn [sbs_run].
  set (s3 := send_bits (send_bits (send_bits s (lc - 257) 5) (dc - 1) 5) (bc - 4) 4).
  rewrite (bl_calls_ext s s3) by (intros; subst s3; rewrite !sb_Len; reflexivity). reflexivity.
Qed.

Lemma build_bl_tree_loop_range : forall f s mb, 2 <= mb -> 2 <= build_bl_tree_loop f s mb <= mb.
Proof.
  induction f as [|f IH]; intros s mb H; cbn [build_bl_tree_loop]; [lia|].
  destruct (Z.leb_spec 3 mb); [|lia].
  destruct (negb (Len s TB (arr_get bl_order_a mb) =? 0)); [lia|].
  specialize (IH s (mb - 1) ltac:(lia)). lia.
Qed.

Definition is_some (buf : option Z) : bool := match buf with Some _ => true | None => false end.

Definition tfb_X5 (X0 : deflate_state) : deflate_state :=
  let X1 := build_tree X0 TL in
  let X2 := build_tree X1 TD in
  let X3 := scan_tree X2 TL (ds_l_max_code X2) in
  let X4 := scan_tree X3 TD (ds_d_max_code X3) in
  build_tree X4 TB.
Definition tfb_mb (X5 : deflate_state) : Z := build_bl_tree_loop 17%nat X5 18.
Definition tfb_X6 (X5 : deflate_state) (mb : Z) : deflate_state :=
  set_opt_len X5 (wrap64 (ds_opt_len X5 + 3 * (mb + 1) + 5 + 5 + 4)).

Definition tfb_branch (X6 : deflate_state) (buf : option Z) (len : Z) : Z :=
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3 in
  let opt_lenb' := if (static_lenb <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then static_lenb else opt_lenb in
  if (wrap64 (len + 4) <=? opt_lenb') && is_some buf then 2
  else if static_lenb =? opt_lenb' then 0 else 1.

Definition tfb_emit (d : Z) (X6 : deflate_state) (mb : Z) (buf : option Z) (len last : Z) : deflate_state :=
  if d =? 2 then tr_stored_block X6 buf len last
  else if d =? 0 then
    compress_block (send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
  else
    let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
    let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
    compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s).

Definition tfb_pre (s : deflate_state) (buf : option Z) (len last : Z) : deflate_state :=
  if 0 <? ds_level s then
    let X6 := tfb_X6 (tfb_X5 (tfb_X0 s)) (tfb_mb (tfb_X5 (tfb_X0 s))) in
    tfb_emit (tfb_branch X6 buf len) X6 (tfb_mb (tfb_X5 (tfb_X0 s))) buf len last
  else
    tfb_emit (if (wrap64 (len + 4) <=? wrap64 (len + 5)) && is_some buf then 2 else 0) s 0 buf len last.

Definition tfb_fin (last : Z) (pre : deflate_state) : deflate_state :=
  let s' := init_block pre in if negb (last =? 0) then bi_windup s' else s'.

Strategy expand [tfb_X0 tfb_X5 tfb_mb tfb_X6 tfb_branch tfb_emit tfb_pre tfb_fin is_some].

Lemma tfb_emit_cases : forall (c1 c2 : bool) X6 mb buf len last,
  tfb_emit (if c1 then 2 else if c2 then 0 else 1) X6 mb buf len last =
    if c1 then tr_stored_block X6 buf len last
    else if c2 then compress_block (send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
    else
      let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
      let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
      compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s).
Proof. intros. destruct c1, c2; reflexivity. Qed.

Lemma tfb_emit_cases0 : forall (c : bool) X mb buf len last,
  tfb_emit (if c then 2 else 0) X mb buf len last =
    if c then tr_stored_block X buf len last
    else compress_block (send_bits X (Z.shiftl STATIC_TREES 1 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl.
Proof. intros. destruct c; reflexivity. Qed.

Lemma build_bl_tree_tfb : forall X0,
  build_bl_tree (build_tree (build_tree X0 TL) TD) = (tfb_X6 (tfb_X5 X0) (tfb_mb (tfb_X5 X0)), tfb_mb (tfb_X5 X0)).
Proof.
  intros X0. unfold build_bl_tree, tfb_X6, tfb_X5, tfb_mb. cbv zeta.
  replace (BL_CODES - 1) with 18 by reflexivity.
  match goal with |- ?a = ?b => constr_eq a b; exact (@eq_refl _ a) end.
Qed.

Lemma tr_flush_block_eq : forall s buf len last,
  tr_flush_block s buf len last = tfb_fin last (tfb_pre s buf len last).
Proof.
  intros s buf len last. unfold tr_flush_block, tfb_pre, tfb_X0.
  destruct (0 <? ds_level s); cbn [andb].
  - remember (if cs_data_type (ds_strm s) =? Z_UNKNOWN
              then set_strm s (cset_data_type (ds_strm s) (detect_data_type s)) else s) as X0 eqn:E0.
    cbv zeta. rewrite build_bl_tree_tfb. cbv beta iota zeta.
    set (s5 := tfb_X6 (tfb_X5 X0) (tfb_mb (tfb_X5 X0))). set (mb := tfb_mb (tfb_X5 X0)) in *.
    match goal with |- (if _ then bi_windup (init_block ?P) else _) = _ => set (PRE := P) end.
    change (tfb_fin last PRE = tfb_fin last (tfb_emit (tfb_branch s5 buf len) s5 mb buf len last)).
    apply (f_equal (tfb_fin last)). subst PRE.
    unfold tfb_branch, is_some. cbv zeta. rewrite tfb_emit_cases. cbv zeta.
    match goal with |- ?a = ?b => constr_eq a b; exact (@eq_refl deflate_state a) end.
  - cbv beta iota zeta.
    match goal with |- (if _ then bi_windup (init_block ?P) else _) = _ => set (PRE := P) end.
    change (tfb_fin last PRE = tfb_fin last (tfb_emit (if (wrap64 (len + 4) <=? wrap64 (len + 5)) && is_some buf then 2 else 0) s 0 buf len last)).
    apply (f_equal (tfb_fin last)). subst PRE.
    unfold is_some. rewrite tfb_emit_cases0.
    destruct (wrap64 (len + 5) =? wrap64 (len + 5)) eqn:E; [| exfalso; rewrite Z.eqb_refl in E; discriminate E].
    cbv beta iota. match goal with |- ?a = ?b => constr_eq a b; exact (@eq_refl deflate_state a) end.
Qed.

Lemma trees8_send_loop : forall f s t mc n p q c mx mn, 1 <= mn ->
  trees8 (send_tree_loop f s t mc n p q c mx mn) = trees8 s.
Proof.
  induction f as [|f IH]; intros s t mc n p q c mx mn Hmn; [reflexivity|].
  rewrite send_loop_S by exact Hmn.
  destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? Len s t (n + 1))); [apply IH; exact Hmn|].
  destruct (tree_counts q (Len s t (n + 1))) as [mx' mn'] eqn:E.
  pose proof (tree_counts_range _ _ _ _ E) as [_ Hmn'].
  rewrite IH by lia. apply trees8_sbs_run.
Qed.

Lemma trees8_send_tree : forall s t mc, trees8 (send_tree s t mc) = trees8 s.
Proof.
  intros s t mc. unfold send_tree. destruct (Len s t 0 =? 0); apply trees8_send_loop; lia.
Qed.

Lemma tfb_emit_2 : forall X mb buf len last, tfb_emit 2 X mb buf len last = tr_stored_block X buf len last.
Proof. reflexivity. Qed.
Lemma tfb_emit_0 : forall X mb buf len last,
  tfb_emit 0 X mb buf len last = compress_block (send_bits X (2 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl.
Proof. reflexivity. Qed.
