(** * Bridge.DEmit.BrSendAll — pair D30 (send half) of PAIRS.md: [send_all_trees], S5 vs RT.

    S5's [FlushBlockModel.send_all_trees_eq] writes the dynamic-tree header
    as [sbs_run] over [sat_calls] (the three counts, then one 3-bit length
    per bit-length code in [bl_order]) followed by the two [send_tree]s;
    RT's [send_all_trees] is the same with [sat_ranks] for the lengths.  The
    proof chains [BrSbs.br_sbs_run] and [BrSendTree.br_send_tree'] twice;
    between them [nbw] (every field the tree relation reads) is unchanged,
    since the bit writer touches only [pending_buf], [pending], [bi_buf],
    [bi_valid].

    As in [BrSendTree], the statement adds [lc <= L_CODES] (RT's [send_go]
    fuel; see [BrScanTree.scan_cex]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees TreeModel ScanModel SendModel FlushBlockModel
  RefSendTree4.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Trees ZBitsOut.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrSbs BrSendTree.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require BrTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BrSendAll () := KReplay.lz_vm "#$W{I99OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC;!tjb6Bridge5DEmit5BrSbs2SM4upd4C!unr>ds_pending_buf!t,f5Trees9send_bits!u$s:!u$,!t%s9ds_bi!u~j!t$0;!t$%validI!yS72eq!z3/!s@$9Datatypes4prod00!tdf6ZIface3arrC:!zeo9BrSendAll3nbw!xcwmatche!yfuset!xd{set!zj{?!t&-_bufK!yRA1!x\k8IRelDefl2DS?ds_dyn_ltree_fc!uZs<!wa&!|E$!u7~!u7&dl!t2~_d!vC'!t2~!t2%!u>y=ds_bl_!u<~!t0/!u:y;!t0%count!t-w7ds_heap!t&w8ds_depth!wA{l_max_code!t0{d!t0~DS>!xK%!t1~!yV$heap_len!t-~p_max!t-w:ds_opt!u5{=ds_static!t0{!#>F}!u32!#@Ou!w@'!t%r!~w,!#F3u!zL+!t&{!v/v!#7+'!#I;v!#94&!t&r!#4k2!{Cvd!t+~!#94/!t+v!#>U,!t+~!#F@t!#Bw3!t-~!u6~!#GG+!t-~e_fcK!#Rz:1!tHd!#9D&S5FieldsP!tI2__!#Mh1!t@~!vk%!t@~!t@2d!uZ~!uZ9d!uZ~!uZ1N!}w0!t>~!t>6!uV~!uV0!#6[+!t>~!t>-d!t>~!t>3O!#;@0!t?~!t?&L!#=],!t<~!t<&H!#@w&!uN~!uN,!#B1&!t<~!t<3max!t<~!t<&I!#Fb&!t9~!t9&K!#Hx+!|{~!|{-!#K;+!uS~!uS-!#MV%!y9~!y9-!#<P;!t<~!#7@5!t<|d!uR~!uR5d!uR~!uR,J!#<@<!t:~!uN~!uN-!#9_9!t:xd!t:~!t:/K!#<0=!#:nw!#<+7!t8tD!#<$6!uFx!#;|7!t8}!#;x2!t8tE!#;t7!t5tG!#;p9!|[x!#;l9!uKx!#;h6!}lx!#;d4!#z#i!t;A!#6g&!t;~!#;b4!t;~!t;,!uP~e!#E]%!#;`2!t9~!t9'!uL~!uL'!#952!t9~d!t9~!t9-J!#;\6!t:zG!#;[3!t7zC!#;Z/!uD~!#;Y0!t7~!t7$!#;X'!t7zD!#;W0!t4zF!#;V2!|S~!#;U2!uI~!#;T/!t6zM!#;S:!$1q$!t=~!#6]0!t=~!#;W6!t=~!t=+!uT~!uT%K!#;[8!t;~!t;&!uP~!uP,!#985!t;}d!t;~!t;0L!#;c9!t<yI!#;e6!t9yE!#;g2!uH}!#;i3!t9~!#;k2!t9yF!#;m3!t6yH!#;o5!|c}!#;q5!uM}!#;s2!t8%!$U#x?!$S&'_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SCM := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.ScanModel.

(* ------------------------------------------------------------------------- *)
(* 1.  The fields the tree relation reads survive the bit writer             *)
(* ------------------------------------------------------------------------- *)

Definition nbw (s : DS.deflate_state) :=
  (DS.ds_dyn_ltree_fc s, DS.ds_dyn_ltree_dl s, DS.ds_dyn_dtree_fc s, DS.ds_dyn_dtree_dl s,
   DS.ds_bl_tree_fc s, DS.ds_bl_tree_dl s, DS.ds_bl_count s, DS.ds_heap s, DS.ds_depth s,
   (DS.ds_l_max_code s, DS.ds_d_max_code s, DS.ds_bl_max_code s, DS.ds_heap_len s, DS.ds_heap_max s,
    DS.ds_opt_len s, DS.ds_static_len s, DS.ds_matches s)).

Lemma nbw_send_bits : forall s v l, nbw (DT.send_bits s v l) = nbw s.
Proof.
  ltac2:(KReplay.run1z (kr_t_BrSendAll ()) [] "#$eap%1p%2p%3p%4p'2g0000S10g001PS11Q11g001nS12Q!s<$2Lf2g003hS13g005GS14f2f1f0O3S15O1S16g006ZS17Q!s6%8g0085S19!s6&:g009OS1;!s6&<O5S1=!t,%:kS1>g00;ES1?Q!s%:g00;eS1@Q1@O2S1A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!t-:1Q11O2S1I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&OO2S1Pg00=3S1Qf0O1Q1Qf3O1O3i201dpB0120Q12!vs%>OS1Rg00?jS1Sg00AES1Tg00BaS1Uf2Q16O2S1VQ18O2S1WQ1:O2S1XO1S1Y!ts$>Q!t<$DAS1ZQ1HQ1OQ1ZQ!uU$!s/$F!s/'E!s/'D!s/'C!s/'B!s/'A!s/'@Q1@g00DaS1[g00FES1\Q1SQ1TQ1Uf3Q13Q14f3f2f1O3S1]O!ur$^Q17Q!s3'_Q19!s3+`Q1;!s3+aO1S1bg00GbS1cQ1aO1O4S1dg00IFS1e!s8+fg00JjS1g!s8+hg00LNS1i!s8+jg00N0S1k!s8+lg00ORS1m!s8+ng00Q2S1o!s8+pg00RNS1q!s8+r!un$N!vr$ZQ!xE$!s/$L!s/'K!s/'J!s/'I!s/'!|/&SkS1s!sw$S1tg00UMS1u!t/+vg00VoS1w!s8+xg00XRS1y!s8+zg00Z2S1{!s8+|g00[RS1}!s8+~g00]1S20!s8&f0O4O4Q!xlsQ1[f3O1Q1c!z{$4Q1e!s/'g!s/'i!s/'k!s/'m!s/'o!s/'q!s/'!v|`Q1s!t\%u!su'w!s/'y!s/'{!s/'}!s/&20!s/%g00^SS21!s4%O4S22O3i211z!}C$1!}C+`2S23Q!|l$24!|l+!vy-!y;8~f0O4Q1RQ1`O1S25!wU$22O3!t+2aPS26!t+&7!t+L!vC+|!t5$23!t5&8O4Q!t:9@g00bkS29!t:&:!x<$!t:2!y;+p!u4%!tG?Q26!tC&;O4Q!tH3i221a!tM$2!ua+dDS2<!tM&=!ua7!tM,Q29!t'&>O4S2?!tY@!y?+z!v'%!t^7!w<2e`S2@!tY&A!tY6!t@K!zY+x!tI%<!u+&B!tVF@g00g<S2C!tV&D!wX@!}m+n!t8%>!|LTxQ2@!tm&EO4Q!tr6S2F!tu/2!tu+hTS2G!tu&H!tuI!#3d'l!t~%C!tI&I!u3'!t:71g00j0S2J!t:&K!y<@!t:6Q2G!t6&LO4Q!t;+S2M!vKR!#3q'v!u5%!vP:O!yt8kOS2N!u9&O!u96!t\]!#5O't!te%J!ud&P!trTlmS2Q!tr&R!trwf0Q2N!tm&SO4Q!trR@g00nKS2T!tr&U!z5R!#:s'j!vH%!x~0!uQbQ2Q!uO&VQ2SO4S2W!uU$S2X!uX$S2Y!u[$S2Z!u^$S2[!ua$S2\!|v&]O!|v8oiS2^!ug&_!ug[!#=\'h!up%T!tz&`!u}5!tV:11GS2a!tV&b!tVd!#?4'f!t_%^!t_&cO4Q!tdO2gS2d!td&e!tdm!#@r'd!tm%a!tm&fO4Q!trT4GS2g!tr&h!trv!#Bf'b!t{%d!t{&iO4Q!u$Y5gS2j!u$&k!u$}f0Q2g!t{&lO4Q!u$Z1Q1RQ1WO1S2mQ11!v}{2j!ty&nQ2lO4S2o!u#$S2p!u&$S2q!u,$S2r!u0$S2s!u3$S2t!u6$S2u!#9n%v!sz$NQ11Q2\!#Hc%!#742Q23!uI&w!uI6!si/1!#4\&2[!#E5'_O1S2x!t#:6!t#&y!t#K1!#5]&2Z!#E0'!t0$zO4Q!t59@Q29!t5&{!v]$!wY:2u!#E'B2Z!u$$!t>$|O4Q!tC8!xv'2<!tC&}!xv?2u!tl$!sy$~O4S30!tO?1!#8J&2Y!ut%!tT<!w$+@!tT%31!tT6!t;J1!#9_&2X!#Dt'_O1S32!tQF@Q2C!tQ&3!wD?1!{w'2!#>y%~!#;MR2X!ud$!th$4O4Q!tm6S35!wq5@Q2G!tp&6!tpH1!}i'2s!#Dj'!tD$7!u-'!t571Q2J!t5&8Q1!~xO2s!tp$!t1$9O4Q!t6+S3:!vAQ1!#>h&2W!u0$!vF;O!y`7N!u4&;!u46!tW\1!#@A'V!#D`'!u_$<!tmSQ!tm&=!tmw!#D[%!th$>O4Q!tmR@Q2T!tm&?!yyQ1!#8d&2r!wx%!xo0!uLb!vS$!uJ$@Q3>O4S3A!uP$S3B!uS$S3C!uV$S3D!uY$S3E!u\$S3F!|]&GO!|]7^!ub&H!ubZ1!#;H&2q!#DQ'!tu$I!ux5!tQ:a!tQ&J!tQc1!#<s&2p!#DL'!tZ$KO4Q!t_Nd!t_&L!t_l1!#>T&2o!#DG'!th$MO4Q!tmSg!tm&N!tmu1!#@C'n!#DB'!tv$OO4Q!t{Xj!t{&P!t{}!#D=%!tv$QO4Q!t{Z!#D=$VO1S3!#Q{61!#D=m!ty$SQ3QO4S3T!u#$S3U!u&$S3V!u,$S3W!u0$S3X!u3$S3Y!u6$S3Z!#9F%[!sz$NQ11Q3F!#D=>!uI$\!uI6!si/1!#4C&3E!#D='^O1S3]!#D=<!t#$^!t#K1!#5D&3D!#D='!t0$_O4Q!t59!#D=$!t5$`!v]$!wY:3Z!#D=B3D!u$$!t>$aO4Q!tC8!#D=-!tC$b!xv?3Z!tl$!sy$cO4S3d!tO?1!#81&3C!#8k$!tT<!#D=-!tT$e!w$7!t;I1!#9F&3B!#D='!u#$f!tQF!#D=$!tQ$g!wD?1!{w'3!#Fh$3c!#;4R3B!ud$!th$hO4Q!tm6S3i!#3f7G!tp&j!tpH1!}i'3X!#D='!tD$k!u-'!t57!#D=$!t5$lQ1!~xO3X!tp$!t1$mO4Q!t6+S3n!vAQ1!#>O&3A!w'%!vF:!y`8N!u4&o!u46!tW\1!#@$&3@!#D='!u_$p!tmSQ!tm&q!tmw!#D=%!th$rO4Q!tmR!#D=$!tm$s!yyQ1!#8d&3!#I7%!xo0!uLb!vS$!uJ$tQ3rO4S3u!uP$S3v!uS$S3w!uV$S3x!uY$S3y!u\$S3z!|]&{!|]8^!ub&|!ubZ1!#;H&3V!#D='!tu$}!ux5!tQ:a!tQ&~!tQc1!#<s&3U!#D='^O1S4!wT$!t_Md!t_%41!t_l1!#>T&3T!#D='!th$2O4Q!tmSg!tm&3!tmu1!#@C&3S!#D='!tv$4O4Q!t{Xj!t{&5!t{}!#D=%!tv$6O4Q!t{Z1Q1Rf2O!#Z&61!#D9m!tu$7Q46O4S48!t{$S49!t~$S4:!u%$S4;!u+$S4<!u/$S4=!u2$S4>!#9B$4!#yX,3z!#D9<!uE:4!#z?63y!#D5%!$$b&!sw66!swO1!#Bi'!#z~%3!$&+&!t1<@Q29!t1%!yB=4>!#D%CxQ26!$'7&!tC?!#D,+!xfC4>Q29!sg%S4@!tK?1!#C}'w!ul%!tXH!#D1+!w$;!tCI1!#B?'!#yq%<!tL'!tUN@Q2C!wLC1!{o'4=!t7%!v<&!ttSQ2@!tg'!tyES4AO!#3j6G!t|L1!}m'4<!#D=%!t:'!u6'!t171Q2J!~xU4<Q2G!t,'!t63S4B!vIQ1!#D='!#j$$!vVOO!z$7N!z$;!tg[1!#DM'!$#F&!t^'!tycQ!ty{f0Q2N!tY'!t}i@Q2T!zMU1!#9<&4;!vZ%!yO<!uhbQ2Qf3O1!umbS4CO!}?7^!up^1!#<-&4:!#Dw%!tL'!v&=!tU:a!tUg1!#=]&49!#D{%!tL'!tg]d!tgp1!#?F&48!#E'%!tU'!tyfg!tyy1!#AA&47!#E7%!t^'!u3oj!u3~!#EG&!tY'!u7pg017G!w6x1[!v2%cf2!tG$1e!s/'g!s/'i!s/'k!s/'m!s/'o!s/'q!s/'!#44`1s!t\%u!su'w!s/'y!s/'{!s/'}!s/&20!s/'1!s/%O4O2Q45g017a!$QN%O6Q43g019S!s7-1g01;E!s7,3~g01=7!s7-|g01>i!s7-sg01@Y!s7-qg01BI!s7-og01D9!s7-lg01E!sj/jg01GZ!s7-gg01IH!s7-eg01K2!s7-bg01L`!s7-`g01NN!s7-^g01P!tE/\g01Qf!s7-Rg01SV!s7-Pg01UCQ!$T`%O6Q3Ng01W1!s8/Lg01X_!s8/Jg01ZM!s8/Hg01\;!s8/?g01]g!s8/=g01_S!s8/;g01a?!s8/8g01bk!s8/6g01dX!s8/3g01fB!s8/1g01gh!s8-2}g01iR!s8/{g01k<!s8/yg01lc!s8/wg01nL!s8/mg0208!s8/kg021aQ!$X&%O6Q2hg023N!s8/eg025;!s8/bg026h!s8/_g028U!s8/Ug02:@!s8/Rg02;k!s8/Og02=V!s8/Kg02?A!s8/Hg02@m!s8/Dg02B!s\0Ag02D!tp0=g02Ed!s8/:g02GM!s8/7g02I3!s8/4g02J[!s8-1Yg02LF!sJ/jQ1\Q1XQ1<O2S4DO1g02Mn!s8'O6Q2gQ!s=&O]!s=/d!s='QL!s=/a!s='S;!s=/^!s='Tj!s=/T!s='VW!s=/Q!s='XD!s=/N!s='Z1!s=/J!s='[^!s=/G!s=']!to0C!s='_7!s=/@!s='`!sk0<!s='bI!s=/9!s='d4!s=/6!s='e\!s=/3!s='gF!s=-1R!s='i3!s=/!#;?$QQ1=O1Q1Qf2O1O3eQ15g02j]!$dH&O6i231lpB0123i241v!s1$4i251s!s1$5o").
Qed.

Lemma nbw_sbs : forall cs s, nbw (SM.sbs_run s cs) = nbw s.
Proof.
  induction cs as [|[v l] cs IH]; intros s; [reflexivity|]. cbn [SM.sbs_run]. rewrite IH. apply nbw_send_bits.
Qed.

Lemma nbw_send_loop : forall f s t mc n p q c mx mn, 1 <= mn <= 4 ->
  nbw (DT.send_tree_loop f s t mc n p q c mx mn) = nbw s.
Proof.
  induction f as [|f IH]; intros s t mc n p q c mx mn Hmn; [reflexivity|].
  rewrite SM.send_loop_S by lia. destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? DS.Len s t (n + 1))); [apply IH; exact Hmn|].
  destruct (DT.tree_counts q (DS.Len s t (n + 1))) as [mx' mn'] eqn:E.
  destruct (SCM.tree_counts_range _ _ _ _ E) as [_ Hmn'].
  rewrite IH by lia. apply nbw_sbs.
Qed.

Lemma nbw_send_tree : forall s t mc, nbw (DT.send_tree s t mc) = nbw s.
Proof.
  intros s t mc. unfold DT.send_tree. cbv zeta. destruct (DS.Len s t 0 =? 0); apply nbw_send_loop; lia.
Qed.

(** Destruct both states down to their fields and identify the viewed ones. *)
Local Ltac nbw_subst :=
  intros s s'; destruct s, s'; intros E; unfold nbw in E; cbn in E; injection E; intros; subst.

Lemma trel_nbw : forall s s', nbw s' = nbw s -> forall ts, trel s ts -> trel s' ts.
Proof. nbw_subst. assumption. Qed.

Lemma tree_lens_nbw : forall s s', nbw s' = nbw s -> TM.tree_lens s -> TM.tree_lens s'.
Proof. nbw_subst. assumption. Qed.

Lemma Len_nbw : forall s s', nbw s' = nbw s -> forall t i, DS.Len s' t i = DS.Len s t i.
Proof.
  intros s s' E t i. destruct s, s'. unfold nbw in E. cbn in E. injection E. intros. subst.
  destruct t; reflexivity.
Qed.

Lemma scan_ok_nbw : forall s s', nbw s' = nbw s -> forall t mc, scan_ok s t mc -> scan_ok s' t mc.
Proof.
  intros s s' E t mc (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [exact C|].
  intros i Hi. rewrite (Len_nbw s s' E). apply D. exact Hi.
Qed.

Lemma bl_lens_ok_nbw : forall s s', nbw s' = nbw s -> bl_lens_ok s -> bl_lens_ok s'.
Proof. intros s s' E H i Hi. rewrite (Len_nbw s s' E). apply H. exact Hi. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The header calls on RT's side                                         *)
(* ------------------------------------------------------------------------- *)

Fixpoint rt_bl_calls (bl : RT.Tree) (r : Z) (n : nat) : list (Z * Z) :=
  match n with
  | O => []
  | S n' => (RT.t_len bl (RT.bl_order r), 3) :: rt_bl_calls bl (r + 1) n'
  end.

Lemma sat_ranks_eq : forall n fuel r bc bl b, n = Z.to_nat (bc - r) -> (n < fuel)%nat ->
  RT.sat_ranks fuel r bc bl b = rt_sbs b (rt_bl_calls bl r n).
Proof.
  induction n as [|n IH]; intros fuel r bc bl b Hn Hf; (destruct fuel as [|fuel]; [lia|]); cbn [RT.sat_ranks].
  - replace (bc <=? r) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  - replace (bc <=? r) with false by (symmetry; apply Z.leb_gt; lia).
    cbn [rt_bl_calls rt_sbs]. apply IH; lia.
Qed.

Lemma bl_order_range : forall r, 0 <= r < 19 -> 0 <= RT.bl_order r < 19.
Proof.
  intros r Hr. unfold RT.bl_order, Base.zlist.
  assert (Hall : Forall (fun x => 0 <= x < 19) RT.bl_order_l)
    by (unfold RT.bl_order_l; repeat (constructor; [lia|]); constructor).
  rewrite Forall_forall in Hall. apply Hall. apply nth_In. unfold RT.bl_order_l. cbn [length]. lia.
Qed.

Lemma bl_calls_eq : forall s B n r,
  (forall c, 0 <= c < 19 -> DS.Len s DS.TB c = RT.t_len B c) ->
  0 <= r -> r + Z.of_nat n <= 19 ->
  FBM.bl_calls s r n = rt_bl_calls B r n.
Proof.
  intros s B n. induction n as [|n IH]; intros r Hl Hr Hn; [reflexivity|].
  cbn [FBM.bl_calls rt_bl_calls].
  assert (Ho : arr_get DS.bl_order_a r = RT.bl_order r).
  { unfold DS.bl_order_a, RT.bl_order. rewrite BrTally.arr_of_list_zlist by lia. reflexivity. }
  rewrite Ho, Hl by (apply bl_order_range; lia). rewrite (IH (r + 1) Hl) by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem br_send_all_trees' : forall s b ts lc dc bc,
  bw_rel s b -> trel s ts -> TM.tree_lens s -> DS.ds_pending_out s = 0 ->
  lc = DS.ds_l_max_code s + 1 -> dc = DS.ds_d_max_code s + 1 -> 0 <= bc <= 19 -> lc <= DS.L_CODES ->
  scan_ok s DS.TL (lc - 1) -> scan_ok s DS.TD (dc - 1) -> bl_lens_ok s ->
  SM.sbs_ok (arr_len (DS.ds_pending_buf s)) s (FBM.sat_calls s lc dc bc) ->
  ST4.send_tree_safe (arr_len (DS.ds_pending_buf s)) (SM.sbs_run s (FBM.sat_calls s lc dc bc)) DS.TL (lc - 1) ->
  ST4.send_tree_safe (arr_len (DS.ds_pending_buf s))
    (DT.send_tree (SM.sbs_run s (FBM.sat_calls s lc dc bc)) DS.TL (lc - 1)) DS.TD (dc - 1) ->
  bw_rel (DT.send_all_trees s lc dc bc) (RT.send_all_trees lc dc bc (RT.set_bw b ts))
  /\ DS.ds_pending_out (DT.send_all_trees s lc dc bc) = 0
  /\ arr_len (DS.ds_pending_buf (DT.send_all_trees s lc dc bc)) = arr_len (DS.ds_pending_buf s).
Proof.
  intros s b ts lc dc bc Hb H Hl Hpo Hlc Hdc Hbc HlcL HsL HsD Hbll Hsb HstL HstD.
  pose proof H as (_ & _ & _ & _ & _ & T6 & _).
  assert (HlB : forall c, 0 <= c < 19 -> DS.Len s DS.TB c = RT.t_len (RT.ts_trees ts RT.TK_BL) c).
  { intros c Hc. unfold DS.Len, RT.t_len. cbn [DS.tree_dl]. apply T6. unfold DS.BL_CODES. lia. }
  set (cs := FBM.sat_calls s lc dc bc) in *.
  assert (Ecs : cs = [(lc - 257, 5); (dc - 1, 5); (bc - 4, 4)] ++ rt_bl_calls (RT.ts_trees ts RT.TK_BL) 0 (Z.to_nat bc)).
  { subst cs. unfold FBM.sat_calls. rewrite (bl_calls_eq s (RT.ts_trees ts RT.TK_BL)) by (try assumption; lia).
    reflexivity. }
  rewrite FBM.send_all_trees_eq by lia. fold cs.
  destruct (br_sbs_run cs s b Hb Hpo Hsb) as (R1 & R2 & R3).
  set (s1 := SM.sbs_run s cs) in *.
  assert (E1 : nbw s1 = nbw s) by apply nbw_sbs.
  destruct (br_send_tree' s1 (rt_sbs b cs) ts DS.TL (lc - 1) R1 (trel_nbw s s1 E1 ts H)
              (tree_lens_nbw s s1 E1 Hl) (scan_ok_nbw s s1 E1 _ _ HsL) ltac:(unfold DS.L_CODES in *; lia)
              (bl_lens_ok_nbw s s1 E1 Hbll) R2 ltac:(rewrite R3; exact HstL)) as (Q1 & Q2 & Q3).
  set (s2 := DT.send_tree s1 DS.TL (lc - 1)) in *.
  assert (E2 : nbw s2 = nbw s) by (subst s2; rewrite nbw_send_tree; exact E1).
  assert (HsD' : scan_ok s DS.TD (dc - 1)) by exact HsD.
  destruct (br_send_tree' s2 _ ts DS.TD (dc - 1) Q1 (trel_nbw s s2 E2 ts H)
              (tree_lens_nbw s s2 E2 Hl) (scan_ok_nbw s s2 E2 _ _ HsD)
              ltac:(destruct HsD' as (_ & _ & HD & _); cbn [TM.tsize] in HD; unfold DS.L_CODES; lia)
              (bl_lens_ok_nbw s s2 E2 Hbll) Q2 ltac:(rewrite Q3, R3; exact HstD)) as (P1 & P2 & P3).
  split; [|split; [exact P2 | rewrite P3, Q3, R3; reflexivity]].
  assert (ERT : RT.send_all_trees lc dc bc (RT.set_bw b ts)
                = RT.send_tree (RT.ts_trees ts RT.TK_D) (dc - 1) (RT.ts_trees ts RT.TK_BL)
                    (RT.send_tree (RT.ts_trees ts RT.TK_L) (lc - 1) (RT.ts_trees ts RT.TK_BL) (rt_sbs b cs))).
  { rewrite Ecs, rt_sbs_app. unfold RT.send_all_trees. cbv zeta.
    rewrite (sat_ranks_eq (Z.to_nat bc) _ 0 bc) by (unfold RT.BL_CODES; lia). reflexivity. }
  rewrite ERT. exact P1.
Qed.

Print Assumptions br_send_all_trees'.
