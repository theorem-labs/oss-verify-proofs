(** * Bridge.DEmit.BrFlushBlock — pair D23 of PAIRS.md: [FLUSH_BLOCK_ONLY] / [FLUSH_BLOCK], S5 vs RT.

    Both macros are [_tr_flush_block] (pair D22, [BrTrFlush]), then
    [block_start := strstart], then [flush_pending] ([BrDFlush]).  S5's
    flush-entry record comes from [BrFbKit.fb_entry_of], so S5's closed
    [FB_CALL] applies; its [fb_post] supplies every S5 fact about the
    block's result that the rest of the proof uses (empty symbol buffer,
    reset frequencies, queue bounds, byte ranges).  What this file adds:

    - [dst_block_start]: the [block_start] store on both sides;
    - [em_after_flush]: when the flush leaves output room, [em_inv] holds
      again (the queue has drained and the next block starts empty). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees DeflateLz DeflateBlk DeflateOverlay TreeModel
  RefDeflSafeFB RefDeflSafeE5 OverlayCoreL RefDeflSafeFBT RefDeflSafeZ.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush BrTrFlush BrFbKit.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BrFlushBlock () := KReplay.lz_vm "##hvI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit6Bridge8IRelDefl2DS=deflate_state00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C!u/v9ds_bi_buf!tf>t!sB<3pow!u'@2!sD=8positive!sKI3!tS=eqbC9!v:b1Z<D!x2%State;!v6%valid!x;29Datatypes4bool00I!tJr!yc3!uRs<set!uS+!t's:!t'&buf!wZtset_pending!t&s?!t&-!u2j6ZIface7arr_setI!|5?!xRt>ds!uEr!xT1!t,,!vHm5wrap8!~E<4lan!zmt!#5V+!#42F1!#42<add!sC<6shiftr!vHm6wrap16!t\=leb!sC=subC!#:>68eq_ind_!twn3arr!tW<>pow_pos_nonneg!#;z74True!#;{=:pow!sf&K!#7M;list01I4!sj&9micromega:ZM!s1';!t#%!ud$!#=V3!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKin!#:[=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!#@o=N02!wF<8B!ul&C!z7@CZ!sT$Checker_soundK!{q72eq01K!#?r@1I!s`;0!tTA=!tT0C!{#<4fi!#7'e!#E_&S5FieldsE!#7+'__!#>~m!t53G!t55!#A:h!t73K!#<l0!t<%!#;vj!uL7!t;'!t70!#8O;div!yx83and!#;&=7div_pos!#5S?2!#37E8!}'E2!{O<6option02!tv<Bdiv_lt_upper_boun!#=1<3mul!t\E5!sf<?!#=q$_!v9%w2!xLtJ!zr2!#C[n!t:3F!t:9C;!t6i5DEmit8BrDFlush2DT8bi_flush!#R9j!t1%<Br!t0$Block<!t2'_bi!#AK=lt!#PRs<cs_avail_out!t's7ds_strm!#E'q32!tws8set!txk!#Nq<!w$v!#MY-!t,wcset!y6}!t,%tota!z=ycs_emit!z=m9arr_slice!{9r64!~7w!vxm!#8@J!t:wC!t:2!}^h!#AD>!uH~!uH%D!t;3!#4%i5Trees!#:Os!#eb,L=!#:E$!u4&".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module FB := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.RefDeflSafeFB.
Module FBT := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.RefDeflSafeFBT.

Ltac em_names H :=
  destruct H as [Elev Estr Edt Elbs Elbs2 Epbl Esymend Epend Epout Ebiv Ebib Epbb Etout Eaout Eroom
                 Esn Ensym Esyms Ehist Eopt Estat Etl Efc Edl Edep Eblc].

(* ------------------------------------------------------------------------- *)
(* 1.  [block_start := strstart] on both sides                               *)
(* ------------------------------------------------------------------------- *)

Lemma dst_block_start : forall s t pre_out pre_in v,
  dst_rel s t pre_out pre_in ->
  dst_rel (DS.set_block_start s v) (RD.setD_ls (RD.setL_blockstart v (RD.d_ls t)) t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in v (Hg & Hl & Hb & Hs & Ht & Hm).
  unfold dst_rel. split; [exact Hg|]. split; [|split; [exact Hb|split; [exact Hs|split; [exact Ht | exact Hm]]]].
  unfold lz_rel in *. cbv zeta in *.
  destruct Hl as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17 & L18).
  repeat split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The macros as compositions                                            *)
(* ------------------------------------------------------------------------- *)

Lemma s5_fbo_eq : forall s last,
  DL.flush_block_only s last
  = DL.flush_pending (DS.set_block_start (DT.tr_flush_block s (DO.fb_buf s) (DO.fb_len s) last)
                                         (DS.ds_strstart (DT.tr_flush_block s (DO.fb_buf s) (DO.fb_len s) last))).
Proof. reflexivity. Qed.

Lemma rt_fbo_eq : forall t last,
  RD.flush_block_only last t
  = RD.flush_pending (RD.setD_ls (RD.setL_blockstart (RD.ls_strstart (RD.d_ls t)) (RD.d_ls t)) (rt_fb_state t last)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The invariant after a flush that leaves output room                   *)
(* ------------------------------------------------------------------------- *)

Lemma bi_flush_bib : forall s, 0 <= DS.ds_bi_buf s < 2 ^ 16 -> 0 <= DS.ds_bi_buf (DT.bi_flush s) < 2 ^ 16.
Proof.
  ltac2:(KReplay.run1z (kr_t_BrFlushBlock ()) [] "##aap%1p%2p'2g0000g001TS1!s-$oS11g002KS12g002iS13f0O1O2g004GS14Q!s7%g004cS15g005@S16g005^S17g006CS18O1O1S19Q16Q17!s%-!s?$O1S1:O1S1;O1S1<O2S1=O2!t2$6hg007ES1>f1O1Q!sC%?g008aS1@Q1@Q10Q11Q12Q13Q1@g009AS1Af0g00:aS1Bg00<>S1Cg00=YS1Dg00?5S1EQ1DQ1Ef3g00@US1Fg00AgS1Gg00BES1Hf3!uL$CdS1I!s2&E?S1Jg00FOS1Kg00FmS1Lf3O1Q!ug$HGS1MQ!s%6!u[&!s$,S1NO2O1O4O2S1Og00HlS1PQ1IQ1O!st$!sZ%2S1QO2S1RQ1FQ1GQ1HQ1RO1S1S!sQ$RO1Q!t^$IIS1Tg00IiS1UQ!ta%!sm&!vu$VO2O1S1W!t>%XQ!t9&X!t9/O2Q1!s',@Q1Ag00K:S1YQ1VQ1>!sz$2Q1BQ1C!vY'!te+!uz%!vE$Q1J!tP+O4S1ZO2S1[!tA'[!uT1\O2S1]Q1TQ1LQ1]O1S1^Q!t}$2S1_g00KWS1`Q1>Q1_O1!s@+af3n010!s#$20100!s40!v~$bO2Q14Q1bQ!ya%!x~$L4S1c!u$$!t\%Ef2!u9,2!u9%2!u9&KQ1L!s3%!wq-d!u51e!sa$!z>/!v<,Q!w|,Sf0Q!wC'f!tJ'f!wC;O1S1g!u4&g!u4&i201zpB0120Q1cg00LRS1h!x~$dO1S1iQ1h!tWDf0Q1Q!tW+j!tW'j!tW?k!tW&k!tW+11a!tW$1Q!vi&L!t8-DQ1dQ1eO2S1l!ut'iQ1e!vp$TQ!z[%2!z[%!zS&m!t]%n!t]'n!t]1S1o!t[$S1pO1S1q!w8/f0O2S1rQ14f0!tn$S1sO2!vE%S1t!to'2Q1tg00M`S1uQ19!#3J%v!uN$2Q19O2S1w!vY'<!ug&2!sw&xpB1000!s+%S1y!sN'!s\$zg00NHS1{g00NdS1|!t,%f1O3pB0000i222H!vN%2S1}Q1zQ1{!si'=O2!t'+!sF$~!x1/f4!|~%4!s2&!sV$!sG-!wl$xO2S20f3!s\,6!zX$21!s_&7!s_&S22g00OHS23g00OhS24O1g00PTS25Q!s3&Q4S26Q1G!s3%RS27!s3'R0S28g00RTS29!s;'S?S2:g00S^S2;Q2;g00T>S2<g00T^S2=Q!sQ&Q2:Q!sG$Q!sB$UBS2>Q1Gg00UmS2?!wj%O2S2@g00VPS2AQ2@O4g00W7S2BO7Q!sr9Q!sm$Q!s]$WWS2Cg00X>S2D!s<$!s~%9O2S2Eg00XaS2FQ1;O1O3S2GO4Q2BO7O7g00Y?!t+,<O2S2Hg00Yaf0f2g00ZS!#9L$ZmS2IO2g00[M!s8%[gf0f2O2Q2IO3dg00\S!uB%f1O3O4S2Ji234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q20f0i267__arith!s<$6i272H0!yZ$7i281H!s1$8f1f0O2n20!#5Q&12!s/&i296__sat0!sg$9i2:!s6%1!s6$:Q1qg00]2S2KQ!|l&O6!}~$BQ1p!~Y&g00^YS2L!s8+6Q1HQ1lO1S2Mg00`B!~I'O6!}n$!s@$Ng00ao!s@/!#4B:!~}'2MQ2NQ!~d&2O!~d&2O!#4C=2P!{~%2P!#4C%eQ!#:C'2!|C%!#>W5Q1Af0!#:]/4!#8J+!|n$I!s,%JQ1L!}3$!#8B$2Q!tb'Q!#4H12R!#:W%2R!#::+2SQ!#:O$2S!s;+f4!#:L0O1S2T!u:&T!#:>'!#6N,[O1S2U!#9S8!tD$f0!t%$S2!s'$W!tA'W!tA+O1S2X!t1&X!t1&!#96'!#7],]Q1TQ2U!st&YO2S2ZO1S2[Q!#6>'2Y!s2,!#@|&!tg-2V!t5&V!t56g00cX!s\+5Q19!t8&\O2S2]!#7?$d5!sq']!sq&]!sq$g00dP!sc'2\Q1vQ1yQ1}Q!#6#15!#5I$^!#5I%5!#5I'_!sJ'L!#5m$f4!s[,7!s[%`!s[&8!s[+a!uj$3Q24O1Q!#5r+e1Q1Gf!sZ$bQ!#5o+eOS2c!#4K8!#4b@Q2Ag00f3!vj$8O2S2d!#4B%S2eg00fVS2fQ2;O1Q2eO8Q2HQ2J!#3N$!#3B$!#39$i2;4__x1!w;$;!ss$r!#;c%!tz$g!#9X,;f0Q1Lf:O1f!wm$2126!#3]$!#3XB!#3N$!#3D&u!x5,hQ!#<$+!s7$i!#<'%!xO%j!#<'/2k!#;F&!#;n$V!#;n+!#;h%2l!#;h/2\!#;h12m!xs32`Q22Q2jf6!xI,9!xI%n!xI&:!xI+o!xF3Q!#;5%!x?'!w{ECQ!#9U%EQ2FQ1:!#9E$p!x%&!wl;Q2jf0!w7[i2<!#7e$!wy%<i2=!s6%!t1%=S2qO4g00g8!|:/=Q2qQ2hQ2kQ2lQ!vW;14Q1Lf8!{1$gd!s_%O2S2rO2f6Q2nQ2o!{u6Q!{i,Q!{dXd!vg$!#<s&S2sQ!{R+!s^Dg00hA!s4$pQ2GO3!#=`&!|1<!|%-sQ14f1Q2r!yn0!{~&<O1f1!{~]!wc%!wY%O5O4!#8j$!#5O$VO2g00hd!s7,!wU4^Q2_Q2if4!w`$a!zheA!#A9&VO2!z]Di!z]]O3O6Q2Ug00iMf3Q1ZO2O6Q2[Q2KQ1]Q2Y!#?D,2Z!#:H&Z!v5&S2tO2O1Q2LQ2ZQ!s3$6Q1^g00k9Q1[Q1\!#?,4aO1S2u!#8y%u!#>B+!vp710Q!#G2'6!~g&O2!w++!{BY!zm-!sH:e!sH,8!sH<sO7O8!zvJ2g!#Ld+2!uq$f2!#<^'!#6b+!{6,3f:O1f1f2O3!xH[!#<S/3!#KT,3!vg+ei2>1bn0112>01!#T+$!sc$>!s:7!#Bp4Q1?!#DE0DQ1Ef1!#Bw+1!#Bw$1O!#TC,!s3$!#TC+2v!#C#&vO!#C#1w!#Y-+2w!sp$!s-&!#QD,1!#QD,!sv%x!sv'xO!#Xn?!#EL+1O!#Xi2!u9=!t@&!t9%y!t9'y!u13z!#E2&zO!#E2+{!|M'{!s;+f1!#XXA2|!|8&|!|8,!wM,g00la!t`%S2}!sP&}!sP'!yD%i2?1s!s1$?o").
Qed.

Lemma flush_pending_bib : forall s, 0 <= DS.ds_bi_buf s < 2 ^ 16 ->
  0 <= DS.ds_bi_buf (DL.flush_pending s) < 2 ^ 16.
Proof.
  ltac2:(KReplay.run1z (kr_t_BrFlushBlock ()) [] "##NCp%1p%2p'2g0000g001TS1!s-$oS11g002KS12g002iS13f0O1O2g004GS14Q!s7%g004cg005@S15g005^S16g006CS17O1O1Q15Q16!s%-!s<$!s$&2S18O2O2S19g00nDf1f0O2Q10Q11Q12Q13g00laS1:f!sW$S1;O2Q14Q1;Q!s`%g009AS1<Q!sh$6hS1=g008aS1>g00AgS1?g00olS1@g010IS1Ag011fS1B!sy'Cg013>S1Dg00CdS1E!s?'FO2Q1CQ1Fn010!s#$20000Q12O2Q1>!s%$!tx,!s5$<f0f!s0&Q1=Q1Eg00=YS1Gg014OS1Hg015hS1If3g00HlS1Jg017HS1Kf3O1!s`$?Q1@Q1AQ1Bf3!tW%LQ1DQ1E!s5'MO2S1NQ1LQ1M!ti1S1O!v3%18gS1Pg01:FS1Qg01;eS1R!sy&g01==S1SQ!v:$BES1T!tK%!tR&OO4O2S1Ug01>QS1VQ!ts$?bS1WQ1U!sH%2!x+%Xg00KWS1Y!u#$X!sB'!xA$ZQ1YQ1EQ1Z!s=+S1[O1!v^&IQ1[!s1&[!u<-101!uJ0!uh$\!xd&\!xd&f0f1!v~%Q1GQ1HQ1If2Q1JQ1Kf2!ve52!vV%]!ve&!s5&^O2Q1]Q1^!vb3_O!td$PQ1QQ!vS%!sz$S!sz$T!s3%!t6&_!vI%`Q!vD$Q1WQ1`!s>%!v?&aQ!v:&a!s='!u}$b!v:'b!s=,1!yoB!vQ$!ud'4!ud&4!ud54!uU%c!ud&!s5&dO2Q1cQ1d!ud3e!ud44!ud/!s3$!t6&e!ud%f!ud-f!s>%!ud&g!ud'g!s='!ud$h!ud'h!s=+S1i!ue&i!xk1O1S1j!x]&j!x]+Q1N!v77!v/-5!v/&5!v/'f0!v-&5!uw%k!v-&!s5&l!u~3m!u~45!u~/!s3$!t,&m!u~%n!u~-n!s>%!u~&o!u~'o!s='!ui$p!u~'p!s=+S1q!u~$O1S1r!um&r!um+g00L4S1s!tR$E!xf4cO2S1tO2S1uO1S1v!sM$!v>Gk!ubMk!ub%w!ub-w!si'!ub$x!ub'x!t$+O2Q1Yf0!s4&S1y!uY+z!uY&z!uY&i201zpB0120Q!u]$g00FmS1{!u/'u!zXIc!tt%|!tt-|!v@&!tt%}!tt'}!s='2S1~O2S20!s@$v!s;'21O1!vf/!#:/$4f0!u$&!t{%S22Q!w]'!tP%!w@/{Q1yO1S23!ud%23!sb0!s_'{Q20O1S24Q!ss,{Q!x9$25!s:/!t/$22f3Q25g01A?S26f4Q1tO2O6Q24g01BkS27!vL$~O2O6S28!sr$GQ!uU&E!yG,29O2O1g00k9S2:Q20Q!s8$6Q1vg01DPS2;!t',1{Q1IQ2!#4I$O1Q26!s3+6Q1E!u8&<g01F=S2=!tP,Q!zs<dO2S2>O2S2?O1S2@!zsLl!zsMl!x}$2A!x},2A!si'1O2S2B!x}&2B!t$+!zs+!s4$S2C!zs'2D!x5&D!x5:!t}%2?!ziId!tj%E!tj-E!v6&!tj%F!tj'F!s='2S2GO2S2HQ1YQ2@!s;+I!y-$!zG@2CO1S2J!u8&J!zG;HO1S2K!zG0!we%L!zG:LQ!zB$2>!zB%KQ27Q2?Q2G!z=%M!z='H!z=/!xi$N!y_%:Q2HQ!s3$6Q2@Q!z3$!st&!z3&I!z3/I!z3/!t|$OQ2=!tA,i211bn0112101!#9@$pB2121!#909qO1S2P!v5&P!#9^,!ua$!}J%!|S22<!|O&Q!u8+0Q!s3$!{T'!v`%!us22O!uo&R!uo/RO2O6!t~7!s:B0!s:'i221Q!x6$2i232s1!s2$3Q1:f2O!#Gm3!#Ei,!#>k/g01GcS2S!#AJ%2TO1S2U!#;p$Q!s='O1S2VO2Q2UQ2V!#;}12W!#=]$!sR%!#Fx-!}|+!sB+JQ1K!s{+S2XQ2W!~112T!|A+!sN+Q!sN%!|B$Y!|B-YO1!sf%!|B$Z!|B'Z!s='!|/$[!#<_%2[!s=+S2\O!#EY+2\!u5&\!#EYA2]!yB&]!yB&e!#Kl01I5!uN'^!sP&^!sP'!ww$2i241H!wk$4i251s!s1$5o").
Qed.

(** The fields [em_core] reads that a [block_start] store and a
    [flush_pending] leave alone. *)
Lemma fp_bs_frame : forall x v,
  let y := DL.flush_pending (DS.set_block_start x v) in
  DS.ds_level y = DS.ds_level x /\ DS.ds_strategy y = DS.ds_strategy x
  /\ DS.ds_lit_bufsize y = DS.ds_lit_bufsize x /\ DS.ds_sym_end y = DS.ds_sym_end x
  /\ DS.ds_sym_next y = DS.ds_sym_next x /\ DS.ds_opt_len y = DS.ds_opt_len x
  /\ DS.ds_static_len y = DS.ds_static_len x
  /\ DS.ds_dyn_ltree_fc y = DS.ds_dyn_ltree_fc x /\ DS.ds_dyn_ltree_dl y = DS.ds_dyn_ltree_dl x
  /\ DS.ds_dyn_dtree_fc y = DS.ds_dyn_dtree_fc x /\ DS.ds_dyn_dtree_dl y = DS.ds_dyn_dtree_dl x
  /\ DS.ds_bl_tree_fc y = DS.ds_bl_tree_fc x /\ DS.ds_bl_tree_dl y = DS.ds_bl_tree_dl x
  /\ DS.ds_bl_count y = DS.ds_bl_count x /\ DS.ds_heap y = DS.ds_heap x /\ DS.ds_depth y = DS.ds_depth x.
Proof.
  intros x v. cbv zeta. rewrite flush_pending_shape. bw6_fields. autorewrite with s5f_block_start.
  repeat split; reflexivity.
Qed.

Lemma em_after_flush : forall s s8 t9 v,
  em_core s ->
  FB.fb_post s 0 s8 \/ FB.fb_post s 1 s8 ->
  DS.ds_level s8 = DS.ds_level s -> DS.ds_strategy s8 = DS.ds_strategy s ->
  DS.ds_lit_bufsize s8 = DS.ds_lit_bufsize s -> DS.ds_sym_end s8 = DS.ds_sym_end s ->
  (* the stream's output fields, through RT *)
  DS.cs_avail_out (DS.ds_strm (DL.flush_pending (DS.set_block_start s8 v))) = RD.zs_availout (RD.d_strm (RD.flush_pending t9)) ->
  DS.cs_total_out (DS.ds_strm (DL.flush_pending (DS.set_block_start s8 v))) = RD.zs_totalout (RD.d_strm (RD.flush_pending t9)) ->
  RD.zs_availout (RD.d_strm t9) = DS.cs_avail_out (DS.ds_strm s) ->
  RD.zs_totalout (RD.d_strm t9) = DS.cs_total_out (DS.ds_strm s) ->
  DS.cs_avail_out (DS.ds_strm (DL.flush_pending (DS.set_block_start s8 v))) <> 0 ->
  em_inv (DL.flush_pending (DS.set_block_start s8 v)).
Proof.
  intros s s8 t9 v H FP E1 E2 E3 E4 HA HT RA RT0 Hav.
  assert (FP' : exists last, FB.fb_post s last s8) by (destruct FP as [FP|FP]; eexists; exact FP).
  destruct FP' as [last FP0].
  destruct FP0 as [_ _ Fstrm Fsn _ Fopt Fstat Flt Fdt Fbt Ftl Ffc Fdl Fdep Fblc Fpend Fpout Fbiv _ Fbib Fpbl Fpbb].
  em_names H.
  set (x := DS.set_block_start s8 v) in *.
  set (y := DL.flush_pending x) in *.
  destruct (fp_bs_frame s8 v) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  fold x y in G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16.
  destruct Fstrm as (dt & Hst & Hdt).
  assert (Hx_strm : DS.ds_strm x = DS.cset_data_type (DS.ds_strm s) dt) by (subst x; autorewrite with s5f_block_start; exact Hst).
  assert (Hx_pb : arr_len (DS.ds_pending_buf x) = DS.ds_lit_bufsize s * 4) by (subst x; autorewrite with s5f_block_start; exact Fpbl).
  destruct (flush_pending_drained x) as (D1 & D2 & D3).
  { subst x; autorewrite with s5f_block_start. exact Fpout. }
  { subst x; autorewrite with s5f_block_start. lia. }
  { subst x; autorewrite with s5f_block_start. lia. }
  { subst x; autorewrite with s5f_block_start. exact Fbiv. }
  { exact Hav. }
  fold y in D1, D2, D3.
  destruct (rt_flush_pending_out t9) as (O1 & O2 & O3); [lia|].
  assert (Hy_dt : DS.cs_data_type (DS.ds_strm y) = dt).
  { subst y. destruct (flush_pending_strm_in x) as (_ & _ & _ & _ & _ & S6). rewrite S6, Hx_strm. reflexivity. }
  assert (Hy_pb : arr_len (DS.ds_pending_buf y) = DS.ds_lit_bufsize s * 4) by (subst y; rewrite flush_pending_pb_len; exact Hx_pb).
  destruct (FBT.BQ_fresh y) as ((BQ1 & BQ2 & BQ3 & BQ4) & BN).
  { rewrite G5. exact Fsn. }
  { intros c Hc. rewrite G8. exact (Flt c Hc). }
  { intros d Hd. rewrite G10. exact (Fdt d Hd). }
  { intros b Hb. rewrite G12. exact (Fbt b Hb). }
  split; [|rewrite BN, G3, E3; lia].
  constructor.
  - rewrite G1, E1. exact Elev.
  - rewrite G2, E2. exact Estr.
  - rewrite Hy_dt. exact Hdt.
  - rewrite G3, E3. exact Elbs.
  - rewrite G3, E3. exact Elbs2.
  - rewrite Hy_pb, G3, E3. reflexivity.
  - rewrite G4, G3, E4, E3. exact Esymend.
  - exact D1.
  - exact D2.
  - exact D3.
  - subst y. apply flush_pending_bib. subst x. autorewrite with s5f_block_start. exact Fbib.
  - subst y. apply flush_pending_pbb. subst x. autorewrite with s5f_block_start. exact Fpbb.
  - rewrite HT. lia.
  - rewrite HA. lia.
  - rewrite HA, HT, Hy_pb. lia.
  - exact BQ1.
  - rewrite G3, E3. lia.
  - exact BQ3.
  - exact BQ4.
  - rewrite G6. exact Fopt.
  - rewrite G7. exact Fstat.
  - unfold TM.tree_lens in *. rewrite G8, G9, G10, G11, G12, G13, G14, G15, G16. exact Ftl.
  - intros [| |] i; cbn [DS.tree_fc]; [rewrite G8 | rewrite G10 | rewrite G12]; [apply (Ffc DS.TL) | apply (Ffc DS.TD) | apply (Ffc DS.TB)].
  - intros [| |] i; cbn [DS.tree_dl]; [rewrite G9 | rewrite G11 | rewrite G13]; [apply (Fdl DS.TL) | apply (Fdl DS.TD) | apply (Fdl DS.TB)].
  - rewrite G16. exact Fdep.
  - rewrite G14. exact Fblc.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The two pairs                                                         *)
(* ------------------------------------------------------------------------- *)

Theorem br_flush_block_only : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (DL.flush_block_only s last) (RD.flush_block_only last t) pre_out pre_in
  /\ (DS.cs_avail_out (DS.ds_strm (DL.flush_block_only s last)) <> 0 -> em_inv (DL.flush_block_only s last)).
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  pose proof (fb_entry_of s t pre_out pre_in last Hrel Hem Hlz Hlast) as FE.
  destruct (RefDeflSafeE5.FB_CALL_intro OverlayCoreL.overlay_core_proof s last FE) as [_ FP].
  pose proof (br_tr_flush_block s t pre_out pre_in last Hrel Hem Hlz Hlast) as R8.
  rewrite s5_fbo_eq, rt_fbo_eq.
  set (s8 := DT.tr_flush_block s (DO.fb_buf s) (DO.fb_len s) last) in *.
  set (t8 := rt_fb_state t last) in *.
  assert (Hss : DS.ds_strstart s8 = RD.ls_strstart (RD.d_ls t)).
  { destruct R8 as (_ & L8 & _). unfold lz_rel in L8. cbv zeta in L8.
    destruct L8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lss & _). exact Lss. }
  rewrite Hss.
  pose proof (dst_block_start s8 t8 pre_out pre_in (RD.ls_strstart (RD.d_ls t)) R8) as R9.
  change (RD.d_ls t8) with (RD.d_ls t) in R9.
  set (t9 := RD.setD_ls (RD.setL_blockstart (RD.ls_strstart (RD.d_ls t)) (RD.d_ls t)) t8) in *.
  set (s9 := DS.set_block_start s8 (RD.ls_strstart (RD.d_ls t))) in *.
  pose proof FP as FP'.
  destruct FP' as [_ _ Fstrm Fsn _ _ _ _ _ _ _ _ _ _ _ Fpend Fpout Fbiv _ _ Fpbl _].
  destruct Fstrm as (dt & Hst & _).
  pose proof Hem as Hem'. em_names Hem'.
  assert (Hsn9 : DS.ds_sym_next s9 = 0) by (subst s9; autorewrite with s5f_block_start; exact Fsn).
  assert (Hfr9 : flush_room s9).
  { right. subst s9. unfold room. autorewrite with s5f_block_start. split; [exact Fpout|]. lia. }
  assert (Hok9 : fp_ok s9).
  { unfold fp_ok. subst s9. autorewrite with s5f_block_start. rewrite Hst, Fpbl. cbn [DS.cs_avail_out DS.cs_total_out DS.cset_data_type].
    lia. }
  pose proof (dst_flush_pending s9 t9 pre_out pre_in R9 Hsn9 Hfr9 Hok9) as R10.
  split; [exact R10|].
  intros Hav.
  pose proof Hrel as (Hg & _ & _ & _ & _ & Hm).
  pose proof R8 as (Hg8 & _).
  unfold geom_rel in Hg, Hg8. cbv zeta in Hg, Hg8.
  destruct Hg as (Glev & Gstr & _ & _ & _ & _ & _ & _ & _ & Glbs & _ & Gse & _).
  destruct Hg8 as (Glev8 & Gstr8 & _ & _ & _ & _ & _ & _ & _ & Glbs8 & _ & Gse8 & _).
  unfold strm_rel in Hm. cbv zeta in Hm. destruct Hm as (_ & _ & _ & _ & _ & _ & _ & Mav & _ & Mtot & _).
  pose proof R10 as (_ & _ & _ & _ & _ & M10). unfold strm_rel in M10. cbv zeta in M10.
  destruct M10 as (_ & _ & _ & _ & _ & _ & _ & Mav10 & _ & Mtot10 & _).
  apply (em_after_flush s s8 t9 (RD.ls_strstart (RD.d_ls t)) Hem).
  - destruct (Z.eq_dec last 0) as [->|N]; [left; exact FP | right; replace last with 1 in FP by lia; exact FP].
  - change (RC.dg_level (RD.d_cfg t8)) with (RC.dg_level (RD.d_cfg t)) in Glev8. congruence.
  - change (RC.dg_strategy (RD.d_cfg t8)) with (RC.dg_strategy (RD.d_cfg t)) in Gstr8. congruence.
  - change (RC.dg_lit_bufsize (RD.d_cfg t8)) with (RC.dg_lit_bufsize (RD.d_cfg t)) in Glbs8. congruence.
  - change (RC.dg_sym_end (RD.d_cfg t8)) with (RC.dg_sym_end (RD.d_cfg t)) in Gse8. congruence.
  - symmetry. exact Mav10.
  - symmetry. exact Mtot10.
  - exact Mav.
  - exact Mtot.
  - exact Hav.
Qed.

Theorem br_flush_block : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (fst (DB.flush_block s last)) (snd (RD.flush_block last t)) pre_out pre_in
  /\ option_map bs_of (snd (DB.flush_block s last)) = fst (RD.flush_block last t)
  /\ (DS.cs_avail_out (DS.ds_strm (fst (DB.flush_block s last))) <> 0 -> em_inv (fst (DB.flush_block s last))).
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  destruct (br_flush_block_only s t pre_out pre_in last Hrel Hem Hlz Hlast) as [R E].
  unfold DB.flush_block, RD.flush_block. cbv zeta.
  pose proof R as (_ & _ & _ & _ & _ & M). unfold strm_rel in M. cbv zeta in M.
  destruct M as (_ & _ & _ & _ & _ & _ & _ & Mav & _).
  rewrite Mav.
  destruct (Z.eqb_spec (DS.cs_avail_out (DS.ds_strm (DL.flush_block_only s last))) 0) as [Z0|Z0];
    cbn [fst snd option_map].
  - split; [exact R|]. split; [|intros H; exfalso; exact (H Z0)].
    destruct (Z.eqb_spec last 0) as [->|N]; cbn [negb Z.eqb]; [reflexivity|].
    replace (last =? 0) with false by (symmetry; apply Z.eqb_neq; exact N). reflexivity.
  - split; [exact R|]. split; [reflexivity | exact E].
Qed.

Print Assumptions br_flush_block_only.
Print Assumptions br_flush_block.
