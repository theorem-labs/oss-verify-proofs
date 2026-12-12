(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZSLayout.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflBlkApi.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefAdler_run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefTrStored_run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefTrFlushBits_run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored8.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflStored9 () := KReplay.lz_vm "##GmI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!t#?1I!t#<bool!te/!sF$5Logic3and!sA:2eq00C!vY~!vY$s_high_water!t;~tate?set_block_start!w2=leb!tZ~tate9ds_w_size!t7~tate:set_insert!t8~tate<set_str!vz%!uL~!uL'window!t8~tate;set_matches!}6@2!sD=8positive!sKI3!uIu6ZIface7arr_upd!{C~!{C+!wcz!u@&9arr_slic!|N~!|N$8cs_inpu!{8~!{8$7ds_strm!#4C<su!#4C~!|d$cs_next_in!|d~!|d$!ud%!#31~!#31&>!zK+!#6m$!#8C<t!v~~!v~%ds!#3Q&!|#|8arr_bli!#:|=ad!~_~!~_+!#9jz:!t7&Blk3MIN!vg|6wrap32!#Dj~ate5cstrm00K!#B{;1K!#B{:1C:!tjq4UnpW1Z>RefDeflStored67st_wupd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable zp : zs_ptrs.
Variable ds : deflate_state.
Variable flush : Z.
Variable sp : Z.
Local Notation W := (p_window p).
Local Notation PV := (p_prev p).
Local Notation HD := (p_head p).
Local Notation PB := (p_pending_buf p).
Local Notation strm := (p_strm p).
Local Notation INP := (zp_in zp).
Local Notation OUTB := (zp_out zp).
Local Notation ws := (ds_w_size ds).
Local Notation hs := (ds_hash_size ds).
Local Notation lbs := (ds_lit_bufsize ds).
Local Notation PBL := (ds_lit_bufsize ds * 4).
Local Notation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Notation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Notation AV0 := (cs_avail_out (ds_strm ds)).
Local Notation SP := (sp - 128).
Local Notation MB := (MBv ds).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sl_fix_facts : forall s,
  ds_strstart (sl_fix s) = ds_strstart s /\ ds_window (sl_fix s) = ds_window s /\ ds_strm (sl_fix s) = ds_strm s
  /\ ds_insert (sl_fix s) = (if ds_strstart s <? ds_insert s then ds_strstart s else ds_insert s)
  /\ ds_w_size (sl_fix s) = ds_w_size s /\ ds_block_start (sl_fix s) = ds_block_start s
  /\ ds_matches (sl_fix s) = (if ds_matches s <? 2 then ds_matches s + 1 else ds_matches s).
Proof.
  intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s <? ds_insert s); dsred; repeat split; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma st_fillw_facts : forall s n, 0 < n <= cs_avail_in (ds_strm s) ->
  ds_strstart (st_fillw s n) = ds_strstart s + n /\ ds_high_water (st_fillw s n) = ds_high_water s.
Proof.
  intros s n Hn. unfold st_fillw, read_buf.
  replace (negb (n =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  cbv zeta. rewrite (rb_len_eq n (cs_avail_in (ds_strm s)) Hn).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv iota beta. dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; split; reflexivity.
Qed.

Lemma st_wupd_facts : forall s u,
  ds_high_water (st_wupd s u) = ds_high_water s /\ ds_strm (st_wupd s u) = ds_strm s.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflStored9 ()) [] "##UVp%1p%2p'2g0000S10g001_S11g002=g002[f0g0038S12O2O1g003VS13Q13g0046S14g004QS15Q!s\$4kS16Q13Q10!s`$6XS17!s6%g008GS18g008dS19f3O1f2O2g00:MS1:g00<7S1;g00=cS1<g00?MS1=f3g00A8S1>g00AVg00B;S1?O1O1S1@O2S1Ag00B`S1B!tR%DAS1CQ1AO1Q12g00EjS1D!sA%GMS1Eg00I5S1F!sI$S1G!uM$J\S1Hg00K9S1IQ1GO1Q19!sH&JO2Q1JO4O4O2S1K!s?$KO1O2S1Lg00LcS1MQ1L!s8%NQ1:Q1;Q1<!um%Q18Q!t$$NNS1Of3O1Q1Mf3O1O2f2O2S1P!v=+P<S1QQ1M!s_'Qg00PYS1R!ss$;f3Q1H!sc&Q!v^%O!sh$Sg00RCS1TQ11Q1CQ1SO1S1UQ12Q1U!t|$S!tD$!s-$O6O2S1VO1S1WQ1@O2Q1=Q1Vg00SeS1XQ1WQ1>Q!v~$2O2Q1Vn010!s#$20101S1YO1S1Zg00TBS1[Q1YO1O2!uk$YQ1ZO2Q1Y!sY1f3!s600S1\Q!wr$!tz$\!ti&!s-$D!s<$EQ1F!s7$S1]O1!uk$IQ1]!yE%f2!wO'^Q1X!sa$^!s@%O2S1_!s:$[Q1_O1S1`g00UkS1af2g00WLS1b!st$9!sF$Q1`O2!u]%O2!u\3c!t$$c!wm$!u64dO1Q16!wG$3Q15g00XlS1e!u,$!sB$F!sB%O2f!xn%9f2O1f!vF$3!s%$4Q!|@$Q16Q!|-'f0!yP-=f4!wc$S1f!vJ-f!{9$!vE1fO1S1g!vE,g!zx&!s>$hO2Q1h!vO'i!s?$i!zf%j!uW$j!x'+!zp3Q1Of4!zk%4!u|%!u4&0Q!zc1Q!z^+4!z^&!s]$9!s]%O2S1kQ!zY,kO1S1l!u<$l!t]$k!xn&k!zY'mO1S1n!zY,m!xA$n!zT1m!wv3oO1S1p!xi$o!uJ+oQ1pO2Q1o!sT3qf4!xB3r!w--r!tb&r!zR3rO1S1s!w3,sO1f3!v:$!w%&t!zR't!s@%O2S1u!zR'uO1S1vQ1af3Q!zH,uO1Q1v!zH=w!sv$w!w|%x!z8%4!z8&Q!z3&!s=$F!s=%O2f0g00ZSS1y!y|+!#3:$!zq,!s_%!s<%!zk&g00ZnS1z!sW,O2Q1z!sP,O2O4!zx4N!tl$N!tl%{!t37Q!s=%!{y+eQ!#5I%!{m5!zE0f0!z,B5!z,&5!z,%5!tR%|O2S1}!z0-}O1S1~!z0$~!w7$}!xL&}!z0&20O1S21!z0+20Q1XQ21!z0020!w^222O1S23Q1[Q22!z0'22Q23O2Q2!x42f5!z,224!z,,2!|u%!s-&!z,-24O1S25!z,+25O1f4O2f4!z,&26!z,&26!s@%O2S27!z,&27O1S28Q1af4!z,,27O1Q28!z,,S29!sh$9!v]$2:!x1%5!x11!s=%F!s=%!#5+$QQ1R!~H%@!#5,8!x&3f0!~,$!x%$6!x%&6!x%%6!tJ%;O2!w~+!sA%2!s0+!sK$Q2;!wx%<!uZ$R!sA%!wl,S2=Q2<!w1-000S2>O1S2?!v1$>!wo+>Q2?O2Q2>!xE3@!uw%6!uw2!s=$F!s=%!uw+|Q1[!z6&2A!uz;!#7~%!uq'7!uq&7!uL%7!sd%B!uq/7!uq+!sK,Q2B!uq%C!uq&7!uq3DQ!sl$2D!uv3E!uH%7!uH2!s=$F!s=%!uH%!#35,6!u|7!s<%!u{&Q!#30'6!#300!s5$O4S2F!v&1:Q2=Q2;O2S2G!w&9G!w&0eQ!sh22=!s]9=!s]1i201bn0112001!xD%pB2120!z]=!wb%!#3;+!#3Y$2!s0+9!s,%|!wH%H!wH&5!wH3IO1S2J!z#$I!z#+IQ2JO2Q2I!~`3KO!|x8!s=$!|x+eQ!yoC2C!xf&C!xf3L!xf9L!xf3!wo6<!wo&M!w89M!woB<!s]9<!s]1!wjP2HO1S2N!v{$H!v{+HQ2NO2Q2H!v{3O!v{9O!v{1!tPE!#:3-q!#>`,qO!#9:$!s-$!#>`-qO1S2PO!#7Y'P!#>`12Q!#7Y&Q!#>`'2R!#7Y&RO1S2S!#>`12RO1Q2S!#7Y-T!sh$T!#3B$U!ub%!#>R1!s=%!#>R'S2VeQ2Ve!~D04!s`7!s<%!s_&!~D,4!~D1!#Cc$4!vL;f!#:~+!#Dt,!vI/!sh$!#B#'!s5&!vI1W!vI'W!vI,X!vI'XO1S2Y!vI3XO1Q2Y!vI/Z!sh$Z!vI%[!vI9[!vI2\eQ2\!y48!yH9!vq-2O!s,'!vq/!s<$F!s<'z!sR,!vq/!u'%4!t100!zS5g00[Hf1f0O2S2]!t=%1!uG2!s=$F!s=%O2ei211upB0121i221s!s1$2o").
Qed.

Lemma hw_st_facts : forall s,
  ds_strstart (hw_st s) = ds_strstart s /\ ds_block_start (hw_st s) = ds_block_start s /\ ds_strm (hw_st s) = ds_strm s
  /\ ds_window_size (hw_st s) = ds_window_size s /\ ds_w_size (hw_st s) = ds_w_size s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; repeat split; reflexivity. Qed.

Lemma fmin_range : forall have ai, 0 <= have -> 0 <= ai -> 0 <= fmin have ai <= have /\ fmin have ai <= ai.
Proof. intros have ai Hh Ha. unfold fmin. destruct (Z.ltb_spec ai have); lia. Qed.

End Walk.
