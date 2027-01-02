(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Z/DeflateParamsZ3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 50 of its 218 lines of code are new or changed and 22 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/QZ_St.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(** * GzDA.QZ_St: K3's arm for deflate_stored (mode 0): it keeps [QZ]

    [stored_QZ] is [QZ_ARM 0 deflate_stored], spelled out.  It is the source's
    [Z.DeflateParamsZ3] (its [stored_ZLS0]), ported: [zt] (here with prev_length added) is kept by every stored
    stage, and [SINV] (the hash-chain fact that [Br_qzd.qz_st] records against [ds_matches]) survives the window
    updates (a copy keeps or grows strstart, a slide adds a pending slide_hash, a full window supplants the hash).
    The rest of [QZ] comes from the kit's [stored_bf_spec]: the result is DX, so at level 0 it has no pending
    symbol and no match available. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeL1
  RefDeflSafeZ RefDeflSafeG RefDeflFastM RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflStored1 RefDeflStored2 RefDeflStored3 RefDeflStored4
  RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4
  RefDeflSafeL0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDA Require Import Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_QZ_St () := KReplay.lz_vm "##[II99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1C!u3h4GzDA5QZ_St4SINVC!tB+4Init9Datatypes4negb!t|<3eqbI!sa<bool!v#/!sF$5Logic3and!sA:2eq!s@4!s{-prod00!u|i1Z6ZIface3arr!vwt2ztC!z$w?set_block_start!wd=leb!tPx9ds_w_size!t,x:set_inser!v_y<set_str!v\%!u8|window!t-x;set_matches!#35?2!sD=8positive!sKI3!}%r7arr_upd!z_}!wEp!u+&9arr_slic!{`y8cs_inpu!zTy7ds_strm!#37<su!#37x:cs_next_in!{vy!uP%!~/}>!yg+!#5M$!#6q<t!v`zds!~O'!{9r8arr_bli!#9>=ad!}]}!#86p:!t,&Blk3MIN!vIr6wrap32!vG<8leb_spec!#@M;8BoolSpec!#D1?tK!#Aj;1K!#Aj:!#DHt=SINV_supplant!t,t:!t,%lideK!#Dr@!uQu9!tJ$grow!tI=list01I4!wm&9micromega:ZM!s1';!x&%!ta$!#F4>!sr$0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4ki!{&%!t|D4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wI8!sp2!#AbG1K!v?A!sF=6option02!tXE4!sIE3!x6<8B!v\&C!{E@CZ!sT$Checker_sound!sXA=!sX0C!zs<4find!~UB2!{x@!~sj1Z>RefDeflStored67st_wupd!#Rq<and!#={x;cs_avail!#A^z>ds!#PH/!uY;3fst!wc=prod!#7:{same!xHz9st!#9e$3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** the fields the stored stages keep (the source's [zt], with prev_length first) *)
Definition zt (s : deflate_state) :=
  (ds_prev_length s, ds_match_length s, ds_level s, ds_strategy s, ds_last_flush s, ds_lookahead s,
   (ds_head s, ds_prev s, ds_hash_size s, ds_w_size s, ds_w_mask s)).
(** plus strstart and matches, which the window updates move *)
Definition zk (s : deflate_state) := (zt s, ds_strstart s, ds_matches s).

Lemma keeps_zk : keeps zk true false.
Proof.
  constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma zk_fields : forall a b, zk b = zk a -> zt b = zt a /\ ds_strstart b = ds_strstart a /\ ds_matches b = ds_matches a.
Proof. intros a b E. unfold zk in E. apply pair_equal_spec in E. destruct E as [E E3]. apply pair_equal_spec in E. destruct E as [E1 E2]. auto. Qed.

Lemma zt_fields : forall a b, zt b = zt a ->
  ds_prev_length b = ds_prev_length a /\ ds_match_length b = ds_match_length a /\ ds_level b = ds_level a
  /\ ds_strategy b = ds_strategy a /\ ds_last_flush b = ds_last_flush a /\ ds_lookahead b = ds_lookahead a
  /\ ds_head b = ds_head a /\ ds_prev b = ds_prev a /\ ds_hash_size b = ds_hash_size a /\ ds_w_size b = ds_w_size a
  /\ ds_w_mask b = ds_w_mask a.
Proof.
  intros a b E. unfold zt in E.
  repeat match type of E with (_, _) = (_, _) => apply pair_equal_spec in E; destruct E as [E ?] end.
  repeat match goal with H : (_, _) = (_, _) |- _ => apply pair_equal_spec in H; destruct H as [H ?] end.
  repeat split; assumption.
Qed.

(** the source's SINV: [qz_st]'s chain facts, by [ds_matches] *)
Definition SINV (s : deflate_state) : Prop :=
  0 <= ds_matches s
  /\ (ds_matches s = 0 -> CHAIN s (ds_strstart s - 1) (ds_strstart s - 1))
  /\ (ds_matches s = 1 -> CHAIN s (ds_strstart s + ds_w_size s - 1) (ds_strstart s + ds_w_size s - 1)).

Lemma SINV_same : forall a b, zt b = zt a -> ds_strstart b = ds_strstart a -> ds_matches b = ds_matches a -> SINV a -> SINV b.
Proof.
  intros a b E Es Em (H0 & H1 & H2). pose proof (zt_fields a b E) as (_ & _ & _ & _ & _ & _ & Eh & Ep & Ehs & Ews & Ewm).
  unfold SINV. rewrite Es, Em, Ews. split; [exact H0|].
  split; intros M; apply (CHAIN_same a b); try assumption; [apply H1 | apply H2]; exact M.
Qed.

Lemma SINV_zk : forall a b, zk b = zk a -> SINV a -> SINV b.
Proof. intros a b E H. destruct (zk_fields a b E) as (E1 & E2 & E3). exact (SINV_same a b E1 E2 E3 H). Qed.

Lemma SINV_grow : forall a b, zt b = zt a -> ds_strstart a <= ds_strstart b -> ds_matches b = ds_matches a -> SINV a -> SINV b.
Proof.
  intros a b E Es Em (H0 & H1 & H2). pose proof (zt_fields a b E) as (_ & _ & _ & _ & _ & _ & Eh & Ep & Ehs & Ews & Ewm).
  unfold SINV. rewrite Em, Ews. split; [exact H0|].
  split; intros M; apply (CHAIN_same a b); try assumption.
  - apply (CHAIN_mono a (ds_strstart a - 1) (ds_strstart a - 1)); [lia | lia | exact (H1 M)].
  - apply (CHAIN_mono a (ds_strstart a + ds_w_size a - 1) (ds_strstart a + ds_w_size a - 1)); [lia | lia | exact (H2 M)].
Qed.

Lemma SINV_slide : forall a b, zt b = zt a -> ds_strstart b = ds_strstart a - ds_w_size a ->
  ds_matches b = (if ds_matches a <? 2 then ds_matches a + 1 else ds_matches a) -> SINV a -> SINV b.
Proof.
  intros a b E Es Em (H0 & H1 & H2). pose proof (zt_fields a b E) as (_ & _ & _ & _ & _ & _ & Eh & Ep & Ehs & Ews & Ewm).
  unfold SINV. rewrite Em, Es, Ews. destruct (Z.ltb_spec (ds_matches a) 2) as [L|L].
  - split; [lia|]. split; intros M; [exfalso; lia|].
    apply (CHAIN_same a b); try assumption.
    replace (ds_strstart a - ds_w_size a + ds_w_size a - 1) with (ds_strstart a - 1) by lia. apply H1. lia.
  - split; [lia|]. split; intros M; exfalso; lia.
Qed.

Lemma SINV_supplant : forall b, ds_matches b = 2 -> SINV b.
Proof. intros b Em. unfold SINV. rewrite Em. split; [lia|]. split; intros M; discriminate M. Qed.

(** ** zk across the stored stages *)

Lemma zk_flush_pending : forall s, zk (flush_pending s) = zk s.
Proof.
  intros s. rewrite flush_pending_eq. cbv zeta.
  pose proof (k_bi_flush zk true false keeps_zk eq_refl s) as EB. unfold tr_flush_bits.
  destruct (fp_len _ =? 0); [exact EB|].
  unfold fp_tail. destruct (_ =? 0); (etransitivity; [|exact EB]); reflexivity.
Qed.

Lemma zk_read_buf : forall s dst n, zk (fst (read_buf s dst n)) = zk s.
Proof.
  intros s dst n. unfold read_buf. cbv zeta. destruct (_ =? 0); [reflexivity|].
  destruct dst; destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)| |destruct (ds_wrap _ =? 2)]; reflexivity.
Qed.

Lemma zk_rdo : forall x len, zk (st_rdo x len) = zk x.
Proof.
  intros x len. unfold st_rdo. destruct (negb (len =? 0)); [|reflexivity].
  pose proof (zk_read_buf x RB_next_out len) as H.
  destruct (read_buf x RB_next_out len) as [x' k]. cbn [fst] in H. etransitivity; [|exact H]. reflexivity.
Qed.

Lemma zk_copy : forall x left len, zk (fst (st_copy x left len)) = zk x.
Proof. intros x left len. unfold st_copy. destruct (negb (left =? 0)); reflexivity. Qed.

Lemma zk_emit1 : forall x fl, zk (st_emit1 x fl) = zk x.
Proof.
  intros x fl. unfold st_emit1. rewrite zk_flush_pending. unfold sb_patch. cbv zeta.
  rewrite (k_pending_buf zk true false keeps_zk eq_refl). apply (k_tr_stored_block zk true false keeps_zk eq_refl).
Qed.

Lemma zk_trip : forall s flush, zk (st_trip s flush) = zk s.
Proof. intros s flush. unfold st_trip. rewrite zk_rdo, zk_copy. apply zk_emit1. Qed.

Lemma zk_loop : forall fuel s flush mb, zk (fst (deflate_stored_loop fuel s flush mb)) = zk s.
Proof.
  induction fuel as [|f IH]; intros s flush mb; [reflexivity|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [reflexivity|].
  destruct (sb_lastv s flush =? 0); [rewrite IH|cbn [fst]]; apply zk_trip.
Qed.

Lemma zk_hw : forall s, zk (hw_st s) = zk s.
Proof. intros s. unfold hw_st. destruct (_ <? _); reflexivity. Qed.

Lemma zk_final : forall s flush, zk (fst (st_final s flush)) = zk s.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); [|reflexivity]. cbn [fst].
  rewrite zk_flush_pending. etransitivity; [|apply (k_tr_stored_block zk true false keeps_zk eq_refl)]. reflexivity.
Qed.

(** ** SINV across the window updates *)

Lemma wupd_SINV : forall s used, 0 <= used -> SINV s ->
  zt (st_wupd s used) = zt s /\ SINV (st_wupd s used).
Proof.
  ltac2:(KReplay.run1z (kr_t_QZ_St ()) [] "#$&4p%1p%2p%3p'2g0000S10g001US11g0023S12g002OS13f0O!s2$mS14f2O1g004Cg004af2Q13O!s9%5>S15Q15g005^S16g0069S17g006SS18Q!s%31Q11O2!s'9!sN,g0073S19Q19!sN4O2S1:g008FS1;Q15Q10f0g009ZS1<!s6%g00;?S1=g00;\S1>f5O1f4O2S1?g00=;S1@g00>[S1Ag00@=S1Bg00A]S1Cf5g00C>S1Dg00C\S1Eg00DAS1FO1O1S1GO2S1Hg00DfS1IQ!vV$F=S1JQ1HO1Q13g00G\S1K!sA%I5S1Lg00JSS1M!sI$S1N!vX$L0S1Og00LMS1PQ1NO1Q1>!sH&QO2Q1QO4O!u&$R!s?$RO1O2S1Sg00MmS1TQ1SO!v1$@Q1AQ1B!up%Q1=Q!s}$ONS1Uf5O1Q1Tf5O1O2f4O2!v=+Q2S1VQ1T!s\'Vg00QOS1W!sp$Af5Q1O!s`&Q!v^%!w?%Xg00RoS1Y!x8$JQ1XO1S1ZQ13Q1Z!tv$X!tA$!s-$O6O2S1[O1S1\Q1GO2Q1CQ1[g00TGS1]Q1\Q1DQ!vx$2O2Q1[n010!s#$20101S1^O1S1_g00TdS1`Q1^!uh+^Q1_O2Q1^!sY1f5!s600S1aQ!wl$!tz$a!ti&!s-$K!s<$LQ1M!s7$S1bO1!uk$PQ1b!yE%f4!wI'cQ1]!sa$c!s@%O2S1d!s:$`Q1dO1S1eg00VCS1ff4g00WZS1g!st$>!sF$Q1eO2!u]%O2!u\3h!t$$h!wj$!u64iO1Q1;!wG$3Q14Q1i!sN$0g00Y0S1jQ1>f4O1f3!}d$YRS1kQ12!s<1Z6S1lf3!s;&O2!y;$!sG+O3Q1?!xv$!s`'6O1f5O2Q1lf5!s6&O2Q16Q17Q1:Q1;Q!|w'f1!z>-Cf8!xT$S1m!w;-m!{|$!w61mO1S1n!w6,n!{c&!s>$oO2Q1o!w@'p!s?$p!{c%q!vH$q!s3%r!{a8Q1Uf8!{\%8!vH$7!{\'Q!{W1Q!{R+8!{R&!s]$>!s]%O2S1sQ!{M,sO1S1t!u?$t!t`$s!yb&s!{M'uO1S1v!{M,u!y5$v!{H1u!xj3wO1S1x!y]$w!{C+wQ1xO2Q1w!{C28!y33y!w--y!t_&y!{C3yO1S1z!w3,zO1f7!v7$!w%&{!{C'{!s@%O2S1|!{C'|O1S1}Q1ff7Q!{9,|O1Q1}!{9=~!sv$~!wo$20!{%%8!{%'20!w_$1!z+&7O1f6!zf%RS21!y{1r!so$r!so%2!so3!#9z$ZmS23!sZ%!x'%g00[GQ22Q23!u~$G!ts$4i202C1pB0120f!tc$lf6!tP&!w{&s!y5$1!y5%!y#%!x>$]!s5+!x<'!s7&!uo-000O2!#6\$\ff9f0Q!td+9!sX$!t\&!z&$9!z&%9!y/&!sA&!tJ-9!tJ19!tJ39!tJ5f6O6Q14!uQ%j!{r&:!{r%:!v`%4f9O2!~G&!s3'lf9Q24O!~t$!s:%O3!|Z,;!sf%;!wy$:!|Z&!#3/$!sF$<!sF%<!t-%5f;!sy%;Q25O!#3:4!}g0f1!}OB>!vK&>!vK%>!}O&26!}O,26O1S27Q13Q27Q1>!s7$Q1T!s-$!}O$28O1S29!}O+28Q1]Q29!}O02!|i11S2:O1S2;Q1`Q2:!}O'2:Q2;O2Q2:!sT3<f>!}R22=!}R,2=!tb&!s-$!}R-2=O1S2!uU$!}R$2>O1f=O2f=!}R&2?!}R&2?!s@%O2S2@!}R&2@O1S2AQ1ff=!}R,2@O1Q2A!}R,S2B!sh$B!wi%C!|S%>!|S+C!}D-!xA$!t|%f=!sV%Df<O2!zS&>!zS+5!zq$5f!{Y$7!x&$!sH$?!sH&f0O3!s<$!sB-A!sB0CQ1AfB!xP&B!xP%B!wU&!{o$f1!{b&B!{b3B!}-8!{a+!z2?!z&/f!tT%!z%$D!tW&D!tW%D!ur%EO2S2F!z++!sD%3!s0+!sN$Q2EO6S2GO2S2H!u$&D!u$/S2IO2S2JQ2H!u+1S2KO1S2L!x:$K!y{+KQ2LO2Q2K!y{3M!yh-M!yh&MO1S2N!yk1!s:$O!yk,OO1fCO2fC!yk%!{e$NfCO2S2P!s5%1`!s\&QQ1ffC!yc-MO1Q2Q!yc,Q2PO2S2R!y[%D!y[+RO1O2i212SLpB1121i221apB2122i232Em!s=$3f1!y%0@!y%&S2Sg00^BS2T!y2+A!wY&!yM$>fA!~\'U!w'&A!w'/!xp1V!sa&!{R$>f!{H$S2VQ1`!s2'W!tR$5!#4OA0!s7$!y:'E!s|&E!s|%E!sp%XO2!y7,E!y7+!sK,Q2X!#47$Y!u/&E!u/1S2ZQ!sl$2Z!y63[!x`-[!x`&[O1S2\!x`1!s:$]!x`,]O1fDO2fD!x`-\fDO2S2^!x`,!s\$_Q1ffD!x`-[O1Q2_!x`/^O2S2`!x`%E!x`+`O1O2f0Q!#=H2!v`+@Q2JQ!|Q%!#HS&2GQ2E!u1/!yX$!#@$'!s5&!zk,S2b!u4&E!zn%c!s5'!zf1!}>'!u'&S2dO2Q2cO2S2e!zh3eO1!#=/+!~F&fg00^bS2gf2Q2e!sE,!sv$S2h!t~$1!#O8$`=S2ig00`]S2jO1g00aIS2kQ!s3'iS2l!sP%bGS2mQ11f!ta$nf1Q!s5%3O2O4g00beS2oQ11!s^$cCS2pg00cgS2q!s;'dRS2rg00e1S2sQ2sg00eQS2tg00f1S2uQ!sQ&Q2rQ!sG$Q!sB%US2v!tR%g@!u/$3O2S2wg00gcS2xg00hJS2y!sI%hm!#4W'z!tf$iRS2{O7g00j2S2|Q2sO1Q!t;9Q!t6'jT!xN$y!t<$FO2S2}!s4'E!t,+~O3S30Q!tO$k7S3!vs$30Q2zO3O4Q2{O7O8g00kZ!t:,tO2S32g00l<f0f!#A`$5Q2T!#9n&g00lnf0f!zh$TO3dg00mZ!uk%f1O3O4S33i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#DY$7i284__x2!s4$8i294__x3!s4$9!y/+Q12Q13!tT$12Q1Of!xd%34Q1]Q34!xb$2pB1000pB1127!s+$8!s+$9f0fD!#33&!#3f$fCO4i2:7__arith!te$:S35!t'$TQ1CQ2FQ2IO2S36O1S37!~y$eO1O!z}&1!sD&8!vD$1Q1W!{`%1WQ!sX%9O3ef1O6O4!#5Z;2!#SB,2!#SB%2aO1S3:!#4,0!s:$;!}~+3;!#9g43:!}w$3<!#4,+!s\$=!#9g2aO1Q3=!#4,,3<O2S3>!}}23>!ub&!#4+92JQ2b!~c&!t?%!#='$!#3<3!s?%!#3@'3?!#3@&3@!tA3@O1Q2fQ2gf2Q3@Q2hQ!wW%!wD%3@!t`%!w9/!sY$!w1HJ!w1-J!w1&JO1S3A!w11!s:$B!w1,B!w16A!w1%C!w1,!s\$D!w13JO1Q3D!w1/!s^$E!un3E!uO$i2;1bn0112;01!#?y$!zU$;!#BOH!#<3&CQ2V!#;x-CO!#;x&!#=C+Q2VO6O2S3F!#;x%!sA$!#;x,3GO1S3HQ1`Q3GO!#Ao%3GQ3HO2Q3G!#HY13I!v{,3I!v{%3IO1S3J!v{0!s:%K!v{,KO1fBO2fB!v{-JfBO2S3L!v{+!s\%MQ1ffB!v{,!t6$3M!v{/LO2S3N!v{%C!v{+N!v{$pB012!vn%!#3n$3!#A]%2Sg00n9!#AK$2U!#A-%O!#@|-!#@ZN2Y!#?Q%Y!#?Q13O!vB-O!vB&OO1S3P!vB1!s:$Q!vB,Q!#?Q43PfDO2S3R!vB,!s\$S!#?Q1!t6$3S!vB/RO2S3TO!#?Q03TO!#?QDH!#?Q$3U!~V-!#>E+3V!{;3V!~'/V!~',!#6\'!#I=$O2S3WO1S3X!v0$V!#6`-!sH,Y!~Q-!t8$WQ!s\%Z!~YE3U!w@-U!w@&UO1S3[!w@1!s:$\!w@,\!~Y6[!~Y%]!w@,!s\$^!~Y2!t6$3^!w@/]O2S3_!vD3_O!#6d@H!w4-!#69,`!sn3`!w4/`!#69,!vu%`!#69%!vf/`O1Q!v^G2H!#69,H!v^%2HO1S3a!#690!s:$!#fc+3b!v^6a!v^%!#9''!s\&d!#692HO1Q3d!v^/!un$!#EC23!#=$$!#64[3FO1S3f!x7$F!#5>'FQ3fO2Q3F!#5>2g!y`-g!y`&gO1S3h!y`1!s:$i!v$,i!#5>5h!#5>$j!y`,!s\$k!#5>2gO1Q3k!v$/jO2S3l!#5>2l!#5>9!v:1f0f6O2!sF$3!vFB2<!xf-!#\t$!s-&!xc/<O1S3m!ua,m!#YW13n!uU$TQ3n!#YW'3o!ui'oO1S3p!#YW13oO1Q3p!#YW,3q!sh$!#hf$3rO!#YW03r!uq$i2<2C!uk%<!#b\&<Q2DO2!|m;f>!uX+!#Yp$!#^H%!#MU,>!#MU0!s5$!uV1s!uV%f!#\H%S3t!x@'!ss%!uQ/!s8%`!#_O%!x?+tO2S3u!uL3u!#M^-!sX$S3vQ2gf>Q3uQ3v!ts$1Q2iQ2jO1Q!#M8%Q2l!s<$nf1g00nYQ11O1O4Q!#Lw%Q2p!#K,8!#KD=Q2wQ2xQ2~!#Ja%Q!#KyFQ2}Q2xQ!#KI$2}Q2~!#KI,Q32Q3!z>%4!#J?$!#J6$!#J-$!#I~$!uU&!#Im$!}P$2f1Q1]!#Io$!#Ib6f0f>Q1Tf!#`X$!t,%:!#9i$!xM&!vs$!#9V/!vv$f;!#5W<!xN'Q3s!z~,w!z~'wO1S3x!z~3wO1Q3x!z~/y!sh$y!x3%z!xX3z!}q,!zx$n200212;000010211000!s'$i2=2b0!uO$=!}t%!s+$!~N/0!sg@!sa/!{|/f4!tb%4!tb&!s6$!z;+4!vC$1O4!#6fBg00o7f3!#NX${!sy%3!u]+{!}]&>2HS!tz$>i2?2Hu!s2$?i2@4used!s4$@i2A1s!s1$Ao").
Qed.

Lemma slide3_SINV : forall s have, SINV s ->
  zt (fst (st_slide3 s have)) = zt s /\ SINV (fst (st_slide3 s have)).
Proof.
  ltac2:(KReplay.run1z (kr_t_QZ_St ()) [] "##Prp%1p%2p'2g0000S10g001US11g002mS12f1O1g010Vg00Q2S13f1g0114g00JSf2O1O1O2g00;?g00;\S14f2!sX$2US15!sG$2!sG$5>S16Q16g005^S17g0069S18g006SS19Q!s%31Q11O2!s'9!sN,g0073S1:Q1:!sN4O2S1;g008FS1<g0149S1=Q10!t&$6!sf$0!sO$f0g014VS1>!sD-0Q13g00MmS1?!s7/QOS1@g00@=S1Ag00>[S1Bg009ZS1Cf4g00L0S1DQ15f4O1Q14f4!u{%S1EQ1DQ1?Q1E!s?$!s-$!s@%Fg00RoS1GQ!wA$F=S1HQ1FO1S1Ig002OS1JQ1I!s[$FO1!sk$FO1O6O2S1KO1S1Lg00C>S1Mg00C\g00DAS1NO1O1S1O!wH$A]S1PQ1Kg00TGS1QQ1LQ1MQ!sK$2O2Q1Kn010!s#$20101S1RO1S1Sg00TdS1TQ1R!x[&=;S1UQ1RQ1SO2Q1R!s^1g00WZS1VQ1Qf3!u$$!s^$O1O4Q!w$'f4f3O4!s^00O3S1WO1Q1<!vP$3Q12Q1WO!wf$Q1PQ1Bf3!v_%f3!vw%3!u0'6!w{$3Q1@!sA%OO2Q1Q!s5+!u['!s7&!tE-000O2Q!{]$\ff4f0g00ZmS1XQ1;!tW'2Q1X!t-$!tI$!xB1!sA'!tO-4!tO14!tO34!tO5f2O6Q12f0O!sk'5!sk+6!t1$6f!tv$8!s6$!sH$6!sH&f0O3!s<$!sB-8!sB0!vX$9!u5&9!u5%9!vX/f1!tz&9!tz39!vK8!ty+7!tD$;Q1<!|/+Q!|;'f!tH%AQ1BQ1Cf;!tN$5f;!tN%;!tN'!tc$!s;/S1YO2Q!{o$Q1H!sA%J!s0+!sK$Q1Y!{_%Z!u-&;!u-/S1[O2S1\Q1Z!u21S1]O1S1^Q1TQ1]!uY%UQ1]Q1^O2Q1]!{d3_O!zJ$;!zJ+_O1O2i202SLpB1120i211apB2121i222Em!s=$2f1!wT07!wT&S1`g00^B!wZ+8!uu&!wu$4f8!v2%S1a!uM&8!uM/!w@1!{o':!sa%:!uo%bQ1T!s2'c!tO$6!wk5f0!um$!wb-<!wb&<!ss%<!wb0!s;/S1d!wb/<!wb+!sK,Q1d!wb%e!u;&<!u;1S1fQ!sl%f!~\1S1g!w6%<!w6+gO!#7B%0ZRS1h!u>-UQ1\Q1YO2S1i!wl-S1j!s_$iO1S1kQ!}|+!yo&lg0156S1mf2Q1i!sE,2!sE%n!~''!s~$o!t=$!#6h$!t2$?!w|&;!sG&pQ!z#%qO1S1rO3e!se'!s<$s!se'@!se&@Q!sP%tO3ef1O6O4!wa$jQ1kO2eQ!uU0\!uJ0u!uJ$\O1S1vQ1lQ!u6%\Q1nQ!tt0!s\$!tW%!tL/!s=$!tD2uQ1vO2ei231bn0112301!{]%!{4$3!~9=!yM-:!yM&!zB/O2Q1b!y:/:!y:+!sM,Q1b!y:%w!y:&:!y:3xO1S1y!}_$x!}_+xQ1yO2Q1x!yO3z!vM%:!yO+zO1O2epB0120!}U%!s2$!#6?'`g00n9!}>&a!|y&!|o1!|MCe!{+&e!#3j2{!{+3{!{+%Q!{#3Z!y^&|!x[0}!sZ$|O1S1~!x[,|!x[4|!zQ,p!#5Y%O2S20O1S21!zK-!s@+2!y%-!sc$@Q!sT%3!y11}Q1~!zO4Z!tr/24!tr$ZO1S25!tr,Z!tr4ZO1Q!t[%!tL0!s=$!tD124Q25O2e!zJQwO1S26!y<$w!y<+wQ26O2Q1w!y<227!y<227!y<:!tS1f0f2O2!sF$2!t_C!s2+@!|4,5!|4&5!{e%5!{I&2!#8K%Q2!#8L$!s-$!s@%9!|L+Q29O1S2:Q1JQ2:!sL$9!xf%29!#D'%2;O1S2<!#>k%PQ2;Q1QQ2<!#9//2;!#:z12=O1S2>Q1TQ2=!vY'2=Q2>O2Q2=!sT3?!vY%5!vY+?!vY&2!vY+!v31!#H4'!#Gw2!vE<!#:o$5!#C`1S2@!vE'@!vE&@!s@'A!vE-AO1S2B!vE$B!sL$A!vE&A!vE'CO1S2D!vE,C!vE$D!vE1C!uo3EO1S2F!vE$E!vE+EQ2FO2Q2E!sT1Q!#Fp$2!tN$!#IO$1O4O3S2G!v]%3!v]+G!v]$!|q/!un%!sJ,!s6%X!sC,O2f1!}X&!w+<f3f2!t@%H!t@3H!t@$!|mE!sy&g016Qf2f1O2O3S2I!su%2!su+I!su$i242HS!|C$4i254hav!|]%5i261s!s1$6o").
Qed.

Lemma fillw_SINV : forall s have, 0 <= have -> SINV s ->
  zt (st_fillw s have) = zt s /\ SINV (st_fillw s have).
Proof.
  intros s have Hh HS. unfold st_fillw. destruct (negb (have =? 0)); [|split; [reflexivity | exact HS]].
  pose proof (zk_read_buf s (RB_window (ds_strstart s)) have) as ER.
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [x k]. cbn [fst] in ER.
  destruct (zk_fields _ _ ER) as (E1 & E2 & E3).
  split; [etransitivity; [|exact E1]; reflexivity|].
  apply (SINV_grow s); [etransitivity; [|exact E1]; reflexivity | dsred; rewrite E2; lia | dsred; exact E3 | exact HS].
Qed.

(** ** The arm *)

(** the source's [stored_ZLS0], for [zt] and [SINV] *)
Theorem stored_zt : forall c0 s flush, BFPRE c0 s flush -> dmode s = 0 -> SINV s ->
  let s' := fst (deflate_stored s flush) in zt s' = zt s /\ SINV s'.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm HS0 s'. subst s'.
  assert (HS : SI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hm|]. split; [exact Hst|]. split; [apply OUTLE_refl | exact Hp]. }
  pose proof HDC as [[D X] V].
  pose proof (SI_facts c0 s HC0 s HS) as (_ & _ & _ & Sw & Sl & Epbs & Hl0 & Hbs & Hsn & Hmt & Hstr & Ewsz & Hwr & Hpo & Hbv & Hbb & Hao & Hai & _).
  assert (GOAL : forall s', zt s' = zt s -> SINV s' -> zt s' = zt s /\ SINV s') by (intros t Et HSt; exact (conj Et HSt)).
  rewrite deflate_stored_eq. cbv zeta.
  set (mb := wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))). clearbody mb.
  set (fuel := Z.to_nat (cs_avail_out (ds_strm s) + 1)). clearbody fuel.
  destruct (loop_stage c0 s flush HC0 fuel s mb HS) as [HSL HaiL].
  pose proof (zk_loop fuel s flush mb) as EKL.
  assert (EX : exists x, x = fst (deflate_stored_loop fuel s flush mb)) by (eexists; reflexivity). destruct EX as [sL EsL]. rewrite <- EsL in *.
  assert (EX : exists x, x = snd (deflate_stored_loop fuel s flush mb)) by (eexists; reflexivity). destruct EX as [last Elast]. rewrite <- Elast in *.
  pose proof (SINV_zk _ _ EKL HS0) as HSL'. destruct (zk_fields _ _ EKL) as (EtL & _ & _).
  pose proof (SI_facts c0 s HC0 sL HSL) as (DL & XL & VL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HaiL2 & _).
  assert (Eused : wrap32 (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) = cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))
    by (apply wrap32_id; clear - HaiL Hai HaiL2; lia).
  rewrite Eused.
  pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.
  pose proof (wupd_stage c0 s HC0 sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) HSL ltac:(clear - HaiL Il IlL Ni; lia)) as W. cbv zeta in W.
  destruct W as (HSW & EstrmW & HbsW).
  destruct (wupd_SINV sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) ltac:(clear - HaiL; lia) HSL') as [EtW HSW'].
  assert (EX : exists x, x = st_wupd sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))) by (eexists; reflexivity). destruct EX as [sW EsW]. rewrite <- EsW in *.
  pose proof (hw_stage c0 s HC0 sW HSW) as (HS2 & Estrm2 & Estr2 & Ebs2 & Ewsz2 & Ews2 & _).
  pose proof (SINV_zk _ _ (zk_hw sW) HSW') as HS2'. destruct (zk_fields _ _ (zk_hw sW)) as (Et2 & _ & _).
  assert (EX : exists x, x = hw_st sW) by (eexists; reflexivity). destruct EX as [s2 Es2]. rewrite <- Es2 in *.
  pose proof HS2 as (HDC2 & HK2 & Hm2 & Hst2 & Ho2 & Hp2).
  pose proof (SI_facts c0 s HC0 s2 HS2) as (D2 & X2 & V2 & Sw2 & _ & _ & Hl02 & Hbs2 & _ & _ & Hstr2 & Ewsz2' & _ & _ & _ & _ & _ & Hai2 & _).
  assert (Et2s : zt s2 = zt s) by (rewrite Et2, EtW; exact EtL).
  destruct (negb (last =? 0)); [cbn [fst]; exact (GOAL s2 Et2s HS2')|].
  match goal with |- context [if ?c then (s2, block_done) else _] => destruct c eqn:Hcond end; [cbn [fst]; exact (GOAL s2 Et2s HS2')|].
  assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2) by (rewrite Ewsz2'; apply wrap32_id; clear - Hstr2 Hbs2 Sw2; lia).
  rewrite Ehave.
  pose proof (slide3_stage c0 s HC0 s2 _ HS2 eq_refl) as SL3. cbv zeta in SL3. destruct SL3 as (HS3 & Estrm3 & Ehave3 & Ews3).
  destruct (slide3_SINV s2 (2 * ds_w_size s2 - ds_strstart s2) HS2') as [Et3 HS3'].
  destruct (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2)) as [s3 have]. cbn [fst snd] in *.
  pose proof (SI_facts c0 s HC0 s3 HS3) as (_ & _ & _ & _ & _ & _ & _ & Hbs3 & _ & _ & Hstr3 & _ & _ & _ & _ & _ & _ & Hai3 & _).
  assert (Hfm : 0 <= fmin have (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3) /\ fmin have (cs_avail_in (ds_strm s3)) <= 2 * ds_w_size s3 - ds_strstart s3).
  { unfold fmin. rewrite Ehave3, Ews3. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) (2 * ds_w_size s2 - ds_strstart s3)) as [l|l]; clear - l Hai3 Hstr3 Hbs3 Ews3; lia. }
  pose proof (fillw_stage c0 s HC0 s3 (fmin have (cs_avail_in (ds_strm s3))) HS3 (proj1 Hfm) (proj2 Hfm)) as FW. cbv zeta in FW. destruct FW as (HS4 & _).
  destruct (fillw_SINV s3 (fmin have (cs_avail_in (ds_strm s3))) ltac:(clear - Hfm; lia) HS3') as [Et4 HS4'].
  assert (EX : exists x, x = st_fillw s3 (fmin have (cs_avail_in (ds_strm s3)))) by (eexists; reflexivity). destruct EX as [s4 Es4]. rewrite <- Es4 in *.
  pose proof (hw_stage c0 s HC0 s4 HS4) as (HS5 & _).
  pose proof (SINV_zk _ _ (zk_hw s4) HS4') as HS5'. destruct (zk_fields _ _ (zk_hw s4)) as (Et5 & _ & _).
  assert (EX : exists x, x = hw_st s4) by (eexists; reflexivity). destruct EX as [s5 Es5]. rewrite <- Es5 in *.
  pose proof (SINV_zk _ _ (zk_final s5 flush) HS5') as HSf. destruct (zk_fields _ _ (zk_final s5 flush)) as (Etf & _ & _).
  assert (EX : exists x, x = fst (st_final s5 flush)) by (eexists; reflexivity). destruct EX as [sf Esf]. rewrite <- Esf in *.
  apply (GOAL sf); [| exact HSf]. rewrite Etf, Et5, Et4, Et3. exact Et2s.
Qed.

(** K3's arm for stored: [QZ_ARM 0 deflate_stored] *)
Theorem stored_QZ : forall c0 s flush, BFPRE c0 s flush -> dmode s = 0 -> QZ s -> ds_last_flush s <> -2 ->
  ds_w_size s = 32768 -> ds_hash_size s = 32768 -> ds_lit_bufsize s = 16384 ->
  QZ (fst (deflate_stored s flush)) /\ (snd (deflate_stored s flush) = block_done -> ds_sym_next (fst (deflate_stored s flush)) = 0).
Proof.
  intros c0 s flush HPRE Hm Q Hlf _ _ _. pose proof HPRE as (_ & HDC & _). pose proof HDC as [[D X] V].
  destruct (qz_st _ Q Hm) as (Hpl & Hml & C0 & C1).
  pose proof (dx_st0 _ X Hm) as (_ & _ & _ & Hmt).
  assert (HS0 : SINV s) by (split; [pose proof (RefDeflSafeI1.dx_matches _ X); lia | exact (conj C0 C1)]).
  destruct (stored_zt c0 s flush HPRE Hm HS0) as [Et (_ & C0' & C1')].
  destruct (stored_bf_spec c0 s flush HPRE Hm) as [_ (HDC' & _)].
  pose proof HDC' as [[_ X'] _].
  destruct (zt_fields _ _ Et) as (Epl & Eml & Elv & Esy & Elf & _).
  assert (Em' : dmode (fst (deflate_stored s flush)) = 0) by (unfold dmode in *; rewrite Elv, Esy; exact Hm).
  pose proof (dx_st0 _ X' Em') as (_ & _ & Hsn' & _).
  pose proof (dx_notslow _ X' ltac:(rewrite Em'; lia)) as Hma'.
  split; [| intros _; exact Hsn'].
  constructor.
  - intros _. split; [rewrite Epl; exact Hpl|]. split; [rewrite Eml; exact Hml|]. split; [exact C0' | exact C1'].
  - intros M. exfalso. rewrite Em' in M. lia.
  - intros M. exfalso. rewrite Em' in M. lia.
  - left. split; [exact Hma' | exact Hsn'].
  - intros L. exfalso. rewrite Elf in L. exact (Hlf L).
Qed.
