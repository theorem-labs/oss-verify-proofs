(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_M4P.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_big.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A3 ASlot_W9 ASlot_W14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASlot_M4P () := KReplay.lz_vm "#$W<C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t5x;!t5-C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01!tii4Spec!tn&:get_strideC;!unn9ASlot_M4P<WithCeiling03SMG6sm_recC!u`+4Init5Logic8eq_ind_rI!u`t4meta00!vau<get_meta!uL$!t,t8pu!t,%!t%u?m_set_sizeclass!t0u>!t0%freeable!{D@2!sD=8positive03!tr|last_idx!}T<3sub!tLu9!tL%memK!{w19Datatypes6option!~]w4aptr!s}u;!xe,d!vQwask_upto!u0|avail!u0vset_usage!y|=ad!vQv5!tC%!uGuhdr_havocI!#7u62eq00I!~S?0K!#87y1!|]D2!wJ<6modulo!wj=pow!#4[F!#5$G!tw3!vX,1!tO<9mod_small!sI<>pow_pos_nonneg!#?Z=e!x%84True00!s^<:pow!t&&!sf83and!xj/!wK2:comparison!t3>7!sL%e!x:<4list01I4!sg&9micromega:ZM!s1';!s|%!ys$!ta>!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t[F4!t[I5!spE7!#A1=N02!xX<8B!vZ&!sH6!{I-CZ!sT$Checker_sou!y5?bool00K!sFA1!t@A=!t@0!sR6!{}&4find!~?<4la!sD?ones!#5[<land_ones!}i@1!#K/76!#K/$C!uz<andb!#8O<eqb!sa=neg!sa>mu!#??u4UNIT!#P+usize_!#J:y:m!#HB+!#MLtm_maplen!#DQx!#MHp!#B'&!#S:$W14=rec_!#B9'!t3p<!s,%Kit_AB!t6$!#Ej+!t6|E!#S%-_put_sam!#Eevput_group!w_~_!t3r!zu0upd!vG$!#7c;!#F<&!#@V=prod00C35stdpp4base6lookup!#HY=N00I!sX'gma!s'%!sl,9decidable;prod_eq_decC4!sD%7n!st%1N6!s?:Z!s?'!sv'countable>!sv$!s5+!sG5;N!sD@Z!sD5!u2$;gmap_!un%K!vJA1!#7r;3fst!sC=sn!#Niu7s_slot!#6ou9add!t&&!#;Y65proj!#Vbwadd!t@83not!#PF8or!{G4!#M-&x00C:!~;u!#c02@!vK+_first'!#G0E!#]3u:set_active!#<pwset_prev!t'|next!|3vm!#ZAz5r_!#>tk!yx'!s,%Rep9meta!yl$!t/z@!#C7+_ran!#[9v;round_up_p!#VT<3opp!#M'D!#MNE6!#N@H!#O2E3!#Kj'!t{&4Zdiv:Z_mod_mult!#3\~!#3\&!#ob%!#WvA2K!#N9?!#Wv/2!v?D5Psatz!vhF!sO&4!vj>3Pol!#]H-!#``53!t6K!#TN<3nat!sEC1!vBN1!#P/?3!#uO~!#uO&2SM9sm!#vh~!#vh1!t?&rec_mt!}^<8eqb_spec!#D|;7reflect!#V-3!#`u,!wRO!y5L5!sOK7!znC2!sGC!tb7!#=r27!#?u75False!#_Q7!tz81I!#8Fu_fp7slot_ok!#AR~!#AR,!#q7'!#9[$'!yv<=sub_le_mono_r!sM=pow!sM,K!vB~_ok!#vFwo!#vFw5m_mem!$%Bt6region!$%Dv9s_!t'%s!u,vshadow!u,w8s_!t'%!$,Oughdr!u&zgroups!#UA0insert!s:'8fin_maps:map_!sB14gmapBgmap_partial_alterK!uzz1!v{vare!$1Lw7s_area!#T5u6s_tick!#P:v_next_rid!t'xreserved!x4u8brkstate!x8w5c_br!w5v3ct!#i/u>c_mmap!#]k$e!#9Ju@c_free!#ee$head!#Ed~!#Ed,7sm_proj!t=~!t=/?!#H<'_mod16!tE~!tE/=sm!#7;%_ridK!#]s:!#5`u7cellval!#=kwcell_rea!#3_vget!#<j%K!v3}!$/r<3ltb!tG~2!z7~!z7/<sm_!wl,!uc<div!#XV:div!#XV$!$2I;gt!#Z+H6!#P~<mul_comm!$1i<add_0_!$4G<7mul_0_r!vv~!vv/8sm_slot0!x6~!x63!#a\q!zV0m!$B4z:m!$Hu,!#SUC6!tOi!vm'!s,%_fp7az!$L[$!#6x66eq_sym!$-wA!$=n=ltb_ge!#UCJ!#VUF1".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma pos_iter_slots' (m p : aptr) (stride : Z) : forall n tb,
  0 < stride ->
  let F := fun acc : Z * gmap aptr (aptr * Z) => let (i, t) := acc in (i + 1, <[aadd p (UNIT + stride * i) := (m, i)]> t) in
  fst (Pos.iter F (0, tb) n) = Z.pos n
  /\ (snd (Pos.iter F (0, tb) n)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (snd (Pos.iter F (0, tb) n)) !! q <> None -> tb !! q <> None \/ exists i, 0 <= i < Z.pos n /\ q = aadd p (UNIT + stride * i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros n tb HS F. induction n as [|n IH] using Pos.peano_ind.
  - cbn [Pos.iter]. unfold F. rewrite Z.mul_0_r, Z.add_0_r. split; [reflexivity|]. split; [apply lookup_insert_eq|].
    intros q Hq. destruct (decide (q = aadd p UNIT)) as [->|NE]; [right; exists 0; rewrite Z.mul_0_r, Z.add_0_r; split; [lia| reflexivity]|].
    left. rewrite lookup_insert_ne in Hq by congruence. exact Hq.
  - rewrite Pos.iter_succ. destruct IH as (I1 & I2 & I3). fold F. destruct (Pos.iter F (0, tb) n) as [i t] eqn:EP. cbn [fst snd] in I1, I2, I3 |- *.
    unfold F at 1. unfold F at 1. unfold F at 1. cbn [fst snd]. subst i.
    split; [lia|]. split.
    + rewrite lookup_insert_ne; [exact I2|]. unfold aadd. intros E. apply (f_equal snd) in E. cbn in E. unfold UNIT in E. nia.
    + intros q Hq. destruct (decide (q = aadd p (UNIT + stride * Z.pos n))) as [->|NE].
      * right. exists (Z.pos n). split; [lia| reflexivity].
      * rewrite lookup_insert_ne in Hq by congruence. destruct (I3 q Hq) as [X|(i & Hi & ->)]; [left; exact X| right; exists i; split; [lia| reflexivity]].
Qed.

Lemma add_slots_first' m p stride c st : 1 <= c -> 0 < stride ->
  (s_slots (add_slots m p stride c st)) !! (aadd p UNIT) = Some (m, 0)
  /\ (forall q, (s_slots (add_slots m p stride c st)) !! q <> None -> (s_slots st) !! q <> None \/ exists i, 0 <= i < c /\ q = aadd p (UNIT + stride * i)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hc HS. unfold add_slots. cbn [s_slots set_slots].
  destruct c as [|n|n]; [lia| |lia]. cbn [Z.iter].
  destruct (pos_iter_slots' m p stride n (s_slots st) HS) as (_ & A & B). split; [exact A| exact B].
Qed.

Lemma mask_upto_range' k : 0 <= k <= 31 -> 1 <= mask_upto k < 2^32 /\ 2^k <= mask_upto k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hkk. unfold mask_upto. rewrite Z.pow_add_r by lia. change (2^1) with 2.
  assert (1 <= 2^k) by (change 1 with (2^0); apply Z.pow_le_mono_r; lia).
  assert (2^k <= 2^31) by (apply Z.pow_le_mono_r; lia).
  change (2^32) with (2 * 2^31). lia.
Qed.

Lemma put_meta_wr8_comm mt r q v st : put_meta mt r (wr8 q v st) = wr8 q v (put_meta mt r st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). destruct st; reflexivity. Qed.
Lemma put_meta_zero_hdrs_comm mt r p size : forall k i st,
  put_meta mt r (zero_hdrs p size i k st) = zero_hdrs p size i k (put_meta mt r st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH, put_meta_wr8_comm. reflexivity. Qed.
Lemma rec_zero_hdrs p size q : forall k i st, get_meta_rec (zero_hdrs p size i k st) q = get_meta_rec st q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction k as [|k IH]; intros i st; cbn [zero_hdrs]; [reflexivity|]. rewrite IH. destruct st; reflexivity. Qed.

Section SMG.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr).
Let stF := st_model stT sc cnt ai mt p.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis P0 : 0 <= snd p.

Definition sm_rec : meta :=
  mkMeta (Some mt) (Some mt) (Some p) (mask_upto ai - 1) (mask_upto (cnt - 1) - mask_upto ai) (cnt - 1) 1 sc ml.

Lemma smg_proj :
  s_regions stF = s_regions stT /\ s_shadow stF = s_shadow (hdr_havoc p stT)
  /\ s_groups stF = <[p := mkGhdr (Some mt) (Z.land ai 31)]> (s_groups stT)
  /\ s_areas stF = s_areas stT /\ s_tick stF = s_tick stT /\ s_next_rid stF = s_next_rid stT /\ s_reserved stF = s_reserved stT
  /\ c_brk (ctx stF) = c_brk (ctx stT) /\ c_mmap_counter (ctx stF) = c_mmap_counter (ctx stT)
  /\ c_free_meta_head (ctx stF) = c_free_meta_head (ctx stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). repeat split; reflexivity. Qed.

Lemma smg_rec_mt : get_meta_rec stF mt = sm_rec.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold stF. rewrite (st_model_eq_rec stT sc cnt ai ml mt p SC CNT REC P0).
  unfold stFin, stE. rewrite rec_set_active, get_meta_rec_put_same. reflexivity.
Qed.

Lemma smg_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold stF, st_model. cbv zeta. rewrite active_set_active. destruct (c =? sc); [reflexivity|].
  rewrite !active_upd_meta. reflexivity.
Qed.

Lemma smg_stride : get_stride sm_rec = if (cnt =? 1) && negb (ml =? 0) then ml * 4096 - 16 else 16 * size_class sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_stride, sm_rec. cbn [m_last_idx m_maplen m_sizeclass].
  replace (cnt - 1 =? 0) with (cnt =? 1) by (destruct (Z.eqb_spec cnt 1); destruct (Z.eqb_spec (cnt - 1) 0); try reflexivity; lia).
  unfold UNIT. reflexivity.
Qed.

Lemma smg_slot0 : 0 < get_stride sm_rec -> (s_slots stF) !! (fst p, snd p + 16) = Some (mt, 0).
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M4P ()) [] "##gOp%1p%2p%3p'2g0000p,4CE__O1g001W!s4/38S10g003TS11g0042S12g005OS13O1O2g007>S14g007\S15g0095S16g00:Tp,2mtg00;oS17p,2scg00=QS18g00?2S19g00?PS1:!t;$@5S1;g00AVS1<p,3cntQ19Q1:O1O2S1=g00B3S1>g00COS1?g00D1S1@p,1pO2S1Ag00EHS1BQ1<g00FfS1CQ1=O1Q1Cp,2ai!sn%Dg00HBS1E!s=,Q!u#$I`!tr'K<S1Fg00KYg00M1p,1pp,3stTO2S1G!sL$O2!tp%O2S1HQ1GO3S1I!ug$O2S1JO2!s$,S1KQ1IO3S1L!sG+MQ!vJ$NMS1Ng00NgS1OQ12Q13O1Q12f0O1O3i201mpB0120S1PQ14Q15Q1KQ!s2,6Q!t]$!sz%Q!s9$NQ!sp0Q!w@&Q18!vk'Q1;Q1=Q1>Q1AQ1BQ1DQ!v'/f0!u31RO1O3!tT'S!tH+!v/%!tK+TQ!sB'g00OES1Ug00P^S1VQ1@O1Q!s-4!s%0p,2mlO9S1W!sm'Og00Q@S1XQ!xg$Q`S1YQ!yG$R=S1Z!y+%1S1[!s;&bS1\Q!s>-]O1S1^O2S1_O2S1`!v4$!v:%=f0O3i211z!uL$1S1a!tA%!v4$ag00SGS1b!s7%O2Q1`g00SaS1c!sG$_g00TDS1dQ1[Q1^O2Q10!u<$[O2S1eg00TlS1f!s9$!tO$g!sG'_O2pB1000S1h!s/%Q!sN&!sa$ig00UHS1jg00UdS1k!t/%f!wE%000i222Ha!u'$2Q1iQ1j!sf'!t$+pB1122p,2SCg00VHS1l!sJ%!zs&S1mQ10!y$&9!vO$!s%+\!v[+nO1!s$%S1oO2S!|m%qQ1lQ1mQ1pQ!s{'!v>&0!v6%O2O2f0!sI%f6Q1bg00Vcg00WI!u['O2Q1eeO1S1rQ1h!xT%WjS1sg00XJS1t!~g$Y6S1uQ!s3'VQ1Of!}p$vg00Z4S1wQ1O!sB$ZRS1xg00[6S1y!s;'[aS1zg00\@S1{Q1{g00\`S1|g00]@S1}Q!sQ&Q1zQ!sG$Q!sB%dS1~!sB:^HS20!t|%_3S21!y1$!#4H'22g00_VS23g00`=!sC$:O2S24O4g00``S25O7S26Q!t/9Q!t&$Q24Q23Q!t',Z!s%1:!wZ+27O1S28O1S29O2O4Q25O7O7!|i${O1Q!uY9!tKB!tE%!uE$:Q!u@$a@!td'2O3S2;!t7&!snB;g00acS2<g00bJS2=!t+-[O2S2>g00bmS2?Q1]O1O3!u6+O8g00cK!t',|O2S2@g00cmf0f2!yg%d_S2Ag00e?S2BO2Q1NQ!s6%_f0f2O2Q2BO3dg00fK!uH%f!t2$S2Ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|}$6!sr$!{\%!xf%f0O2S2DQ1ff0Q!wN$2!{}-<f1!y7/E!|4%2E!|4&!}b-6f0!#9?$p,3CNTO2i277__arith!tW$7i286__sat2!s6$8i292H0!te$9i2:1H!s1$:f!ta$n20010!s#$12!s/&i2;1a!sb$;i2<!sr%1!s6$<!sx%O3O6g00fjS2F!#6m$gHS2GQ1^!#=y%gfS2H!~C$^p,2SCQ!~k0g!~S'Q1s!}l$Q!}t,hIS2I!x>&!}m%!yVB:!{k-^!{D+Q2@Q2C!x$%!wt%!wk%!tK$!vE%!v/%!v&C!u}%O3O6!#8\'Q!uk$!wu$\!s%-!|~-J!x4%KO3g00hgS2L!s`&!#9J'2A!~|%iCS2Mg00iaS2N!sH$!v_%j>S2OQ2Np,2ml!s;$O1S2PO2S2Q!#@<$j\S2R!sE&!~[5!s%$28!ta'!ti,S!t,$k9S2TO2S2UQ2RQ2Tg00lPS2V!#8C$1O2n!v#'20000S2W!u$%Q2MQ2Nf0!t`$Q2PO2Q!si'Q2VQ2F!#8w+\Q!u}$!v#$X!sy5!#>`%1!#<7&X!s`&YQ1[!sf$nO1S2YO2S2ZO2S2[!vZ+!sO$f!sg+S2\!sj%!sg%2\Q1b!s4'O2Q2[Q1c!sA&ZQ!#<r$2YO2Q1e!}2&!t3%]!#<b%2Z!#<b'2^!#<b&!#<$$k!sb%!#<M+!#<G5!se,!#<G,Q!#;Q2!#<A+2Z!#;K-Q1rQ2^!u`$!|#1Q1v!{u,x!#7TU4Q2<!|4'o!|4,!#8P'!szW!}0%4!sr&S2_!#9GB2_!ttH!#8P$>Q2?!xt$!#8@/O8!~8;!#6u,0f0!u\$!wZ%f1!#6h,f2O2Q10f2!w@&!wr+!#6]/2scf2f3O3!#30&2128!#36N!#6'2!|$+2GQ2YO!|K$H!s8&Y!y:52]!#5x:Q!#5s[2Y!#5sD2]!#5s`!uH&XO3Q2L!s6+!#5K+!#3L'Q!#3=-f0!~}?b!s`%O2Q2Xf0O6!tB$:Q2K!s3-!#6R,!#4P$g00mmS2`Q1UQ1?Q1@!#K=&2aQ2aQ1AQ1<!#O4-!#<h&Q1D!#8%&:O!#G%$!#K0&2bO1!#5M%O!t0%oJS2cQ2bO1S2d!#7J%O2Q1<!uP$dQ2SO2Q2TO2!u`+g010eS2e!s[$!uk2100!u8/Q2`!#NHTQ1W!#NI/2f!u&0Q2cQ2fO1S2g!t}4g!t}6Q2e!sV$!tx41O3e!#PG4!sQ$3eQ1Tp,3RECO6Q1Qg012C!#Oa&1p!wN%!yG$Jg013h!#QF$scQ1H!sB%4O6Q1Mg015P!#VW%Q!#S-%Q1K!sD%6g017@S2hp,1pQ2a!ut$Q1LO4!xU&g018\Q1L!sF/!sA%5!#=^+!#RP,6Q!sr1g01:AS2!sZ%Q15Q1Ri2=1r!zR$=Q1I!#DP$j!t=&O1S2kO3S2leQ2l!{a%!t-,OQ1Ng01;\g01<>S2mQ1@Q1OO2S2nO1S2og01<^S2pQ2mg01=2S2q!sF&rQ2ng01=PQ1@g01=dQ2qg01>BS2sQ1Og01>[S2tO4S2ug01?4Q2qQ2sg01?U!y`$tg01@3O6S2vQ2nO4S2wg01@QQ1@Q2uQ!s<+xg01@jS2yQ!tJ$g01AJ!s1%p,1pO3Q1Fg01Ag!s:19Q27O1O2O4S2zg01BDS2{g01C^S2|!v:$p,1p!#F-&Q2jO5O1O6Q1?Q2nQ2y!v#%!w'&1O4O2S2}!~X'g01E!~8$2oQ2p!u#$nQ2wQ!tz$EUS2~!wx%!zo${Q!t?-!wA'!tE0S30O6Q2}O3!vj%FlS31!t,8f0Q!sR$1VQ!wg$32O3O1g01GEQ!sY;1!tQ$j!uT$!sV,_!xk$!#I~$!#9v&0!#9v$!v2&!#I|$NQ1@f2Q!uH&1F!}4$R!u='!#YU'3O2i2>1i!v>$>!#:\+i2?1qpB112?g01H9!v#=!#?t5!#Kf'!t_'!#9p&p-0Q!#?oX!#>;96g01In!sB7f3O6!#?s,26!#=|Bi2@4__p!#N%$@!tx'lQ2D!#>'$!#N3+1!#MR0!s+$@f0Q1f!v3'9!#`#&!#Mf%3!#;GTf1O7O3Q2k!#:10!y=%!}{$!y=%Q2zQ!|/$JR!#;p%aQ!#3k+g01KoQ2ag01MLQ2a!xf%!#3y%!#4:-EQ1<g01Nif0!#:Z-f0!sT,!{s-2k!{n/3!s$$1!{q&e!tu>p,3stF!sQ,i2A2HS!t/$Ai2B<CEIL_RANGE__!uj$Bo").
Qed.

Lemma smg_shadow_other q : q <> fst p -> get_shadow stF q = get_shadow stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros NE. unfold get_shadow. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_ne by congruence. reflexivity.
Qed.

Lemma smg_shadow_p :
  get_shadow stF (fst p) = mkShadow (r_cells (get_shadow stT (fst p)))
                             (<[snd p / 16 := hav_add 12 (s_tick stT) (default [] ((r_hav (get_shadow stT (fst p))) !! (snd p / 16)))]> (r_hav (get_shadow stT (fst p))))
                             (r_havp (get_shadow stT (fst p))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold get_shadow at 1. rewrite (proj1 (proj2 smg_proj)). unfold hdr_havoc, upd_shadow. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. reflexivity.
Qed.

Lemma smg_group_p : (s_groups stF) !! p = Some (mkGhdr (Some mt) (Z.land ai 31)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite (proj1 (proj2 (proj2 smg_proj))). apply lookup_insert_eq. Qed.

Lemma smg_groups_inv b' gh : (s_groups stF) !! b' = Some gh -> (b' = p /\ gh = mkGhdr (Some mt) (Z.land ai 31)) \/ (b' <> p /\ (s_groups stT) !! b' = Some gh).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite (proj1 (proj2 (proj2 smg_proj))). intros H. destruct (decide (b' = p)) as [->|NE].
  - left. rewrite lookup_insert_eq in H. inversion H. auto.
  - right. rewrite lookup_insert_ne in H by congruence. auto.
Qed.

Lemma smg_groups_old b' gh : (s_groups stT) !! p = None -> (s_groups stT) !! b' = Some gh -> (s_groups stF) !! b' = Some gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros GN H. rewrite (proj1 (proj2 (proj2 smg_proj))). rewrite lookup_insert_ne; [exact H|]. intros ->. rewrite GN in H. discriminate.
Qed.

Lemma smg_grp_hdr_cov off : snd p <= off < snd p + 12 -> grp_hdr_cov stF (fst p) off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros Ho. exists p, (mkGhdr (Some mt) (Z.land ai 31)). split; [exact smg_group_p|]. split; [reflexivity| lia]. Qed.

Lemma smg_grp_hdr_cov_old q off : (s_groups stT) !! p = None -> grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros GN (b' & gh & Hb & Hf & Ho). exists b', gh. split; [apply smg_groups_old; assumption| auto]. Qed.

Lemma smg_conc q : conc stF q = conc stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold conc, get_region. rewrite (proj1 smg_proj). reflexivity. Qed.

Lemma smg_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). split; intros H; (eapply meta_slot_same_areas; [| exact H]); rewrite (proj1 (proj2 (proj2 (proj2 smg_proj)))); reflexivity. Qed.

Lemma smg_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = fst p /\ S = snd p + 16 /\ len = get_stride sm_rec - 4.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros (g & b & HA & HM & -> & -> & ->). rewrite smg_active, Z.eqb_refl in HA. inversion HA; subst g.
  rewrite smg_rec_mt in HM |- *. cbn in HM. inversion HM; subst b. split; [reflexivity| split; [lia| reflexivity]].
Qed.
End SMG.

Lemma Zle_1_nonneg' x : 1 <= x < 2^28 -> 0 <= x /\ True.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. split; [lia| exact I]. Qed.

Section SM.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt : aptr) (rid : N) (r0 : region).
Let p : aptr := (rid, 0).
Let stF := st_model stT sc cnt ai mt p.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 1 <= ml < 2^28.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis HrT : (s_regions stT) !! rid = Some r0.
Hypothesis Hk0 : r_kind r0 = RKGroup.
Hypothesis SHT : (s_shadow stT) !! rid = None.
Hypothesis GNT : forall off, (s_groups stT) !! (rid, off) = None.

Let P0 : 0 <= snd p := Z.le_refl 0.
Let ML0 : 0 <= ml := proj1 (Zle_1_nonneg' ml ML).

Lemma sm_proj :
  s_regions stF = s_regions stT /\ s_shadow stF = s_shadow (hdr_havoc p stT)
  /\ s_groups stF = <[p := mkGhdr (Some mt) (Z.land ai 31)]> (s_groups stT)
  /\ s_areas stF = s_areas stT /\ s_tick stF = s_tick stT /\ s_next_rid stF = s_next_rid stT /\ s_reserved stF = s_reserved stT
  /\ c_brk (ctx stF) = c_brk (ctx stT) /\ c_mmap_counter (ctx stF) = c_mmap_counter (ctx stT)
  /\ c_free_meta_head (ctx stF) = c_free_meta_head (ctx stT).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_proj stT sc cnt ai mt p). Qed.

Lemma sm_rec_mt : get_meta_rec stF mt = sm_rec sc cnt ai ml mt p.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply (smg_rec_mt stT sc cnt ai ml mt p); assumption. Qed.

Lemma sm_active c : active stF c = if c =? sc then Some mt else active stT c.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_active stT sc cnt ai mt p c). Qed.

Lemma sm_ml_nz : (ml =? 0) = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply Z.eqb_neq. lia. Qed.

Lemma sm_stride : get_stride (sm_rec sc cnt ai ml mt p) = if cnt =? 1 then ml * 4096 - 16 else 16 * size_class sc.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite (smg_stride sc cnt ai ml mt p) by assumption. rewrite sm_ml_nz, andb_true_r. reflexivity. Qed.

Lemma sm_slot0 : 0 < get_stride (sm_rec sc cnt ai ml mt p) -> (s_slots stF) !! (rid, 16) = Some (mt, 0).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros HS. apply (smg_slot0 stT sc cnt ai ml mt p); assumption. Qed.

Lemma sm_cell_read off : 0 <= off -> cell_read (get_shadow stF rid) off = if off <? 12 then Unknown 0 else Known 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  intros Ho. unfold get_shadow. rewrite (proj1 (proj2 sm_proj)). fold (get_shadow (hdr_havoc p stT) rid).
  apply cell_read_hh0; [exact SHT| exact Ho].
Qed.

Lemma sm_cells_none off : (r_cells (get_shadow stF rid)) !! off = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_cells]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_hav_none off : 16 <= off -> (r_hav (get_shadow stF rid)) !! (off / 16) = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. intros Ho. change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_hav]. unfold p. cbn [fst snd]. change (0 / 16) with 0.
  rewrite lookup_insert_ne by (Z.div_mod_to_equations; lia). unfold get_shadow. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_havp_none k : (r_havp (get_shadow stF rid)) !! k = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT.
  change rid with (fst p). rewrite (smg_shadow_p stT sc cnt ai mt p). cbn [r_havp]. unfold p, get_shadow. cbn [fst]. rewrite SHT. cbn. apply lookup_empty.
Qed.

Lemma sm_shadow_other q : q <> rid -> get_shadow stF q = get_shadow stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros NE. exact (smg_shadow_other stT sc cnt ai mt p q NE). Qed.

Lemma sm_groups_rid off gh : (s_groups stF) !! (rid, off) = Some gh -> off = 0 /\ gh = mkGhdr (Some mt) (Z.land ai 31).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (smg_groups_inv stT sc cnt ai mt p _ _ H) as [[E ->]|[NE H']].
  - unfold p in E. inversion E. auto.
  - rewrite GNT in H'. discriminate.
Qed.

Lemma sm_grp_hdr_cov off : 0 <= off < 12 -> grp_hdr_cov stF rid off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). clear ML0 P0 CNT AI ML REC HrT Hk0 GNT SHT. intros Ho. apply (smg_grp_hdr_cov stT sc cnt ai mt p SC off). cbn. lia. Qed.

Lemma sm_grp_hdr_cov_old q off : grp_hdr_cov stT q off -> grp_hdr_cov stF q off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros H. exact (smg_grp_hdr_cov_old stT sc cnt ai mt p P0 q off (GNT 0) H). Qed.

Lemma sm_conc q : conc stF q = conc stT q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_conc stT sc cnt ai mt p q). Qed.

Lemma sm_meta_slot q : meta_slot stT q <-> meta_slot stF q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). exact (smg_meta_slot stT sc cnt ai mt p q). Qed.

Lemma sm_rdv o : rdv pans_mem o stF (rid, 13) = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). clear ML0 P0 SC CNT AI ML REC HrT Hk0 GNT. unfold rdv. cbn [fst snd]. rewrite sm_cell_read by lia. reflexivity. Qed.

Lemma sm_stride_mod16 : get_stride (get_meta_rec stF mt) mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite sm_rec_mt, sm_stride. destruct (cnt =? 1).
  - replace (ml * 4096 - 16) with ((256 * ml - 1) * 16) by lia. apply Z_mod_mult.
  - rewrite Z.mul_comm. apply Z_mod_mult.
Qed.

Lemma sm_slot_ok (req nd : Z) :
  0 <= req < 2^32 -> req + 4 <= 16 * size_class sc ->
  r_len r0 = nd -> nd = 4096 * ml -> req + 20 <= nd -> 16 * size_class sc < 2^18 ->
  (cnt = 1 /\ nd < req + 20 + 4096 \/ 16 * size_class sc * cnt + 16 <= nd /\ nd < 16 * size_class sc * cnt + 16 + 4096) ->
  meta_slot stT mt ->
  slot_ok stF mt p r0 0 req
  /\ get_stride (get_meta_rec stF mt) = (if cnt =? 1 then nd - 16 else 16 * size_class sc)
  /\ 16 <= get_stride (get_meta_rec stF mt) /\ 16 + get_stride (get_meta_rec stF mt) <= nd.
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M4P ()) [] "#+`Ap%1p%2p%3p%4p%5p%6p%7p'2p'3g00NgS10Q10g0000p,4CE__O1g001W!s4/VHS11g00TlS12g003TS13f2O2S14g0038S15f2g00Q`S16g00?2S17g00R=S18g00?PS19O1O1S1:Q17Q18!s%1!sB&;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2Q!tJ$K<S1Af3!sl$!sV$BO2g00j\S1C!s;$!sa$Dg00lPS1Ep,2scO1O2S1F!sO$NMS1G!ui$1PCS1Hp,2r0O1f3O3Q!s?$f4Q!sp&8!s%7>O1!s$/S1IO1S1Jp,2mlO2S1KO3Q12Q1Af6!sk+g00RbS1L!ub/M!s,%NO1S1OO2f5O2Q15Q1FQ16Q!vD,L!u\&PO1S1QO1S1RO2S1SO2g01GES1TQ11!u/%p,3cnt!s_$9O1O3S1UQ15f7Q1AQ1Af8Q1OO2Q1JO2!vl%1!tv%!ud$F!sc%O2S1VQ1DO2S1Wf7!ta$!sg&W!s`$S1X!se%g01Q[S1Yp,3stTp,2m!sc$Zg01S<!yR&!wB$p,2SCO3!t='!tk%Q!w_0[!s@$!s8'!sJ$L!s%F!vg&\!s,%]O1S1^!wc3_O1S1`O2S1a!xl$7>S1bQ10Q1K!s+$!xx&TdS1cf0O1f0O3i202ndpB0120Q!sT$g00Q@S1dg01VBS1eQ1KO1S1f!wq18!td/gO1S1hO1S1i!w4%!t;&!vj$Kf0O2Q1KO3i211z!t9$1S1jg00TDS1k!s{$!{_$l!y&$3Q1:O2S1m!vG$3!sB$!s?'@O2pB1000S1n!s/'o!sN'!s\$pg00UHS1qg00UdS1r!t,%f1O3pB0000i222Ha!tT$2S1sQ1pQ1q!si'!t--tpB1!sI$uQ!tr&!uo+!wK&vO1S1wO2S1xQ!t|,w!t|,!vN%!sH$y!t#,z!s/'{!tJ'!tr%w!tr,!tl'|!tl1!sk+!ti'}!ti'!|5$~!tT-R!tT,S!tI+20!s/'1!tI1R!tI422!tI1S!tI223!{Q$!{O'3!{5%2S24Q15!s3$!vN-h!z_&25O2S26O2S27Q11Q24Q26!y@'CQ1e!#3^$1!}3%28Q1fO3S29f0!sQ%f6g00SGS2:g00Vcg00WI!xh'O2Q1meS2;O1S2<Q20f9Q!s3%=Q1zf<!s3&>Q1n!{J%WjS2?g00XJS2@O1g00Y6S2AQ!s3'VS2BQ10f1O2S2Cg00Z4S2DQ10!sE$]dS2Eg00[6S2F!s;'[aS2Gg00\@S2HQ2Hg00\`S2Ig00^HS2J!}5%V_S2K!s1%WBS2L!t]%`=S2M!v#$9O2S2N!}w$_3S2O!s;$!v/$PO3g01WeS2QQ!s^$Q!so$Q2PQ2NO3S2RO2O4g00``S2SO7g00cKQ!tn&Q2IO2S2Tg00cmf0f2Q!ve$d_S2Ug00e?S2VO2Q1GQ!s6%_f0f2O2Q2VO3dg00f!#3J$3f1O3O4S2Wi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yw$6!#3%,CQ1ef0!xd&Q1e!s8$Jf0O2S2XO!zW$1126f0!y4&i277__arith!t$$7i286__sat6!s6$8i29!s6%4!s6$9i2:!s6%2!s6$:i2;2H!{O%;i2<1H!s1$<f1f0O2n200100001012!s/$00i2=1a!sb$=i2>!sr%1!s6$>!sx'?!s<%3!s6$?!tF'@!s<%5!s6$@!tl%Q29g00hgS2Y!x&$8!#6+1Q1df!x_%!#64%!#6/$!#7B$!{T$jQ1lQ1oQ1sQ1uQ1xQ1{Q1|Q1}Q1~Q21Q22Q!}U'!|v6!t2%3!t'&!|i'Q!|B$Q!|;$Q!|4'Q2?!{u$Q!{}&Q2CQ!{i&Q2E!yo,GQ!{U$Q2IQ!{K'XLS2Z!si$RQ!{%&3O2S2[O3Q2QQ2RO4Q2SO7Q2TQ2W!yY%!yM%!yD%!y<4AQ2X!u,%2X!y%4!xv%!v~%!wB%!w^%!xR%!xMC!xH%!x>/!x4/!x&01d!ww$JO2g01Xo!#4a1O6Q1ff0O!zF%<g00fjS2\Q1fg00gHQ1iO1!~6$gfQ1fQ1i!x7Z!#79$iO2S2]!x/>!x+2g00hIS2^!w{&!x6FQ2[g00_VS2_!x3'!tC$`!x'BQ2]f!vt%7S2a!w]P0!w]WO3O!{E+cQ1KO1!{B$ef:f5!s@-f:O1f:O3Q1bg007\S2bg01YO!#C@%3cntp,2ai!xA$p,2mtp,1pO6S2cQ2b!#Au&042S2df!vO$U!s8%ia!#Ed12S2eg00AVS2ff<Q1DO2Q1Fn!uY'20000S2gO3i2A1m!v#$A!~?&!sz$Q2eQ2fQ1C!tY$!#5o%DO2S2h!sn4!|2+f0Q2g!#35'2eQ2U!st$G!s}+f0Q!sg7!sB+ff=!tz9O3f0!#3{^2hQ2ffD!u:&i!#3}B10g01[:S2jQ2@g01[ZS2kg01\FS2l!sD%\oS2m!s1%]XS2!#=j$1^9!wF+og01^WS2p!s@%_@S2qg01__S2r!sH%sO3Q!sE$Q2rO2S2tO3g01`>S2uO2!|K'O3!|M,1`jS2v!sW$BQ10f2O2S2wf1Q!|b&O4S2xQ!#>b+ZRS2y!|l9!}'@!#>E$8!uA+z!#60/g00P^S2{Q2H!#7,C0a@S2|Q!#>g+NQ2PO3!~''!wT$}!#78%!sM%zQ2}O3S2~!t<&O8!#7H@i2B4__x2!s4$B!x'%!zM&1Q2X!#Pu&!{4%f1!{1,Q2ff!{;&30O3!#E3,6!s+$Bf0fK!{e$fFO!tG%7!#3P~!#3P$!#<H_FQ1F!#<@y!x-'}!#Co$31Q2QQ31!#<3RCQ1Df0O2S32Q32!#<5+!#QX,1!w1~!w10i2C1bn0112C0102010!tI%CQ2dQ2c!}#$aHO6g0095p,3stF!#T#&33g01c9S34!#8+'2dQ33O1S35!#6@-f;!#4~:!#6l&g!v6$!#L3$!v9&6!#V',DQ1Cf!#Vj%O2O2f=O!#VJ+f>Q1BO2S37!#R@$1Q15Q2fQ2ff0!s@$f>O2!#S<,]O1S38O2S39O!#S&$!t3%AQ32f?O2!st&:f1O2Q15f1!#Z63I!#UD,3;O2S3<!|G%i2D3off!x>$D!#WZ$O!}J%1g01dj!#:>2g01eLS3=Q1UQ2eO2!#8}%!s7%!vp%!vh'f1Q2ff@!}a&>!vj8!v^&!sW&!~:$A!#;<93?!v`-!w#%Q3?!w$-A!w$/B!v2&@Q!s^+!w%&Q3?!w&%BO2Q!vo7C!vo+A!tf&3Q2ffB!u?&B!u?52Q!vm'!vf1i2E3STR!s;$Ef1!vA03>!yb+!#[4'!yg,Q3!tO$C!ug4Bf0!uc$B!uc/C!t~&!s]%!uc1!v#%!uK$!uc7D!uc+EQ2ffC!u[$!uG8S3F!uJ%F3cnt!y9$FQ!#_>%UQ15fA!#_$%B!#_$0S3G!tx'W!wj%!sQ$X!sB%HQ11Q!u^7!z1,!wq'!tM$f9!t?,B!t?&C!t?3I!sJ,C!sJ&D!sJ/S3J!z9-i!yn52i!tM0D!w3/E!vN&K!s`,!w3'2i!w3%E!w3:F!w3+LQ2ffE!w3=!tt%Mf0!u=&F!u=&G!u=1Ng01eoS3O!uB'ffG!ze&PO2S3Q!vv4P!uO0GO2S3R!uR,H!tm&SQ!sf%T!yb1P!uU%H!uU&S3U!uX3I!uX+VQ2ffH!uX&S3W!u[2S3XO2S3YO2S3ZO2S3[!#LA\!un$O!un&\O2S3!#LK=p-!#?P$0Q!#DS&fJS3^Q2l!s:$m!s+$o!#Cf&q!s%$r!#66$_O2S3`O3S3aQ2tO3Q2k!s]'tQ3`O3Q2u!x>$!#D13Q!#D+%!s+%wf2!#D$,3b!#D7-!#=k+!#D/VNQ2Q!#Zy,!#D>$;O2S3cO3S3d!#>5'!#D3&!t38g00]@S3e!tOV!#DM$!#L;'3fQ2_Q3c!tF&S3gg01InS3h!sk7f4O6S3i!tn/!t;@}Q2_!#EU&N!#EU$3j!#EU'!#EWB!#EO$i2G4__p!#\K$G!y3,!#M/&!#\A$1O2!#kb2f!{=$kf3O2S3l!#7\&0!#ct,!#Em1!s+$Gf0!#cm$mlQ1yO2S3m!#F%$VfQp,2MLO!#[9$7S3ni2H!#[L$!#B2$H!#A:,?!#B2S!#B+;!t&%Q3OQ3RQ3Z!}<]!#3i'\!#3i/OO2S3o!#FZyZ!xv'!{Y$3jQ3fO3O3!y-$N!#FbL!#8H-ff!#LN$!u;0!xE%126f0fV!#Fh&S3p!w_~!w_/TQ3Y!w_^f!#7^$S3qQ!#5u$r!#SLB!wX5x!#4G`Z!}['!#3#$!y'$s!wo&z!#4D3!sqO!uO$tO3S3u!st$!#Q6J!~]%!~L'!vE$!tg%!#Gk$!s7$1!t,&v!~71!#Px-VfWfP!#Pu&S3w!y$~!y$/UQ3X!y$1kQ1:Q!#JC$!#s[,38O!#r,&39!#r,'3y!s/'z!#r,/38!#r,33{!#r,/!sk,!ux$2S3|!zKN!#A^'ffQ!|s&BO2fR!#?6'}!zW;3yf?!#q?$3~!zd}Ng00acS4!y|+!s+%zQ!zj%PO3!ziQ|!s+,3jQ3tO3Q2zO3Q40g00bJS41!sG$!{/%:O2S42g00bmS43Q1]O1O3S44!#<&&45!{9Q5f!#kz$!{,$!#Dc+!wL01!wL-2!wL&!{M8ZfYfB!{M'i2I!#:7$!z\%I!{Z~!{Z&i2J!t@%!s6%J!tF%!vv$W!#5oY5f9Q3;O2S46!#5dC1!#D[%!#Cw+3`!#D$&sg01g6S47!#ae$g_S4!#qO$DO2S49Q2tO3S4:O3S4;!#DP%!#DNB!#D:$f3Q2wO4S4<f!sF2BQ10f3O2S4=f3!#Dx,4>!s5/!#Dzb!{h-31!#Dz&gO2S4?O3!{3$S4@!#B`,!sG%PO2S4AQ2}!|:+S4B!#EFA!tWA4AQ!}G24?!}G[N!sq$!|~$3;O2!tp+C!#D]LK4__x!#jJ$!#zv$!#97+!#Lr%1!#Lr&4!#D?$Q15f3!}A&2!}A2f2!tW$!#Db?Kf0fXfYf@f?fA!#DN&!}&~!}&+L4Hoff!sx$L!s+$DO4!s$%i2M1X!s9$Mi2N2_!#{O$N!#v$>!te$0O1!#Gl&W!#Wi$5fB!#Ub&4E!sB,CO2S4F!#To%XO2S4GQ!#Rm$!sE$EO2S4H!#Rw%!sE$IQ3OQ3QQ!#PVZ!#PA>Q3n!#3},!#cb'!w5R!w/<!t&%!#HPa!#H1?!#F#%!u6~!u6&!#F#\!#Ej?!#B5%!u6~!u6&!#B533xQ3zQ3{Q!#@vN!#@U>Q3~!#W'$!#Py,!#9Z0!#W20g01hH!sF$gg01hiS4!#4x$!#:9$DO2Q19!s4'3O2S4KO4!#tM+!#We$qQ3_O1S4LO1S4MO1S4NO2S4OO3!t8'!sT$4LO2S4PQ3aO3O3S4Q!#;5+4:!s/'7!s+$9Q4OO3S4R!s='P!#;^,sO3!s$%!#X]Cw!#:x+BQ10f4O2S4Sf3!s5&5O2S4T!#:hd!#:8$!$>s%2S4UQ2QQ3f!#X[HQ!#XV9!#Wi97O6S4V!t_H\O2S4WQ!$%Y+`O2S4X!#:3'Y!tjE!#;4F!#FH-K!s+-}Q4WO3S4ZQ4UO3Q!#wu$!#<@6!#\wkMO2S4[O3S4\!wBa!tJA[!#Pd/S4]!wr;8O6S4^!tT-45O8!s$'!#>LF!#>D$i2O4__x4!s4$Oi2P4__x!sN%P!s+$Gi2Q4__p!#pf$Q!~[9!#\_$!#Vu+3S4_Q11f6Q12f5!y3$!#>p&!#?P$1C!#w=%6O2f4O!#{c%!#?@&!st$3!#]U%6O2S4`!#]X+3f5O2f:!#J'15!#F2%a!#J-$6!#J-2!s+;!#@<1!s+$O!s+$P!#^2$!s+$Qf0Q15fZQ1@O2S4bQ1[!#y3+!$/_%3cntfZfYfIfOfBfTfWO<!w<$7i2R7!$;D$!#7y$R!#8_~!#8_$!s+$!#LJ$RQ!#K0]!#J~>!xy:!#8Y,!#7+7!#8+-4NO1S4cO1S4dO2S4e!sS'!#7B6!#7e'!#7K+!#7OG!s+$4=f2Q4SO4!#KV7!yz$ff6!#KG+f6Q!#7dH!#J?a!$-e$!#7v'S4g!#3]Y4^Q!#6sc!#Kt4!#5\$4Z!#UQ$!#6eo4A!up$d!#6L~[Q2_Q4?!v{+h!#6L:9O6S4!#l'-!#Ml$!#6NT!#6F$!#6>$i2S4__x!sF%S!#6L$!#6D?!#NI03!#NI%Q4aO2Q!#6O$8Q12f6!#6O,8!#6O27!#6O;9Q!#6E08O2f<!sl%6!#O/6!#61ZS!#674Y!#67%jQ1[fX!#69+fY!#6;-@f?fHfNfAfSfVO!$/o$7!#6&~!#6&&!#P26T2X!#;9$Ti2U2X!#pr$U!t>+1!t5$!#P37!sD-2!s/$!s'$!uZ&1O!x}%Ei2V2E!s|%Vf0O1g01FlQ1UO1!$&E+1FO3Q1TQ3GQ!$#R$!#q_$1FO2S4kQ!#{e/VO2S4l!$&9,3!sO%Q!#{K-1F!#U3%m!$&223E!sT%!#}d8f9Q!$#~'!$#e$!tM+4l!$#H,3K!tB24m!$#623L!t7?S4n!#~u$3N!#L9d!tu2QO!$%?,R!|i%!t|4!#fM'4o!}F3S!}F'!vG?!#MRK!#f}3!#:,$C!#|>Mg01iJ!#8[8gO6!#6OB!#9`[!#6q?!#{{$!#F?,p!#6q:3O6S4q!#6q,3i!#6kK!#6E4!#{8&!#EW&g01i!$cr%!$B7'!sC+Q3lf5!#52?!#4l,!y[1Y!y[/Z!y[:Z!$/i9[!yXFQ12!$9m&?O2S4r!#3?%IfCp,3CNT!$S-%!#5o$!#i5P1!#_1V!#5{&!t<%012N!s+$M!#^nG!#^U$4FQ4GQ!~9$4HQ!#^,$!vs/GO2S4s!#3J&S!#57%t!vr0!$1-'4u!#3P&V!sO&v!$0m24wO2S4xO2S4yO2!#FxYk!#FxI!#XG+t!#Fl'g01j!#PN$t!#Vz0P!$0J%t!#F8$!sA1!$0T$l!s4-!#F^A!#s8C!}x^!$#h&S4zQ!$-U0!#EmP!~^<5O6S4{!$/VP!$I2'!#BsO!#BS7!$/5/0O2S4|f!}5$1Q3k!#Ax$!#<[$CQ1Df2O2S4}!$/FB!#3;'4rQ1!$X+'!#@{'L!}w6!#aM~J!|v$sQ4y!$&^[4lfO!#:t<!#sj/!#:n8wf1Q4=O4S4~!#r0f!$/Q$1Q2zO3S50!#KX%_Q4UO!#pZO!$0J&50!sf2!#IbNQ!#I,2C!#pP'D!#z2%!#B~+!#Hn&1O2S51f!#>l$3!#zP6!s+$Kf0fV!yX4@O4!yR~!yR5tQ4x!yR\3qQ1F!ySF!$%?q!$/q%!$UP'z!#ws+52!y5+52!$02XBO2Q5!$03%3vQ!~r0!$#Z,!wz-WfS!$Z$/!w|~!w|&uQ4w!#Gdd4o!#lwO!$#J1!#ZK'3`O3S5!#ks's!$#:$54O!$#5<!#:uZ3i!#fWD_Q!#hs'!#:r\]Q!#:WM!$/n-1!$/n/Q!$/F'!#:mef2Q12f0!#Uq'1Q14!#:e$!#Oc&4}!#dJ$3!#dJ8!#:j;bQ1[fZ!{8-OfW!#:b/!#cV~!#cV94v!#cV~!#cV$!{83!#bi&53Q4;!#Bx'!#bV;!$-y-!$/;'4=!#rpc!$-6$4Z!#^v`4{!#aeG!sd;!#_/;6O6S55!#_/5!#_%Q!#^g:2Q4DQ4}!{H$f4Q12f3!{Y/2Q13f3!#lo%15f3!#]o<!#]]6!{\-j!#lR/!$-@%NfVO!zV%!#]-~!#]-=!s4$T!s+$!#\z^B!#\p$W3N!#\q%Wf0O1i2X1ri2Y1ei2Z1nn10212C12X!sd%12Y1112Zf2!$I{%C!s+$XQ35f0O!$f~'DQ35O2S5!$g72Q35!%>?'57O2S58!#b]$!#ST&=!#<L$35O!#]K035!#]K$59f=!#S_9>O2!sc-!#S_:1Q!tc+58!$hb,37!tC259!sx$!#]L-:!t%=Q11g01k4S5:!$k7,p,1pp,2r0Q13f?!v=&!$gI/!$k3%>!$fq8!#f$$5!$Pm,!vu%;f>!#\[,!uG/@!vk/A!vk759fA!v`:B!v`D!t7,!$h:+3@!t05B!vX2A!sy;!uV$!vQ<C!vQ;!$hR6!vJ-5;fB!v?-!u$%C!u$,K!u$5!#c$4!u$>!v}%F!v}:F!v}:G!v}@!v$AG!yS>F!ySE5;fF!v/13S!u/5I!u/:J!u/D!si+J!si:K!si>!upAK!up>J!upHJ!up/!tw'L!tw:N!tw>g01lUS5<p,2ai!#hig1!%CG%aiO2S5=Q12!t&%38O!#goHQ!#@573`Q!#H'w!$-5F!#[z'5>!#HXF!%%s'3fO3S5!#wM'5@!#@#[!#IyCz!$3y,?O2S5A!#J+4!t&:!uKJ!$H/$8O2S5B!t&+!#IWQ!#]=23f0O2S5C!#IY$!$Qr$!$h6'5DO2S5E!}D$f3Q12f2!uR$!}U&4!s8%!ym%!#Ij@!$E9%!t$%!#=C+F!%7L0AI!#]^%!$H\%i2[!$-]$3!#@Y$[i2\!s7&!#A\$\i2]!s7&!sY%]i2^!s7&!v$%^!#ArNi2_!sc&!%E0$_!si%i2`!s=&!vv%`!t9'a!s=&!#Ky$a!ta'b!s=&!#BR$b!u1%!vR&!#aS-g00FfS5G!}a%!%#K$Q!s5+!#zw$5HO2S5I!s\$6Q1:!~5+J!sP,O2S5K!#8:%IQ5K!#5Q@P!#;E;\!#5JBO!#5J,!t8%5<Q2f!%;s35L!$_'4!u/+MQ1mQ5=Q!$^}$5J!$^}'5N!s/'O!$^}-!s_$!$_#35P!$_#/!sm,!z-$2S5Q!#6=`Q5LO2S5R!up$L!#69G5NfB!$_3$5S!$kHE!#M,Pz!#3$F!#3y'S5T!#3|D!#6vF!$rd&!#6F$!#cQ&S5!$BiA5U!t]$!#4T-!$mFE1Q4|!#Vi%?O2S5WO2!wV-DO2S5X!wV$D!#3z2!%JZ%!#3R$3CNTO!}w%7i2c!}C%4!#Jw$c!}C%!}`%!}}%!~B%!#MyS!~z&!s+$`!sp-a!t&-!~Y&i2d!tS&!sg%d!tY%!~p6Q5GQ5LO1S5YO2S5Z!~o$!$-a$O2S5[!~e+!z]&\Q!sO%]!~\&[Q5]!~\AU!#A/=T!#A/GT!~c/!t?%!#9J/f!$lY'2ff3!s2$2f!s;%!~I,^!sF&2f0!sF%!w9$!s]$f!%kb$5_!sR%Q5_!sR&4!%We$f!sG%!sr'g01nJf2!sg$3f1!w|0!s-%0i2e1p!xI$e!s+$A!s+$Z!u-,5^!yZ$e!s+$A!s+$Zf0!%88&A!#Bx%!#55+`O!%8U'AQ5L!sA/aO!#8,,1o1!wr$`Q5a!$ma%!w~%bQ1mQ5R!#5Z&\!v7,c!s/'d!$mY/5L!#5X4e!#5X0\!#5X2f!#7'/5MQ5OQ5PQ!#5p[m!#5UBQ5SQ1nfE!#5[%gQ5c!#5X4!%QePQ40Q4!$b/&!#3I:!ti$!s1$7i2f!|y&!sH%!%]c$!~T~!~T=!s+$!~I&i2g!te&!#4F$g!s+$fQ5bQ5dQ5eQ!wst2!z4%!#:RD!w{%Q!wt$!#Iq,!#pHS!#G]<!#HC0!#v;E!#9e$Q2_!s7&5?!%#g$!#vFSG!#i=1!#FI$2!$qs%!}k'Q1AQ!%L'$!s8,!%$3+!#FP=5=!#F=2!#vC/!z:~!z:O!s+$!z/&O5!tp&<!y8$!#EA'!#9<$heQ5hQ3O!#95=Y!#95=X!#95:S5i!#98/XO2S5jO2S5kO2g01oX!t=<Q1bQ2bQ!%ZO&g0219S5lg022P!$@&$0COS5mg00D1S5np,1pO2S5o!%Y-%AQ2:Q5lQ5oO2Q33Q!%K$$bg01=PS5pg01=2S5qg01>BS5rg01?US5sg023hS5tO4S5ug025CS5v!%x{$O1Q5u!tY$1;\S5wQ5tO1g01<^S5xQ5qQ5tQ5ug01@QS5y!s7$rQ5sQ5tO4g01AJS5zQ5qQ10!tz$3S5{f0O6Q5mQ5t!%}e$2O3i2h1g!u8$hp,3HrTQ!tN&F!t;$E:S5|Q1GQ5u!s?-Q!tr,!$Gt%GQ5p!tQ+g026_O4g028:S5}!s\,}g00M1!w?%!se$2!sg2ng01=d!so&10g01>[S5~O4S60g01?4!u],10Q5~g01@3O6S61g029US62O4S63g02:nS64!u?,2<IQ5nQ62Q!sD$<]!s4/=9!s4$0Q61Q62O4O4p,1pg02=Y!vL$n!%PM%Q2\!#X--S65Q!t2&TO1O7!u@1!sv%g02?2!v%$@KS66!v%+!s1&!v_0qg02AeS67!sL,7!sL9C>S68!sL,8!sL42Ag01<>S69!#4D$O2!u{$D[S6:!s^,:!s^3g02F8g02GUS6;g02HmS6<!sV'O1Q6;Q!s6&TO1!t=-10g02JCS6=Q!sV1=!sV4GQ!|c$KdS6>!sS2>!sS2!#D,&!s$'g02MGO3O6p,3Hk0!#:r~Q13!$kU$6?!#:uN!#?kc2_Q2[!#Lj&6@!#?n;6?!#?n&!#6m$!#7#,!#8O~!#8OM!vc%g01AgS6A!#46$g01@jS6B!#4D&3ridQ13O4S6CO3S6DO2e!wC&!sY'!#4i%6EO2eQ2:!{4$3O2!#7T01Q6?!t>'0mmS6Ff0!#<B&012A!y@~!tI$5R!#A4W!#Tbn!$Jd0!sM96@Q5V!#@eI!#@_'1Q4|!#M}$!ua%X!#@75Gf0Q!$Hs&!#Rt%!$2L-!z\~!z\]!yJ,Q6FQ2cO1S6GO2O2e!#=T,!yz-5Q!yl%Q1?!ym~!ym'5Q5L!t8$!ym~!ymEqQ!#Z|/!#Z#B40!#[^+!y{Rf1Q!#Y{$5Q5D!w%&!y{6!#fE+!y{~!y{n5Q6G!uD$!yk:G!vX$L!yq&!#Dx-10Q6G!#Dx-!sQ,!%h}$6HO3Q!&+7$5L!vc$!#rd&6!%\E$S6I!$$@$!$=L%!#K/+O2Q1cQ!&Bq'O1!{7&!&+X%fY!su,!sj+5aO2S6JO2S6KQ!&=Z$!s\:6Kf0!sA+!|0}G!&Bh+5aO3S6L!#=?O1!%Q']!${b$!#P?$U!#P?-!#bXE!$ZB&AQ!%Pw$!#Oo53!#bE0!%pf/!{L~!{L\6L!zF%!#kc&!zI-13!zI&M!y]%!#_a$f[!y6~!y6'!z}%MQ57O2fh!#6GPQ1!#WD:!$O$h}!%|C,zO3S6N!$O$^!s+%[!%^>$6OQ!st4!$O6_!%tv$!#e&$!$O5,!x@$f!$O&H!#>X%Q35f^!#W^~!#W^fQ5a!&6E+!#6R,!&,X%6PQ6JO2fY!#F$%6K!s1&cfYO1fNO6!#6V+fUO6Q6H!su,fHg02O6f<!#L$~Q13fg!#>v~!#>vD5>!#Ee05>!#EIR5C!%Y{'3f1O2S6Q!#>N715fq!#z\$6Rfqfn!#>P~!#>Pff@Q69!#LG$O2S6SQ62Q1GQ5wQ62O1Q5xQ!s:%63Q5y!#W:0S6Tf1Q!#Wy+!#Zg$62f0!%hi$GQ5qQ!#[7&f2O3Q5{O3!t=+!t5;6Tf0!s|73!s|71!s|'1T!~e'A!t?,S6UQ17Q1PO1S6VO2Q2f!#?%/!#SV$WO2S6X!$@\$6Y!#qu&!sO$X!$79%!sA$ZQ6UO2O2i2i2H!&$,$ii2j3Hb'!s3$jf3!uPCQ!#Px&!xM$4!u]76!u]6!s],2f1O4!uj+bQ5q!#Qj%5q!tDG0f3!tD99!tD%!vc3!t~/4O4O3S6[Q!vh$!vG'6ZQ6[!#R6$112ji2k2b!$F;$k!t_F!u3%f!yc$\!tf78O2O3g02Pmf3f9f0!#Z~,f3Q1!&`I%62f9Q65O3!#O{$!sE%4!sE/:!sE$!uW>!tX&5!u[%]!u[5]O!$:N%!t'$6!t'&!&KN'0!udM0O4S6^!ud7>!xj'62f?!u$<\O3S6_!tp5_O!#ky0ji2l2b!#@f$l!tm?C!tZ7=!tZ->!tZ$g02Rb!#9w&3!tN$S6`!|9'MQ!|W%!%=A$S6bO2S6c!|Z-a!|Z/d!#Y&$!#9l{6c!#HJ~!#HJ/!#@{'O!wd$V!vV$!$+n+!sE$6O!#B>,[O3O3S6e!%]G$6f!#HyL2Q!w6/1Cf!#\i$O2S6g!vw&h!}@&6f0Q35O1S6i!sm$!#qM~!#qM`!{J/D!yl&j!u\'P!yl&k!uU&l!#7E/k!yi,Q6D!#Xy$!ss%6j!|%0!sB%!uO$!${n$jf7f0f4O7!uc8!$}$5!sZ$3f0f1!sZ&i!s:%!|l%!#5G$!sl-12e!sl%12Z121!s@%!s^/i2m2gh!s2$mi2n2b'!s2$n!#QV~!yZ$iQ6bO3S6m!|/~!|/1`Q2QQ!{MO!tw+h!#Q0&Q!{+~!{+hQ6m!#XI%1i!u:%g02S<S6ng02TXS6og02V4S6!#sm$F!#8Y$O2S6qf0O2g02WQS6rQ13!#Yk'1Q1bQ6nQ2UQ!sl$XmS6s!t,$i!sW$YJS6t!sW$Q!s_&!&R%16nQ1GQ6nf0!sG'O3i2o1c!t,$oS6uQ2:Q6n!sD+2S6vQ6oQ6q!t2'ZfS6wQ1i!zT}!&ZS<!#o48!wZ%!#4v~!#4vZ2O6Q6b!#Ni-G!v{$oQ!xc'!#CV,CO3S6xO2S6yQ6lO2!wh,e!s^7{O2S6z!#5%$!sP/0Q5C!#=$&AQ51!%4:+!#5o$!#@,-5g02\ZS6{!#_d%CQ1Df3!#_b$DO!%lc&!#^}+Q4}!s^%Q6{f0!sJ3S6|!t,'C!&Qr&6}Q!s<'f!$Tu$5f0!sZ-f>!$:R%6{Q6}!sZ$g02]7!sf$!yy|g02]WQ1D!#Id%~!#v<~!#v<1}g02^3!#v>+!#v;<~!#v;~!#v;fO3O6Q4!uG$Z!%0I%O6!#D8%4}!x7$_<Q4}O1O6Q6Wg02_]Q35O1O6i2p2OF!t}$pi2q2O!$<t$q!s+$D!#;7~!zB$DQ6aO3S70!#;7~!#;7/}Q2QQ6e!#;7RDQ6g!#;7~!#;7p70!#;7&DQ!#Ll+9Q5n!#VI$71O1S72!#K3%71!$,Y-Q71O4S7!#VQ0!s:%4Q6^g01BDS75!#KZ071Q6B!t,%p,2mtQ13O4O2S76!#;w&g02`>Q2YQ2bQ33!#uz%13Q!&hp$!#uz~!#uz'13Q35!#fYT!#^#T!z@D!&>m/!#f:G[Q40!s[,!$Q+F3!uj&f1!#eD0f0Q35faO!$PW%!yH%!yZ-!{&~!{&P2cQ34O6O1Q6!#e:/GQ!zw/73Q74!#Ts'Q6xQ6kO4Q!z^076!#=P%!s_>5{Q6X!s_95|Q1ZQ!'5j%!&`i'77!$O,%77Q1Z!$Nq&2a!$7c%1fOO4!$,M21!$-b%NiS78!{]%Q15Q!s2%!$Rk%!{n&!{b0!{z-!$,Yf!tU$Q2f!$_y-!$OO'79!tc&9!t_&!|=G5cQ5g!$[a~!$[a940Q!&:r$42Q43!'=\$3S7:!$5%&7;!$hrEV!$$8F!sz+!$[9O5f0!vd&Q11Q5X!$$?&@O!$['3!wS,fO!}R~!}Ri!y[+78!$/2$7!%c\$Q7<!uS&!$$P9!{j+2cbS7=!{j-=!{j~!{j@Y!$h>/7>!t^&>!{eV!%0I$!%h85!$sw1!&%v%MO2S7?!%5B,t!%59D!%5?%S!&Zq-!%If%!#:4`z!#:49!#r%P5Q!}%0!~ORpQ4V!sd\!$@zE!&[_+7@Q!%}`/!t9n!%T{$!#|<'S7AQ!%oM/!$i'e2zO3S7!$hS&!saA7B!#4m3!%pq_!%8t%i2r4__p!#Cc$ri2s4__p!%6&$s!{m<1!$cT$2Q11f5Q!&s?$!#5t'1!%Ur+3O2!'Kl$!$wq&6O2f9!sM46O2f;!sM-Q2ff5f6O2S7C!}|&C!#6j2!s+;!%:96!%pp$!%:?%!s+$r!s+$s!%Vm%!%#d%5LO2S7DQ5HQ5Z!$Y%%!$3/$!$W,,fHfJfO!$xY-!#74$!#82~!#82j=!#82%E!vs&E!#82Je<S7F!#82,!$@`%:O!$GQ~!$GQ+!u5%!$5J,5!$nM'!tR%S7G!#Voo!#4H]f!~'H3f!$g^/!#W[=7G!$Np~!$Nph!yw+!$G7%7H!y>&H!wf&!ywC0oJS7I!yw-!s2$!'Tm0NO1S7JO1S7KO2S7L!z:F!$o7$7KO2!&]o+!s4%5!s1$L!#3V&S7M!#I{%!$o9-7K!$o92!$o6/!se,pB1122!{Qmp!']C$!&l_'!uc%!{HG7M!#@O$fHQ2;O1!#RW[!#I@lvO1!$j7+!%3-f!t/27J!t/0!#IJRy!#:T&6Q!#:f$!yo'!#II-!&&G%2ML!#IG&i2t!$p=%!%1L$!'P@$!}S~!}S[i2u!tw&!u}%u!s+$t!}j-I!}j&N!}1&N!uy&!}j:T!}m-10eS7O!}m-!s2$Q25!#>I'GQ10!s='17Q1^O1S7P!$,6,!$R|'3O3!}M'!~g&!s$%!#9U~!}&$T!s5&!$J8%2scQ!tp2G!tl0N!#9g$QO2S7!$Z^T!%Xw3!}Q3!&;f-w!&_}-f1Q4>!#J;b!&]^,!wl$!#FY&S!#GgB5>!#ID|4!#l$'!%aQ0!$wmPgQ!%Y2-g02fY!sfO5>Q7!tQ$V!#H$+!#G~Q!%Yn&B012r!#G_65f!w=%Q6!'0-'3f4O2S7Tf5!#G<34!#Gc&!}%$7TQ15f4!|k&f!&H-@!%Z>=!#F}$f0Q7RQ4rQ7D!#Fg,!{d$f7f8!#F]-!&$q$!#?db1!#?d|!#4@+Q7O!#4{%U!#4?%U!#4;4U!~=%7Q!#5;/g02g=Q33!';T-6X!#LR$5f0Q6Z!sm%!#~k+Q6sf1!'V]$7VQ!#~cAug02h\Q2UQ7Vg02i8S7W!y+'!$q/$U!sv$!t?$7WO3!#My$2O2S7X!#@%&2!$Mf$!sU,!%46$7WO!'KS%S7YQ7X!sF,3f2!sF0g02iX!t3%f0!#9r/!s-%0i2v1y!x-$vi2w1x!s1$w!tw&7Y!yR$v!s+$wf0f2!$$B~!x@$if@!%+Nk!%gt/!s632Q3bO4O4S7Z!#AQY!#5>@!$9V1!&\G'MO1O2!$9c%!#ZV03iO7S7[!#mlI`!sc0!%MF_!$TR'!$:T%!yD$!zG$\!wZ&!#nF1!#3p,!$Mr%JQ6dO2Q35fJf!%,H~!%,Hh!v?%<O4!|G&7WQ7V!$dS$!s4%!']%$!~V'f0!~KC!$3#/CQ6v!}b$Q1i!vk$!#of&6oQ6q!}w$6wf!$]h~2!%dt$!|Vj!|/E!zs-!$TpI!zI47\Q!$Th5!yz0I!yz+IfH!yz~!yzi2!$kQ$!$38%y!xe%!$3S6z!sA2i2x2Ho!t|$xi2y1!s1%!#7J$NONQ3OQ5iQ5kfL!s1$6Q5jfH!yc~2Q5;ff!#Fuc!s%/!&=[+!&]4-dO1S7]O1S7^O2S7_!&%U3!'%c$!+1}:!s%j7JO1!s$WS7`!s5-2!u&&!&?x'!u`/7^!sW%aO2!s>&7]O2S7bO3S7c!&@:4!un~!un,18!+1<&8Q1_O!u`>O1S7d!sGA!s$02S7e!uA&7c!v,'!'Lk&7bO3Q2sO3S7f!up4!s^57_!sX$!vB=!wL$2!s],4e!s|<g02j!s]$!&u~/!#bQ+9Q4K!$/0$gQ7?!tk>gQ4P!w|>L!vw-8!+5S<!s%%P!vmE!yq'!yh/aO1S7h!w3%iQ!vi6!v?,d!v?/iQ4O!uP=!z[&hO2Q!wd?!#uj%cO2S7j!sP'!u|38!s%|L!s21_!v`D!s$K!vD+jQ!}M%!s$7!'T7I!&iu,7O2f4!#U<,!#x]0!#xt%Tf3Q4f!&-}Gy!#T4[2!#y%Hg02ja!s?7O5!$4qK2_!#tw,8O8!#UJB!#H'E4W!$ZH$7k!#{FO!t$F!$vu-4UO!#Hx&z!t0h!&Aa'!#J1$<O2O3S7l!#du3Q!#cl,!vLjs!u?pzQ2QQ!&}6K!#{0@!x1$7l!srJ!#\g]W!#\g'i!$#&~!#]w+!&7`9:O6!tN\7@!tQBc!$#Y+4!%,M/!tA]A!u?;;!u?1!|kIN!zG2!$$g+O!&rfc!s+$Si2z4__x!$aJ$!+H^$!#`;C!s%/pQ1t!#Y|'Q!+Ob$B!'T`-!%$~%2f4O!%$f%Q15!$Tl%9O2Q1S!sP'f9Q!+Ov+!$nd&CQ1J!$r<&!sK$;!$Uv$!sg%<O!$&8,3f<O2S7m!&6v$!#ag/!s?$n!&4:&7mQ12f<Q!'yJ$!%7+01Q7n!&1O$!u3&f;!&t?$!#b2=!s+M!$&a<!&tS-z!#O4$!s+$!#bt+4rQ3mQ6R!&>=,q!#q5&!#c,&fpQ35fDfXf\fifjfkfmfnp,2ML!#c>-E!y5$!#Oy~!#Oy`!&uB%{2AM!s8${i2|2C!#oV$|i2}2C!$wH$}!#dxA<i2~2A!s^%~i302A!s^$30!s^D313G18!sS$1i323G3!s`%2!s`+!&@l9i334GFIT!sT$3!sTE43GS!}@$34!sSE53G2!s3$35!sS=i363S2!u?$!&$&%Ei372RU!s8$7i383SZR!s3$8i392MS!sx$9i3:3NDC!s3$:i3;2SZ!s2$;i3<3NDR!s3$<i3=3EML!s3$=i3>3LEN!s3$>i3?3!uo'?i3@2RQ!s2$@i3A<CEIL_RANGE_!y7$3!%q=$0i3B3req!sO$Bo").
Qed.

Lemma sm_ret_span rid' S len :
  (exists g b, active stF sc = Some g /\ m_mem (get_meta_rec stF g) = Some b /\ rid' = fst b
     /\ S = snd b + 16 + get_stride (get_meta_rec stF g) * 0 /\ len = get_stride (get_meta_rec stF g) - 4) ->
  rid' = rid /\ S = 16.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros H. destruct (smg_ret_span stT sc cnt ai ml mt p SC CNT REC P0 rid' S len H) as (-> & -> & _). unfold p. cbn. split; reflexivity.
Qed.
End SM.
End WithCeiling0.
