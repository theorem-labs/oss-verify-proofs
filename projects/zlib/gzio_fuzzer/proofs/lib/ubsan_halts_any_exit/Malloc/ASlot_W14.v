(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_W14.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 F_malloc_bigw F_malloc_big.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocKit_A3.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ASlot_W14 () := KReplay.lz_vm "##lGC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit4Spec6Malloc4aptr!st`!so&7CeilWinAceil_window_holds!t+o;!t+-C47Corelib4Init5Logic8eq_ind_rI!v@lmeta00!w8l<get_meta_rec!s|l8pu!s|%!sxl:m_set_prevK!w019Datatypes6option01!tDsnext!szl;!sz%availC56Stdlib6ZArith6BinInt1Z3sub!t@l7m!t<&!swk9set_slotsC!wR;3sndI!sC+7Numbers7BinNums1Z00I35stdpp4gma!s'%00C!s:&9decidable;prod_eq_dec!sv>N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD,I!v8;4prod00!xi<4iterK!sdA1!yO=addK!w>?2!sD=8positive03!uR'4base6insert!s:'8fin_maps:map_!sB1!x6$Bgmap_partial_alter!#8pmadd!stmUNIT!vj=mu!|Bm:get_stride!}>mput_group!syl?!#4L$sizeclass!t#l>!t#%free!|K$!s~rlast_idx!vzm!s~%mem!#8Hrfree!{%m9mask_upto!#8,pusag!wlm5!suq9hdr_havoc!#5B?!#>Gl7s!#;6$I!#Cl62eq!#Bpm:set_activeC;!sz^!vI'ASlot_W14<WithCeiling04TAIL4recF!t3~!t3+A!#9F0decide!s:0:!s:%_rel!w&26Specif7sumbool00!#H873notK!#8ekmeta01!#E?C2!#91;6modulo!#9Q<pow!#<wF!#=DG!tw3!zT,!#>f<9mod_smal!#;$l4conc!t?<>pow_pos_nonneg!sN<2lt!sB>e!}784True!#B1=:pow!tF'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&!#Bh<list01I!sw5:ZM!s1';!tX%!vu$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKi!#IQ-!u@3uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t[F4!t[I5!spE7!#;j=N02!xX<8B!vZ&!sH6!{I-CZ!sT$Checker_sou!y5?!#7i$K!sFA1!t@A=!t@0!sR6!{}&4f!zh5!#8|%an!#NA?land!sD=ones!#6W<land_ones!~+@1!#:d76!#[v$!#=%~TAIL=rec_!#Ay'!#8O_!t<&<!s,%Kit_AB!t,$!#Drh!t,7E!#]I-_put_same!vR~!vR,!#N-+!t<~!t<+!#Y\+!vasF!va4other!zR89False_!|Y;5!sE$!#F~a!tr7>!uy'!#G2%!#@5j8upd!#bzp9add!wo&!y,~TAIL8st_model!t7~!t7$5stFin".
Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma land_high_low x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.land (x * 2^k) y = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hx Hk Hy. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n k) as [LT|GE].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - replace (Z.testbit y n) with false; [apply Bool.andb_false_r|].
    symmetry. destruct (Z.eq_dec y 0) as [->|NZ]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ k); [|lia]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma lor_shl_small x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.lor (x * 2^k) y = x * 2^k + y.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. apply lor_disjoint_add. apply land_high_low; assumption. Qed.

Lemma lor_small_shl x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.lor y (x * 2^k) = x * 2^k + y.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. rewrite Z.lor_comm. apply lor_shl_small; assumption. Qed.

Lemma land_pg_mask q : 0 <= q < 2^52 -> Z.land (4096 * q) 18446744073709547520 = 4096 * q.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hq. replace (4096 * q) with (Z.shiftl q 12) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  change 18446744073709547520 with (Z.shiftl (Z.ones 52) 12).
  rewrite <- Z.shiftl_land. rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma hdr_byte_facts x ai : 0 <= x < 256 -> 0 <= ai < 32 ->
  0 <= Z.lor (Z.land x 18446744073709551584) ai < 256 /\ Z.land (Z.lor (Z.land x 18446744073709551584) ai) 31 = ai.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hx Hai.
  assert (E : Z.land x 18446744073709551584 = Z.land x 224).
  { replace x with (Z.land x 255) at 1 by (change 255 with (Z.ones 8); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    rewrite <- !Z.land_assoc. reflexivity. }
  rewrite E. pose proof (land_upper x 224 ltac:(lia) ltac:(lia)).
  split.
  - change 256 with (2^8). apply lor_lt_pow2; lia.
  - rewrite Z.land_lor_distr_l. rewrite <- Z.land_assoc. change (Z.land 224 31) with 0. rewrite Z.land_0_r. rewrite Z.lor_0_l.
    change 31 with (Z.ones 5). rewrite Z.land_ones, Z.mod_small by lia. reflexivity.
Qed.

Lemma sllw2_word i : 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (i mod 32))) = wz (sxv (2 ^ (i + 1))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hi. rewrite Z.mod_small by lia. change 2 with (2^1) at 1. rewrite Z.shiftl_mul_pow2, <- Z.pow_add_r by lia.
  replace (1 + i) with (i + 1) by lia. unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity.
Qed.

Lemma cell_read_hdr_havoc_old : forall st b o,
  snd b mod 16 = 0 -> 0 <= o < 12 ->
  (forall v t, (r_cells (get_shadow st (fst b))) !! (snd b + o) = Some (v, t) -> (t < s_tick st)%N) ->
  exists h, cell_read (get_shadow (hdr_havoc b st) (fst b)) (snd b + o) = Unknown h.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st b o B16 Ho OLD. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id].
  unfold cell_read. cbn [r_cells r_hav r_havp].
  replace ((snd b + o) / 16) with (snd b / 16) by (Z.div_mod_to_equations; lia).
  rewrite lookup_insert_eq. cbn [default from_option id].
  replace ((snd b + o) mod 16) with o by (Z.div_mod_to_equations; lia).
  unfold hav_add. unfold stale. cbn [existsb fst snd].
  replace (o <? 12) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  destruct (r_cells (get_shadow st (fst b)) !! (snd b + o)) as [[v t]|] eqn:E.
  - specialize (OLD v t eq_refl). replace (t <? s_tick st)%N with true by (symmetry; apply N.ltb_lt; exact OLD).
    cbn [orb]. rewrite Bool.orb_true_r. eexists; reflexivity.
  - cbn [orb]. rewrite Bool.orb_true_r. eexists; reflexivity.
Qed.

Section TAIL.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr) (r : region).
Let G := conc stT mt.
Let P := conc stT p.
Let AV := mask_upto ai.
Let FR := mask_upto (cnt - 1) - mask_upto ai.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml < 2^52.
Hypothesis MST : meta_slot stT mt.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis Hr : (s_regions stT) !! (fst p) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis P0 : 0 <= snd p.
Hypothesis P16 : snd p mod 16 = 0.
Hypothesis PEND : snd p + 16 <= round_up_pg (r_len r).
Hypothesis GNONE : (s_groups stT) !! p = None.
Hypothesis NOGRP : forall b' gh, (s_groups stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <= snd b'.
Hypothesis OLD12 : forall o v t, snd p <= o < snd p + 12 ->
  (r_cells (get_shadow stT (fst p))) !! o = Some (v, t) -> (t < s_tick stT)%N.
Hypothesis UR : 0 <= usage stT sc < 2^60.
Hypothesis ACT : active stT sc = None.
Hypothesis TK : ticks_ok stT.

Definition stA : mstate := hdr_havoc p stT.
Definition stB : mstate := set_usage sc (usage stT sc + cnt) stA.
Definition recA : meta := mkMeta None None (Some p) AV FR 0 0 0 ml.
Definition stC : mstate := put_meta mt recA stB.
Definition stD : mstate := put_group p (Some mt) ai stC.
Definition recF : meta := mkMeta (Some mt) (Some mt) (Some p) (AV - 1) FR (cnt - 1) 1 sc ml.
Definition stE : mstate := put_meta mt recF stD.
Definition stFin : mstate := set_active sc (Some mt) stE.

Definition st_model : mstate :=
  let st := hdr_havoc p stT in
  let st1 := set_usage sc (usage st sc + cnt) st in
  let avail := mask_upto ai in
  let freed := mask_upto (cnt - 1) - avail in
  let st2 := upd_meta mt (fun r =>
               m_set_sizeclass sc (m_set_freeable 1 (m_set_last_idx (cnt - 1)
               (m_set_mem (Some p) (m_set_freed freed (m_set_avail avail r)))))) st1 in
  let st3 := put_group p (Some mt) ai st2 in
  let st4 := add_slots mt p (get_stride (get_meta_rec st3 mt)) cnt st3 in
  let st5 := upd_meta mt (fun r => m_set_avail (m_avail r - 1) r) st4 in
  let st6 := upd_meta mt (fun r => m_set_prev (Some mt) (m_set_next (Some mt) r)) st5 in
  set_active sc (Some mt) st6.

Lemma mask_upto_range k : 0 <= k <= 31 -> 1 <= mask_upto k < 2^32 /\ 2^k <= mask_upto k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hkk. unfold mask_upto. rewrite Z.pow_add_r by lia. change (2^1) with 2.
  assert (1 <= 2^k) by (change 1 with (2^0); apply Z.pow_le_mono_r; lia).
  assert (2^k <= 2^31) by (apply Z.pow_le_mono_r; lia).
  change (2^32) with (2 * 2^31). lia.
Qed.

Lemma AV_FR_range : 1 <= AV < 2^32 /\ 0 <= FR < 2^32 /\ 0 <= AV - 1 < 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof (mask_upto_range ai ltac:(lia)) as [A1 A2]. pose proof (mask_upto_range (cnt - 1) ltac:(lia)) as [C1 C2].
  assert (mask_upto ai <= mask_upto (cnt - 1)).
  { unfold mask_upto. apply Z.sub_le_mono_r. apply Z.pow_le_mono_r; lia. }
  unfold AV, FR. lia.
Qed.

Lemma rec_set_slots st v q : get_meta_rec (set_slots v st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma rec_put_group st b g a q : get_meta_rec (put_group b g a st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma rec_hdr_havoc st b q : get_meta_rec (hdr_havoc b st) q = get_meta_rec st q. Proof. reflexivity. Qed.

Lemma st_model_eq_rec q : get_meta_rec st_model q = get_meta_rec stFin q.
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_W14 ()) [] "##uSp%1p%2p%3p'2g0000S10g001>p,4CE__O1g002\!s4/44S1!s-$RS12g005bS13g0078S14p,2mtg008JS15g009^S16Q10!s>$O2S17g00:@S18Q17Q13Q!sY,;TS19g00<iS1:g00=FS1;Q!t%$>Wg00?jS1<g00@GS1=g00@eQ!tz$A9g00AWS1>g00B5S1?Q!sF$BNS1@O4S1Ag00BgQ1>Q1?g00CHQ1=Q1@g00CfO6S1Bg00DDS1CQ10Q1=O2S1DO4S1Eg00Ddp,3cntQ1C!s\$EO2S1FQ1F!s7+Q1Ff0g00EBS1G!s9%g00EbS1Hf1g00F?S1Ig00F]S1JO1O2g00GB!t9$D!sR%GV!s4/H2!s4$AQ1BQ1DO4O4g00HRp,1pQ1Hg00I`g00Jng00KKS1K!v@%L_S1L!sJ%7p,2ai!vw-N2S1Mp,2scg00OKS1NQ1IQ1J!x<$PcS1OQ1:!u]'!s?%O2S1Pg00R;S1QQ!x0&1pO2S1Rg00SNS1SQ!wl$TcS1TQ1PO1Q1T!tH$!sd%UQ19!s8,!ts%V6S1V!tW$!u@%WIS1Wg00XXp,1pp,3stTO2S1X!sJ$O2!tb%O2S1YQ1XO3S1Z!y^+[O2!s$,S1\Q1ZO3S1]O4S1^!sL+_O1f1!sJ%Q1G!xN%!sC$f1O4f0O7O4i203acci211ii222tbn2001120000121!s%$2pB0120Q!xP-YkS1`g00ZIQ1^O1O4O4O3S1aQ1^O2S1b!tR+cO1!vu,Q1cO2S1dQ1bO3S1e!sL+f!u>%gQ1eO3S1hf!sS$2g00[ZS1iQ12f0!vd%\4S1j!vd&7!xU-]HS1kQ!xt<^mS1lQ!wF,Q1W!w8%!w32!w0&mO3S1nO4S1oO3S1pO3S1qf2O2O3i231m!v/$3Q11Q12!}~$p!u$&Q!t{$!s9$hf2O2f0O3!sS%g00`R!sE$0f1!uo%3S1rg00`f!wa$0!sC%O1Q1A!sH'6!|?$a>S1sQ!sR$a^S1tQ1r!vl%s!sv&2!sv+uQ1tQ1uO1!tW03O!tt'3O2O3f!t9&f3!s^+v!uB$!#4W$!tY'!sd'0!sd+0!uw%41q!uJ$4!uw'g!up+!wm$Q1p!xH+w!uv'!sR'd!vD-5!x2$8Q17!t%$2S1xQ!sX5k!sX8Q1dO!w#0!sU'_!sU:9Q1:Q1;f0!zP/f0O2S1y!|1%k!sq'S1z!xJ-]!uC+{Q!s?,\Q!sK0X!sK+|!tNAQ!#4<%Q!#47+Q1OQ1PQ1QQ1RQ1SQ!#3E1!v:%!~L,}!|a1}!~@'!u5-~!th+!{L+!tk$20Q!sB'g00b7S21g00cGS22!z9%!s-31`!s%/p,2mlO9S23!sm'=g00ciS24Q1Pg00dIS25Q1Ig00dfS26!ts%1S27!s;%eKS28Q!s>-9O1S2:O2S2;O2S2<Q1=!vZ$=Q1Pf0O3i251z!uL$5S2=!tA%Q1PQ2=g00f0S2>!s7%O2Q2<g00fJS2?!sG$;Q!sB&UO!wU%=p,2FRQ1UO3S2@eS2AQ2@!sK'!#7c+!sR+AV!s=-3S2BeS2CQ2B!sY%g00fmS2D!v~'1pO2S2E!sf,1PQ2EO3S2FeS2GQ2F!t9&!sY,!wY&H!sZ-GQ2HO3S2IeS2JQ2Ig00h;S2KQ!v_$Q26!s%$8!s+&!vc'LO1!s$%S2MO2S2Ng00hcS2OQ1`Q27O2S2Pg00i?S2Q!s9$MO2Q!sD&5Q27!s7$S2RO2pB1000!s+%S2SQ!sV&!si$Tg00i[S2Ug00j7S2V!s`%f1!z5$000i262Ha!ws$6S2WQ2TQ2U!si'!t'/!sF$XQ!uM68!uM,O1S2Y!s/'ZO2S2[Q2P!su'Z!u83!sH$\!u83]!tS'!t{%Z!t{,!tu'^!tu1\!tu3_!tu&2:O2!tN-!zq$`!tQ';!tF1!tC1:!tC3!t@1;!t@1g00j[Q1<Q1>!y%%pO3S2a!vE-6!|N,!v;%bO1S2cp,2P0O3S2d!t$'cO2!s1'4Q2a!s7$!t;'S2e!{'%kLS2fg00klS2gO1g00lXS2hQ!s3&m8Q1=f1O2S2ig00mVS2jQ1=!sB$n4S2kg00nXS2l!s;'oCS2mg00obS2nQ2ng010BS2og010bS2pQ!sQ&Q2mQ!sG$Q!sB$1FS2q!sB;jS2r!t|$12US2s!}g$!#C0'2tg0138S2ug013_!sC$JO2S2vO4g014BS2wO7Q!t+9Q!t#$Q2vQ2uQ!t$+26Q2b!vz%xO2O4Q2wO7O7Q22Q2nO1Q!u<9!t1B!t'%`O2S2yQ!t{$4b!tJ'tO3S2z!t7&!snBzg015ES2{g015lS2|!t+,!}^%}g016OS2~Q29O1O3!u6+O8g016m!t',oO2S30g017Of0f2Q2>g018AS31g018aS32!#4I$!s6$9Af0f2O2Q32O3dg019m!uH%f!t2$S33i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!{{$:!xN%:LS34!zs$!xN%f0!{&$f0Q!wP$2Q!sD&`Q1:f!#;L,S35!~o%35!|`$!|b0:f0!#Ce$p,3CNTO2i2;7__arith!tY$;i2<7__sat17!s7$<i2=!s7&8!s7$=i2>!s7&9!s7$>i2?!s7%20!s7$?i2@!s7&1!s7$@i2A!s7&2!s7$Ai2B!s7&3!s7$Bi2C5heq_G!s5$Ci2D!s5$P!s5$Di2E6heq_AV!s6$Ei2F!s6$FR!s6$FO3O6g01:gS36Q1Pg01;ES37Q2:!#M~$1;cS38Q1PQ2:Q!#;3%!#:^$!#:+$JQ2IQ2NQ2SQ2WQ2XQ2[Q2]Q2^Q2_Q2dQ2eQ2f!~f$Q!~n+1<FS39!yU&!~g%!zmBy!|h,2:!|[+Q30Q3!u|%!w8%!w,%9Q2`f!vn%;!wO%!wD%!w9%!w-%!v{%!vP%!vG%!v=%!v3,!#?#'Q!v7$!~0$8Q2YO1S3!v:$S3;O3g01<dS3!#?X$PQ!#?^%2Q21Q17!s%$RQ1:!#O'-!z',=Q1Uf0!t,$!#CH&!sC,>Q36!#Ch%!tG$!tB$!s@$?!#Av%!t22!#?R%!sh'!#@5%P!s8'!sr$!#BX&3@!#Ck%5!#AB%24!t:%!#;M$1IQ2LO1S3AO2S3BO2S3C!uQ'=!sO$!#GV'5S3D!sj%!sg%3D!#@/$!#M#%Q3CQ2?!sA&B!yV[KQ27Q3A!#<%-!ti%E!#<%%3B!#<%=3A!#<%?!sb0126!v,$!zp1Q2i!zf,k!zf9!#7sV!{<%v!{4&S3F!#9VD{!#9V0!s%%!#C@+3G!#9`M!t>J!#8i$}Q2~!t8%!#8Y-!}8;!#74'!#6i'!#7&$Of0Q!tr$!#7&+f1!s?%1!wP$!#6q4!zu%SCO2!~0LA!s+$B!~<@!|l'3!yp$1O2Q38!s8&A!#5>hQ!#59[3A!#59D3E!#59j!ul&?O3Q3<!s6+!#4x73=Q1UQ1PQ3>!wa$mlO9Q!#3S,2>Q12Q3@O2Q3?f0O6i2G1H!t?$GQ3;f0O6!s3&!#R8nQ23!#R9/3H!#R9/3H!s>'I!tz$e!tK&3IQ1kO3eQ20p,3RECO6Q1|g01=@!#NM+!#X%%O6Q1[g01>n!#TR$scQ1Y!sB%4O6Q1{g01@MS3J!#fc%Q!#_L%Q1\!sG%_g01B4S3KQ1]!#\K-!sj%5O6Q1cg01CbS3LQ1^Q1a!tH-wQ!t#-o!t#&k!t#%f!sB/!#^o$Q1d!sB%3Q1h!#P/%!sL/!#^o$Q1gO4O6f4!wn%H1e!x3$H!#X$$tQ1vO1!#W@,ef4O2S3M!#W='!#ZB&f5O2!#V1'3N!sY-b!sY%OQ!s<0o!s<%P!#X-,!sR$5!#Y|63Q1^!sV%Q!tG3o!tG1R!#Ya-!sY%SQ!s<0n!s<%T!tG1]!tG<Zf4!#_s,!tD&n!tD/!sS-m!t'%U!t'1Z!t'2!|-&UO2Q3Tg01EPS3V!w^+m!w^&lf4!sj$0f!#bW$O3S3W!#_T'5!s:&g01G8g01GWf2f0O1O2i2I3Heq!|p$I!t@$GQ1tQ3WO1eS3XO6O6Q3SQ!t@-!zc+f4Q!sG'PQ3KQ1n!zc/f4!z`$3QQ!z~4!sA'OQ!zv'f4!zs%!y2$4O2!t>/!zz+!t>-M!sG/!{#+!sG,!{+$!so3!{%+!sN+i2J2NE!ul$Jf0O1i2K1si2L1n!#hY%K01021112H1112L!vD$K!t+$qf1O2S3Yg01H4S3Z!#bW$scQ17f1!|X+!#gU,hO3f1O2Q3Z!|o%!sQ0!xk+!sW+g01ITS3[!u&&2Q1xi2M1r!t{$MQ!s?/y!s:%g01Jf!s<$!w2%!tv%!#hd0!s]/}!sq&1Z!#M[$\!~T&O1!#nQ%3\O5O3O3!u/'YO3S3]eQ3]!#5d&13g01L9!#hO$3g01Mbf1O2O3ei2N<CEIL_RANGE__!vX$N!t@$4o").
Qed.
End TAIL.
End WithCeiling0.
