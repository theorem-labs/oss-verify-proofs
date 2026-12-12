(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_fbubsan.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 16 of its 301 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees FillWinModel TreeModel BitsModel SendModel BitsModel2 CompressModel ScanModel FlushBlockModel TreesTab TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeModel GenBitlenModel GenCodesModel RefDeflSafeZ RefDeflSafeB1 RefDeflSafeB2 RefDeflSafeB3 RefDeflSafeB4 RefDeflSafeB5 RefDeflSafeB6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefCompressBlk1 RefSendTree3 RefSendTree4 RefFlushBlk12 RefFlushBlk13 RefDeflFastM RefDeflFast6 DeflateOverlay RefDeflSafeFB RefDeflSafeE1 RefDeflSafeE2 RefDeflSafeE3 RefDeflSafeE4 RefDeflSafeE5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_trfb_ubsanA () := KReplay.lz_vm "#$C}I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8sd_elems!t$g=RefDeflSafeB1;!s~$_rang!uhA2!sD=8positive01!sKG!spH3!w#<3add!sC=mul!x^82eq00!v]g9TreeModel5tsize!wYt5<heap_phase_s!ybt7tree_fc!t#g6ZIface3arr!tvt<set_!v$$max!t+~len!t+t9HEAP_SIZEI!t%s=d!s3%_state!#5339Datatypes4prod!{Yi5Trees@build_!yU$loop!#5Y<6to_nat!#3U?3!tg}!#3f,!v223nat0!sEB1!z&ymax_code!um}!#60=div!uLt;ds!|Op!uK94!uK=sub!uK}!#3zi!uK%8!sy$set!sysge!#?RuSMALLEST!#<59x!#3z>list!#3zh!#@409fc_forced!t&g>Build!#=^'6bt_upd!ycxbl_count!v1vol!v1n!u/0:ds_opt!~8k!u-2s!u-|=ds_static_lenI!u1s2;!}'$resul!{Lx7zone_ok!t$u5Vsca!x;h!#Cy%7arr!y6k!sy/get!#3~2Peano2le00C!#3~:6lengthI4!#8z%5Lists4List5NoDup00C!sB62In!#4y<bool!s]97existsb!#:9<eqb!tz<4and!sa>le!sC?t!#;9t!#J-$dl!z3t5=let_pair_elim!v/<3fst!sC=snd!#;|l:!#?D+!w'=pow!#4Htsd_max_!zf%!w1t24hr_L!s}t38ML!#Up$!u$u5hr_mcC!#?J68eq_ind_r!xgm9gen_codes!ycngen_bit!#;lv53LBC!#4&69fold_left!#6xm6wrap64K!#C]@1!u\u5bp_ol!tFB2!u`n<!u`%!#^,2!#[n11!w@+9micromega;ZifyClasses7rew_iff!#R_<of_nat!smB5mkrelI!#QD?!#c$34Znat5Nat2Z6inj_le!t4Eapp!sm>8inj_succ!sJ>9is_nonneg!uj<>pow_po!sN'!#J\74True!#eL=:pow!t6'!uL59SatDivModCZ_div!sP&!t?9!vf,:comparison!tI>7!sL%eI!tF5:ZM!vw,!s\$!zC$00K!sR56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#AY<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#[q<!ur%1!sF<6option02!t3E3!v?F3!wj<8B!sJ&!sH6!zw-CZ!sT$Checker_soundK!#Fz@1!sxA=!sx0C!zo<4fin!#OQt9stree_has!t%{L!#=mv5bp_s!#H9t4>!#?r+_ru!u/u32HM!#SVs43DLI!#SNu45S_op!#Yit46S_sta!t#h>GenB!wv$!#\q$gb1!#UOi!#OC0set!{0k!#iJ4!#]sn!#C#%8arr_fill!u$t8MAX_BITS!t$g!#h{%!}+-!#ox$!u's=sd_extra_base!#MD73no!zPz2!zPj!t$53!t$j!wM9!#JOg!#gJ1<bt!#nS%ens!#8fxt!#8ft26hr_l!#~&h!#5a07dli!#gFw!u%%hp!t#zd!t#h!$+2+9!y'p!z32:!z3'd!#5et3!#8di!u%;!z3v68DLI!#|3jB=Z_trfb!sD%A?!#[g'!s+%K!#Fz?!#Om/2!#K5C5Psatz06!sOK2!tLN!#MuF5!#M#H5!#KrD!spJ1!#:H76!#`f$!#Y+<eq_dec!#P~16Specif7sum!#kY&!t&69False_!#K1v;se!{:+!#{Z8or00!#\;73and!#^vu25hr_fcK!t[;2!y&F7!uA85!ve$!#Xu==pow_le_mono!#ewh=GenCodesModel7stf!$$ej!#3C0A!$,0,unfold".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition c15 (fc : arr) (n : Z) : Prop := forall i, 0 <= i < n -> 0 <= arr_get fc i < 32768.

Definition ubsan_dyn (X : deflate_state) (mb : Z) : Prop :=
  3 <= mb /\ 256 <= ds_l_max_code X /\ c15 (ds_dyn_ltree_fc X) 286 /\ c15 (ds_dyn_dtree_fc X) 30
  /\ (forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_fc X) i < 32768).

Definition fb_ubsan (s : deflate_state) (buf : option Z) (len last : Z) : Prop :=
  0 < ds_level s ->
  let X0 := tfb_X0 s in
  let X1 := build_tree X0 TL in
  let X2 := build_tree X1 TD in
  let X3 := scan_tree X2 TL (ds_l_max_code X2) in
  let X4 := scan_tree X3 TD (ds_d_max_code X3) in
  let X5 := build_tree X4 TB in
  let mb := tfb_mb X5 in
  let X6 := tfb_X6 X5 mb in
  tfb_branch X6 buf len = 1 -> ubsan_dyn X6 mb.

Lemma brl_lt : forall k code res j, let len := Z.of_nat k in
  1 <= len -> 0 <= code -> 1 <= j -> j + len <= 17 -> 0 <= res < 2 ^ j -> 0 <= brl code res len < 2 ^ (j + len - 1).
Proof.
  induction k as [|k IH]; intros code res j len Hl Hc Hj Hjl Hr; [subst len; cbn in Hl; lia|].
  assert (Hv : 0 <= Z.lor (code mod 2 ^ 1) res < 2 ^ j) by (apply lor_bit_bound; [lia| exact Hr| apply (proj1 (Z.pow_gt_1 2 j ltac:(lia))); lia]).
  assert (Hp : 2 ^ j <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
  destruct (Z.eq_dec len 1) as [C1|C1].
  - rewrite C1. rewrite brl_last by lia. replace (j + 1 - 1) with j by lia. exact Hv.
  - rewrite brl_step by lia. subst len.
    set (v := Z.lor (code mod 2 ^ 1) res) in *.
    replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    replace (j + Z.of_nat (S k) - 1) with ((j + 1) + Z.of_nat k - 1) by lia.
    apply IH; [lia| apply Z.div_pos; lia| lia| lia|].
    rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
Qed.

Lemma bi_reverse_lt : forall code len, 0 <= code -> 1 <= len <= 16 -> 0 <= bi_reverse code len < 2 ^ len.
Proof.
  intros code len Hc Hl. rewrite bi_reverse_brl by lia.
  pose proof (brl_lt (Z.to_nat len) code 0 1) as X. cbv zeta in X. rewrite Z2Nat.id in X by lia.
  replace (1 + len - 1) with len in X by lia. apply X; lia.
Qed.

Lemma loop1_nonneg : forall f blc nc code bits, (forall i, 0 <= arr_get nc i) ->
  forall i, 0 <= arr_get (gen_codes_loop1 f blc nc code bits) i.
Proof.
  induction f as [|f IH]; intros blc nc code bits H i; cbn [gen_codes_loop1]; [apply H|].
  destruct (bits <=? MAX_BITS); [|apply H]. cbv zeta. apply IH.
  intros j. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range'| apply H].
Qed.

Lemma loop2_codes : forall f s0 t a nc mc n,
  arr_len a = tsize t -> 0 <= n -> mc < tsize t ->
  (forall i, 0 <= i <= mc -> Len s0 t i <> 0 -> 1 <= Len s0 t i <= 16) ->
  (forall i, 0 <= arr_get nc i) ->
  exists a', gen_codes_loop2 f (set_tree_fc s0 t a) t nc mc n = set_tree_fc s0 t a' /\ arr_len a' = tsize t
    /\ (forall i, (i < n \/ mc < i \/ Len s0 t i = 0) -> arr_get a' i = arr_get a i)
    /\ (forall i, n <= i <= mc -> i < n + Z.of_nat f -> Len s0 t i <> 0 -> 0 <= arr_get a' i < 2 ^ Len s0 t i).
Proof.
  induction f as [|f IH]; intros s0 t a nc mc n Ha Hn Hmc HL Hnc.
  - exists a. split; [reflexivity|]. split; [exact Ha|]. split; [intros; reflexivity| intros; lia].
  - rewrite loop2_S. destruct (Z.leb_spec n mc) as [Cn|Cn].
    2:{ exists a. split; [reflexivity|]. split; [exact Ha|]. split; [intros; reflexivity| intros; lia]. }
    cbv zeta. destruct (Z.eqb_spec (Len s0 t n) 0) as [Z0|NZ].
    + destruct (IH s0 t a nc mc (n + 1) Ha ltac:(lia) Hmc HL Hnc) as (a' & E & La & U & B).
      exists a'. split; [exact E|]. split; [exact La|]. split.
      * intros i Hi. apply U. lia.
      * intros i Hi Hf Hz. destruct (Z.eq_dec i n) as [->|Hne]; [congruence|]. apply B; lia.
    + set (v := wrap16 (bi_reverse (arr_get nc (Len s0 t n)) (Len s0 t n))).
      destruct (IH s0 t (arr_set a n v) (arr_set nc (Len s0 t n) (wrap16 (arr_get nc (Len s0 t n) + 1))) mc (n + 1)
                   ltac:(rewrite arr_len_set; exact Ha) ltac:(lia) Hmc HL
                   ltac:(intros i; rewrite arr_get_set; destruct (_ && _); [apply wrap16_range'| apply Hnc]))
        as (a' & E & La & U & B).
      exists a'. split; [exact E|]. split; [exact La|].
      assert (Hv : 0 <= v < 2 ^ Len s0 t n).
      { subst v. pose proof (HL n ltac:(lia) NZ) as R.
        pose proof (bi_reverse_lt (arr_get nc (Len s0 t n)) (Len s0 t n) (Hnc _) R) as Q.
        assert (P : 2 ^ Len s0 t n <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia). change (2 ^ 16) with 65536 in P.
        rewrite wrap16_id by lia. exact Q. }
      split.
      * intros i Hi. rewrite U by lia. apply arr_get_set_other. intros ->. lia.
      * intros i Hi Hf Hz. destruct (Z.eq_dec i n) as [->|Hne].
        -- rewrite U by lia. rewrite arr_get_set_same by (rewrite Ha; lia). exact Hv.
        -- apply B; lia.
Qed.

Lemma gen_codes_codes : forall X t mc, tree_lens X -> 0 <= mc < tsize t ->
  (forall i, 0 <= i <= mc -> Len X t i <> 0 -> 1 <= Len X t i <= 16) ->
  exists a', gen_codes X t mc = set_tree_fc X t a' /\ arr_len a' = tsize t
    /\ (forall c, (mc < c \/ Len X t c = 0) -> arr_get a' c = arr_get (tree_fc X t) c)
    /\ (forall c, 0 <= c <= mc -> Len X t c <> 0 -> 0 <= arr_get a' c < 2 ^ Len X t c).
Proof.
  intros X t mc TLX Hmc HL. unfold gen_codes.
  destruct (loop2_codes (Z.to_nat (mc + 1)) X t (tree_fc X t) (gen_codes_loop1 16 (ds_bl_count X) (arr_make (MAX_BITS + 1) 0) 0 1) mc 0
              (tree_lens_fc X t TLX) ltac:(lia) ltac:(lia) HL ltac:(apply loop1_nonneg; intros i; rewrite arr_get_make; lia))
    as (a' & E & La & U & B).
  rewrite stf_self in E. exists a'. split; [exact E|]. split; [exact La|]. split.
  - intros c Hc. apply U. lia.
  - intros c Hc Hz. apply B; lia.
Qed.

Section BTcodes.
Variable s : deflate_state.
Variable t : tree_id.
Hypothesis HP : bt_pre s t.

Theorem build_tree_codes : forall c, 0 <= c < sd_elems t -> 0 <= arr_get (tree_fc (build_tree s t) t) c < 2 ^ sd_max_length t.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_trfb_ubsanA ()) [] "#0dGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16p,1tO1O2O2S17g003Y!s8%Q1!s%%2g0057S18g005US19Q19g006:S1:Q1:g006_S1;O1O1S1<O1S1=!s2%>Q!t',Q12!s4+Q18Q1:Q!so$!s%':Q!sa%?O1!s$%S1@O1S1AO1O2S1BO2!tZ+7DS1Cg007aS1D!sr'!tM&E!tA08!s>%2S1F!s3$9Q!sv$1S1GO2S1Hg008>S1IQ10Q1Fg008XS1J!sf&3O2O2g009lp,1sp,1tp,2HPO3g00;KS1K!s='O2S1Lg00<dS1Mg00>3S1Ng00?Qp,1sQ13!sm$@oS1OO2S1Pg00BJS1Qg00CkS1RQ1QQ10p-0g00DKS1Sg00EfS1T!uB,1S1Uf0p,1t!vc-3g00FFS1V!u\%6Q!sq1FdS1Wg00H?S1XQ1Xg00H^S1Y!su%Zf1p,1tf0O4S1[g00I=S1\!s;+3Q!tn$J[S1]Q1Tg00L6S1^g00LSS1_f0O1Q1EO2S1`O1!th'`O4S1a!s`%N0S1bQ!tG$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%jZO1S1cO1S1dO1S1e!#?u&!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$GS1f!#I_1O4Q1QQ1Nf0g00OKS1gg00OhS1h!#HT$!#LS&O2S1i!#HK$QES1jf0Q!sI%g00RXS1k!sg$SkS1lO2O3S1m!sS%UES1ng00U_S1oQ1!sz$!s-'nQ1M!s%$!s/80!s%$!sJAMQ1Mg00V?S1pf8fCO2!s:$1Q1IQ1Qf>g00W[S1q!#Mc&f0f8f7f5Q1Gf6g00Y5S1rp,1s!u>$ZRS1sf9g00[nS1t!s>%O2S1ug00]JS1v!sj$9g00^fS1w!sG&3S1xf?O<O3!tH,:Q!tC-4f3f!#P>'Q1g!#QX,@!w^'yQ1DQ1Ef5!w1%zf1Q!th'Q1uQ!t0-g00`ES1{!uF+5f?!t1%f1O9!sG%aeS1|!u_&g00c?S1}f0!#Qt,O4!tz'0g00dWS1~Q10f7O2S20Q1GO3S21!sI+Q!sD%6O2S22!sD&3!sD38O2S24Q!#R@+S25!sJ$0!#Sb$!#Pa$ejS26!t9$f0O3S27O2Q15Q27!v3'!s%/?O1S28!v?$29!s,%:O1S2;O2O2i201ipB1120S2<!t82Q!t3%1!t3%=!t3&=!t37!s%'2:!|>62>O2O2!t4%!t199!t1%?O2S2@!t4$?Q!s\/S2A!wZ%g=S2Bg00gWS2C!s`$O2Q1ZO2S2D!sH%h7S2E!s@&S2F!t>%g00hSS2GQ10f0f:O3S2H!#Y2'Q13f1O2S2IQ15f1!xO/2S2J!wi,!tz%Ff!w]$KQ13O3Q12f!#Sm%2L!sW%MpB1000i211f!u4$1!uj'!sk%=g00hjS2N!tf%iJS2O!s1&fS2Pf0O1!tp%Q!{T+!tG%E!vC%Rn010!s#$20000O3!vw'!t0+?Q!t''jCS2SQ2Sg00jaQ!#\O$g00k>!{-12S2TQ2PQ2RQ13O2O!w`,g00k[S2U!#Y?+!tS%V!tS9O2!s$=i223FC2pB2122i233DPfpB0123O2i243H!s5&4O2i253DL!s5%5O2i263FC!s5%6O2i271L!s3$7O2i283DP2!s5$8O2i293H!s5&9O2i2:3DL!s5%:O2i2;2Fl!s4$;O2i2<2s7!t^$<i2=2s6!s2$=i2>2s5!s2$>i2?2s4!s2$?i2@2s3!s2$@i2A1xi2B2s2i2C2mcn200112A00012112B12Ci2D2s1i2E3mc1!sG3D12Ei2F2s0!sx$Fi2G2FC!s2$Gg00m4S2W!#[r$Q1SQ1UQ1P!#\K2Q!#\F'S2X!sR'!#\O+Q1[Q1nQ!#9$y!#7M'Q1\f:!#7z$O3S2Y!#7[,Q1pf8Q1LO2S2Zf7f6f4Q1Gf5!#7<,sf8Q!#8t,2[Q!#8o%8Q!#8j,2\f9!#8j/Q1jQ1NQ1bQ1fQ1]Q1TQ1^Q1_Q2Y!#^5&2]O1Q2Y!tV$2]O4!v\0O4S2^Q1gQ1hQ2^!#=:12_!s=$_O1Q1kQ2_Q!#<}$!#:+-3f!~V$!#:+,!#9r&4O2S2`O2S2af0!u_,2[Q!u;0{!tf%Zf7f4f9!sv%f0O9!sC$|!vH&Q1}Q2Z!#9h3!#9,45O2S2b!#9K%c!#4`,0!#9A/d!#6|86!~2%e!#8/%eQ!#8j$!#6y&f!s\8Q1pf9!xJ&g!sg%h!sg&hQ!#8@D8!sY%i!sY&i!#8=1j!u^$BQ!#83$8!#83%!s;$E!s8+!s~$!#7{&!z;$k!sH$!#7Y2Q1Lf1O3!#7W$!#7M&l!#7M$!#7H6h!#6>$Q2O!s+$!#79$9O3!#760Q1L!u:%m!#77Ci!sw'SQ!#6g%m!#6g-!#6K1S2n!sj'S2o!#6K8S2p!s/%!#6@&!#69&!#62&!#6'&!#5~&!#5w&!#5p&!#5i&!#5c&S2q!#4q6!sE$E!s+$Df0O5!#3f0WQ1Zg00nTS2r!#4-%2XO3p,1tg00o1S2s!s=-O4S2tQ!t69Q!#5C'2t!s/'q!tE$!tQ%B!tK%!#4|~!#4|'Q!uC,t!uC%Q!u>,tO3S2uO3S2v!#5?-!#559!~T$Q2u!#4jIv!#4j'wO1Q2v!t%%w!#4j5x!#4j&x!#4j2y!s=$y!#4j%y!#4j%S2z!#4m<!#4X5!u&/!#4Y-Q2u!#4Z,!zCkS2{!zF%S2|O2!xU/2|!#3}3Kg00oN!#?w+S2}!s/'~f6O3S30!#3[$30g010cS31Q1Eg011@S32!#6H&S3!}6$f0!t9,{!ycu!y;2g!#;J8uQ1x!y;4!wwM!sf4{!t<,!ww21!#9S2g!#9S9!#9;$!#9#$!#8O=:Q1L!#DA%34!w<&4!#8L3!#7t%D!s+$!#H`%Q2HQ!#7&=34!#61&!#G+,!#6g:!#5{:!z[g!uk32~f:O3S35!ud&5Q!y_,!yN{1pf;!#<X$36!#A|:;!#A|-37!#A|&;!#A|-38!y|^37Q!sf1!y|%!t`$!y|B36!y|a<!us&!#P4$3:!wA&:!z#;!#>u&;O2S3;!#>x1;!#>x3<O3!zI@:!#>M6<!#>M-!zW~!zW6!y|z39f8!yr9<!yr0<!yr'<!yr0=!yr_<Q!sf1{!t`,!yrC9!yrA5!yrB=!#4p,>!yo&>!yo5A!yo0<O2S3?!yo2<!yo4=!yoB>!yo7=!yoG1!#UB-n!#T+F!z'Y!vO32~f>O3S3@!vH&@!#5T<!#5Ke>!~V&Af:!zW9>!zW0B!zW'>!zW0C!zW_BQ!sf1!zW&Af:!zWDA!zW@1!#N|,:O2S3D!#Nh,!zrB?!v6&!#[W$3F!wS&F!#N5E;!sY%G!sY&G!{P5!{J'!{s$!{G0>!{G4?!{GBF!{G7?!{GP3G!{Gz!#6;qEf;f7!zb7?!zb0H!zb'?!zb0I!zb_HQ!sf1{!t`,!zb87!zb,E!zb51!zb9;O2S3J!zbM@!#6V,K!z+&K!z_F<!sY%!{F$M!s\$L!zb=?!zb4?!zb4@!zbBK!zb7@!zbQL!zbx!vt32~fBO3S3N!vm&N!#6{3!#6reA!#3b%Of=f9!{67A!{60P!{6'A!{60Q!{6_PQ!sf1!{6&Of=!{699!{6,O!#qT8!{&&9O2S3R!#^d$3SQ!{N8=O2S3T!{NMB!vN&U!zv%V!wb&V!{QF>!sY%W!sY&W!{N=A!{N4A!{N4B!{NBV!{N7B!{NQW!{Nr!#6yhUf>f:!zi%6!zi0B!zi0X!zi'B!zi0Y!zi_XQ!sf1{!t`,!zi8:!zi,U!zi:3D!z_$Q1!#ff6>O2S3Z!z\3<!z\<C!#7+,[!y~&[!zYF?!sY%\O2S3]!s\$\!z\=B!z\4B!z\4C!z\B[!z\7C!z\Q\!z\p!vl32~fFO3S3^!ve&^!#6|,!#6sbD!#3K%_f@f<!{0%8!{00D!{00`!{0'D!{00a!{0_`Q!sf1!{0&_f@!{09<!{0,_!#6s?<O2S3!#nY%3!#nY-4!{N+!sU/@O2S3d!{H2!z_%!#~X+;!z~BQ1pfE!vr&e!{1%f!w}&f!{dFA!sY%g!sY&g!{a=D!{a4D!{a4E!{aBf!{a7E!{aQg!{aj!#7-_efAf=!$25$9!z|0E!z|0h!z|'E!z|0i!z|P1z!z|0hQ!sf1{!t`,5!z|7!tu%!z|$e!#7-:T!z^+!#>j$!zd/AO2S3j!zd8!y_/:!y_%k!y_&k!zxIF!#7[,l!sa&l!zuFB!sY%mO2S3n!s\$m!zx=EO2S3o!z{2E!z{4F!z{Bl!z{7F!z{Qm!z{h!vg32~fJO3S3p!v`&p!#f#E!#7MAG!#3Y%qfCf?f7Q1Gf;!{O0G!{O0r!{O'G!{O0s!{OQ!$#A,7!u6'!{^+rQ!su1!{^&qfCf7!{^7!u+%!{^$q!#7\??O!$9Y%3t!sA,3J!#7Y7CO2S3u!{s8!#O%+!{_GH!v~&v!{/%w!x$&w!{bFD!sY%x!sY&x!{_=G!#7Y3G!{\4H!{\Bw!{\7H!{\Qx!{\b!#7HVvfDf@f8Q1Gf<!zw0H!zw0y!zw'H!zw0z!zwB4!zw<8O!zw3yQ!su1{!to,8Q2u!sr%!zw-!u+%!zw$v!#7W:d!#7W+!#O=3DO2S3{!#7WC=!y]%|!y]&|!zvII!#7W,}!sa&}!zsARO2S3~Q15Q2R!zj=H!zj4H!zj4I!zjB}!zj7I!zjP2R!zj`!vP32~fNO3S4!#}=%40!#7@B!#77;J!#37$41fFfBf:Q1Gf>!{>0J!{>/42!{>'J!{>/43!{>B6!{><:O!{>242Q!su1!{>%!to$:Q2u!sr%!{>-!u+%Q1}Q41!#77?B!#77&4!{Y/Z!#777FO2S45!#778!#O4'!{?GK!v~&!$8/$4!$JE%47!#77EG!sY%8!sY&8!{K=J!{K4J!{K4K!{KA47!{K7K!{KP48!{KZ!zpM46fGfCf;Q1Gf?!zf0K!zf09!zf'K!zf0:!zfB7f3!zf:!xZ$!zf09Q!su1{!to,;Q2u!sr%!zf-!u+%!zf$6!#6~:u!#6~+!#>s,!zQ%GO2!#6{C@!yI%;!yI&;!zbIL!#6{+4<!sa&<!z_FH!sY%!$QL%4=!z_=K!z_4K!z_4L!z_B<!z_7L!z_Q=!z_X!vQ32~fRO3S4!#{3%4>!#6|9!#6s;M!~s&?fIfEf=Q1GfA!{30M!{30@!{3'M!{30A!{3B9f5!{3:=O!{33@Q!su1!{3&?fIf=Q2u!sr%!{3-!u+%!{3$?!#6s?EO2S4B!#6v%C!sD,3j!#6v7IO2S4D!#6v8!#NO'!{:GN!w%&!#x/$4!#x/%4!#x/FJ!sY%GO2S4H!s\$!#x2=M!{@4M!{@4N!{@B!#x27N!{@Q!#x2R!#6hDEfJfFf>Q1GfB!z[0N!z[0I!z['N!z[0J!z[B:f6!$b&1!z['!w0$!z[0IQ!su1{!to,>Q2u!sr%!z[-!u+%!z[$E!z[:45!z=+4!zr4J!#6hEC!y;%!#w>%4K!zTIO!#6h,L!sa&L!zQFK!sY%M!sY&M!zN=N!zN4N!zN4O!zNBL!zN7O!zNQM!zNP!vI32~fVO3S4!#wN%4!#wN1!#6W;P!~T&OfLfHf@Q1GfD!zz0P!zz0!#vy'P!zz0!#vyB<f8f4!zz8@O!zz3PQ4!#w05!to$@Q2u!sr%!zz-!u+%!zz$!#w0@HO2S4!#w0%4!#_D,3{!#6W7!v5$T!#6W8!#M['!{%GQ!w%&!#wT$4!#wT%4!#wTFM!sY%WO2S4X!s\$!#wW=P!{/4P!{/4Q!{/B!#wW7Q!{/Q!#wWJQ!zT:4UfMfIfAQ1GfE!zJ0Q!zJ0Y!zJ'Q!zJ0Z!zJB=f9f5!zJ8AO2O2f!$q5,4YQ!su1{!to,AQ2u!sr%!$q3%Q1|!u+&!zJ$!#vi:4!#vi$S4[Q11Q!#=w-!z5%MO2S4\!#6LCF!y0%]!yc&]!zIIR!#6L,!#sZ%4^!zFFN!sY%_O2S4`!s\$_!zF=Q!zF4Q!zF4R!zFB^!zF7R!zFQ_!zFH!vD32~fZO3S4a!v=&a!#6G,!#6A8S!vs%OfKfCQ1GfG!zr0S!zr-!zo'S!zo-!zlB@f<f8!zl8D!td$4!t;0T!t;6T!t;:{!u6'T!#4N%bfPfDQ2u!tB%f4!{<+LfD!{<'b!{<;!#nw$S4cQ11Q4!#nz3PO2S4d!{<DI!y~%!$fS%4e!{<IU!u7&f!sd%!#vA%4g!{?FQ!sY%hO2S4i!s\$h!{?=T!{?4T!{?4U!{?Bg!{?7U!{?Qh!{?M!yh6Af=f9!yh8E!yh$!$680U!yh6U!yh@4ffQfEQ2u!t8%f5!y^+MfE!y^'f!y^;\!y^&j!y^$[!y^3QO2S4k!y^8!#K@+!yJGV!#5`,!#uF%4!#uFFR!sY%mO2S4n!s\$!#uF=U!yG4U!yG4V!yGB!#uC7V!yGQ!#uCF!vB32~f^O3S4o!v;&o!#5^3!yl0Cf?f;!yl8G!s\$7!yl0W!yl6W!#4VBX!~E&pfTfHQ2ufD!#4X$!yv+PfH!yv'p!yv;!#kv$S4q!yI$!#ky3TO2S4r!yv9!#B_'!yvGY!t{&s!yF%t!vd&t!yyF!#DV%uO2S4v!s\$u!yy=X!yy4X!yy4Y!yyBt!yy7Y!yyQu!yyK!#3'%sfUfIQ2ufE!#3,$!x3+QfI!x3's!x3;k!x3&w!w^$j!x33UO2S4x!x39!#@L'!x3GZ!#3',y!x0&y!x0FV!sY%zO2S4{!s\$z!x0=Y!x04Y!x04Z!x0By!x07Z!x0Qz!x0D!v@32~fbO3S4!#th%4|!#3%,!}l+[!vb%WfKQ2ufG!#3/$!x\+TfL!x\&1pf\!sQ$!xc;r!xc&}!x6$q!xc3XO2S4~!xc9!#=p'!xcG]!}p%50!x3$51!uS%51!xfFY!sY%2O2S53!s\$2!xf=\!xf4\!xf4]!xfA51!xf7]!xfP52!xfI|fUfM!wr&5!%>O9Q4x!wk%5!s:$!}V%!wk/YO2S5!#s'8!#<<+!wkG^!}P,56!wh&6!whFZ!sY%7O2S58!s\$7!wh=]!wh4]!wh4^!whB6!wh7^!whQ7!whB!v>32~ffO3S59!v7&9!}N-|fWfO!}%,_!}%@~!x<&:!wg$}!x<3!zn$!x97!#:T'!x9Ga!x9-!#q=%5;!x9F]!sY%<O2S5=!s\$<!x9=`!x94`!x94a!x9B;!x97a!x9Q<!x9G!sQ%!#eF$S5>Q11Q5!#]d3]!wC;!#9g'!wCGb!wC-?!wC&?!wCF^!sY%@O2S5A!s\$@!wC=a!wC4a!wC4b!wCB?!wC7b!wCQ@!wC@!v<32~fjO3S5B!v5&B!#G#0!wN'[O!$%Z%5C!wo$:!wo3`!wo:!#8p+!woGe!wo-D!t`&D!woFa!sY%EO2S5F!s\$E!wo=d!wo4d!wo4e!woBD!wo7e!woQE!woD!{|%!w,/a!w,;!#85'!w,Gf!w,-!$n-%5G!w,Fb!sY%HO2S5I!s\$H!w,=e!w,4e!w,4f!w,BG!w,7f!w,QH!w,>!v:32~fnO3S5J!v3&J!{t,5!#cJ3d!wR;!#7N'!wRGi!wR-!#s<%5!$kTF!$SC$5!#s4%5!$kQ=h!wO4h!wO4i!wOB!$kQ7i!wOQL!wOC!vz-e!vz;!#7,'!vzGj!vz-!#uz%5M!vzF!#_I$5!#sl%5N!vz=i!vz4i!vz4j!vzBM!vz7j!vzQN!vz<!v532~frO3S5O!uS&O!#8?8g!wG;!#6]'!wGGm!wG-P!t?&P!wGFi!sY%Q!sY&Q!wG=l!wG4l!wG4m!wGBP!wG7m!wGQQ!wGA!vZ%!#62'!vZGn!vZ-R!v#&R!vZFj!sY%S!sY&S!vZ=m!vZ4m!vZ4n!vZBR!vZ7n!vZQS!vZ:Q!zy5vO3S5T!uQ&T!$ff0!u}1d!u}%U!sR&U!w;Iq!w;-!#za%5!#zaFm!sY%!$s7%5!#z^=p!w;4p!w;4q!w;B!#z^7q!w;QW!w;?!v97r!v9-X!u^&X!v9Fn!sY%Y!sY&Y!v9=q!v94q!v94r!v9BX!v97r!v9QY!v98Q!zL5zO3S5Z!uO&Z!zL>Q1pft!v^-!$rO%5!$rOFq!sY%\!sY&!$rL=t!v^4t!v^4u!v^A!t|+u!t|+!vo7u!voQ\!vo=!ue4r!ue%!#~1%5]!ue=u!ue4u!ue4v!ueJv!ue@v!ueQ]!ue6!yT6~O3S5!$$-%5^!#4z>t!v2%_!sR&!$#|=x!v24x!v24y!v2Jy!v2@y!v2P!u>%u!ss%!v;8!u9+y!u94y!u94z!u9Jz!u9@z!u9Vv!u98!xL5p+01CO3S5`!w{&`!xO,!ua+{!ua4|!ua4}!uaJ}!ua@}!uaVy!ua<!tz%}!tz4~!tzJ~!tz@~!tzVz!tz6!w[9GO3S5!$-u%5!$-u,!uJ$p+01@!uM3p+01B!uPI!sQ$!uS?!sr'!uVS}!uV;!tt0C!ttMC!ttCC!ttV~!tt4!wJ9KO3S5b!wJ&b!#5P/!uD-E!uDMF!uDCF!uDU!wq$!uG9!tQ7G!tQCG!tQYC!tQ2!vp9OO3S5c!vp&c!#9B0!ty4I!tyCI!tyYF!ty2g012_!#ux%p+01!$g:$!sP%yQ2ufufqfmfif]O!%_s'E!#8<$2fy!#ku-2g0146!sq-K!sq+GfzQ2ufvfrfnfjf^!sq&!st%8!&]7&!&\O$5dO1S5eQ!%gR+Q12!s4+!sU&!sK%fO1S5gO2S5hO!&^=033O2S5i!tb$5Q!tb-L!tb+Hf{Q2ufwfsfofkf_O!%bJ-u!wl%2u!uW36iS5jQ1Q!t9,10Q1P!s8$SQ1Tf1!&ZK&f!%~a0!%qp'O2S5k!%qr$!%oP'f0!%oO1f0O3S5lO4S5mQ5kQ5l!t6$!%p&+f1!sX%!x<$1QQ1a!s+$bQ!&:{&f6O!&:t$i!s+$!&:$$17GS5ng018[S5o!sO%O2S5p!sX$5O!&&<$<!&&f$!&&`$!&&Z$!&&T$!s+$Ci2H2p!&+v$Hi2I2p1!s2$I!&%~&J1E!s1$JS5q!tJ$!#H41K!tF,rp+01VO3S5s!{}&s!{}&i2K1dpB012KQ!w7&!$1X+xftfp!{c+!$1X-|!|a$l!$1X-p+01M!$1[4!s=&!$1^0!t}8Q5nQ!v@%Q2u!w<%!yX%!u/$!$/u%5t!u/&!u&&2X!w}$!x'/LQ1M!zD&Qf0O2Q1Mg01:0!uM'!&d&%!}g&1~!s+$r!u,,8Q28O1S5uO3!%pC$Q1pf0f3!sp$!s\$!%v</f6!y8&5O3S5!$Cp-!#7`$Q!ux$p+01EQ1Gp!#3y$!$5/,1!$Kh-5w!$52&1!$Kh-5xf5!$54$!tL%!%vW9!td/7!td&6O3S5yO!%vo%5zO1Q5y!w'$5z!%vo45{!%vo%5{O!$c]'O2O2S5|!s=$|O1Q1kQ5|!&+[4p+01Bf}fy!yH7p+01F!yK$u!ut02!ut0}!ut'2!ut0~f6!ut%{!sC%p+01S!#5F$7p+01Cf~fzfvO9Q1|p+01Pp+01!$8#%f3!#3a,S60O4!x@$!#Jr05!~f$6!$+#%6!$+#0S62!#E|+6O!#E|$S63!#D$%7O2S6!s{$!&&u9f=f1O3S65!&&w-!#=`0!#94'!#uJ'!%rm+3|!#9j:!u:&g01;FS6!|T%!s%&g01;dS67Q1gf!x6/1pB0000i2L3acc!|R$LS68f:!wM,5S6!$#+%69Q31Q1E!{y$9O1S6:O2S6;!#3>$M3FCE!tY$Mi2N2FF!s2$Ni2O2ND!s2$Oi2P2L!s>%Pi2Q4RFC!vr%Qi2R2Z!s2%Ri2S2HR!s2$Si2T2E7!s2$Ti2U2E!uc%UpB212!xf%Q1pg01=6S6<Q10O1f2!}O;5!{i&4!ze0!}L%!y9$Lp+01D!}L&H!zV/Q!t'&!z\/6=!z\&!sC,!zb,6>f4!}XF5!&%1'6?O1Q5!sv&?!}@56@!}@&6@!}@26A!s=$A!}@%6A!}@9Af|fx!}@;!$I,$t!uh,6=Q6>!#3j&!|t-R!}n$f6!~:+fu!|t+O!}8$Q1GQ!|d$!|4-!v?'!|:+B!|:%!s>,S6!sN$!#F_%!s>+3S6D!|R9<!&4H2!|OC!#CL,!t,/E!|f,L!|f9g01=Vp!#8z2!#36&!|u+68!y:55S6!$oj%6FQ!|6%e!|r$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!{V&!t9$!&2#-!{b%>nS6!vW$!#_#$6Hf7!{i;:!{i&9O3S6I!{l4Up!#:?&I!{l&M!{l1!t5$3!#4n$!%,{/6K!{s+!%,|/6L!&=S&!#:HK;!tr&:O3S6M!|-+NO1Q6M!t1%N!|-6O!|-'O!|-3P!s=$P!|-&P!|-9F!{9&!|1;J!|1$y!v,64f2O3S6!$b8/6R!v,+!$b9/6Sf:!|c4Wp+01Kf;!|N$p!#:^&!|f+Tp!#Gf$!|f7!tO$8f6O3S6!$VZ&S6U!|m'!sE$9f7O3S6VO2S6W!|t0!s-$;!x{%XO3S6Y!|{9A!|{`!t4$<!x=%ZO3S6[!}&,g!#:jA!|n1Z!|i0!#fs%6\!|i&!#9r$!#9l$!#9f$!#9`$!#9X$!#9R$!#9L$!#9F$!#9@-f0Q1p!ty&!~~0]!#=x$!|Z79!zf&8O3S6^!|Z4!w}$!#?`'!x2&!yS42!t;/_!yY0!%X=&Q6_!yY0af8!|`F6I!|H+bO1Q6I!sq%b!|H6c!|H'c!|H3d!s=$d!|H&d!|H9!|,$Af|!|H;I!|H$x!#3O6!us/e!us0f!us+e!us0g!#3U&!|N-V!}V$f:p!}}-fy!|N+Sp!#Rr$!|N<7!tU/!$+?&S6i!|T08!sK/jO2S6k!|Z5:!sK/lO3S6m!|`9@!|`e;!t:/nO3S6o!wH+4;!#:j;?NS6p!wi$!w4&!x`,S6qO1!}1:n!}10r!}1&r!#:tz!uZ&6Q6HO3S6s!&4,$!}<7>!}<&=O3S6t!}<4Yp!#:u&M!}<&Q!zG67Q6JO3S6u!zB0v!zB+u!zB0wf=!#:qQ?!ts&>O3S6x!}O+yO1Q6x!t1%y!}O6z!}O'z!}O3{!s=${!}O&{!}O9J!{w,!}R;N!}R$}!v168Q6QO3S6|!v10!#NO&Q6|!v10~f>!}M4[p+01Of?!}5$p!#:z,!}P+Xp+01P!}P><Q6TO3!}H'70!}H0=Q6VO3O2S71!}@5?Q6XO3O3S72!}89E!}8e@Q6ZO3S7!t5$!%$&+!&bH<!|h773!|h/7!&AV%75!#:sq5Q6]O3S76f:!|X;=!zc&<O3S77!|X4!ws$!#?r'!x$&!yM46Q6_O3S7!&]4/7!%C`&Q7!&]5/7:f<!#:iFt!|@'7;O1Q6t!sq%;!|@57<!|@&7<!|@27=!s=$=!|@%7=!|@9Ip!#:n'!|@;M!|@$|!#3K8eO3S7!&6\/7?!uq+!&6]/7@!#3K&!|@-Zp+01Nf>p!}s1f}!|@+Wp+01O!|@>;Q6h!|@-A!|@0<Q6j!|@%B!|@5>Q6l!|@%C!|@9D!|@e?Q6nO3S7DO3S7!#N9,x!|@:!#:H$67Q!#:8$!#:G'7F!#:G:7D!|]0!$HO%7G!#:Gs!|g'9!|o,!s-$1f0O3!vf%H!&8I$!|z7A!|z&@O3S7!#NF4\p!#5t-p+01T!z/6:!}&,!s-$2f1!tI'!#NZ/7!#NZ'7!#NZ/7Lf@!#:gQB!u-&AO3S7!#NZ'7NO1Q7!#NZ$7!#NZ57!#NZ&7!#NZ27P!s=$!#NZ%7!#NZ9M!}R,!}M;Q!zO$!}o%!vG4;!}X,!s-$3f2!vG'!#Nt/7!#Nt'7!#Nt/7SfA!}c4^p+01RfBp+01Np!}h1!}f+[p!#]9$!}f<?!tq3f6!ti%!}y+T!}y0@!~%,!s-$8f7!sV'S7U!~45B!s-&>!yJ'f9!sV&3S7V!~G9H!~GeC!uU3f:!tC'WO3S7X!#F%+=!#F%;@fS7Y!t%$!#qT&JO3S7ZO2!tP%fIQ7ZO3S7[eQ7[g01A@S7\Q2B!':S+3;O1S7]O1S7^O1S7_!$,%%2Q1C!s%%g01AgS7`!sQ&a!z],!s09!{V$bg01BGS7cg01BlS7d!tt$BQ7`Q12g01CKS7eQ7_!vK$Cf0!sg,pB012AS7fQ!s%&aO1S7gO1S7hO1g01CmS7iQ7dQ!s{%10Q1XQ7`!s%$fg01DRS7jQ7^Q7hQ!sO=Q7jQ7]Q7g!sJB3;Q7aQ!w+%7aO2O<O<O<Q1ZQ1E!s=&!uh%kO<f4O4Q!uq$E6S7lQ3?O!#7$&7`!s4$S7mO2g01E[S7nQ1E!#yB,S7oQ15Q13!sv&p!s`&!#yd-!sE$3!{0$q!z1%S7r!s/'s!sW&!se%tg01FCS7ug01F_S7v!t</f1O3!#iN&V2Ha!w:$VS7wQ7tQ7u!tH'3!{?0VS7xQ!u+%6:O2S7yQ!ts+6:!tm+6;!s\'S7z!s/'{!t#&!tU%6:!tO,!tI'|!tI0!sk,!tI'}g01GCS7~!#6o2Q!#6o%PO3O1S8!wU%!sm&80O2Q7t!v7'!#7S3S!sb&RO3!#7P%!tE-000f2Q7Yg01H4g01HZ!v|'O2Q7peS81O1S82Q7zf5Q!s3%3Q7rp-!#<Y$<g01I;S84O1Q1oQ84!z|$IgS85Q10Q!s+$g01JES86Q10O1f1!s;%Q!s6+g01JcS87Q10f1O2S88O4O4S89f1!sK'O4g01KAS8:!s5$g01K_S8;g01LCS8<!s;'LnS8=g01MMS8>Q8>g01MmS8?g01NMS8@Q!sQ&Q8=Q!sG$Q!sB$O1S8A!tv%O\S8B!{U$3O2S8Cg01P?S8Dg01PfS8E!sA$:Q5d!{3$8F!tg$QIS8GO7g01QiS8HQ8>O1Q8;!t<7Q!tS9Q!tN'RKS8I!v<$!s+/FQ!tc&!#A0'8JO3Q!s'-D!sH'EO2S8KO4Q8GO7Q!t[&g01RnS8L!tI7f3O6S8MO8O8g01SR!sJ,?O2S8Ng01T4f!y;%Q2!s5$fS8O!#6{$!s6$UFf0f2O2Q8OO3dg01V!#AY$3f1O3O4S8Pi2W4__ffpB212Wi2X8__varmap!s8$Xi2Y5__wit!s5$Yi2Z4__x1!|D$Zi2[4__p!s4%[!z6&14!#7c-!#tz-!#7U;f3!{[/!}$$Z!s+$[S8Qf!#NU8fEQ67!#ER%!#EC$!#@C'1O5S8!$V2%8R!#E-%Q7`Q3oO1f8f9O4i2\7__arith!uO$\i2]7__sat1!$'F$]i2^!s7&!'-E$^i2_6!s7$8!s6$_i2`!s6%9!s6$`!sL'a!s]&!$+&$a!st'b4cstr!s4$bi2c3LF!s~%ci2d6heq_mc!s6$d!#G\9!%5d,5S8!$X,%8S!#G\fi2e1!'2Z$ei2f1!#y[$ff1f0O2i2g1zn10112e0102!&zw$g!sQ$h2l!#6=$hi2i1b!s1$i!s]%!sX8!sR'j1!#8?$j!sR>fnfjfffbfNfFfBf>f:!%+}%!#6H$s!#C<%!#DH+8!$Xe%8T!v1&S8UeQ8Ug01VQS8V!#9o$Q2NQ2N!so,2N!#Bi%!w1'!w7&!#|u$g01WlS8W!#Im$O2!#|}%12!s+%LS8Xp+01V!#E`+5!s1+!#Aj0S8!$UW%8Y!tm&f0!$-%-5O!#KM98!#8p%7O3S8Z!#KM3Sp!#w}-p!#du$!#H+&5wQ5xf7!#TnF^!#JG&8[O1Q6^p,1tQ8[!#JG48\!#JG%8\!#JG18]!s=$]!#JG$8]!#JG8Dp+01@f{!#JD:H!v:$w!u;-}Q5~!#jn&!#IS,Up+01If9p!#iV,fx!#IM'Rp!$<`$!#IM+63Q!$'{@?f1O3S8^!$'{Y\!#\BB1s!$';-2S8!$R/%8_!#4Q&!~X58X!&u?-5S8!$Mf%8`!sZ&i2k3ROL!t:$k!s+$!#\yY!vr$Q1p!#i&&f4!zQ/5y!z94!w$$Np!$EU$G!w5&!$$+06!z9F8Z!z9+aO1Q8Z!z9%a!z96b!z9'b!z93c!s=$c!z9&c!z99Cf~fz!z6;G!so%dfv!u;37!z94T!zg$f8p!{6-fw!z9+!#}4'!z9,BQ!$%t$!$%b:>!z9%e!z9N!$%N-W!#cUC!%yC%6=!yM&g01YGp!$%i0S8f!z@8!$/c45S8!%SF%8g!#9w/k!s+$!#m|oH!'L7$!#5r6<!#5r%;O3S8h!z_4Wp!#sa-p!#_}$!xJ+KQ6Lf;!z_F77!z_+iO1Q77!z_%i!z_6j!z_'j!z_3k!s=$k!z_&k!z_9H!yg,!ze;!y0$f{!u>-RQ6S!#ez&!zb-Yp+01Mf=p!#db0f|!ze+Vp+01N!ze0UQ!$#e$!$#L:C!ze%l!zeO!$#1+4K!#5xD!$#$/2S8m!y}&m!#5y>!#Wh%=!xw%n!zf0!%QP%8o!#kt-!#6#_!#kz%]!'BH$!zV'6M!z>4!w#$!#9~'!w4&!w~+`Q6a!$,@&!#5w@h!z>+pO1Q8h!z>%p!z>6q!z>'q!z>3r!s=$r!z>&r!z>9!#r\&!z;;K!sr%sfz!u>-fQ6g!|V'!z>-X!zl$f<p!{>1f{!z>+!#xA'!z>,iQ!#}I$!#}&:B!z>%t!z>O!#|a+3m!z>Gn!z>0!$Qd%8u!z>'!#}0%!yx&Q!#DJ%<O2S8vO2O1!z_?<!#~N,8w!ze0!&IU%8x!#6M~1pQ6sf=!#6M:@!#6M%?O3S8!#>-4[p!#oD-p!#HN$!xu+vQ6w!'az&!#6M@!$-t'8zO1Q7!$-t$8!$K`58!$K`&8!$K`28|!s=$!$K`%8!$K`9L!z:,!{8;PO!#hb%@!uA-}Q6~!#k=&!{8-]p+01QfAp!#ie0p+01A!{;+Zp+01R!{;/70Q!#{D$!#{,:G!{;%}!{;N!#zi,48!{;F!#z`-2S8~!z'&~!#6SEAQ8nO3!zj/9!&F\%90!#6Qq76!'30$!#6Q'x!zB4!v}$!#:W'!w2&!x#'79Q7:!$$t&!#6Q@!$R|'91O1Q8!$R|$91!zB592!zB&92!zB293!s=$3!zB%93!zB9!$&4,!zB;O!su%4f~!uA-?Q7@!|]'!zB-\p+01Pf@p!{E1p+01@!zB+Yp!$/j$!zB-AQ!#yF$7CQ!'e\&!ys=!#E/+4]!ysG!&l1/9!$%U%95!#600!#ZJ$!#662@O2O2O1Q!#6:D@Q8w!zF2!%U%%96!#62ypQ7Hf@!#6+:C!#6+%BO!$Py4^p!~i/p!#Uy$!xJ+KQ7LfB!#w}QD!t=&CO3S9!#Eh'98O1Q9!#Eh$98!z}69!z}'9!z}3:!s=$:!z}&:!z}9Op!{&+!z};S!su%;p!{J%!u\+RQ7SfC!{$4`p+01Tf!zq$!$T@+!{,%!{$+]p!#QC$!{$-TQ!#v:$!#uh:Jf1O3S9<!#6DN!#u9,G!{OG!%nO-S9!#Mi%9!#Mi&Q!#u`1MO3S9>O!#u`&LQ9>O3S9?eQ9?Q!#u[2?O1S9@O1S9AO1S9B!#u[3Q7m!x-,!s09!y#$CQ7cQ!#uD0Q7eQ9BQ!#u#+mO1S9DO1S9EO1!#t,A9AQ9E!sJC@Q9D!#tuB?Q7m!#tu&m!#tu2kO<f5O4Q9CQ7l!$_^%=O2S9FO!wG'7`Q9F!u_$7oQ7sQ7wQ7xQ7yQ7{Q7|Q7}Q!#qQ4T!|C&SO3O1S9G!#qQ-9G!#qQ@V!sb&U!#qQ9Q82Q7zQ!#q$0Q!#p{-!#p[2Q89O4Q!#p6%!#nCVQ8CQ8DQ!#oQ$5fO2S9H!#me1!s}YI!s+39HQ!#o,5!#nz2Q!#nZ$Q8NQ8PpB212W!s+$X!s+$YpB012Z!s+$[Q!#l698XfF!#l6+!#8v;O!#8v&!s5%K!s51G!s5%O5S9I!}K&I!}K+`!ye&FO2!#lk&!tm$\!#k_$!s+$^!s+$_!s+$`!s8-a!sJ-b!s+$!#kj<!#:H'D!$+62f;!$&7$!#:[/!%S%%9J!#:[l!s2$!sn%f!#kLC!s+$i!sMI!#kn?pflfhfdfPfH!%|Z%1O:Q8fn0112i!sS%0!#oQ$i!#6M,!$s0'!&3@-S9!%Tq%9K!v5&S9LeQ9Lg01Z_!xZ$3p!#_H&Ef5p!#fu&ftfhp,1s!$2x-!#9:%!#7X,M!tE-!&,u-S9N!&cC%A!tp$!&n=7!#5'$!s/+!#9t$QQ5o!#;y1!$S22g01\@S9Op+01IO1!$S+0p+01Y!tr0P!tr-Y!tr0Qf9O<p,1tO2!tA3f3!$TJ,!t9-!uL%!'vZ'g01]US9R!vg$7!sL$f|f3O5!#<;'f1!}7$CQ9Pg01^mS9S!sS4!|y$3!sY,0!#<=%!#pq'!sh&Qg01`ES9T!sh0O4!}p$9Q!#<_2!#=g+!%SH$2O2Q!$w7$!w4%4Q15f0Q5u!y,%U!yb,!#>?$4!#>?$V!#8/$9V!v-$:!+^2&9W!#>O1iO2S9XO!%<0%i2l3SL'!{T$lO2i2m3O!s5&mO2i2n3BC!s5%nO2i2o3D!sD&oO2!vw%a^S9Y!u`$5Q1fg01c8S9Zg01dQS9[!ww2!$kp0!ww%EO1!$ke-9MQ9Nf5O<S9\g01eoS9]!v%$rQ9\O!%%7$Cg01g!#Jv'O2S9^Q1!wh$S9!%,O%kQ9_Q1hQ9_!#>b$3O4S9`Q1C!s;$`!#DC-S9aQ13!+_021h]S9bQ1fQ9`!uU%g01j8S9c!x\&!%+m'!se%8g01kWS9d!y4+13O3S9eO1S9f!vJ%l0!%,K,ff2f1O4S9gg01mJS9h!t5$8Q1T!$3A+1S9ig01nd!sV$!$2e-4S9j!st-OO6!xU'i2p3s10i2q3ovf!'vY2p12qO!#RZ&!~O`!$g}3!x>%JO1!$gr0p+01!#cc/9k!~J-Z!~J0lf:O<S9mp!~M7Ff3!t<9!~M&!#b3%1Q!~H&8!sG$f}!~H:kQ!~C&!sN/!~CKlQ!~>&!sc'!~>'l!~>4!||,!|u'!|n'!|g'!|`-Q!|[&6!z8$ZQ!|Q4!%#]0!u{%FO1!%#R0p!#N8$!w9+!w6-!#}J,3f6O<S9nQ!|p,n!|p%!|^-op!|^'o!|I$o!|^-p!|^'p!|^1q!|^4Q!|Y&!%24$6Q!|T6!s[$8Q!|:$Q9gQ!{v&9Q9iQ!{Q;!{C9!#5x1!%0>&!z~3!#um0!#uX0!va%W!va9!&<:-f7!#::&!t|$!%,a%!#_B$_O3S9!$b-%9r!%<K,!},`!#p;6!xu%LO1!#p0-!u:%\!}00s!u=-\!}00tf<!#<T9H!#?b$!t<8!}0&<!}02:p!#R?&@!}3:s!}3'!sQ2!}6Kt!}6'!sf-!}9't!}9`!wc`!$Y\6!vM%MO1!$YQ0p+01]!wc0u!wc-]!wc0vf=!wc:I!wc%!t<8!wc&=!wc2;p!#fG&A!wc:u!wc'!sQ2!wcKv!wc'!sf-!wc'v!wc\!#5t,:!#5t+9m!#4m,m!#4m3wp!#4m&wQ1hQ9w!#4m,x!#4m&!+/X/S9y!#4m;x!tL&!#4m5y!#4m8=!#4m{!#tc3!#tN0!yw%[!#4p8[!#4p-;!#4p/;!#4p-cO3S9z!#4p%z!%?5'1000f0!|3\!#gB6!zu%OO1!#g4-!u:%!$y1/9{!u=-!$y3/9|f?!|3:K!|3%!t<8!|3&?!|32=p!#a<&C!|3:{!|3'!sQ2!|3K|!|3'!sf-!|3'|!|3V!wRY!#s26!v<%P!%O:$@!wU3`!wU0}!wU-`!wU0~f@!wU:Lf4!t??!wX&@!wX2>p!#dh&Df4!wX8}!wX'!sQ2!wXK~!wX'!sf-!wX'~!wXT!#4],>!#CS:!$tu6!v'%NO1!$tj0p+01^!~+9^!~+/>O<S:0!#5j+:0!#5j2:1p!#5j%:1Q1hQ:1!#5j+:!#eO$hQ:!#rU/S:3!#5j::!#3=$>!#5j5!s[%!#5j4A!#5j{!#3`7!#sg/9{Q!#3/-!t^$?!#5I-gO3S:!+9o%:4!#5I9!|lK!$dk,!xN2R!%`b%!xQ3b!|l/:5!xT-b!|l/:6fBO<S:7p!|o7N!%?l$!tB;!|o&B!|o2@p!%@T,!|o7:5!|o'!sQ2!|oJ:6!|o'!sf-!|o&:6!|oN!wJP!uq$!#r%1!v-%S!%c8%!wJ3c!wJ08!wJ-c!wJ09fC!#589O!#[=$!t?;!'<8$!#s'&!wG+Ap!%Nk,!wG88!wG'!sQ2!wGK9!wG'!sf-!wG'9!#]/B3!#]/,!#\u45f!v2$:O2Q12Q::Q!#\h6!x?9!#6$,B!#6$+:7!#4s,7!#4s3;p!#4s&;Q1hQ:;!#4s,<!#4s&!${q/S:=!#4s;<!tL&!#4s5=!#4s8E!#4s{!zo8!#y]2:8Q!z>/!ta$C!#4v-kO3S:!'=h%:>!#4v3!|IH!%Z-+I!{02U!{0%E!|I3!%:H/:?!|I-!%:J/:@fE!|I:Q!$QP$!t?;!'=N$fE!|I2Cp!$R8,!|I8?!|I'!sQ2!|IK@!|I'!sf-!|I'@!|I=2b!|B>7!|B%A!|B&A!|BH!x#G!$Pq+J!vf2V!%o>%!x#3f!x#0B!x#-f!x#0CfFO<S:D!x&8R!#T<$!tB;!':u$fF!x&2Dp!%@7,!x&/2!wB'B!x&'!sQ2!x&KC!x&'!sf-!x&'C!x&>!#5F>8!x&%!#|F%:E!x&F!#5>,F!#5>,D!#5>,D!#5>3Fp!#5>&FQ1hQ:F!#5>,G!#5>&G!#5>0H!#5>;G!tL&!#5>5H!#5>8I!#5>{!$_i+K!yG+!$021!vq%!#5`$!zn1g!#G18g!#G1-G!#5t/G!#5t-oO3S:!#{z%:I!#5t6!|j<!%L'+L!{N2X!{N%H!tz3h!|j0J!t}-h!|j0KfH!#5k9T!$J-$!t?;!'<b$fH!|g2Fp!$Jn,!|g/4!|#'J!|g'!sQ2!|gKK!|g'!sf-!|g'K!|g>4!|g>:!|g%L!|g&L!|g@!wn>!%ZO+M!vU2Y!%zL%!wn3i!wn0!#{{-i!wn0NfI!wn:U!#T{$!t?;!'Q,%I!wn2Gp!$Vv,!wn/5!w-'M!wn'!sQ2!wn31!wn:N!wn'!sf-!wn'N!wn=3R!wn>;!wn%O!wn&O!wn>!#5O,J!#Ri:!$UK+N!v\2Z!v\%J!wu3j!~a9j!~a/JO<S:P!#6_,P!#6_3!%|y%kQ:QQ1hQ:Q!#6_,R!#6_&R!#6_0S!#6_;!x@%J!#6_6S!#6_8M!#6_{!$`V+O!#6_:[!#6_&K!v|3k!{s0T!w#-k!{s0UfK!#6e/K!#6e,23O3S:!&L>%:V!#6e3!}o9!u,7!xx%[!xx%!tz-:TQ!tP/!sp3!%Mx$!sm;f;f7f3fK!}E2Jp!$JO,!}E/8!|]&!v?%l!z=/!}U&!sa2!}U34!}U9!vy,l!vy0W!}l'!s}-!}l'W!}l>!#EI88e!}`%8e!}`C!u}%Kp!$Tj,!u}/9!u}0m!u}6!sa2!u}35!u}Cm!u}0X!u}'!s}-!u}'X!u}>T!u}9^O2S:Y!v$$^!v$<!#4`,N!#4`:!$SZ+R!yw2^!yw%N!|b3n!#4`8!$eO,3fNO<S:Z!#4`,Z!#4`3[p!#4`&[Q1hQ:[!#4`,\!#4`&!$y\/S:]!#4`;\!u\&!#4`5]!#4`8Q!#4`{!$^i+S!#4`:_!#4`&O!v|3o!v|9o!v|/O!#4Z/O!#4Z-7O3S:!&M,%:^!#4Z2!{{&M!tQ$!to$fC!{{/<!{{/20!{{6Np!$O+,!{{58!{{B20!{{0_!{{'!s}-!{{'_!{{>d!{{9t!~z&t!{x@!tx%=!ua01!ua6!{k$ap+01UfE!ua59!uaC!%~m/:`!ua'!s}-!ua'`!ua>j!ua9l!ua&l!ua:!~Y-R!~Y;!$WN+V!~Y2b!~Y%R!z[222!z[82!&13-fRO<S:a!~Y-a!~Y4bp!~Y'b!~D$b!~Y-c!~Y'!%nj/S:d!~Y<c!u\&!~Y6d!~Y9U!~Y|!|c$!~^%!~Y;c!~Y'S!v|3!$e}/:e!w#-!$J[,3fS!~\0S!~\/;O3S:!+IH%:f!#@860f?!#Gu&e!{O'Q!te$!u'$fG!{O5<!{OC4!{O0g!{O'Rp+01dp+01X!{O'g!{O>{!#Ht8K!{O%2K!{O>!~0'!tvB5!tv0h!tv'Sp+01ep+01Y!tv'h!tv=4B!}G9}!}G&}!tv8!}E-V!}E;bp!}J+!}E2f!}E%V!yG36!}E96!yD/VO<S:i!}E-i!}E4jp!}E'j!}0$j!}E-k!}E'k!}E1l!}E<k!u\&!}E6l!}E9Y!}E|!{;$!}J%!}E;g!}E'W!v|37!v|97!y\0mfW!}E0W!}E/?O3S:n!}E&n!}E;!#RK8m!z]'U!tt$!u:$!z]'m!z]>!#RK89<!z]%9<!z]<!sf&D!#S3=K!#S3$o!sr%:o!sr6!{O-Z!{O;f!{T,!{O2j!{O%Z!wQ3:!wQ9:!{O/ZO<S:p!{O-p!{O4q!{O+q!{:$q!{O-r!{O'r!{O1s!{O<r!u\&!{O6s!{O9]!{O|g!{T,!{O;k!{O'[!v|3;!v|9!,59-f[!{L0[!{L/CO3S:!&N+%:t!{L8!#vz%K!#vz?N!yt%u!yt&u!ytA]!yt;ip!#7u&a!yt2m!yt%]!uv3=!uv9=!uv/]O<S:v!yt-v!yt4w!yt+w!y_$!$<S,:!$<S&:!$<S0:!$<S;:x!yH'!yt5!$<S9`!ytY!vn&^!vn;j!}i,!vn2n!vn%^!vn3>!vn9!%uu-f^O<S:z!vn-z!vn4{!vn+{!vY${!vn-|!vn'|!vn1}!vn<|!u\&!vn6}!vn9a!vnS!}bJk!}g,!}b;o!}b'_!vz3?!vz9!,%l-f_!}b0_!}b/GO3S:!%+/%:~!$NK+!xs&`!xs;lp+01hp+01d!xs12!&c{%`!tw3@!tw9@!tw/`O<S;!$7L,;!$7L3;!$7L';1Q1hQ;!$7L,;!$7L&;!$7L/!xp;!uM7mp!#37'!uM21!uM%a!uM3A!uM9!+}|-faO<S;3!uM-3!uM44!uM+4!u8$4!uM-5!z<'!zh4!ue&5!ue3!zz5d!zzT!&`Z2!~?$fVp!#|&$!ze822O2O2S;6p+01bfRfNfJfbO<S;7!sr$!{t6!&d1%c!zR/KO3S;!+L~%;8!&`<0!sp$g020?!tf/ofW!|R$!tf;3!|M'cfSfOfKfcg021_!si+!-Eb&237!w2%!|Q$!s`$fc!t/$p!}^1p+01WO:g024P!sX,3!sG$fWfCO6g025j!ssS7C!sXPf7OBg028\f!|6$0!wz$MfYQ1!%,x$!%%C&0f1O!#<C&Zf1O3O3!vm$j!$|o%52O2Q2U!x[121fYp!#s'$!vs95!x[%9p+01efUfQfMfe!#3p&g02:4!st@!s_4O6!u'%g02;RS;:f!#4]$0O3Q52O3S;;!$t3$0Q10Q;;!%&p$g02<g!t6Q!t4$MQ1K!t/%!z2%1!#?k$17g02>E!tG$fp+02Dp+028fhp+024p+020p!#5T'f\f!~r$\fHf0O>i2r2H!%cs$r!s+$f!sx%!#Gr+!wH%f!wT$13O3S;<!s@0]f!u^$=!sC$!}Q%Q9dQ;<O!%4z$!|N%!uN'=!#AN$;=!~3+!#R]$2f2fi!#A_+!#Ag/fg02?`f4!uW$gf3!%,{2hO3S;!%,{+gQ;>O3S;?eQ;!%,{&2C!&tN$2HO2S;@!%,p'7`Q;@O1S;A!%,Q$;B!%,Q8;@Q;A!tF&;!,0~$!%'z'{O4Q;B!%'z'p+02IO2S;CO!#3A&7`Q;CO1!%'}Oo!%'A%nO3O1S;D!%'}-;D!%'}@q!sb&p!%'}H!s%+!xi$!s%'6GQ84g02ABS;Eg02AnS;F!{P%BWS;G!sM$dO2Q!s<$Q!s7&ZO2S;H!s:1XQ1Y!ut$!s6&YO2S;IO3S;JO3O3g02C@S;KO2!%,S&O3!%,U2!s+%7Q!$@I$S;Lf2!%vz+f!sM74O2S;Mf4!sM,S;N!s5/!%-ECg02ClS;O!%-a`1;O2S;P!%,L%S;Q!saA;Pg02DPS;R!sf'<O2S;S!sf&!%/KD!t~:!u=XBQ10Q5eO2S;T!uH-=O2S;U!uH+VQ!%w`96O6S;WO7!sF;7O6S;X!uI~!uI;1>O2Q8DQ!vu+!tp;8O6S;YO7!t:<!s]99O6S;Z!%3vEg02E7!s4$KQ;S!%3m%g02EZS;[!w5'!-]r%2S;\!xt+!vS-!v<;!z#DQ;RQ!sy-S;]O8!%4yDi2s4__x!#@i$si2t4__x!#=0$ti2u4__x4!s4$u!s+$[i2v4__p!sV%vi2w4__p!sV%wi2x4__p!sV%x!#48;1!%%p'f!#oe+1Q12Q5e!~F%^f5O2!&]Y$!#9h'>f4O2!,xX%f9!#Tp&CQ2`!#EM+f3!-`s$!#Cl'!&{5$5f3f4!#>g$_!#66-!#:2,!%}1$s!s+$t!s+$u!s+$[!s+$v!s+$w!s+$xf0Q1HQ1BQ5iQ5h!#FK,!''i'!'Xr%frfufvp+02XO;!%7Ff!vY+2f0fh!u_$!%$b&Q;:f!tN$!#=n'O1Q5jQ!#=m'^!#=m$`!sl'!#=Z'f0O2S;a!s{$!%-H%!x-$gg02FAS;b!t+&!#Ek$!sk$cQ10Q9!-0p$gS;df0Q;`f5f2O1O6!ta-`!tW&f4!#={4lO3S;e!#={'kQ;eO3S;feQ;f!#={2LO2S;g!#={/gO1S;h!#={%i!#={9gQ;h!#={&h!#={/p!$tB$Q;i!#=~/MO2S;j!#=~/j!#=~Qs!#=B%r!#=~$k!#=~/k!#=~@!'+]%ft!#=~N!|i06GQ84Q;E!#=G0cO2S;l!s:'HQ;IO3O3Q!#=9@7Q!%4_$S;m!#=#1;L!#<f-f4Q;N!#<mE!#5/]!#:I+!-mq';O1O1S;nO1S;oO2S;p!#<@cW!tVBp!#6_1!#;,p;VQ;XO7Q;Y!#8Z-!#7iG!#7a$!#7Y$!#7Q-!#7I$!#7A$!#70?2!'26$!#6Y$5Q15f4!#7@/;^f7!#6z%!#6?`f0!#63%!#7C$vO2fv!#6?4f>f=fyfzO:!#63dO2!#Lh2if3!#Lh'q!s@0`f4O3S;r!#Lh2q!#Lh7r!~5%;r!#Lh34fl!#Lh-!tO3j!''P$!tO$s!s@0af5O3S;t!tO3s!tO8tO2S;u!tR$t!tR45fm!tR,!x2$!sP'!#81$!#iz'!tH%lf6!tb&!s=0cf7!s=&!t\,!sF/m!sF+!tp7!sJ%df8O3S;v!vM&v!ty48fp!ty,g02F]S;w!sc&n!sc%xQ!-vr$2G=S;y!#9U&x!vc&z!vC$z!#KY$y!to0o!-7/$!sM${!sM${O!tu9ff:O3S;|!tu&|!vF9pf:!sv+}g02G]!ss8gf;O3S;~O2S<0!sv$~!sv'!+eY$1O1O2i2y2Z!&8{$yf0O1!tn$}O1f3!#YA$!s%$!sf+!vU3;fs!s1$!#<F1uO3S<1!#<F'tQ<1O3S<2eQ<2!#<F2UO2S<3!#<F-<3O1S<4!#<F$<5!#<F8<3Q<4!tF&<4!#<F3IO4Q<5!#<F/VO2S<6!#<F-<6!#<FQ|!#;b%{O!tq$7!#<F-<7!#<F@~!sb&}!#<FKQ!#<=8lQ;J!#<#C!#;_$!#;z2m!#R@/2!#QnM!#MFoJQ8DQ!#Qu+<8!#<kF!#P''!#Mp<4O6S<9!#;[u!tmAU!&Ji+5gO2!tuD5O6!#N%D!v3I!tD&u!tD-!#=AO!#=5&!#=+/!#<]$!#H[$f1O2S<:O2f!#M:2!#_H&!uj%2!&:4$!#IJ/!sH,u!{S3!#=D3!#=8%!#=2$12!$W-$@O!'Rc,!#5'$sfGO3!%8E$DO6!#=1di2z1H!s1$zi2{2N!v;%{f0O1i2|1si2}1ei2~1n!#m1%|00021012}1112~!sa$Fi301BpB0130i311A!s1$1!%Z{%20!$,i&12!s/&!s\$ji322HzpB2132Q;c!#L&&!sc$2i332Hi!s2$!#R7$0O6!%18,!#=d$QQ5nf!#o{$hO3g02H<S<;!s8&0!%^Y$!#>6&!$#N$0O!+%u-S<!,fF%g02IYS<=Q15fi!sK%!#O700!#<Q&2!#:%/2f!sl$>!s5%Q1K!#N`$O!&jm%!x[-fQ!#Cq0!$9X$!#PH-!#OB$1!#=b0!#p4+!&hH$S<?O2S<@Q15Q<?!'G:%;:f8p!#P#%O2!z&8f!s>%i342a'!vt$!,<50!vn-!ug%iO3S<AQ<;!uw,!vl%!vQ'Q!vL%j!vL17!vL9!v@/8!v@Jj!v@48!v@6!v%59!v%I!u{%!w'2Q1KQ<Ap!#l{'QO3S<!+Ay%<!+Ay-!vQ1!tg%kO3Q<;!s3&!vN;l!vN19!vNE:!vNJl!vN4:!vNH;!vNI!ug0!u,%l!ug%9!t5'!|}51O!+3t5!v#%m!v#1:p!|u>3!#te+Q1K!u$%!v0Fm!v04;p!|rA!'B-$<C!x`&C!vD,<!vDG!yd65n!uQ&m!#zw-UO3S<!+G/%<D!yn-!w#'!tw%n!w#%!s3%3!w#74!w#=p!w#1=!w#?6!w#1>!w#Jp!w#4>!w#B7!w#%E!uq&E!w#,?!w#L!u-%b!un;q!un1>!un9:A!ue,?!ueJq!ue4?!ueB8!ue%!'NH%<F!ue,@!ueE!yd9!uF%q!yd/YO3S<!'$=%<G!yd,!-as'!v7%t!v71A!v7:L!v7,B!v7Jt!v74B!v7B;!v7%H!u'&H!v7,C!v7J!uL'u!uL1B!uL:O!uL,C!uLJu!uL4C!uLB<!uL%!${~%<I!uL,D!uLC!x[9!uD%!'hP-2]O3S<!%x3%<!+L6,!v/+w!v/1D!v/965!v/,E!v/Jx!v/4F!v/B?!v/%!%v{%<K!v/,G!v/E0Q17fC!#Dt$!~W-!t#$x!tC+S<L!s@0o!tA%M!sC$!sw%Q9dQ<L!#Xl6<MO2Q12Q<M!$%q5{O!#\/=yf2!tO+N!s@0pf!s;$O!tO3N!tO8!$xm%<O!tO43!'o@$!sh&!vw2A!t3%!+HJ%<P!#990!tY'{!#]|'!s=0rf5!s=&!tm,!sF/|!sF+!#\@<sf6O3S<Q!u5&Q!u546!#L0%!u8+!#\>'}!sa%!-zW$!#[s+!s7%3S<S!vM$S!#\96~!#^&'S<T!sM$T!z35Ff8O3S<!+DP%<U!v:8!tl$f8!st+V!#q_-Q1KfO!{{%S<W!#]U$!#v1-!$9@-gS<X!$6,$p+02N!#DI&!t^-!/$L$<!&k-%<Y!sd/j!tE/p+01Af9O3S<ZQ!s|&0Q13Q<Xg02J3!s|&13O2S<[Q7q!#\f1!#O|$3S<\!~E'p+01CQ<\O3S<]eS<^Q<]!#\o2cO2S<_!#\o/_O1S<`!#\o%a!#\o9_Q<`!#\o&!+ho$!#\o-WO4S<bQ<a!#\r/dO2S<cO1S<d!uC&7`Q<cO1O2S<e!#\xLp+01!$|7%p+01J!#\~$f!u$&g!t&&<f!#]%?p+01M!sk,L!#]/9S<h!#]2-!&6K46!#WJ%!#\/&!$-DEC!$%Z'!#WO8Q<[f!#S+$!#zL`!'/q0Q!xn%!w]%<dQ!w8><gQ!umr;R!&7N-!um:7p!um'S<i!up`!ua^!#[T+!uj48!#a]~!#a]1!$2=$!#a]'Q8MO7Q!#`m/;Q!&;&H!#]{3!#61&5ef0O2f1!#]u%2I!#<o,!'$v%!s+$v!#s:'!ya'p+01R!&:OfO4O4Q<Zf0O6!#5['2Nf9O3g02JN!}S'Ap+02^p+02Rp+01C!sL$p+02Jp+02Fp+02Bp+026f9f8O<O6Q<WfL!sz'fGf9O3f;f9g02KfQ15!sk$!&l/$!#@Z&Op,!'n\%<j!#;z$!$'A-v!s@%kQ10Q9!$Dm$g!#m\$Q<jfMf9O1O6O3O2!#]W$!#mc+<V!#mc1!#><-k!#<,%k!#<,39!tp$O!#Lb&!#<p5w!#9M$!$wU%<l!si4:!#8^$!#Jf2fIf;O3S<!&i8%<m!#;f,!t56yf<O3S<n!t5&n!t54=p!&tT$f?f>!#:/5IO3S<o!#:/-HQ<oO3S<peS<qQ<p!#:/2hO2S<r!#://rO1S<s!#8,%t!#:/9rQ<s!#:/&s!#:/3\O4S<uQ<t!#://iO2S<vO1S<w!#:/,v!#:/$x!#:/PP!#9B+O!#:/$y!u$&z!#:/&y!#:/CR!sk,Q!#:/;{!&IZ5!&I];!$+i$!#7T$O4S<|!&I`_!#nK%!$&`&S<}!#n+ZQ!#4{1!sM=}!#lDS!v1+<:Q11Q2I!$9:$!{n&!#k`'!$&O$!#KB3!#k_/f0Q15fI!+10,p+01SfIf;fHO5!#5Xd!#3m/{f>O3Q;dQ!|$%!zo%<wQ!zJ><zQ!y#8!#:[k<8!#9r$!'=o'2L@!yOX;[!#A0+O6!#:ZI!#:Q';af!#|A+1Q1!$Kl$Ld!x,:!x#$2!#H#+GfIO3S<!#}Z-Q<~f<O3!x1f;:f!%u0%O3S=0fRf>!#8^$!#6z2L!sH%!u?$5Q=1!#Ro%=!+T3&!$=@'U!su$?!#K@+!sk-Nf@O3S=2!sk&2!sk%f!sj&!#::%!#O3+?O3S=3fSf?!+E'$!ss1M!sF%!%qH%=4!t`'!#TG%g02MAQ1E!sT&}!tI%5!#E&+!#8@4KO3S=6!#8@-JQ=6O3S=7eS=8Q=7!#8@2jO2S=9!#8@-=9O1S=:!#6>$=;!#8@8=9Q=:!tO&=:!#8@3^O4S=<Q=;!#8@/kO2S==O1S=>!#8@+!s7%?O2S=@!#8C<n!u~+p+01EfGO3O2S=A!'Nl+!sC+FfHO3S=!#mQ%13!vt&<~!#7s3=C!'O$/!sh+HfJO3S=Df!'O72=E!'PZ0!wu%DO2S=F!t&-!sQ$G!#:H8T!#9[+!&\p$=H!w0&I!s|&=H!#:HCV!sk,!&\y:S=JQ82!sy'D!v'2!ua+If!yI$KO2S=L!sh'S=MQ83Q7zf8!'Oi$=NQ7rQ<ii35!'E_%4pB2135!}pMi36!sa&!~S$36!sg-!~/1!ze%!yT%=>Q!y+>=AQ=CQ=EQ=GQ=IQ!uh%!u2'Q!u'$!#=8<!#<{D!#7::9Q<}!#<+,<}!#;fX11f2Q<!%s[$f1f!x-/!#;N5!#DJ1p+01LfNO3S=O!$$9-=OfA!#J:-!wiOp!w^@O5Q1!#5E%Q=5O2Q33!$6<3!td$O3S=P!#41-KQ=PO3S=QeQ=Q!#4-%==!#3y'=?!{g&R!#3q9=Q=?!#3q&?!#3q3_O4Q=R!#3n/lO2S=SO1!#3k,S!$6,@n!uL$BO2!#3V+<~!|B+!~;0000!#3</=K!#3,2!#3&/!|d,!~w%!~t9U!~/,T!~t%T!$7G-=T!~qDW!sh,VO!$7M<!sv&K!~n;JfLO!#Bx,!|Y2!$G%6!$MK:e!$d9+l!$MHH!$8M/2!$MC+5!s1'Mf5!$8F-!$cp-!s\&5!s6;7Q!/Tf$!sh3O!&kCa!$Mm&;oO1O2S=U!#Hq/!#Hn\!$]BE=U!$Mab!$;1E!$_Z'!uW%!uN'!$c,~!$c,5!$eE/:Q;n!tZ0YO7Q;Z!$O]5!$O_Ti374__x5pB0137!#7X%B!$OmC0Q12f4!#GJ$1Q!/iP%!/o~$!#U/0!zA$7O!$:,05O2f9O2!+'%$!#M>&!#DC$f4!sl%!#H71!#MJ<!$PI,3!+R_$!$PO;!~R+MfOO3S=V!#Hm-!#86%VO2Q!s?-Q3!#F9&]fOO3f>f?!'u`$]O!+bd$!#9jqi381!x+$38i391Q!s1$9!s+%i3:2R!$2i$:i3;2R1!s2$;!$:YB!x7${f0O1!$;]/1!$;]2<2Bc!sx$<p!$;YG!s~$!$y&3:YQ15Q8!%Yj0!wR$f!%&{%<;!#wq%>O3S=!/Z6$!#JE/Q5rp+02bO3S=!,2C%=X!%&/0!$~q$>!#og6!sa+!#oj%=!#oj0!sG%ap+02`O2Q1KQ=W!xZ$2g02Mh!ti,O6Q5n!s5&yO3f:O6i3=5CODES!wW$=p!$?'%>1U!s1$>!vP?012zi3?2La!sR$?!sR+1!sR;@2EC!sR$@!sRC!sL$4!sL7!%/E$!wv$}i3A3LEN!u2$Ai3B3FC!~{$3Bi3C4LEN!s4%Ci3D3TL!s3%Di3E1!s1%E!%7i4np!%;_'!$Vd+!%/m$!%372B!%378!/&J-fb!%&e&fFO6i3F3_H!uW$3Fi3G2_H!s2$G!u]'1!u]%1!vW5H3RB!vX%Hi3I3LB!$?'$I!we2!s`6J2RS!sR$J!vk2!sR6K2RO!sR$K!sREL2HD!sR$L!sREM2EG!sR$M!sRC!s+$l!sL7!xe'!sL+m!sLHn!sLHo!sLC!wh?!$Gr$N3RSL!yl$!zM$2ki3O2LB!s8$O!s8$!'mV$G!s+$!/td$!$Ip$IQ2zfd!#VX3Q1KQ5q!yT%!#E5%S=!,;[%=!,;[&eQ2}g02OB!{&'O2O6i3P3R!'mL$3Pi3Q3RM!th%Qi3R2R!s2%Ri3S3DLE!w^$!'#[$M!~KC!s+$N!}qG2O!sLHP!sLCi3T4R!/z,%3T!szHQ!wr2!sz6U4R!/{G%3U!tPEV4L!tP'V!sTEW4L!t&'W!sTEX4L!/|j%3X!uTHR!sLHS!uzC!s+$T!sLHU!sLH3!tf7!|v44!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sL?2!sL$!s+,i3Y2RE!}m$Yi3Z3Hc!sq$3Zi3[2!s2&[o").
Qed.

End BTcodes.

Lemma td_cnt_pos : forall L mc f n p q k mx mn,
  0 <= n <= mc -> mc + 1 - n <= Z.of_nat f -> 0 <= k -> 1 <= mn ->
  (forall j, 0 <= j <= mc -> 0 <= L j <= 15) -> 15 < L (mc + 1) ->
  0 <= q <= 15 -> (1 <= q -> q <> p) ->
  (1 <= q \/ exists i, n < i <= mc /\ 1 <= L i) ->
  exists x, 0 <= x <= 15 /\ 1 <= td_cnt L mc f n p q k mx mn x.
Proof.
  intros L mc f. induction f as [|f IH]; intros n p q k mx mn Hn Hf Hk Hmn HL HG Hq Hfresh Hw; [lia|].
  cbn [td_cnt]. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia).
  destruct ((k + 1 <? mx) && (q =? L (n + 1))) eqn:C.
  -
    apply andb_prop in C. destruct C as [_ C]. apply Z.eqb_eq in C.
    assert (Hn1 : n + 1 <= mc) by (destruct (Z.eq_dec n mc) as [->|]; [rewrite C in Hq; lia| lia]).
    apply (IH (n + 1) p (L (n + 1)) (k + 1) mx mn); [lia| lia| lia| lia| exact HL| exact HG| rewrite <- C; exact Hq| rewrite <- C; exact Hfresh|].
    destruct Hw as [W|(i & Hi & Li)]; [left; rewrite <- C; exact W|].
    destruct (Z.eq_dec i (n + 1)) as [->|Hne]; [left; exact Li| right; exists i; lia].
  -
    destruct (tree_counts q (L (n + 1))) as [mx' mn'] eqn:TC.
    pose proof (tree_counts_range _ _ _ _ TC) as [_ Rmn'].
    destruct (Z_lt_le_dec q 1) as [Q0|Q1].
    +
      destruct Hw as [W|(i & Hi & Li)]; [lia|].
      assert (Hn1 : n + 1 <= mc) by lia.
      destruct (IH (n + 1) q (L (n + 1)) 0 mx' mn' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HL HG ltac:(apply HL; lia) ltac:(lia)
                   ltac:(destruct (Z.eq_dec i (n + 1)) as [->|Hne]; [left; exact Li| destruct (Z_lt_le_dec (L (n + 1)) 1); [right; exists i; lia| left; lia]]))
        as (x & Hx & Cx).
      exists x. split; [exact Hx|]. pose proof (trip_cnt_nonneg mn q p (k + 1) x ltac:(lia)). lia.
    +
      exists q. split; [lia|].
      pose proof (td_cnt_nonneg L mc f (n + 1) q (L (n + 1)) 0 mx' mn' q) as R0.
      assert (T : 1 <= trip_cnt mn q p (k + 1) q); [|specialize (R0 ltac:(lia)); lia].
      unfold trip_cnt. destruct (k + 1 <? mn) eqn:E1; [rewrite Z.eqb_refl; lia|].
      replace (negb (q =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
      replace (negb (q =? p)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
      rewrite Z.eqb_refl. cbn [zind]. pose proof (zind_le1 (q =? REP_3_6)). unfold zind in *. destruct (q =? REP_3_6); lia.
Qed.

Lemma TDcnt_pos : forall L mc, 0 <= mc -> (forall j, 0 <= j <= mc -> 0 <= L j <= 15) -> 15 < L (mc + 1) ->
  (exists i, 0 <= i <= mc /\ 1 <= L i) -> exists x, 0 <= x <= 15 /\ 1 <= TDcnt L mc x.
Proof.
  intros L mc Hmc HL HG (i & Hi & Li). unfold TDcnt.
  pose proof (cnts0_range (L 0)) as (Rmn & _ & _). destruct (cnts0 (L 0)) as [mx mn]. cbn [fst snd] in Rmn.
  apply (td_cnt_pos L mc (Z.to_nat (mc + 1)) 0 (-1) (L 0) 0 mx mn); try lia.
  - exact HL.
  - apply HL; lia.
  - destruct (Z.eq_dec i 0) as [->|Hne]; [left; exact Li| right; exists i; lia].
Qed.

Lemma bl_loop_ge : forall f s m k, 3 <= k <= m -> Len s TB (arr_get bl_order_a k) <> 0 -> k <= build_bl_tree_loop f s m.
Proof.
  induction f as [|f IH]; intros s m k Hk Hz; cbn [build_bl_tree_loop]; [lia|].
  replace (3 <=? m) with true by (symmetry; apply Z.leb_le; lia).
  destruct (Z.eqb_spec (Len s TB (arr_get bl_order_a m)) 0) as [Z0|NZ]; cbn [negb]; [|lia].
  apply IH; [|exact Hz]. destruct (Z.eq_dec k m) as [->|Hne]; [congruence| lia].
Qed.

Lemma bl_order_inv : forall x, 0 <= x <= 15 -> exists k, 3 <= k <= 18 /\ arr_get bl_order_a k = x.
Proof.
  intros x Hx.
  assert (C : x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7 \/ x = 8 \/ x = 9 \/ x = 10 \/ x = 11 \/ x = 12 \/ x = 13 \/ x = 14 \/ x = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]];
    [exists 3| exists 17| exists 15| exists 13| exists 11| exists 9| exists 7| exists 5| exists 4| exists 6| exists 8| exists 10| exists 12| exists 14| exists 16| exists 18];
    (split; [lia| vm_compute; reflexivity]).
Qed.

Section FlushU.
Variable s : deflate_state.
Hypothesis OP : overlay_pre s.

Let TP : TPF s := tree_phase s OP.

Lemma lmax_ge_256 : 256 <= ds_l_max_code (ov_X6 s).
Proof.
  destruct (op_hist _ OP) as (HL & _ & _).
  assert (NZ : arr_get (ds_dyn_ltree_fc s) END_BLOCK <> 0).
  { rewrite (HL END_BLOCK ltac:(unfold END_BLOCK, L_CODES; lia)). rewrite Z.eqb_refl. cbn [zind].
    pose proof (zsum_nonneg (fun i => zind (sym_lcode s i =? END_BLOCK)) 0 (Z.to_nat (nsym s)) ltac:(intros; apply zind_le1)). lia. }
  pose proof (proj2 (tp_LDu _ TP END_BLOCK ltac:(unfold END_BLOCK, L_CODES; lia) NZ)) as X. unfold END_BLOCK in X. exact X.
Qed.

Lemma used_END : 1 <= Len (ov_X6 s) TL END_BLOCK <= 15.
Proof.
  destruct (op_hist _ OP) as (HL & _ & _).
  assert (NZ : arr_get (ds_dyn_ltree_fc s) END_BLOCK <> 0).
  { rewrite (HL END_BLOCK ltac:(unfold END_BLOCK, L_CODES; lia)). rewrite Z.eqb_refl. cbn [zind].
    pose proof (zsum_nonneg (fun i => zind (sym_lcode s i =? END_BLOCK)) 0 (Z.to_nat (nsym s)) ltac:(intros; apply zind_le1)). lia. }
  exact (proj1 (tp_LDu _ TP END_BLOCK ltac:(unfold END_BLOCK, L_CODES; lia) NZ)).
Qed.

Lemma tree_fc_sol : forall x v t, tree_fc (set_opt_len x v) t = tree_fc x t.
Proof. intros x v t. destruct t; reflexivity. Qed.

Lemma scan_tree_fc_other : forall x t mc t', t' <> TB -> tree_fc (scan_tree x t mc) t' = tree_fc x t'.
Proof.
  intros x t mc t' Ht. unfold scan_tree.
  destruct (if Len x t 0 =? 0 then (138, 3) else (7, 4)) as [mxc mnc].
  rewrite <- (sbf_self (set_Len x t (mc + 1) 65535)).
  destruct (scan_loop_shape (Z.to_nat (mc + 1)) (set_Len x t (mc + 1) 65535) (ds_bl_tree_fc (set_Len x t (mc + 1) 65535)) t mc 0 (-1) (Len x t 0) 0 mxc mnc)
    as (b' & E & _ & _).
  rewrite E, sbf_tree_fc, tree_fc_set_Len by exact Ht. reflexivity.
Qed.

Lemma fc6_TL : tree_fc (ov_X6 s) TL = tree_fc (build_tree (ov_X0 s) TL) TL.
Proof.
  unfold ov_X6, tfb_X6. rewrite tree_fc_sol. unfold ov_X5.
  destruct (build_tree_facts (ov_X4 s) TB (tp_bp4 _ TP)) as (FC5 & DL5 & HP5 & DP5 & BC5 & L5 & mc5 & Fl5 & SO5 & SS5 & EX5 & _).
  rewrite EX5, bt_tree_fc_other by discriminate. unfold ov_X4. rewrite scan_tree_fc_other by discriminate.
  unfold ov_X3. rewrite scan_tree_fc_other by discriminate. unfold ov_X2.
  destruct (build_tree_facts (ov_X1 s) TD (tp_bp1 _ TP)) as (FC2 & DL2 & HP2 & DP2 & BC2 & L2 & mc2 & Fl2 & SO2 & SS2 & EX2 & _).
  rewrite EX2, bt_tree_fc_other by discriminate. reflexivity.
Qed.

Lemma fc6_TD : tree_fc (ov_X6 s) TD = tree_fc (build_tree (ov_X1 s) TD) TD.
Proof.
  unfold ov_X6, tfb_X6. rewrite tree_fc_sol. unfold ov_X5.
  destruct (build_tree_facts (ov_X4 s) TB (tp_bp4 _ TP)) as (FC5 & DL5 & HP5 & DP5 & BC5 & L5 & mc5 & Fl5 & SO5 & SS5 & EX5 & _).
  rewrite EX5, bt_tree_fc_other by discriminate. unfold ov_X4. rewrite scan_tree_fc_other by discriminate.
  unfold ov_X3. rewrite scan_tree_fc_other by discriminate. reflexivity.
Qed.

Lemma fc6_TB : tree_fc (ov_X6 s) TB = tree_fc (build_tree (ov_X4 s) TB) TB.
Proof. unfold ov_X6, tfb_X6. rewrite tree_fc_sol. reflexivity. Qed.

Lemma codes6_TL : c15 (ds_dyn_ltree_fc (ov_X6 s)) 286.
Proof.
  unfold c15. intros i Hi. rewrite <- RefDeflSafeE3.tree_fc_TL, fc6_TL.
  pose proof (build_tree_codes (ov_X0 s) TL (bt_pre_X0 s OP) i ltac:(cbn [sd_elems]; unfold L_CODES; lia)) as X.
  cbn [sd_max_length] in X. unfold MAX_BITS in X. change (2 ^ 15) with 32768 in X. exact X.
Qed.

Lemma codes6_TD : c15 (ds_dyn_dtree_fc (ov_X6 s)) 30.
Proof.
  unfold c15. intros i Hi. rewrite <- RefDeflSafeE3.tree_fc_TD, fc6_TD.
  pose proof (build_tree_codes (ov_X1 s) TD (tp_bp1 _ TP) i ltac:(cbn [sd_elems]; unfold D_CODES; lia)) as X.
  cbn [sd_max_length] in X. unfold MAX_BITS in X. change (2 ^ 15) with 32768 in X. exact X.
Qed.

Lemma codes6_TB : forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_fc (ov_X6 s)) i < 32768.
Proof.
  intros i Hi. rewrite <- RefDeflSafeE3.tree_fc_TB, fc6_TB.
  pose proof (build_tree_codes (ov_X4 s) TB (tp_bp4 _ TP) i ltac:(cbn [sd_elems]; unfold BL_CODES; lia)) as X.
  cbn [sd_max_length] in X. unfold MAX_BL_BITS in X. change (2 ^ 7) with 128 in X. lia.
Qed.

Lemma mb_ge_3 : 3 <= ov_mb s.
Proof.
  pose proof (tp_lmax _ TP) as RL. pose proof (tp_LD _ TP) as LD. pose proof (tp_guard1 _ TP) as G1. pose proof lmax_ge_256 as E256. pose proof used_END as UE.
  unfold L_CODES in RL. unfold END_BLOCK in UE.
  destruct (TDcnt_pos (fun i => Len (ov_X6 s) TL i) (ds_l_max_code (ov_X6 s)) ltac:(lia) LD ltac:(cbv beta; rewrite G1; lia)
              ltac:(exists 256; cbv beta; lia)) as (x & Hx & Cx).
  pose proof (tp_BC _ TP x ltac:(lia)) as BCx.
  pose proof (TDcnt_nonneg (fun i => Len (ov_X6 s) TD i) (ds_d_max_code (ov_X6 s)) x) as D0.
  assert (NZ : arr_get (tree_fc (ov_X4 s) TB) x <> 0) by (rewrite (tp_fc4B _ TP), BCx; lia).
  destruct (build_tree_facts (ov_X4 s) TB (tp_bp4 _ TP)) as (FC5 & DL5 & HP5 & DP5 & BC5 & L5 & mc5 & Fl5 & SO5 & SS5 & EX5 & RL5 & Rmc5 & LF5 & ND5 & FF5 & LFC5 & LDL5 & LHP5 & LDP5 & LBC5 & TFC5 & TDL5 & TDP5 & RBC5 & Len5 & Use5 & _).
  cbn [sd_elems] in Use5. unfold BL_CODES in Use5.
  pose proof (Use5 x ltac:(lia) (or_introl NZ)) as [U1 _].
  destruct (bl_order_inv x Hx) as (k & Hk & Ek).
  unfold ov_mb, tfb_mb. apply (Z.le_trans 3 k); [lia|]. apply bl_loop_ge; [lia|].
  rewrite Ek. unfold Len, ov_X5. rewrite EX5, bt_tree_dl. lia.
Qed.

Theorem ubsan_dyn_X6 : ubsan_dyn (ov_X6 s) (ov_mb s).
Proof.
  unfold ubsan_dyn. split; [exact mb_ge_3|]. split; [exact lmax_ge_256|]. split; [exact codes6_TL|]. split; [exact codes6_TD| exact codes6_TB].
Qed.

End FlushU.

Theorem flush_ubsan_pre : forall s, overlay_pre s -> forall buf len last, fb_ubsan s buf len last.
Proof.
  intros s OP buf len last. unfold fb_ubsan. intros Hl. cbv zeta. intros _.
  change (ubsan_dyn (ov_X6 s) (ov_mb s)). exact (ubsan_dyn_X6 s OP).
Qed.

Theorem flush_ubsan_facts : forall s last, fb_entry s last -> forall buf len, fb_ubsan s buf len last.
Proof. intros s last FE buf len. apply flush_ubsan_pre. exact (RefDeflSafeE5.OP s last FE). Qed.
