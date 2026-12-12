(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dview.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_dview () := KReplay.lz_vm "##Z,C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`<3add!u?kP7Z_dview<list_ext_nthI45stdpp9bitvector;definitions2bv00!u2>N02!sD=8positive!sKI3C!sK+5Lists7ListDef6firstn!vC<6to_nat!se;5skipn!vdt3av8!tA;3mapC!vw@7Z_to_bv!zds9arr_slice!tj,4Init5Logic8eq_ind_!{0-!sD$9Datatypes3nat00!sc23Nat3minC!s\;6lengthI!tB72eq!sw9subC4!xB&9micromega;ZifyClasses;rew_iff_rev!|2=mi!y2=3max!sC=!tPE5mkrel!z9=of!z91!un-7iff_sym!sc34Znat5Nat2Z7inj_iff!tSB6mkapp2!so+5!sn$8PeanoNa!wd,!t7B!x/$!udCapp!sK68ZifyInst@!ug%_!}%%_eqK!xa;1!t}@sub!t}>;inj_sub_!x+?8max_spec!z49or00!s@83and!#7S?t!tA>in!tA$K!{o;4list02I!va5:ZM!w9,!s}$!~M$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#:X?3!t6K2K!#3w?!sEB1!vBN1!wbB1I!sFA!wV76VarMap1t!ug8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|36!sJF5!sJF4K!ulL1!{5>5PExpr!|RF3Op205K!v?A1!smI!sMJ3!t<<6option!u,8!uP2!usF4!#BgF!xJG3!t:E3!z@<8B!sm&!sH6!~5-CZ!sT$Checker_sou!zu?bool!#F&-!sF81!t@A=!t@0!sR6!}e&4find!#CAr=!#CA'_nat!t+sD!t+0_!#C6$!uX+!#F=$4List:!sA%_map!#GZs:av8!tI><!tI&!#I#$!sG6=!sG&!#J/%!#=t1Peano2l!#Bl86!#Fx$I!|vC0!#@E?ltb!tf79nth_error!sd?8ltb!#@?6!tS,8BoolSpec!#@I4!uS&e!#Gq8add!u-@!sF/!#DL9add!#DLA7!#H\%!sp>6inj_!#Aw4!sH-9is_nonneg!#5IC1!{js7arr_get!#L5;:!tH%!{bxG!}71!yH,!{N7!sD+!tYx7av8_n!}:9?!tI,!}=%!x[Ce!sl7@!sl,!}b%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition zseq (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).

Lemma zseq_length : forall n, length (zseq n) = Z.to_nat n.
Proof. intros. unfold zseq. rewrite length_map, length_seq. reflexivity. Qed.

Lemma zseq_nth : forall n i, 0 <= i < n -> nth_error (zseq n) (Z.to_nat i) = Some i.
Proof.
  intros n i H. unfold zseq. rewrite nth_error_map.
  rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq; lia).
  rewrite seq_nth by lia. cbn. f_equal. lia.
Qed.

Lemma map_zseq_nth : forall {X} (f : Z -> X) n i, 0 <= i < n -> nth_error (map f (zseq n)) (Z.to_nat i) = Some (f i).
Proof. intros X f n i H. rewrite nth_error_map, zseq_nth by exact H. reflexivity. Qed.

Lemma list_ext_nth : forall {X} (l1 l2 : list X), length l1 = length l2 ->
  (forall k, (k < length l1)%nat -> nth_error l1 k = nth_error l2 k) -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] HL H; cbn in HL; try lia; [reflexivity|].
  f_equal.
  - specialize (H 0%nat ltac:(cbn; lia)). cbn in H. congruence.
  - apply IH; [lia|]. intros k Hk. apply (H (S k)). cbn. lia.
Qed.

Lemma upd_map_zseq : forall {X} (f g : Z -> X) n i x, 0 <= i < n ->
  g i = x -> (forall j, 0 <= j < n -> j <> i -> g j = f j) ->
  upd (map f (zseq n)) (Z.to_nat i) x = map g (zseq n).
Proof.
  intros X f g n i x Hi Gi Gj. apply list_ext_nth.
  - rewrite upd_length, !length_map. reflexivity.
  - intros k Hk. rewrite upd_length, length_map, zseq_length in Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    rewrite (map_zseq_nth g n (Z.of_nat k)) by lia.
    destruct (Nat.eq_dec (Z.to_nat (Z.of_nat k)) (Z.to_nat i)) as [E|NE].
    + rewrite E, nth_error_upd_same by (rewrite length_map, zseq_length; lia).
      replace (Z.of_nat k) with i by lia. congruence.
    + rewrite nth_error_upd_other by (intros E; apply NE; symmetry; exact E).
      rewrite (map_zseq_nth f n (Z.of_nat k)) by lia. f_equal. symmetry. apply Gj; lia.
Qed.

Lemma le1_wz_mod : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = le1 (wz v).
Proof.
  intros w v H. unfold le1. rewrite <- (Z_to_le_bytes_mod 1 (bv_unsigned w) 8), <- (Z_to_le_bytes_mod 1 (bv_unsigned (wz v)) 8) by (cbn; lia).
  f_equal. rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^8 * 2^56). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma le2_wz_mod : forall (w : word) v, bv_unsigned w mod 2^16 = v mod 2^16 -> le2 w = le2 (wz v).
Proof.
  intros w v H. unfold le2. rewrite <- (Z_to_le_bytes_mod 2 (bv_unsigned w) 16), <- (Z_to_le_bytes_mod 2 (bv_unsigned (wz v)) 16) by (cbn; lia).
  f_equal. rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^16 * 2^48). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma le4_wz_mod : forall (w : word) v, bv_unsigned w mod 2^32 = v mod 2^32 -> le4 w = le4 (wz v).
Proof.
  intros w v H. unfold le4. rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned w) 32), <- (Z_to_le_bytes_mod 4 (bv_unsigned (wz v)) 32) by (cbn; lia).
  f_equal. rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^32 * 2^32). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma u16s_upd_le2 : forall ws i (w w' : word), le2 w = le2 w' -> u16s (upd ws i w) = u16s (upd ws i w').
Proof.
  induction ws as [|x ws IH]; intros [|i] w w' E; cbn [upd u16s]; try reflexivity.
  - rewrite E. reflexivity.
  - rewrite (IH i w w' E). reflexivity.
Qed.

Lemma u32s_upd_le4 : forall ws i (w w' : word), le4 w = le4 w' -> u32s (upd ws i w) = u32s (upd ws i w').
Proof.
  induction ws as [|x ws IH]; intros [|i] w w' E; cbn [upd u32s]; try reflexivity.
  - rewrite E. reflexivity.
  - rewrite (IH i w w' E). reflexivity.
Qed.

Definition av8 (a : arr) (n : Z) : list byte := map (fun i => Z_to_bv 8 (arr_get a i)) (zseq n).
Definition av16 (a : arr) (n : Z) : list word := map (fun i => wz (arr_get a i)) (zseq n).
Definition av32 (a : arr) (n : Z) : list word := map (fun i => wz (arr_get a i)) (zseq n).

Definition ctw (fc dl : arr) (k : Z) : word := wz (if Z.even k then arr_get fc (k / 2) else arr_get dl (k / 2)).
Definition avct (fc dl : arr) (n : Z) : list word := map (ctw fc dl) (zseq (2 * n)).

Lemma av8_length : forall a n, length (av8 a n) = Z.to_nat n.
Proof. intros. unfold av8. rewrite length_map. apply zseq_length. Qed.
Lemma av16_length : forall a n, length (av16 a n) = Z.to_nat n.
Proof. intros. unfold av16. rewrite length_map. apply zseq_length. Qed.
Lemma av32_length : forall a n, length (av32 a n) = Z.to_nat n.
Proof. intros. unfold av32. rewrite length_map. apply zseq_length. Qed.
Lemma avct_length : forall fc dl n, length (avct fc dl n) = Z.to_nat (2 * n).
Proof. intros. unfold avct. rewrite length_map. apply zseq_length. Qed.

Lemma av8_zlength : forall a n, 0 <= n -> Z.of_nat (length (av8 a n)) = n.
Proof. intros. rewrite av8_length. lia. Qed.
Lemma av16_zlength : forall a n, 0 <= n -> Z.of_nat (length (u16s (av16 a n))) = 2 * n.
Proof. intros. rewrite u16s_length, av16_length. lia. Qed.
Lemma av32_zlength : forall a n, 0 <= n -> Z.of_nat (length (av32 a n)) = n.
Proof. intros. rewrite av32_length. lia. Qed.
Lemma avct_zlength : forall fc dl n, 0 <= n -> Z.of_nat (length (u16s (avct fc dl n))) = 4 * n.
Proof. intros. rewrite u16s_length, avct_length. lia. Qed.

Lemma av8_nth : forall a n i, 0 <= i < n -> nth_error (av8 a n) (Z.to_nat i) = Some (Z_to_bv 8 (arr_get a i)).
Proof. intros. unfold av8. apply (map_zseq_nth (fun i => Z_to_bv 8 (arr_get a i))). assumption. Qed.
Lemma av16_nth : forall a n i, 0 <= i < n -> nth_error (av16 a n) (Z.to_nat i) = Some (wz (arr_get a i)).
Proof. intros. unfold av16. apply (map_zseq_nth (fun i => wz (arr_get a i))). assumption. Qed.
Lemma av32_nth : forall a n i, 0 <= i < n -> nth_error (av32 a n) (Z.to_nat i) = Some (wz (arr_get a i)).
Proof. intros. unfold av32. apply (map_zseq_nth (fun i => wz (arr_get a i))). assumption. Qed.

Lemma ctw_fc : forall fc dl i, ctw fc dl (2 * i) = wz (arr_get fc i).
Proof.
  intros. unfold ctw. rewrite Z.even_mul. cbn [Z.even orb].
  replace (2 * i / 2) with i by (rewrite Z.mul_comm, Z.div_mul; lia). reflexivity.
Qed.
Lemma ctw_dl : forall fc dl i, ctw fc dl (2 * i + 1) = wz (arr_get dl i).
Proof.
  intros. unfold ctw. rewrite Z.even_add, Z.even_mul. cbn [Z.even orb Bool.eqb].
  replace ((2 * i + 1) / 2) with i by (rewrite Z.mul_comm, Z.div_add_l by lia; change (1 / 2) with 0; lia). reflexivity.
Qed.

Lemma avct_nth_fc : forall fc dl n i, 0 <= i < n ->
  nth_error (avct fc dl n) (Z.to_nat (2 * i)) = Some (wz (arr_get fc i)).
Proof. intros. unfold avct. rewrite (map_zseq_nth (ctw fc dl)) by lia. rewrite ctw_fc. reflexivity. Qed.
Lemma avct_nth_dl : forall fc dl n i, 0 <= i < n ->
  nth_error (avct fc dl n) (Z.to_nat (2 * i + 1)) = Some (wz (arr_get dl i)).
Proof. intros. unfold avct. rewrite (map_zseq_nth (ctw fc dl)) by lia. rewrite ctw_dl. reflexivity. Qed.

Lemma av8_upd : forall a n i v, 0 <= i < n -> n <= arr_len a ->
  upd (av8 a n) (Z.to_nat i) (Z_to_bv 8 v) = av8 (arr_set a i v) n.
Proof.
  intros a n i v Hi Hn. unfold av8. apply upd_map_zseq; [exact Hi| |].
  - rewrite arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. rewrite arr_get_set_other by lia. reflexivity.
Qed.
Lemma av16_upd : forall a n i v, 0 <= i < n -> n <= arr_len a ->
  upd (av16 a n) (Z.to_nat i) (wz v) = av16 (arr_set a i v) n.
Proof.
  intros a n i v Hi Hn. unfold av16. apply upd_map_zseq; [exact Hi| |].
  - rewrite arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. rewrite arr_get_set_other by lia. reflexivity.
Qed.
Lemma av32_upd : forall a n i v, 0 <= i < n -> n <= arr_len a ->
  upd (av32 a n) (Z.to_nat i) (wz v) = av32 (arr_set a i v) n.
Proof. exact av16_upd. Qed.

Lemma even_div2_cases : forall j, 0 <= j -> (Z.even j = true /\ j = 2 * (j / 2)) \/ (Z.even j = false /\ j = 2 * (j / 2) + 1).
Proof.
  intros j Hj. pose proof (Z.div_mod j 2 ltac:(lia)) as D. pose proof (Z.mod_pos_bound j 2 ltac:(lia)) as R.
  rewrite Zeven_mod. destruct (Z.eqb_spec (j mod 2) 0); [left| right]; split; try reflexivity; lia.
Qed.

Lemma avct_upd_fc : forall fc dl n i v, 0 <= i < n -> n <= arr_len fc ->
  upd (avct fc dl n) (Z.to_nat (2 * i)) (wz v) = avct (arr_set fc i v) dl n.
Proof.
  intros fc dl n i v Hi Hn. unfold avct. apply upd_map_zseq; [lia| |].
  - rewrite ctw_fc, arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. unfold ctw. destruct (even_div2_cases j ltac:(lia)) as [[E D]|[E D]]; rewrite E; [|reflexivity].
    rewrite arr_get_set_other by lia. reflexivity.
Qed.
Lemma avct_upd_dl : forall fc dl n i v, 0 <= i < n -> n <= arr_len dl ->
  upd (avct fc dl n) (Z.to_nat (2 * i + 1)) (wz v) = avct fc (arr_set dl i v) n.
Proof.
  intros fc dl n i v Hi Hn. unfold avct. apply upd_map_zseq; [lia| |].
  - rewrite ctw_dl, arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. unfold ctw. destruct (even_div2_cases j ltac:(lia)) as [[E D]|[E D]]; rewrite E; [reflexivity|].
    rewrite arr_get_set_other by lia. reflexivity.
Qed.

Lemma arr_slice_nat_nth_error : forall {X} n (a : parr X) ofs k, (k < n)%nat ->
  nth_error (arr_slice_nat a ofs n) k = Some (arr_get a (ofs + Z.of_nat k)).
Proof.
  induction n as [|n IH]; intros a ofs k Hk; [lia|]. cbn [arr_slice_nat]. destruct k as [|k]; cbn [nth_error].
  - f_equal. f_equal. lia.
  - rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma av8_slice : forall a N k n, 0 <= k -> 0 <= n -> k + n <= N ->
  firstn (Z.to_nat n) (skipn (Z.to_nat k) (av8 a N)) = map (Z_to_bv 8) (arr_slice a k n).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_dview ()) [] "#&#`p%1p%2p%3p%4p%5p%6p'2g0000g001DS10Q!s%$g001bS11g002>S12f1O2S13Q13Q!s;%\S14f3f2O2f4O2g0039g004Wg005:g005XS15Q!s%$g006=S16O1O1S17O1S18O1S19O1S1:g006bS1;Q!s1$7AS1<f3O1g007aS1=Q1:Q1<f4!s8$8?S1>f6f5O2S1?O3S1@O3S1Ag009TS1B!u2$:g00:0S1CQ!t0%Dg00:VS1EQ10f6f4f3O4S1FO4S1Gg00<0S1Hg00<NS1Ig00<mS1JQ!tS+=DS1K!tS$@O2S1LO2Q!sM$=dS1MQ1If0Q!sF&!tL&Q1DQ!t:%7f5f4O4O4O2S1NO3i201npB0120Q1H!sm%>>S1O!sh'?O2S1P!ue&!t7$Q!t2$Q!t_%4O1f0O2Q1NO3!sm/Q1<f5O1!sU6Q1Of0!sE&O2!sa8K!u+$FO2S1Q!sh9Q1<f6O1!sm-f0!sl'S1R!tR,3O1Q1Rg00>US1S!sp03!sp+!tw$!uW&S1TO2S1U!sH&O3!sZ$0g00?@S1Vg00?]S1WQ12f3O2S1XQ!s3$g00@:S1Y!s4%!x{%Z!s3&!w2$[O2O2S1\O2S1]Q1XO3g00@WS1^!t`$0!ti%!xM$A<S1_!tE%!v`&Ig00A\!s9%Q1_f1O1Q1_f0!tn+If1f0!sy$B9!s1$2O3i211y!v1$1i221x!s1$2S1`Q1UQ1]g00B\S1a!t/%!tS'!|v&CBS1bQ1_!s%'Vg00CbS1c!vW+Xg00DES1d!sZ$!sc+<Q10f0!t9%!s`$0!u{&0O2!tO'eg00DjS1ff3f3g00EWS1gQ10f3O2O<S1hQ1TQ1\Q!tj:F1S1i!tj-0!t3+Q1Y!us&2i231m!t?$!y++jg00FQS1k!xa+ZQ!u5DeQ1ff5f5Q!tp%5O2O<!zE+[!sfJ4f4!sf&4O2O<OBOB!vf,Q1hO<g00G8S1l!ym&g00GZS1mg00H4S1ng00HOS1o!sE&!xw'Xf3O!s5$nQ11f3Q12!sB-Q12O3!|o%[!s8$!t'$6O2Q1m!sX$o!s6&S1p!s['W!s9+qf6!t%-6!t%$S1r!sO'q!t+-!s[$7O2!t3,9!t329!te,W!s6&S1sf9!t0-9!u30s!t,3:!t,-Q1Yf0f!t^$tO2S1u!t:/Q1t!t;1!s7$S1vQ1t!t=,Q1t!t>0v!t>+S1w!yb/!s:&x!z8%HkS1yf6f0O2S1z!tE+!s8%!sr'V!sG'{!va00!wA%!sJ%{f0!t='|Q1Vf7!#:i$}Q10p-0p-!{S&!s%5g00IMS1~g00ImS20g00JYS21g00KES22!sI%KnS23!s1%LW!s-%M8Q16O1O2S24g00MVS25!s@%N?S26Q!s%:g00N^S27O1O1S28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O2S2@O3S2AQ!t]$Q!tX$Q24Q!t?$Q2=O2S2BO3S2C!sH'!s?%9O2S2D!s4'7O2S2EO3S2FO3S2GO3g00O=S2HO2S2IQ1~Q20Q21!sj'@!s/'B!tF4DO3Q!sq%JO3O3Q!si%K!si4B!t^1:O2S2L!s:18O2S2M!s4'6Q!v8$2S2NO3S2OO3S2P!t/+Q!t/'Q!t84!se%>O2S2RQ!sY-S!sP'S!sY:6Q2?O1S2TO2S2U!sB'RQ!uP0V!sc4!v%+UO3S2W!s=4RO3S2XQ!w1%Y!so+Z!so'!s/+V!tf=TO1S2[O2S2\!wZ4L!to$S2]!tt+!sn4!uC+!y+2;O2S2^!so-MO3!s$%!ts&_!xyO!sz%<O2S2`O3S2aQ2^!st0b!tg=RQ!u66!y\+I!uHF`!t^4^O3S2c!uT-DO3S2dO3S2e!tf0f!t,'f!t64\!t?-E!sY-g!sP4!xg+X!s/'a!s/'!w$+D!s/'M!s/'N!|K&h!w?'!x3=!uN+\O3S2i!s='A!v$4!t=8!u3$S2j!t2A!z/+[O1S2kO2S2l!v%-E!s`4!u~>@Q2Y!vP-m!sP'm!sb4!}P5!~=>U!t--E!u@=!v5+RQ2G!sM=R!vS-!w#+L!vJ%n!u2+o!t]4!#3J4!|#+`Q2n!un-p!v@7E!sE+q!sE4i!sE,!sB'q!uU7!sj,r!uM=!{|+c!uM+s!s^+t!s^'!}O+_!t@4q!uh4!uz+rg00OiS2uQ20O1!{#/!s$wg00PIS2v!t;$g00PiS2w!uQ$!s+,g00QGS2xQ10f8O2f4g00QeS2yQ10O1O4S2zf2Q!sF%6O2O4S2{f1!sh'x!#E[%f3!s2&7O2S2|O4O4g00RCS2}!sn$g00RaS2~g00SES30!s;'T0S3!s-$OS32Q32g00ToS33g00UOS34Q!sQ&Q31Q!sG$Q!sB$V3S35!sB;WS36!sB:W;S37!uk%WfS38Q10Q15!#?p&39g00XIS3:Q!sA&8O2S3;!uB$Y0S3<O7Q!t&9Q!s}$!s]'6O2S3=g00YPS3>Q39O4Q3<O7S3?O7Q!u09!t#B;g00Z7S3@!st,!sXB=Q3>Q3;!sS&O7O7g00Z^S3AQ32O1Q2~!sd9!w:8!u'Wg00[@!v-$2O2S3BQ3:g00[cS3C!vJ+g00\FS3DQ3D!wL%!wN$E!vg'5!s>1FO3S3G!uuI;!uu$!sS'!w=[GQ3@Q3B!tAO!sS'S3H!tF%!w6~!w60Q!w%$!vY&3D!{?+1S3IO2S3J!u<IE!u<$!sS'O7S3K!t\YJ!vZOE!vZ2L!vZ~!vZG!~p&M!t_+N!sfBF!u7$M!z-Cg00\kS3O!sB7f:O6!t4HB!~3-!vB~!vB?17O2S3P!v=+Q!saB9!u/$P!yl-R!tR<!v;9;O6S3S!t5H!y],T!vAH!#4s@]OS3U!t+$MQ3PO3!{=$!|[,!t&]!vo$@!yK,S3V!su+3?O8!s$/g00^2!sq,3O2S3Wg00^Tf0f2Q1gg00_FS3Xg00_fS3Y!#U3$!s6$`F!#WF$Q3YO3dg00a2!x1$2f1O3O4S3Zi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#_5$8i294__x!#]|$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__p!t>%?i2@4__p!t>%@!#WF@!#Xb+1!#[Y$MQ10f0!uo$!#XX&7f1!s@-7!#[-&!#Zb-Yf7f6O2S3[!sP+8Q3[!#Z_,3[!#Z_,f8Q12O3S3\!sq/!#]l%f8!#Y~,rQ!sJ1o!#f'&3]!sT+5!sT&f;!sS7!uL,5!u2%Q1nf=!s9'!tV&^!s]%1Q14f7f8O!#^A%1Q12f8O2S3!#f]%!sC$3pB1000!s+J127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q11f>!vU&1f?!s0$f3f5f7f@f>f?f9f1f2f4f6f8f:f;f=OAi2A7__arith!zJ$Ai2B2z4!s2$Bi2C2H!s2%Ci2D2z3!s2$Di2E2H!s2%Ei2F2z2!s2$Fi2G2H!s2%Gi2H2z1!s2$Hi2I2H!s2%Ii2J2z0!s2$Ji2K2H!s2%KO4!#m-$g00aQS3`Q!#pG$!#km&!#rN$bo!zB$!s9$f6f4O4O6!w0$IQ1UQ1QO3e!#o>&G!sW$dT!sW$!#p/$F!sU%Pg00e3S3a!#r3$O6Q1Lg00fOS3b!#rX+Q1?O3O6!su'A!su$g0S3c!sJ&3O1Q1@!sJ%Ig00gRS3d!#qP+;!sq/!#sX&5O1Q1>!{c%O3!|$%g00gjS3e!u;$!sb15!sb/6!sb%8f7O!zB$f!z[%IQ3df!#kE+0f0!#oe%!sc$!sv$3fO2O2S3gQ!u3+5O1Q!sh$6Q3df1Q3gO2Q!tR0!tE'7!tE%9!{>%h!tC-3!t7&7!#s%$!tO/!#sd&3hO2!sI&O2S3iQ!w$+7O1Q!st$!tO$2!sq&6O1Q3i!|k$!t[0>f:f9!}&%!tI$4!sV&8O!#su+9!#s-$!tU/!s;$Q3a!sd&6!u+2!#r|%9O1!sr&!sf%Q1Hg00hFS3jQ1:O1S3kQ3XQ3kg00hhS3l!zT%!sV$S3mg00iHS3n!vT0!sz$>f;f:!ws%of4O3Q3A!sw&pn010!s#$20000Q3kQ1MQ3kf0Q!so&!#x#3<!u;$4O4f5O3O3i2L1o!u`$Lg00if!tb-g00jKS3q!vG&!s<-oS3r!s7&f4O2Q3mO3Q3lf5!v^+!u_$!s`$6Q1<f:!s:%r!s2&!#iY&!v/'f1Q!un2=!un%?f>O2S3sO3f8O3S3tQ!ui5!u^:?f=f<!u^$8O3O3f1Q3df7Q1<f;!t[$1H!tM$!sd$3sg00kIS3u!tJ&!zc%vO3!vpG@f>f=O4S3wO4f9O3S3x!#yY%LQ!#yA+<Q14f=Q1_!x_'yO1S3zQ3vO3S3{Q!#nI-3yO2S3|Q14!#o=%=O2S3}!sc-~O3Q!#x`2Q!#x[-`Q3zQ3|!#t#HQ3yQ3y!#t%$!tK$O<Q3vQ3~!#vY:k`!#vV,4g00l@!w|'3}!#uCI=f=!#uC%=O2O<S40f8!uX&!tX&!ue+41OBO<g00lcS42Q3df8Q1<f<!x7%o!s\+!vJ$<O2S43O2S44!vA,3d!tG$og00mJS45!t9,41!sq&Q1ef<O1S46!u7J<f<!u7&<!u7%7O<f0O4Q44Q!tt%9!#3&%=!#3&'?!#3&$>!uM%8O2S49!u:+!~K$V!v`$!#s`%!uI&?O2S4:!s3&>O2S4;!#3i$O2S4<!u\5Q45f9!sx+!vj'!}O$S4=Q49Q1VQ1ef=O1S4>Q1jQ1ef?O1S4?Q1ef>O1S4@O2S4AO2!xq8Q!#~30Q!#~-$=O1Q4>Q40Q48Q4A!s`:!#}%-jQ!#|T$?O1Q4?!w>J?f?!w>&?!w>%B!vq&Q4@!siJ>f>!si&>!si%COBOBO<f5O4S4DQ4<g00mlS4Ef:O1!#Bo$Q1_!#4v$S4F!#z^%!vB$G!#C}/@O!#za0!sI$Hf@!#FV,@!#yI-4H!#yI+4I!s[&AO2S4J!sk$!#zg$4fBQ1_f=!tM%KO!#G,0!s7%!#3F,4KO2S4LQ4K!#G0,4K!tF0L!#|%1Q14fCQ1_!zZ%O2!tL+fEO2S4M!u\0E!u\2!sI$NfE!u\-E!t<0N!u\-O!s[&FO2S4P!u\-Yf0f4O2S4Q!uW3Q!uW3QO2S4RQ4Q!uW/Q!tA0R!uW4Yf1f5!uR1G!t81!s6%!uO-GO2S4SfG!uO-G!t40S!t42fH!t,&y!$#b%4T!#LZ+!#OT$!t-&V!sG'U!#}{$!t,&2!#~b,4Uf!vT+VQ1V!$#O$S4W!#~>C!s%'!#jj1!#oz'!s%%kO1S4XO1S4YO1S4ZO2S4[!sR'l!#me,!#k5$4\!#k5&4]!t%3!s^6X!#l#3L!#s$$4^O3S4_!sz%`!sz+a!sz&!t'+!s/~!s/+!tC4!vK24YO2S4b!v&-DO!#ow'4c!u}4b!ut7F!#le$!s[&d!t84@!s[7!#u<$4e!s^+!#wx4!#p%'!#z_'!#wN-!w1$gO3S4h!tL-i!sl=a!sZ&j!sS+k!sS,4e!s:&l!vP'c!s/F!sS+!sp'!tN+!uE+!v-+!vl5!wI&XO2S4m!s:'UQ2a!uF-n!sd'n!t#4i!tK4l!t0926Q4Z!#6Z$o!s?'l!t>-!wl44^!#r'+!#u4-!tS+!wj84j!u--!#vJ4!xk/!wx$S4q!sS&r!vnN!ym/4q!t>+s!th64h!sE+t!sE34oQ!~N-u!sE7!}q,v!tS'u!s/~!s/3!tC5!u;'!uc+!xzG!v{,!wY4!z3,!$%r'WQ2`!~+0w!sd'w!t#4!{Z>!s\5!u2j!{v6!t^G!s\5!}y+d!t^O!~r|!vP6!t^G!s\5!t^d!#~b~!#~b,!s$~!s$hQ!$$M%!$$B-Q!$#z$!$#i,:O2f6Q!$$C'O4f!sW2!sL$9O2f5!sL,f3Q2|O4S4xO4Q!$$7%!#pU~!#pU&E!#pU,5Q3I!#8`$y!#y[NE!#zvD!#pT8<O6S4z!t2G!t_+!#sl^K!tmR=O6S4{Q!#xM~!#xM>!$$#+Q3DQ1!#a=$4|Q39O3S4}!whH4y!v\$}!whE!sl@}!#|+M!tA%!#xe~!#xeEF!tyI|!ty$F!v<a3F!v<O|!#xc04~!v?~!v?>!#y:$PQ3MO3S50!~MI=Q3>Q!sS+!vMZ50!$&iN=!yclR!vMYP!t|2!#}[HV!#|y`M!wj$!$5E&!srgE!srh!yL+J!$#`%F!s}h!$#`$P!sr3!y0G!t`%9!{-$!y;'8!s$7Q3WQ3Z!$#:$!$#-$!#~}$pB012!#~#$!#}w$9!s+$:!s+$;!s+$<!s+$=!s+$>i2M4__x!sL%Mi2N5__x1!#_S$N!s+$?!s+$@!#WRH!$X4+!$Zf'f7!#}&'f:!s9+9O!#~I-!#}$'7!#}$+<!s9'!#Z<,!#~v0:f3O2S5!$#H+;Q5!$#c,Q51!#~v-;!#}F$52!sq3f8O2S5!$f:%f;f8!#Zh,8!sh$S54Q!s^5!#~/$6O2S55!t4+4Q55!tQ/5!tQ/4!tQ&6!sq-!tG+6!tG,54!s:'!ur,3_Q1of9f>O2Q1of:!s/%1Q14f<f=O2S57!s9+2f=!v2/7!$#]Q!$#ulM!s+$N!$$%4L!v5&1f5f3O2f5f7f1f3fNfLfMQ1_fHO1f;f9!$$1,<f=f>f?fIfKOG!$$-&O2z!{_%Oi2P2H!s2%P!$$@$!$$:$!$$4$!$$-$!$$$$!$#z$!$#t$!$#n$!$#h$!$#b$i2Q4cstr!s4$Qi2R3Hj!$#}$Ri2S4Hjn!s4%SO4Q3{!#z9&<Q14f>!#kh+58O1S59!sB$M!#tS+1>fAf@!$n?$!#t:;Af?f>O4O4f:O3S5:!$oX-3kg00nQS5!#~U$CQ19g00o3S5<Q10f@Q58O3S5=O!zt$>!#uQ-!so+L!so'10KS5?!tM,3nQ10Q3w!}S$4S5@!se+Q!t>-Q!t9%AQ14f?!#jo'!#ci%5A!$pj'!t5%j!#5G$5;Q10Q5!zf$B!s<+!t&&AQ!tT-f0O4!sh,g!sG$!tr-5BO4O2!ty'`!uk$f>!#nx%!#wb$g010!$+J&=O1f@f>f9Q1S!#r+%!sP%2S5C!#qi,3}O2S5D!#q=A4=!#ux,40O<Q42Q5CQ!s_N4>!s_$f1O4S5EQ5D!#sm%:!#sm%>!#sm'@!#sm$?!t{%FO2S5GO!#sm&:!#sm$4;!#sm+4HQ4:O!#sY&5H!ta9:!sd+!#sY&!#}n$5G!sv$@!#sO%@O1S5IQ4?O2S5JO!#sHN!#q{%4CQ5FQ5J!#sHM@O1Q5I!#r]I@f@!#r]%@!$pv&!#t0%4B!#rg%6O4S5KQ5HQ4Ef;!#rb-;!vs%LQ4GQ4IQ!#q^,fCO2S5!#p80CO!#mg0!sI$NfC!#8v,C!#mg-5!#p8,5!#p8&DO2S5!#p8+f!x?$Q!t60F!sh+4PfF!t+-F!#nm/P!t+-RQ4S!sz$uQ1wQ1x!s2$zQ1|Q1}!w4,!#X=%!#UE2xQ10f2O2f1!#Tf+!#TZC!#@SB:!$SY,5S!#A3'5S!#@BH!u''of0!$>9$of1f2O2!#9{4f0!|n%GO1f=O!$98$A!s+$!#8HY!s+$Q!s+$R!s+$SO4O6!$8c$3kQ5>Q5@O3eQ3xg012X!tu$:Q1Df9Q3wO5O6!#83+@f?O2Q5!#4;$3:f@f?Q58Q!~O%!zQ05L!x~&AO!#?{0A!x_,JfA!x{-A!x{0J!#tj2BO2!y{,D!s{2D!zb,PfD!s{-D!z~0!yx,Q4N!yu35QQ!z5+4TQ4VQ!#tzJ~Q!#i2/!$li-dO3S5T!#eg&5U!sS&!s/b!#g'>A!#lK3C!$lN'O!#gA'5!$o'&5V!szFUQ2A!sd0W!s[,4_!s:&X!sx'!s/+W!s/<!t;6!$no-!$le/5Y!sd'Y!sd3!#of+!#sk'`Q2c!sd0Z!te4X!tSI!s/%c!$ro$5[O3O3S5\!#pb0!siH`Q!sd%O!$iT;LQ2!#oT'5!#x;4lQ!yY-^!u='!s/b!t55!x]+RQ2O!t{=!sM/!w:+M!uU5!w7H!#nz-@!w~0!$iY&!s/,]!u1<!sv0!#tw,5`!sY'`!tc<!y7+!yl9c!st-!#|~&!s/?!z,PlQ5\!w/=!$r0-d!v|4!v+=!}n0!s_,S5!$mU&!s/,!v+5!sJ5]!#ml~!#mlN!#=}2{f1Q4xO4S5c!#kP~!#kP2JQ3:Q4|!#^VHF!$c_1!#fVX|!$[E1!tAE!tn+S5d!#c@uQ!vBE!$_`/!so<S!soH!#hs~!#hsD!#lO$;Q3EO3S5e!wLH!#gf$!sS+O7S5f!tR;4zQ!#h,w!$gdB!#rt$M!zZa3M!#eO1H!ud%g!wn~!wn:=!|-I!$ld$=!w`-h!tDY=!up2!#t-H!#e8E!$vk+!sr_9!#pp1!#gwd=!$hY+M!s}h!ue%=!sr3!xr[@!tw-9O3S5i!y$H5i!vH$!{o,!#hd|!s+$M!s+$!#hML!#hJ&4f8!#L9&f5f4O3S5j!#LW'8f4!sC-8O3S5k!#g734O2S5lQ!s]&f:Q!$e{&!#hN0!$]^$5m!sw+:Q5mO3O2S5n!#i8-:!#fu%o!sk-!#ih':f!#gV,!$g;$2Q!sQ%S5p!#gK&l!sT+4!t/%q!sW&4!sW/!#f{%6O2Q1of7f;O!$h#+:!$h#%3_!s`%!#i7%9f:O2S5r!sY$Q5rf;O!#St-!#gI~!#gI-!#gC-!$lA$9O2!#gJ'!$K|$S5sf5f7f9f1f3fK!#gN$GO1fL!$hW/<fHfJO!#UN$!#UfuQ!$[g$>O1f9O2f0O6i2T1!se%TQ3tg014S!$]X,3sf8O4O6i2U3Hj!%XM$Uf!|p$rQ!$\x$f7O2Q4!$^Z&<!$\i$Q11Q43Q!$XN'5t!#`_,rQ1_Q11g0157!sZ&Q46Q47!$Wz-!$W0%5tQ4DQ4<Q!$R#%4F!#^4/5MQ5OQ!#]0%!#U=,4MQ4OQ!$NZ$!#U=3!#U@Q!#Q54DQ2MO3S5uO3S5vO3S5w!#HK%x!#Hu<RQ!sV%yO3S5z!sV&{!#HN&!s/+!sh>!#Q''CQ2s!#GT&!#Jr?!$D$-X!sX-S5|!t>'|!t>FRQ2C!t>6!%<7'!$?]=lQ2OO3S5}!#LnF!sP$~!#QI<5v!u6'6!wm5lQ5y!sE+1!sE&!s/,0!vDFAQ2B!vv?!v8+BQ4g!sMF!v_+a!$H>'!sX0!$F1,5~!u0&!su-5}!sT0p!w>4!wG46!t[5U!vu$!tE;!vZ,z!vZ+3!ss'3!uP65w!ss'!#P>i!#OV'!#OF~!#OF4P!#OFTP!#Gj`!#OF%!$&7'!#Nqw!#GgE!%=;IP!uj$9!ujES!soH!#OCe!#Mr<!#D#@e!#I80!#NDH!#LI[!#K-<4z!#J\m!%2DhJ!#J\mP!tfm5i!#KE84{!#I'~!#I'2i2V4__p!#}d$V!#>yH!#I<&3!#I</3!$0b-f3O2Q!#I,5!#o$'f4!$db$!#I3$!$0=+5n!#Fz%5m!#G]/!#H6$5qQ1nf>!#Gr0!$qP$f:!#Gr%!s/+Q14f8f9O2f:O2fD!#GW~!#GW>!s+$Vf0!#tR%3p!$,+;MfKfJO4O4fFO3O3Q5sQ11fJ!u~$!#G}&Q1_fFO1f3fLfJfK!#G}1=fGO!#G_$!#G}pK!y5$Tf0O1i2W1bn200212W000010211000!s'$i2X2b!$0L$X!s+$W!ud'!%-c&8O1Q3oO3f4O3g015Y!s>0!%1Z$i2Y2Hj!sf$Y!s+1012Yi2Z1j!s1$ZO5i2[2H!$:d$[i2\2H!#I5$\i2]2Hk!s2$]!s+$0i2^1!s7%^i2_1!sZ%_i2`1a!s1$`o").
Qed.

Lemma av8_write : forall m A a n i (b : byte) v,
  u8arr psegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> b = Z_to_bv 8 v ->
  u8arr psegs (write_to_mem m (wa (A + i)) [b]) A (av8 (arr_set a i v) n).
Proof.
  intros m A a n i b v ARR Hi Hn ->. rewrite <- av8_upd by assumption.
  apply u8arr_write; [exact ARR|]. rewrite av8_length. lia.
Qed.

Lemma av16_write : forall m A a n i (w : word) v,
  u16arr psegs m A (av16 a n) -> 0 <= i < n -> n <= arr_len a -> le2 w = le2 (wz v) ->
  u16arr psegs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (av16 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite <- av16_upd by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write psegs); [exact ARR|]. rewrite av16_length. lia.
Qed.

Lemma av32_write : forall m A a n i (w : word) v,
  u32arr psegs m A (av32 a n) -> 0 <= i < n -> n <= arr_len a -> le4 w = le4 (wz v) ->
  u32arr psegs (write_to_mem m (wa (A + 4 * i)) (le4 w)) A (av32 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite <- av32_upd by assumption.
  pose proof (u32arr_write psegs m A (av32 a n) i w ARR ltac:(rewrite av32_length; lia)) as W.
  unfold u32arr in *. rewrite <- (u32s_upd_le4 _ _ w (wz v) E). rewrite upd_length in *. exact W.
Qed.

Lemma avct_write_fc : forall m A fc dl n i (w : word) v,
  u16arr psegs m A (avct fc dl n) -> 0 <= i < n -> n <= arr_len fc -> le2 w = le2 (wz v) ->
  u16arr psegs (write_to_mem m (wa (A + 2 * (2 * i))) (le2 w)) A (avct (arr_set fc i v) dl n).
Proof.
  intros m A fc dl n i w v ARR Hi Hn E. rewrite <- avct_upd_fc by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write psegs); [exact ARR|]. rewrite avct_length. lia.
Qed.

Lemma avct_write_dl : forall m A fc dl n i (w : word) v,
  u16arr psegs m A (avct fc dl n) -> 0 <= i < n -> n <= arr_len dl -> le2 w = le2 (wz v) ->
  u16arr psegs (write_to_mem m (wa (A + 2 * (2 * i + 1))) (le2 w)) A (avct fc (arr_set dl i v) n).
Proof.
  intros m A fc dl n i w v ARR Hi Hn E. rewrite <- avct_upd_dl by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write psegs); [exact ARR|]. rewrite avct_length. lia.
Qed.

Definition agree_on (lo hi : Z) (m m' : mem) : Prop :=
  forall a, lo <= a < hi -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Lemma agree_on_sub : forall lo hi lo' hi' m m', agree_on lo hi m m' -> lo <= lo' -> hi' <= hi -> agree_on lo' hi' m m'.
Proof. intros lo hi lo' hi' m m' H H1 H2 a Ha. apply H. lia. Qed.

Lemma bytes_at_agree : forall m m' A bs, bytes_at psegs m A bs -> agree_on A (A + Z.of_nat (length bs)) m m' -> bytes_at psegs m' A bs.
Proof.
  intros m m' A bs (H1 & H2 & H) AG. split; [exact H1|]. split; [exact H2|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. destruct (AG (A + Z.of_nat i) ltac:(lia)) as [E _]. rewrite E. reflexivity.
Qed.

Lemma wr_at_agree : forall m m' A n, wr_at psegs m A n -> agree_on A (A + n) m m' -> wr_at psegs m' A n.
Proof.
  intros m m' A n (H1 & H2 & H) AG. split; [exact H1|]. split; [exact H2|].
  intros i Hi. destruct (AG (A + i) ltac:(lia)) as [_ W]. apply W, H, Hi.
Qed.

Lemma rw_cells_agree : forall m m' A cs, rw_cells psegs m A cs -> agree_on A (A + Z.of_nat (cells_size cs)) m m' -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - apply (bytes_at_agree m); [exact Hb|]. rewrite cells_bytes_length by exact Hwf. exact AG.
  - apply (wr_at_agree m); assumption.
Qed.

Lemma u8arr_agree : forall m m' A bs, u8arr psegs m A bs -> agree_on A (A + Z.of_nat (length bs)) m m' -> u8arr psegs m' A bs.
Proof. intros m m' A bs [Hb Hw] AG. split; [apply (bytes_at_agree m)| apply (wr_at_agree m)]; assumption. Qed.

Lemma u16arr_agree : forall m m' A ws, u16arr psegs m A ws -> agree_on A (A + 2 * Z.of_nat (length ws)) m m' -> u16arr psegs m' A ws.
Proof.
  intros m m' A ws H AG. unfold u16arr in *. apply (u8arr_agree m); [exact H|].
  rewrite u16s_length. replace (Z.of_nat (2 * length ws)) with (2 * Z.of_nat (length ws)) by lia. exact AG.
Qed.

Lemma u32arr_agree : forall m m' A ws, u32arr psegs m A ws -> agree_on A (A + 4 * Z.of_nat (length ws)) m m' -> u32arr psegs m' A ws.
Proof.
  intros m m' A ws [Hb Hw] AG. split.
  - apply (bytes_at_agree m); [exact Hb|]. rewrite u32s_length. replace (Z.of_nat (4 * length ws)) with (4 * Z.of_nat (length ws)) by lia. exact AG.
  - apply (wr_at_agree m); assumption.
Qed.

Lemma agree_on_munch : forall W m m' lo hi, munch W m m' -> wmono psegs m m' -> 0 <= lo -> hi <= 2^64 ->
  disjoint_from W lo (hi - lo) -> agree_on lo hi m m'.
Proof.
  intros W m m' lo hi MU WM Hlo Hhi D a Ha. split; [|apply WM].
  apply MU. rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D| lia].
Qed.

Lemma u16arr_transport : forall W m m' A ws,
  u16arr psegs m A ws -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W A (2 * Z.of_nat (length ws)) -> u16arr psegs m' A ws.
Proof.
  intros W m m' A ws H MU WM D. unfold u16arr in *. eapply u8arr_transport; eauto.
  rewrite u16s_length. replace (Z.of_nat (2 * length ws)) with (2 * Z.of_nat (length ws)) by lia. exact D.
Qed.

Lemma wr_at_app : forall m a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at psegs m a (n1 + n2) <-> wr_at psegs m a n1 /\ wr_at psegs m (a + n1) n2.
Proof.
  intros m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i) with (a + n1 + (i - n1)) by lia. apply HB. lia.
Qed.

Lemma u8arr_app : forall m A b1 b2,
  u8arr psegs m A (b1 ++ b2) <-> u8arr psegs m A b1 /\ u8arr psegs m (A + Z.of_nat (length b1)) b2.
Proof.
  intros m A b1 b2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add, wr_at_app by lia. tauto.
Qed.

Lemma u8arr_sub_bytes : forall m A bs (k n : nat), u8arr psegs m A bs -> (k + n <= length bs)%nat ->
  bytes_at psegs m (A + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros m A bs k n [Hb _] Hk.
  rewrite <- (firstn_skipn k bs) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb].
  rewrite length_firstn, Nat.min_l in Hb by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in Hb. apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Lemma u8arr_split3 : forall m A bs (k n : nat), u8arr psegs m A bs -> (k + n <= length bs)%nat ->
  u8arr psegs m A (firstn k bs)
  /\ rw_cells psegs m (A + Z.of_nat k) [CB n (firstn n (skipn k bs))]
  /\ u8arr psegs m (A + Z.of_nat k + Z.of_nat n) (skipn (k + n) bs).
Proof.
  intros m A bs k n H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply u8arr_app in H. destruct H as [H1 H2].
  rewrite length_firstn, Nat.min_l in H2 by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in H2. apply u8arr_app in H2. destruct H2 as [H2 H3].
  rewrite length_firstn, Nat.min_l in H3 by (rewrite length_skipn; lia). rewrite skipn_skipn in H3.
  replace (n + k)%nat with (k + n)%nat in H3 by lia.
  split; [exact H1|]. split; [|exact H3].
  apply rw_cells_of_u8arr in H2. rewrite length_firstn, Nat.min_l in H2 by (rewrite length_skipn; lia). exact H2.
Qed.

Lemma u8arr_join3 : forall m A (b1 b2 b3 : list byte) (n : nat),
  u8arr psegs m A b1 -> rw_cells psegs m (A + Z.of_nat (length b1)) [CB n b2] ->
  u8arr psegs m (A + Z.of_nat (length b1) + Z.of_nat n) b3 -> u8arr psegs m A (b1 ++ b2 ++ b3).
Proof.
  intros m A b1 b2 b3 n H1 H2 H3. apply u8arr_app. split; [exact H1|].
  assert (E : length b2 = n) by (destruct H2 as [[[E _] _] _]; exact E).
  apply u8arr_app. split; [apply (u8arr_of_rw_cells psegs _ _ n); exact H2|]. rewrite E. exact H3.
Qed.

Lemma u8arr_join3k : forall m A (b1 b2 b3 : list byte) (k n : nat), length b1 = k ->
  u8arr psegs m A b1 -> rw_cells psegs m (A + Z.of_nat k) [CB n b2] ->
  u8arr psegs m (A + Z.of_nat k + Z.of_nat n) b3 -> u8arr psegs m A (b1 ++ b2 ++ b3).
Proof. intros m A b1 b2 b3 k n <-. apply u8arr_join3. Qed.

Global Opaque zseq.
