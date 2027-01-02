(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItShape.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItCover.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ItShape () := KReplay.lz_vm "##IAI47Corelib7Numbers7BinNums1Z00C46Stdlib5Lists4List2In!s[,4Init9Datatypes4prod00K!sFA1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ItDefs<trips_writes!t0x2NZ!s~tMath6NZ_posC5!w3&6ZArith6BinInt1Z2leK!wm?2!sD=8positive03!w{25Logic3and00!sA82ex!x8/!tF61!u$>t!wHx;trip!xQx7ItCover?In_!y_0!{h'9micromega;ZifyClasses7rew_iff!v`:q!vz4!{r,3nat00C!sE;6lengthK!se@2!sEA!wg=6of_nat!yOG2!uyB5mkrelC!uw77iff_sym!tU34Znat5Nat2Z7inj_iffK!v_;1!sc>9is_nonneg!u_<>pow_po!sN+!zTw4MAXL!tP<3pow!y584True00!s_<:pow!u,&!#6O<list01I!wi5:ZM!wt,!t#$!ue$!zO>!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!~W=!ur%1!sF<6option!~58!ut&B!uI&C!yl@CZ!sT$Checker_sou!wX?bool!#>W>!sF$1!t@A=!t@0C!zH<4find!~Hq@InftreesCoverage;entry_shape!#3[xused!#3[<sub!#9j8or00!#<jxfill!#B=~;link!#=s~r>!#=s%!t3':!t3rShape5!s+$:!vL$!y5%!t5~:!vR$!t5$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma nth_bounded : forall (l : list Z) lo hi k, forallb (fun v => (lo <=? v) && (v <? hi)) l = true ->
  lo <= 0 < hi -> lo <= nth k l 0 < hi.
Proof.
  intros l lo hi k H Hz. destruct (Nat.lt_ge_cases k (length l)) as [Hk|Hk].
  - apply (proj1 (forallb_forall _ _)) with (x := nth k l 0) in H; [|apply nth_In; exact Hk].
    apply Bool.andb_true_iff in H as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
  - rewrite nth_overflow by lia. lia.
Qed.

Lemma lext_byte : forall k, 0 <= nth k lext_l 0 < 256.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.
Lemma dext_byte : forall k, 0 <= nth k dext_l 0 < 256.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.
Lemma lbase_short : forall k, 0 <= nth k lbase_l 0 < 65536.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.
Lemma dbase_short : forall k, 0 <= nth k dbase_l 0 < 65536.
Proof. intros k. apply nth_bounded; [vm_compute; reflexivity | lia]. Qed.

Lemma sym_entry_range : forall ty s, 0 <= s < nsyms ty ->
  0 <= fst (sym_entry ty s) < 256 /\ 0 <= snd (sym_entry ty s) < 65536.
Proof.
  intros ty s Hs. destruct ty; cbn [sym_entry nsyms] in *.
  - cbn. lia.
  - destruct (Z.ltb_spec s 256); [cbn; lia|]. destruct (Z.eqb_spec s 256); [cbn; lia|].
    cbn [fst snd]. pose proof (lext_byte (Z.to_nat (s - 257))). pose proof (lbase_short (Z.to_nat (s - 257))). lia.
  - cbn [fst snd]. pose proof (dext_byte (Z.to_nat s)). pose proof (dbase_short (Z.to_nat s)). lia.
Qed.

Lemma wrap8_idem : forall z, wrap8 (wrap8 z) = wrap8 z.
Proof.
  intros z. apply wrap8_small. unfold wrap8. change 255 with (2 ^ 8 - 1). rewrite land_ones' by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma entry_sym_entry : forall ty s, 0 <= s ->
  wrap8 (fst (entry ty s)) = fst (sym_entry ty s) /\ snd (entry ty s) = snd (sym_entry ty s).
Proof.
  intros ty s Hs. destruct ty; cbn [entry sym_entry].
  - cbn [fst snd]. rewrite wrap8_small by lia. split; reflexivity.
  - destruct (Z.ltb_spec (s + 1) 257), (Z.ltb_spec s 256); try lia.
    + cbn [fst snd]. rewrite wrap8_small by lia. split; reflexivity.
    + destruct (Z.leb_spec 257 s), (Z.eqb_spec s 256); try lia; cbn [fst snd].
      * rewrite wrap8_idem. rewrite wrap8_small by apply lext_byte. split; reflexivity.
      * rewrite wrap8_small by lia. split; reflexivity.
  - cbn [fst snd]. rewrite wrap8_idem. rewrite wrap8_small by apply dext_byte. split; reflexivity.
Qed.

Section Shape.
  Variable wl : list Z.
Variable ll : list Z.
Variable root : Z.
Variable ty : codetype.
Variable table : Z.
  Hypothesis Hll : Forall (fun l => 0 <= l <= 15) ll.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hroot : MINL wl <= root <= MAXL wl.
  Hypothesis HM1 : 1 <= MAXL wl.
  Hypothesis HK : TM wl (MAXL wl) <= 2 ^ MAXL wl.
  Hypothesis Hns : NC ll <= nsyms ty.
  Hypothesis HU : used wl root (NZ wl - 1) < 65536.
  #[local] Set Default Proof Using "Hll Ewl Hroot HM1 HK Hns HU".

  Lemma HW' : forall l, 0 <= W wl l.
  Proof. rewrite Ewl. apply (W_of_nonneg ll Hll). Qed.
  Lemma HL' : length wl = 16%nat.
  Proof. rewrite Ewl. apply (wl_of_length ll Hll). Qed.
  Let HW := HW'.
  Let HL := HL'.

  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation len_at := (len_at wl).
  Local Notation used := (used wl root).
  Local Notation noff := (noff wl root).
  Local Notation curr := (curr wl root).
  Local Notation drop := (drop wl root).
  Local Notation islong := (islong wl root).
  Local Notation newtable := (newtable wl root).
  Local Notation wsym := (wsym wl ll).

  Lemma wsym_ok : forall k, 0 <= k < NZ -> 0 <= wsym k < nsyms ty /\ LofS ll (wsym k) = len_at k.
  Proof.
    intros k Hk. pose proof (wsym_spec ll Hll k) as WS. rewrite <- Ewl in WS. specialize (WS Hk). destruct WS as [A B].
    split; [lia | exact B].
  Qed.

  Lemma here_shape : forall k x, 0 <= k < NZ ->
    (islong k = false -> x < 2 ^ root) -> (islong k = true -> 2 ^ root <= x) ->
    entry_shape ty root (used (NZ - 1)) x (here wl ll root ty k).
  Proof.
    intros k x Hk Hs Hlg. pose proof (root_range wl HW HL root Hroot HM1) as RR.
    pose proof (wsym_ok k Hk) as [SR SL]. pose proof (len_at_spec wl HW HL k Hk) as [L _].
    unfold here. destruct (entry ty (wsym k)) as [op val] eqn:E.
    pose proof (entry_sym_entry ty (wsym k) ltac:(lia)) as [E1 E2]. rewrite E in E1, E2. cbn [fst snd] in E1, E2.
    pose proof (sym_entry_range ty (wsym k) SR) as [B1 B2].
    left. exists (wsym k), (len_at k). split; [exact SR|]. split; [exact L|].
    rewrite code_op_pack, code_val_pack, code_bits_pack. rewrite E1. split; [reflexivity|].
    rewrite <- E2. split; [apply wrap16_small; rewrite E2; lia|].
    unfold ItDefs.drop. destruct (islong k) eqn:HLg.
    - right. pose proof HLg as H'. unfold ItDefs.islong in H'. apply Z.ltb_lt in H'.
      rewrite wrap8_small by lia. specialize (Hlg eq_refl). repeat split; lia.
    - left. pose proof HLg as H'. unfold ItDefs.islong in H'. apply Z.ltb_ge in H'.
      rewrite Z.sub_0_r, wrap8_small by lia. specialize (Hs eq_refl). repeat split; lia.
  Qed.

  Lemma fill_shape : forall k i v, 0 <= k < NZ -> In (i, v) (fill_writes wl ll root ty table k) ->
    entry_shape ty root (used (NZ - 1)) (i - table) v.
  Proof.
    intros k i v Hk Hin. pose proof (fill_writes_range wl ll root ty table HW HL Hroot HM1 HK k i v Hk Hin) as R.
    pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [C1 [C2 C3]].
    apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k i v ltac:(lia)) in Hin as [-> _].
    pose proof (lay_inv wl HW HL root Hroot HM1 k Hk) as [LS LL].
    apply here_shape; [exact Hk| |].
    - intros HS. destruct (LS HS) as [En [Ec Eu]]. rewrite En, Ec in R. lia.
    - intros HLg. destruct (LL HLg) as [N1 _]. lia.
  Qed.

  Lemma link_shape : forall k i v, 0 <= k < NZ -> In (i, v) (link_writes wl root ty table k) ->
    entry_shape ty root (used (NZ - 1)) (i - table) v.
  Proof.
    intros k i v Hk Hin. pose proof (root_range wl HW HL root Hroot HM1) as RR. pose proof (MAXL_spec wl HW HL) as [MM _].
    apply (In_link_writes wl root ty table HW HL Hroot HM1 HK) in Hin as (Hk1 & N & _ & -> & ->).
    pose proof (newtable_long wl HW HL root Hroot HM1 (k + 1) N) as Lg.
    pose proof (lay_inv wl HW HL root Hroot HM1 (k + 1) ltac:(lia)) as [_ LL]. destruct (LL Lg) as (N1 & N2 & N3 & N4 & N5).
    pose proof (used_mono wl HW HL root Hroot HM1 (k + 1) (NZ - 1) ltac:(lia) ltac:(lia)) as UM.
    pose proof (Pfx_bound wl HW HL root Hroot HM1 HK (k + 1) ltac:(lia)). pose proof (Pfx_nonneg wl HW HL root Hroot HM1 (k + 1) ltac:(lia)).
    pose proof (rev_bound root (Pfx wl root (k + 1)) ltac:(lia)) as RB.
    pose proof (pow2_le_15 (curr (k + 1)) ltac:(lia)).
    right; left. rewrite code_op_pack, code_val_pack, code_bits_pack.
    rewrite !wrap8_small by lia. rewrite wrap16_small by lia. repeat split; lia.
  Qed.

  Lemma trips_shape : forall i v, In (i, v) (trips_writes wl ll root ty table NZ) ->
    entry_shape ty root (used (NZ - 1)) (i - table) v.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ItShape ()) [] "##Ksp%1p'2g0000S10Q10g000NS11g000eQ!s9$O2S12g001ES13!s9%f1f0O4g001ep,2wlp,2llp,4rootp,2typ,5tableg003GS14!sL$O1O6S15O3g004_!s_'HWp,2HLp,3HM1!s{$6;S16g006WS17g0075S18O1Q!sm,2g007ZS19Q11Q12Q!tf+3f2O4S1:Q!t5&85S1;!sB%Q19!s%$6g008OS1<f0!sn$8mS1=f0!t+/O2S1>!t%35f4!tl$9IS1?!ulAf0O6S1@O3O2i201kpB012!vf$ApB1!w2$BQ!tf0!t<44f3O4S1CQ!sm%!sh'!sM'C!uW$S1D!sv%Q1D!svB6f5O4!ss0S1EO2!se%g00:j!uIA!wo/5H!sE%3HM1p,2HK!vZ,Q1:g00<Pg00=7S1Fg00=QS1Gg00>0Q10!sM%2S1Hg00>PS1IQ!s%Og00>oO1!s$AS1JO3Q1F!{4%?NS1KQ1HO1S1LQ!yf$?nS1MQ!s%,8!sb/NO3S1Og00@SQ1G!v\$FQ1GO1Q1K!s{%O1!s?$Gg00A8!s9%Q1Kf1!sI$f0O1!tL&G!|4$3g00AU!s1$2O3i211y!wF$1i221x!s1$2Q1HQ1Lg00B8S1P!sv$LO2Q1JQ1NQ!s7&NO2O<!wG$O4Q!to$BR!uM$Q16Q1<!sX$g00C7Q17!uL,S1Qg00C_S1R!{D+Q1=!sW$QO2!sb'!sC3g00E9Q1Q!s@/S1S!yF'!z3'6!sn'S1Tg00EVS1Ug00F2!sa0f1O3pB0000i232Ha!uj$3Q1TQ1U!sj'!t%/!sC$0g00FVg00G6S1VO1g00GbQ!s0&HBQ10f!~e%H`!wY$g00I>g00IbS1W!s8'JMS1Xg00JlS1YQ1Yg00KLS1Zg00KlS1[Q!sQ&Q1XQ!sG$Q!sB$LPS1\!tQ%M;S1]!wF$7!vp%2g00M^S1^g00NE!s@$8O2S1_!~z$NhS1`O7g00OHQ1YO1Q!t39Q!t-$Q!t%&<O2Q1^Q1_O4Q1`O7O8g00Oj!s_,Z!tE$PLf0f2Q1Pg00Q>S1ag00Q^S1bO2!z-$ag00R>f0f2O2Q1bO3dg00Rj!t1%f1O3O4i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wx$7!so$6!v$'f0!yU'f!y3$c!x--7!#6M-f5O2i287__arith!t$$8i296__sat2!s6$9i2:!s6%3!s6$:i2;4cstr!s4$;i2<3HL0!s3$<O=f1n20010!s#$12!s-%0Q1B!ur$1Q1A!#5c&Eg00SIS1d!#4z%4rootg00U!tk%!s7,VNS1e!#4u-!x]'O3S1fQ1ef6!#5`&O2f5O5f!#6i<8f7!#6i'!#9k&cQ1=f!#:`/!#7r+!s^'9f8O4Q!#9RC1O6S1gO3Q!uL1Q!tu%:!tu-9!tu%9!wm&!t]$=f3!tTA<f;!tTG4O6O!sY%!uZ%1Q12f0Q1gO3g00VkS1h!s;&1g00WES1i!sxB2!sx%!sZ+XfS1j!wm/!sU35!#:j$!#<>$kQ!t?+0Q!t:D1!t:-0Q!t5?1!t5%!tf'!v7E!u=$S1l!#5z&l!tg,2!tgE3!tg-2!tg@3!uv/g00ZG!t%A!#=W?f1f0O<!|f9i2=1p!~`$=!#>w$!xd'k!~J$=!s+$0f0f6!y[,>f=O4S1mf1O3!uv+Q1m!uwE6!uw,!sV$!ux>6!wa'h!{&3?f>O4S1n!t=E7!t=/n!t=@7O5!}';@!}'-?!}'%!t_1@f?O4S1o!t_E8O6!|P$[lf9fAf@f5f0O5i2>3Hin!wF$>f0O1!t/'o!u%@8O!#G+$]S!ss/!sl,!x]-2!s-$!s'$pB212>i2?2H!s2%?!sX%i2@2H!#FJ$@!#@^$!yE0!s/&!sF$!sX%0!sL7122!t2+!t+%i2A1H!s1$A!t7'B1v!s1$Bi2C1i!s1$Co").
Qed.
End Shape.
