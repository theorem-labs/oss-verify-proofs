(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItCovStep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.zspec.zmodel Require Import Prog ZIface InflateState Inftrees ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.zspec.zmodel Require Import ItableModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.zspec.zmodel Require Import ItCovBits ItCovPre ItCovMath.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItCovStep () := KReplay.lz_vm "##O#C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit5zspec6zmodel8ItCovPre8max_specI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01!u#v3max!tC@2!sD=8positive01!sKG3!v282or00!s@9eq!s@/!tj60C!w+8not!vHwcnt!x%>tC;!tAk9!tA$Step8Concrete2Lf!zlxin!zl$!yoxin!v1~te5N_pos!u0v=W_index_blockK!zY;!}Dw1N!t=29Datatypes4list01I4!z@&9micromega:ZM!s1';!zU%!t[$!|d4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!utF5!t~I5!wn<8B!sq&C!z_@CZ!sT$Checker_sou!xK?bool00K!sFA1!t@A=!t@0C!{;<4f!y~5!~K'x00!~Kv4coff!#9H;3add!#:}78eq_ind_r!tav9cnt_range!t'v:coff!t+%!#>mF!zuG3!zuI!y9,!w+&:!s,%_dec;Z_lt_le_d!#C;36Specif7sum!zH%!wV89False_ind!#6N?3!sD@1!#8FA!v'7!#8F:2!v3D5Psatz06!sOK!#42<3nat!sEC1!u2N!#6YE!#Du85!wL$!}^x9!zv$mono!xn86!}F%!tG|step!{qF6!sJF7!x_K4!wM>3Pol!#Ig>1Z03!#D#~e8Lf!#By$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Definition fill_hits (base incr q x : Z) : bool :=
  (base <=? x) && (x <? base + q * incr) && ((x - base) mod incr =? 0).

Definition fill_body (here incr huff drop next : Z) (ft : Z * arr) : bool * (Z * arr) :=
  let '(fill, tbl) := ft in
  let fill := wrap32 (fill - incr) in
  let tbl := arr_set tbl (next + (Z.shiftr huff drop + fill)) here in
  if negb (fill =? 0) then (true, (fill, tbl)) else (false, (fill, tbl)).

Lemma it_fill_eq : forall here incr huff drop next fill tbl,
  it_fill here incr huff drop next fill tbl = snd (loopZ fill (fill_body here incr huff drop next) (fill, tbl)).
Proof. reflexivity. Qed.

Lemma fill_body_eq : forall here incr huff drop next f (t : arr),
  fill_body here incr huff drop next (f, t) =
  (negb (wrap32 (f - incr) =? 0), (wrap32 (f - incr), arr_set t (next + (Z.shiftr huff drop + wrap32 (f - incr))) here)).
Proof. intros. unfold fill_body. destruct (negb (wrap32 (f - incr) =? 0)); reflexivity. Qed.


Lemma it_fill_loop : forall here incr huff drop next (tbl : arr) (r : nat) (n : Z) (t : arr),
  0 < incr -> (1 <= r)%nat -> Z.of_nat r * incr < 2 ^ 32 -> Z.of_nat r <= n ->
  arr_len t = arr_len tbl ->
  let h := Z.shiftr huff drop in
  let res := snd (loopZ n (fill_body here incr huff drop next) (Z.of_nat r * incr, t)) in
  arr_len res = arr_len tbl /\
  forall x, arr_get res x =
    if fill_hits (next + h) incr (Z.of_nat r) x && arr_inb tbl x then here else arr_get t x.
Proof.
  intros here incr huff drop next tbl r. induction r as [|r IH]; intros n t Hincr Hr1 Hr Hn Hlen; [lia|]; cbv zeta.
  rewrite loopZ_step by lia. rewrite fill_body_eq.
  assert (W : wrap32 (Z.of_nat (S r) * incr - incr) = Z.of_nat r * incr).
  { replace (Z.of_nat (S r) * incr - incr) with (Z.of_nat r * incr) by lia. apply wrap32_id. nia. }
  rewrite !W.
  destruct (Nat.eq_dec r 0) as [->|Hr0].
  -
    replace (Z.of_nat 0 * incr) with 0 by lia. cbn [Z.eqb negb snd]. split; [rewrite arr_len_set; exact Hlen|].
    intros x. rewrite arr_get_set. unfold arr_inb. rewrite Hlen.
    unfold fill_hits. change (Z.of_nat 1 * incr) with (1 * incr)%Z.
    destruct (Z.eqb_spec (next + (Z.shiftr huff drop + 0)) x) as [E|E].
    + subst x. replace (next + (Z.shiftr huff drop + 0) - (next + Z.shiftr huff drop)) with 0 by lia.
      rewrite Z.mod_0_l by lia. cbn [Z.eqb].
      replace (next + Z.shiftr huff drop <=? next + (Z.shiftr huff drop + 0)) with true by (symmetry; apply Z.leb_le; lia).
      replace (next + (Z.shiftr huff drop + 0) <? next + Z.shiftr huff drop + 1 * incr) with true by (symmetry; apply Z.ltb_lt; lia).
      cbn [andb]. reflexivity.
    + cbn [andb].
      destruct (Z.leb_spec (next + Z.shiftr huff drop) x); cbn [andb]; [|reflexivity].
      destruct (Z.ltb_spec x (next + Z.shiftr huff drop + 1 * incr)); cbn [andb]; [|reflexivity].
      destruct (Z.eqb_spec ((x - (next + Z.shiftr huff drop)) mod incr) 0); cbn [andb]; [|reflexivity].
      exfalso. apply E. pose proof (Z.div_mod (x - (next + Z.shiftr huff drop)) incr ltac:(lia)) as DM.
      assert ((x - (next + Z.shiftr huff drop)) / incr = 0) by (apply Z.div_small; lia). lia.
  -
    assert (NZ : negb (Z.of_nat r * incr =? 0) = true).
    { apply negb_true_iff. apply Z.eqb_neq. nia. }
    rewrite NZ.
    destruct (IH (n - 1) (arr_set t (next + (Z.shiftr huff drop + Z.of_nat r * incr)) here) Hincr ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(rewrite arr_len_set; exact Hlen)) as [A Bx].
    split; [exact A|]. intros x. rewrite Bx. rewrite arr_get_set. unfold arr_inb. rewrite Hlen.
    unfold fill_hits.
    destruct (Z.eqb_spec (next + (Z.shiftr huff drop + Z.of_nat r * incr)) x) as [E|E].
    + subst x.
      replace (next + (Z.shiftr huff drop + Z.of_nat r * incr) - (next + Z.shiftr huff drop)) with (Z.of_nat r * incr) by lia.
      rewrite Z.mod_mul by lia. cbn [Z.eqb].
      replace (next + Z.shiftr huff drop <=? next + (Z.shiftr huff drop + Z.of_nat r * incr)) with true by (symmetry; apply Z.leb_le; lia).
      replace (next + (Z.shiftr huff drop + Z.of_nat r * incr) <? next + Z.shiftr huff drop + Z.of_nat r * incr) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (next + (Z.shiftr huff drop + Z.of_nat r * incr) <? next + Z.shiftr huff drop + Z.of_nat (S r) * incr) with true by (symmetry; apply Z.ltb_lt; lia).
      cbn [andb]. destruct ((0 <=? _) && _); reflexivity.
    + destruct (Z.leb_spec (next + Z.shiftr huff drop) x); cbn [andb]; [|reflexivity].
      destruct (Z.ltb_spec x (next + Z.shiftr huff drop + Z.of_nat r * incr)); cbn [andb].
      * replace (x <? next + Z.shiftr huff drop + Z.of_nat (S r) * incr) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. reflexivity.
      * destruct (Z.ltb_spec x (next + Z.shiftr huff drop + Z.of_nat (S r) * incr)); cbn [andb]; [|reflexivity].
        destruct (Z.eqb_spec ((x - (next + Z.shiftr huff drop)) mod incr) 0); cbn [andb]; [|reflexivity].
        exfalso. apply E. pose proof (Z.div_mod (x - (next + Z.shiftr huff drop)) incr ltac:(lia)) as DM.
        assert ((x - (next + Z.shiftr huff drop)) / incr = Z.of_nat r); [|nia].
        symmetry. apply Z.div_unique with (r := x - (next + Z.shiftr huff drop) - Z.of_nat r * incr); [left|]; nia.
Qed.

Lemma it_fill_spec : forall here i f huff drop next tbl,
  0 <= i <= f -> f <= 31 ->
  let h := Z.shiftr huff drop in
  let res := it_fill here (2 ^ i) huff drop next (2 ^ f) tbl in
  arr_len res = arr_len tbl /\
  forall x, arr_get res x =
    if fill_hits (next + h) (2 ^ i) (2 ^ (f - i)) x && arr_inb tbl x then here else arr_get tbl x.
Proof.
  intros here i f huff drop next tbl Hif Hf. cbv zeta. rewrite it_fill_eq.
  pose proof (pow2_pos i ltac:(lia)) as Pi. pose proof (pow2_pos (f - i) ltac:(lia)) as Pfi.
  assert (E : 2 ^ f = Z.of_nat (Z.to_nat (2 ^ (f - i))) * 2 ^ i).
  { rewrite Z2Nat.id by lia. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (B32 : 2 ^ f < 2 ^ 32) by (apply Z.pow_lt_mono_r; lia).
  rewrite E.
  destruct (it_fill_loop here (2 ^ i) huff drop next tbl (Z.to_nat (2 ^ (f - i))) (Z.of_nat (Z.to_nat (2 ^ (f - i))) * 2 ^ i) tbl
              Pi ltac:(lia) ltac:(rewrite <- E; exact B32) ltac:(nia) eq_refl) as [A Bx].
  split; [exact A|]. intros x. rewrite Bx. rewrite Z2Nat.id by lia. reflexivity.
Qed.


Section Concrete.
  Variables (lens : arr) (lens_ofs codes : Z).
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall s, 0 <= s < codes -> 0 <= arr_get lens (lens_ofs + s) <= 15.

  Let Nn := N lens lens_ofs codes.
  Let Wl := W lens lens_ofs codes.
  Let mx := max lens lens_ofs codes.
  Let mn := min lens lens_ofs codes.
  Let cntf := cnt lens lens_ofs codes.
  Let cof := coff lens lens_ofs codes.

  Definition Lf (i : Z) : Z := L lens lens_ofs (znth 0 Wl i).

  Lemma Lf_range : forall i, 0 <= i < Nn -> 1 <= Lf i <= 15.
  Proof. intros i Hi. unfold Lf. apply (W_spec lens lens_ofs codes Hcodes i Hi). Qed.
  Lemma Lf_sorted : forall i j, 0 <= i <= j -> j < Nn -> Lf i <= Lf j.
  Proof. intros i j Hij Hj. unfold Lf. apply (W_sorted lens lens_ofs codes Hcodes); lia. Qed.
  Lemma W_range : forall i, 0 <= i < Nn -> 0 <= znth 0 Wl i < codes.
  Proof. intros i Hi. apply (W_spec lens lens_ofs codes Hcodes i Hi). Qed.
  Lemma Lf_block : forall l i, 1 <= l <= 15 -> cof l <= i < cof l + cntf l -> Lf i = l.
  Proof. intros l i Hl Hi. unfold Lf. apply (W_block_spec lens lens_ofs codes Hcodes l i Hl Hi). Qed.

  Lemma sum_by_blocks : forall g : Z -> Z,
    sumZ (fun i => g (Lf i)) 0 Nn = sumZ (fun l => cntf l * g l) 1 16.
  Proof.
    intros g.
    assert (G : forall n, (n <= 15)%nat ->
      sumZ (fun i => g (Lf i)) 0 (cof (Z.of_nat n + 1)) = sumZ (fun l => cntf l * g l) 1 (Z.of_nat n + 1)).
    { induction n as [|n IH]; intros Hn.
      - change (Z.of_nat 0 + 1) with 1. unfold cof. rewrite coff_1. rewrite !sumZ_nil by lia. reflexivity.
      - replace (Z.of_nat (S n) + 1) with (Z.of_nat n + 1 + 1) by lia.
        unfold cof in *. rewrite coff_step by lia.
        pose proof (coff_range lens lens_ofs codes Hcodes (Z.of_nat n + 1) ltac:(lia)) as CR.
        pose proof (cnt_range lens lens_ofs codes Hcodes (Z.of_nat n + 1)) as NR.
        rewrite (sumZ_split _ 0 (coff lens lens_ofs codes (Z.of_nat n + 1)) (coff lens lens_ofs codes (Z.of_nat n + 1) + cnt lens lens_ofs codes (Z.of_nat n + 1))) by lia.
        rewrite IH by lia. rewrite (sumZ_snoc _ 1 (Z.of_nat n + 1)) by lia.
        rewrite (sumZ_ext (fun i : Z => g (Lf i)) (fun _ => g (Z.of_nat n + 1)) (coff lens lens_ofs codes (Z.of_nat n + 1))).
        2: { intros j Hj. f_equal. apply Lf_block; [lia|]. unfold cof, cntf. lia. }
        assert (CST : forall c lo hi, lo <= hi -> sumZ (fun _ => c) lo hi = (hi - lo) * c).
        { intros c lo hi Hlh. unfold sumZ. remember (Z.to_nat (hi - lo)) as k eqn:Hk. assert (hi - lo = Z.of_nat k) as -> by lia.
          clear. induction k; cbn [sumN]; lia. }
        rewrite CST by lia. unfold cntf. lia. }
    pose proof (G 15%nat ltac:(lia)) as E. change (Z.of_nat 15 + 1) with 16 in E.
    unfold cof in E. rewrite coff_16 in E. exact E.
  Qed.

  Lemma remf_cnt : forall l, 1 <= l <= 15 -> remf Nn Lf 0 l = cntf l.
  Proof.
    intros l Hl. unfold remf.
    rewrite (sum_by_blocks (fun v => if v =? l then 1 else 0)).
    rewrite (sumZ_one _ 1 l 16) by (try lia; intros i Hi Hne; replace (i =? l) with false by (symmetry; apply Z.eqb_neq; lia); lia).
    rewrite Z.eqb_refl. lia.
  Qed.

  Lemma SK_kraft : SK Lf Nn = kraft lens lens_ofs codes 15.
  Proof.
    unfold SK, T, kraft. change (15 + 1) with 16.
    apply (sum_by_blocks (fun v => 2 ^ (15 - v))).
  Qed.

  Hypothesis Hmax : 1 <= mx.

  Lemma N_pos : 1 <= Nn.
  Proof.
    destruct (max_spec lens lens_ofs codes Hcodes Hlens) as (A & B & C).
    destruct B as [B|B]; [unfold mx in Hmax; lia|].
    pose proof (coff_range lens lens_ofs codes Hcodes (mx + 1) ltac:(unfold mx in *; lia)) as CR.
    rewrite coff_step in CR by (unfold mx in *; lia).
    pose proof (coff_range lens lens_ofs codes Hcodes mx ltac:(unfold mx in *; lia)).
    pose proof (cnt_range lens lens_ofs codes Hcodes mx). unfold mx, Nn in *. lia.
  Qed.

  Lemma Lf_first : Lf 0 = mn.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ItCovStep ()) [] "#$SXp%1p%2p%3p'2g0000p,4lensp,8lens_ofsp,5codesp,6H!s/&5HlensO5g001LS10Q10g001gS11g002CS12g002a!ss=O3S13O2Q11Q13g0048S14g004VS15Q!s%$g005;S16O1!s$%S17O2O2S18!t=%5`S19g006:S1:g006TS1;Q13Q12O3S1<g0072S1=Q1:Q1;g007KS1>!ta=Q13O4S1?!sf&@O1S1AO2S1BQ1;!tA%8bS1CQ13f0!u1$f0Q17O2S1DO2!t4%Q!t/?f1O4S1E!t-&FpB1000i201jpB1120S1GO2S1HO2Q10Q18Q1H!u2+9>S1IQ12O1p,2mnO3S1Jf!sK+0Q1BQ1GQ!s:%BQ1Gg00:^!x:Np,4HmaxO6!ss$0!w^$4Q16O1g00<:!x7AK!x7&KQ13O2S1LO2S1M!sm$9!v6'!sB$3S1NQ!wX'!vJ@Q1KO4S1O!vK&PO1S1QO2S1R!wS%!to-f0O2S1SQ1Cf0Q1KO2O2Q!v|'!vw'TO2S1U!vw&MQ1U!vI&!s1%0Q1RQ1T!s:&RQ1Tg00=Q!t2-p,2NnO2g00?4!u'?2g00@US1V!uj%!y,'!wz$Q1KO3S1WeS1XQ1WQ!sK&3!sK/x!vD&YeS1ZQ1Y!sK%g00@o!wIA[!sl-NnQ1[O3S1\eS1]Q1\p,3cof!yO%1!sJ$4cntff0!s4$!t/%BDS1^g00BdS1_!xd$CPS1`Q!s3&D0S1aQ1;f1O2S1bg00DNS1cQ1;!sE%lS1dg00EPS1e!s;'F;S1fg00FZS1gQ1gg00G:S1hg00GZS1iQ!sQ&Q1fQ!sG$Q!sB$H>S1j!tc%HiS1k!tq$!wM%O2S1lg00ILS1mg00J3S1n!sF$6O2S1oO4g00JVS1pO7S1qg00K6S1rQ1g!t_$KXS1s!tD7Q!t[9Q!tV$Q!tQ&2O2S1tQ1mQ1tO4Q1pO7!s^Btg00L<S1uQ1o!sX&O7O8g00Lc!s^,hO2S1vg00MEf0f2Q1Vg00N7S1wg00NWS1x!xJ&wg00O7f0f!{H$xO3dg00Oc!tk%f1O3O4S1yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$S!|n'2!uk$Q1C!t-%2O2!|d-4f0Q1[f6O2i257__arith!sz$5i26!yw$!s4$6i27!z=$B2127i286heq_Nn!s6$8i29!s6$mx!s6$9i2:!s6%!sF%:O5g00PBS1z!zh%!#4M&SQ1DO2S1{!tz%g00P\S1|!#6{=0O4S1}!uH-g00R4S1~Q1}!#7]@0O4S20O2!s$%S21i2;1l!vO$;S2!sv$!tl$22!#3H%;Q21!#6F3!|H$23Q11f1Q!#:i$!sG'|!#9&A24!u,-Q1~Q24Q1E!t]%!tA&!t803O2S25Q11f3!#:?$26!t;I4O4S27!t;37!v=A4O4!tY%g00RQQ1;f5!wo$:Q1;f0!#:M%i2<1z!vQ$<g00RoS28!#:<Ef5O5!zK-!tT?5O4S29!#:#$29!#5q'!te%TLS2:!t>G6Q!#7B%!#6{$!#6;+f9!#68/:!#68&Q1^Q1_O1Q!#6%%Q1bQ!#5m%Q1d!~{9!#419q!#3TAoQ1m!#4:&!xC$;!#3Z'Q!#5:%!t&h4g00UjS2<Q!s%+!#Bc$S2=O1S2>!s2%?O2!tN+S2@O8Q1vQ1y!#3}$!#3q$!#3h$!#3`,!}d$!{j'!sh$!#3X1f<f8O!s^%5!#3D$!#3=$!#33$!#3%$!~w&6!y/-!{:?6O4S2A!y/&AQ1[!|D%!xU::!xU0!vL$;p-0p-0!x[q!#9-@!wT$!#9%&S2Bg00VOS2C!s[7f3O6S2D!xs/!tYno!#;60!tQ:4O6S2E!tQ/!s{Ag00W3S2F!t$,S2GO8!yZCi2=4__p!#:J$=i2>4__p2!s4$>!wk-!y,&f0O2f1!#5O&f1Q12O2f!#BM'f2Q12O3!z>+!zD+!s+$=!s+$>f0!#5^+!y|@=O4S2H!#4Q@=!#6#$!zG$H!zG$Q2Hf6f8O5!{XG!#G\&!tU?7O4!uL$g00WZS2If8Q1KO2g00XAS2JQ1C!s8&!#H~$f8!t_$!s?%9!s?/9!vE+:!#7h%!v%$f:!sv+aS2K!sI&;!sI'@f;!|h<>!|h0?!|h'!#6E8g00Y@S2L!sA$a!wt$O2f!s=$^S2M!yp$O4S2N!}6D!{DCuQ!#Dp$!#5<&2S2O!zR+P!|b[qQ2EO7S2Q!#7@E2PO7!{bG?4__x!{T%?!{h%!v]-Cf0!#?G$R!#6a$!#>B$S!#>W12O2S2TQ1Cf!{o$!#6|,!{d1?!{j%f!|G$AQ17O2Q1KfAf6f=!zkIO!#RoG;!zm&!yK<?!yK0@O!#75+!ur-!s%&g00Z<S2UQ1_g00Z\S2Vg00[HS2W!sD%\1S2X!s1&ZS2YQ!s%'g00]9S2Z!#:w$[O1S2\O1S2]O2S2^Q!sf$Q!sa$Q2\O2S2_!s4'[O2O3!|}$]XS2`O2!{/'O3!#8s'!{+%!s+&!zy%f!s<'!{B%5O2S2af5!sE'O4O4f5!s_0!sO%4O2S2bf3!sO,f2!s[/!{t`2OQ2F!{t&15!{t+c!#LZ'!{qB!|x@!|r+5!#?6-d!t1%eQ!#8Y-!t7f15Q2=!t&%f!t&0S2g!~1Z!#;@97O6!#=cDug00^DS2h!u{$fQ2eO3!#CB5!#=MmlQ1m!w;'d!#C/'!u;;8O6S2i!w@c!tB$!#6;,j!su+!tE:9O6S2kO8!s$,!#5Y@!#5Q$i2@4__x!s:%@i2A4__x!sB%Ai2B4__x5!s4$B!#5{%B012>i2C4__p!s\%C!#3I:!#K{&f!}v$:!#L:%2O3S2lQ2lQ10f8!#>O'f6f7!#NB&!#6d/6O2f:!#<8%!s9&5O2f=!#6k1!s+;!#7'0@!s+$A!s+$B!#@%-!s+$Cf0g00^gS2mQ1L!#OFCBO4S2n!#OF%>!sOAQ2n!#`D$p,2mxf4f6f:f=fL!#a`&>!#8UFi2D2H!x9%DO2i2E2l0!wI$E!#\k$1Q1K!vJ$2IQ1Kf;!#?s&!s3'11f;!#`b&!s?+<!s?%<!#_G,f=!#@4-Q1Kf=O2Q!#@/'>!#dc&2og00_D!#OqEQ1~!uu$!#\g'2pf>!#:F;AO!#:F-BO!#@k?Q!#@ED!#?`D!#?AE!}dFh!s2$oQ1lO3S2qO!#]mF2q!~G0!#@KF!#@C82RQ!#@02Q1~f2!w;/r!#GV%r!#@>JLfDQ1Kf6fN!#@7I7!|DCQ2pO4S2s!|iA>O4O2g00`aS2t!uT$s!u]$1f0!s_A@O4O!#C\$<f0!#K-B!#j5$2uQ1OO2S2vg00a=!sU@!zq<B!zq0C!zq0!#Wzm!#QP0q!y@H=!#O0,Sf1O2Q23!#N`4!x\$Q1KfOO3!xXH5O6!yb$v!wWA?O4O2Q!#[vG!v~?C!v~0DO!~q2;Q2UQ1_Q2V!#E6&!#E?'!#E4'ZO2S2wO3O3Q!#E2F!#DW,3O2!#DH-!#D`/1!s2,!#MTl>O2S2x!#CHJ!#BAO5!#BAB2xQ1mQ!#^M7!#_hv!ug%=O2S2y!tA52@!#@YL!#@Q$!#5m21!#O5%!#??$f4Q!#f<&2TQ11!#Nx&!s7$!#fb%!#_01!#?3B!#O>$!#@&'FO2fFQ13Q1Kf8fBfPO7!|]H!#_g,2u!#7M%uQ1[O2S2zO2Q!#f`GQ1K!#fa/O!#An%O!sP'O2S2{O!#`?<E!|u0FO!#P0>Q!}+6!|x%!#Oo$]O1S2|O1O2!sD1|!s7,^Q!}G%!}I&S2}!sx'}!}U,!}W@!#Oi&3!}a&6O2O4f6Q2b!}R%!sQ/af6!#OQxcQ2FQ!z}+!}f[BQ!#JTG!#d1\!#PD&!#PG$!#PD&~O1O2S30!#LD'k!#L%a!#A=$30Q1oO3Q1mQ2f!v8J!#P]Cg00bZ!uvV!up%~O2S31!wr0g00c>S32!t]9GO6!#P`~31!#PXA:!tNH!#EoE!#Vt3!#gF$!#P;R!#6`,A!s+$Bi2F4__x6!s4$F!#6z%B012>!s+$!#P%=!#P+&1f2O3!#h4+1O2f7!#Oj+!s3$!#dm$1Q1~f8f3!sG'!sd$8!#P^$33!$/B'f8f7O3Q2lQ2m!#7^$O!#P`29O2f>O!#P`/8O2Q33!#PaI!#PmNF!#8r$!s+$!#Ps'Q1LQ2zQ2{Q2u!#At@HO4!#PE,Q1Of4f6f7f8f@fNfR!#PL&A!#9YFi2G2H!xD%G!s+$Di2H1M!s1$H!s+%Q1P!vg$NQ1QQ2mfE!s1$9Q1<Q1AQ2mfP!s1$!#939!#8}%!#93%GO!#G&=!#B<%b!#Auk!#_U%!#^4J!#YE-D!{eJ!#?;'!#W|$!z8&4Q23f!#o^;f0Q2mQ13f6!wq'4!wqII1!#Yg$I!#U0$AQ!#Lu$1K!tP+Q2!tQ%!sM$<f4Q13f2O6Q1@!wg<G!wg0H!wg/!#=_0g00cb!s-%dK!s-&l!#PT%!#={,ZO1O2O3Q2w!#Gz3S35!#=L2!#f''1bO4S36!#<be!#bh+3!xaD!#83937O6!xz]34!#4u&!#k@$!#3z&!y$=S38!y'&?f6f7!x~IQ2mei2J2Z0!s6$J!y1,n20010!s#$211000!s'$i2K2B'!sL$K!yW%Q!y'<D!y'0E!y'/!x2436!}gl!#<w$!x/-9!x/[9!x/XQ!wN+Of8f6!wNI!vp,!w>9!wd%O2i2L2l!#|G$L!#`%%f=!#_G%!#^2M!s%'!#^/S!#N7E!#\`'!#Cr`O!$&;/!sr,!tOB2F!#^1,!#?dI!v+'1!#wC$!#N|$1!#>I'2f3!$#f;?f0Q1KfDf6f9!}$Koe!x-,i2M1s!xa$12M!xa%12;!s'$!sU$M!sQ$E!y/+!sL:i2N3Hc!y<%Ni2O2H!s2%Oi2P1!#<q$PQ!$Jw%g00eJf5Q12f1f0O4O6i2Q2Hb!t8$Qi2R2H!$;;$R!sF$2!zO-12!s/&!sF$P!s+$;!sL%i2S1x!sQ112S000i2T1e!tP$Ti2U2NP!s2$Ui2V2C!#3O$V!{c&!t<Bi2W2A!sX%W!sR=i2X1a!t1$Xi2Y1C!sV$Y!s+$I!t0EZ1!#EU$Z!sQ+1!sQ5212Xo").
Qed.

  Lemma Lf_last : Lf (Nn - 1) = mx.
  Proof.
    destruct (max_spec lens lens_ofs codes Hcodes Hlens) as (A & B & C).
    pose proof N_pos as NP.
    destruct (W_index_block lens lens_ofs codes (Nn - 1) ltac:(unfold Nn in *; lia)) as (l & Hl & Hb).
    rewrite (Lf_block l (Nn - 1) Hl Hb).
    pose proof (cnt_range lens lens_ofs codes Hcodes l).
    pose proof (coff_range lens lens_ofs codes Hcodes (l + 1) ltac:(lia)) as CR1. rewrite coff_step in CR1 by lia.
    destruct (Z_lt_le_dec (max lens lens_ofs codes) l). { exfalso. pose proof (C l ltac:(lia)). lia. }
    destruct (Z_lt_le_dec l (max lens lens_ofs codes)); [|unfold mx; lia]. exfalso.
    destruct B as [B|B]; [unfold mx in Hmax; lia|]. apply B.
    pose proof (coff_mono lens lens_ofs codes Hcodes (l + 1) (max lens lens_ofs codes) ltac:(lia)) as M.
    rewrite coff_step in M by lia.
    pose proof (coff_range lens lens_ofs codes Hcodes (max lens lens_ofs codes + 1) ltac:(lia)) as CR2. rewrite coff_step in CR2 by lia.
    pose proof (cnt_range lens lens_ofs codes Hcodes (max lens lens_ofs codes)). unfold Nn in *. lia.
  Qed.
End Concrete.
