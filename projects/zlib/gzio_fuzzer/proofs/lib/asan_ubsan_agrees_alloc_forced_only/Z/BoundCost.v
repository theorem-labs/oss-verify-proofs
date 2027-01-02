(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundCost.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees CompressModel DeflateOverlay RefDeflSafeZ BoundDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_BoundCost () := KReplay.lz_vm "##>{I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG!sp-!tm-2eq01!u/29Datatypes4bool00K!sFA1I!t$;0C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z9BoundCost6allpow!tg<3nat!uh4!sE21!tk{7dist_ok!t-{;!us%_spec!wa=list01I4!z7&9micromega:ZM!s1';!zL%!tj$!z~4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!|#=!v>%1!sF<6option02!tZI5!tZE3!x9<8B!v;&C!{&@CZ!sT$Checker_s!|4$!sX@=!sX0C!zv<4find!#7D?1!#7~=t!sB<3addC!w$;9andb_prop!sf=leb!#3bz9dist_cost!#9JF1!u=<3orb!u7>t!sC=6leb_!#;\-!#<;21!wx+4Bool!s'$8or!vS%!#:%8or!#<q=6ltb_lt!#54?3!sD@!#36F3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition lit_ok (c : Z) : bool := arr_get static_ltree_dl c <=? 9.
Definition len_cost (lc : Z) : Z :=
  arr_get static_ltree_dl (arr_get length_code_a lc + LITERALS + 1) + arr_get extra_lbits_a (arr_get length_code_a lc).
Definition len_ok (lc : Z) : bool := if lc =? 0 then len_cost lc =? 7 else len_cost lc <=? 3 * lc + 4.
Definition dist_cost (d : Z) : Z := arr_get static_dtree_dl (d_code (d - 1)) + arr_get extra_dbits_a (d_code (d - 1)).
Definition dist_ok (d : Z) : bool := (dist_cost d <=? 18) && ((4096 <? d) || (dist_cost d <=? 15)).

Fixpoint allpow (k : nat) (f : Z -> bool) (lo : Z) : bool :=
  match k with
  | O => f lo
  | S k' => allpow k' f lo && allpow k' f (lo + 2 ^ Z.of_nat k')
  end.

Lemma allpow_spec : forall k f lo, allpow k f lo = true -> forall x, lo <= x < lo + 2 ^ Z.of_nat k -> f x = true.
Proof.
  induction k as [|k IH]; intros f lo H x Hx.
  - cbn in H, Hx. replace x with lo by lia. exact H.
  - cbn [allpow] in H. apply andb_prop in H as [H1 H2].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx by lia.
    destruct (Z_lt_le_dec x (lo + 2 ^ Z.of_nat k)); [apply (IH f lo H1); lia | apply (IH f _ H2); lia].
Qed.

Lemma lit_cost_ok : forall c, 0 <= c < 256 -> arr_get static_ltree_dl c <= 9.
Proof.
  intros c Hc. assert (R : allpow 8 lit_ok 0 = true) by (vm_compute; reflexivity).
  pose proof (allpow_spec 8 lit_ok 0 R c ltac:(change (2 ^ Z.of_nat 8) with 256; lia)) as H. unfold lit_ok in H. apply Z.leb_le in H. exact H.
Qed.

Lemma len_cost_ok : forall lc, 0 <= lc < 256 -> (lc = 0 -> len_cost lc = 7) /\ (lc <> 0 -> len_cost lc <= 3 * lc + 4).
Proof.
  intros lc Hc. assert (R : allpow 8 len_ok 0 = true) by (vm_compute; reflexivity).
  pose proof (allpow_spec 8 len_ok 0 R lc ltac:(change (2 ^ Z.of_nat 8) with 256; lia)) as H. unfold len_ok in H.
  destruct (Z.eqb_spec lc 0); [apply Z.eqb_eq in H | apply Z.leb_le in H]; split; intros; try lia.
Qed.

Lemma dist_cost_ok : forall d, 1 <= d <= 32768 -> dist_cost d <= 18 /\ (d <= 4096 -> dist_cost d <= 15).
Proof.
  ltac2:(KReplay.run1z (kr_t_BoundCost ()) [] "##E1p%1p'2g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2Q12f0Q!s<$2HS15Q!s%N4O1O1S16O1!s$5S17!s1,8O2O2S19g002mg003GS1:g003gS1;O2S1<g004GS1=Q!s>$4ag006@S1>Q!s%Lg006_!tX7!s$,S1?g007>S1@Q13!u6%3Q1;O3S1AdQ1Ag008^Q1?Q!sG,f0f2Q!vk$:BS1Bg00:bS1CO1g00;NS1DQ!s3'nQ10f1O2S1Eg00<LS1FQ10!sB$<jS1Gg00=NS1H!s;'>9S1Ig00>XS1JQ1Jg00?8S1Kg00?XS1LQ!sQ&Q1IQ!sG$Q!sB$@<S1M!sB;`S1N!t|%AKS1OQ10!u_+2S1Pg00AnS1Qg00BUS1R!sF$4O2S1SO4g00C8S1TO7S1UQ!t29Q!t,$Q1SQ1QQ!t-&8O2S1VO4Q1TO7O7g00CXS1WQ1JO1Q!u=9Q!t/Eg00D:S1Xg00Da!s9$PQ1VO3!t6+O8g00ED!sk,KO2S1Yg00Ef!w{%<Q!yf'FXf0f2O2!xZ$dg00GD!vD%Gcf1O3O4S1Zi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!to$9Q11Q12!yP+1O2g00HAS1[f1g00H]!sA'!vS$O2O2pB1000pB1123f0f3f2O2i247__arith!t9$4O6!u?%Q1@f2O1!u;$g00I:g00I]S1\g00J:S1]f3O1!t1$5g00K\S1^Q!}S'S1_O2S1`g00LAS1ag00L^S1b!sU$7O1S1cf3O2Q1\Q!sn-^!s%'4!|Q,d!~&%ef0O3!ug$!ti%`!te$!s4'e!s4$O2!sG-!t#$!ur$_!wO&!s@'aQ1bQ1cf4!tN+!sM$!t7$!sO&!vv%]f5!sf+2f5Q1c!s0$Q1]f6!sX&!vo%O2f0!tF06!tF?7!tF+7!tF30!s%$!u:,f!#62%!sC$2f2f1!tA'S1fQ12!sF'!sU'!sG$!#3h%g!sO%Q1gQ12!xY%!s8%g00M;!s`%f1n20010!s#$12!s-%0i251m!z#$5i261n!s1$6S1h!to'f!yX$5!s+$6S1if0Q1]f9!uk$f2!tz$!s7,!zT$M[!s:&:!vp-:!vp$S1j!sB&;!vs0f0Q1jg00N6!vV&;O2S1k!vY&!sR'S1lf3!z^$NRS1m!v%'k!w@0l!y5+!sG+!sx$<!wh2!t$$<!t$&!w<'Q1]f=!s:&!xU,!sf$=!x#;b!x#0[!x#1nQ1[!x#1b!x#0o!x#'oQ1[!x#2Nl!x#?!wz%!wu%!tb'n!wr/f0Q1cf?f1!te$!s2$O2p-!sP%BQ1CO1Q!#9Y+OL!s>$Ef!s3$jQ10O1O4Q!#9^%Q1G!#6P8!#6g?!#8R$5!#8r'p!#8$,!x{$q!#6p%Q!#7y'!t5WqQ1XQ1p!sr2g00PH!s]7f3O6O8O8Q1YQ1Z!#79$!#7,$!#6|$!#6t$i274__p!#7&$7!vU'!y'$!~x$!vo$1O2f3!#6f'!#6l'!s+$7f0!yg&A!yg'Af6f1O4!#6x$i282H2!s2$8i291H!s1$9!t>$8f!u&$!zg-=!zg1hQ!}?'?!s?$!xS%2!s7,O2f!uK%8!s}3!yb-211000!s'$!tV':2H!~a%:O4i2;2H!v3%;!sl/!s+$!#3[%!zX0!s/&!sR'2129i2<1R!s1$<i2=2Hd!sc$=i2>1!s1%>o").
Qed.

Lemma scost_sym : forall s j, sym_okb s j -> near3 s j ->
  scost s j <= 3 * symlen s j + (if sym_isdist s j then 13 else 6).
Proof.
  intros s j [Hlc Hd] HN. unfold scost, dcost, symlen, sym_xl, sym_xd, sym_lcode, sym_dcode.
  unfold near3 in HN. unfold sym_isdist in *.
  destruct (Z.eqb_spec (sym_dist s (3 * j)) 0) as [E|E]; cbn [negb].
  - pose proof (lit_cost_ok (sym_lc s (3 * j)) Hlc). lia.
  - pose proof (len_cost_ok (sym_lc s (3 * j)) Hlc) as [L0 L1]. pose proof (dist_cost_ok (sym_dist s (3 * j)) ltac:(lia)) as [D1 D2].
    unfold len_cost, dist_cost in *.
    destruct (Z.eq_dec (sym_lc s (3 * j)) 0) as [Z0|Z0].
    + specialize (L0 Z0). specialize (D2 (HN eq_refl Z0)). lia.
    + specialize (L1 Z0). lia.
Qed.

Definition nmatch (s : deflate_state) : Z := zsum (fun j => zind (sym_isdist s j)) 0 (Z.to_nat (nsym s)).

Lemma symlen_lb : forall s j, sym_okb s j -> 1 + 2 * zind (sym_isdist s j) <= symlen s j.
Proof. intros s j [Hlc _]. unfold symlen. destruct (sym_isdist s j); cbn [zind]; lia. Qed.

Lemma scost_sum_cov : forall s, 0 <= nsym s ->
  (forall j, 0 <= j < nsym s -> sym_okb s j) -> (forall j, 0 <= j < nsym s -> near3 s j) ->
  zsum (scost s) 0 (Z.to_nat (nsym s)) <= 3 * cov s + 6 * nsym s + 7 * nmatch s
  /\ nsym s + 2 * nmatch s <= cov s /\ 0 <= nmatch s <= nsym s.
Proof.
  intros s N0 OK NR. unfold cov, nmatch.
  assert (G : forall n, (n <= Z.to_nat (nsym s))%nat ->
     zsum (scost s) 0 n <= 3 * zsum (symlen s) 0 n + 6 * Z.of_nat n + 7 * zsum (fun j => zind (sym_isdist s j)) 0 n
     /\ Z.of_nat n + 2 * zsum (fun j => zind (sym_isdist s j)) 0 n <= zsum (symlen s) 0 n
     /\ 0 <= zsum (fun j => zind (sym_isdist s j)) 0 n <= Z.of_nat n).
  { induction n as [|n IH]; intros Hn; [cbn; lia|].
    rewrite !zsum_snoc, Z.add_0_l. destruct (IH ltac:(lia)) as (I1 & I2 & I3).
    pose proof (scost_sym s (Z.of_nat n) (OK (Z.of_nat n) ltac:(lia)) (NR (Z.of_nat n) ltac:(lia))) as C.
    pose proof (symlen_lb s (Z.of_nat n) (OK (Z.of_nat n) ltac:(lia))) as LB.
    destruct (sym_isdist s (Z.of_nat n)); cbn [zind] in *; lia. }
  specialize (G (Z.to_nat (nsym s)) ltac:(lia)). rewrite Z2Nat.id in G by lia. exact G.
Qed.
