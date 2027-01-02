(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/FmtFpTail.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 6 of its 754 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/Spec/FmtFpTail.v of this fuzz target, with its module paths changed; 8 of its 754 lines of code are new or changed and 8 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_FmtFpTail () := KReplay.lz_vm "#$%_I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP4Spec9FmtFpTail2TSC!tQ15Logic3notI!s?72eq!td{6Prelim4znthK!vT?1C56Stdlib6ZArith6BinInt1Z2lt!sB<3pow!s}@2!sD=8positive!sKI3!sKG!u<?e!wB83and!wC{8!y%$Run2W9!xM~im7zlength!u=~pRun;zeros_below!{/9or!}54!{I'x00!y]=sub!sC=add!sC=mul!~N<6option!~p?prod!~p~!~p&3g_R!t2y5!t2$5CHR_g!u<~!u<'jK!w2C1K!w2A1!#5q76eq_sym!wn=bool!yW?eqbK!scA2!sc<7eqb_neq!sG<>pow_pos_nonneg!{G84True!tp>:pow!sf&!tw=list01I4!sj&9micromega:ZM!s1';!t#%!xN$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!xJ=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!}TD2!slF7!uJI1!x^<8B!sq&!sH6!{/-CZ!sT$Checker_soundK!#928q!#3]>!~<$1!t:A=!t:0!sR6!{}&4f!zh5!tS%5False00!#4m;indC!tr<negb!sD=and!#;E<8ltb_spec!|O<8BoolSpec!#5w>ltb!#9x~;fmt_fp_powi!t6~p8TEN_FUEL!u`=rem!tP~p<LDBL_MAX_EXP!xB<3or!xA=6modulo!sF<4quot!u:~p:PREFIX_ST!#?}~p9CHR_minus!#@%ySoftFloat8f128_mul!vr=lan!#Du=div!tr~!tr-add!t7~!t7-!uH~!uH';!t7$of_i32!y^~p>K_!}'$EPSILON!#Q#?3!uk~!uk$9!uk'd!#IH~5D_0_5!t0~p5D_1_0!t0~!t0%5!wV~!wV$7!wV$le!#8B~<!#:|%carry!#:}~8BIG!#:}$!t3x!#[T'upd!t0~im3u!~p~tFp:!wW'nt!#MdA!#Fp6!#Md:2!#FxC5Psatz06!sOK!#IL<3nat!sEC1!t5K5!sOK7!v+N!tLL4!#LL=3Pol!sp8!#Q>+3!sD@!#NCE4!sIE5!#LBH5!spE3!#MXE6!#JC78!#JC$_r!#W/<div_mo!#@5<=mod_pos_boun!sMBneg!sM25!t{$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#N^73a!#TN9!yp;!#=:z!#]@';pow10_le_NB!t:y!#fY+NB!wN=pow_le_mono_r!yrE7!#@h=N02!yl<transC5!sb+!sZ&6IntDef!#kl$!sE?sub!t&87f_equal!sb?mul!x<~!x<%NB_multiple!#Mj?_le!#V?9x!#Y6G:!sJ<!#\r$!#Y4F1!z-~pRun7W9_!#=U~relim<!#mf%!t8~!t8&=zn!t5&_neq!x+9or!#r6=Bdiv_lt_upper!#5nADmul!}F+!#eb$_!z|~!z|%:carry_spec!wz~im<!vh,!#iA=6eq_d!#\:36Specif7sum!#k/%!v3~Tail8cnt!v1$!x`<!#Dmy7NumBase6u32_id!~/F2!v&~!v&$9powi!y6%!w|;>rem_mod!zs&!sN<?quot_div!sO&".
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp NumBase FmtFpProps FmtFpRun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Opaque zrepeat.
Local Opaque f128_mul f128_add f128_sub f128_div f128_of_d f128_to_d f128_le f128_ge f128_of_u32 f128_of_i32.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.
Local Ltac dnia := Z.div_mod_to_equations; nia.




Definition isdig (c : Z) : Prop := 48 <= c <= 57.

Definition gch (c : Z) : Prop := (48 <= c <= 57) \/ c = 43 \/ c = 45 \/ c = 46 \/ c = 69 \/ c = 101.
Lemma gch_dig : forall c, isdig c -> gch c. Proof. intros c H. left. exact H. Qed.

Lemma zsub_length : forall l i n, 0 <= i -> 0 <= n -> i + n <= zlength l -> length (zsub l i n) = Z.to_nat n.
Proof.
  intros l i n Hi Hn H. unfold zsub. rewrite length_firstn, length_skipn. unfold zlength in H. lia.
Qed.

Lemma zsub_Forall : forall (P : Z -> Prop) l i n, 0 <= i -> 0 <= n -> i + n <= zlength l ->
  (forall k, i <= k < i + n -> P (znth l k)) -> Forall P (zsub l i n).
Proof.
  intros P l i n Hi Hn H HP. apply Forall_nth. intros j d Hj.
  rewrite (nth_indep _ d 0) by exact Hj.
  rewrite zsub_length in Hj by lia.
  unfold zsub. rewrite nth_firstn. replace (j <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite nth_skipn. specialize (HP (i + Z.of_nat j) ltac:(lia)). unfold znth in HP.
  destruct (Z.ltb_spec (i + Z.of_nat j) 0); [lia|]. replace (Z.to_nat i + j)%nat with (Z.to_nat (i + Z.of_nat j)) by lia. exact HP.
Qed.

Lemma zlength_app : forall (l1 l2 : list Z), zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. intros. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_zsub : forall l i n, 0 <= i -> 0 <= n -> i + n <= zlength l -> zlength (zsub l i n) = n.
Proof. intros. unfold zlength. rewrite zsub_length by lia. lia. Qed.


Definition DIGk (x k : Z) : Prop := (x = 0 /\ k = 0) \/ (1 <= k /\ 10^(k-1) <= x < 10^k).

Lemma DIGk_exists : forall x n, 0 <= x < 10^n -> 0 <= n -> exists k, DIGk x k /\ 0 <= k <= n.
Proof.
  intros x n Hx Hn. destruct (Z.eq_dec x 0) as [->|NZ]. { exists 0. split; [left; lia| lia]. }
  revert x Hx NZ. pattern n. apply (Wf_Z.natlike_ind); [| | lia].
  - intros x Hx NZ. change (10^0) with 1 in Hx. lia.
  - intros m Hm IH x Hx NZ. destruct (Z.lt_ge_cases x (10^m)).
    + destruct (IH x ltac:(lia) NZ) as [k [Hk Hkn]]. exists k. split; [exact Hk| lia].
    + exists (Z.succ m). split; [| lia]. right. split; [lia|]. replace (Z.succ m - 1) with m by lia. lia.
Qed.




Lemma pow10_pos : forall k, 0 <= k -> 0 < 10^k. Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

Lemma fmt_u_loop_spec : forall k fuel y s b, DIGk y k -> 0 <= y -> (Z.to_nat k < fuel)%nat -> k <= s <= zlength b ->
  exists b', fmt_u_loop fuel (y, s, b) = Some (0, s - k, b') /\ zlength b' = zlength b /\
    (forall i, s - k <= i < s -> isdig (znth b' i)) /\ (forall i, ~ (s - k <= i < s) -> znth b' i = znth b i).
Proof.
  intros k. destruct (Z.lt_ge_cases k 0) as [Hneg|Hk0].
  { intros fuel y s b [[_ K]|[K _]]; lia. }
  generalize Hk0. pattern k. apply Wf_Z.natlike_ind; [ | | exact Hk0].
  - intros _ fuel y s b D Hy Hf Hs. destruct D as [[-> _]|[? _]]; [|lia].
    destruct fuel as [|fuel]; [lia|]. cbn [fmt_u_loop Z.eqb negb]. exists b. rewrite Z.sub_0_r.
    split; [reflexivity|]. split; [reflexivity|]. split; [intros; lia| intros; reflexivity].
  - intros m Hm IH _ fuel y s b D Hy Hf Hs. destruct D as [[-> K]|[K R]]; [lia|].
    pose proof (pow10_pos m Hm) as P0.
    assert (E1 : 10 ^ Z.succ m = 10 * 10 ^ m) by (rewrite Z.pow_succ_r; lia).
    destruct fuel as [|fuel]; [lia|]. cbn [fmt_u_loop].
    replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb]. unfold fmt_u_loop_body.
    destruct (IH ltac:(lia) fuel (y / 10) (s - 1) (zupd b (s - 1) (CHR_0 + y mod 10))) as [b' (E & L & D1 & D2)].
    + destruct (Z.eq_dec m 0) as [->|M0].
      * left. split; [|reflexivity]. change (10^0) with 1 in R. change (10 ^ Z.succ 0) with 10 in R. dlia.
      * right. split; [lia|].
        assert (E2 : 10 ^ m = 10 * 10 ^ (m - 1)) by (replace m with (Z.succ (m - 1)) at 1 by lia; rewrite Z.pow_succ_r; lia).
        replace (Z.succ m - 1) with m in R by lia. pose proof (pow10_pos (m - 1) ltac:(lia)). dlia.
    + dlia.
    + lia.
    + rewrite zlength_zupd. lia.
    + rewrite E. exists b'. replace (s - 1 - m) with (s - Z.succ m) by lia.
      split; [reflexivity|]. split; [rewrite L; apply zlength_zupd|]. split.
      * intros i Hi. destruct (Z.eq_dec i (s - 1)) as [->|NE].
        -- rewrite D2 by lia. rewrite znth_zupd_eq by lia. unfold isdig, CHR_0. pose proof (Z.mod_pos_bound y 10 ltac:(lia)). lia.
        -- apply D1. lia.
      * intros i Hi. rewrite D2 by lia. apply znth_zupd_neq. lia.
Qed.

Lemma fmt_u_spec : forall x b s k, 0 <= x -> DIGk x k -> k <= 20 -> k <= s <= zlength b ->
  exists b', fmt_u x b s = Some (s - k, b') /\ zlength b' = zlength b /\
    (forall i, s - k <= i < s -> isdig (znth b' i)) /\ (forall i, ~ (s - k <= i < s) -> znth b' i = znth b i).
Proof.
  intros x b s k Hx D Hk Hs. unfold fmt_u.
  destruct (fmt_u_loop_spec k FMT_U_FUEL x s b D Hx ltac:(unfold FMT_U_FUEL; lia) Hs) as [b' (E & L & D1 & D2)].
  rewrite E. exists b'. auto.
Qed.

Lemma zfill_spec : forall s buf, 0 <= s <= 11 -> s <= zlength buf ->
  exists buf', fmt_fp_zfill ZFILL_FUEL (s, buf) = Some (0, buf') /\ zlength buf' = zlength buf /\
    (forall i, 0 <= i < s -> znth buf' i = CHR_0) /\ (forall i, ~ (0 <= i < s) -> znth buf' i = znth buf i).
Proof.
  intros s buf Hs Hl. rewrite fmt_fp_zfill_eq.
  destruct (wloop_total (fun st : Z * list Z => 0 <? fst st) fmt_fp_zfill_body
             (fun st => 0 <= fst st <= s /\ zlength (snd st) = zlength buf /\
                        (forall i, fst st <= i < s -> znth (snd st) i = CHR_0) /\
                        (forall i, ~ (fst st <= i < s) -> znth (snd st) i = znth buf i))
             (fun st => fst st))
    with (fuel := ZFILL_FUEL) (s := (s, buf)) as [[s' b'] (E & (R & L & F1 & F2) & C)].
  - intros [s1 b1] (R1 & L1 & G1 & G2) C1. cbn [fst snd] in *. apply Z.ltb_lt in C1. unfold fmt_fp_zfill_body. cbn [fst snd].
    split; [| lia]. split; [lia|]. split; [now rewrite zlength_zupd|]. split.
    + intros i Hi. destruct (Z.eq_dec i (s1 - 1)) as [->|]; [apply znth_zupd_eq; lia|]. rewrite znth_zupd_neq by lia. apply G1. lia.
    + intros i Hi. rewrite znth_zupd_neq by lia. apply G2. lia.
  - cbn [fst snd]. split; [lia|]. split; [reflexivity|]. split; [intros; lia| intros; reflexivity].
  - cbn [fst]. unfold ZFILL_FUEL. change (Z.of_nat 12) with 12. lia.
  - rewrite E. cbn [fst snd] in *. apply Z.ltb_ge in C. assert (s' = 0) by lia. subst s'.
    exists b'. split; [reflexivity|]. split; [exact L|]. split; [intros i Hi; apply F1; lia| intros i Hi; apply F2; lia].
Qed.

Lemma epad_spec : forall estr eb, 8 <= estr <= 12 -> zlength eb = 12 ->
  exists eb', fmt_fp_epad EPAD_FUEL (estr, eb) = Some (Z.min estr 10, eb') /\ zlength eb' = 12 /\
    (forall i, Z.min estr 10 <= i < estr -> znth eb' i = CHR_0) /\ (forall i, ~ (Z.min estr 10 <= i < estr) -> znth eb' i = znth eb i).
Proof.
  intros estr eb He Hl. rewrite fmt_fp_epad_eq.
  destruct (wloop_total (fun st : Z * list Z => 12 - fst st <? 2) fmt_fp_epad_body
             (fun st => Z.min estr 10 <= fst st <= estr /\ zlength (snd st) = 12 /\
                        (forall i, fst st <= i < estr -> znth (snd st) i = CHR_0) /\
                        (forall i, ~ (fst st <= i < estr) -> znth (snd st) i = znth eb i))
             (fun st => fst st - Z.min estr 10))
    with (fuel := EPAD_FUEL) (s := (estr, eb)) as [[e' b'] (E & (R & L & F1 & F2) & C)].
  - intros [e1 b1] (R1 & L1 & G1 & G2) C1. cbn [fst snd] in *. apply Z.ltb_lt in C1. unfold fmt_fp_epad_body. cbn [fst snd].
    split; [| lia]. split; [lia|]. split; [now rewrite zlength_zupd|]. split.
    + intros i Hi. destruct (Z.eq_dec i (e1 - 1)) as [->|]; [apply znth_zupd_eq; lia|]. rewrite znth_zupd_neq by lia. apply G1. lia.
    + intros i Hi. rewrite znth_zupd_neq by lia. apply G2. lia.
  - cbn [fst snd]. split; [lia|]. split; [exact Hl|]. split; [intros; lia| intros; reflexivity].
  - cbn [fst]. unfold EPAD_FUEL. change (Z.of_nat 4) with 4. lia.
  - rewrite E. cbn [fst snd] in *. apply Z.ltb_ge in C. assert (e' = Z.min estr 10) by lia. subst e'.
    exists b'. split; [reflexivity|]. split; [exact L|]. split; [exact F1| exact F2].
Qed.

Lemma cnt_spec : forall v e0, 0 <= v < NB ->
  exists k, fmt_fp_cnt TEN_FUEL v (10, e0) = Some (10^k, e0 + k - 1) /\ 1 <= k <= 9 /\ v < 10^k /\ (v <> 0 -> 10^(k-1) <= v).
Proof.
  intros v e0 Hv. rewrite fmt_fp_cnt_eq.
  destruct (wloop_total (fun s : Z * Z => fst s <=? v) fmt_fp_cnt_body
             (fun s => exists k, 1 <= k <= 10 /\ fst s = 10 ^ k /\ snd s = e0 + k - 1 /\ (k = 1 \/ 10^(k-1) <= v))
             (fun s => 11 - (snd s - e0))) with (fuel := TEN_FUEL) (s := (10, e0)) as [[i e] (E & [k (Hk & Hi & He & Hlow)] & C)].
  - intros [i e] [k (Hk & Hi & He & Hlow)] C1. cbn [fst snd] in *. subst i. apply Z.leb_le in C1.
    assert (k <= 9). { destruct (Z.le_gt_cases k 9); [assumption|]. exfalso.
      assert (10 ^ 10 <= 10 ^ k) by (apply Z.pow_le_mono_r; lia). change (10^10) with 10000000000 in *. unfold NB in Hv. lia. }
    unfold fmt_fp_cnt_body. cbn [fst snd]. split; [| lia]. exists (k + 1). split; [lia|]. split; [rewrite pow10_succ by lia; lia|].
    split; [lia|]. right. replace (k + 1 - 1) with k by lia. exact C1.
  - exists 1. cbn. repeat split; lia.
  - cbn [snd]. unfold TEN_FUEL. change (Z.of_nat 12) with 12. lia.
  - rewrite E. cbn [fst snd] in *. apply Z.leb_gt in C. subst i e. exists k. split; [reflexivity|].
    assert (k <= 9). { destruct (Z.le_gt_cases k 9); [assumption|]. exfalso. destruct Hlow as [->|Hlow]; [lia|].
      assert (10 ^ 9 <= 10 ^ (k-1)) by (apply Z.pow_le_mono_r; lia). change (10^9) with 1000000000 in *. unfold NB in Hv. lia. }
    split; [lia|]. split; [exact C|]. intros NZ. destruct Hlow as [->|Hlow]; [change (10^(1-1)) with 1; lia| exact Hlow].
Qed.

Lemma powi_spec : forall j2, 0 <= j2 <= 8 -> fmt_fp_powi TEN_FUEL (10, j2 + 1) = Some (10^(9 - j2), 9).
Proof.
  intros j2 Hj. rewrite fmt_fp_powi_eq.
  destruct (wloop_total (fun s : Z * Z => snd s <? 9) fmt_fp_powi_body
             (fun s => fst s = 10 ^ (snd s - j2) /\ j2 + 1 <= snd s <= 9)
             (fun s => 9 - snd s)) with (fuel := TEN_FUEL) (s := (10, j2 + 1)) as [[i j] (E & [Hi Hj'] & C)].
  - intros [i j] [Hi Hj2] C1. cbn [fst snd] in *. apply Z.ltb_lt in C1. subst i.
    unfold fmt_fp_powi_body. cbn [fst snd]. split; [|lia]. split; [|lia].
    replace (j + 1 - j2) with ((j - j2) + 1) by lia. rewrite pow10_succ by lia. lia.
  - cbn [fst snd]. split; [|lia]. replace (j2 + 1 - j2) with 1 by lia. reflexivity.
  - cbn [snd]. unfold TEN_FUEL. change (Z.of_nat 12) with 12. lia.
  - rewrite E. cbn [fst snd] in *. apply Z.ltb_ge in C. assert (j = 9) by lia. subst j i. reflexivity.
Qed.

Lemma carry_spec : forall big d a,
  zlength big = 128 -> 0 <= a <= d -> d < 128 ->
  (forall i, i <> d -> 0 <= znth big i < NB) -> 1 <= znth big d <= NB ->
  (a = 0 -> a < d /\ znth big 0 < NB - 1) ->
  exists big' d' a', fmt_fp_carry BIG_FUEL (big, d, a) = Some (big', d', a') /\
    zlength big' = 128 /\ W9 big' /\ 0 <= a' /\ (a' = a \/ (a' = a - 1 /\ d' = a' /\ znth big' a' = 1)) /\ a' <= d' <= d /\
    1 <= znth big' d' /\
    (forall i, i < a' -> znth big' i = znth big i) /\
    (forall i, a' <= i < d' -> znth big' i = znth big i) /\
    (forall i, d' < i <= d -> znth big' i = 0) /\
    (forall i, d < i -> znth big' i = znth big i) /\
    (d' = d -> big' = big).
Proof.
  intros big d a HL Had Hd128 Hoth Hd Ha0.
  rewrite fmt_fp_carry_eq.
  destruct (wloop_total (fun s : list Z * Z * Z => let '(b0, d0, _) := s in 999999999 <? znth b0 d0) fmt_fp_carry_body
    (fun s => let '(b, d1, a1) := s in
       zlength b = 128 /\
       ((a1 = a /\ a <= d1 <= d /\ 0 <= znth b d1 <= NB /\ (d1 < d -> znth b d1 = znth big d1 + 1) /\ (d1 = d -> b = big)) \/
        (a1 = a - 1 /\ 1 <= a /\ d1 = a1 /\ znth b d1 = 1)) /\
       (forall i, i <> d1 -> 0 <= znth b i < NB) /\
       (forall i, i < a1 -> znth b i = znth big i) /\
       (forall i, a1 <= i < d1 -> znth b i = znth big i) /\
       (forall i, d1 < i <= d -> znth b i = 0) /\
       (forall i, d < i -> znth b i = znth big i))
    (fun s => let '(b, d1, a1) := s in d1 - a + 2))
    with (fuel := BIG_FUEL) (s := (big, d, a)) as [[[b' d'] a'] (E & (L' & M' & O' & B' & U' & Z' & T') & C)].
  - intros [[b d1] a1] (L1 & M1 & O1 & B1 & U1 & Z1 & T1) C1. apply Z.ltb_lt in C1.
    destruct M1 as [(-> & R1 & V1 & PL & _)|(-> & A1 & -> & V1)]; [| rewrite V1 in C1; lia].
    unfold fmt_fp_carry_body.
    assert (VD : znth b d1 = NB) by (unfold NB in *; lia).
    assert (D1p : 1 <= d1).
    { destruct (Z.eq_dec d1 0) as [D0|]; [|lia]. exfalso. assert (a = 0) by lia.
      destruct (Ha0 ltac:(lia)) as [AD B0]. rewrite D0 in *. specialize (PL ltac:(lia)). unfold NB in *. lia. }
    destruct (Z.ltb_spec (d1 - 1) a) as [LT|GE].
    +
      assert (d1 = a) by lia. subst d1.
      split; [| lia]. split; [now rewrite !zlength_zupd|].
      assert (Vn : znth (zupd (zupd b a 0) (a - 1) 0) (a - 1) = 0) by (apply znth_zupd_eq; rewrite zlength_zupd; lia).
      rewrite Vn. change (u32 (0 + 1)) with 1.
      split. { right. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. apply znth_zupd_eq. rewrite !zlength_zupd. lia. }
      split. { intros i Hi. destruct (Z.eq_dec i a) as [->|].
               - rewrite znth_zupd_neq, znth_zupd_neq, znth_zupd_eq by lia. unfold NB; lia.
               - rewrite !znth_zupd_neq by lia. apply O1. lia. }
      split. { intros i Hi. rewrite !znth_zupd_neq by lia. apply B1. lia. }
      split. { intros i Hi. lia. }
      split. { intros i Hi. destruct (Z.eq_dec i a) as [->|].
               - rewrite znth_zupd_neq, znth_zupd_neq, znth_zupd_eq by lia. reflexivity.
               - rewrite !znth_zupd_neq by lia. apply Z1. lia. }
      intros i Hi. rewrite !znth_zupd_neq by lia. apply T1. lia.
    +
      split; [| lia]. split; [now rewrite !zlength_zupd|].
      assert (Wp : 0 <= znth b (d1 - 1) < NB) by (apply O1; lia).
      rewrite (znth_zupd_neq b d1 (d1 - 1)) by lia.
      rewrite u32_id by (unfold NB in *; lia).
      split. { left. split; [reflexivity|]. split; [lia|].
               rewrite znth_zupd_eq by (rewrite zlength_zupd; lia).
               split; [lia|]. split; [| intros; lia]. intros _. rewrite U1 by lia. reflexivity. }
      split. { intros i Hi. destruct (Z.eq_dec i d1) as [->|].
               - rewrite znth_zupd_neq, znth_zupd_eq by lia. unfold NB; lia.
               - rewrite !znth_zupd_neq by lia. apply O1. lia. }
      split. { intros i Hi. rewrite !znth_zupd_neq by lia. apply B1. lia. }
      split. { intros i Hi. rewrite !znth_zupd_neq by lia. apply U1. lia. }
      split. { intros i Hi. destruct (Z.eq_dec i d1) as [->|].
               - rewrite znth_zupd_neq, znth_zupd_eq by lia. reflexivity.
               - rewrite !znth_zupd_neq by lia. apply Z1. lia. }
      intros i Hi. rewrite !znth_zupd_neq by lia. apply T1. lia.
  - split; [exact HL|]. split. { left. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [intros; lia| intros; reflexivity]. }
    split; [exact Hoth|]. split; [intros; reflexivity|]. split; [intros; reflexivity|]. split; [intros; lia| intros; reflexivity].
  - unfold BIG_FUEL. change (Z.of_nat 130) with 130. lia.
  - rewrite E. apply Z.ltb_ge in C. exists b', d', a'. split; [reflexivity|]. split; [exact L'|].
    assert (Vd : 0 <= znth b' d' < NB) by (destruct M' as [(_ & _ & V & _)|(_ & _ & _ & V)]; unfold NB in *; lia).
    split. { intros i. destruct (Z.eq_dec i d') as [->|]; [exact Vd| apply O'; lia]. }
    destruct M' as [(-> & R1 & V1 & PL & EQ)|(-> & A1 & -> & V1)].
    + split; [lia|]. split; [left; reflexivity|]. split; [lia|].
      split. { destruct (Z.eq_dec d' d) as [->|]. - rewrite (EQ eq_refl). lia. - rewrite PL by lia. pose proof (Hoth d' ltac:(lia)). lia. }
      split; [exact B'|]. split; [exact U'|]. split; [exact Z'|]. split; [exact T'| exact EQ].
    + split; [lia|]. split; [right; repeat split; lia|]. split; [lia|]. split; [lia|].
      split; [exact B'|]. split; [intros; lia|]. split; [exact Z'|]. split; [exact T'| intros; lia].
Qed.




Local Notation "'let?' x ':=' e 'in' k" :=
  (match e with Some x => k | None => None end)
  (at level 200, x pattern, e at level 100, k at level 200, only parsing).

Definition g_e (big : list Z) (a r z : Z) : option Z :=
  if a <? z
  then (let? (i, e) := fmt_fp_cnt TEN_FUEL (znth big a) (10, 9 * (r - a)) in Some e)
  else Some 0.
Definition g_j (t p e : Z) : Z :=
  p - (if negb (Z.lor t 32 =? CHR_f) then 1 else 0) * e
    - (if (Z.lor t 32 =? CHR_g) && negb (p =? 0) then 1 else 0).


Definition g_R (t p prefix pl : Z) (big : list Z) (a r z e j : Z) : option (list Z * Z * Z * Z) :=
    if j <? 9 * (z - r - 1) then
      let d := r + 1 + (Z.quot (j + 9 * LDBL_MAX_EXP) 9 - LDBL_MAX_EXP) in
      let j := j + 9 * LDBL_MAX_EXP in
      let j := Z.rem j 9 in
      let? (i, j) := fmt_fp_powi TEN_FUEL (10, j + 1) in
      let x := (znth big d) mod i in
      let? (big, a, d, e) :=
        if negb (x =? 0) || negb (d + 1 =? z) then
          let round := f128_div (f128_of_i32 2) K_LDBL_EPSILON in
          let round :=
            if negb (Z.land (znth big d / i) 1 =? 0)
               || ((i =? 1000000000) && (a <? d) && negb (Z.land (znth big (d - 1)) 1 =? 0))
            then f128_add round (f128_of_i32 2)
            else round in
          let small :=
            if x <? Z.quot i 2 then f128_of_d D_0_5
            else if (x =? Z.quot i 2) && (d + 1 =? z) then f128_of_d D_1_0
            else f128_of_d D_1_5 in
          let '(round, small) :=
            if negb (pl =? 0) && (znth PREFIX_STR prefix =? CHR_minus) then
              let m1 := f128_of_i32 (-1) in
              let round := f128_mul round m1 in
              let small := f128_mul small m1 in
              (round, small)
            else (round, small) in
          let big := zupd big d (znth big d - x) in
          if negb (f128_le (f128_add round small) round =? 0) then
            let big := zupd big d (u32 (znth big d + i)) in
            let? (big, d, a) := fmt_fp_carry BIG_FUEL (big, d, a) in
            let? (i, e) := fmt_fp_cnt TEN_FUEL (znth big a) (10, 9 * (r - a)) in
            Some (big, a, d, e)
          else Some (big, a, d, e)
        else Some (big, a, d, e) in
      let z := if d + 1 <? z then d + 1 else z in
      Some (big, a, z, e)
    else Some (big, a, z, e).




Definition TS (r0 : Z) (big : list Z) (a z e : Z) : Prop :=
  W9 big /\ zlength big = 128 /\ 0 <= a < z /\ z <= 127 /\ zeros_below big a /\
  (r0 = 0 \/ (r0 = 122 /\ 85 <= a <= 122)) /\
  exists k, 1 <= k <= 9 /\ 10^(k-1) <= znth big a < 10^k /\ e = 9 * (r0 - a) + k - 1.

Lemma TS_e_bound : forall r0 big a z e, TS r0 big a z e -> -1143 <= e <= 341.
Proof. intros r0 big a z e (_ & _ & AZ & Z7 & _ & R & [k (Hk & _ & ->)]). lia. Qed.

Lemma g_e_spec : forall r0 big a z, POST r0 big a z -> exists e, g_e big a r0 z = Some e /\ TS r0 big a z e.
Proof.
  intros r0 big a z (WB & LB & AZ & Z7 & NZ & ZB & R).
  unfold g_e. replace (a <? z) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (WB a) as Wa.
  destruct (cnt_spec (znth big a) (9 * (r0 - a)) Wa) as [k (E & Hk & Hhi & Hlo)]. rewrite E.
  eexists. split; [reflexivity|]. unfold TS.
  split; [exact WB|]. split; [exact LB|]. split; [exact AZ|]. split; [exact Z7|]. split; [exact ZB|].
  split; [destruct R as [[-> _]|(-> & ? & _)]; [left; reflexivity| right; lia]|].
  exists k. split; [exact Hk|]. split; [| lia]. split; [apply Hlo; exact NZ| exact Hhi].
Qed.

Lemma pow10_le_NB : forall k, 0 <= k <= 9 -> 1 <= 10^k <= NB.
Proof.
  intros k Hk. unfold NB. change 1000000000 with (10^9). split; [pose proof (pow10_pos k); lia| apply Z.pow_le_mono_r; lia].
Qed.

Lemma NB_multiple : forall k, 0 <= k <= 9 -> NB = 10^k * 10^(9 - k).
Proof. intros. unfold NB. change 1000000000 with (10^9). rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.

Lemma R_spec : forall p1 prefix pl r0 big a z e,
  TS r0 big a z e -> znth big a <> 0 -> (r0 = 0 -> znth big 0 < 2^29) -> (r0 = 122 -> 86 <= a) -> 9 <= p1 <= 26 ->
  exists bigR aR zR eR, g_R CHR_g p1 prefix pl big a r0 z e (g_j CHR_g p1 e) = Some (bigR, aR, zR, eR) /\
    TS r0 bigR aR zR eR /\ znth bigR aR <> 0 /\ (aR = a \/ aR = a - 1) /\ zR <= z.
Proof.
  ltac2:(KReplay.run1z (kr_t_FmtFpTail ()) [] "#<FMp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3g0000S10Q!s%'g000NS11Q10O1!s<0nS12f4f3f2f1f0O5g002QS13g002jS14!sM%3DS15f4f3O2g004fS16O3O1Q!sF$f6Q16O3S17g005DS18Q15!s;%2g005`S19g006=S1:g006[S1;g007@S1<O1O1S1=Q!s@$7eS1>Q1;Q1>!s%$!sD&?O1S1@O1S1AO1S1BO2S1CO2pB1000!tQ&7Q1:!s`'!s+%!s\$DO1!s$%S1EO3S1Fg008JS1G!sU->!s^-!t@&HO1S1IO1S1J!se'Kf6!tA'g008fS1LQ!sm&!sa%!sd,MO1S1NO1S1Of;O2S1PQ1Gf;!tp4!sU&QO1S1RO1S1SO1S1TO2O2f4Q12f9f8f7f6f5O5Q1Lg009AS1Uf9O1Q1LQ!wb':cS1VQ10f9O2!t2'!s%/!t]$WO1S1XO1S1Y!tD%ZO1S1[O3S1\!ss$!uD%6f8O2S1]Q18f8f7O2S1^O2!sD%!w&&>!s%'!vz-_!sJ$g00<HS1`f9f8!s7'>3S1a!wj&:!y=&b!u4+f:Q!w^%cQ!vm3!w?+d!ta%eQ1Gf8Q1EO2!s$%g00>MS1f!{4'L!si-<O1f0O2S1gQ1Gf0Q1OO2O2S1h!sM-9!sP$!xS$ig00>gS1jf0!se'!sV%kQ15f:f9O2S1lO2Q18Q1l!sa$i!t-%mO2O2!zA,jg00?DS1ng00?aS1oQ1OQ1jf;f9!xD$0!wh&!t/%3O2O2i201kpB0120!uP'!sz%fQ!}e+!s-'!ub+!s/5LQ14g00@>S1pg00@`S1qQ!s%&!~T+O2S1r!s-&s!s-&tO1S1ug00A@S1vg00BdS1wfBfAf@f>f=f?f<f;g00DFS1xQ!sA$;O3O:g00EjS1yQ1tg00FLS1zQ!s|$Q1zQ!t5$!s/$!tK+f3f2O4f1O4f0O4O2S1{O3!u/$2f?!#4-+!s8$3!vq%Q15!s\$2!yO$O1S1|!sE$!yg'2f=O!sQ&f2Q1jf=!v|,S1}O3O2Q1Gf1f<!vw,i212eR!w7$1O2i222z!s4%!sB$32a!s4%3O2i244big!s6%4O2f0Q1Uf;!}3-Q!}-%<O2Q!|Y%~!|Y0;O2S20Q18f;f:!xC%!|V$:Q!|?&Q1`f<f;!s2&!uL'=!ud$!|2,=!|2$!s}'d!sV%Gf;!{r$S21O2S2!yJ,!x}+!{R/!{-$=f<O2S2!v3$8Q23Q!z|0:Q1jQ1nQ!zr+>!vT%!zr7!zm7!v11=!v1'24!v10!tP$5Q18!un%!v1+;!v1$S26!v4&!tz$!v40>!#3C$27!v7,>!#3C$28!v:,!s\$Gf<!#3-%S29!v7F>f=O2S2:!v7&:!v71;!v73?f=!v7K!}|WQ1uQ1vQ1wfFfEfD!}@$Cf@f?Q!}5%Ff?O3O:Q!|M-C!|M2!|43A!|41A!|4-2;!|4,@!u/,!|-'!|$'!{z'!{r/!x]-?!x]+<!x]0?O2S2=Q18f?f>!x]->!x]&>!x]&@!sh%!u'-A!{k2A!{k2!sV$Gf?!#8_,!xTBAf@O2S2?!xT&?!xT1>!xT3B!v,%!xTI!ui-!t3$@Q18!uK%!ui+?!ui&A!ui&!t]$!ui0B!{H&B!ul,B!ul2!sY$Gf@!ulMBfAO2S2C!ul&C!ul1?!ul3CfA!ulI!{@aJfIfH!{F$GfDfC!{@&JfC!{@3G!{@BE!{@1E!{@/D!{@,DO!{@P!x:'BO2S2EQ18!ve%!x:+B!#7g-DfC!x72E!zz2E!x42!sV$GfC!x4MEfDO2S2F!x4&F!x41B!x43F!ug%!x4GL!tX&!uF,!t:$!uF0F!uF2F!uF2!sV$GfD!uFMFfEO2S2G!uF&G!uF1C!uF3GfE!uFG!zRaNfMfL!zX$KfHfG!zR&NfG!zR3K!zRBI!zR1I!zR/H!zR,HO2S2IO!zUNGfE!wo/HfG!wo2I!wo2I!wo2!sV$GfG!woMI!tu%J!wo&J!wo1F!wo3JfH!woI!u7$!t'$!u70J!u72J!u72!sV$GfH!u7MJfIO2S2K!u7&K!u71G!u73KfI!u7E!y~aRfQfP!z+$OfLfK!y~&RfK!y~3O!y~BM!y~1M!y~/L!y~,L!vH'!y{I`fKfJ!w]2M!w]2M!w]2!v|$GfK!w]MMfLO2S2M!w]&M!w]1J!w]3N!u<%!w]C!u%-N!u%2N!u%2L!u%%L!u%MNfMO2S2N!u%&N!u%1K!u%3OfM!u%C!y^aVfUfT!yd$SfPfO!y^&VfO!y^3S!y^BQ!y^1Q!y^/O!y^,PO!y^P!t-'P!wO2P!wO2!vn$G!wf%!wOIQfPO2S2P!wO&P!wO1N!wO3R!u0%!wOD!t?=RfQO2S2Q!t?&Q!t?1O!t?3SfQ!t?A!xfaZfYfX!xl$WfTfS!xf&ZfS!xf3W!xfBU!xf1U!xf/R!xf,T!xfQ!vb:TfSO2S2S!vb&S!vb1Q!vb3UfS!vb;!t$-!s?%f1!ty&!#[,&2T!sJ-9Q1iQ1jf1!uU/UO2S2VQ15fUfTO2S2W!tf&W!#Z{%!sL$X!tp-R!tp3V!v7%!tK%!tp/!xLa^f]f\!xR$[fXfW!xL&^fW!xL3[!xLBY!xL1Y!uu/Y!xL,X!xLQ!w>0!sk&3!w>&!w;64!v9-2Q15fXfWO2S2Z!w5&Z!w5&4O2S2[!w5-U!w53YfW!w5$4!w55!tD45!ub/\O2S2]Q15fYfXO2S2^!tJ&^!tJ&5O2S2_!tJ-V!tJ3Z!vD%f5!tJ1!xWabfaf`!x]$_f\f[!xW&bf[!xW3_!xWB]!xW1]!us/`!xW,\!xWW!vp'7!s{/a!x9%[fZO2S2b!vm&b!vm&7O2S2c!vm-Y!vm3]f!xX$!#gJ$!vm,g00Flg00GHS2dg00GhS2efaQ16O2S2fg00HES2g!vl02dQ2e!v:$2Q2gO3!#ap'f2f1O3O1S2h!#m=&!s@'1f0O3S2iO1!sh,!}}%2gO3!sT%S2jQ2h!sF,!#bc$!sF,g00H!tF&f0n20010!s#$12!s-%0i251y!vn$5i261x!s1$6!u2&2jpB1125!s+$6f0fbQ16g00IFS2kQ1=Q1BO2S2lQ18Q16Q1=O2S2m!wW$6!sB$!s?'!#ok'!u+'n!sK'!sY$og00InS2pg00JJS2q!t&%f1O3pB!tt%72Ha!tj$7S2rQ2oQ2p!si'!t'/!sF$sQ2k!x~&<!~61!t\%iO2S2t!se'}!s?,!y\'>!s\/S2u!u41!s_'!sm$vQ2pQ2q!s_&?!z=/w!u6,!u0%Q!sT%!se&!t;$2w!{N%!u5,!u2%f>O2S2xQ2tQ2=!tm/!#[3$!vk1yQ!tU-fA!tE3S2z!tH5!#Yd${!vY3|p-0!#qc$JnS2}g00KNS2~!#3?$2~O1g00L:S30!z_$O2S3!s8$XS32Q10!sE$M6S33g00MZS34!s;'NES35g00NdS36Q36g00ODS37g00OdS38Q!sQ&Q35Q!sG$Q!sB$PHS39!sB;lS3:!tz%QWS3;!zr$OO2S3<g00R:S3=g00RaS3>!sA$<O2S3?O4g00SDS3@O7S3Ag00SdS3B!t27f3O6S3CO7g00THS3DQ36!uC$TjS3E!sX7Q!t{9Q!tv$Q3?g00UNS3FQ!t|&6O2S3GO4Q!t\%HO6S3IO8g00V5!so,7O2S3Jg00VWS3Kf0f2g00WIS3LQ2dg00WcS3MO2S3N!~f%g00XCf0!~h$3MO3!s7$o!t?%f1O3S3OO4S3Pi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!yk$;i2<4__p!s4%<!yL%!#73&Of0!#?V&!#4w$!#af$3Qg00YNS3R!z}/!z8$;!s+$<!#V:$iQ1TO2fif]O3i2=7__arith!tT$=i2>7__sat87!s7$>i2?!s7&8!s7$?i2@!s7&9!s7$@i2A!s7%90!s7$Ai2B!s7&1!s7$Bi2C!s7&2!s7$CO3i2D1H!s3$DO4!#6^&gQ2fO3g00YkS3S!s9'd!#<N`gfffefcfbfdfaf`Q1jQ1jfgQ1o!t%$0g00ZGS3TQ2gO!#DJ'Q16n!#7r&20000S3Uf`O2O2!s[,eS3VQ3MQ3Tf4O!#D+,!sb4O2!#=_0d!#=_Ab!#=_0b!#5K,3W!#=_+a!#=]&S3X!#=bDi2E1b!s3$E!uy&bQ1o!#CI'!#BR%!t7'!uY%[CS3Yf0!#=H'!#=K$`!#=E/2S3ZO2g00[eS3[Q18f0Q3Z!tr$Q3Zf0!sB$\IS3\!s?&O3Q3\f1!s{0^fa!s{1!w-%!sv%2!sQ0_fb!tN3]!t<&]!#xp$!yCY2dQ1uf5Q1pQ1q!sC%O2S3^Q1ug00\fS3_g00^NS3`Q1z!sd'iQ1ng00`3S3aQ1nf8!tz%g00`PS3bO2S3cO2Q1O!u&04O2!t3+Q1uf0!tD$t!tU+g00b9S3dQ3TQ2eg00bVS3eQ15f!#Aw$nfk!y&/f!$#V$c6S3gQ1nf;Q!tC,3b!vB%hO2S3!#L=$3jQ16O2O1!t,%Q1nQ3h!sv,f!sQ$k!xt%!ts,!wV$^Q3V!s\%fl!sk'2eQ15g00cTS3lfm!x^$e;S3!#O=%!vI&g00faS3n!|M%Q!uR-hJS3og00hhS3pQ!tr%!zG/!ty&VQ3VQ2e!#N}%;!s%=!$1<-!$1N4>!sA4A!$-<&!s$OS3qO2S3rQ3\fiQ3h!ub$!vm%3o!wo&j!vu0!uK6O!$-;$iES3sg00jng00lWS3tQ1=O1S3ug00nCO2S3vQ3uO2S3wQ3v!#4F2xQ3tg00onS3y!t-%1S3zO2Q!w3,\Q3jQ3gf1!#D>$3{O2g010LS3|g0126S3}O1!sS'V!u;$jQ3{O2Q3kO2Q!sL$3XS3~O1!s3%5:S40O1!tY1!s401S41Q3zO2O4!|=,3xQ41O4!sO-10!tF%u!x}'16\S42Q3s!#G{%!vL,S43!|5$s!|/$18DS44g019mS45!$,@9g01;RS46Q46fl!|H&m!|H-47!wl$!|C$=!|C548Q1jQ15flQ48O2S49Q3eQ49f3O2O2O3S4:Q48g01=4S4;!t-$5Q!s:$O2!sJ$1O3Q48O4fk!~Q+r!~Q,!$0_-Q1uf1Q1pQ!#3w%1>US4<Q3`Q15f1f!t\$=!#3~0!#M\&rf!#8U$4O3!#3[2yQ1tQ!$0\B4f5O4f3!$0\'4>i2F2p0i2G1ii2H1en200112F!#LF$12G12HS4?Q3DQ1tO1S4@n10112600021!sP%i2I2p1i2J3bigi2K1d!sl&I!sl$112J12Ki2L1a!t,0112I12LQ!sz7!uGIQ4:fkO4!w?%iO4O2!z-1i2M5roundi2N5small!tO&6!tO'M12N!v[JjfiO4Q3hO4fg!t95!wV$s!x`0r!x[,!xn6!tBH1f0O4S4A!~<,1nf!#3d,S4BfoO2Q4Bfo!#?o14f4O4O2i2O2p2!um&O!xE'J12L!wk3O12K!wf6H!wf8i2P1j!sT3G12P!x<^fgffO4feO4fd!z]%C!w&00!#B7-h!#B7Af!#B70f!vR/!#~c,e!#B7'4E!#XsE1Q18f3!#@3/`fc!#>//2S4FO2Q2lQ2nQ2rQ!#SI'2;O2Q!#S2+jfB!tb/!#{]%!#SA-C!sF/HO!#Qb1Q!#S61D!sT/I!#S6E4IO2S4J!#S97C!ty-fDO2S4K!#S@/E!t\?fF!tLEfFO2S4L!tK1!#Li&!s%0g01@<S4MQ2~g01@\S4Ng01AHS4O!sD%B1S4P!s1&ZS4QQ!s%:g01C9S4RO1O1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO2S4[Q!t6$Q!t1$Q4XO2S4\Q!tJ'CXS4]!s1%DA!t~$OO2S4^!sU'WO2S4_O3S4`!sn1TO2S4a!s:']!s+$!s\+QQ!tt$2S4bO3S4c!s>'RO2S4dO3!s$'g01DjS4eO2Q!v>$Q4N!t41QQ4ZO1S4fO2S4g!u++EVS4h!s1%F?S4iQ10Q3yQ1N!tC%jQ!u%%k!tm:VO2S4lO3S4mQ!t]'Q4eO2S4n!tW'n!t`4!vg+!v\&Q!v1,!t-2UO2S4oO3!sE'a!t4$S4p!un'Q!uiAfO1S4qO2S4r!tK4!t92YO2S4sO3S4t!sH4\O3S4uQ!tE2S4v!tH4h!s+$!ve+!}:&wQ4r!u;,g!sS1jQ4s!sC,!y32SO2S4x!ul&y!tM2z!tM'!s/+vQ2}Q2~O1!y0,!sX&!#\W'1F`S4{!t'$!s+-!#\i$5O2S4|f3g01G>S4}Q10O1O4S4~f2!sI&4O2S50O4f1!sf66O2S51f6Q!sa,52!s5/O4Q!#]i%Q33!#[2Sg01G\S53Q10Q!s+%3?g01H?S54!s4$!#[F$!#5R'55Q!#]<%;!s9+6!v+$55O3S57g01HbS58Q!sf&<Q!t'0!sb%WO2S59!s4'MO2S5:!si&O3S5;!#\W%Q!#]`%!uOWQ56Q3F!tE%g01IIS5<!s=$!te2:!tT'QO2S5=!tO%>!s;'NO2S5?!uT+@!tgK8!t~V5Q3=Q5?!#_K&5A!sVB?Q3=Q3<!sV&O7S5B!tfBg01IlS5C!tkV:Q3FQ!#a8+5D!uZY!sm%!yj%EO2S5E!sx+F!sxX!sr&dO2S5G!v_$=!wj+!tX@=!sS$!tM'!s$%S5H!z1a9!wY$!ta%_O2S5I!uU+J!yJw3!ui1S5KQ!#gH98O6S5L!zx]!zKB3?!up-TO2S5M!vx+!tAD!s=95F!s_,!xpFKO2S5N!v,0O8S5O!sk,!yt\3y!#Xf3!#XH$NO1S5P!#Wt/5QO1S5RO2S5S!t[$7!zMI7!v^-:Q!sl%TO2!z],8!s$1Q3JQ3P!#j/$!#i{$!#ir$!#ij&Q4__x!#H$$Qi2R4__x3!s4$Ri2S4__x4!s4$Si2T4__x5!s4$Ti2U4__x6!s4$U!s+$<!#De7Q1!#U$$j!#cZ%!#8n$f!#Z<3!#I@,4f!sB0O!#zm+2!#zm23f4O2O2f6O!#~\1!$%b/7O2S5UQ!$d4$!$,}$5V!#Kk+5!#l:$5W!#bx&!s9$EO3S5X!sp'd!t1%Gf6!$5B/Gf8!$C\+]!$[T'GQ1O!sW-T!u9-9!t$&Y!sL$Kf;!#HI&!s_&5!$-k$j!#c]%!u8&9O2S5Z!u[/S5[!t-$Q5[Q!xn$2!#n@1!s+G!#nd&Q!s+$R!s+$S!s+$T!s+$U!#o&+8fifhO2fFfhfifkfgfnf7f=fBfJfRfVfbfcO?!#o6$!#o'$!#nx$!#nm$!#nb$!#nW$!#nL$!ud+!$,'$Gf4!u<&g01JPS5\!|]$pQ1nf5!x]'!#bb:Z!#a`35]O2S5^O2S5_!#J%$5`!zJ$!#o;Y!#[j%Q3_Q!#hY3Q!#hT$:Q!t>%a!#hGR!#en'Q!#h=$lQ1nQ47Q1jf7Q!u?%bO2S5cO2S5df!xi$e!#gt35c!tA,fjO2S5fO!#gtAn!#gt/Q3lfoO2Q!#gj$S5g!u],!#gh3Q3oQ3pQ!t\%!}{/!#g^-!#f#$kQ5!$,f$!#f#-lQ1j!u$0O!#f#8Q!#eS65hQ!#eA35e!#di%|Q!#e,3!sB'5f!sG&!#e$$Q!#d{C5i!#d{35hQ5i!#d{9!#dY,Q44Q!#dO;Q!#dJ$n!#dJ%o!~1/!~W$9!xd$O2S5k!#d:%nQ5kO2S5lQ3eQ5l!#d:'5mQ5kQ!#d5'!s5$!#d5,5kO4fm!#d5PQ!#d0$!#d#:t!#d#,4?!#\R7!#bR6!#bM6S5n!#bP^5mfmO4!uZ%k!#a=4!#b>]lfkO4S5oQ5c!#cT8!#bAj!#b,-4Bfq!#av$q!#av8!#ap^S5p!wq?!#anF!#a#+j!#a#Ah!#a#0!#qE,S5q!#a#+g!#<3&S5r!#|8FV1z!s3$VQ!#8j%eQ!#8&%!vr$!#8#u!$A7-S5s!#7o]!#:g%=!#8q%t!u,%!#8&$uO2S5vO2S5w!#8&$x!#8&4v!#8&2y!#8&9!#7\Gw!#7\Gv!#7\9v!#7\Yz!#7\5x!#7\=!sB&5y!#7\R{!#7\4zQ5{!#7\m5j!xB,?!xB$!x?/|O2S5}!#7`+}O2S5~!zn$~!#7`'60Q5}!#7`+!s5$!#7`-}!#7`'!#5|`60!#5|$}!#5|e5oQ5v!#5h9!#3gh!~hG!~c&1jQ5`!w8$!yJ$eQ1nf6!wR-10g01JnS61Q1nf7!s@/!%$-'O!#In$62O!%4z%!$+|$!}[$63!#K-+3pQ6!$M>'3e!s3,!$E$+1KOS64!s@'!#ki&OO2S65!#J0&6!tu&9!t0&!sG'7!sW%6!#Kb&!sz+L6Q!sK&!sw$!t}$!#J~$!s4$3eQ!#ED%S68O2Q1GQ68!}>%!sj-]!sK'Q6!#KI%!zx&;!tU&9!t0&6!uD-MCQ!s>'!s\,!u3$<!s\&:!tG&;Q6:!s_'!vG$!s?'<!sZ&!#5D%S6=!s7$L!w,$jQ1jfq!#LO-j!#3U0S6>O!#MH&>Q6>O3S6?eS6@Q6?!#r151jfL!sc/AO2S6B!#rC+2LO!#r43N!sW/CO2S6D!#MZ0S6E!#r:2O!sZ/!#pl3S6G!#r=56FO2S6H!#pp0S6I!#r@%NO2S6J!#rC+O!tx1fPO2S6K!th3L!#rF/Q!tX5M!#rI5QO2S6N!tW3Op-0!#Th5!#jz8wQ4aO3Q4d!#i}&6P!sP&6P!#it-!#ih&!#ho/2O2S6Q!#i2'50f3!#i=&|f5!#i,,6R!#h{G3!#^EW58!#d9+S6S!#[<`GQ3=!#g$&>!y0+T!t,+U!sfA6T!t]0O7O8!#^BY!$HKW<!#f%/O6!#_,H!#j<$3?!#j?+!#\|$5]O2S6VO3O3S6WQ3FQ!#jf26O3S6XQ6TO3!#__'!#j?|!w],HO1S6YO2S6Z!w`+[!#d-:7O6S6\!#bkD!#j;V!ta&HO2S6]!#jF06^!uaX!sm%!#j;+6_Q5L!#dz0!{>W?!x,7!#om$6Q!xR%!x5/!t3;!{fF!#cS-1WO1S6`O2S6a!{y,7!#cPH!s+$Q!s+$!%=L$S!s+$T!s+$<i2W4__p!#>}$W!#5I8!#=A,f3O2S6b!$,<%!#=,,Q62Q!$Nk&!#>s+2!#;\%c!#>s'!sg%df4!#>d+!#bs16O2f7O2Q1aQ1!%:v,6!#aV$6e!%Dd$!s?,4!#d#/5!#U{%f6!#cv-6f6O2S6f!#bV$6`!#Mx$!#a'1!#a7N<!s+$W!$b3+dftO2Q1Gft!#d6%S6gQ1GfQ!vD$fQfvf8f9fFf=f>fMfUO;!#aJLi2X5heq_j!s5$Xi2Y1r!s1$Yi2Z1q!s1$Zi2[2H3!s2$[i2\2H!$QU$\i2]2H!$Qr$]i2^2H!$R7$^!s+$D!ve,7!wi,1!$nb$!v]/0O2S6hQ1Gf0!v]$S6iO2S6j!wO-!#@L%k!#@L-d!#L{2!t1'!$m{%!t1/1O2S6kQ1Gf1!wh&!sB'nfg!sj2nfi!#Oa,!yi$!%KP%6lff!xn$0!td0m!td/f!td;4O2S6mf3!tg1!s<$n!#eb$!tg%g01MiS6o!tl&j!#A4-p!to&l!to-!z;$q!to&qfiO2!#Cw%3e!sT$!tq$o!tq/h!tq2!#Hu'S6rO!#D/&5Q6rO3S6seS6tQ6s!#Dt+3p!s~,p!s~/i!#D}2u!#Nf26v!t-+7Q6vO3S6weS6xQ6w!#E78K!su/yO2S6z!#E7+6AO!#E702LO2S6{!#C>2|!#E$/6C!#C?4}!#C?/!#Ej/!sF$~!#Df%MO2S70!#Df+N!tO1fOO2S71!tN272!#Df/P!tM473!tM1K!tM274!#69$!#6?81!#Dn=!$0F'_Q4b!$/m+75!$3g<s!s/'!$3p'o!s/'x!$2>,dO3S76O3S77O!$0q/78!t&&!s/,5!$0q2!#F#1!s+0!#Ef$f4!#F=%8O2S79O4S7:f2!#FW/7O2S7;!#FA-!$0q351f9!sT&9O2S7<O4f3!$0iO!#Fl\!#<M$iO2S7!#~>'7>!$$N_!$#5%!#>P$?!$0]$!#>I&!#|yG!th%!#AE$IO2S7!$-L&O8O8S7@!#DEZ!#CZ8;O6S7A!#BzGRO2S7BQ3=Q!#?j,!$'r`!$4D,5=!#B-%!$54/QO1S7CO2S7DO3S7E!$2d&7F!#Be56TO3Q7B!w76!tjV7D!$4i'!#Cu;3?!$6t$!$4K&!tFK!#ENU7?!ym$:!t1+!x=9<O6S7G!#HqEB!#I;v!$8=$3GO4S7H!|\&I!#KnX6!#I3/!ue;=O6S7J!zFH!#IbV<!$4{1!tS9>O6S7K!tQF!#Q?85D!#PmT!{i$L!tl$<!z_-6!s@&M!#PW0!$-vP!#JL?Ui2_4__x7!s4$_i2`4__x8!s4$`i2a4__x9!s4$!$|n$<!#Jt$i2b4__p!$/d$bi2c4__p!$/d$c!#;}J!$Pf-6!#?X,7!#=v'f8!#=k0Q1Lf:Q1Gf9!#D}'4!ss$j!sj%!$+e0Q1nQ6mf:!#D%$4Q!%a364!#hu$!%'j2!#DX$f:f7O2f>O2!#L>1:O2!sE$!#ME%!#rq+7!#e=$7O!sW$F!%SS,P!%Rl$!sL$;!sL&P!#Mu'S7Q!#EO%9!v#/R!#EO%:!s;/S!%b/$!#LX=!s+A!$//H_!s+$`!s+$a!#M6-!s+$b!s+$c!$wW$xQ1T!vA,dfs!v<%s!#ML&7T!x<$5ftfsO2S7UQ6!%Go$Q16f>O2S7Vf>fq!#c5+P!ue/WO2S7XfPfxQ7Uf?fufsf4f9f:fGfHfLfTflfoOF!{W$!#N9Id5heq_!#M{$di2e6heq_j!#Ms$eQ!#HF$!#GD46zQ6|Q6}Q6~Q70Q72Q73Q!#DS,!{N<!$U^&ND!#CY&!$Q\'l!#bQ3!$PR0!$N7'bO!$M8+!#Dm+d!#Dd3x!sQ+Q4e!wD%Y!#D?&Y!#c<=!#D;68Q51O4f2!#CA+!#Co14|f8Q7;O4f3Q7:!$MKb!$Jz-!#>o&DO2S7Z!#Y|$!#<y|!#Ch$7B!#8eA:O6S7[!#AXm!u[&?O2S7\Q!#AB,]!#AB+6X!#A7l]Q!$PP:6TQ3!#A&'!w1b5AQ7AO7S7^!#?xZH!#`W^!#?H'7G!#?,0!#<wD7LQ56O3Q58Q!#iN'!#<Uj!#<M$!#<E$!#<7-!#</$!#;vE4Q10f1Q5b!#Wn-7O2S7_!#M}$`!#;S/5!#Uy-!sM$a!#;b3df8!#;3$!$EM&6!s[/8!#YI2!$EM,5!%G:$!#;w'2!#;i38O2!%us$aQ!$D[$5X!%m=&8!#:t%!#>2/bf7!#<u$!#:d{!#:^/f0Q7TQ1GfP!#Yy$7cQ1Gf>Q6`O2!#Ya/x!v1/q!#Ya17d!#Ya+f>fqfPfxfrf?fuf7f9f:fAfLfTOA!#:;L!#:2$!#:$$O4i2f3Hj!#fG$fi2g2Hq!s2$g!$yt$n2!%Bo,!s/&!#_G+f!x\11n!$3f-f2O2S7e!wU%7e!$mj$Q6l!{s$\!$2K$O1S7fQ1yQ3^!$2M,!#=;%!#fv%O2S7gQ1OO4O2Q7f!$3cbf4!$3=Oq!#WO$hf!wS$i!$2l2f8!wr/jfoO2S7!%+hCs!$Cr3t!$Cr'!$39D!t[%!wA/!$394p!|j&!$38-qQ!$L6$!t~,lO!$3:M7m!$3:47i!$3:<!sB'7k!$3:O0S7n!$3:37mQ7n!$3:hs!#Hp%5fsf:O2S7oQ3eQ7o!$2k'7pf:!$2j+7pf:!$2i+f:O4fr!$CJoy!$CJl!$4I^7pfrO4!uV$p!$3X30!$CF]qfpO4f8O4fn!s~5!$CByv!$CB$v!$CBt!$C?lo!$C?Am!$C?0!%1',!$C<+l!#;^$O!$7?&!$C9?h1o!s3$hQ7g!$77$O0S7q!#6g%4O2S7r!#lz&nQ3ff5O2S7sO!%GJ+7sO3S7teQ7t!sO&6;O!#mm,;O3S7ueQ7u!sE&5u!sE+7Q5uO3S7veQ7vQ!$3@46BQ6EQ6GQ6IQ6JQ6LQ6MQ!$/t1!#Jz%!#Jv2!#Jj%1Q6QO4S7w!#J@C!#csO4O6S7x!$-N^!$m0'7y!#E5D!#dW,S7zO7S7{O7S7|!#_av6T!$%k07}!$%kXT!$%k07~!vj;5O6S80O7O7S81!uH,!vy\!#LR%<Q3?O3S8!$eL&!saA82Q!$q60!#HFO!#Gz%S83!#Gt0Lf2Q6jO2S84!}|-!#Y|$85!#?m&!s9$EO3S86!$dY$S87!#H9'!}@&!s<$!$?$%88!$%e/!#Eq9!#EM%S89f0Q6g!t8&F!#z@+@O2f?O2O3fvf?f>fUO6!#D^QX!#Dd-i2i5heq_!s5%iO!#Hg1!#CG%7rO2S8!#]^$Q8:g01P\S8!&?P$7qf5!#3I&q!#3&'2Q6qO3S8<eQ8<!sE'=!sE+6Q6=O3S8=eQ8=!#zT1f>!$+b$8>!#z3,8?!sb+8Q8!y9$@eQ8@!$A-/r!#HL-k!#HL18A!sh+?Q8AO3S8BeQ8B!#zf'Q1Of9O2S8C!%440Q1O!&E>&!$@v/Q!&Q>$O!%3|@Q1Of<O2S8D!%3wE8D!st0!sK$!#|`36F!tn/7W!tg22OO2S8E!tc@fR!v7/!%4;EQ8FO2S8G!tk3k!$A4&8H!#|_+R!t`1fSO2S8I!#|_18J!#|_/T!#|_38K!$BG5TO2S8!%5j1S8M!#9Q?!#9<D!#79D!#59D!#8_H!#4Ya!u^084Q!#3x,!#3r$NQ1Gf2!#3oM!$4--w!#?r$w!#e`&8O!|>&I!#4,+CO2S8PfBO2O3fyfBfAfX!#40Ni2j!%^;%!$3p$ji2k!s7&4!s7$k!#4R4!#4I92_!#4>$2_Q!#49%6o!sI'i!}\06O2S8!zd$RO2S8SQ1GQ8R!s\$S8T!~u'Q8;Q1oQ8R!z&&!s\$UO2O3Q6oQ8SQ8Tg01R>!t%'!|O,V!tb+8Q!#BU+47f7O2S8W!#3~'3Q8WO3S8XeS8YQ8X!$1z+!#5B%S8Z!sS+7Q8ZO3S8[eS8\Q8[!#Bf&|!sH+9Q5|O3S8]eS8^Q8]!#5b/s!#5b-l!#5b2_!sk+@Q8_O3S8`eS8aQ8`!~2&:O2S8bQ2tQ20!~'0<!yp3S8c!~$0=!~$5d!~$6=O2S8e!~$3f!#5:%8DO2S8g!#7,2=!#7,9>!#7,4S8h!#705?O2S8i!tp5j!#5I6i!#732S8k!#8|&!#Sp'!tp,!#T'+!tn$8VO2S8l!#7+<!wb&!#6z>8V!#8\C1jfT!xH/mO2S8n!$TO,R!vP4fV!sW/oO2S8p!v[3q!#9$2W!sZ/r!v`5s!v`7rO2S8t!vc3u!yz&!v?$v!#9-+!#:h1!&#E$!te1w!z%0Y!tU5x!z%6YO2S8y!tT3z!#KJ4!#KD$!#8|+!#F4A58g01ReS8{Q10Q7=g01SHS8|!vE%!#j6+!#828Q8lf0!#67L!#6+$!#5y$i2l!#62%5!s7$li2m!s7&!#71$mi2n!s7&!%nw$ni2o!s7&!tS%o!s+$!#6e5Q!#4H$!#3y$!#3]$!~v%8bQ8cQ8dQ8fQ8gQ8hQ8jQ8k!zQ6!#>j$}!#}H/S!yU/~!zQ2!zs$90!x[291!zB02R!x\492!z362RO2S93!x]294!z3&TO2S95!z3,U!z32V!z3496!z30W!tU5!%N|6W!#3C398!#k~2!#@8T!#?c:!#R3;80Q7z!$/GF!#Q'9!#PV<!#P%<6O6S99!#p]M5Q3=Q!#OY'!#AOWB!#o~7Lf2Q1Lf3Q6!$F5%aQ!#O#$86f5!s8%!#?6+88!#AiH!s+$b!#Ao-z!so$fz!#Ao&9:!ys&EO2S9;!#<X%L!#A|+FO2fEO2O3S9<f|fEfDf[O!}`%!~kT!s+$l!s+$m!s+$!#Ar65!~5`8}Q91Q92Q94Q95Q96Q97Q!{5'!w2'!#Zr;!$CU,3O2S9=!#~b-S9>f1!s5/?!{iZ80!#HNF56!#X$&9@!{z\!%G_<5FQ!{_%S9A!t'+9@!#x\U!#Ig6!{8%3Q1Gf!&/5$9BO!$2l,3!#WH$9C!#WH+3!#WH$9D!{T%S9EQ1Gf2f3!{PBR!{V/f0Q!{7&!|7&!#BX-!{W&FO2f|Q8;Q9Ff@!{2~12iO4!%$6%!#Hz,!t[%Q8QO2S9GO2S9HO!%$L$!u}$!%@n$!u+-7!u+%IQ2c!$\4$012V!|1w!{}73!#?HI!#^P'82O3Q3F!#b\+!ybA!un+!v4&!ui%0O!&Io$3!x[%f0fEO!$Zs$!wlx!tP&9Gf6O3!#K_&i!#K<&!wP$iO3S9JQ9J!t|08CO2S9Kf9O3g01SfS9L!#iX$TDS9MQ1ig01TcS9NQ1OQ!s+$f:O2S9OO2S9PO2S9QQ9QQ!sQ$!s@%Rg01UBS9S!|R%!uv$5!|a+!s5%f0Q!sx/;!y6%TO1i2p1f!vv$p!sz%O1S9UQ9U!uJ'!sv'9UO2O6Q!t4'Q9UQ9Pf:f0O6O!%HZ$\!s+$]f0!w>&!s0-!vL'HQ8U!vM+9I!vM+9IQ9!&d-'!{008!tx%VQ9V!sF29KO2!#?r%9O2S9WO3Q!vj'U_S9X!uF%Q!vX%YQ9!|K$ZQ9ZQ9XQ9YQ9RO2Q!vTD!sj%TO2O1!vE'XQ9YO1S9[Q9[!vE4[!vE2[!wt$R!vFJ8;g01V>Q8Q!}dx83Q89!#5F$!#=/,!#e7R!#4{N2O6O!#XG$!$d~-!#Wk%f0O2S9\!$dc$8;O2S9]O!#WT/f0Q2[O!&Np2!&+d%Gf1!#Xh&!sY/!#Y0$O!&N#\!$&C?pf7O2S9^f6O2S9_!$&C3!&Lb-9`fnO2S9aO!$&CAr!$&C3s!$&CM!t[%!#TO-!$&C-2ef6Q3qO2Q3\fo!#8i$!$&J/pQ2aO!$&;M9b!$&;49_Q3gf!&J`%9c!$&E99_Q!sB$9a!$&EQ9d!$&E39bQ9d!$&Ehrf9Q1jQ15fr!#3Q$!xZ$9ef8O2S9f!#FF$gf9!$&H+9gf9!$6^$O1O3f9O4fq!$&Hox!$&H~!$&HL9gfqO4!uV$o!$&HopfoO4f7!%9b&!$&H~!$&H'u!$&H$u!$&H~!$&H,!$%w-q!$%wAo!$%w0!%NX,!$%w+nO!$%wK!#Nz+if!&_T'!#6$54!#<-%!{N$hO2O3fcf6O1!#k;'Q15fo!#5@$iO2Q18Q9i!#h['4Q9^f6!#g6+1nfq!u/,f;O2S9jO!#fm+9jO3S9keQ9k!#g?+1nfB!$qr,9l!sW+;Q9lO3S9meQ9m!#vA2C!#vA$9n!#vA,9o!sb+=Q9oO3S9peQ9p!#g]/w!#g]-pO!#g]09!#x-+DQ9qO3S9reQ9rQ2xQ2yQ2zQ2|!#<V0nQ8qQ8sQ8uQ8vQ8wQ8xQ8z!#XSx!$KT@=!$'F/Q7xO7S9s!#rVN!#aDC!t,,!$#mW9t!#Wc1Q9\f2O2S9uQ87!$]9%!#~~J9v!#WG-|!{K%|!#WG'wQ1GfC!zi$f~fCf?f]!#@u_!#@i6!$JW+Q9_!|+&_f6!|'%1Q7hf7!|'0r!|'-<O2S9x!z++8Q9xO3S9yeQ9y!|',!{E&S9z!sP+<Q9zO3S9{eQ9{!{|3D!$zI29!#p[+>Q9|O3S9}eQ9}!s_&7d!sE+EQ7dO3S9~eQ9!$xw&?!#lm$2@!#aw%2!$z31!#am/B!&1hEBO2S:0O!#laB2R!#n6-8!~5$!#n1$t!tO=Q1jfX!~&-:1!#~4E:1O!$#v3k!#cd%S:!&4o,X!tR,y!#dm1:3!u~0Z!#dm3:4!v%6Z!tG3S:5!#3=a!~LQI!#}6c!}m%85Q!&\13!}o>!}l/}!}l%}!}l':6Q1GfD!}l$p+01@fDf@f^!}ow4!{e$h!#c8$f7!$K1%!#GB%e!s2+O3Q9f!#Pa$WjQ7of9!~00t!z-/7f>O2S:8!|a+:Q:8O3S:9eS::Q:9!#;;/E!#;;,:!$?@+>Q:;O3S:<eS:=Q:<!~@3F!~@3:!%Kt+@Q:>O3S:?eS:@Q:?!#;>/z!#;>-s!#;>1:!$2Y+GQ:AO3S:BeS:CQ:!$2\%fAO2S:D!~l$E!#me/CO2S:!$0[1S:F!{y0!$283S:!%Ku5f!$2:3S:H!#q46rO2S:I!#3#+:!#z2+!#p0%YO!#oJ2:J!#322Z!uv/K!tp5L!#356K!tq5M!v@&YO2S:N!#38+Z!tc1!&^q$!tb1O!vD0\!tR5P!vD6\!tQ5Q!#q'yyQ7x!#gkD!#3[,7yO8S:R!#3^a1LQ6hf2O2Q87Q8N!vL'S!#3_Kp+01!'Ky$!s0$!#3e'!$pG%p+01AfGO2S:U!#3r'BQ:Uf@f`!#3srQ!~Y%!~'%!}M%!|f%:DQ:FQ:GQ!{K2:IQ:JQ:LQ:MQ:NQ:OQ:PQ:QQ9tQ9vf0Q:TQ1GfF!u/,fFfB!u-uO4!#Z4$7oO2!#Vn'f1!#Ur%S:V!#X@+;!#@f,r!#V8$Q2dQ3LQ2d!'0X$4!s6$!sk'!&ZA':W!sk,!&xi,S:Xfs!sn%f0O3Q2d!sh34!#Yl3!&xr,S:Yfu!se-!#[Lgf5!#Z]>~!#Z]2!z@'!#Z`J15f|!#6I$ZfBO!#Zi>B!#Zi'{fCO!#Zi2|Q4HO!#ZiM:[!#Zi3f9Q3gfB!#Zh$:\!#Zh8f9Q!sA$!wC%!&Pt,fz!t:%!#ZzM:]!#Zz3:[Q:]!#Zzh~f!&o#$5f~fEO2S:^f;O2O3S:_fE!#Zo+:_fEO2fD!#Zo%EO4f}!#Zonp+01E!#Zr+S:`!#ZuwS:a!#ZxI:_f}O4!u_${O4O2S:b!#Z{k|f{O4fCO4fy!#Z{~!#Z{-p+01BO2!s0'!#[%8S:c!#[+~f}!#[+A{!#[+0{!#[+6!|N$!#:M$dO!$^$Eq2CXpB112qf1!#5}23!#6g'e!#6$+!'nj-:fft!~~%S:gQ3MO3g01XJS:h!#61X!z8H46f{!'\&%5f{!#Oz$!#\q$:jO3S:kfzO4S:l!xM,1n!&^#/:mfyO2Q:mfy!#3Q2nO4fx!}n%!w],|!w]Bz!w]1z!w]7y!w],o!w]CQ46fw!'fX%5fwf>!'>~$O3S:pQ:h!vfnzfA!t4&z!#Hp$qf7O2S:rO3S:sfyO4!vc0!'kG-:tfxO2Q:tfx!vc3uO4fw!vc%!#3QHs!'v`0!w?+{!sA$!w@-!#wg'5!s[%!$[z$!#bN%!wW,y!wW1y!wW7x!wS%vO!#d?=fv!w57!w+Tyf@!w+&yf@O2S:wf6O2S:xO3S:yfxO4S:z!w/0@!w//{fwO2Q:{fw!w/3|O4fv!w/@:z!vu6zQ:yfx!vu:yfxO2S:}!vx7xfx!vx+xQ!$||$!vx/S:~!v{%w!v{$;0!v{7!u_,!#BF$S;1!s0$!uS2;2!wB-!w9Tx!'m9%5fxf?O2S;3f5O2S;4O3S;5fw!{?2!'=?-;6fvO2S;7Q;6!$o|2S;8O4S;9fu!w<7;9!w/2yQ;5fwQ;8!w07!tU$2S;!+,4$O1S;;!w30wfwO3S;<!s5'!#hK%!w6,S;=O2S;>Q1GQ;8!u'%!ub$@O2S;A!w@,ftQ6o!v`P:pfvO4Q;2O4ftO4O2S;BQ;B!uO+x!sH$Q;2ft!yY6pfv!}P9vfv!yV+vQ1jfv!}P4Q;2!y'%CO2S;D!#D;$LQ1uQ;BO2Q3Y!yL+E!'0~$!s6&Q1GfuQ:YO2Q;1O3S;FQ;7Q!'1K&!|L$O2S;GQ1GfwQ:{O2S;H!tk$8Q1n!#7Z-S;I!y2%f1!#8q6;J!tv&J!#7z$f1!t-$t!|E$;K!#ZB+:!#XC$;LO2S;M!ul&8Q;LO3S;NeS;OQ;N!#[T/}!#G,,GO2S;PO2S;Q!sa&CQ;PO3S;ReS;SQ;R!#[T/N!#o5$;T!#[W$;UO2S;V!s`&GQ;UO3S;WeS;XQ;W!#[Z2O!sc&Y!#[],;ZO2S;[!sh&IQ;ZO3S;\eS;]Q;\!#[`-p+01D!#[c-|O!#[c0;!t'$_!sq&PQ;^O3S;`eS;aQ;!$X]&JO2S;b!#XL+!'io%!#W\'!vd$c!#XO1;d!#XO/M!#XO3;e!#XO5MO2S;f!#XR1;g!$UQ8`!u?/hO2S;i!$N5/a!sF/j!u'1Q3WO2S;k!u+3l!#\92!&J,,S;m!u<5n!#\95;mO2S;o!u=3p!vn&bO2S;q!vn,c!vn2dO2S;r!th3s!vn0e!tX5t!vn6eO2S;u!tW3v!%;D2!$F;8!&&33!$F#';wO4!#u?wL!$E~0;x!$>dA6!%?#0!$FSZ!%{l<6_Q!$O42!uNY58Q7M!$w~G7MQ3=!uK,S;y!#w:Q!%AI-!&^<4!%:R&!&o{-;zf!s,${Q18!'3&$O!$H&,4Q!'k504Q1EO3!$PR&LQ18Q4BQ1nf3!sy/!#w]$Q;|!$xo$!{3/!#`u3!%?:-<!#`{1IO2S;}!#`~%I!#`~&;~p+01Kp+01HfP!sA$fQfi!$HJ_!#^h5i2r5heq_x!s5$r!vq$Df0O1Q1GfxQ:tO2S<0Q!#8~$!#8I$!#7m$!#71$!#6D$;bQ;dQ;eQ!#4w1;iQ;lQ;nQ;pQ;qQ;sQ;tQ!}S$!s%2!x/1!s%1!%oM2\!%ow,dO3S<1!%nv&<!&{Z4r!%oh,!%pL,<3!sP&!s/,2!%oHN|f4!s1&7<f9!#3>,<4!%RC$!%-n/9Q7;O4S<5!%oD8!sd-6!&7@+!sb,9O4S<7!%oR]!%nrn9!%nrZ5!$&\0!t^^56!%ca+7Z!%RD$<8!ta4!t$8g01XdS<!t,6!#675g01YHS<:!%er7<:!tt8<:!ul'!%nd'IO1O2S<;!&8C1S<<!t#X<8Q3F!#99+O6O7g01Yh!sY7O5S<=!%gg-!#:hl!y+%<!&~G&S<>Q7AO!%YIw!#;{$7Z!#9SHZ!z+$6!#;xK!#sF:G!v5^!xk&@O2S<!$4C+!%nI{!'#O$!#<?'Q!%n-G!t6W!'%7$9!wO+!$gH8?O6S<!$_gy!tA:@O6S<AO7O7S<!%tkC!%py97}!|8/!#A;[!#Cc+<C!#4wG!sV,D!%qF6!%[qq!%q0/!s+$!'^$$ci2s4__p!&y^$si2t4__p!$Tb$t!#=HP!$z<+\!#Io&f7!#Id1<!$c2$Q7!$AZ%!#fx-:!#fx&<F!#fx%7R!%NV%!'gl$Q1LQ20!+Qd'GQ5s!&xQ$8f;!#C<'f?!sM&@!#CM'Gf;f8O2!#tS$!%,D-f;O2S<G!+B3$aQ7P!#D:+;!$e;$<HfFO2O2S<IQ7Q!#DC%!%pM$!s~%!%pV`!#DbB!%p\S!s+$s!s+$tf0Q;~Q1Gfe!#TO$<J!$#1+J!#EX&<KQ;!#Wq%S!&<q$<!uy'Z!$oA+TO2fSO2O3S<MQ18fFf!sw$NfFfPfS!#P+%1jfe!#GO,<!sI$Pfep+01KQ<!#FR$!#FP$4f>fBfHfQfRf]fafip+01EOI!{G$!#Fck!s+$!#FZ,n200212E!#YQ%11000!s'$i2u2b!$}M$u!s+$E!#ZD+!#[u,S<QQ;2O2Q;C!%3^%!#_U-uO5S<RQ;A!s@$UQ;5O!+]T2Q;5O2S<S!+Tn$<!+0I-6!%6g$8!sr$!z0%U!sB&;!'%&$S<V!s7$`!#`T&<!'%w$!#L<&y!#L<1y!{$$Q8!'&_$<X!#gt0!+3;0:!'yx%:}!+320vQ1!%{20z!#i:%<Y!+6q<S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2g01ZLfxf?Q;4fl!#\?+;3f>O2S<`!tK+5Q<`O3S<aeS<bQ<a!#]N+;IfDO2S<c!sR+@Q<cO3S<deS<eQ<d!#]?/K!$9m,<f!sZ+DQ<fO3S<geS<hQ<g!#]92L!#]9$<i!#]9,<!$OB+FQ<jO3S<keS<lQ<k!#]62A!#]6-y!#]61<m!sn+MQ<mO3S<neS<oQ<n!#YC%GO2S<p!#YC+HO!#YC0!}s$q!#6]2r!#YC/J!#YC3<!%1H5fJO2S<!%1G2<u!$E{6`O2S<v!#\|/^!uM/w!tt1Q1jf_!sF/x!#6,2S<!'~y/Q;h!u&5!'~z5Q;hO2S<!'~{2<|!v\&!|>$!%-'+!'qG$!v\-a!tV5~!vY0b!tU4=0!vY6bO2S=1!tT2=2!#<#4!#<&>!#Qt2_!%}q,dO3S=!#Qw'=4!sS&!s/+!s\,sQ!sN-!&Cm&=!&B`I!#Q,%2!s<079!&a]/=6f8!&BQ=!sZ&;!sK/f4!s2-3!#R\+!sn0O4S=7!#RBB!#NzIQ!#NuS!&9J%O6S=8!#NWW!&6?%>!s2$PO2S=!#S3$Q3FQ!&BE+6S=:O7Q<=O6S=;!#Rge!%\d+=<!#OO|!#E|+==Q7[O7S=>!#MpZ!'E@D!#czP!#O$=!t6?=9Q58!w`,S=?O7S=!&G$Z7J!#P>d>Q1WO1O2S=A!tc+BQ7KO7O7S=C!thZ6[Q<!sq$D!#NOY!#gc?!#N4%=E!#MQ_!%`t/?!&i$$=F!u{+!x8CF!yH2!#MX~!#MR6!s+$s!s+$ti2v4__p!&@R$v!#8OP!#Lw'!$E8'9`f4O2O1S=H!#Lk'G!+Aq%1LQ6bf:O2S=IQ1Lf<Q18f!$#R$=!+\<$f>!#M&$8O2S=KO2S=LQ1Lf@Q!#M0$AO2S=MO2S=NQ1LQ<GfCO2S=OQ1aQ!,+_%c!%1z%=P!#Ew'Q1jf8f9O2S=!+TL%=Q!%^A$!#L[O!#;m&!&&Y_!s+$!#L[/!s+$v!#k%1FO!$L~&F!#j~&=RQ1Gfb!#D;$=SQ1GfP!#Lf$=T!#Bo%W!#Lf+QO2fPO2O3S=U!s}$n!ss&!#@`'=Vf!vh$W!vC'5p+01G!s;%XO2S=YQ18fCfLO2S=ZfMfPfbp+01Ep+01HQ8;fCQ=Xf?fBfEfFfNfOf^ffOG!zh$!#LyqO5Q6oQ<TQ<_!%6,&VQ10fxO!%5n0[!%5T&S=[fhQ<Sg01\3S=\!#I-%O3O6!sp$UQ<^Q!#Hk$!#HE$!#Go$!#G6$!#FL$<pQ<rQ<sQ!#E#1<vQ<yQ<zQ<|Q<}Q<~Q=0Q!#Ap3!|;6!%?7>!s+0|!#?d-S=]!#x8-!%?T/=^f!#AE86Q52O4!'ej0S=_!#xpY<CQ!'ZGF!#@x{!#6q%!#9j$JO2S=`!#hj2=a!#A9c1!{[$b!#kf$=cQ3F!#ap+O6S=d!#A<'e!#@E|=`!#9:'f!#ar:9O6S=gO7S=h!#>:Z[!#:>AbQ58!ut,S=iO7S=j!#dNv7!#<}%k!uA[yQ!&[$F!u$;!'``I!'`U$!#F8,lO8S=m!#?%B!%jdE!#eW/=nO7S=o!#>Jq!#>><!#=|DLQ18Q!$#s$!%3|$!#d$06!$Zy3!+_=-=p!#>J$!#>G%S=qQ7`Q1Lf;Q18f7f6O2S=rO!&zy,6e!%dC&!#\K&5O2S=sf!%v--1EO3S=!#S#$Kf7O2S=u!#=6$Q1LQ7_!t'%8O2S=v!#=zQ!#=tH!#=h;f0Q18p+01F!#aM$2S=wQ=RQ=WQ=ZQ1G!$A=/!+w1-=x!sW&Q!s0&!$;N1=y!sF&fCfM!#<s,!s>%Ff>f?fEfNfffrp+01@O!#<P$!#<tqQ6oQ<VQ<]!#<$~!#ELF0!$%n<l!$%n/=z!&sf6y!sE+{!#Vl&!s/+z!s/4!sJ7!#WA1!$&aF!#W?&!#VW-9!#=n/<6!&U{69Q<4O4f3Q<5!$&1F!&ox[7!'p^G!#;X+7S=!%y^C!#;p[=f!#7|H!#R9;=i!sd]K!#=V]!#~3'S=}!#Q|%~!$#Ky!%[H0Q<!$$[\5A!#?Q:AO6S>0!#{`[!%eEVBO6S>1!$>9G!'z_D!#|#9I!&mzJ!{[&!'{z'>2!#TX2!#T^ua!#=LAB012t!s+$vi2w4__p!&n0$w!#6GV<E!&m-'1!$=n$!#=z+!#zm-5!#zm4=O!#zU&8f;!%&l%1LfA!sE&BO!#ze-7!$kv$!#Te%F!#>3%!#Tb&H!sR%Gf<!#s8$>3Q7QQ26!#TOU!#=kZ!#zDS!s+$v!s+$wf0Q=RQ=S!#zF+!#Tk$O2S>4Q=1O2Q=TQ=U!#>H&8Q=VQ=yO2S>5fCfMfPQ;k!#Se/>4Q=yf4!#=p'OfZf^fffnp+01BOL!yv$!#=vvWQ<!#Sg$8f!#Sf$!#Sv%5f!$E%$>!+tO$4!#Sx%6O3S>!#\&$VS>8f^f1!$TD,qf@O2S>9!#CD'7Q>9O3S>:eS>;Q>:!$TA/|!#AH+f!vY$<!s^+BQ><O3S>=eS>>Q>=!#u}/M!#uF$>?!#Xk$>@!s]+FQ>@O3S>AeS>BQ>A!#v$/!$Tn%!#uv$>!&sh+HQ>CO3S>DeS>EQ>D!#uv2C!#uv-{!#uv1>F!sn+OQ>FO3S>GeS>HQ>G!#r@%IO2S>!%/7+!,;N$!#r@,KO2S>J!#rC1>K!#rC/L!#rC3>!%/$0!$Tl/!sF$M!#ul5<xO2S>!%/,+Q;h!t[1Q;jO2S>O!t\3P!#uQ/3!%y;4>Q!t]1k!t]3R!v+&aO2S>S!v+,b!v+2cO2S>T!tN3U!v+0d!tM5V!tM1r!tM3W!#5s>!#ZG2!#Y/D=n!#AA~5LO7S>X!sg[g!#ADG!#TkW[O7O7S>Y!t'+=n!#Qo{!#:l>8!%sI%>ZQ=q!#Ol$f8O2S>[!#:|$=rO2S>\!#Pw/<O2O2S>]Q18f5f6!#P8E!#P+U!#fV1!,Jy$!#80$!#fV%>^!#ev+H!#3O-_fOO2S>`Q18fEfNO2S>afEfO!#9T'J!sY$f?f>fAfGfPfhO!#8Y$!#eSr2!$ra%1O2g01]]S>bfzfAf1Q:rQ!#7m$!#7;$!#6b$!#63$!#5I$>IQ>KQ>LQ!#4-1>NQ>PQ>QQ>RQ>SQ>UQ>VQ!}L-!#@DA!s%+!#OD2!&~I'!+OC'!s%%qO1S>cO1S>dO1S>eO2S>fO3S>!+M}4!s`$>dO2S>h!'#6+!+On0>cO2S>iO3S>j!$$U+!$%<5!s/%!+Tf'bQ76O3S>k!#P>$S>l!s,%m!#Qi+>!+Rh&!s/8!$TbM!s+$!&$7$;O2S>of<!$$b0!#gy-!#QT$;f4Q7<O4S>p!$Ti6<!s{0<O2S>q!$%H-S>rO4!sL+!#hZ&5!sV&:O2S>s!$%n$!'$y_<?!'?2,!s+$7\!'@|+7B!v7$!$Td,S>t!#69C!#I{BF!'8i0:!#gL$>uQ7Z!t6-v!t6`!$d&$!';g,!srA!#k5M!#j<Y7L!uo$!$+9+!#ix&>w!#:k\7KO7S>x!sgZ<@!#e$G!#f#'>y!#T+x<!'c?67ZO3Q=b!'c4C!#lvFb!u8+z!#krC!'Jb0O7S>{!zG`7BQ!'H{2>Q7!'He1S>|!vww!$Sy$!$-c+>}!#XUF!+V2->~!|HDB!u0w!'F^$7\!u0'?0Q!#Y10!,9mW!$^:1S?1!#W$~!#W$&i2x5__x1!#Gv$xi2y!s5$!&%J$yi2z!s5$!$Fu$z!#C25B!'EaN!s%,4!#lO%jQ1jf4Q!'0D0O3S?!#Mq&1Q1nQ;|!'E5$S?3Q=J!#nY2>!#nY0;|!%wf%!#Wi,=!,ut%fB!#D2$!-%u+!t3$>!$&,+?O2S?4f@!%,E&2@Q1Gf@!'ip'!sX,!$JT09!sz%!#Xy$!u?/!'lp'!#PU%>O2Q!,zQ$!$K|$?6!$TF+<HfG!#o{-Of>O2f!&/u'f;f<O3!%_}:!s+Y!#Y%Zx!s+$y!s+$z!#G44!s+$!'F7$p+01M!'F:$>^Q>`Q>afEfRfSfY!#o9$d!#Ff'Mp!$SF&Jf?fOf9f<!#Fq'Qf[f`fhp+01AOK!{Y$!$,QsO6i2{3Hk!-5W${i2|2!s2&|Q<WeQ6oQ<XQ<[fX!%5[%<ZfT!#Y,+xfwO2S?7!s5$!,\D2U!xf%U!xf&!sG,93!$Pv$8f!&4p%fU!z%0!$QW&<Y!sj%!$QF5V!&a8,!t=&T!t=%T!t=50Q?!+2>%?7Q8L!zC%8!t;&u!{>3y!%9'$!sv%!{>/9O2fPQ6oQ?8Q?9fLfKO4O4Q;:Q>bfxf?fwQ;4!#sEv!#3L+!#Tl2!&Gj[!#9n@M!#~P/Q8!#jDE!&G+,!#7m$!&G+XS?:!#6S3!xT%nf!,b_-?;f0!'1W$Q9E!x8&2f3!#32<!~T7!%w$&?<!#cj$18!#yw%!%\~$!}M$FfMfNff!$}Ar!s+$rO5S?=O6!#JV$!s$'Q<R!}-$;;Q;@!|y&!|p&3Q>7!&<k%VS?>fsQ;:Q?=!$7^$;>Q;?g01_HS??Q;<Q;!#b$%!{6$3S?@!#zy|!#;10!$7uL50!$QC/?A!$7u:!$7r95Q6RO4S?B!'mN0!{{Z6\Q9!#Kc~!#KcK!$6`%6!#Kc3?!$JVC!#_1^!#HZB!$1F/?D!vHE!#^{,!&Ry$!#CVc!#BiRLf5Q!&SB$!#Ax05!$nU&?E!#A{%5sf2!#A{16ff8O2S?F!#sM%8f!'+-%Q>]Q1G!#_@i!#?+8!$0$'!#pS$!#4>'EQ=y!$/9+!#^Sy4O4O4i2}2ZR!s8$}!#4L,!%hSb!%P/;lfB!%XB+!%_@zA!%_@'A!%_@9?Gi2~4big0i302a0!%_N2~130i312d!'>?3O131i321pi332e!sE&32!sE'F133!%__332!%__&!%Z+D!#t^';4!w&'!wO`!%hJM}fD!%Q|%}fDO2S?Hf:O2S?IO3S?JfD!%hM$f4fC!%hE%DO4f|!%hErD!%hE,?K!%o,-f0Q4>i342z!w=10134133S?L!w@8!x03~131!w}60!w}:!zc{C!zc+C!&C$H~13!zL8!zAR1LQ12f~!%bCA|O!%]j/|!#Hn0!$&K${!#IF$O2!{:E!s-$!#IE$!#t~$!};$M!#Cz$Q;4f>O2!&Rp$?N!#@Os!yW'!#H$V!$exD!#s}V!'A_$!t$+=G!#GrW!#;P/G!'Zs$S?OQ1aQ!&g[$9D!$/7&!$[L&!'RL$2!#G]Ff0Q=Rp+01H!$X5$Bff!%}Kr!s+$rg01_bQ;3f>Q:0!xkq!&#l'!$\&$L!&#l'HfLfH!uG{!$DK~!$DK%!xg-!s%7!$sp1!s/8!#q?M!#HV%:!s6&>sf:!#HW-!#q5'=6!s?2!$sm9!sK-!$sm7!sO&<!,AX/?P!t'1!#IwD!#I9M<<Q!$rC'!#lGZ>!$C8a!#m,E!$n4+!,K?$?Q!#g\'!#jN_?QQ3F!#t0&6Q6TO3S?RO!#q}H!uH;KQ=?!sd\<@!#L1;B!$o$%!t$Z6[Q!$CW]!$ph?!$C<2!x?E!w'+!#j+~!$B-%!-0+$!$B4G!#3zV!#N:19!#N:'SQ!$op,!$W|&:O2S?T!,7,%f=Q18f2!#i5&4Q!%<t$of4f5!#i#%f@Q=KO!#ib&LQ20!&2m%!$B,$EO!$B,0!#h=%8f8Q1o!#i;&!#gaI!#O=N!#gm@!$o_J!$Ap$!$AV+YQ=ZfCQ8;!$n236KfL!$n2$EfFfG!$n2'!%<,wO5Q18Q3p!%7G%Q:0O2g01`NQ1nQ3pQ:w!$]+$!#`>+UQ:Ef?!$A5,!sH$S?V!xE+6Q?VO3S?WeS?XQ?W!$A5/!&,8,fEO2S?Y!s^+AQ?YO3S?ZeS?[Q?Z!t2,!%7K%S?\!sS+EQ?\O3S?]eS?^Q?]!$A'/!$A[%!$A'$?!'Fw+GQ?_O3S?`eS?aQ?`!$A'2B!$A'-!&8E$!up-b!sn+NQ?bO3S?ceS?dQ?c!$=}%HO2S?e!$=}+IO!$=}&<!&U<1S?f!$=s/!&H{4?g!$=s/>!,bp1S?h!$@y6wO2S?!%me,<x!tQ,!+SE2?j!%7A0j!tR5k!tR1O!tR3l!uo&`O2S?m!uo,a!tD+=!+S;2?n!uo0c!tC5o!tC1T!tC3p!#4Y/!&VR_!&INc9uQ!&I;Q!-ao$!s0$!$;c&?qQ1GfM!#F7'IfMfIfg!#F7y!}I%!|o%!|H%!{q%!{/%?eQ?fQ?gQ!yv2?iQ?jQ?kQ?lQ?mQ?nQ?oQ!wQ'!$E7H!#Cx$!'8J$!#D1,=]!$wo7!$Ecd!#f\~!#f\$!$,M$=A!$5~$?r!$3O1S?s!#EEI!#fj|A!$300?t!#fjO;x!#@<m!$FgK!$F^$>[Q>\!#ev$Q=p!$F9}!}5$!$Er%G!#8>-u!+a=%fDfMO2fDfNp!$o\&IQ6N!&LS$!#Px$NO2!sJ$>f@fFfOfg!#fNy5!ty$of?Q?UO2!s0%:E!#i@$!$Eyz!#DKK!s%'!$nu;[!$F?3\O3!,p;1?!,m_&!s/\!$nuU!#R[%4Q>r!%rH-!#Rh&=!#QY-w!#4V0!#t~;!s6%!$DD$=O2S?x!$op-!#Rh3>of7!t5/y!tD/O!%s,~!%s,K7D!%s,Z!+Fw'O!%s,c4Q!,'p%!#6z$`!+E#%!tt$!sB'<;O3S?z!#R:I!#8vN!%Jb^?Q!%JW'!,%p'!#x_,!$@\`!,#J46TQ=`O3Q56!+H=b==Q!%lgF!w~A:Q3FQ!wZL!#V0:A!#X2C58!v|,S?|!t9\>0!$AVX!$FW$!%2s'?}Q!$rFH!$1UW!+jx$]!vs+!$ss8CO6S?!$wGy!$FH%D!uf'@0!tT;DO6S@1!#Z3[!tTA=!%;1/S@2!uCY!sm$!+/0+@3!uC;EO6S@4!xFH!$G786^!+f@P=F!#`@$@!%wS$!+lB&S@6!#\D2!#\L~!s+$!-ec$zi355__x13pB0135!#Ci5B!#\gm!s%'!#R8'7!/Ok&6f:!#DI0!#AY%3Q:f!#AY$3!$d4$!#]T+!&\&':X!$GV14Q!'Y8$nQ1of5f?!&X5&Q1LQ=sf!&yJ+8Q1of7!$GR'fDQ18f@!t7'LfFQ1LQ2@!$FR-!sE%!#Uk$!$@>/@O2S@7!&E6$!#wD&?!$s{$@8!#~-&!s9$EO3S@9!/%E$Q@8!,5R,G!u&$jf<f=O2S@:f>!+2R$!#GZC!s+M!$GUk35!#HV4!s+$!#^x8>^Q1Gfd!#Zp$!$yq'Ip!$h8$S@;Q;rO2Q1GfR!+Sc$!vM%Y!$LG+SO2fR!wp$>`Q>a!#I/+IfOO2S@<!#I_$9Q1ifRO2S@=fOf!'\U+fd!#J4,@>O2S@?!$I0,JQ@;Q8;fNfEQ@<f4f>fAfFfGfIfPfQf\!$I1&DO!}D%!%uWs212Di361QpB2136O4Q1LQ?MQ?N!$zw+nQ:!&Vu$@@!s6$!$,I~!$,I-:_fEf4!&n=Y:`Q!$'v~!$'vtD!$'v'D!$3[9@A!$'y~p+01@!$'|A}!$'|0!&U8,S@B!$+#+|!$'}&S@C!$+&K46Q:yf@Q@@!#N-$!ve$!%W1,Q:sO2S@DQ=[!%WH/zO2Q=[fjQ@DQ=\fzfAQ:rO3O6!s]&46Q:sfA!{,$r!#6-$E!ty$=\!s?%!s5$6!uN%!sz&0O!/Rg$g01a<f1fBfzf0Q;MQ;NQ;QQ;RQ;VQ;WQ;[Q;\Q;_!&F1^Q1!#:>'!$NVj;xQ80O7S@F!#?HB!$N/,!t1Q7yQ!,MqF!%O$G9@!,J81Kf0f2Q3NQ3OO4S@!%^/$!$OfM!#?&%!#>^5LQ;{f3O2S@HQ9EQ1LQ8Nf7O2Q5XQ1GQ1Kf4!#;>&Q1LQ!,A{%!&2`$!#:}Q!${+38!#9q0IQ;~Q18!&NH$H!#f<$K!&NV,fup+01CO:!uh$!#fHr!{2y!#BqM!#[/1!$xt+!#Z~'!-H\,\!$y03!$yd'xO3Q76!#ZI,4eO2S@J!t/4f!sa3!$z[-!tC+[O3S@K!$zP3!sF+_!sZ,l!tZ4aO3Q!$zX&!t^2L!t^&!tg+@L!&P,P;Q?yO4f;!#\e37<O!,@373Q79!&PI5;Q!$yYg!$oh$7F!#TBJ!#V~K!+yM$T!#X=$<?!#V~K!$1CP!$x;]9!#Yu3@M!#W9Z>Q7J!#Sb[7K!vuD!%bB/@N!#VH|!$x83<?O3!$~9/@OQ!%NgG!t8B!+~a:59!,B,$!+~aP!t;@!,B/B6TQ6]!}o$!,B/i5A!%PrG!%OqW!#]?<!uz?6]Q3!-L`3!tnD!-K}Z>1!#YYD=Q!-JD7!{nE!,MR%[O2S@P!sh'!#XM=!#?\M!#XMR!#X8B!#X/V4Q!0$I%Q1j!-j,%!#Ux%6O2S@QO!$nE/!sV&1Q1nQ4Bf9!s:'!$6_-<!$xm04Bf6!$]p1!$'6$=O2S@R!,?,%f@Q18f4!+y8%!#V}'<!#SV+=!,?Y$!sh%7V!%Q{&8f=!$TT'Q1j!,@&$!u%-!$7_+=!$py/=Q!'a4$!uT1!#Xq/!to$S!%Rp2Q1LfHQ2!t&'2>Q1LfK!$yY%!-Hu%8f<!yH$!#XQg!#XWl!&N[D1GQ1Op+01NO2Q;}Q<JQ<L!#zH+!/iB-@TfPO2S@UQ<NfFfSfTfZp+01G!&Mt$H!sl$!#F8'KfPf9f<!&Mx'Vf\fafifqp+01BOM!|6$!#F&r1!/Im,0fCO3!#P#+5Q?Jf!u=$V!s6$LQ6h!$xa$!'pd$!|`$VS@W!$yd+}!sV%XQ@Wfqf1O1Q@VQ>bf}fDf1Q?I!$8H+?HfCO2S@!$8t+:Q@YO3S@ZeQ@Z!$9Q-p!'Rw$!$9T'IO2S@[!s^+EQ@[O3S@\eQ@\!%S`/P!%S`$@]!$9[$@^!sZ+IQ@^O3S@_eQ@_!&J_2Q!']N2@!#]S+KQ@`O3S@aeQ@a!$9\2F!~y/~O!$9\0@!$9\+RQ@bO3S@ceQ@!$9Y&L!-t1-!/fr%!%PU'NO2S@d!#d|1!$6l-O!$6l2!$6i/7!&Fh1!$9W53W!'i=-;m!tO+@?!tE=Q<!tFA<P!tF3!ua$d!ua/e!ua2fO2S@e!ua>g!tA@!sk%g!#Pa/!-vi$!#8EG!$%X2\!#Kd,d!#K8,f!#K/&!s/7!%FdR51!$#H/@g!%F]74|!sL1h!#K^40f7!s1&7;!sS/O4!sa1i!#KfE!%8=U!,[8%!$5~,@!&&SC!%BjD!&+U^!%Av]7A!#B$;z!,DN3!#BhP}!#K_G!%WxWK!tf0!%<\2!#t$i!#BAi2i!,Wj+@k!#AX27!$Q9&@l!#A[%?;!&&n0@mQ1LQ1]f9O2S@n!&&x'3!#Bt$oO!$QT&!#B'&!sN$p!05{-!#7S'!sA$q!%<?$!#eh&8!#rH%rQ1LQ=t!#B'&!sB$7f8!%:SZ!#@3N!#?sE!$EX,!,Xh$!s0$!$EX%Q1Gfg!#qV%GfU!#q<-\!#Dd+VO2f!+p%$!#@S'!,wl,!+xP%fHfQO2fHfUfgp!%Z]&Mf?fRf>fDfJfSfTfcfkOD!yj$!#@5qS@sO5O6Q15Q46Q?JfDQ1nQ?I!#?&$tO3f1O2Q>b!sA$f1Q@tQ!sX%i373HiipB0137i382!s2&8!#q6,jfAO2S@u!s6$LQ1gQ9]!#jX'!'/q~!#KGD!#:-2[!&[s,@!$;a&!s/8!#9{1S@w!$;nG7;!$;n379!&'p/!,we9!sh&!$;B&?P!$;[0O!%1hZ=GQ@6!#6+D!$6dE!t-:=!'%?|=Q!';?/@x!$h3a!$5L]!&+E<?!&'p$!t$\@0!#YO^!$2/<@3Q>!$vh0!wJW!$4u$@5!#\'&@6!$f,~!$f,'!$0>y!#:h%Q1j!%mH%@yO2S@z!#7_$Q@yf2O2S@{!$xw$!#<A+!'tk'7R!#Vg$S@|!%5\-b!-vQ-!/x=$@}!&%X/<!-;n'!&%X%5!&%X-!#<6'<!&%^%<I!s?1Q1n!&Vu%S@~O2Q1GQ@~!&|s[!#U>Z!$-WJ;~!#U'%<MQ@UQ1GfOQ8;O2Q<NfPfS!#Tk,KQ8;fOfF!&}5&fPO2SA0f@fBfHfKfQfRfafiO!/fN$!#Tjs5Q46Q:kfBQ@uO3fBO2g01bgSA1!s<'!#}d/{O2!y]/fCO2SA2Q18fC!+b1$!zV$!#;:z!{@@!s%'!#;72!%ox:!s%$>eO1SA3O1SA4O1SA5O1SA6O1SA7O2O3SA8!sm1!%p,&A6O2SA9O3SA:!#tp2>i!sZ'g!#tW3m!s/'a!%oo$A;O!#t=5A<!u<4!#ts&A9!#u8'!%qq'>h!sL'!$SU'`!u,4oO3SA=!#w2/!t=+>!t=&!s/+!tF+!uv+!u]Q!%rN'c!t?2!tC-?!wpHA7O1SA@O1O2SAA!#x`2!wU+@O2SAB!sE,!s<%4O2SAC!u/FtQ!wO:D!v/4A!sZ'!wX+B!#zF4AC!tY33O2SAE!sN3>i!sN,!x&+u!t9'=Q!-;o+!tf2F!wx'!s/+!tx'!yR+!xD5!w9+!sS,!sn7!$Xs9!tX4!#D;<51f3!$X~1!#DM'!#z}$!#Vv17;f<Q7<!%v;7>o!#{Vl!$L}&SAG!#@:C!#{YJ>u!#{NN!#z'_!'C+\<@Q!#yV]@O!#Fz;!%n\BZ!%qS3!w?`!#yY%;!#y8m!/I7&SA!/CpC!-:EE!sjE!#v}Z5K!&KiH!#_FD!#v_'!tXZ?!#z5A7\!#xW;!v2:!/Bq+!&`K2!#H8~!#H8%!$Qq/!s+$!#HJ/SAI!#?gP?2Q?!#wU3=!#wU37!#wU17V!0j}%fA!#wK$!-\E1=!#Ye+!$O#%!s^%2=Q1Gf?!%qA,8f>!#wS/;f!-8o02O2Q?5Q!%pq0Q!0q;%!0iq$7V!%pn,=Q1[!#w]+OfAO2SAJQ1GfA!/A%0@!'>w$1GQ1KfB!$<X-!0mu&@!#H~Y!#IP~!#IP$!%qpASAKf0Q@IQ!#w0J!#GW$p+01JO2!#w=:fufyp+01!%O8%N!{2$!#IZs!$H,$kO2Q=\f{fBQ:jO3O6O4!$G=&fz!'D0$6oQ18!+A`$!$ST$!+ES%Q1jQ8!+F6,SALO!-[x,!+Bd$SAM!xw+9QAMO3SANeSAOQA!'y/0~!#aP,HO2SAP!s^+DQAPO3SAQeSARQAQ!t2,!'x=%SAS!sS+HQASO3SATeSAUQAT!#w'/!#wX%!#v|$A!%3G+JQAVO3SAWeSAXQAW!#w#2E!#w#-}O!#w#0A!#ya+QQAYO3SAZeSA[QAZ!#tG%KO2SA\!#tJ+!-zm+!'wj/000SA]!#tC/N!%-l3A^!#tF/!#wd/!sF$_!#w+5;jO2SA`!#w/+3!,Lu+!'v~/!tQ$a!#w2/@>!tR5b!tR1?!tR3!#ys&cO2SAd!uo,d!tD,!0Dp1SAe!uo0f!tC5f!tC1!,U,2Ag!#742!$MqT!$MRO!&Hc$!%t[X!ty3!$K`%8!,;}U!#kp-!+'^$!s0$Q1EO2SA!&Q0$fQp!'TN$p+01L!s4%JfRfj!%tKx!$'o+46f|!0rr$:Zf9O2SAiO3SA!04}$SAk!sM$8f0QAL!#U|&SAl!$'~+|!#3p$Al!#pM+}!'QN1}Q!0bs0{!uz$f{!%5C&A!$#Z&5!sa%2!t:$f\!se&~!su$fx!'t[$!sM$!+Q@$Q1C!#4}-!#Z#$@fFO2SAnf!v{$!+v&+<QAoO3SApeQAp!$,:2!+BV-Aq!~l%!-j=+GQArO3SAseQAs!$,=/R!'Pv,At!sW+KQAtO3SAueQAu!$,:2S!$,:2A!-jG+MQAvO3SAweQAw!#592H!#59,p!%ie$!#5<0!+pw+TQAxO3SAyeQAy!,|k-!#4$5@>!$+--<!//E1Q4D!#>92!#4&/!0C|$!tR,z!$'&DQAzO!$''1!#4;%f!$+M-g!tW1!-o0$!tV;fi!$+JE!,`W3!#416!,Bu-!#PpX58Q!,[Q$!$@j%=O2SA{Q8|!0;]$!%&KQ!$JL$3!sv,3qO2SA|!$FW-!#5:B!}z+!|?$18f1!zM$!,$U,!v60;f0!|[&N!|v$f>O!-Q]$!#@ps!$lh&@!~U,SA}ei392B0pB2139i3:2R!xB$3:!~`%L!~v,EO3Q9wO!#H<+!ss&EO3Q:6QA}f0!s>,!11e1!|Q&!#74%A!#{~&!#3U1CfI!#@}&~!|m+?QA~O3SB0eQB0!#3R2!1/L-B1fNO2SB!#H9+JQB2O3SB3eQB3!#3R/U!#3R,B4!sW+NQB4O3SB5eQB5!#3R2V!#3R2B6!s_+PQB6O3SB7eQB7!#3R2K!#3R1D!#3R1B!+r>+WQB8O3SB9eQB9Q8HQ8JQ8KQ8!&e-6Az!#3R-5q!#3R11j!-|]-!#3^B!-{T-B:!#3^EB:!#3^9i!#3^-!+;E1!,~_$!#3^;l!#3^ElO!$9&=Q1!s%1!&/dD;wf1Q6R!#|_0!%94'6Q!&/5P6!-RoC!%d^Qd!%d^c!$hpF!#YC:LQ=iO7SB;!sgZ!#Y]@G!%0K/SB<Q=g!tzF!#Xl9!';jO!tD-=!%;W,7[!#Y<i!&0'Q3QQ!#XX'!&/m-!'wD-SB>Q!&/p$7O2SB?Q1Lf9Q18f!,e+%SB@!#C{+5!,;2$Q5XQ!'9l&f>!#Gm1!s+;!#UrB!&H:9!#9T&Q!#9T+!#8<%PQ1E!s3$!#7Z%!-fz,!,t,%fMfVO2fMfWp+0!$Ns$Pp+01RfDfIfOfXf>p+01J!/paN!s+$!$~?I012Di3;2_HpB013;!-T&<!sR%!'uD&!s;&!'uA,QAkQ>b!#I[$6QAiQ!#U0$!#TV$!#T/$!#SX$!#Rn$A\QA]QA^Q!#Q]1A`QAaQAbQAcQAdQAeQAfQ!#O8&!#_OA!#qB1@KQ!+<z+BA!sE&BA!#o$-!#5v1@i!#n8+~!#n\37Q5!$31I!#5dD!#lW^!#33G!#4FV!$kD$]!%D[%!&HM-!#m4]7[!#m4=7!%pz^5A!$4]G!$d`mB<!+64%!#7T[7!&^|+!#7#/!,8P$!#iAu!$2G<!|aG85Q@mQ@n!#6_%=pf3O2Q!$F9&<Q1LQ@pf=O2SB!+/'%@q!#hv$aQ!-xw&!s+$e!-x}$O2Q!'J8'!%<''Q@r!$H7+BC!#7TI!#7`N!$F1Gf0QAhQ1Gff!$Eg'T!$Eg-[!#k$+U!&TJ$O3Q18fGfPO2fGfTffp!#f^&Jp!#YV$f>fCfIfRfSfbf!&97$!$EVyBD!$EV,AjfCQ1nQA!,Cl$BEO!+tl$Q>b!sB&6QBEQ!sZ%O4i3<2A!#Lk$<O9!%7II!#Ly$pQ1sO1SBF!%76?f4!%7+-yQ1s!sO;2!1gB,BG!#Z},!$3$%2O!1\S%B!+c7$Uf2!#Nk$6!+,O$!#[c&0!%3t$!#O'&0Q@!+f/%!,mC'15f!19Q03O2SBIO!#pd&LQ9B!%4?$EO!$9>3!sd%1!#?e$J!sB$0Q>Z!t%,4f1O2SBKQ15f6!sO$3SBL!zo-G!s[&1LQ?OQ18!0z3$SBMO2SBNQ!sR;18!u+%SBOQ1Gf0!+8T$!tF&BK!$Ox$BP!sc78fF!s`%Q!t+4!vB$1!1Y?'!wU%f3f5O!/Qj%O2!s$7i3=2a'!yN$=O2i3>2d!s4%>O2i3?4big!s6%!~p$!ylM!ydC5fFO4f~!yd$!y;'!x~D~!x~11j!#n$-SBRO3Q!xl8!w#&LQ!xV5!xM%7!xY%SO3SBT!w?6BNQ!s>81LQ!x3'!%Hz$!w};G!ze$!sj3!wz&F!wz36!wzA!wt'!wn'!wf%!%Bu~!%Bu+f7fHO4p+01A!~?%U!&HinH!&Hi,BV!%CF~!%CFuG!%CF'G!&H>~!&H>8p+01!1mUA!w{%!%CF-!s8$!|P/!1$m+p!,<_$!z1/!,dOB!~pEBU!~JL!t{+!~M,BW!~>62I!~8A9!~8%XO3SBY!~8:Y!~8A!t@%!~8;I!#77$Z!sm4!~;&H!~;38!~;Q!#6`[8fI!}_%B!#=ID3!,&43!#;K$V!sC$!#=F%!ww&3!ww=B!#7F2p!#p@0!#=U43!#=U2O!#7d4!x`,!#=R/3!#=R$!xe315f5!xb%[Q15f:!s2%\O3SB]!xn:]!xnAJO!#=5,[Q1!#7D'!xy3J!xy%^!sx4!xy&I!xy14f9!xyO!#8-~!#8-,;fL!yM%E!#8-$_!#8-nL!,w+,!#8'~!#8'tK!#8''K!#8'~!#8'<G!#8'DE!#8'3!#mx/`!#8'/!1vIQ!#4,S:fK!y^%D!#4,D5!#4,>5!#4,05!#4,<D!#4,6D!#4,>5!#4,EKO!#4,4B[!#4#4BSQ15f<!#JG&a!#3s9a!#3s@LO!#3s,S!#3s=L!#E$$a!#3p7K!#3p06f;!#3pH!#=J6_!x&A6f2!x&=6!x&16!x&=E!#>&1`!s6/!,Vv%!w|'6!w|>!vc$2O2SBbQ1Gf2!vo'!#9426f!s\,!#9408!#9$$cQ15f=!x<'d!w|9!#O]&!$d9$!sL;18!#;-&Gf0!%kF%!xP&c!xP>M!#9E$e!s~4!v2&L!xS17f<!xSG!#9=~!#9=,?fP!~]%I!&l,rP!#9:~!#9:~1O!#9:'O!#9:~!#9:<K!#9:DI!#9:3!%>j,!#97/HO2SBf!ys/!#9:E!#91G=fN!yR%G!#91D8f4!#4,<8!#4,08!#4,<G!#916G!#912!sE%4!#4<08!#4<B!u:$Gf4fNO!#4978!&jb&!#9F1\Q15f?!#4<$gO3SBh!#43@5O2SBiO2Q!sO;18!#;7$SBj!th%!':@%!t=+!#49;O!#9c$h!#4654fN!#4609f>!#46@!xtJ>fO!xt%H!xtE9f5!,S7$!wp+!2R'$!2S&'6k!xb0!{#&!xC-1!$;A+!xb75f1!xb+BX!x\=1!#@=$Gf5fO!x\99!,7j,0QBM!y_,;!xY%kQ15f@!#9o&l!x9:G!#d$&8f!1'u$BmO2Q!sU<8!#;{&Gf0!1|6$!uC'k!xe>P!xe%l!xe65fO!xe1:f?!xe?!#9m~!#9m,CfT!yK%M!#9mrT!#9m~!#9m~1S!#9m'S!#9m~!#9m<O!#9mDM!#9m3M!#9m9LO2SB!-BY'!#9mF!#3qD@fQ!yL%J!#3qD;f7!1N-$!#3#'!2UC$Uf<!#3q%n!uU0!s~$K!#96/!$;`+!#3q68f4!#9U-<!#96$!#3w:4!#;'$Gf8fRO!#3w7<!%Z&,0QB!#Ll,>!#3w$oQ15fC!s2%pO3SBq!#3z;!#95%r!#3}$9O2SBsO2Q!sX<8f9!#3}+SO!#3},o!#3}=S!#3}$q!#3}58fR!#3}0=fB!#3}@LQ!2Vy%Uf=!wg%=s!wg05!yl%3SBt!wK,5!#WW&!wj99f5!wj/=f5!wj?5f9!uz%9!uz'!wj3=!$fI,0QBm!vD'gQ15fD!#8Z&u!w^<6!#8Z+:O2SBvO2Q!sU<8f:!w[,!$es,!t=$!w[<T!w[%u!w[69fS!w[1>fC!w[=!#8X~!#8X,GfX!~2%Q!#8XrX!#8X~!#8X~1W!#8X'W!#8X~!#8X<S!#8XDQ!#8X3Q!#8X9!2?oP!2]$%Uf@!~d%1]!tJ08p+01O!#7-/!tM&O!~a9<f8!~a/@!$pP/!~a48!2bp'!/'v$!s=%!~a/!&CE+Q10QBs!t%,B!#7A$wQ15fG!s2%xO3SBy!~m<9!~m,=O2SBzO2Q!sU<8f=!~m,WO!~m-w!~m>W!~m%y!~m6<fV!~m1AfF!~m?!w\$A!w\%@p!w\09!xV%!#6x-!#U\&!w\9=f9!w\/Af9!w\?9!%>}$Gf=!uo'!w\3A!+X;,0QBv!v9'pQ15fH!#7?&{!wP<:!wP,>O2SB|O2Q!sU<8f>!wP,!2?[,!t=$!wP<X!wP%{!wP6=fW!wP1BfG!wP;!#7=~!#7=,Kf\!#7=$U!#7=r\!#7=~!#7=~1[!#7='[!#7=~!#7=<W!#7=DU!#7=3U!#7=9!2JFQUfC!~Y%25!tD0<p+01S!#6p/!tG&S!~Y9@f<!~Y/D!%xc/!~Y4<!2jb'!-UP$Q!~Y4D!,Ht,0QBz!t%,F!#7'$}Q15fK!s2%~O3SC0!~e<=!~e,AO2SC1O2Q!sU<8fA!~e,!2G3,QB}!~e>[!sZ$!s{3!v8&Z!~e1EfJ!~e=LQ@R!wP0=!xD%!#6d-!#Rr&!wP9A!2|}+Q15fE!'wB/!wP4=!&X#$GfA!uc'!wP3E!0>f,0QB|!v,'xQ15fL!#7'%C2!wD<>!wD,BO2SC3O2Q!sU<8fB!wD,\!wD/x!wD>\f0O2SC4!s~4!v/&[!wG1FfK!wG9!#7+~!#7+,Of`!#7+$Y!#7+r`!#7+~!#7+~1_!#7+'_!#7+~!#7+<[!#7+DY!#7+3Y!#7+9!2T~P2=!t:0@p+01W!#6[/!t=&W!~P9Df@!~P/H!#6[$!~P;@!2s0'f^!~P9H!-\j$!|n&C!10b'5f!&'s$C5Q15fO!s2%6O3SC7!~\<A!~\,EO2SC8O2Q!sU<8fE!~\,!2Uc,QC5!~\>_!#6z$7!~Y6Df^!~Y1IfN!~Y;!wH-A!x2%!#6S-!#Q4&!wH9E!3'c+Q15fI!#6S$!wH;A!'Ef$GfE!u['!wH3I!$La,0QC!t%'B~Q15fP!#6r&9!w<<B!w<,FO2SC:O2Q!sU;BQ!w6%!0Qi-B~!w6>`!w6%9!w66Ef_!w61JfO!w67!#6g~!#6g,Sfd!#6g$]!#6grd!#6g~!#6g~1c!#6g'c!#6g~!#6g<_!#6gD]!#6g3]!#6g9!2_6Q!t4'Cp+01Z!}x/C!t7&Z!~?9GfC!~?/K!%Ay$!~?;D!2{i'fb!~?9L!+l@&!~?%8!t%,N!#6U$;Q15fS!s2%<O3SC=!~K<E!~K,IO2SC>O2Q!sU;BZ!~K%!2aQ,QC;!~K>c!~K%=!~K6H!2MB'!~K&MfR!~K9!v6'E!%K;$GfI!tO'!v63M!$D^,0QC:!tq'6Q15fT!#5O&?!v&<F!v&,JO2SC@O2Q!sU;B^!v&%d!v&/6!v&>!-f=$!su3!v&$Ifc!v&1NfS!v&5!#5M~!#5M,Wfh!#5M$a!#5Mrh!#5M~!#5M~1g!#5M'g!#5M~!#5M<c!#5MDa!#5M3a!#5M9`O!#5MO!|%$G!3+O'!0Mf%!}34P!$<],0QC>!#4C+R!#47$AQ15fW!s2%BO3SCC!}?<I!}?,MO2SCDO2Q!sU;Be!}?%g!}?/A!}?>g!}?%C!}?6L!2?N'!}?&QfV!}?7!ur3Q!$=p&!ur%@!tU'<Q15fX!#4#&E!uf<J!uf,NO2SCFO2Q!sU<8fN!#Ff+h!ul/<!ul>h!ul%E!ul6Mfg!ul1RfW!ul3!#4'~!#4',[fl!#4'$e!#4'rl!#4'~!#4'~1k!#4''k!#4'~!#4'<g!#4'De!#4'3!,}I-CG!#4-/dO!#4-O!|x0S!$6Z,0QCD!#3l+V!#3`$HQ15f[!s2%IO3SCJ!}+<M!}+,Q!s{$!sR<8fQ!}%,k!}%/H!}%>k!}%%J!}%6Pfj!}%1UfZ!}%5!uZ%F!t:'BQ15f\!#3T&K!uN<N!uN,!$,-$!sR<8fR!uN,l!uN/B!uN>l!uN%K!uN6Qfk!uN1Vf[!uN1!#3O~!#3O,_fp!#3O$i!#3Oq20!#3O~!#3O~1o!#3O'o!#3O~!#3O<k!#3ODi!#3O3i!#@T9h!#3LP!zx$0f!%gt'Q15fYf1O2Q15f^!#36$L!{X9!|c$Q!|c,U!|7-15fZ!sc%MQ15f_!s2%NO3SCO!}'<U!}',o!}'/M!}'>o!}'%O!}'6Tfn!}'1Yf^!}'3!u@-R!u@,V!tL/IQ15f`!#3e&P!u4<V!u4,p!sf2!u4<p!u4%P!u46U!/Yg'!u4&Zf_!u4/!#37~!#37,cft!#37$m!#37r4!#37~!#37~23!#37&23!#37~!#37<o!#37Dm!#373!2m=-CQ!#3:/l!#3:S!|@$T!|@,X!~Z1]!#3H&b!~W%R!#3H;8fY!|F,s!|F/L!|F>s!sZ%!sO+5fc!t7%S!sX3!uy$Xfr!|Z1]fb!|Z1!t^-Z!t^,t!t^/N!t^>t!t^/NQ15fd!#37$!t[6Yfs!t[1^fc!t[,!~5~!~5/gfx!~5$21!~5s8!~5~!~5~+027!~5+7!~5~!~5=23!~5D21!~532!+kB-CT!~5/!3q>-!~5LC!/Gz$fv!~/1a!~/%!{g<w!{g/RQ15fg!{g<\!-}y'!{g&aff!{g/!sz'x!sz/SQ15fh!sz<]fw!sz1bf!3Eh'!|a~!|a/kf|!|a%5!|as<!|a~!|a~+02;!|a+;!|a~!|a>7!|aE5!|a4!,rl-CU!|a04!|aT8fz!{--15fe!#;b&j!{4<`!/>-'!{4&efj!{4+5\QBF!$Z/@efaO4f!#wF$BF!{fl!10y%!{<j@!{<~!{<~+02?!{<+?!{<~!{<>;!{<E9!{<4!1P5-CV!{<08!{<M!s-$h!t;,]!{|%!#w|,]!#IV&!t>/!$0H/a!3Z7+!{w%]O2SC!$mY1!4:H/ff^O2SCYQ16O3O1fI!sp&^!}w'5\!%y^$!3VG%!$cfDmf~!#7T$7O!$cfChfd!$vO,!$pF%Gf2ff!vb%fp!&+?+!#SV%4O2SC!%%x,m!~S'r!#PW&[!~V1!}-$!$a|&i!#<k0n!sc's!#386!vE-m!$_[$!vB$i3@2UCpB113@i3A2B!s2%Ai3B2D!s2%Bi3C3AC!sp$3Ci3D2E!s?%Di3E2aCpB013E!vlGlf}!vl%6!vlEgfc!sR-O!&F8$6!wQ%2SC!$tT$G!zU$!'3+$!&Cr%@!w#/p+0!49K$!uq'l!vB'q!#J#$]!vE30!s~,;!#K~+!#m>$!wS1g01dQfh!sP$O2g01e1SC^!z0&!s=&3SC_Q13QC_O1O2Q!sE+ip+02<O3SC`!sE$`O1!wh0np+02=!wk+f!'E<&!|@$=O3SCa!{2,>!{2Jup!$~W$p+02?!wGEpf0!sR-!}O&!v7$@!vc$B!{=%!#h,-!3<@%!vd0C!#Wb$Z!wL/u!wC%bQ>6!wF8!$|T%p!$ns$!s`/v!s`%!%1s5Bt!sL$!u6%fvf{!#C^+!vw-vp+02E!{d-F3EQ!{4%Fi3G2Z!s2%G!{w'H3Vd!s9%H!{r%!{_'I2d!{_%I!wAGtp+01F!vm%>!wAEo!sN&!sU+!wD/?!wZ%2!s5-1!'zM%!wS0q!wq$!wV4!$9U+!s4$!v}1t!v}%dQ15fy!s2%e!|098!xJ,!wq'K!sr-Cb!#I|54!zo&Cp!$r7&!ww,ufz!ww+!&1U02E!xv&!t2&SC!-fk'p+01BQCfO3SCgeQCg!&1^12!v/+!sd%QO2SCh!sd/MQChO3SCieQCi!&1a-p+01X!&1d,Cj!s]/QQCjO3SCkeQCk!&1g1p+01Y!&1j2Cl!se/SQClO3SCmeQCm!&1m12MQ1!&1m-2!%_%%!#;k+n!sq/ZQCnO3SCoeQCo!&/q$p!$VI$!&/t'p+01!0iq1p+01!0it3!&/z-p+01W!&/}D!sM$!sn0!'Dn8!#\I$!&2K,!0vL/!sC$k!sC0!&3X0p+01!2/I,!u/?QCQ!&3LECQ!u'5!vY'l!vY2m!vY5n!vYCo!vYIo!tT3!&3X`5!'1>8!%}+'?B!,<@-!&k|a!2Ce%?!&c5I!,s%^!&3RF!&33D!%zhV=g!%zL0I!&1]u!%y:;gQB>QB?QB@Q!1^&-!0EI$5W!'?FL!&0iOf!#8z%!&At$!1#9$G!s0$!'>t+!#6\%R!#6\0!0+U$p!&0T&Y!s<%!s2$Zp+02Qp+02T!&1f%D!t'&SCp!$Nq$Lp+01Rp+01[p+023O!%x2$!&1'u3F!s+$G!s+$@!s+$!&17$B!s+$Dfkf0f7f5fKf3f?f:O!wv$33!&Ep$3QCa!'XS,ftp+02>O2Q?>!&Sw-p!#=1&!4C$$5!s6,O2SCqf{O2SCrO3SCs!sg&SCt!sj/!sW'!t&&p+02:QCtQ>b!sq,!sE$QCr!#:W+Cqp!-H'%C!1NC+{QCuO3SCveSCwQCv!#;l2A!x61KO2SCx!#9[-GQCxO3SCyeSCzQCy!#;o2!&S%-C{!s`/KQC{O3SC|eSC}QC|!#;r5!&S23C~O!#=80~O3SD0eSD1QD0!#;u2G!#;u1@!#;u1D2!st/TQD2O3SD3eSD4QD3!#8E+NO2SD5!#8H/O!#8H4P!#8H2SD6!#8K2!2[O4D!#8N9!#9|3SD8!#<+;!+:+,O2SD9!#</+CG!#;x7f!#;x<SD:!&HX1p+01!&U;-D;!u<5<!#<85D;!u:5=!vt,fO2SD>!vt0g!vt5!&UM3SD?!vt3!1704D@!vt9!1724DAQ?:Q?!/Sr12!&>j'2!4E[&SDB!#4q%Tp+02K!{w$2N!sI$!s<'1Up+01m!&`BxSDC!&,`,!~z$1FQ1nQCrp!~7&DDO3!~v'>b!sJ'!~i%DDQ!sg+!#Jd&2f!sU%Q!~Z%!}w%!}C%!|_%!{o%D5QD6QD7Q!zA2D9QD:QD<QD=QD>QD?QD@QDA!&4lA!#@>2!-3+D!'[SD!#==99@!-eWG!#?gD!'\9D!-`tD!-`9-!&>CU!1Ip%!+k~'DEQ=n!1xyq!,SHR0Q@!#]a&1f2!2X~&!&JV&!'Yv'7b!-G,31]f:O2!&:J%^O!&:6/!'Y^-f6!%c5$8f6!-GP$!#@fi!-]#;f0QDB!#@V+!2nt-DFp!#MU%!~f%Jp!%I>%1G!&x]$TO2SDG!sA+!#3-$p+02N!sF$2Lf>!$]9$!so$L!#37,!~w%!+m1r2O6i3J1npB013Jf0O1i3K1s!#gZ%K!#gD%2H1113JpB213Kp!#A/+Ap!#A/+!#Wv$Df_f0f[fOfGf?f;O!yi%D!&_}0^QCU!#f%-b!$kr'0QC!$pg+3!xR+!sL$_!#=I%!1}5-D!%Ub/c!$hR'0Q15fgf_O2SDI!sw/!#Zm/hf`O2SD!4]K$O1SDK!#^i'a!$#O&!t;/L!#g&&QC!'tc$!#ZYDpp!%}_$p+02:!#ZYDkfg!#g'8i!yZ%ip!&_p+0Q!#fz-pf1O2QCbO3SDM!{J-!#ft2!$DW/]QCcO!#|[4!ux$l!%GQ0p!%GQ2!vh0q!}9%!ve$!su,3@!s+$Ap!#^:+!#fy%p!#fsKop!&3y$p+029!v_EjffO4QCV!#ft-!x9&:!#Uy0!#=`$!s@$!0HF-h!w/%hp!,SO$O!#g3'!sR&=!sl1!uw'o!wE%d!#g79!sc&!0H'-D!$I`,!$K\$!w~3!wP'kQDN!wQ/oQDN!wR3!w|+!t8&!0+7-DO!x70QDO!sd/!x61!se&!01--DPO!#gp3n!sN&!#Ir,!|&+!s@%!&v--DQQ!|<Iyp+01!%yu$2C!x[Etf0O!%TC%2!3qW-DR!#c|-!sG&!3qJ-DS!#hR$nO!#c}2v!#hR1!#JE+!sc,T!#hb2CeQ15f~!#pF6!#h_2!%`Q->6!#cl9!%R9$P!#ci0zp+01@!#he+!wy'z!tq&!++I-DUO2SDV!xS:{!sX&J!sX/W!}v7Fp!#iE,p!#i>3p!#i8Kxp!%ZC$!y0$!xGEsQDQO4!s'$!x6-DRQD!#VO$QDRp!#gY+!x/0uQDS!x07!/0n-DX!}1+QD!$>S1x!y0$@X!#i-9Q!xl&!x>'!%kP-Ce!x>:QDTp!%Kl&!x?,yf~!x<5y!t}&!-Ku-DY!}f0!|t&!ui&?>!#ig2Jp!#P&$!z,&SD!zg+p+01GQDZO3SD[eQD!162'nQ!#@G$VO2SD\!sU/RQD\O3SD]eQD]!#Tg2]!+/%$D^!#Tj$D_!s`/VQD_O3SD`eQD`!#Tg5^!sc&a!#Tj,Db!sh/XQDbO3SDceQDc!#Tg2R!#Tg1!xz&!vS,d!sq/_QDdO3SDeeQDe!#Pn+Y!#f'1!0bI1p!%Cj$!#f'@\!#f'H\O2SDf!#iaI!1$E-!#ia22!5@1/!#Tg/CT!t{?!se&!vC0!+-nEQD!+-o3!v_+21!v_122!v_423!v_B24!v_H24O2SDh!tW3!#iO2!#hm$!#P<+!+,@V5Q!3/y2!#MJ8!}l'!#4'&6!'}L,!1_WZ!s+$!'%E<DVf0O6i3L2V1pB013Lp!#bqFof0f8f6fOf4fCf>!#bq$2D!&mHBp!#I`@bf0f^fRfJfBf>!#I`'!szB!&nD=!#:B'CX!#?V&Rf^!#JW%!#]A$Y!yv%CY!+=|%g01eQQDI!$IS1_O2!0c:,0!#7d&4Q7f!$8A%DJQ1!$8A99!%4~$SDiO4O3Q!2DV2mQ!+E\$Di!#8W$!}B+!#:I+h!#8z&!5&M$QDKQ1GQ!4nn$!-em$Dj!{/'O!$5#+!$Mo&!t~8j!t~<:!/\g$SDk!t~Ak!t~Ej!t~%!wO+Dj!wO&!u6,j!%-V$!u35!$=Wf!$='-15fmfeO2SDl!uq<>!48B%!un$!4AzUpfhO4fl!#N1&!$;0/!,xJ%!$=L~!$=L5!0_a'2B!$=L~!$=L<>!$=LD!%T]'!$=L'!4gu-!$=I-!2-3%!y;+!&3-I!{\+15fkfcO2SDm!xr<<!%2o$SDn!{eAn!{eEm!{e3m!{e4lfdO2SDo!{h1!}d4o!t}<=!%3;$SDp!t}72X!t}'!#T~$!t}6!4{c%8QDoQ2X!t}0o!t}-!#l9&f!#>-/qO2QDl!u3/!}mvqfiO2SDr!uz<B!$>z$!}m\t!}i$p!}m~!}mSF!}m+F!}m~!}m>B!}mE@!}m-DP!}^0?!}^Q!}X1n!$E8$!xZ:?!39y$SDs!}U89Q!1G@&!{]%s!s3%!}\6L!#OO,!&<I'Q1!%#8+8Q15fofgO2SDtQ2[!|%0t!~$/]Q15fpfhO2SDu!{s1!t73!&7|&!t71Du!222%!t-+u!}147NO2QD!-{d'!|xxufmO2SDv!wD<Ffm!|x`xfpO4SDwft!|{~!|{SJ!|{+J!|{~!|{>F!|{ED!|{/S!|{0C!|{P5V!{C,sfkO2SDxQ9h!z;0x!#8F6!$SP-DyO2Q15ftflO2SDz!zS/!{7%zQ9W!sz0z!sz7!#dq0D!/O%'!{AvyfqO2SD{!{A<J!2i+$SD|!{D\|ftO4SD}fx!{D~!{DSN!{D+N!{D~!{D>J!{DEH!{D/Y!{D0G!#9AP!{>$vfnO!,A@&!1Xj%!#c5,wfoO2!zL5}!{9%xfpO2SD~!zI+5\Q!2lL48eQ!+mR-!yX%I!%%9$SE0!-gk0SE!$sv$!2le_!{>1!2ln4!z_Gp+01A!z[$|!z_~!z_SR!z_+R!z_~!z_>N!z_ELO!#Ki2!#}<-E!#Kl0K!zqM!s-$hQ!1']qD}!w&,1n!0yC-SE3p!#;8%!s0&!w93!{>6M!$~Q$!%gp/2!{8$!vf1M!vfEK!vf4!3Ra-E4!vf0J!vfKfx!1'Dlf{fs!0zc1!0xk,SE5!~H$O2Q!s0&!v^FL!%'i$!%or/!v^&!t`J!1'L7!t%%{!w90!#5=,{f2O!1'M8!vz%!#6p,!''4/!5ay+!w=;fp!1'DcfzfrO4SE6!w/,<Qp+02HO2!s0'!vxFKfr!#6p$7!-1V1E8!v~@E6!vm9Kfzfr!vm9zfrO2SE9!vp7r!vU%3SE!#fB%frQDUO3SE;O2SE<!vy+H!vy;!u},:7p!#Of$SE=!s3'!v$1SE>!1'HZfyfq!{C2u!vT/?p!#<`$SE@Q!s3&!tJ3AO4SE!5m7&D|!,'4$!sh,C!w>7EB!w15JfyfqQEA!w24D{!w%&SED!w+0q!v`%3SE!-p0&qQDYO3SE!vL$GQ1GQEA!u8+HO2SEIO2SEJ!w6,QE1!1'9DDwQE>O4Q!#=M$SEKQEK!u1/IfxfpQE>QE1!u23~!y57p!tb%!}#'pQD!%-0&QE>!x\+!5e,%Q3LQ1uQEKO!1&s$!x}'!1&N&!s6+!$Cq$FQ:7O2QE=O3QE@Q!1&v'!|\,!sN%HQ<QO!#Hl%ft!xp%f1!#8S8SEM!tl&Mp!#7,&f1Q18Q!#5T+!#xr1Lp!$9N$p+01RO2SENO!#v+,IQENO3SEOeSEPQEO!$Np2!4%m,p!&$A$SEQ!sg/TQEQO3SEReSESQER!#y/2_!#xJ$E!1'+%EU!sc/XQE!}B$VeSEWQEV!#y25`!$Ns2EX!sh/ZQEXO3SEYeSEZQEY!#y22T!#y21!%`N%!{|,[!st/aQE[O3SE\eSE]QE\!#wP'f!$#:-E!uG$_!#wS-f!$+d-E!0Id1Q1jf!#}{-EaO2SEbO!#v%/SE!2]H/Q2H!$KM3E!2]I5Q2!4yX0!sN$!#{=,!vP$f!#{@/^O!#{@3_O2SEg!t_3h!#{F2`!ta5i!#{I8`!tc5j!+ZO;!w'%CUO2SEk!vt,DHO!$P{52!21b-ElO2SEm!u/3!-=X/QD!/ZE4Eo!#{C6L!u'5p!#{F+7O2SEq!#{I/8!vh429O2SE!1,:2Es!#{O2!'t/3SEt!#{R8!'t43SEu!'ZrG!$fG?!'cq%2!s<87!0y/$Evf7Q@g!+So5@h!-Y$2!$fii7MQ!0B0-!$NfY!$Lg@!0Fx-SO2SEw!$Lr&Ex!'eJH!$#OUEw!$#O1SEy!$Q<\!3N@F!07m~!07m+;Q6Y!}@%z!uW4{!t#X!-@3$!0G{+6!'xo`!xzFE!-+b&SE|!3Nu$E}!t<Z!0ObCAQ!15n~!15n$!0x?2!$UtX!15n/!15A&!'i/~!'i/W18Q?;f2O2Q>[QB!4gM%!4lU$!+sQ$!'yl'S!$V<&j!,Ki3?Tf>O2SE~!,Kb':!&p^&!-Zl,!+sm+8f8Q7!$?D%7R!-Zu~!-Zu'!'iD>1!$bG,!5S-$!s0$!$bG&F!,}S%!s;&!#CT-eO2SF1!$V~%[p!%qi$SF!si&!17l$!,@f&5p!'zX&GO2SF!2:9$SF4QF3!sd+ep+02_p+02\!sf+GfBfWfX!/v0$Wp+01]p+01fp+02>!'jC_!2L4-n!s+$!2mV;!s+$!18t0p+02IQE5O2Q!#Fw$!#F<$!#E]$!#Dy$!#D1$E_QEcQEdQEeQEfQEhQEiQ!#@\=EkQEnQEoQEpQEqQEsQEtQ!#=J3!{AF!s%4!+oP:AEO!/dO4rO3Q!/c^$!'{`$F!0ei&!s/\!-F5T?w!18g37Q?xO4!,1R3!sE'=Q>qO!-qF/!,i+6=!s1&>o!0g81=!su25!,io%!#?}D!+l9E!'|YV!4E0-;Q1@!#\M$!#6S$<!#@p\Ex!+fDG!#?JD!-:jV!+nu%!/dO+8!sj\!,df$=!-WE$F!05['!,0>2!u29?!0bxZ=fQ>1!wB\?~Q!/?7F!sd:@!#=#;=}Q!-=GI!#Gh?!,it=6Q!5:k,!#H1I!+o5g!,IxU!-@e9FO6O7O7SF!x+\!-D,;GO6O7SF8!#AoB=nQ!15H:!#AQq!+mu?!-@_OB012wi3M4__p9!sd$M!#:-e!#^r$!,gv&4Q!,gg4LQ@S!,fs%Q@Rf@O2Q27!->S,!#_m&4f7!#`T%!s5%Q2aO3!-vZ&!+oi0?Q!+oi/:Y!#CU32@!,fE$LfHQ18!&}L$!s6%J!sE&!$UW%8f@!#i%'!,gu$;!u70!tL&!&^Y%!#iW+@:!+pH$!ub47Q!6Yg$!4%H'!6b`$28!'B,&LQAJ!,KN$LQ18f>f!6]1&f?!#DsY!#E?r!-ANk!s+$w!s\$Mf!/bI%2b!/bI$F!/bY&h!+0G,p!$Ws$!w'&p!%&=$p!%':%3QF1QF!$i3+!#E5+!#f:&QF!1X4+3O2QF4Q1GfS!wS$fS!#E|21h!t=$p+02[p+02:!tl$p+02]!#FB0Gf=fKfWfX!0TA$!#F?01gp+01kp+021p+026p+02>p+02VOT!~Q$!#FX~!#FX7n!18r:!sO$!18l/fpQE>O2QEL!18\&p!#lk,QECO5SF9QEJ!18_$fyO!$w>+!'SC%yO!+0u%F:!sA$!$T'%f!+Sq$!sn$!#KJ$!1q]$GQEA!0DH$F!'0x$`!$1r%F!&hj/!tU$Q16O3SF>!xa/2!6U:$SF?!t9'd!t9%Gfq!#L]%!t=%@!#uS0!18{0E9!tl$QE9!18{/QE!/oY$nQE7!$Iv1!$]-%0120SFAO2SFBO2SFCO2SFDO2SFEO2SFFO2feQ6oQF:QFFfi!s1$;QFE!#kX2Ip!$eE$p!$g;$SFG!{j/FQFGO3SFHeSFIQFH!#kX2K!#O&0UO2SFJ!sg/QQFJO3SFKeSFLQFK!#kX2\!%;J,FM!s`/UQFMO3SFNeSFOQFN!#kU/!$f9%!#kK$FP!s^/WQFPO3SFQeSFRQFQ!#kK2Q!#kK1!'v+%!#fE'FS!st/^QFSO3SFTeSFUQFT!#gF%4HO2SFV!#gF+4!/$L+!#j%%!wR$W!#eS1FX!#g4/E^!#eQ3FY!#g45E^O!#eO2FZ!#jv+ZO2SF[!#jv/[!t]+D!+wL2F\!#ji2]!tT5]!#ji8]!tV5^!/B];!vI%DgO2SF_!$g42!1g,,!vX2CW!#9u2SF`!vU0CU!u#5a!vU6CU!t}5b!#jc+4O2SFc!#jc/5O!#jc36!t\5d!#j`27!t^5e!#j`87!t`5f!#A$G!#j`>!38?$!#R91@gO4SFg!#Qi3=]!,nv-!,oC'Ev!,o5/FhO4O4SFi!,\PZn!+OY{!12M2!5hu$Fj!#dg&Fk!#hbG!#jXVFj!#h#2Fl!t6C7!#RVC!#j<ME{Q!/%]'SFm!#SzC!#gb]!/%3F!,p]W!#g80!,:|4!#fJ~!#fJLLQ>Zf7O2Q7`QBCQ6bQ!#f=7!,:Q/!#f3/!'S#%!#Jt&!$2/$Q1LQ5Y!#f=,!79g%9O!#f5~!#f5P!6;S$!s0$!#f5'n!#f5+Z!#>10bO2SFo!#f5%Xp+01aO2SFp!#e~+Lp!%7b$SFq!#e~%rQ!0tf->_p+02YO2!s0'!$,<1Fs!sF&SFtQFq!t6+b!s=$p+02\Q!sJ$1DfBfTfUf!s3$Tp!%Y8%1cp+02;!#f]~!#f]4Q6oQF<QFDQ!#An$!#A3$!#@W$!#?}$!#?5$FVQFXQFYQFZQF[QF\QF]Q!#<B=F_QF`QFaQFbQFcQFdQFeQ!#993!#SGJ!#fC2!,Sw'b!-&x/Fu!#eO&!s/7!-&xU!-&i-9!s2:!#e?10f9!s1&7;f9!-Oj&!#;=&<7f9Q4|!#e5H=!0?L}!#:5%A!#e0'SFv!,n_^Fk!-$fG!#9}D!%O/D!0Gg^!0ur]<A!#bc=!#eSH!#9c:A!#e1G!%iXV?~!#{wG!,R7+!0rD~!0rDV!s+$wp!#_d_Lf9QBb!#:g$@qf;O2QBBQ1b!5,;/!0rU'!,p'+=MQ1LfC!/V}'EQ!/V}$!+W\'<G!'+|$!#{7,!#Nd$>3!0qw~!0qwqp!#\]&Fn!#<>%7!+e{&p+01e!#\]1l!#\]/f!#{['O3QFoQFpQFrQ7c!#<W%DQFsO2SFwfP!#;Y2!#{?$7!#;c/fBfHfTfU!#;^4!#>1$3p+02;p+02C!-FP_!#;mX=QFC!yg$8f0fr!-w++5p+01Af1O2SFxQ>8!%m?2Kp+01!5mI$5!s6,O2SFyp!+1f%FzO3SF{!sj%|!sj/!sW$f1O2Q>!vp$of1!#C3+sp!$Qq&!#g+&sQDWO3SF}!s9,w!&V%'!$Rf%s!#VF,3O2SF!3kL$!$W8&2f!2G%&t!s7%3SG0!&3V+!#WL$!%E%C!0#@$p!%e6%1U!uu,!s6%!%nK+G1O3!sI&nQG1p!'X9%!s:%!%Ei$MO!%EiC~fzO4SG2!%TK6!35K&p!&$^$SG3O!%TN2p+01D!wE$G4!%eu%!u4%S!zE$!u4,!s6%!%CD+G5!tx%Z!u4$!sn$YO2!-3Z$O3SG!~e,!%UB3p!&:-$SG!%_Y%!tW+E!tW%8!tW0!{v$[!tW,!s6%!&-x+G9!tW%[!tW$9!tu&!tW'!tT13!un2!&>/+!#H0&!1R3&Ef6O2SG!7N9%G:!3AS,!$zB,p+01F!%ap$!$md9V!%a1$SG;!$zE6<t!#a|%G;!0xb$!#Yi'!$S+%!1#A'f8O2Q>!sJ$!u;1H!'h`$!$i<'6{!s?&I!$32-!uU$8f:!#IL+B1!tm$O2!s0'!#IL1G!'mv$QG<!sN&SG=!|=%?!2#n&@p!#In$!v|${!s+$}i3N4Hlo!%YE$Ni3O4Hhi!s4%Oi3P3ECn!s3$Pi3Q3Wa!s@%Qi3R3N!&9[%RpB!%Z@g!yX,Mp!'\I$!yX'!s6%!yX%JO2SG>!yX%T!wP$>p!$Qy$!s:&!}?%L!}?E}fy!sR-O!&Bx,MO2SG!#hT%!~g$!,Om'p!&3w&!su$!&9s%P!{|2!+&$$G@!{|0Rp!'TZ$!uJ'!s6%!#gM+GA!u6%Y!uJ$!'Od%!{|:0!ti,!&t?,!-T9$!}~3!z;1C!sZ$O2SGB!|V4Cp!|J%Cp!|J=Ep+02SO2SGC!|P<U!sJ&O2SGD!|S8q!|S'D!'Bk$!|S;Fp+02TO2SGEQ<t!|Y5!ux$UO!$rr4!5<0$!|}%p!{t'F!|j1!s>$!$_8-p!+UB0SG!t,+!s0&!}#3!$ZC$QGH!sN&!wO%>p+02W!$Y`4Yp!$RX$p!$SX%G!,is'!yk$QGIO3SGJeQGJ!#m'2[!$=/4GK!sd/aQGKO3SGLeQGL!#m$2l!#m$,G!#m$/eQGMO3SGNeQGN!$YT5m!$YT2GO!se/gQGOO3SGPeQGP!#m+2a!#m+1!'k&%!v|,!$[n/nQGQO3SGReQG!1,L%Q8~!%Qi-8!&:^+!4%`/!%QR28!&:R@!42U/!&;v/j!%Tq1kO!#i021l!#\C2!#lf2m!%TqHmO!#i&1Q:2Q:3Q:4Q:5!#l`6Q!v$/D!4552!%]>$!v0<!wV%!+`W-GS!%T\EGS!tt4!#lW'D!%T\1E!vJ4!&Cu$!vJ>2G!%T\HG!tT3!#MdD!#lH8!1dv,Fgf7Q!#kW%GT!#X+Cn!#V'd!#W3<=gO7SGU!#Vld!#UJ:f!1{`$GV!sgZ7A!13a|GO7O7SGW!t'+=nO8SGX!#T}+SGY!#i7~!ycE>ZQ7O!,9P+GZQ@nQ!$3|18!$3|09`!$3|3@p!2C_%!1uS$9!$PP+!-Yo'@!#;x$[Q=v!|E/!s+/SG\!s51!+s+-!#i-_!#i$1jO!#i$&j!&Ad3j!#:'/!%`7%p!$0C%21!~h&5p+01\!sr&SG^!-E0$G^!sO+!sc$!~@$l!sL$fQfBfHfGp!#SI%!#zs%p+02K!1^$_!$0=X{!s+$}pB013N!s+$O!s+$P!s+$!z+$3!z+$!%]m=uf0fqfef]fUfQfGfFf>f6f5f4f2O!sP$!&$]2tQE4O3SG_!s9,xft!#Rr-|!5^p$!#Rr+O!$5L+fuQE2O3SG`!s9,yfu!se/}!2x#$!se,Q18f!#Qo%!%H_%!2{_%p!$r<0SGa!%w=1!5tl-Gb!s>$!#IXMQp!'o/$!#G4&!s6%!#@m$NO2SGc!#G4$XQ1nQGcp!&TN%!s:%!#I+$P!#IXCp+01Bf}!&%>7p!3Jo0p!#Q;%!#St6!+;x$Gd!#IE/Vp!'g8$!u7'!s6%!u7%SO2SGe!t{%]!u7$ep!'gN%!#St'f!}p-!#St5!$@k'!tT+H!tT%g!tT0Wp+01^!tT,!s6%!tT%TO2SGh!tT%^!tT$h!tr&!#SqFG!#Sq=H!#Sq$!3mU%Gi!#JM<I!#Sq?Y!#Sq&j!#JD6;f!#JD&j!-xx$!#JD:Jf8O2Q@dO!#J>3K!#Sq17X!s?&L!#Sq7FsO2QF!|o$8fB!-V''4!ya&J!+2}/p+01N!+3$2Q18fDp!$_P$!v|-!#Sq%pB113N!s+$O!s+$P!s+$Qp!#SLxPp!'}E$!y3'!s6%!y3%MO2SGk!y3%W!w'$kp!#R9%!s:%!|r%O!|rHAf|O4QGb!#SM-!xQ&!5E?-Gl!vo&G!$8G+!sC,mf!-Y$$f~p!#]0%!&/W2!4Mf-Gn!|,2!+6P$Go!|,0Up+01\!ux,!s6%!ux%RO2SGp!ud%\!ux$pp!%wL%!#Sz>!$~w+!tZ,q!&hY-1!$#q$!~?3!yO1FQGqO2SGr!|p:!t5'!7_0-GsO2SG!z\%QGt!}'=H!#]`&!sc/uO2SG!%U5<XQGu!}B%w!}B8c!}B'w!-35$!}B;I!sv&!4Y1-GxO2SGyQ;f!}X5J!tN+!sV-zO2SG{!#^a-H!~/'!#3@&!sU/|O2SG}!~+1QG|!#U1+?u!t1$O2!s0'!#Tw2!-`:%G~!sN&!x<%!+&N%!$&~-SH0!~s2!ug'!#TQ,SH1!#3-1MQH!s>$!#320!#Uv1]p!$k$$p!'{g$SH3O!#S#,ZQH3O3SH4eSH5QH4!#Uy2!2Q>,p!$M3$SH6!sg/eQH6O3SH7eSH8QH7!#U|120!#U|,H9!s`/iQH9O3SH:eSH;QH:!#V#421!#V#2H<!sh/kQH<O3SH=eSH>QH=!#V&2e!#V&1!+22%!vo,?!st-22QH?O3SH@eSHAQH@!3_F/!#T}'nO2SHB!#U$/!3s|+!#Pl'0O!$?22HC!#Q_2!3s|3SHD!#Qb81O!$?22HE!t`%f[O2SHF!t]+f\!tZ1f]!tW5G!tW/f!$Eo4HH!tT5f!$En4HI!#VP6XO2SH!688+QDT!t_1QD!3k84H!1b~/QD!$C{4H!3k%6D!$C{4H!wo,2HO2SHN!#VM/I!wo5J!t\5O!wo3!0Jd4HP!wo9!3lc4HQ!#VVT!#V9D!$|5E!$eT+!/N{5!#R[~!#R[F18f0Q!#d1$!#Pyz!}^$R!#P|%n!#P|3n!#5-/2!&Sf$p+01lp!$J<,5p+01`!#3T%!sY-O2SHS!#Q1$HS!s\+!yz$mp+030!sV$fUfCfIfHp!$[@&!tH$7p+02O!#Q1~!#Q183!xB%!#Q7fxf0ftfhf`fXfTfJfIfA!8Tx%5!#Q7'!&04[O2QF|!&l5%!#~g$f1QFz!#9N+!#~s$QO2SHT!#8\-HQHTO3SHUeSHVQHU!#:i2M!#:i0WO2SHW!sg/SQHWO3SHXeSHYQH!4yJ,!&=Z%SH!&?P/WQHZO3SH[eSH\QH[!#:_/E!1s#-H]!s^/YQH]O3SH^eSH_QH^!#:U2S!#:U1L!#:U2!$,e/`QH`O3SHaeSHbQHa!#70%2DO2SH!$RS+QE!%Ax1QE`!#5R4!$RO/QEa!#5P4!$RM0!%D>/!sF$f!#;q+\O2SHg!#;q/]!#7$31^!tT5!%CI3_!tV5!%CI0!%D5/!sF$j!0Hj;!%C?%!xn$!%C?,C!'+21QD!7@T3SH!3IG0E!-503SHm!tf1m!tf3n!#:@+6O2SHoQ2tQC\!#:628!tJ5p!#:629!tL5q!tL1!1ti2Hr!$8E1!#7K?!s%:!%+?;9!-tQ;!0hY$!-sC2CO3Q!1i4$!$EV&Hs!t+&!s/\!%+]T!s+%>of?!%DK8f2Q!1iH5!s+&!$Y{%6Q?xO4f?!ss'qf8!0Ki%?O2O4!sA-!s^1?!sL&>O2O4f5!/n~K!1hcD!1gug!$Yq'7C!#4#$tO!%Fa_Fv!0sFG!#o;<!$ClF!#pCD!%,UVHt!%,Ud!sj%!%,G+!$E2H!1jN^@!%,G\@4!/N~G!1gTD!1fiD!1eKD!%&WD!%%x,!1cl:O!$HX|!%%^5i3S5__x14!s5$Si3T!s5$5!s5$!-?5<B!0C]o!s%%!-qK%8f3f!6%H4A!37I06!s7$DO2Q2B!%%i5B!+zd$!#lu&BQDyO3!0Bl&!#tk0B!#tk3<!#tk1A2!8HV%fL!#tk$!&uJ+!t+&1nQ8PfD!#[R$LQ4KQ1GfD!1dh2!8Ut3=!sp%!%sf13!up2!ul$GfB!%%p,!0DF$@9!+60%!sV&OfB!370$!t>&?f@!1dbr!s+;!%%{q3!sb$3!-Cx;!s+$!2m23Gp!$0F$!6+Z-p+0!3?W$!sC$\!$av&Hu!#My+\!#H>0dO2SHv!#M|%!$K]$O2SHw!#^5/Jp+01F!#j,2!s;%2SHx!#^#/18QHx!$bH$HyQ1GfR!%&V$RQHxp!&yX&!t8$gp!#NA/Zp+029p!%&e&ap!%&V%2^!&z9$df=f@fBfJfVfW!/lo$Vp!#yn%!%'O$fp+020p+025p+02=p+02UOUpB!#O:~!#O:0SHz!'/1,F{p!$M:$nQFzp!#M6&{!/TI+!sG&f1QH{Q!sa+f{f1O2fSf1Q!#MJ$!#Lg$!#L=$!#Kc$!#Js$HcQHdQHeQHfQHgQHhQHiQ!#H3=HkQHlQHmQHnQHoQHpQHqQ!#EU0!#4[8!#X[2!$tGD!$/nD!$/,D!#>sD!$q:D!#<79E|!$tTH!$/L;!$qV/!$-B-!$-?~!$-?G!%Wd$!$+k0!#4iW!#Zm8HuQHvQHwQHy!~0&!~'$d!}o+^!~D$fCfBfV!-Ps$!}]12=!#Y]~!#Y]4O2!4|f%!#Y[$|QF=!%0i$@QFBQ1aQ!%2w$!%2g,p!%vR1!%2m&!%3\/!-;?%H|!#6%-2K!%3\$H}!ss+f!0T^%r!%3\,p!#k/$|Q??!sa,L!$tQ'!s9/!st$~Q7T!&b8$pB!-gU-!t5-p!#dx&!u&$I!u&-LQH~!sM0!-wP'!%5Z$!uO3M!tV5!8__%6gO!6a-,p!$+c$!-hH1!8_B$G!s\+!&d\$g:SI!s]-P!t15!8Z>$SI1Q8O!%9:$!s1$!&&/%f1!$I#%!'3{$!u$-fxp+02!,B$/xQGb!s6/|!4/]+!#:Z%A!2~e$!#:T+!#<2,!%:#$G!3JR$2O2fd!sm&y!tu$!'p^-!'#FIp!-Hq&Z!#|V$R!#|VGDp+01@!$-M;B!w,'!/0y$!,,P%!$-M3If1O2SI!$LN&N!$,h%I!&~n7!$,h+!y+&!so-!+|7$I4!s5&O!$,'DI!$,'=Jf6O2SI!#fP%I5!#z~<K!$,'?[!$,'%I6!#zg671!#EZ%I!7$k%!#EL'!#zg1Lf8O2!6G,%!#ws1!$,'18G!vh+!$Yv?!$M%$!'$y-I7!u#$O2Q!s0&!#z61I!5om%I8!sN&O2Q22!vy$!$+z~!$+z+p!/8B&Y!ze%Q!zeHC!'xz&Q!$Xf2!%Kb&!~j$Sp!-tC0p!&{&&!s{$!$Xi%!&'V'QGg!wF+!vZ$9O!$W{<V!$&o/!'9\$I!zX:GF!zO:Ip!$T6$SI!$aJ%I!$aJ=Jp!$#H%!zU;Z!sG&O2SI!$aP7@d!zX';fN!zX?Kp!%&{%71!z[5Lp!%+^&!z^,E!vW'!y\+!za/!s;$!zd,@T!sh'!s0&!zR3!$a\%I<p!$TC'!$#w$!$#<$!#~`$!#}|$!#}44HBQHCQHDQHEQHFQHGQHHQ!#z?1HJQHKQHLQHMQHNQHOQHPQHQ!#@n%!/$QU!#[H9C!%azD!0Df,SI=O7SI!1+|C=!#Ew,!#\iU!-qL$!'gt+I=!4+4K!8Nb+f1Q1Gf0!#OR&I?!#;n$!|F%!-ne,!{1$Gf2!sO&!#DF9<f0QHRp+02nfPfO!5<i%!$Gr~!$Gr2!#u[`zf0fvfjfbfZfVfLfKfCf;f:f9O!sT$!$Gj2yQGl!#>i-}!4KB+!|V&B!#>N$!#>i3!sU$zQGm!se/~!4PZ+!se&C!5XJ$!#R~,Am!$Ga'|QGn!$GO'G!&TW$!#7MGLp!,2A$!#63$!#7MFG!t[$!#?4;E!#7@'Ep!$bP$O!#?46Lf1O!#?1&Q!#?1&A!#?1@H!#?1,I9!sc&R!#>}DL!#>}=M!#>}$!8bq%IB!#7Q<N!#>}?^!#>}&C!#7K7!0I0&IC!%_O$!#7K:Of8O2Q8IO!#7H3P!#>}193!v\+!#>}E!32--ID!u#$O2Q!s0&!#7Q2!-xE%IEp!$5j+!#Zb,Nf;!zY2R!%c%/3O2Q2!,;$-!#?[~!#?[0Kp+01!,ZE$2T!{4HFp!'QU$QGq!$Du/Gs!ul&GQGup!#>L$!{>&Dp!#zt&!sx$8f0QG!5/|'!#<[&!#63$!/th&P!$C`>G|!#?]/!#eC$!{r3!#?]'}!{/:LQH0O2SI!'iB%IG!{07H!{#=]QH!$-w$IH!{$76!9#|&IHfQ!{$?N!sv&!#aT,O2Q@=!{85!tH,!sP/!{H-!{a+!|r'!{'/I!{[3QII!{\3!&^q-IJp!&,`%!s0&!{\3!6i0%IK!sN&!{\2M!tS&!3k?-IL!{o2QQILO!$BL?ap!%gb$p!'l8$SI!$p#/^QIMO3SINeQIN!$-^2!4J:,p!$l;$SI!$o~/iQIOO3SIPeQIP!$BF24!$BF,I!$oj/mQIQO3SIReQIR!$BC55!$BC2I!%^W/oQISO3SITeQIT!$-i2i!$-i1!,=i%!v`,!&MO-26QIUO3SIVeQIV!$'N%1jf[!y70!%\,,f!y{1!$'c-2!$-{3!$'`/<!8q:F<!8q:9p!$b]%!$>y-3!tN+!'C%/!$n>55!$n>H5!tJ4!1|k-!$B85!0P1/E4!v-2E2!v-@!wt%!#8t/!+4,EQIW!v@=!0S9%G?!$-y2N!tX?p+02O!v@IO!tJ3!#Ia[!#Hm~!#Hm,!3eh+5O3SIX!$#R'!sa?IXQ!0hV1!#IMPI?Q!#I2,QD!%nX$QDq!#I4D1!#_o%3!#bF$32fTfS!#I>~!#I>8!$@#%!#ID`}f0fyfmfef]fYfOfNfFf>f=f<!#ID'!$?w[i3U3A86pB213UO4O3i3V2R2!tG$Vi3W2R!'Kp$W!t121!t1@1!'J8/!&eU$FAf>Q6oQ?!9a[$!xB$2uQD{O2SIYQ18QD{!$NN%>!#=b$ZO2SI!4`J%QECQECO3SI\O2f6Q6oQI[QI\!s/$YQIZf1fCO1f2O4!%WR~!%WR+Q!#?o%!$|$:6Qf1Q9=!$5E-!|s@!0t^6=F!7TS%!}'&]Q3FQI!1Ny+!#pnJ!tz,!#>-%!&&X-y!6k=$!#6<-^QI!,$T$!#p51f0!1-f$Dp+02\O!6B8$!#n}~!#n}-4!s$3QF9eQ6oQEDQEIfC!s1$GQEHQ1aQEEQ1LQEF!#QJ+ufq!#@~'D{!#@t-O2QE<f]QE:!#iI+J!vK&!#I,EBp+01S!#I,$K!#I,Cf|!'-m+!%E]0!6+K&p!%F~$O!#Q/6Bf1O2QGdO3SI_!#H20!#P~-!/oF&!s`$G@QGg!#Pr@B!#Pr=C!#Pr$!&dn%I`!#Pr<D!#Pr?T!#Pr&a!'?0<HO2SIb!#Hz&af!57&/!#Hz2Ef8O2Q<qO!#Hj3F!#P|1!#>,$6!'6D$p+01G!#Q+F!'nQ-Ic!u9$O2Q!s0&!#HN2d!#:7$Id!sN&O!#qP,;p+02!5vt'f;QGuO!%6K$!#Pl~!#Pl2Ap+01R!ze%!-GVE{fw!sR-O!#iF,!%X=$!#hC%LfyO2QDGO!#i7/!&o5'QFxQGo!#i'=O!%B$+!4p~$!{=3!xH1A!#Aq%!zj:Bp!%DG$SI!&S%%Ie!zm7GB!zd<Sp!%C1$O2SIf!zg=GO2SIg!zg'f!9`$$!zg5CpQIb!z^/GC!zU41jfJ!#J#/GE!#hz4T!z[,Aq!tv$O2!s0'!zI3!'{I$QIh!sN&O2!#|M/U!s'$!zL'!s3$QGs!6#3&!sC%2!#|O$!#@Dasf0fofcf[fSfOfEfDf<!:3p$!#bb2E;!#7M+v!,/m'0QE9!#7M11LQF}QF~Q1aQG0QG_O2f0QG`!#aq%IW!wh$!{uHEp+01V!{I%N!#YcG@f{!#7_8!5Yu&p!,xN&Q!#7_-G8QI4O3SIi!#7V<p!+lJ+!sZ%oQIF!#7Y@E!#7Y=F!#7Y$!/cN%Ij!#7Y<G!#7Y?W!#7Y&!'by7>!9`u&Ik!,\O$!#7O:Hf8O2Q;cO!#7O3I!%TD2D!s?&J!#7G@=Vp!%Ie%!s0&!{j3l!{j&l!sN&O!#X]0G!#a;3K!#a;3!#7e'!#rR%!#7e&<QH0O!%G2-!#7k~!#7k2Dp!%^4AG2QIW!#aB0aO!#aB'bf|O2Q!%]v&!#a3$!4JT'QG4QI!$}XA!6fM-Imf0O2QG7O2Q!{C3!v{1DQIm!zk<EQGnO2SIn!zl&n!#7X7!'\|<VQG!'Jh$Io!%\&?Io!%\&:Gt!%[y1Gv!zR/{QGy!#`;1GxQG<O2Q!%[2$!yo-FQG!#o`+G!#E</Q!$1o&QG|p+02!-,&'QG|QG|!674'G|!#6}&!#PIgvf0frfff^fVfRfHfGf?!:?:%!#PIc!%~R~!%~R;!xs'!s%-!+ceD!s+%50!2&d-!2xzQ6!s6'|!2'Q16!sU:51!29T2O!0nfZ5L!2yPG!$D7f!&`OD!%LA^!&`3F!%K^,!2xD-O!+L+zB!4'6Jf6!2xZ$?FQGZQ!+L274!+L24!%KG-8f6!#Ch$[Q1G!4&#$!#]W1!s+A!$EKH!&57>Fn!%w++Fw!&3M3\p+02Y!%vh$!%vf72;!$EJ~!$EJ5!|E$!s2$!2y<-!#8c$D~!#8c/E0O4O3f9!$E|$!#6/&!#]MBi3X3Hk!#6+$X!sSC!sL$P!sL'11!sy;Y2!sx&Y!sx+!sR-!'R|$pB2133!s+$!1q:$R!+<2@jf{!#>6$4O4O2fY!u]&Fi3Z2T!t<%Z!u6HG!sLH@!sLHA!uV7!sL4H!sLHB!sLCi3[3ACa!sS$[!syHC!syE\2W!v[%\!sRE]2L!sR%]!tLHD!sLHE!y9?!sL+I!sLCi3^4big!tn%^!z5Ci3_2L2!s2$_i3`4big!s4%`Q4;Q@@O1g01gTQ@@!2NyN!9is$:Q1YO1SIpO2Q!9im'I!%oM%!#oi%=!s7$SI!4h;1!9i8%2q!sH%!#pX4!9iW,!sb0!sC$!#?2,!1/Jg!1-U,!4b'D!$ne:!'3DA!20i$A|!#p/'!#r&C!+zIC!4_4[@x!1-,G!4]nD!4\ND!4\/D!4[Lg!1&z+!wKC!0B1'!0A~%YO1!0A3+!4[K~!4[KC!s+$!$p7RLQ!1'?$@{Q3!7Z|%!1'64j!+eJ0=I!s^$}f<O2Q=LQ=NQ=OQ!4ZL-!1&=$8Q@~!}4$!#@LQ!}`'!$lbR!1&8^3q!1&87fOfFQ!1&%5!4Xp^!6YwA!s+$r!vj-@!vj&@!vj&e!+ec$a2XIpB213aQ!5^[$?O2QA1!4Xt%!3$TqAIQAKf0Q=w!3>,$fCfPfQ!$bK$D!2m6,Kp!$8{&H!0cD+GO2fMf9f<!4/n'SfY!4/p$frfv!%VQ$@!0cAx!0c$$!,^q~!,^q&!/}&'!5{%'AjfC!$yM$O1O3fC!5xH&!'q[/!,Vv`1C!,Vv~!,VvU!5x?4!'rti!5wCF!6+N+{Q!$|d%!6`,'|O!6+K'2dQ2d!y'e!6,t2f!9d8-!6,M9!0[S$!#\J+!tu'!6,D'E!6,D'~!&IV%!se+!#^D$@!%?h%!sh2!sQ%!6,G5Ir!6,G4<Q3gfE!0Ue$IsO!6,G8<Q!sA$!4Ui$!'^@,!#y%%!6,GNIt!6,G3IrQIt!6,Ggp+01BfHQ!%a}&1BfH!1mX&SIufH!}G,Iu!sA$G!}G&!/zF-!}JNBV!6`o~!6`oBIu!u&&fH!0%V&!vc0!tS'6!t?'!6+u$!-35zE!-35'!4X>1!'~c:!6+-n!v$$!'z{@!0+A$!s2%QB!:F+,!{+$O!'rQ5!#3]4f0!0|a&2Q3s!~:<!4A`$!~:>@!~:+y!-uG%!~:-fz!9ac$!~7Mv!|c$SIw!~:07Q3gf@!~:&x!~::7Q!sA$2e!5q>%!~-Sy!~-%2QIw!u^,!#6Uh!~a$f4!~`SA!:ZA$:Uf=!~W%zfG!~W-zfG!4Eg$!~W$!,\L$1@!#<{rG!#<{,!#3%~!#3%B!+ra%4fG!0<?&!#3%0!~m}!+LN'1F!~m~!~m>!+LND1!+LN-!w~%!+zd,!#3#+~!#3#Nf2f3n0112E01!|3'{pB!'6n$!{xg!#40H^!-vw$!#40;D!#40'}!-r]%!#40-~Q2D!#40O|!#40%}!#40/;Q3gfD!#40%~!#409;Q!sA$!#?D$!&@K,!$1S%!#4<NJ0!#4<'}!uj,:aQ!6AW2!{]S!2Rl4!9;OOJ1!zo>!2QmFe!xc0IvQIyO2QIv!#6q/!y}~I|QJ0O2QI|!vuA!u_e!|I-10!70$$Ei3b2UPpB213bi3c4DOWN!s4$c!#I1t!#JW+}!#JW3!{$$!6O|I!6-A$!}7>A!}7+z!'$c%!}7/{Q4G!}7OJ2!#IR48Q3gfA!}4%J3!}4:8Q!sA$2eQ!6By$!}$S4!#IF3J2QJ4!#IFe!3e|+Q!211$DO2!3f+_?K!#<y~!#<yB?Jf|O4!u/$z!#Hyx?G!#<Ay!3lWFe!s/$q!#aj%:g!:YR$!6KS~f{fzO4Q!6JV2!t{Efw!+DzmzfyO4Q!6HFRfz!6HE:fz!+Ct:z!+Ct-!6Gc~!tp%!6GC$J5Q!6FiEJ5!6Fi6f!6Fh:!t&$!uA'SJ6Q!6F+9!6E^\fxfwO4Q;8O4SJ7!6Da8J7!u#2yfx!6D`8?7!tz+8Q;@!tz/!6CfSfw!6Ce2J9QJ!%[J&2fxfw!6Cd:!sa$!xp+!6C#/J9O2Q;EQ!6BY-;GQ;H!#F]%yQ;JO3f1Q;K!1~@~0!#9Q%!s%/!%oC2d!1e1,!'tF,J:!sP&J:!0q$=!3G{,?A!1#d'!$5W&5!'46K!'jZ@MQ!7/V-!#s|B!+00e!'hX5<:f7O6O6!2\+XM!29p1O7g01i!sY8O5!+/{[5L!%oZG?!#zGK!#{W:g!s@<}!4i+%!t$C!8Y8D!$8R,!%9eCF!+/:+!#x1i!#wwB!|uD!+/$$0O!#w\,3Tf!uD$!#I>$Bf1!#Dp$!:o\%Lf8Q18f3!,KD&Lf:Q!4k1$!$G1%LQ5U!+cl$!,^C,!8Vv%4Q10f6Q9`!$I1,!#wj`!#wXA!#wR42e!;>c$2!#wM&!2o6%Hf>fB!#wD'!#s2$!#sPq!wZ$!$VH$!6>[rQ!$w5A!zXE!7_/Rf0!7^w-!v`$!7^z_!'hkl!tl$uQ;2O3Q3SQ!4M=$0!#?D/0fv!#;m$J6Q1LQ!6^B$!4D,$!#=;+!4'1$!#=v%fvfu!sY&8Q1LQ;>Q1GfvfvO2SJ;O2SJ<O2!#=l$J8QJ<fsQ!4E@$J;Q!4D~r!x[BDE!x1ASJ=!v-$G!x1$!$fZ$;SJ>!%U]&!x4x!#<N%;8f0!3`F%D!$A[+!tf$q!#Tq0f!7]w&!8s'$Ei3d3Xl!sz$3!t-%6i3e2X!s2$3ei3f2Xr!s2$fi3g2W!s>%gi3h3NB!2@;$hi3i2H!s2%i!$>r>213!u,%G!9k15;|O4O2g01i]f!7fD'nQ6pf4O2SJ!5K&+0QJ?O3SJ@eQJ@!%2D+!9]A%SJ!3;s+4QJAO3SJBeQJB!%1P+6<!%1}$J!5,l+6QJCO3SJDeQJ!5,i&6!-%7+=Q6uO3SJEeQJE!ya0!8v9?!uS&!yj3!8={q7{!#;3O!#:y&!tp/!8=5'!8='&6!%3D3!#9&3!1\i+7!5ci&EQ1nQ?4!#x0$fuf>f=fT!8Ij`!s+$i!%hF$212Ki3j2H!zB%!|-%gi3k2!8{$$3!|:%ZQ3a!9rt&g01kG!s3%!%7@-fh!%7=,!,Gc$!$]l,J!53++5QJFO3SJGeSJHQJG!$WT0!$X+,!&P{$EO2SJ!53D,!;T\%16QI!+Y}2J!8E&0!+[]4J!8E&0I!&?/2JL!y{b!%1~WSQ!7R93!ziN!$=FE6W!#CP,!{;`1LQ!:2z$0!%$l%87!vj&6c!{BL!sk%1dfkO2Q1Gfk!&M?+f=Q5TO2fmf=f8fL!{NUSJMQ!ylAJIQJJQJKQJL!$]y4!#M|$!xT+6S!vL;Q65!,W3SXSJNO4O6Q3g!|Z/o!|Z&JMQ!sF%i3l2H!}@$3li3m2J!,W5$m!+H]%Q4Ff3O2!#\gZ4C!#\3$!:`\Dfc!#\3mf!:c<&fc!#\2Mf!#\29gff!#\2:f!+y$;f!/B1-<!;NB,!/AtCfb!#\[defdO4SJOfcO4fb!#\Z@O!ui6ffefd!ui9e!1r\$!ui5dfd!ui+dQ@>!ui,c!ui;fa!#]#[d!uQ'SJPfa!#\~7P!uK2efdfcfb!uK7d!6mk$!uK5c!/Zy'0fcQ;m!uK'b!,Y:$!uK/f`!#]QRcfbO4faO4f`!#]P$QQJQ!t}+!t{%af`O5SJR!u$3c!5CR$!#_,%S!u'0bfbO3SJ!#=l&bQ3WO3SJUO2SJVQ1GfafaO2SJWO2SJXO2SJY!#^8+Q!%yh$JRQJYf_!s1$SQJXf^!s1$VQJWQ??QJTQJ!&V~%!v$$3!#=4/g!#=4-`!#=42!8Q,+4QJZO3SJ[eQJ[!%J154G!%J1-4!+n7+4!5I81!%J%/2!8^<@!+-H/!%Ig'!&>P$tQ9;!t1'L!t1=f!'<1@I!&TZ1QJ=QJ>f0fi!#JbSX!#J'+!s$%i3n2J!,gM$n!#Ob21!#Ob<!#w}Y!;7,6f4!;5j&!;4kF!#D/$P!tPa!#4=$bfafcf`f_!y|&fQ1oQ3U!/vE%!#w''3MQ3!;8a$!z5,!;8#C!/`/Af!/`+-;j!#51+!/_rMeQ2efb!#YY$!#OR'!v6a!#5$$af`fbf_f^!;Q7%ef^!;Q72b!uUB`!uU/h!uU,_!uUNi3o2He!zX$oi3p3Hk!$fe$p!#P`>!$c}$q2Hk!sR$q!$eEF20!$dwDr1!$|C$r!sQ'!$lW<s2Z!$|]$s!tKCi3t2Z7!sR$t!sREu2AZ!sR$u!sREv2L!tR%v!sREw2W!sR%w!sR?!3`j$x2Hp!sR$x!s+$U!s+$9i3y2N!tj%yi3z2HT!s2$!2@m$H!s+$V!s+$L!s+$Ji3{2r!tN$3{i3|2pl!s2$|i3}6prefi!t+%}!sT$Io").
Qed.




Lemma zrepeat_nil : forall c n, n <= 0 -> zrepeat c n = [].
Proof. intros. Local Transparent zrepeat. unfold zrepeat. replace (Z.to_nat n) with 0%nat by lia. reflexivity. Qed.
Local Opaque zrepeat.

Lemma pad_exact : forall o c w l, w - l < 256 ->
  pad o c w l 0 = Some (o ++ zrepeat c (w - l)).
Proof.
  intros o c w l Hw. unfold pad. change (negb (Z.land 0 (Z.lor LEFT_ADJ ZERO_PAD) =? 0)) with false. cbn [orb].
  destruct (Z.leb_spec w l).
  - rewrite zrepeat_nil by lia. rewrite app_nil_r. reflexivity.
  - rewrite pad_loop_eq. unfold PAD_FUEL. cbn [wloop]. cbn [fst].
    replace (256 <=? w - l) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma zlength_zrepeat' : forall c n, zlength (zrepeat c n) = Z.max 0 n.
Proof. intros. Local Transparent zrepeat. unfold zlength, zrepeat. rewrite repeat_length. lia. Qed.

Lemma Forall_zrepeat : forall (P : Z -> Prop) c n, P c -> Forall P (zrepeat c n).
Proof. intros P c n Hc. Local Transparent zrepeat. unfold zrepeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst. exact Hc. Qed.
Local Opaque zrepeat.

Lemma isdig_0 : isdig CHR_0. Proof. unfold isdig, CHR_0. lia. Qed.

Lemma W9_DIGk : forall big i, W9 big -> exists k, DIGk (znth big i) k /\ 0 <= k <= 9.
Proof.
  intros big i WB. pose proof (WB i). apply (DIGk_exists (znth big i) 9); [| lia]. unfold NB in H. change (10^9) with 1000000000. lia.
Qed.


Lemma fint_body_spec : forall big a0 d o k, W9 big -> DIGk (znth big d) k -> 0 <= k <= 9 ->
  exists txt, fmt_fp_fint_body big a0 (d, o) = Some (d + 1, o ++ txt) /\ Forall isdig txt /\
    zlength txt = (if d =? a0 then Z.max k 1 else 9).
Proof.
  intros big a0 d o k WB D Hk. pose proof (WB d) as Hv. unfold fmt_fp_fint_body.
  destruct (fmt_u_spec (znth big d) (zrepeat 0 37) 9 k ltac:(lia) D ltac:(lia)) as [b1 (E1 & L1 & D1 & U1)].
  { rewrite zlength_zrepeat; lia. }
  rewrite E1. rewrite zlength_zrepeat in L1 by lia.
  destruct (Z.eqb_spec d a0) as [->|NE].
  - cbn [negb]. destruct (Z.eqb_spec (9 - k) 9) as [K0|K0].
    + assert (k = 0) by lia. subst k. eexists. split; [reflexivity|]. unfold out. split.
      * apply zsub_Forall; try (rewrite ?zlength_zupd; lia). intros i Hi. replace i with 8 by lia. rewrite znth_zupd_eq by lia. apply isdig_0.
      * rewrite zlength_zsub by (rewrite ?zlength_zupd; lia). reflexivity.
    + eexists. split; [reflexivity|]. unfold out. split.
      * apply zsub_Forall; try lia. intros i Hi. apply D1. lia.
      * rewrite zlength_zsub by lia. lia.
  - cbn [negb]. destruct (zfill_spec (9 - k) b1 ltac:(lia) ltac:(lia)) as [b2 (E2 & L2 & F1 & F2)]. rewrite E2.
    eexists. split; [reflexivity|]. unfold out. split.
    + apply zsub_Forall; try lia. intros i Hi. destruct (Z.lt_ge_cases i (9 - k)).
      * rewrite F1 by lia. apply isdig_0.
      * rewrite F2 by lia. apply D1. lia.
    + rewrite zlength_zsub by lia. reflexivity.
Qed.

Lemma fint_spec : forall big a0 r o k, W9 big -> 0 <= a0 <= r -> r - a0 <= 128 -> DIGk (znth big a0) k -> 0 <= k <= 9 ->
  exists txt, fmt_fp_fint BIG_FUEL big a0 r (a0, o) = Some (r + 1, o ++ txt) /\ Forall isdig txt /\
    zlength txt = Z.max k 1 + 9 * (r - a0).
Proof.
  intros big a0 r o k WB Har Hw D Hk. rewrite fmt_fp_fint_eq.
  destruct (owloop_total (fun st : Z * list Z => fst st <=? r) (fmt_fp_fint_body big a0)
    (fun st => a0 <= fst st <= r + 1 /\ exists acc, snd st = o ++ acc /\ Forall isdig acc /\
               zlength acc = (if fst st =? a0 then 0 else Z.max k 1 + 9 * (fst st - a0 - 1)))
    (fun st => r + 1 - fst st)) with (fuel := BIG_FUEL) (s := (a0, o)) as [[d' o'] (E & (R' & [acc (Eo & Facc & Lacc)]) & C)].
  - intros [d o1] (R1 & [acc (Eo1 & F1 & L1)]) C1. cbn [fst snd] in *. subst o1. apply Z.leb_le in C1.
    destruct (W9_DIGk big d WB) as [kd [Dd Hkd]].
    assert (KD : d = a0 -> kd = k).
    { intros ->. destruct D as [[A1 A2]|[A1 A2]]; destruct Dd as [[B1 B2]|[B1 B2]]; try lia.
      destruct (Z.lt_trichotomy kd k) as [LT|[EQ|GT]]; [| exact EQ |].
      - exfalso. assert (10 ^ kd <= 10 ^ (k - 1)) by (apply Z.pow_le_mono_r; lia). lia.
      - exfalso. assert (10 ^ k <= 10 ^ (kd - 1)) by (apply Z.pow_le_mono_r; lia). lia. }
    destruct (fint_body_spec big a0 d (o ++ acc) kd WB Dd Hkd) as [txt (Eb & Ft & Lt)].
    rewrite Eb. eexists. split; [reflexivity|]. cbn [fst snd]. split; [| lia]. split; [lia|].
    exists (acc ++ txt). split; [now rewrite app_assoc|]. split; [apply Forall_app; split; assumption|].
    rewrite zlength_app, L1, Lt. destruct (Z.eqb_spec d a0) as [->|NE].
    + rewrite (KD eq_refl). replace (a0 + 1 =? a0) with false by (symmetry; apply Z.eqb_neq; lia). lia.
    + replace (d + 1 =? a0) with false by (symmetry; apply Z.eqb_neq; lia). lia.
  - cbn [fst snd]. split; [lia|]. exists []. rewrite app_nil_r, Z.eqb_refl. repeat split; auto.
  - cbn [fst]. unfold BIG_FUEL. change (Z.of_nat 130) with 130. lia.
  - rewrite E. cbn [fst snd] in *. subst o'. apply Z.leb_gt in C. assert (d' = r + 1) by lia. subst d'.
    exists acc. split; [reflexivity|]. split; [exact Facc|]. rewrite Lacc.
    replace (r + 1 =? a0) with false by (symmetry; apply Z.eqb_neq; lia). lia.
Qed.

Lemma ffrac_spec : forall big z d p o, W9 big -> z - d <= 129 -> 0 <= p ->
  exists d' p' acc, fmt_fp_ffrac BIG_FUEL big z (d, p, o) = Some (d', p', o ++ acc) /\ Forall isdig acc /\
    zlength acc = p - Z.max p' 0 /\ p' <= p.
Proof.
  intros big z d p o WB Hw Hp. rewrite fmt_fp_ffrac_eq.
  destruct (owloop_total (fun st : Z * Z * list Z => let '(d0, p0, _) := st in (d0 <? z) && (0 <? p0)) (fmt_fp_ffrac_body big)
    (fun st => let '(d1, p1, o1) := st in z - d1 <= 129 /\ p1 <= p /\ exists acc, o1 = o ++ acc /\ Forall isdig acc /\ zlength acc = p - Z.max p1 0)
    (fun st => let '(d1, _, _) := st in Z.max 0 (z - d1))) with (fuel := BIG_FUEL) (s := (d, p, o)) as [[[d' p'] o'] (E & (R1 & R2 & [acc (-> & Facc & Lacc)]) & C)].
  - intros [[d1 p1] o1] (Q1 & Q2 & [acc (-> & F1 & L1)]) C1. apply andb_prop in C1. destruct C1 as [C1 C2]. apply Z.ltb_lt in C1. apply Z.ltb_lt in C2.
    unfold fmt_fp_ffrac_body.
    destruct (W9_DIGk big d1 WB) as [kd [Dd Hkd]]. pose proof (WB d1) as Wd.
    destruct (fmt_u_spec (znth big d1) (zrepeat 0 37) 9 kd ltac:(lia) Dd ltac:(lia)) as [b1 (E1 & L1' & D1 & U1)].
    { rewrite zlength_zrepeat; lia. }
    rewrite E1. rewrite zlength_zrepeat in L1' by lia.
    destruct (zfill_spec (9 - kd) b1 ltac:(lia) ltac:(lia)) as [b2 (E2 & L2 & G1 & G2)]. rewrite E2.
    eexists. split; [reflexivity|]. split; [| lia]. split; [lia|]. split; [lia|].
    exists (acc ++ zsub b2 0 (Z.min 9 p1)). unfold out. split; [now rewrite app_assoc|]. split.
    + apply Forall_app. split; [exact F1|]. apply zsub_Forall; try lia. intros i Hi.
      destruct (Z.lt_ge_cases i (9 - kd)); [rewrite G1 by lia; apply isdig_0| rewrite G2 by lia; apply D1; lia].
    + rewrite zlength_app, L1, zlength_zsub by lia. lia.
  - split; [lia|]. split; [lia|]. exists []. rewrite app_nil_r. repeat split; auto. unfold zlength. cbn [length]. lia.
  - unfold BIG_FUEL. change (Z.of_nat 130) with 130. lia.
  - rewrite E. exists d', p', acc. split; [reflexivity|]. split; [exact Facc|]. split; [exact Lacc| exact R2].
Qed.


Definition isdigdot (c : Z) : Prop := isdig c \/ c = CHR_dot.

Lemma emit_f_spec : forall o big a r0 z p k, W9 big -> 0 <= r0 -> r0 - 128 < a -> a < z -> z <= 128 -> 0 <= a -> 0 <= p <= 40 ->
  (r0 < a -> znth big r0 = 0) -> DIGk (znth big a) k -> 1 <= k <= 9 ->
  exists txt, fmt_fp_emit_f o big a r0 z p 0 = Some (o ++ txt) /\ Forall isdigdot txt /\
    zlength txt = (if a <=? r0 then k + 9 * (r0 - a) else 1) + (if p =? 0 then 0 else 1) + p.
Proof.
  intros o big a r0 z p k WB Hr0 Har Haz Hz Ha Hp Hbelow D Hk. unfold fmt_fp_emit_f.
  set (a0 := if r0 <? a then r0 else a).
  assert (A0 : (a <= r0 /\ a0 = a) \/ (r0 < a /\ a0 = r0)) by (subst a0; destruct (Z.ltb_spec r0 a); lia).
  assert (K0 : exists k0, DIGk (znth big a0) k0 /\ 0 <= k0 <= 9 /\ Z.max k0 1 = (if a <=? r0 then k else 1)).
  { destruct A0 as [[H1 ->]|[H1 ->]].
    - exists k. split; [exact D|]. replace (a <=? r0) with true by (symmetry; apply Z.leb_le; lia). lia.
    - exists 0. rewrite (Hbelow H1). split; [left; lia|]. replace (a <=? r0) with false by (symmetry; apply Z.leb_gt; lia). lia. }
  destruct K0 as [k0 (D0 & Hk0 & MK)]. clearbody a0.
  destruct (fint_spec big a0 r0 o k0 WB ltac:(lia) ltac:(lia) D0 Hk0) as [t1 (E1 & F1 & L1)]. rewrite E1.
  change (Z.land 0 ALT_FORM =? 0) with true. cbn [negb orb].
  set (o2 := if negb (p =? 0) || false then out (o ++ t1) [CHR_dot] else o ++ t1).
  assert (O2 : exists t2, o2 = o ++ t2 /\ Forall isdigdot t2 /\ zlength t2 = zlength t1 + (if p =? 0 then 0 else 1)).
  { subst o2. destruct (Z.eqb_spec p 0); cbn [negb orb].
    - exists t1. split; [reflexivity|]. split; [| lia]. eapply Forall_impl; [| exact F1]. intros c Hc; left; exact Hc.
    - exists (t1 ++ [CHR_dot]). unfold out. rewrite app_assoc. split; [reflexivity|]. split.
      + apply Forall_app. split; [eapply Forall_impl; [| exact F1]; intros c Hc; left; exact Hc|]. constructor; [right; reflexivity| constructor].
      + rewrite zlength_app. unfold zlength. cbn [length]. lia. }
  destruct O2 as [t2 (-> & F2 & L2)]. 
  destruct (ffrac_spec big z (r0 + 1) p (o ++ t2) WB ltac:(lia) ltac:(lia)) as [d' [p' [t3 (E3 & F3 & L3 & P3)]]].
  rewrite E3. rewrite pad_exact by lia.
  exists (t2 ++ t3 ++ zrepeat CHR_0 (p' + 9 - 9)). unfold out. split; [rewrite <- !app_assoc; reflexivity|]. split.
  - apply Forall_app. split; [exact F2|]. apply Forall_app. split; [eapply Forall_impl; [| exact F3]; intros c Hc; left; exact Hc|].
    apply Forall_zrepeat. left. apply isdig_0.
  - rewrite !zlength_app, zlength_zrepeat', L2, L1, L3, MK. destruct A0 as [[H1 ->]|[H1 ->]].
    + replace (a <=? r0) with true by (symmetry; apply Z.leb_le; lia). lia.
    + replace (a <=? r0) with false by (symmetry; apply Z.leb_gt; lia). lia.
Qed.

Lemma owloop_S : forall {A} (c : A -> bool) (b : A -> option A) n s,
  owloop c b (S n) s = (if c s then match b s with Some s' => owloop c b n s' | None => None end else Some s).
Proof. reflexivity. Qed.


Lemma eloop_rest_spec : forall fuel big a z d p o, W9 big -> a < d -> (1 <= fuel)%nat -> z - d < Z.of_nat fuel ->
  exists d' p' acc, fmt_fp_eloop fuel big a z 0 (d, p, o) = Some (d', p', o ++ acc) /\ Forall isdig acc /\
    zlength acc = Z.max p 0 - Z.max p' 0 /\ p' <= p.
Proof.
  intros fuel big a z d p o WB Had Hf1 Hf. rewrite fmt_fp_eloop_eq.
  destruct (owloop_total (fun st : Z * Z * list Z => let '(d0, p0, _) := st in (d0 <? z) && (0 <=? p0)) (fmt_fp_eloop_body big a 0)
    (fun st => let '(d1, p1, o1) := st in a < d1 /\ p1 <= p /\ exists acc, o1 = o ++ acc /\ Forall isdig acc /\ zlength acc = Z.max p 0 - Z.max p1 0)
    (fun st => let '(d1, p1, _) := st in if (d1 <? z) && (0 <=? p1) then z - d1 else 0)) with (fuel := fuel) (s := (d, p, o))
    as [[[d' p'] o'] (E & (R1 & R2 & [acc (-> & Facc & Lacc)]) & C)].
  - intros [[d1 p1] o1] (Q1 & Q2 & [acc (-> & F1 & L1)]) C1. rewrite C1.
    apply andb_prop in C1. destruct C1 as [C1 C2]. apply Z.ltb_lt in C1. apply Z.leb_le in C2.
    unfold fmt_fp_eloop_body.
    destruct (W9_DIGk big d1 WB) as [kd [Dd Hkd]]. pose proof (WB d1) as Wd.
    destruct (fmt_u_spec (znth big d1) (zrepeat 0 37) 9 kd ltac:(lia) Dd ltac:(lia)) as [b1 (E1 & L1' & D1 & U1)].
    { rewrite zlength_zrepeat; lia. }
    rewrite E1. rewrite zlength_zrepeat in L1' by lia.
    replace (negb (d1 =? a)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; lia).
    set (sb := if 9 - kd =? 9 then (9 - kd - 1, zupd b1 (9 - kd - 1) CHR_0) else (9 - kd, b1)).
    assert (SB : exists s2 b2, sb = (s2, b2) /\ 0 <= s2 <= 8 /\ zlength b2 = 37 /\ forall i, s2 <= i < 9 -> isdig (znth b2 i)).
    { subst sb. destruct (Z.eqb_spec (9 - kd) 9).
      - eexists _, _. split; [reflexivity|]. split; [lia|]. split; [rewrite zlength_zupd; lia|].
        intros i Hi. replace i with 8 by lia. replace (9 - kd - 1) with 8 by lia. rewrite znth_zupd_eq by lia. apply isdig_0.
      - eexists _, _. split; [reflexivity|]. split; [lia|]. split; [lia|]. intros i Hi. apply D1. lia. }
    destruct SB as [s2 [b2 (-> & S2 & L2 & D2)]].
    destruct (zfill_spec s2 b2 ltac:(lia) ltac:(lia)) as [b3 (E3 & L3 & G1 & G2)]. rewrite E3.
    eexists. split; [reflexivity|]. split.
    + split; [lia|]. split; [lia|]. exists (acc ++ zsub b3 0 (Z.min (9 - 0) (p1))). unfold out. split; [now rewrite app_assoc|]. split.
      * apply Forall_app. split; [exact F1|]. apply zsub_Forall; try lia. intros i Hi.
        destruct (Z.lt_ge_cases i s2); [rewrite G1 by lia; apply isdig_0| rewrite G2 by lia; apply D2; lia].
      * rewrite zlength_app, L1, zlength_zsub by lia. lia.
    + destruct ((d1 + 1 <? z) && (0 <=? p1 - (9 - 0))) eqn:CC; [|lia].
      apply andb_prop in CC. destruct CC as [CC1 CC2]. apply Z.ltb_lt in CC1. lia.
  - split; [lia|]. split; [lia|]. exists []. rewrite app_nil_r. repeat split; auto. unfold zlength. cbn [length]. lia.
  - destruct ((d <? z) && (0 <=? p)) eqn:CC; [|lia]. apply andb_prop in CC. destruct CC as [CC1 CC2]. apply Z.ltb_lt in CC1. lia.
  - rewrite E. exists d', p', acc. split; [reflexivity|]. split; [exact Facc|]. split; [exact Lacc| exact R2].
Qed.

Lemma eloop_S : forall n big a z fl d p o,
  fmt_fp_eloop (S n) big a z fl (d, p, o) =
  (if (d <? z) && (0 <=? p) then match fmt_fp_eloop_body big a fl (d, p, o) with Some st => fmt_fp_eloop n big a z fl st | None => None end
   else Some (d, p, o)).
Proof. reflexivity. Qed.

Lemma emit_e_spec : forall o big a z p ebuf0 estr k, W9 big -> 0 <= a -> a < z -> z <= 128 -> 0 <= p <= 40 ->
  DIGk (znth big a) k -> 1 <= k <= 9 -> 0 <= estr <= 12 -> zlength ebuf0 = 12 ->
  exists txt, fmt_fp_emit_e o big a z p 0 ebuf0 estr = Some (o ++ txt ++ zsub ebuf0 estr (12 - estr)) /\ Forall isdigdot txt /\
    zlength txt = 1 + (if 0 <? p then 1 else 0) + p.
Proof.
  intros o big a z p ebuf0 estr k WB Ha Haz Hz Hp D Hk He HLe. unfold fmt_fp_emit_e.
  replace (z <=? a) with false by (symmetry; apply Z.leb_gt; lia).
  change BIG_FUEL with (S 129%nat). rewrite eloop_S.
  replace ((a <? z) && (0 <=? p)) with true.
  2:{ symmetry. apply andb_true_intro. split; [apply Z.ltb_lt; lia| apply Z.leb_le; lia]. }
  unfold fmt_fp_eloop_body at 1.
  pose proof (WB a) as Wa.
  destruct (fmt_u_spec (znth big a) (zrepeat 0 37) 9 k ltac:(lia) D ltac:(lia)) as [b1 (E1 & L1 & D1 & U1)].
  { rewrite zlength_zrepeat; lia. }
  rewrite E1. rewrite zlength_zrepeat in L1 by lia.
  replace (9 - k =? 9) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite Z.eqb_refl. cbn [negb]. change (Z.land 0 ALT_FORM =? 0) with true. cbn [negb]. rewrite Bool.orb_false_r.
  set (o1 := out o (zsub b1 (9 - k) 1)).
  set (o2 := if 0 <? p then out o1 [CHR_dot] else o1).
  set (o3 := out o2 (zsub b1 (9 - k + 1) (Z.min (9 - (9 - k + 1)) p))).
  assert (O3 : exists t3, o3 = o ++ t3 /\ Forall isdigdot t3 /\ zlength t3 = 1 + (if 0 <? p then 1 else 0) + Z.min (k - 1) p).
  { subst o3 o2 o1. unfold out.
    assert (F0 : Forall isdigdot (zsub b1 (9 - k) 1)).
    { apply zsub_Forall; try lia. intros i Hi. left. apply D1. lia. }
    assert (F2 : Forall isdigdot (zsub b1 (9 - k + 1) (Z.min (9 - (9 - k + 1)) p))).
    { apply zsub_Forall; try lia. intros i Hi. left. apply D1. lia. }
    destruct (Z.ltb_spec 0 p).
    - eexists. rewrite <- !app_assoc. split; [reflexivity|]. split.
      + apply Forall_app. split; [exact F0|]. apply Forall_app. split; [constructor; [right; reflexivity| constructor]| exact F2].
      + rewrite !zlength_app, !zlength_zsub by lia. unfold zlength. cbn [length]. lia.
    - eexists. rewrite <- !app_assoc. split; [reflexivity|]. split.
      + apply Forall_app. split; [exact F0| exact F2].
      + rewrite !zlength_app, !zlength_zsub by lia. lia. }
  destruct O3 as [t3 (EO3 & F3 & L3)]. rewrite EO3.
  destruct (eloop_rest_spec 129%nat big a z (a + 1) (p - (9 - (9 - k + 1))) (o ++ t3) WB ltac:(lia) ltac:(lia) ltac:(lia)) as [d' [p' [t4 (E4 & F4 & L4 & P4)]]].
  rewrite E4. rewrite pad_exact by lia.
  exists (t3 ++ t4 ++ zrepeat CHR_0 (p' + 18 - 18)). unfold out. split; [rewrite <- !app_assoc; reflexivity|]. split.
  - apply Forall_app. split; [exact F3|]. apply Forall_app. split; [eapply Forall_impl; [| exact F4]; intros c Hc; left; exact Hc|].
    apply Forall_zrepeat. left. apply isdig_0.
  - rewrite !zlength_app, zlength_zrepeat', L3, L4. lia.
Qed.




Definition g_H (o : list Z) (w fl t p prefix pl : Z) (big : list Z) (a r z e : Z) : option (list Z * Z) :=
  let? z := fmt_fp_strip BIG_FUEL big a z in
  let? (p, t) :=
    if Z.lor t 32 =? CHR_g then
      let p := if p =? 0 then p + 1 else p in
      let '(t, p) := if (e <? p) && (-4 <=? e) then (t - 1, p - (e + 1)) else (t - 2, p - 1) in
      if Z.land fl ALT_FORM =? 0 then
        let? j := if (a <? z) && negb (znth big (z - 1) =? 0)
                  then (let? (i, j) := fmt_fp_tz TEN_FUEL (znth big (z - 1)) (10, 0) in Some j)
                  else Some 9 in
        let p := if Z.lor t 32 =? CHR_f
                 then Z.min p (Z.max 0 (9 * (z - r - 1) - j))
                 else Z.min p (Z.max 0 (9 * (z - r - 1) + e - j)) in
        Some (p, t)
      else Some (p, t)
    else Some (p, t) in
  let palt := if negb (p =? 0) || negb (Z.land fl ALT_FORM =? 0) then 1 else 0 in
  if INT_MAX - 1 - palt <? p then Some (o, -1) else
  let l := 1 + p + palt in
  let? len := fmt_fp_len t l e in
  match len with
  | Ret v => Some (o, v)
  | Cont (l, ebuf0, estr) =>
  if INT_MAX - pl <? l then Some (o, -1) else
  let? o := pad o CHR_sp w (pl + l) fl in
  let o := out o (zsub PREFIX_STR prefix pl) in
  let? o := pad o CHR_0 w (pl + l) (Z.lxor fl ZERO_PAD) in
  let? o := if Z.lor t 32 =? CHR_f
            then fmt_fp_emit_f o big a r z p fl
            else fmt_fp_emit_e o big a z p fl ebuf0 estr in
  let? o := pad o CHR_sp w (pl + l) (Z.lxor fl LEFT_ADJ) in
  Some (o, Z.max w (pl + l))
  end.

Lemma pad_flag : forall o c w l fl, Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) <> 0 -> pad o c w l fl = Some o.
Proof.
  intros o c w l fl H. unfold pad. replace (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
  reflexivity.
Qed.

Lemma gch_0 : gch CHR_0. Proof. left. unfold CHR_0. lia. Qed.
Lemma gch_isdigdot : forall c, isdigdot c -> gch c.
Proof. intros c [H| ->]; [left; exact H| unfold gch, CHR_dot; lia]. Qed.

Lemma len_f_spec : forall l e, 0 <= l <= 100 -> -2000 <= e <= 2000 ->
  fmt_fp_len 102 l e = Some (Cont ((if 0 <? e then l + e else l), zrepeat 0 12, 12)).
Proof.
  intros l e Hl He. unfold fmt_fp_len. change (Z.lor 102 32 =? CHR_f) with true. cbv iota.
  replace (INT_MAX - l <? e) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia). reflexivity.
Qed.

Lemma len_e_spec : forall l e, 0 <= l <= 100 -> -9999 <= e <= 9999 ->
  exists estr eb, fmt_fp_len 101 l e = Some (Cont (l + (12 - estr), eb, estr)) /\ 4 <= 12 - estr <= 6 /\ zlength eb = 12 /\
    forall i, estr <= i < 12 -> gch (znth eb i).
Proof.
  intros l e Hl He. unfold fmt_fp_len. change (Z.lor 101 32 =? CHR_f) with false. cbv iota.
  set (ea := if e <? 0 then - e else e).
  assert (Hea : 0 <= ea < 10^4) by (subst ea; destruct (Z.ltb_spec e 0); lia).
  destruct (DIGk_exists ea 4 Hea ltac:(lia)) as [ke [Dk Hke]].
  destruct (fmt_u_spec ea (zrepeat 0 12) 12 ke ltac:(lia) Dk ltac:(lia)) as [eb1 (E1 & L1 & D1 & U1)].
  { rewrite zlength_zrepeat; lia. }
  rewrite E1. rewrite zlength_zrepeat in L1 by lia.
  destruct (epad_spec (12 - ke) eb1 ltac:(lia) L1) as [eb2 (E2 & L2 & G1 & G2)]. rewrite E2.
  replace (INT_MAX - l <? 12 - (Z.min (12 - ke) 10 - 1 - 1)) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
  eexists _, _. split; [reflexivity|]. split; [lia|]. split; [rewrite !zlength_zupd; exact L2|].
  intros i Hi.
  destruct (Z.eq_dec i (Z.min (12 - ke) 10 - 1 - 1)) as [->|N1].
  { rewrite znth_zupd_eq by (rewrite zlength_zupd, L2; lia). unfold u8. change (101 mod 2^8) with 101. unfold gch. lia. }
  rewrite znth_zupd_neq by lia.
  destruct (Z.eq_dec i (Z.min (12 - ke) 10 - 1)) as [->|N2].
  { rewrite znth_zupd_eq by (rewrite L2; lia). unfold gch, CHR_minus, CHR_plus. destruct (e <? 0); lia. }
  rewrite znth_zupd_neq by lia.
  destruct (Z.lt_ge_cases i (12 - ke)).
  - rewrite G1 by lia. apply gch_0.
  - rewrite G2 by lia. apply gch_dig. apply D1. lia.
Qed.

Theorem H_spec : forall o p1 prefix pl r0 big a z e,
  TS r0 big a z e -> znth big a <> 0 -> 1 <= p1 <= 26 -> 0 <= pl -> 0 <= prefix -> prefix + pl <= 18 ->
  Forall gch (zsub PREFIX_STR prefix pl) ->
  exists txt l', g_H o 1 0 CHR_g p1 prefix pl big a r0 z e = Some (o ++ txt, pl + l') /\
    zlength txt = pl + l' /\ Forall gch txt /\ 1 <= l' <= p1 + 7.
Proof.
  intros o p1 prefix pl r0 big a z e HT NZ Hp Hpl Hpr Hpp Fpre.
  pose proof HT as (WB & LB & AZ & Z7 & ZB & R & [k (Hk & Hka & He)]).
  assert (Hr0 : 0 <= r0 <= 122) by (destruct R as [->|[-> _]]; lia).
  unfold g_H.
  destruct (strip_spec big a z ltac:(lia) ltac:(lia) NZ) as [z' (Es & Hz' & Zs & NZs)]. rewrite Es.
  change (Z.lor CHR_g 32 =? CHR_g) with true. cbv iota.
  replace (p1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (Z.land 0 ALT_FORM =? 0) with true.
  replace ((a <? z') && negb (znth big (z' - 1) =? 0)) with true.
  2:{ symmetry. apply andb_true_intro. split; [apply Z.ltb_lt; lia| apply Bool.negb_true_iff, Z.eqb_neq; exact NZs]. }
  pose proof (WB (z' - 1)) as Wz.
  destruct (fmt_fp_tz_total (znth big (z' - 1)) ltac:(unfold NB in Wz; lia)) as [it [jt Et]]. rewrite Et.
  assert (PL : zlength (zsub PREFIX_STR prefix pl) = pl) by (apply zlength_zsub; [lia|lia| unfold PREFIX_STR, zlength; cbn [length]; lia]).
  destruct ((e <? p1) && (-4 <=? e)) eqn:CF.
  -
    apply andb_prop in CF. destruct CF as [CF1 CF2]. apply Z.ltb_lt in CF1. apply Z.leb_le in CF2.
    change (Z.lor (CHR_g - 1) 32 =? CHR_f) with true. cbv iota.
    set (p2 := Z.min (p1 - (e + 1)) (Z.max 0 (9 * (z' - r0 - 1) - jt))).
    assert (Hp2 : 0 <= p2 <= p1 - (e + 1)) by (subst p2; lia). clearbody p2.
    cbn [negb orb]. rewrite Bool.orb_false_r.
    set (palt := if negb (p2 =? 0) then 1 else 0).
    assert (Hpalt : palt = (if p2 =? 0 then 0 else 1) /\ 0 <= palt <= 1) by (subst palt; destruct (p2 =? 0); cbn; lia).
    destruct Hpalt as [Epalt Bpalt]. clearbody palt.
    replace (INT_MAX - 1 - palt <? p2) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
    change (CHR_g - 1) with 102. rewrite len_f_spec by lia.
    set (l2 := if 0 <? e then 1 + p2 + palt + e else 1 + p2 + palt).
    assert (Hl2 : l2 = 1 + p2 + palt + Z.max e 0 /\ 1 <= l2 <= p1 + 7) by (subst l2; destruct (Z.ltb_spec 0 e); lia).
    destruct Hl2 as [El2 Bl2]. clearbody l2.
    replace (INT_MAX - pl <? l2) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
    rewrite pad_exact by lia. rewrite zrepeat_nil by lia. rewrite app_nil_r.
    rewrite pad_flag by (cbv; discriminate).
    change (Z.lor 102 32 =? CHR_f) with true. cbv iota.
    destruct (emit_f_spec (out o (zsub PREFIX_STR prefix pl)) big a r0 z' p2 k WB) as [txt (Ef & Ff & Lf)]; try lia.
    { intros Hra. apply ZB. lia. }
    { right. split; [lia| exact Hka]. }
    rewrite Ef. rewrite pad_flag by (cbv; discriminate).
    exists (zsub PREFIX_STR prefix pl ++ txt), l2. unfold out. rewrite <- app_assoc.
    split; [f_equal; f_equal; lia|]. split.
    + rewrite zlength_app, PL, Lf, El2, Epalt.
      destruct (Z.leb_spec a r0); destruct (Z.eqb_spec p2 0); lia.
    + split; [| exact Bl2]. apply Forall_app. split; [exact Fpre|]. eapply Forall_impl; [| exact Ff]. apply gch_isdigdot.
  -
    change (Z.lor (CHR_g - 2) 32 =? CHR_f) with false. cbv iota.
    set (p2 := Z.min (p1 - 1) (Z.max 0 (9 * (z' - r0 - 1) + e - jt))).
    assert (Hp2 : 0 <= p2 <= p1 - 1) by (subst p2; lia). clearbody p2.
    cbn [negb orb]. rewrite Bool.orb_false_r.
    set (palt := if negb (p2 =? 0) then 1 else 0).
    assert (Hpalt : palt = (if p2 =? 0 then 0 else 1) /\ 0 <= palt <= 1) by (subst palt; destruct (p2 =? 0); cbn; lia).
    destruct Hpalt as [Epalt Bpalt]. clearbody palt.
    replace (INT_MAX - 1 - palt <? p2) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
    change (CHR_g - 2) with 101.
    pose proof (TS_e_bound _ _ _ _ _ HT) as EB.
    destruct (len_e_spec (1 + p2 + palt) e ltac:(lia) ltac:(lia)) as [estr [eb (El & Hest & Leb & Geb)]]. rewrite El.
    replace (INT_MAX - pl <? 1 + p2 + palt + (12 - estr)) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
    rewrite pad_exact by lia. rewrite zrepeat_nil by lia. rewrite app_nil_r.
    rewrite pad_flag by (cbv; discriminate).
    change (Z.lor 101 32 =? CHR_f) with false. cbv iota.
    destruct (emit_e_spec (out o (zsub PREFIX_STR prefix pl)) big a z' p2 eb estr k WB) as [txt (Ee & Fe & Le)]; try lia.
    { right. split; [lia| exact Hka]. }
    rewrite Ee. rewrite pad_flag by (cbv; discriminate).
    exists (zsub PREFIX_STR prefix pl ++ txt ++ zsub eb estr (12 - estr)), (1 + p2 + palt + (12 - estr)). unfold out. rewrite <- !app_assoc.
    split; [f_equal; f_equal; lia|]. split.
    + rewrite !zlength_app, PL, Le, zlength_zsub by lia. rewrite Epalt.
      destruct (Z.ltb_spec 0 p2); destruct (Z.eqb_spec p2 0); lia.
    + split; [| lia]. apply Forall_app. split; [exact Fpre|]. apply Forall_app. split; [eapply Forall_impl; [| exact Fe]; apply gch_isdigdot|].
      apply zsub_Forall; try lia. intros kk Hkk. apply Geb. lia.
Qed.
