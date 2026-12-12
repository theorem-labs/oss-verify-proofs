(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqF.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeF1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeF2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateEqA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateEqA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateEqF () := KReplay.lz_vm "#$iWI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z;InflateFast3ffs00!u-25Logic2eq00C!tBj<!tB&State7code_at!t'x;is_distcode!uN83and00C56Stdlib6ZArith6BinInt1Z2leK!wM?1C!wMv5f_len!tb>t!sB<3pow!u#@2!sD=8positive!sKI3!z@w5fstep!z$m!t&/6dodistK!{E;1K!}g@1C!s_78eq_ind_r!z}x9!|&$bits!y~ydrop!~3~op!#5Z;4bool!#5[=4negb!{M=eq!sC=4land!vNw9fset_dis!#4Zx8!vR$val!}4G1!v:=ltb!|Mxf!zG~pull!t$k6ZIface6wrap32!vF=add!vFz!y9o!t%2hol!u+x5zmask!vK=sub!#;1you!vJx5x_beg!#3f<and!uHx7x_whave!xnxx_saneK!wOxstep02!v1xfset_!#9`y3BAD!#=O;6option!#C,xTMSG_ff_invalid!~T$ance_too_far_back!wr~!uKl@Ref!vq'afeF1=dist_tailcopy!t5|9win_place!t1|8out_!u;o!wN/L!xo;code!#D{@2I!{rw7codeptr00K!#BV@1C:!tMi=!w7,EqF8FastCong;!yW$base_c!t9~!t9$refill2_len!xSk!t91=!#?/$_range'!vxB2C4!#<1%4Bool!s'$>negb_false_iff!#<S;6eqb_eq!#K-76!#K-$!vk~Cong<fdrop_field!#Cpw4f_in!t#zop!#QHv7from!|b$!#CXyfrom!t%k!#Fy%3arr!w'{b!zA~Cong7fpull_c!#8a|!#U]$_S!#34wD3IEQ!#@ww7is_mode!t'|la!#R7y7is_wra!#D-x;is_havedic!#TEyis_flags!v:|dmax!u1|total!u1|head!u1|w!#Vnn!t+5size!t+}!#Ojn!t+5nextI!#LdB!#:Pk5ZProg3blk!uHx=is_window_!t1{!zj$!#Y1m!t'4!zi|:is_lenc!#8H~nex!#8H|san!u0}bac!yGy;is_self!zPo!#B|%7arr!#Ktn!u-09!|Z+!w:|len!#;R|work!#65{code!#9G|che!zKm!#E'0;LIVE_length!yM|!t,q!u77offset!u7|!t,q!u71:!u7$extra!yW|!t+p!u51<!yW'!#:F~!t-s!wH7!}y}!$+Y&!v@|7LENLENS!yV|!#>co!wC19!wC$n!#:Tz7is!t'}!v9$!#}L{7!#Q6%!t'k!#>c-g!#6'y7order_!#4xyCODELENS!$8V8o!#_0m!zb16tbl_eqK!uKxcodetype01!t-~ype02!t-~ype03!xcx3LEN!t#k!#bP-9fast_trip!yJxF4ffxo!zg85False!$@\-!$0[<!$A%84True!#qA3!sB/!$8a89!tH$_ind!sE83no!~tl?!#dK0D4CORE!#|<C2!#5Bq5shl32!xOy8okT_lens!$El9x!#4<yF9okT_dists!#rN>_dec!th26Specif7sum!$;&&!sf&9micromega;ZifyClasses7rew!#s]?4of_N!skB5mkrel!$JP=N!$<Z3!v`%7iff_sym!tL34Znat3N2Z7inj!tm$!tOA9and_morph!$A]8iff_refl!smB6eq!v&7!t\+9is_nonneg!vM<>pow_po!sND:pow!sJ&!#xb<list02I!u'5:ZM!u6,!t#$!z8$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!$Fb-!$J;53!t6K2!u\N1!v|B1I!sFA!vp76VarMap1!wb9!sD,!sb75Tauto8GFormula08I!ukC7!sQ'!~%7!su%5eK!$T`/!u@3uni!t\?4kind01!t|F4K!t|L1!x{>5PExpr!z@F3Op2!spG!xT>!ur$!uRG5!t\I3!sMI5!u'E7!{t>N!$+9,!u%4B!u%&!sH6!{m-CZ!sT$Checker_sound!sXA=!sX0!sR6!{A&4find!#:6<shiftl!#;^x;!#CX'!#}zl!#OU1c_inp!$DDx7x!t&q!#W$1c_next!$FQn!t/06ir!t&|<ic_avail!$H_z7x!#wYp!t&3!#okn!t&2lmask!t&zd!t&{8x!#m_q!~f11W".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma land_zmask_any : forall h n, 0 <= n < 32 -> Z.land h (zmask n) = h mod 2 ^ n.
Proof.
  intros h n Hn. rewrite zmask_pow2 by lia.
  replace (2 ^ n - 1) with (Z.ones n) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  apply Z.land_ones. lia.
Qed.

Lemma land_zmask_range : forall h n, 0 <= n < 32 -> 0 <= Z.land h (zmask n) < 2 ^ n.
Proof. intros h n Hn. rewrite land_zmask_any by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

Lemma code_val_range : forall e, 0 <= code_val e <= 65535.
Proof.
  intros e. unfold code_val. split; [apply Z.land_nonneg; right; lia|].
  replace 65535 with (Z.ones 16) by reflexivity. rewrite Z.land_ones by lia.
  change (Z.ones 16) with (2 ^ 16 - 1). pose proof (Z.mod_pos_bound (Z.shiftr e 16) (2 ^ 16) ltac:(lia)). lia.
Qed.

Lemma wrap32_range' : forall z, 0 <= wrap32 z < 2 ^ 32.
Proof. intros z. apply wrap32_range. Qed.

Section FastCong.
  Variable x1 : ffx.
Variable x2 : ffx.
Variable s1 : inflate_state.
Variable s2 : inflate_state.

  Hypothesis EXin : x_input x2 = x_input x1.
  Hypothesis EXlast : x_last x2 = x_last x1.
  Hypothesis EXbeg : x_beg x2 = x_beg x1.
  Hypothesis EXend : x_end x2 = x_end x1.
  Hypothesis EXws : x_wsize x2 = x_wsize x1.
  Hypothesis EXwh : x_whave x2 = x_whave x1.
  Hypothesis EXwn : x_wnext x2 = x_wnext x1.
  Hypothesis EXlm : x_lmask x2 = x_lmask x1.
  Hypothesis EXdm : x_dmask x2 = x_dmask x1.
  Hypothesis EXsane : x_sane x2 = x_sane x1.
  Definition W (j : Z) : Prop := arr_get (x_window x2) j = arr_get (x_window x1) j.
  Hypothesis EW : forall j, 0 <= j < x_whave x1 -> W j.

  Hypothesis Xwh : 0 <= x_whave x1.
  Hypothesis Xwn : 0 <= x_wnext x1.
  Hypothesis Xws : 0 <= x_wsize x1 < 2 ^ 32.
  Hypothesis Xz : x_wsize x1 = 0 -> x_whave x1 = 0 /\ x_wnext x1 = 0.
  Hypothesis Xnz : x_wsize x1 <> 0 -> x_wnext x1 < x_wsize x1 /\ x_whave x1 <= x_wsize x1.
  Hypothesis Xfill : x_wsize x1 <> 0 -> x_whave x1 < x_wsize x1 -> x_wnext x1 = x_whave x1.
  Hypothesis Xsane : x_sane x1 = 1.

  Hypothesis EL : is_lencode s2 = is_lencode s1.
  Hypothesis ED : is_distcode s2 = is_distcode s1.
  Variable okL : Z -> Prop.
Variable okD : Z -> Prop.
  Hypothesis HL0 : forall i, okL i -> code_at s2 (is_lencode s1) i = code_at s1 (is_lencode s1) i.
  Hypothesis HL1 : forall h, okL (Z.land h (x_lmask x1)).
  Hypothesis HL2 : forall i h, okL i ->
    let e := code_at s1 (is_lencode s1) i in
    code_op e <> 0 -> Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
    okL (code_val e + Z.land h (zmask (code_op e))).
  Hypothesis HD0 : forall i, okD i -> code_at s2 (is_distcode s1) i = code_at s1 (is_distcode s1) i.
  Hypothesis HD1 : forall h, okD (Z.land h (x_dmask x1)).
  Hypothesis HD2 : forall i h, okD i ->
    let e := code_at s1 (is_distcode s1) i in
    Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
    okD (code_val e + Z.land h (zmask (code_op e))).

  Lemma fpull_c : forall f, fpull x2 f = fpull x1 f.
  Proof. intros f. unfold fpull. rewrite EXin. reflexivity. Qed.

  Lemma fpull2_if_c : forall f, fpull2_if x2 f = fpull2_if x1 f.
  Proof. intros f. unfold fpull2_if. rewrite !fpull_c. reflexivity. Qed.

  Lemma cp1_c : forall f, (forall i, f_from f = FWin i -> W i) -> cp1 x2 f = cp1 x1 f.
  Proof.
    intros f Hw. unfold cp1. destruct (f_from f) as [i|i] eqn:Ef; [| reflexivity].
    rewrite (Hw i eq_refl). reflexivity.
  Qed.

  Lemma cp1_fields : forall x f,
    f_in (cp1 x f) = f_in f /\ f_out (cp1 x f) = f_out f + 1 /\ f_hold (cp1 x f) = f_hold f /\ f_bits (cp1 x f) = f_bits f
    /\ f_len (cp1 x f) = f_len f /\ f_dist (cp1 x f) = f_dist f /\ f_op (cp1 x f) = f_op f /\ f_from (cp1 x f) = from_succ (f_from f).
  Proof. intros x f. unfold cp1. destruct f; cbn. repeat split; reflexivity. Qed.

  Definition SRC (n : Z) (f : ffs) : Prop :=
    match f_from f with
    | FOut _ => True
    | FWin i => forall j, i <= j < i + n -> W j
    end.

  Lemma SRC_le : forall n m f, SRC n f -> m <= n -> SRC m f.
  Proof. intros n m f H Hm. unfold SRC in *. destruct (f_from f); [| exact I]. intros j Hj. apply H. lia. Qed.

  Lemma SRC_cp1 : forall n f, SRC n f -> 1 <= n -> cp1 x2 f = cp1 x1 f /\ SRC (n - 1) (cp1 x1 f).
  Proof.
    intros n f H Hn. pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & _ & _ & _ & Efr).
    unfold SRC in *. rewrite Efr. destruct (f_from f) as [i|i] eqn:Ef; cbn [from_succ].
    - split; [apply cp1_c; intros i' E; rewrite Ef in E; injection E as <-; apply H; lia|]. intros j Hj. apply H. lia.
    - split; [apply cp1_c; intros i' E; rewrite Ef in E; discriminate E | exact I].
  Qed.

  Lemma SRC_set_op : forall n f v, SRC n f -> SRC n (fset_op f v). Proof. intros n f v H. exact H. Qed.
  Lemma SRC_set_len : forall n f v, SRC n f -> SRC n (fset_len f v). Proof. intros n f v H. exact H. Qed.

  Lemma loopZ_cong_inv : forall {A} (P : A -> Prop) (b1 b2 : A -> bool * A),
    (forall a, P a -> b2 a = b1 a /\ (fst (b1 a) = true -> P (snd (b1 a)))) ->
    forall n a, P a -> loopZ n b2 a = loopZ n b1 a.
  Proof.
    intros A P b1 b2 H n. remember (Z.to_nat n) as m eqn:Em. revert n Em.
    induction m as [|m IH]; intros n Em a Pa.
    - rewrite !loopZ_le0 by lia. reflexivity.
    - rewrite !(loopZ_step n) by lia. destruct (H a Pa) as [E HP]. rewrite E.
      destruct (b1 a) as [c a']. cbn [fst snd] in HP. destruct c; [| reflexivity]. apply IH; [lia | exact (HP eq_refl)].
  Qed.
  Lemma loopZ_inv : forall {A} (P : A -> Prop) (b : A -> bool * A),
    (forall a, P a -> P (snd (b a))) -> forall n a, P a -> P (loopZ n b a).
  Proof.
    intros A P b H n. remember (Z.to_nat n) as m eqn:Em. revert n Em.
    induction m as [|m IH]; intros n Em a Pa.
    - rewrite loopZ_le0 by lia. exact Pa.
    - rewrite (loopZ_step n) by lia. pose proof (H a Pa) as HP. destruct (b a) as [c a']. cbn [snd] in HP.
      destruct c; [apply IH; [lia | exact HP] | exact HP].
  Qed.

  Lemma copy_op_c : forall f, 1 <= f_op f <= 2 ^ 32 -> SRC (f_op f) f -> copy_op x2 f = copy_op x1 f.
  Proof.
    intros f Hop HS. unfold copy_op.
    apply (loopZ_cong_inv (fun g => 1 <= f_op g <= 2 ^ 32 /\ SRC (f_op g) g)); [| exact (conj Hop HS)].
    intros a [Ha Sa]. destruct (SRC_cp1 _ a Sa ltac:(lia)) as [E1 S1].
    pose proof (cp1_fields x1 a) as (_ & _ & _ & _ & _ & _ & Eop & _).
    cbv beta zeta. rewrite E1. facc. rewrite Eop. rewrite wrap32_id by lia.
    split; [reflexivity|]. cbn [fst snd]. intros Hc.
    destruct (Z.eqb_spec (f_op a - 1) 0) as [Z0|Z0]; [discriminate Hc|].
    split; [facc; lia | apply SRC_set_op; facc; exact S1].
  Qed.

  Definition W3 (g : ffs) : Prop := 0 <= f_len g < 2 ^ 32 /\ SRC (f_len g) g.
  Lemma copy_while3_c : forall f, W3 f -> copy_while3 x2 f = copy_while3 x1 f /\ W3 (copy_while3 x1 f).
  Proof.
    intros f Hf. unfold copy_while3.
    assert (STEP : forall a, W3 a ->
      (if 2 <? f_len a then let a' := cp1 x2 (cp1 x2 (cp1 x2 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a))
      = (if 2 <? f_len a then let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a))
      /\ W3 (snd (if 2 <? f_len a then let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in (true, fset_len a' (wrap32 (f_len a' - 3))) else (false, a)))).
    { intros a [Ha Sa]. destruct (Z.ltb_spec 2 (f_len a)) as [L|L]; [| split; [reflexivity | exact (conj Ha Sa)]].
      destruct (SRC_cp1 _ a Sa ltac:(lia)) as [E1 S1]. pose proof (cp1_fields x1 a) as (_ & _ & _ & _ & El1 & _).
      destruct (SRC_cp1 _ (cp1 x1 a) S1 ltac:(lia)) as [E2 S2]. pose proof (cp1_fields x1 (cp1 x1 a)) as (_ & _ & _ & _ & El2 & _).
      destruct (SRC_cp1 _ (cp1 x1 (cp1 x1 a)) S2 ltac:(lia)) as [E3 S3]. pose proof (cp1_fields x1 (cp1 x1 (cp1 x1 a))) as (_ & _ & _ & _ & El3 & _).
      cbv beta zeta. rewrite E1, E2, E3. rewrite El3, El2, El1. rewrite wrap32_id by lia.
      split; [reflexivity|]. cbn [snd]. split; [facc; lia | apply SRC_set_len; facc; eapply SRC_le; [exact S3 | lia]]. }
    split.
    - apply (loopZ_cong_inv W3); [| exact Hf]. intros a Ha. destruct (STEP a Ha) as [E P]. split; [exact E | intros _; exact P].
    - apply (loopZ_inv W3); [| exact Hf]. intros a Ha. exact (proj2 (STEP a Ha)).
  Qed.

  Lemma copy_tail_c : forall f, 0 <= f_len f -> SRC (f_len f) f -> copy_tail x2 f = copy_tail x1 f.
  Proof.
    intros f Hlen HS. unfold copy_tail.
    destruct (Z.eqb_spec (f_len f) 0) as [Z0|Z0]; cbn [negb]; [reflexivity|].
    destruct (SRC_cp1 _ f HS ltac:(lia)) as [E1 HS1]. rewrite E1.
    pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & El1 & _). rewrite El1.
    destruct (Z.ltb_spec 1 (f_len f)) as [L|L]; [| reflexivity].
    destruct (SRC_cp1 _ (cp1 x1 f) HS1 ltac:(lia)) as [E2 _]. exact E2.
  Qed.

  Definition OUTSRC (g : ffs) : Prop := exists i, f_from g = FOut i.
  Lemma f_from_set_len : forall g v, f_from (fset_len g v) = f_from g. Proof. intros g v; destruct g; reflexivity. Qed.
  Lemma cp1_out_c : forall g, OUTSRC g -> cp1 x2 g = cp1 x1 g /\ OUTSRC (cp1 x1 g).
  Proof.
    intros g [i Hg]. split; [apply cp1_c; intros i' E; rewrite Hg in E; discriminate E|].
    pose proof (cp1_fields x1 g) as (_ & _ & _ & _ & _ & _ & _ & Efr). exists (i + 1). rewrite Efr, Hg. reflexivity.
  Qed.
  Lemma copy_do3_c : forall f, OUTSRC f -> copy_do3 x2 f = copy_do3 x1 f /\ OUTSRC (copy_do3 x1 f).
  Proof.
    intros f Hf. unfold copy_do3.
    assert (STEP : forall a, OUTSRC a ->
      (let a' := cp1 x2 (cp1 x2 (cp1 x2 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a'))
      = (let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a'))
      /\ OUTSRC (snd (let a' := cp1 x1 (cp1 x1 (cp1 x1 a)) in let a' := fset_len a' (wrap32 (f_len a' - 3)) in (2 <? f_len a', a')))).
    { intros a Ha. destruct (cp1_out_c a Ha) as [E1 O1]. destruct (cp1_out_c _ O1) as [E2 O2]. destruct (cp1_out_c _ O2) as [E3 O3].
      cbv beta zeta. rewrite E1, E2, E3. split; [reflexivity|]. cbn [snd]. destruct O3 as [i Hi]. exists i. rewrite f_from_set_len. exact Hi. }
    split.
    - apply (loopZ_cong_inv OUTSRC); [| exact Hf]. intros a Ha. destruct (STEP a Ha) as [E P]. split; [exact E | intros _; exact P].
    - apply (loopZ_inv OUTSRC); [| exact Hf]. intros a Ha. exact (proj2 (STEP a Ha)).
  Qed.

  Lemma copy_tail_out_c : forall f, OUTSRC f -> copy_tail x2 f = copy_tail x1 f.
  Proof.
    intros f [i Hi]. unfold copy_tail.
    destruct (negb (f_len f =? 0)); [| reflexivity].
    assert (E1 : cp1 x2 f = cp1 x1 f) by (apply cp1_c; intros i' E; rewrite Hi in E; discriminate E). rewrite E1.
    pose proof (cp1_fields x1 f) as (_ & _ & _ & _ & El1 & _ & _ & Efr). rewrite El1.
    destruct (1 <? f_len f); [| reflexivity].
    apply cp1_c. intros i' E. rewrite Efr, Hi in E. discriminate E.
  Qed.

  Lemma out_copy_c : forall f, out_copy x2 f = out_copy x1 f.
  Proof.
    intros f. unfold out_copy.
    destruct (copy_do3_c (fset_from f (FOut (f_out f - f_dist f))) ltac:(eexists; reflexivity)) as [E O].
    rewrite E. apply copy_tail_out_c. exact O.
  Qed.

  Lemma dist_tailcopy_c : forall f, 0 <= f_len f < 2 ^ 32 -> SRC (f_len f) f -> dist_tailcopy x2 f = dist_tailcopy x1 f.
  Proof.
    intros f Hlen HS. unfold dist_tailcopy.
    destruct (copy_while3_c f (conj Hlen HS)) as [E [Hl HS']]. rewrite E. apply copy_tail_c; [lia | exact HS'].
  Qed.

  Lemma win_place_c : forall f, 1 <= f_op f <= x_whave x1 -> 0 <= f_len f < 2 ^ 32 ->
    win_place x2 f = win_place x1 f
    /\ 0 <= f_len (win_place x1 f) <= f_len f /\ SRC (f_len (win_place x1 f)) (win_place x1 f).
  Proof.
    intros f Hop Hlen.
    assert (Hnz : x_wsize x1 <> 0) by (intros Z0; destruct (Xz Z0); lia).
    destruct (Xnz Hnz) as [Hwn Hwh].
    assert (CPW : forall g i, f_from g = FWin i -> 1 <= f_op g <= 2 ^ 32 -> 0 <= i -> i + f_op g <= x_whave x1 ->
              copy_op x2 g = copy_op x1 g).
    { intros g i Hg Hog Hi Hiw. apply copy_op_c; [exact Hog|]. unfold SRC. rewrite Hg. intros j Hj. apply EW. lia. }
    assert (KL : forall g, 1 <= f_op g < 2 ^ 32 -> f_len (copy_op x1 g) = f_len g /\ f_dist (copy_op x1 g) = f_dist g).
    { intros g Hg. rewrite copy_op_cpn by exact Hg. facc.
      destruct (cpn_keep x1 (Z.to_nat (f_op g)) g) as (_ & _ & _ & K4 & K5 & _). rewrite K4, K5. split; reflexivity. }
    unfold win_place. rewrite EXwn, EXws.
    destruct (Z.eqb_spec (x_wnext x1) 0) as [W0|W0].
    -
      assert (Hfull : x_whave x1 = x_wsize x1)
        by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
      facc. destruct (Z.ltb_spec (f_op f) (f_len f)) as [C|C].
      + rewrite (wrap32_id (f_len f - f_op f)) by lia.
        set (f1 := fset_len (fset_from f (FWin (x_wsize x1 - f_op f))) (f_len f - f_op f)).
        rewrite (CPW f1 (x_wsize x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
        split; [reflexivity|]. facc.
        destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5]. rewrite K4. subst f1. facc.
        split; [lia|]. unfold SRC. facc. exact I.
      + split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
    - destruct (Z.ltb_spec (x_wnext x1) (f_op f)) as [C1|C1].
      +
        assert (Hfull : x_whave x1 = x_wsize x1)
          by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
        facc. rewrite (wrap32_id (f_op f - x_wnext x1)) by lia.
        destruct (Z.ltb_spec (f_op f - x_wnext x1) (f_len f)) as [C2|C2].
        * rewrite (wrap32_id (f_len f - (f_op f - x_wnext x1))) by lia.
          set (f1 := fset_len (fset_op (fset_from f (FWin (x_wsize x1 + x_wnext x1 - f_op f))) (f_op f - x_wnext x1)) (f_len f - (f_op f - x_wnext x1))).
          rewrite (CPW f1 (x_wsize x1 + x_wnext x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
          destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5].
          set (f2 := copy_op x1 f1) in *. facc. rewrite ?K4, ?K5.
          replace (f_len f1) with (f_len f - (f_op f - x_wnext x1)) by reflexivity.
          destruct (Z.ltb_spec (x_wnext x1) (f_len f - (f_op f - x_wnext x1))) as [C3|C3].
          -- rewrite (wrap32_id (f_len f - (f_op f - x_wnext x1) - x_wnext x1)) by lia.
             set (f3 := fset_len (fset_op (fset_from f2 (FWin 0)) (x_wnext x1)) (f_len f - (f_op f - x_wnext x1) - x_wnext x1)).
             rewrite (CPW f3 0) by (subst f3; facc; first [reflexivity | lia]).
             split; [reflexivity|]. facc.
             destruct (KL f3 ltac:(subst f3; facc; lia)) as [K4' K5']. rewrite K4'. subst f3. facc.
             split; [lia|]. unfold SRC. facc. exact I.
          -- split; [reflexivity|]. facc. rewrite K4. subst f1. facc. split; [lia|].
             unfold SRC. facc. intros j Hj. apply EW. lia.
        * split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
      +
        assert (Hwnh : x_wnext x1 <= x_whave x1)
          by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (Xfill Hnz ltac:(lia)); lia | lia]).
        facc. destruct (Z.ltb_spec (f_op f) (f_len f)) as [C|C].
        * rewrite (wrap32_id (f_len f - f_op f)) by lia.
          set (f1 := fset_len (fset_from f (FWin (x_wnext x1 - f_op f))) (f_len f - f_op f)).
          rewrite (CPW f1 (x_wnext x1 - f_op f)) by (subst f1; facc; first [reflexivity | lia]).
          split; [reflexivity|]. facc.
          destruct (KL f1 ltac:(subst f1; facc; lia)) as [K4 K5]. rewrite K4. subst f1. facc.
          split; [lia|]. unfold SRC. facc. exact I.
        * split; [reflexivity|]. facc. split; [lia|]. unfold SRC. facc. intros j Hj. apply EW. lia.
  Qed.

  Lemma fdrop_fields : forall f c,
    f_in (fdrop f c) = f_in f /\ f_out (fdrop f c) = f_out f /\ f_len (fdrop f c) = f_len f /\ f_dist (fdrop f c) = f_dist f
    /\ f_op (fdrop f c) = f_op f /\ f_from (fdrop f c) = f_from f /\ f_ob (fdrop f c) = f_ob f.
  Proof. intros f c. unfold fdrop. destruct f; cbn. repeat split; reflexivity. Qed.
  Lemma fpull_fields : forall x f,
    f_out (fpull x f) = f_out f /\ f_len (fpull x f) = f_len f /\ f_dist (fpull x f) = f_dist f
    /\ f_op (fpull x f) = f_op f /\ f_from (fpull x f) = f_from f /\ f_ob (fpull x f) = f_ob f.
  Proof. intros x f. unfold fpull. destruct f; cbn. repeat split; reflexivity. Qed.

  Lemma len_extra_c : forall op f, len_extra x2 op f = len_extra x1 op f.
  Proof. intros op f. unfold len_extra. rewrite !fpull_c. reflexivity. Qed.

  Lemma len_extra_len : forall op f, 0 <= f_len f < 2 ^ 32 -> 0 <= f_len (len_extra x1 op f) < 2 ^ 32.
  Proof.
    intros op f H. unfold len_extra. destruct (negb (op =? 0)); [| exact H]. cbv zeta.
    pose proof (fdrop_fields (fset_len (if f_bits f <? op then fpull x1 f else f)
                 (wrap32 (f_len (if f_bits f <? op then fpull x1 f else f) + Z.land (wrap32 (f_hold (if f_bits f <? op then fpull x1 f else f))) (zmask op)))) op) as (_ & _ & L & _).
    rewrite L. facc. apply wrap32_range'.
  Qed.

  Lemma fpull2_if_len : forall f, f_len (fpull2_if x1 f) = f_len f.
  Proof.
    intros f. unfold fpull2_if. destruct (f_bits f <? 15); [| reflexivity].
    pose proof (fpull_fields x1 f) as (_ & L1 & _). pose proof (fpull_fields x1 (fpull x1 f)) as (_ & L2 & _). rewrite L2. exact L1.
  Qed.

  Lemma refill2_len : forall (c1 c2 : bool) fd,
    f_len (if c1 then if c2 then fpull x1 (fpull x1 fd) else fpull x1 fd else fd) = f_len fd.
  Proof.
    intros c1 c2 fd. destruct c1; [| reflexivity].
    pose proof (fpull_fields x1 fd) as (_ & L1 & _). pose proof (fpull_fields x1 (fpull x1 fd)) as (_ & L2 & _).
    destruct c2; [rewrite L2|]; exact L1.
  Qed.

  Lemma dist_base_c : forall F, 0 <= f_len F < 2 ^ 32 -> 0 <= f_dist F < 2 ^ 32 ->
    (if wrap32 (f_out F - x_beg x1) <? f_dist F
     then if (x_whave x1 <? wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))) && negb (x_sane x1 =? 0)
          then FBreak (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1)))) BAD (Some MSG_ff_invalid_distance_too_far_back)
          else FCont (dist_tailcopy x2 (win_place x2 (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))))))
     else FCont (out_copy x2 F))
    = (if wrap32 (f_out F - x_beg x1) <? f_dist F
       then if (x_whave x1 <? wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))) && negb (x_sane x1 =? 0)
            then FBreak (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1)))) BAD (Some MSG_ff_invalid_distance_too_far_back)
            else FCont (dist_tailcopy x1 (win_place x1 (fset_op F (wrap32 (f_dist F - wrap32 (f_out F - x_beg x1))))))
       else FCont (out_copy x1 F)).
  Proof.
    intros F Hlen Hdist.
    pose proof (wrap32_range' (f_out F - x_beg x1)) as Rz. set (z := wrap32 (f_out F - x_beg x1)) in *. clearbody z.
    destruct (Z.ltb_spec z (f_dist F)) as [C|C]; [| rewrite out_copy_c; reflexivity].
    rewrite (wrap32_id (f_dist F - z)) by lia.
    rewrite Xsane. change (negb (1 =? 0)) with true. rewrite andb_true_r.
    destruct (Z.ltb_spec (x_whave x1) (f_dist F - z)) as [D|D]; [reflexivity|]. f_equal.
    set (G := fset_op F (f_dist F - z)).
    destruct (win_place_c G ltac:(subst G; facc; lia) ltac:(subst G; facc; exact Hlen)) as [E [L S]].
    rewrite E. apply dist_tailcopy_c; [| exact S]. subst G. facc. cbn [f_len fset_op] in L. lia.
  Qed.

  Lemma dodist_c : forall k here i f,
    okD i -> here = code_at s1 (is_distcode s1) i -> 0 <= f_len f < 2 ^ 32 ->
    dodist k x2 s2 here f = dodist k x1 s1 here f.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateEqF ()) [] "#$=rp%1p%2p%3p'2g0000S10g000OQ!s-$10S11Q11g001NS12p,3okDf1O1g002hS13Q11f3g003BS14p,2s1g004_S15!s3$O1f2O3O3S16g006@S17g006[S18g0077S19g007US1:f2O1O2g008oS1;Q!s7%g009Kg009hS1<g00:FS1=g00:kS1>O1O1Q1<Q1=!s%1!s?$O1O1S1?O1S1@O1O2S1AO2O2S1BQ13g00;PS1Cg00<lS1Df6p,2x2p,2s2f5f3O5Q!s;'1!u>$!s;%O3pB1000!s+/i201fpB1120i211i!s1$1i224here!s4$2S1Ei231kpB0123Q!vq$Q!vl/Q16Q1Bg00>GS1FQ1CQ1Dg00>a!tP42i244Hlen!sr$4i252Eh!s2$5i262Hi!s2$6!s+$0!s+$1!s+$2Q10Q1E!tJ??@S1GQ!v3$?^S1Hf5O!xj&A=S1If4f0O2S1JQ12g00BWS1Kf7!sI'D4S1L!sc%DTS1Mg00E2S1Ng00EOS1Of0!wp$!wV$PO2Q19O2O1S1Qg00EmS1Rf1g00GKS1Sf8!wv%TQ12Q1Of1Q!xi$HiS1UQ!s%&!xQ-VO2S1W!uL$L!ti%INS1Xg00IkS1Yf1O1!u/%Zg00KFS1[!xZ$f1O2!t/$L!s+$XQ1Yf0O1f!tI$\Q!sL'!s`$]f0n010!s#$20!xi$2120f1!s<1!so$Rf0g00L`S1^g00N6S1_g00NSS1`f0O1Q1OQ!s@$OnS1af0O!|Z%QIS1bf1O1O2O!{n$S1c!su$If0f!zu$d!s5$^g00RcS1eg00S@S1ff0!sf$TZS1g!u$$!si$1!v,'CQ1Xf0Q1`!t&%S1hQ1^Q1e!s8&f0!wL%i!sV+g00V4S1jQ!v`$VRS1k!s}&f0O2Q1MQ!xB$WnS1l!s?&!x:+m!}u$YIS1ng00ZeS1of!v`&pg00\AS1qg00]ZS1r!yL%^<O2S1sO3S1tg00`5S1ug00aQS1v!t+$g00c8S1w!s3$Q1p!v=%!w=1i272op!wY$7Q!sf$d[S1x!xT+!sV3!sP%!x1%!s+47S1y!s5%!v^'NQ!z|+=Q1@!z3%z!{%&S1{Q1Df:!#3E+Q!#5]$2Q!#5X$!v>$_Q!{<%!xk$a!}'%b!xj$2S1|O2S1}O3f1O5Q1nf1Q1qQ!v?'f=O2S1~O3S2!zA2!s4-1!uJ67S21!u5$3Q1Cf0!#3V$gnS22f8O1!#3],6f4!#5/$0!uj$G!s[$!~Z'Q!~L$Q!~G+!v2'QQ!}T&!}-,Q1Z!|C&1!|i2!|['!yX$!|XN!{g%!{^&!zr$!{T$Q!{O%1!{O4hQ!{--Q!{%$Q!z|%1!z|/Q!zw%1!zw,23O2Q1tQ1uQ!z5%1Q!z0%1!z0:!z&+Q!y}%1!y}U!yz1!y[,!w\%!y[&1Q!#<5'Q!y9+!xwU4!xw+Q1Hf6!vS&If5!v3%!xN$8!xN3Rf1Q1Sf9O!x;'y!u%6;!{^F9O1Q1|O2!u5Zf0!z[-g00hMS25!v6-25!uQ'!tf%!xQ%OQ1K!u`%!#9c,26!#5j'!yh+Q1IQ1R!#8T-!s5$If4!vJ&O2S27Q1S!s2'!}}'!t,&VO2S29O2S2:!sk1!#96$Q28O2S2;O1Q29O2!s=,;O2Q2;!{\228!v+1S2<!tw$_Q1`Q2<!tH&^Q1a!s4$O1Q1bQ29O1S2=!#9/&!t6$S2>O1S2?Q!#8c/S2@!so$!sB$AO2!|86!w}$!v9$2AQ2@!s\%BO2Q1mO2Q1nQ1oQ2>Q2BO2S2CQ1qQ1sO3!|H,2!|H&2Q2C!|H4101!|B,2Q2>!t,%D!sI3!#6v+!w,+!#6n'2EQ1Df8!z65f0!z-&6!vE&aQ27!v@%!sk%!#<J$S2FO3Q27O5Q1nQ27!u9$~O3S2G!zV>!tc'!yXD!xt81!xt&H!xt&S2I!s@,HO2Q2H!xwDJ!xw-J!xw0J!xw$!xo4KO!#6$1S2L!sd$KO1S2M!xl81!xl,MQ2L!s\%NO2Q!#5x$!xl%KQ2NO2S2O!xl5!#66+2O!xlA1Q2K!sF7!w+%!xR,!#5e;!x5,!x#AS2PO3i281cpB0128Q1GQ1!v8-!s3$!#3F,!xP52?!#A\%2QQ!|DHQ!sT%R!|D5RO2S2S!|D@S!vV8!|2:!{s<!vGHS2T!t53!vJ$91z!vJ$9!vJ'k!vJN!z23U!vR$S2V!vU/f0!vM-U!sO%W!vM5WO2S2X!vM'S2Y!vP8X!vP%S2Z!vSC!uf8!ua1l!uaC!u?1!v:-!u7%MQ1Nf0!#9g%O2Q2YQ!tfe!#9,&1!#:9%3!#C#%O2Q1S!s/%S2[O2S2\!sS$!wi@!#4_?f0!#:G'!#Lb3!#4C0!yV$]!#4C,]!#4C/]!#4C8^!#4C4!sd%^O1S2`!#4CB`Q2_!s\%a!#4C1^Q2aO2S2b!|k@b!#:1C^!}37!we<0!we22\O2!wH]2If0!#8YA!w<$c!w<-c!w<0c!w<9d!w<5e!sd$dO1S2f!w<CfQ2e!s\%g!w<2dQ2gO2S2h!w<@h!w<Dd!w<S!#Ck,5O!#Ck/!uA$FQ1Lf0O2S2i!wR$LQ26f0O!s0$!s6%!sh/8!sh1!sO%!x0,f1!x/B!#Dd-7Q1H!#GZ$S2j!#Gf'S2k!wn&K!#G5$VO2S2lO!#V|/!y\,kO2S2mO1Q!sI%!s='mO2Q2m!y53k!vE00S2n!y5-n!y50n!#Da'lO!#Vg'!t3$S2o!y:5p!si$oO1S2qO2S2r!y=AqQ2p!s_%s!y=&S2t!y@'oQ2sO2S2u!#7t+v!yC8u!yCDoO!#>v:!x@+!w&$!#Da+w!#Kq@!u:$!#Kq+!#Di$jO!#Di&9!#Di+xO3Q2j!#Di%j!#Di+y!w[1!tk7!y\+!ve+2tQ!uz/!#Ar,u!#ArC!uz=!uc-!#Ar<!u>+!u0AO3i2:3B16pB112:f1!|K67!|K1S2zg00ilS2{O3g00jL!|9<6Q1H!#`y$Q!#a&'2|!|6+8!|6+}O2S2~!|99|O2S30O1Q!sL$31!s@+30O2S32Q3!#:d3|!|?233!|?,33!|?/33!|?+}!xq&34!|B%!t<$5!#>t&:Q2|O1S36!s4$7Q18Q19!#Sc$;f0Q!#hH$!#=g$S37f3!sJ+Q36!sK$Q36!sL&eQ1!#8^'!uj'31Q!u@$i2;2c2n0112;!uF-i2<2c1!s=$<!uL'O1g00l7Q2~Q3!vE$3O6!tD,1:Q35O1S38!tL&8!tL'g00mbQ34O!u>,!v6$!sT$9!sT&9!sT'!#77%:!#6c&zg00oFS3:O3!#6]1!}C'!sM$!#7;'w!#7;1!sY';!sY/!#766Df>!~,F!#S7&aQ1If:Q1Hf<!y|$3;!~;+<!~;+3<O3Q3;!~;%3;!~;+3=!yW2!tS3!|u<!sx,!sj3O3i2=3B64!|g$=!|g,!uw':!#4o/3>Q2{!vG&7!}:+f0O1Q!w1%3Q1Lf1!sK$!#nS$S3?!s<&0!sa&!s['1!s[&S3@!sQ%Q3@!sQ&2!sg-g00of!#j-$n20!u3'1!u4$000i2>1b!xj$>Q1LQ3?!u?$>f0!u9,<!~w/S3Af4O!#AO$LQ3A!tc&1!|>'!ut&f!#`5$!u$+1f2f1!uJ,B!s;&!#=9+!s[$!#l9$2{O3S3C!uK'!#^/$1f3f2!uJ,10H!t1%!uL;?1m!uL$?i2@1!#pq$@S3D!tx&3B!u]$!uc%@S3Ef0!uc&>!uc&S3FQ19f1!u6'Q!s6$O3Q3DQ!sU-@!xM&S3GQ19f5!sU,G!sU%!#3^%!yi3f@O3S3HQ11!#qu$!{N&0!{N/@Q1H!#h%$!{K+0!{K'O!#rj%p,3HD2f@!sY&?Q1HQ3H!sZ%f>g010hS3IQ11fA!#Lw&!#7=&0!xE-!#Kj%f2Q3Hf=O6Q!sZ?z!sZ10!sZ&O5fAf=O6!uG0A!uG/?Q1HfA!uG0A!uG,!vI;!sp&B!v94B!~a%J!ss+B!~a,KO3S3L!#Ob,DfE!#3n+f0Q1IfAQ1HfC!sk%M!#xv$E!~e@!tW%C!tW+3M!tI+C!u>+3Q3M!#kM'9fCQ3LQ3KQ3Jf0Q1F!y1$LO2g011D!u=-!|J'1g0130S3NQ!uN$3Nf@O!zB$!sE&Q1f!s@%1f!s@4:!s@&:!s@4`!s@&`!s@2g014IS3O!t;&O!sE/g015bS3Pg017@S3Q!sJ&Q!sJ'3g018[S3Rg019nS3S!sG&S!sG%!v&$!s$&!tX,3N!vS%3N!xh$!uN2!vm$f!s@4:!s@&:!s@4`!s@&`!s@33O!t6&O!s@03PQ3Q!s@&Q!s@'3Q3RQ3S!s=&!zq$!u5/!#<Z/1IfBQ1HfD!{'%S3T!#<7%T!#<7%f0!u`,1IfCQ1HfE!{X&3N!y=$!uk11IfDQ1HfF!zF%U!uy%D!uy5!s@$:!s@4`!s@&`!s@33O!s@%3O!s@0!uy&!s@$Q!s@'!uy+!s=$S!s=%!x-7!u#%EQ1HfG!u#%V!u#%E!u#5!s@$:!s@4`!s@&`!s@33O!s@%3O!s@0!u#&!s@$Q!s@'!u#+!s=$S!s=%!wx;FQ1Hf!#5j%S3W!wx&W!wx3!uR%GQ1HfI!#4R&f!u]$!uO11IfHQ1HfJ!uw%X!u]%H!u]5!s@$`!s@33O!s@%3O!s@0!u]&!s@$Q!s@'!u]+!s=$S!s=%!w\6!tc$IQ1HfK!tc%Y!tc%I!tc5!s@$`!s@33O!s@%3O!s@0!tc&!s@$Q!s@'!tc+!s=$S!s=%!w@9JQ1HfL!w@'Z!w@&Z!w@4!sS$KQ1HfM!w@':!uA$!u311IfLQ1HfN!u[%[!uA%L!uA5[!uA%L!uA5!s@$Q!s@'!uA+!s=$S!s=%!uA'!#J/%f!~u$7fJ!tu&MQ1HfO!tu%f1O6i2A3_H!#<}$Ai2B1L!s1$B!#@,$!#@'/!s/&i2C1H!sK$Ci2D3_H!$1T$D!sX+1!sX3!sS'E2_!s_%E!sR?212CO6!#Gr53KO3p,3HD0Q3Kf0O2O6i2F3Hi'!s[$F!s+$=!sg%!s+$:!s27012=!w2$LQ3>!#F5%!$4W$nQ1If9Q1Hf;!#:r$!#HG$!#MG%=n0112>01!#LF$f0O1!t?->!#KF$!sJ01!sJ+!tK%>!#vs+\O2g01;GS3\Q2\O1O6!sB,[O2Q3\Q2[!s=%!$-[&p,6EXsaneO6!#l[+p,4EXwhO6!#v^+p,5EXbegO6!#{G+p,2EDO6!um$CQ21Q24O3eQ1DQ22f7!$&d/5f3O5g01<nS3]f7!s@3O6!s\1!$9`/!sW'!s;/O!$7h$4!s+$5!s+$!$7z5i2G2I!y2%G!s+$3f0O!sZ%3o").
Qed.

  Lemma len_base_c : forall F, 0 <= f_len F < 2 ^ 32 ->
    dodist 4 x2 s2 (code_at s2 (is_distcode s1) (Z.land (f_hold F) (x_dmask x1))) F
    = dodist 4 x1 s1 (code_at s1 (is_distcode s1) (Z.land (f_hold F) (x_dmask x1))) F.
  Proof.
    intros F Hlen. rewrite (HD0 _ (HD1 (f_hold F))). apply (dodist_c 4 _ (Z.land (f_hold F) (x_dmask x1))); [apply HD1 | reflexivity | exact Hlen].
  Qed.

  Lemma dolen_c : forall k here i f,
    okL i -> here = code_at s1 (is_lencode s1) i ->
    dolen k x2 s2 here f = dolen k x1 s1 here f.
  Proof.
    induction k as [|k IH]; intros here i f Hi Eh; [reflexivity|].
    rewrite !dolen_S. cbv zeta. rewrite EL, ED, EXdm, !len_extra_c, !fpull2_if_c.
    destruct (code_op here =? 0) eqn:B0; [reflexivity|].
    destruct (negb (Z.land (code_op here) 16 =? 0)) eqn:B16.
    - apply len_base_c. rewrite fpull2_if_len. apply len_extra_len. facc. apply (conj (proj1 (code_val_range here))). pose proof (code_val_range here). lia.
    - destruct (Z.land (code_op here) 64 =? 0) eqn:B64; [| reflexivity].
      apply Z.eqb_neq in B0. apply Bool.negb_false_iff in B16. apply Z.eqb_eq in B16. apply Z.eqb_eq in B64.
      assert (Hi' : okL (code_val here + Z.land (f_hold (fdrop f (code_bits here))) (zmask (code_op here)))).
      { rewrite Eh. apply (HL2 i); [exact Hi | rewrite <- Eh; exact B0 | rewrite <- Eh; exact B16 | rewrite <- Eh; exact B64]. }
      rewrite (HL0 _ Hi'). exact (IH _ _ _ Hi' eq_refl).
  Qed.

  Theorem fast_trip_c : forall f, fast_trip x2 s2 f = fast_trip x1 s1 f.
  Proof.
    intros f. unfold fast_trip. rewrite fpull2_if_c, EL, EXlm.
    rewrite (HL0 _ (HL1 _)). exact (dolen_c 4 _ _ _ (HL1 _) eq_refl).
  Qed.
End FastCong.

Definition ffxo (s : inflate_state) (c : icall) (r : iregs) : ffx :=
  mkFX (ic_input c) (ic_next_in c + wrap32 (ic_avail_in c - 5))
       (ic_next_out c - wrap32 (ir_out r - ic_avail_out c))
       (ic_next_out c + wrap32 (ic_avail_out c - 257))
       (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).
Definition ff0o (s : inflate_state) (c : icall) : ffs :=
  mkF (ic_next_in c) (ic_next_out c) (is_hold s) (is_bits s) 0 0 0 (FOut 0) (ic_outbuf c).
Definition ff_stepo (x : ffx) (s : inflate_state) (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.
Definition ff_loopo (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80) (ff_stepo (ffxo s c r) s) (fun f => (f, None)) (ff0o s c).
Definition ff_fino (f : ffs) : ffs :=
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  fset_hold f (Z.land (f_hold f) (zmask (f_bits f))).
Definition ff_posto (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (f : ffs) (mm : option (Z * option Z)) : iw :=
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.

Lemma inflate_fast_eqo : forall s c r,
  inflate_fast (mkW s c r) = let '(f, mm) := ff_loopo s c r in ff_posto s c r (ffxo s c r) (ff_fino f) mm.
Proof. intros. reflexivity. Qed.

Lemma land64_96 : Z.land 96 64 <> 0. Proof. discriminate. Qed.
Lemma land64_203 : Z.land 203 64 <> 0. Proof. discriminate. Qed.
Lemma land64_77 : Z.land 77 64 <> 0. Proof. discriminate. Qed.

Lemma okT_lens : forall s1 s2,
  tbl_eq (is_codes s1) (is_codes s2) LENS (is_lencode s1) (is_lenbits s1) ->
  exists okL : Z -> Prop,
    (forall i, okL i -> code_at s2 (is_lencode s1) i = code_at s1 (is_lencode s1) i)
    /\ (forall h, okL (Z.land h (zmask (is_lenbits s1))))
    /\ (forall i h, okL i -> let e := code_at s1 (is_lencode s1) i in
          code_op e <> 0 -> Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
          okL (code_val e + Z.land h (zmask (code_op e)))).
Proof.
  intros s1 s2. destruct (is_lencode s1) as [o| |]; cbn [tbl_eq code_at]; intros T.
  - destruct T as [used [HT HA]]. exists (fun i => 0 <= i < used).
    pose proof (T_root _ _ _ _ HT) as HR. pose proof (T_used _ _ _ _ HT) as HU.
    split; [intros i Hi; apply HA; lia|]. split.
    + intros h. pose proof (land_zmask_range h (is_lenbits s1) ltac:(lia)). lia.
    + intros i h Hi. cbv zeta. intros B0 B16 B64.
      destruct (T_shape _ _ _ _ HT i Hi) as [[(sy & len & Hsy & Hlen & Hop & Hval & _)|[(Hx & Hb & Hop & Hv1 & Hv2)|(Hop & _)]]|[Hop _]].
      * exfalso. pose proof (lens_sym_cases sy Hsy) as SC. destruct (sym_entry LENS sy) as [op v]. cbn [fst snd] in Hop, Hval.
        rewrite Hop in B0, B16, B64. clear Hop Hval.
        destruct SC as [[O1 _]|[[O1 _]|[(O1 & _)|[O1|O1]]]].
        -- exact (B0 O1).
        -- rewrite O1 in B64. exact (land64_96 B64).
        -- destruct (len_op_facts _ O1) as (_ & _ & _ & F4 & _). exact (F4 B16).
        -- rewrite O1 in B64. exact (land64_203 B64).
        -- rewrite O1 in B64. exact (land64_77 B64).
      * pose proof (land_zmask_range h (code_op (arr_get (is_codes s1) (o + i))) ltac:(lia)). lia.
      * exfalso. rewrite Hop in B64. discriminate B64.
      * exfalso. rewrite Hop in B64. discriminate B64.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
Qed.

Lemma okT_dists : forall s1 s2,
  tbl_eq (is_codes s1) (is_codes s2) DISTS (is_distcode s1) (is_distbits s1) ->
  exists okD : Z -> Prop,
    (forall i, okD i -> code_at s2 (is_distcode s1) i = code_at s1 (is_distcode s1) i)
    /\ (forall h, okD (Z.land h (zmask (is_distbits s1))))
    /\ (forall i h, okD i -> let e := code_at s1 (is_distcode s1) i in
          Z.land (code_op e) 16 = 0 -> Z.land (code_op e) 64 = 0 ->
          okD (code_val e + Z.land h (zmask (code_op e)))).
Proof.
  intros s1 s2. destruct (is_distcode s1) as [o| |]; cbn [tbl_eq code_at]; intros T.
  - destruct T as [used [HT HA]]. exists (fun i => 0 <= i < used).
    pose proof (T_root _ _ _ _ HT) as HR. pose proof (T_used _ _ _ _ HT) as HU.
    split; [intros i Hi; apply HA; lia|]. split.
    + intros h. pose proof (land_zmask_range h (is_distbits s1) ltac:(lia)). lia.
    + intros i h Hi. cbv zeta. intros B16 B64.
      destruct (T_shape _ _ _ _ HT i Hi) as [[(sy & len & Hsy & Hlen & Hop & Hval & _)|[(Hx & Hb & Hop & Hv1 & Hv2)|(Hop & _)]]|[Hop _]].
      * exfalso. pose proof (dists_sym_cases sy Hsy) as SC. destruct (sym_entry DISTS sy) as [op v]. cbn [fst snd] in Hop, Hval.
        rewrite Hop in B16, B64. clear Hop Hval.
        destruct SC as [(O1 & _)|[O1 _]]; [destruct (dist_op_facts _ O1) as (_ & _ & _ & F4); exact (F4 B16) | rewrite O1 in B64; discriminate B64].
      * pose proof (land_zmask_range h (code_op (arr_get (is_codes s1) (o + i))) ltac:(lia)). lia.
      * exfalso. rewrite Hop in B64. discriminate B64.
      * exfalso. rewrite Hop in B64. discriminate B64.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
  - exists (fun _ => True). repeat split; intros; exact I || reflexivity.
Qed.

Section Inst.
  Variable s1 : inflate_state.
Variable s2 : inflate_state.
Variable c : icall.
Variable r : iregs.
  Hypothesis HC : CORE s1.
  Hypothesis E : is_mode s1 = LEN.
  Hypothesis HQ : IEQ s1 s2.

  Lemma fast_trip_inst : forall f, fast_trip (ffxo s2 c r) s2 f = fast_trip (ffxo s1 c r) s1 f.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateEqF ()) [] "#%6/p%1p%2p%3p%4p%5p'2p'3g001Np,2HQg01>Pp,2s1p,2s2O2g010hS10g0010S11g01?jS12!sJ$O1Q11g006@S13Q13g002hS14Q11Q!sI%2O1f0O3Q13Q!s=$g01AGS15!sB&Q!s0%1O1O3S16!sM/BdS17!sM+7!sM-8!sM/DAS19!sM+9!sM-:!sM/EbS1;!sM+;!sM-<!sM/G@S1=!sM+=!sM->!sM/H]S1?!sM+?!sM-@!sM/J;S1A!sM+A!sM-B!sM/KXS1C!sM+C!sM-D!sM/M6S1E!sM+E!sM-F!sM/NTS1G!sM+G!sM-H!sM/P2S1I!sM+I!sM-J!sM%g01QPS1Kg01R2S1LO1g01SDS1M!s\+M!s\-N!t'/TgS1O!sM+O!sM-P!sM/VDS1Q!sM+Q!sM-R!tR'0hMS1Sg01WaS1T!sR+T!sR-U!sy'Sg004_S1V!sM+V!sM-W!tH/YAS1X!sM+X!sM-Y!sM/Z^S1Z!sM+Z!sM-[!sM/\;S1\!sM+\!sM-]!sM'Lg01]XS1^!sM+^!sM-_!st/_9S1`!s1%`PS1a!sX&O2Q!s=$Q!s8%1O1O2S1bO3S1c!se+Q!s`'aoS1d!s`4d!s`-eO3S1f!s`5cLS1g!s`4g!s`-hO3S1i!s]2diS1j!s]4j!s]-kO3S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23O2S24O2!u\-!~Y'g0077S25O3S26!wB+fGS2!#3{'2!#3{,28pB1000S29!zY+D4S2:g01geS2;f0!sz$ilS2<O!x;,iGS2!#3W'2!#3W,2>!sw%!ti&!so$jfS2?f0O1Q!sj0lHS2@!sj+@!sj-A!sj5mgS2B!sj5oHS2!#3j'2!#3j,2D!sj420fS2E!sj422IS2F!sj+F!sj-G!sj53iS2H!sj+S2I!sm+5JS2J!sm+J!sm-K!sm011f0g026kS2LO3S2M!sh+8HS2N!sh+N!sh-O!tW59fS2P!uC-!uF,;FS2!#4,'2!#4,+!sJ/<cS2R!sJ+R!sJ-!sG&>AS2S!sG+S!sG+O!z?$T!t^-1!#;g$6[S2UQ25f!zj$Vg008oS2Wf0!#7S,!sb$X!t2+?^S2Y!~Y,2O1f1O3Q!s:/1!s:%O3!t?%i201ipB1120S2ZQ13Q2M!tP%Q2VQ!t<$!tz,!t<$[!t<%!s{'!#3B&!s6%g02A5f!w$$\!tG,!#3T&Q2\!tH/11k!tH$1S2]!x?7BRS2^O3S2_!t$%D0!te-g009hS2`g00HiS2aQ2ag00:FS2bQ2bg00:kS2cO1O1S2dO1S2eO!u9&Q2[O2!u;9!vL/d!vL6!vG'f!t},2_g02DJS2g!#4s+Q!#57'g02Eg!#9|+!{s-5S2h!sl&2I!so$!sg;GG!sg;i!s[=Hg!#:s+!|J-5S2jO2S2k!tI%O2!s$;i221zpB0122!#Cu%2JGS2lp,1EO!#B]$!#6$'!#CF&Q2lO3S2mQ24O2S2n!uL$9!|q+Q2;Q2l!|m'!#5,&S2o!sH-?!sH/!#4c%S2p!sH-B!sH/!#4A%S2q!sH-E!sH/!#3w%S2r!sH-H!sH,S2sQ!#3U&S2t!uL,2lQ!#3T$uQ!#33&S2v!sk-P!t5/!}u&S2w!uk$!|W%uQ!{>'S2x!t$1!{=$yQ!y_'S2z!sX$yQ!y''S2{Q2sQ!wo'S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:f0Q3:!t5$nQ39!#:8$;PS3;g02K`S3<g02M>S3!#9|$p,1cp,1rO3S3>!s8$f4O3Q3<Q!sG%1!sG/!#FW$f4O3O3f0Q!xi&mQ24!t8%Q3;!s`$!so&8!so&!s]&8!|o,f0!s]&13Q16Q23!sf8<!sf1<!sf0!s]%13Q18Q22!sf8@!sf1@!sf1!s]$13Q1:Q21!sf8D!sf1D!sf1!s]$13Q1<Q20!sf8H!sf1H!sf1!s]$13Q1>Q1~!sf8L!sf1L!sf1!s]$13Q1@Q1}!sf8P!sf1P!sf1!s]$13Q1BQ1|!sf8T!sf1T!sf1!s]$13Q1DQ1{!sf8X!sf1X!sf1!s]$13Q1FQ1z!sf8\!sf1\!sf1!s]$13Q1HQ1y!sf8`!sf1`!sf1!s]$13Q1JQ1x!sf8d!sf1d!sf1!s]$13Q1NQ1w!sf8h!sf1h!sf1!s]$13Q1PQ1v!sf8l!sf1l!sf1!s]$13Q1RQ1u!sf8p!sf1p!sf1!s]$13Q1UQ1t!sf8t!sf1t!sf1!s]$13Q1WQ1s!sf8x!sf1x!sf1!s]$13Q1YQ1r!sf8|!sf1|!sf1!s]$13Q1[Q1q!sf7p+01A!si0!s8&!sl/!sc$13Q1]Q1p!sl;E!sl4E!sl1!sc$13Q1_Q1o!sl;I!sl4I!sl1!sc$13Q1cQ1n!sl;M!sl4M!sl1!sc$13Q1fQ1m!sl;Q!sl4Q!sl1!sc$13Q1iQ1l!sl;U!sl4U!sl1!sc+3Q29Q38!sl8Y!sl4YO!#9W%!sZ%3Q2oQ37!sc8]!sc4]!sc'!sZ%3Q2pQ36!sc8a!sc4a!sc'!sZ%3Q2qQ35!sc8e!sc4e!sc'!sZ%3Q2rQ34!sc8i!sc4i!sc'!sZ%3Q2tQ33!sc8m!sc4m!sc'!sZ%3Q2vQ32!sc721!sc321!sc'!sZ%3Q2wQ31!sc85!sc45!sc'!sZ%3Q2ZQ30!sc89!sc49!sc'!sZ%3Q2xQ2~!sc8=!sc4=!sc'!sZ%3Q2zQ2}!sc8!~d42A!sc'!sZ%3Q2{Q2|!sc8!~[42E!sc'{Q2|fMg00>GS3@Q2:Q2<O2S3AO1Q2GfJQ!s0%KQ!#D@%`Q2b!s%'a!s/1a!s%1cO1!s$3S3B!s3/C!su$!sc+bQ!sE%S3D!sH'EO3S3FQ10Q11Q3CQ11Q11p-0f0g02NYS3Gg02O6S3H!s;$Q!s6%[S3IQ3Gi231pn01123000310000!s'$00S3JQ3G!sB$200030010123!s'$i241epB0124g02P7S3KQ3Ef0O6!t,%PSQ3Gf0O2S3Li252H0pB2125i261H!s^$6g02Q2S3MQ3FO1S3NeS3OQ3NQ!s+%!vh%!ut&!uq$!ug,PO3S3Q!ug7Q3GQ!u],Q!u7,!uS&!u5'00!uP<!uK%Q3KQ3P!uF&Q3L!u4%!u/%Q3MQ3QO1S3ReS3SQ3RQ!s+$f6!xv&k!z#$iQ2j!z#8P!z#4P!z#'iQ2jp,2HCg02QK!sF$O!#ES$4Q1KQ1L!#eT-g02RhS3T!s=$O3S3U!vT&!#gJ'Q25O3S3V!#7O$S3WQ13!u4$U!s|,1Q1bg02SJ!w0$cO!#hX-2S3XO!sX$!sP&C!t#1YO1O2!t''Z!t''VO1S3[!tZ43X!#9$&S3\!v@$UQ25!#XK-S3]!s>-I!s>-^!t&$V!u&-G!tX/!s;'I!s;/!th,_!sd$[!t&$W!sL-!#jj+2Q2U!sz-!s?-!sl,`!sl&2W!sP9!tS4!#kJ,!sj%!sp'a!sp$Y!s+$U!v|-7!u50!vy-b!uo-e!#3e0!#3n1!#Xp$3!#3]23S3d!sj-h!sj7e!sX3e!sX-k!sX-!#5$33!#4t5O3S3!#h3-!#jb&!y|'O3S3g!x\,!#dP+2Q2W!s5,g009K!tJ'!uS&!u42d!s<%iO1S3jO1S3kO2S3lO2O2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3y!}t8!#AB32U!}t&3WQ3y!xC$ZQ3x!sc8!#A932!#A9&!sZ&3Q3\Q3w!sc8!#A932!#A9&!sZ&3Q3]Q3v!sc8!#A932!#A9&!sZ&3Q3^Q3u!sc8!#A932!#A9&!sZ&3Q3_Q3t!sc8!#A932!#A9&!sZ&3Q3`Q3s!sc8!#A932!#A9&!sZ&3Q3aQ3r!sc73!#A933!#A9&!sZ&3Q3bQ3q!sc8!#A933!#A9&!sZ&3Q3dQ3p!sc8!#A933!#A9&!sZ&3Q3eQ3o!sc8!#A933!#A9&!sZ&3Q3fQ3n!sc8!#A933!#A9&!sZ&3Q3gQ3m!sc8!#A933!#A9&!sZ$g02T_!sA%,2s2ffO3g02V>S3z!#<o$!#4^$!s213Q11f1f0O1!~i%g003BS3{!si$!#d8+f!ws$!s<$1!s<1O3S3|!#6?'12!sz+g00EOS3}f0g00QIS3~!#d},1S40O2S41O1i271h!sa$7!#>i$f2f1O1!t<62O3S42Q11!#7;'g00BWS43!#m^$5O3O1S44!#5'%3}Q43f!#5'%3iO1S45O2!#;b$46!sK02!#5P%bQ3j!tl%7!sP+8f7g00N6S49g00GKS4:f3O1Q3}f5Q3~Q43f3O1!#kv%4;O1!#9D-!s+'2124!vC-7!vI%!sY%<i283okLpB0128S4=O2Q!wy24=!y#8J!y#4J!y#&!sc0!$&%$1f2!vE$!wt82Q41!u0$!wL,!vY%!w6%44Q46Q48f8Q!uXS!u/8N!u/4N!u/+f4!tu=5!tu56!tu7;!tuV!t/$6!t/57!t/7<!t/R!u|8R!u|4R!u|,8!tX5:!tX7?!tXRg02VX!#3+,rO3Q!#3#NQ!~z+V!~z8V!~z14>!x56!|K$0Q3~!#p:,1S4?O2S4@!uk2!~k2V!~k0A!sK$!~#-0O1Q!~D-B!~i4!~7-Cf6Q49Q4:!~]$3}f4!~,&2!~,,D!vy3!~#?Ei293okD!~#$9S4F!~#6F!xx8W!xx4W!~#7E!~#0!vy82Q!v`4!uo&!vJ$4BQ4Cf7Q!uOM!t~8[!t~4[!}v3!tl85!tl56!tl4:!tlP!}m'@!}m9!s~-;!s~L!uj8_!uj4_!}d0@!}d9!tO->!tOLg02X8!#P702g02XXS4GQ3VQ3[O2Q!s1'Q!#NS+!#MH-W!#OC-!#H>$4Hf0Q3Vg02Y8S4IQ1_!#<5&2Y_S4JQ!$4v'O1S4KQ!s8+!}W&LO3S4Mg02Z=g02ZbS4N!}7&4NO1!sU$4Q1!um$NQ4Ng02[@!}8&4J!v,%Jf0!$'-&4Nf1f0O3g02[]!s1$2O3i2:1y!|O$:i2;1x!s1$;!tg,Q4KQ3@!sx$KO2!tm,Q4L!s>'LO2O<S4Op+02LO4Q4MQ4I!#w3%13Q2!#e#$!#|D$!$?Z$!sA%!#;m$!$>O$!$>-$!$=e$!$=D$!$<{$!$<Z$!$<9$!$;a$!$;@$!$:w$!$:Q$!$:0$!$9g$!$9F$]Q13Q4MQ1oO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dQ39O2S4eg02\>S4f!#y}%4dQ13p-0p-0f1f!zJ+012:!w0&26Q28O2Q38O2S4gQ4f!#xr%2mQ4cg02\gS4hQ2mO1Q4f!#xN&6Q4bQ4hQ16!s=&!#w}$8Q4a!s=$8!s=&!#wT$:Q4`!s=$:!s=&!#w'$<Q4_!s=$<!s=&!#vZ$>Q4^!s=$>!s=&!#v1$@Q4]!s=$@!s=&!#u`$BQ4\!s=$B!s=&!#u7$DQ4[!s=$D!s=&!#tf$FQ4Z!s=$F!s=&!#t=$HQ4Y!s=$H!s=&!#sl$JQ4X!s=$J!s=&!#sC$NQ4W!s=$N!s=&!#rr$PQ4V!s=$P!s=&!#rI$RQ4U!s=$R!s=&!#qx$UQ4T!s=$U!s=&!#qO$WQ4S!s=$W!s=&!#p~$YQ4R!s=$Y!s=&!#pO$[Q4Q!s=$[!s=&!#ox$]Q4P!s=$]!s=&_Q1o!zO%Q4O!s@$oO1O6!s$Kg02]E!ye$gQ3@p-0Q4gO2Q14p-0!s=%O3eO3O6p+03dO4Q!zF$]kS4i!#3i-!#4d%!~#$!s@+1!s@/LO2g02^NQ3hQ3k!#V{%5Q3h!#[Y$25!s<0l!#Z1&!s+%!sH'hO2S4jQ3Ig02_6!sq%f1O3pB0000i2<2Ha!{c$<Q!sM$!s^'!su/12<!#5~$_Zg02`:S4kg02`fg02aR!s@%b;!s-&d!s-%cE!#Xa$2g02ccS4l!#Kv$gng00>aS4mO1O2O3Q!s?$Q4mO2O3g02d!uj%e8Q4kO1!s9$eX!s2$g02f8Q11f!sz%fVQ1!#bE$g4g02gXS4n!s8'hCS4og02hbS4pQ4pg02iBS4qg02ibS4rQ!sQ&Q4oQ!sG$Q!sB$jFS4s!u4%k1Q11Q2cO2S4tg02kTg02l;S4u!s>$5O2S4vO4g02l^S4wO7Q3TQ4p!tL$m>!t-7Q!tE9Q!t@$Q4vg02mbQ4tO4Q!sv$!sUAtg02nIg02o0!s6$!te$3h!v8$oS!#O,$3!sq&O7O8g0301!sw,qO2g030Sf0f2Q3AQ!$?<%31Ef0f2O2Q2<O3dg032!u~%5f!su$i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!yt$@!#;q%11f0!#dE%!#=N%f!#=F$f!#=>&!z4-@f0!#=]+f7O2i2A7__arith!t2$Ai2B7__sat15!s7$Bi2C!s7&6!s7$Ci2D5cstr!#?T$Di2E4cstr!s4$Ei2F3HQ1!s3$Fi2G6Qself!sQ%Gi2H2Z!#8m$!$Cz$3[g00?@S4x!w5$X!uI$!$?b+!u5'0122g00mbg032P!#i06!#iW$!|w&X!}y%3X!sg&e!ui-vf0O1O6!tR,i2I1si2J1nn200112I0002111241112J!u0$IQ4Hg0330Q3?!#CJ%!#L]$Q3@g018[S4yg034RS4zp,1c!#gG&4yQ!s7'!s/+O3S4{eQ4{e!sH%g0360S4|Q3>O1Q4|Q3?O1O3e!#?e$g00RcS4}g037L!sg%g00L`Q!s9$8mp,1rO1g03:I!tG'O1O2S4~!#hq'4~Q4~O3S50eQ50e!#C%&0TZS51!tD%51!tD'p+036Q1Fe!s&%!sQ%3;kS52!sQ&2!sQ$S53!sT&2Q1He!s&%!t#&VRS54!sT&4!sT&5!sT%2nQ1Je!s&%!t&&=GS56!sT&6!sT&7O3eQ!y'%!#[&'!{U+Q3~!#J0$0O!#qu$2!#C0&0O2Q!$KA'p+01KO!#Z6'~!s@,!sb&S58eQ58!tX,>cS59!tX&9!tX&:!tX-J!tX<?!tX3?O2Q!$L+'p+01J!tX0J!tX-?O3S5;eQ5;!tX,@?S5<!tX&<!tX&=!v`&RQ1[e!s&%!w6&WnS5>!sT&>!sT&?!sT%1Y!u0$!$JB%!$Ht&3A[S5@!sX$!$Fr,5@!sb$!$J>0K1jpB112Ke!so%g03C8!{l%f1O3S5A!#3d,!sK%!}w-55O2O2Q!sK2flQ3^e!s&$!}h%57O2ef0Q4He!s&$!~%+53!~%%53!~%'fhQ3_e!s&$!uI%53!#T,$5!$^j+Q55!#s--57!#s#/efdQ3`e!s&%MQ5BO1S5C!tB$WQ57!tB&UQ5!tM%!s],`Q3ae!s&$5C!sR$!tn&!t4+55!#rY0efLQ3ge!s&$!sK&?!#ow+!x;$^Q1Ue!s&'p+02ZQ1We!s&'fGf:fCQ11fH!#]Z5S5DeQ!s&&f?!sL$!#[&,S5EeQ5Ee!s>%3}f0Q5:O2!sE'ef>!wr$1fI!#X_$!#tE&43Q42!#d+'!zr'}Q4!#f-63!sJ$!#Xo'!sTB4!sT%!#Y$&fM!#X}$!sP6!x?$F!#Y</Q5F!#Y=&!#]581!#RR1S5GeQ5Ge!u]0!#^'1N!#^'Qef6Q11f;!#W85S5HeQ!s&&f2!sL$!#Tr,S5IeQ5I!wT$;!wT&=!wT/!#3[$1f<!tu$!vf/4A!w%EV!wW2!w%+?!w%3V!wS-S5J!w%%3!w%'J!w%B!v{-KeQ5!~N&!u+'!#WB-@!#WBKep+03cONi2L3Xws!sM$Li2M3HD!#>9$Mi2N3HD!#A+$!#U:$2n2011!$-6$12!s/&!$'5$i2O3HD!s3%O!sSC!s+$9!sL712;!u&+i2P3HL!t[%Pi2Q3HL!t[%Q!t[ER3HL!s3%R!t[H8!t[ES3C14!sS$Si2T3C1!#9r$T!s`+0!t[;U3C1!u=%U!sSEV3C1!u]%V!u]EW3C1!s3%W!sSEX2C9!s2$X!sREY2C8!s2$Y!sREZ2C7!s2$Z!sRE[2C!w7%[!sRE\2C!$2&$\!sRE]2C!wb%]!sRE^2C!x%%^!sRE_2C!x$%_!sRE`2C!x#%`!sR?2!sR$a5Qtbl!#h1$ai2b!s5$!#sA$b!y:=i2c!sO$!}d%c!ss%!s+5i2d9Qdistbit!sQ%di2e8Qlen!s8+!$8e$ci2f5Qctbl!s5$f!z]Eg6Qlens!v3%g!sVEh!sV%!v7%h!vcEi4Qwin!s4$i!sTEj5Qnle!sU%j!sUEk6Qncod!ur%k!sVC!s+$d!sLHe!tJEl6Qextr!#WI$l!sVEm7Qoffset!s7$m!sWEn7Qlength!s7$n!sWEo6Qcheck!s6$o!sVEp7QLcodes!s7$pi2q6QLwor!sg%q!xz21!sg5r6QLlen!sf%r!sVEs5QL!x{'s!sUEt5Qself!s5$t!uE2!sU6u5Qba!ut&u!sUEv5Qsan!yQ%v!sUEw5Qnex!x'%w!sUEx!}g%!z[+x!sYEy!~/$!sX+y!sXEz5Q!~^%012z!sUE{5Qhold!s5${!sUE|5Qwbl!vn%|!sUE}6Qw!v@+}!sVE~6Qwhav!uc%~!sVD306Qwsiz!sV$30!sVE16Qw!v<'31!sVE25Qhea!v<$32!sUE36Qtotal!sV$3!sVE45Qdmax!sU$4!sUE56Qflag!u4%5!sVE69Qhavedic!wG$36!sYE75Qwrap!sU$7!sUE85Qlas!t+%8!sUE95Qm!{1&39!sUC!sF'1!sF%!#;h-3:1apB213:i3;2HQ!s2$;i3<3HQ0!s3$<i3=1f!t7$=o").
Qed.

  Lemma ff_loop_inst : ff_loopo s2 c r = ff_loopo s1 c r.
  Proof.
    unfold ff_loopo.
    replace (ff0o s2 c) with (ff0o s1 c).
    2:{ pose proof HQ as HQ0. ieq_open HQ0 E. unfold ff0o. rewrite Qhold, Qbits. reflexivity. }
    replace (ff_stepo (ffxo s2 c r) s2) with (ff_stepo (ffxo s1 c r) s1); [reflexivity|].
    extensionality f. unfold ff_stepo. rewrite fast_trip_inst. cbn [x_last x_end ffxo]. reflexivity.
  Qed.
End Inst.

Definition mode_ok (st : fstep) : Prop := match st with FCont _ => True | FBreak _ m _ => m = TYPE \/ m = BAD end.

Lemma dodist_mode : forall k x s here f, mode_ok (dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. rewrite dodist_S. cbv zeta.
  destruct (negb _); [| destruct (_ =? 0); [apply IH | right; reflexivity]].
  destruct (_ <? _); [| exact I]. destruct (_ && _); [right; reflexivity | exact I].
Qed.
Lemma dolen_mode : forall k x s here f, mode_ok (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. rewrite dolen_S. cbv zeta.
  destruct (_ =? 0); [exact I|]. destruct (negb _); [apply dodist_mode|].
  destruct (_ =? 0); [apply IH|]. destruct (negb _); [left | right]; reflexivity.
Qed.
Lemma ff_loopo_mode : forall s c r, match snd (ff_loopo s c r) with Some (m, _) => m = TYPE \/ m = BAD | None => True end.
Proof.
  intros s c r. unfold ff_loopo.
  set (n := 8 * ic_avail_in c + ic_avail_out c + 80). clearbody n. set (f := ff0o s c). clearbody f.
  remember (Z.to_nat n) as m eqn:Em. revert n Em f.
  induction m as [|m IH]; intros n Em f.
  - rewrite iterZ_le0 by lia. exact I.
  - rewrite iterZ_step by lia. unfold ff_stepo at 1.
    pose proof (dolen_mode 4 (ffxo s c r) s (code_at s (is_lencode s) (Z.land (f_hold (fpull2_if (ffxo s c r) f)) (x_lmask (ffxo s c r)))) (fpull2_if (ffxo s c r) f)) as M.
    unfold fast_trip. destruct (dolen 4 _ s _ _) as [f'|f' mode msg]; cbn [mode_ok] in M.
    + destruct (_ && _); [apply IH; lia | exact I].
    + exact M.
Qed.

Theorem fastc_proof : FASTC.
Proof.
  intros s1 s2 c r HC E HQ HU Hh Hl. unfold amodify. cbn [RES2]. split; [reflexivity|].
  notHB HU E W5 F0. pose proof HQ as HQ0. ieq_open HQ E.
  pose proof HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
  unfold RESTORE. cbn [w_s w_c w_r].
  set (cR := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)).
  set (sR1 := iset_bits (iset_hold s1 (ir_hold r)) (ir_bits r)).
  set (sR2 := iset_bits (iset_hold s2 (ir_hold r)) (ir_bits r)).
  assert (ER : is_mode sR1 = LEN) by (subst sR1; sacc; exact E).
  assert (HQR : IEQ sR1 sR2) by (subst sR1 sR2; ieq_close E).
  assert (HCR : CORE sR1).
  { apply (CORE_keep s1); [exact HC | subst sR1; sacc; reflexivity .. | subst sR1; sacc; exact C14]. }
  rewrite !inflate_fast_eqo. rewrite (ff_loop_inst sR1 sR2 cR r HCR ER HQR).
  pose proof (ff_loopo_mode sR1 cR r) as HM.
  destruct (ff_loopo sR1 cR r) as [f mm]. cbn [snd] in HM.
  unfold ff_posto, LOAD. cbv zeta.
  destruct mm as [[mode [msg|]]|].
  - destruct HM as [-> | ->]; subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc;
      (apply WMID_mk; [ieq_close E | uw0 W5 F0]).
  - destruct HM as [-> | ->]; subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc;
      (apply WMID_mk; [ieq_close E | uw0 W5 F0]).
  - subst sR1 sR2 cR; cbn [w_s w_c w_r]; unfold wset_r; cbn [w_s w_c w_r]; sacc.
    apply WMID_mk; [ieq_close E | uw0 W5 F0].
Qed.
