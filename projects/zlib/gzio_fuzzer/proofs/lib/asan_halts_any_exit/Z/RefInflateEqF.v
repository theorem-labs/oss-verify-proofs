(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqF.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeF1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeF2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateEqA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateEqA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateEqF () := KReplay.lz_vm "#$nmI99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z;InflateFast3ffs00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive03C!u@l4f_op!sum7x_whav!uZA1!t>m5f_len!w4>t!sB<3pow!w3G2!xU82eq!xo/!u\60!vtqsize!sxqnext!uR85False!{'>>pow_pos_nonneg!sk84Tru!sj?:pow!sf&K!sf19Datatypes4list02I4!sj&9micromega:ZM!s1';!t#%!v,$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!#8MH1!tAD3Op2!t=G!y]>!v?$!sF=6option!x{8!vA35!t~I3!sqF3!x_<8B!sJ&!sH6!|T-CZ!sT$Checker_soundK!#8/:!|T>bool00K!sFA1!tZA=!tZ0C!|F<4findC!ts73not!#8c`@Ref!#8f%SafeF19win_placeC:!t#_=!t#,EqF8FastCong3SRC!#Bfl7fromptr!#<[n6f_fromK!tsu1!#?r<add!w5x9copy_op_c!yV88eq_ind_r!tKx1W!~WI5!#4WD!~zG7!#AUm!vU&!sxnfset!sxd<InffastModel3cp!#Fx<6to_nat!{}pdist!u6n8cpn_keep!#L<oin!ujphold!swpbits!#9g73and!#M1b!v~0;!~Z+!y>>3eqb!sC=ltb!usm9!{i$from!t?=su!t?n8!t?$le!y$b6ZIface6wrap32!#8fu2!uim5f_ou!#RR<8eqb_spec!#@g;7reflect!#H%,!sk&:!s,%_dec;Z_lt_le_d!sp46Specif7sum!#AY&!#8QA!#MR%4!#8S=3Pol!#Eb-!#St53!uj=lt!ujB8BoolSpec!t|8!#:$17!tU>N!#G57!sg24!~\8!#S5$1!zhh9!zh%_i!#Dc86!#>3$!sB,7Classes?Relation!s6&;!xz$xivity!sTEBPreOrder_R!s]&e!wZ<;le_preorder!w]<3na!zE$!zh;nat!u>$!#60clateState7code_at!syn;is_distcode!#Fvl5fstep!#Ftodo!#=uh!up+9!vk$bits!#55ndr!#Azf!x`2op!y|<4neg!#;g<4land!#;hr!wNr8!uY$val!wMopul!svozmask!svnx_beg!xB=and!#?Mm6x_saneK!~<s2!xsn3BAD!#ZjC!#k^mTMSG_ff_invalid!{:$ance_too_far_back!vPt!u7b!#XZ3=dist_tailcopy!t'r8out_!s~e!u}/L!w<;!#9td!#644!#Ym$!#V6v;!w=$base_c!t/yrefill2!#J:d!t/1=!#BW%range'!#aSA2!#H/'4Bool!s'$>negb_false_iff!#U4<eqb_eq!v;x<fdrop_field!#=Qa!#Ef%3arr!{Km4f_ob!upx7fpull_c!~Gs!#B9$_S!z%nD3IEQ!#8nm7is_mode!syrla!#@Yo7is_wra!#D/n;is_havedic!#BSois_flags!utrdmax!turtot!#DJb!tu4head!turw!#Jhd!sz5!$&3d!sz5hav!szt!$'15!#CE4!#Ota5ZProg3blk!u4n=is_window_!t#q!y|$!#erc!sy4!y{r:is_lenc!#6Xtnex!#6Xrsan!ttsbac!xco;is_self!ybe!#@$%7arr!#D3d!tr09!{X+!vjrlen!#9Drwork!#4Yqcode!#7Mrche!y]c!#As0;LIVE_length!xir!s{g!t{7offset!t{r!s{g!t{1:!t{$extra!xsr!szf!ty1<!xs'!#8Bx!s|e!vx7!|ms!#hm&!uzr7LENLENS!xrr!#<7e!vs19!vs$n!#8Pp7is!sys!us$!#g>q7!#Lh%!sya!#<7-g!#4Oo7order_!#3NoCODELENS!$NQ8o!$8Vc!yt16tbl_eqK!u7ncodetype01!s|x2!s|x3!x1n3LEN!sua!#q#0ast_trip!xfnF4ffxo!$U2<!$HW+0!#}679F!#a6$!#s`b?!#\w0D4CORE!~Lh5shl32!vQo8okT_lens!$X{9x!}PpF9okT_dists!#e9>_dec!$G|5;Zify!$%'%7rew!#f$?4of_N!skB5mkrel!$[S=N!y@:7iff_sy!$5f34Znat3N2Z7inj!tm$!tOA9and_morph!$Cl8iff_refl!smB6eq!v&7!t\+9i!$[8&!w<=shiftl!xZo;!~B+!#fXb!#=%1c_inpu!$AYm7x!sxg!#Cf1c_next_o!s}p6ir!sxr<ic_avail!s~e!vq2l!$#Bp7x_d!sxq8x!#V/g!{\11W".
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
    ltac2:(KReplay.run1z (kr_t_RefInflateEqF ()) [] "#-\Yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g001@S11g001[S12g0027S13g002US14O1g003:S15f0O1O2S16Q12Q!s5%g004IS17p,2x1O1O2O2Q11Q!sl$5[S18g0069S19f!sD$g007IS1:Q!s7%g007eQ!t9$8BS1;Q14O1O1S1<Q13Q1;!s%1!sB&=O1S1>!s2%?O1S1@O2S1AO2!t,$8gS1Bg009AS1Cg009_S1D!tl&Q18O3S1Ep,2Xzf0O1!ty$BQ1CQ!u8+!sJ&F!s>%g00;1S1G!sC1H!u[&FQ1Hg00<CS1If0!s6,`Q1<Q!te%JQ1:Q18Q1<O2!vT$8!s?$!s<'AO2pB1000!s+%S1K!sK'<O2S1Lg00=HS1Mg00=d!s|%f1O3pB0000i202HapB0120S1NQ1LQ1M!sf'!t$/!sF$Op-0p-0!uc$C!uQ%>HS1Pg00>hS1Qg00?TS1Rg00@@S1S!sI%@iS1T!s1%ARS1UQ!s%'g00B1S1V!wN%WO1S1XO1S1YO2S1ZQ!sf$Q!sa$Q1WO2S1[!s4'UQ!s\$2O3O3g00BPS1\!x%$C<S1]Q1QO1!s?$C\S1^!s5$g00D<S1_!se$!s+,g00DZS1`Q1Cf1O2f3g00E8S1aQ1CO1O4f3!sT'!sI$2O2S1bf3Q!sG+!sI/!s:%!s6,!s_-3O2S1c!s_/S1d!sn1O4g00EVS1e!s9$g00F4S1fg00FXS1g!s;'GCS1hg00GbS1iQ1ig00HBS1jg00HbS1kQ!sQ&Q1hQ!sG$Q!sB$IFS1l!ug%J1S1m!ti$;g00JTS1n!|&/oO1S1pO2S1qg00K9S1rg00K`S1s!s[$8O2S1t!t|$LCS1uO7S1vg00LcS1wQ1iO1Q1f!tT7Q!tk9Q!tf$Q!ta&>O2S1xQ1rQ1tO4Q1uO7Q!s}Ag00MES1y!tAV!uG%3!uq%2S1zg00MiS1{!t\'n!s%$=O1S1|!sI%}!tc&S1~!t'B}Q1{Q1q!sV&!u=DQ!u8Xt!t3$x!t3&g00NPS20!sX7f5O6S21!tV-!sN:6O6S22O8!s$%g00O4!sN,jO2S23g00OVf0f2g00PHS24g00PbS25g00QBS26O2Q1BQ!s6%bf0f2O2Q26O3dg00RN!y]%f1O3O4S27i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__p!sP%7i284__p!sP%8!#4x1!#7Q$f!#7D%28Q28!#9z$!y5'f4O2S29Q12f4f3!#:B+Q18!~;$2:f6O2f8!#71-!s+2124!s+$5!s+$6!s+$7!s+$8f0Q1IQ1:Q!#9^,AO2S2;Q15f;O1!#9S-!sI'f4f8f:p,3XwsO9i297__arith!vF$9i2:6__sat3!s6$:i2;!s6%4!s6$;i2<2H0!v+$<i2=1H!s1$=f1f0O2n20010!s#$12!s/&i2>1a!sb$>i2?2Z!sb%?g00RmS2<Q1EO1S2=eQ2=p,3Xn!#;e+:Q!#;E,!u5'O2S2>!v`$7!sB8?!w%%2>Q2?!#<S&0g00SFS2@p,2x2f5O2Q!s2%1f5O2S2AO3!sQ$!w`&Q19Q2AO1S2B!#<%$2BQ19f5!#?K$g00T_S2CQ2BQ2AO2O2O2f0!t?'!y2%Bg00V8S2Dg00WLS2E!#?Y%X]S2Ff0O1O3S2G!yA1Q15f2O1!#=C%!s2$!x<$O2S2H!yI&!s3$I!#@r$Z1S2Jf3Q15f4!s]%!#AA+S2Kg00ZNf5!|{$[mS2LQ2DQ2Ff4O1!s0$Dp-0f!t|%1Q12!x-%S2MQ1:f0Q2Jf!t_$8!uj%!ul$\KS2Nf1O1!zY%i2@1j!zF$@Q1Mi2A1xi2B1in0112A00021012B!s'$i2C1f!xf$C!t@,5!t@%O!t@+5Q15f6!t@'p,2EWf1Q1JQ1KQ1NQ!#?-3!s%-PQ1QQ1R!#>;&!#>D1XO2S2PQ1[O3O3Q1\O2S2Q!s[&!s/+!sd,!#>k'!s%/YO1S2RO1S2SO1S2TO1S2UO1S2VO2S2W!sb02SO2S2X!sp'!sH$Y!tJ+!t>92UO2S2!u/12TO2S2[Q!sc0!#@6&!s$%Q!#@7%Q!#@23!#??'6!#?9/4O2S2\f6!#?r/2!sI'c!sT2!|,$]!sT/S2^!sY$1!t4;!tD86O2S2_!tD1O4O4Q!#@E%!#:|o!#<s-oO1S2`!{z%aQ!#=9+!u}$b!#>i'!sv?2bg00]bS2cg00^IS2d!s<$a!sq';Q!t/%O3S2e!#=NL!tA@e!ty-!#BB%2S2f!#@iH!#>;F2a!#A]K^lS2g!sw9vO6S2h!#@1wz!ux1p!ux%i!wxIi!uY$!vM'S2j!vRF!s=:v!s_,!u=V2f!#Ej/S2k!#Av:8O6S2lO7O8!#Cx}!#E,&S2m!tV;9O6S2nO7S2o!up`!y}&!|q'S2p!|tCQ2c!wz/qO7S2r!#E#&S2s!s/%Q23Q27!#C{$!#Co$!#Cf$!#C^$!#CV$!#CN&D4__x!s:%Di2E4__x!sB%Ei2F4__x6!s4$F!#Cp$!#Ch9!s%+1Q!#:J-f4!#:E$Q12Q2Jf6f5O2f!s6&18f7O2S2t!#DN%5!#DN%uQ1I!#Su%2v!#DW1!sW$wQ12f7f5!t#%!sb$7!sb&x!tO$xf<!#Sd&!#Dw+8O2S2yf=O2S2z!sM$tQ1:f7f8O2!#U<0!s+D!#EC6D!s+$E!s+$F!#EU12;Q1Hf9Q15f:O1Q15f!xL$!#Ee+7!#EL+3f5f6f@fBp,2Xz!#EW%?!#EL$!#EB$!#E8$O2i2G2Hj!wV$G!s+$@Q2Ef5O1f3O6Q2CQ15!s4$5O2eO3i2H3Hiw!sO$Hi2I2Hi!s2$Ii2J3Hog!s3$Ji2K2H!s2%K!s+$Bi2L1!s7%L!#C>%2GQ2HQ2IQ2K!#Df'_PS2{!#Df,{!#Df,|O3!vj@B!s+$!t+%1Q16Q1:!#]S%!#C`'}Q!sF$g00`bS2~g00b4S30!t3$g00cCS3!vu$1O1O1S32f1O3S33!#SV$34!t%'!#\8$9!t%%9f2O1O3!#\6'ccS3!tD%3!#E9$3O!#L=$Cg00e4!t:$Q!t%%!ss+g00fHS36Q33O1Q36!tO$!sE0gWS37!sE&7!sE5hhS38!sE&8!sE2Q19!s@%!#`'%!s@-35!sZ&5!s@'!sW%!s=&!v$&3!}2%O!#Mf&!sa%6Q!vW&Q3!#Gt'1f2O3S39!u;%2!t;27Q!s@%7!s@48!s@&8!s@319!s@%!w+,!u1/9!w'-!u1-!sW$!wB+!u/319!u/23!u/$3O3S3!|d$9!s8$3!t6-:!t6%!s=$O2f0!uy;4!sp$4O!x3&4!uv5!sU05!sU$5O3S3;!v6%5!v65!s@$8!s@319!s@%!#M?%!v62!sZ$5!s@'!v6+!sW$!s=&!x?6!tm36!tm$6O3S3<!tm%6!tm5!s@$8!s@319!s@%19!sZ45!sZ&5!s@'!tm+!sW$!s=&!w{D7!tk$7O3S3=!t7%7!w{2=!t4%7!w{3!u]38!sp$8!w{%7!s5$!uZ2!sU09!sU$9O3S3>!ur%9!ur5>!ta%9!ur5!sZ$5!s@'!ur+!sW$!s=&!w_4!tQ3:!tQ$:O3S3?!tQ%:!tQ5?!tQ%:!tQ5!sZ$5!s@'!tQ+!sW$!s=&!wCB;!tO$;O3S3@!t5%;!wC2@!t2%;!wC3!uA3<!sp$<!wC%8!s5$3!tG>=!sU$=O3S3A!tG%=!uV5A!tJ%=!uV2!sW$!s=&!uVB>!t5$>O3S3B!t5%>!t55B!t5%>!t52!sW$!s=&!t3@?!t3$?O3S3C!t3%?!vc2C!t0%?!vc2!sp4@!sp$@O!#82%@!tz5!sU0A!sU$AO3S3D!t0%A!u:2DO!sO+!u:0!sq4B!sq$BO3S3E!sq%B!sq2EO!sO+!xG?C!so$CO3S3F!u<%C!v'2F!t-%C!yh3!ta3D!sp$D!yh%!s5%!t^/!sR0E!sR$E!vW%!s5%3Q2L!tp%f!tW$C!u'+f0Q19fG!te2!sv0G!sv$G!tJ'!sR$O2i2M1zpB012M!t'&35!t'3!t%&!t02f0!sm-!sh%g00j9S3G!s],!vN&F!tg0f!vM&!s<%24!sR,O2!s5&!sD&2O4!u?5F!u?$FO3S3HO1f1O6!wy$HO1f5O6i2N3_H!t_%Ni2O2K!#I^$O!#bu<!sF$=i2P2K!#J@$P!sREQ3_H!#g=$Q!sSER3_!#dV%R!sS+1!sS;S2_!#dw$S!sR?212>!zq14O!#A{-!xr+4!w2%!#Aa%e!#F4'1O2S3Ig00jT!s7&f0O3O6!#G=,LQ10Q2}!t51IO1S3J!t8+S3K!t;-!sC$L!t>+S3M!#xO/L!z~'!#fJ+!y|+0Q25!#F|$kkS3Nf0Q18O2!s;+lHS3OQ15g00leS3Pf;Q2Fg00n9S3Q!#K+%2!|8%;!yO$!uV$RO1S3S!u-$!s1$TO2Q3P!uz&2g00nVS3UQ3Rg00oiS3VQ3QQ3TQ3S!sh%O2S3Wg0115S3XQ3Qg012IS3YQ3W!vu$!s-$!sQ%Q3Rn!xo'2010!uF&Q3Of0!td+!s:+Q15Q2~Q!u>&Q3QQ2J!u<,f0O2!u@2ZQ!tk%15Q3Z!sH%!s?%[O1S3\!uY$!s1$]!t4-!~t$!ug-Q3UQ3[!sp&3]Q3\!u]'Q2FQ18!sx%^!uE%!s\02~Q3^f0O2S3_!tX'9Q3_!w8$!s-$!vO,`Q!vJ$Q3YQ3`!vE&`!vE,^!vE01Q3[!vV:!t$$!v?+!vd-!tu%aO1S3b!tU$!s1$c!u'43a!ua'cQ3b!to,d!to-d!to&d!to,a!t^1S3e!u$1!u62!t}&N!{</8O2S3f!u@:!#Rr-!uH0gO1S3h!uH$!s1$i!uH/1!uH$g!uH'iQ3h!uH,j!uH-j!uH&j!uH,g!w$<G!tX3S3k!zcG!sY$!sc'O2S3l!uB2m!zn-m!sS1!sG%nO1S3o!uc$!s1$p!|+0!tf,9!uy3n!uy'pQ3o!z~7qO1!vW42~Q3q!u$1r!{--r!{-&rO!{--s!vs-s!vs&s!vs,q!{-3n!{-H!w:6!t^%tO1S3u!t]$!s1$vO2S3w!ut3t!ut'vQ3u!sa'xO2S3y!t}-y!t}&y!t},t!tl1!{9?S3z!#AF%!#u\,3zO1S3{!#]l$3{!#G~&!wB$CQ3{Q3z!vU%|!#>L&!#8;&!yG,!#8;2Q3fQ3e!s2'!z7Af0!x,/!vZ2}!z+-}!z+7~O1S4!#5d$!s1$1!z+E!#3I$~!t$&41Q40!z+64!v}&!#6+242!z+043!z+,4!#CX$!s-$!z++44!x,,4!#=J$!s-$!x,&42!z+3~!z+9w!tY0xO2S45!t$-5!t$&5!y/XQ!y/$!xP,g013Y!#5N1g014;S46Q1HQ3fO2Q!#5^$!s7%!xm1f1!|23>!#5x6>!x5+47O1S4!zM$!s1%9O2S4:!wD247!wz'9Q48!sa';O2S4<!v%-!#U?$!s-$!w''7!#5~G!t^$S4=!zm6!u6'!#5e$!u/->!z_,4>!z_64?O1S4@!uP$!s1$AO2S4B!zbH4?!uf'AQ4@!sw'C!ze1DO!ze9D!ze1E!ze-!#M4$!s-$!ze,F!v`-!#I=$!s-$!v`'D!yG24?!#5k@>!#5k6!vV-GO1S4H!t]$!s1$IO2S4J!uw3G!uw'IQ4H!sa'KO2S4L!t}-L!t}&L!t},G!{bN!zq1!z4/1Q!yt%M!t;-M!t;&MO!ytB!y^+!x\E1Q!xD3NO!#;174N!xD1O!xD-O!xD&O!xD/P!u0-P!u0&P!u0,N!xDI!w_/1Q!wG%Q!t$-Q!t$&Q!wGXS4R!#:444RO1S4S!#:4$4S!#X\&!#:4%4SQ4RO!$0e$1Q1Hg014^!$2L94Tg015ES4UQ1:!sJ;V!tH$!#o94O2S4WO2S4XQ4UQ4VQ4W!#MI&!so63S4Yf0Q4Vp,5Xfillf>!$-Y1!s`$C!$'g&!$'_2bf1!$&c,4Z!$%pB2q!#y>B!#}k92kO6S4[!#y||!#x2+4\!#y|:4O6S4]!$>t-q!#xMQ7!vp-:f0f!wu$^!#Wl%2Q18O3!#w4+4_Q11Q2:f4O2Q1:f3f4O2S4`!#uzE7!#u\%!#uI53fA!#u<%6!#u<6!yC'G!yp53S4a!$4g4!#z63!$2f/g015eS4b!s1%6N!s-&o!$+l&4cQ2ZO3S4d!$3&%2[!$330RO2S4eQ1Z!$2x&\O2S4f!t5&4f!$3A-!$3=E4Q1c!$2y$!$LD'1!sI5!s_-2\f4!{I/g!s5/O4O4S4h!$2NC!$27E!$TA$n!$K@&4i!v=%jQ1r!$$>,4k!$04_!su%!$+#+4l!suC!}%]!$J1G!uP-m!$/4[!tr/!t[922!$'mC!~a1n!$-qG!#4p9k!$0k`b!wj2o!#4=:7O6S4p!$0k]4\Q2l!w=/!tfE!vB-!#5R%!s$'!$/%L!s+$D!#5f%B0128i2T4__p!sR%T!#3^9!#5z$f0O3S4r!s5&3!$,^$4sQ4s!#67,t!#=0&!$-E%6O2S4uQ12f6!$Kv%2vQ11f9!$C8$!sE$v!$-A+!t%$6!t%&wQ11Q4wf;!$-a-2tf<O2S4x!sS&7f!sR$y!$&W=!#7YB!$-U-!$-I%!s+$T!$-O&Q2>!#kD%!#7D-!#8077fBfD!$K>$!$-U->!#8?4!s+$=i2U1l!wC$Uf0O1Q4W!$Ew<!#>G1!#>2D!$9AC!~e0z!#4@e!#3,Z4]Q!~XJ!|^=!$VS-!|1,!#>_MB!$7V32MQ4_Q!{;$f5Q12!#>G$!$6044O2f6!$6a'4f5!$2#A!#>o/!z0%!z&%2>!#>x>n!ye'8!ye7!yZ'i2V1sn200112V00021112U!s'$!sQ$VQ4Yg017MS4{Q!#x5$!#x&&2g017oS4|!$3`%!sA/!ua$!s2$!s@&O2!#O%$!sL0O3!s;&!#|e%@O!#Y\%!sz+!#{]%A!sz-!#{?%!s9&!#Uu2!#Z'1PfC!#Uw6C!#Jn&S4!#[O'9!$94$!sC&S4~O1S50O2S51O2S52!#K]+52!#K]$52!sm'Q4}!#LN6!t^/1Q!sn%3!sn-!#vW$!s-$!sn:S54!#L1454O1S55!v0%55!u1&!#L1&55Q54!#L1+!ve$!#~5%B!v~%LQ1CQ4~!zu$!v^'!vV4D!vV7D!v9$56O1S57O2S58f!v@$9O2S5:!uP-!$3%$!s-$!uP&!v#/!sU$;!sU-!$1X$!s-$!w^&5<!un6<O1S5=!un&=Q19!t_%!un&=Q5<!un%!{E$MQ3UQ4}Q4~O2!y8$!#tK$!tR%!u,%>Q!$:`+0Q3Pf0!tb+!$:P&0!u7/3I!#d`,IO1Q3L!t}'?O3S5@!u$4?O1S5AO2S5B!u'$AQ19fE!u'-AQ5?O2S5C!u-+CQ!#{U%!w[$5>!vE-!$0<$!s-$S5D!tI'EQ5EO3S5F!tL4EO1S5GO2S5H!tL$G!vQ3GQ5EO2S5IO2S5JQ24Q10!s9&Kf:f0!#JeE!$XN32P!#J8&!$V:$S5L!#J-&5M!sS4!$Vr&4e!sS&NO!$Vj4S5O!#JRE5!#J%&]f5!$V_/5!#Jd6!#Rw&5Q2\!sJ%!s8%c!sU/S5PO4O4S5Q!#<+`!$J}$!$PN&S5R!#J=_!$Vb'!#KD%5S!#Ea05T!t,C!$SY:!tDF|O2S5U!t?2VO6S5W!#<}Z!$N[BiQ2cg018!yl%!$og$<O2g0196Q1?O1O3S5X!t[+YO7S5Z!#L~Z!uy@z!#A<05[!#KvF!vW%2`O2S5\!sa&O7S5]!#AWY5V!#L#_5\!x'2^Q!$UQ$S5_!vSxtQ1{Q5U!t>+`Q2nO7S5a!u=C!v}F2cQ!xh-bO7S5c!#L^eE!#Ck/!#L\>!#[g%4O2S5d!#CY&!#KY$5e!#D;%8Q1:f7!$p+$5fO2S5gQ11Q!$qP&6O2O2S5hQ!#L2$!sj%8!sj&i!$Sz+S5j!#LB%=O2S5k!s3$wQ5f!$Smq!#LD8!#9L&fG!#3z$l!s2&!#\q6!#>s0GO1f4f9fDfEfF!$T,/S5m!#Er4Q1!$nW1Q3UQ58!#C&%!$<z%!#:c%S5nO1S5oO2S5pQ1:Q5o!$R;%e!$?S15!$EZ%0!$4[,5D!#=x&3O2S5qQ11Q3KQ3M!#<72!#>s&!t@$rO1S5sO2S5tQ12Q5sQ!$9@&!#<C%sQ3PQ5r!#=N,r!#=N%!#~k-5u!$@R0!t2'3O2!tx%3!#5-$v!sI&35!sI+4!sI$3!$Mw$3S5w!$=;+5O!#{{'!#K5&0O2S5xQ1!t<$9fJ!tx+f!#C|,!#T&$5!#~P,5!#~P%5y!u'/z!#B;+!$sH'!wa'I!wa%I!y6%!#~6%5{!sA&!v=+{!#n<13PfI!#EB6I!tF'Q5{O2S5|O2S5}!to-}!to&}!sO'S5~O2S60!$ql?!#j?8!#?//2Q1d!#>i$!#>F'61!#SEb2c!#9/,62!#=8C!$iO}!#[c+63!#Rh0!t9Q2mQ22O7S64!#:/_1tQ1{g019TS65Q!#7~%fO3S66!tv+!$k:A66!#=//O7S6!#8OZ!$e`::!$zC%69Q!#]N33O!$`-$!}&+5O2S6:f7!s:-Q3Qf4!s?%;!|%%6;!#Uv-!#7QK!$d-02Q15fLO!#s`/!|V1!sC$9fLO1f9fIfK!%&[&!#6x$i2W!%&@$!#m|$Wi2X!s6%!vP%Xg01:7S6<!$}J$Q2EQ5~O!#3j&!$}G/!~c%K!tC%K!~O%!~S%!$}N,!u2$@Q1M!$}?6eQ60eO4!#6|25|O1S6!#O]%6=!#3V16=Q5~O2O2eQ19Q2!sR$>f1!$E,%O!s+$!$H+?212>Q5JeO4!#R`&!xV%?f;f0Q56Q24Q2DQ5!x;$BQ2D!u{$nO1Q57O3e!#M9G!#L-,!#JiD!#J<D!#IWD!#H[D!#GHD!#EwD!#D_D!#Ckg1{!#Ck+O7S6@!#Ch~!#Ch55dQ!#CR$5gQ5hQ5jQ!#B['12!#C_%!#Bb~Q!#A]:5pQ12!#A&,!#xDRQ2X!#Tc+2YO3S6AO!%+V84b!s+$cQ2XO3S6B!%-k,[!%+N7!$#i7!#x872\O4S6C!#ww+c!#wq/6D!%'2G!#LaD!%&P,!|mc!#SF94oO6S6E!#<=Z2!#kJF!#PQ,!t6D!s=94!$|JC5^Q!#t__2pQ2lO7S6F!sg+67!}id!}cF4r!}`$_Q11f7!#Mt$5O2O2S6GQ5e!}j$xf:!#kY-6:f;O2S6H!#=<+6f7O2S6IO2S6J!~-d!#Md<!%<$+G!#=L$!#M_6!sC$!#=g+f8f9fD!#M]0=!~{7!uC$56!~s8Q!~p>!~8+4e!#`U+!~[,PO3S6K!$'j,!sfFZQ!sX2!#3'F6C!%P80!$'Bf!$'<%2S6L!~nr!~RF!s_\!#Fv?L!#Jv/!sr,!#5d?SQ1rQ6L!#3N&8!$%y[4!%0t`!wM%!#\x+6MQ22!#3}`4pO7S6N!v#I!%;R$66Q2fO3Q1{!v2,S6O!#4]k!#4T=4tQ1:f6!$8G$!#[=$f7!#x\0!#4e+9!#4e1:!#G7$2JQ6If7O2f8O2S6P!#4_j!#4Y+!#4EK!$?C&!#4K-<!#4K82JQ56Q5oO!%Ip/eO6O6i2Y2f!w,%YQ50g01:SS6QQ4~!#@mBPQ1QQ5M!#3g+!#3e'!#TmD!#T@}21Q5b!#Sk[63!#Sk%R!tM[m!{|$!}`C!#SiE!#eC/6SO7S6TO!#Snb!#=d:!#Sn&f5Q1:f2!#Fa%!{r$9!#=7$U!#Sv+6O2S6Vf9!#Sv1!$2Q$6WO2Q1:Q6W!#HxJ!#S}=!#=^/2Q!$r{$!#T'0!#dW&F!#T:4!$tK+f3fCfDfE!|5&;!|55O2O6i2Z1C!vA$Z!%5t$2Q!#}]$!#}k%O2!#x{+4}Q4}!#{{44}O1S6X!#SD%XQ!#~k06XQ4}!#AX$Y!#xM%4}!s|&!sk,!sX%!tL&!y5$!sk0!s;&4}O2S6Z!$3YK!#I~0!#w?3!$CB-2!#>IO!#8l<]!}=\5`!#^h1!t3<!#R+E!#]?,O!$3<US6[!vw11Q5xf!|+'I!#9E$1Q2IQ12f2f2!{Z6!$2t7S6\!{?&:!zd&!|?$!{%/!zz%D!$Jx<!t^&12Q56!$s[$!#[g$Q56Q!$#c+!%Xo_!%WV'!#~{+!#Ev'[O3S6]!%Vr%O!%WY>1UQ2VO1S6^O2S6_!sy'[Q6A!#F[<]!#F[,!%Z-,6`!sP&6`!%X1W2^!%Wm3!$$M,!#S>8!%WI&2_!$Kp0!sc1S6a!%WLv!#e~$1qQ2iO3S6!{;1!#w[F!#BY%b!#Hi,!%S'$6cO3!#R?L!tr@c!td$!$&S'6d!su`!%Rk%!%Q;'6e!suC!#JU,!%Of&!#]C_!%OPK12Q3Qf2f4O2S6f!}<06f!#Ro$O2!$GL$5O2S6g!#ES%3f4O3S6hQ4wQ4w!$H6+6iQ!#if09!se%9!#zY$Q5!sF$5if=!$@;49O2S6jf>O2S6!#^s$yQ1:f!s?&l!#^uQ!#F:B!%ON=Q19fHO1Q15!s,%!$H%?!%OV$9f:fEfG!#FM-@!#=>6!wX$!%OR'!#jF&4}O!#jF7!$7g+!#j:QZeO4Q6YeO4!#>P+i2[1bn200212[00001021100!%17$i2\2b!#iY$\!s+$[!w_$!$ue-!$j5&?!#w%6!$BC$!}M$mO1S6nQ19Q!s1%oO2S6p!$>516!$|r&6oQ6n!sa'qO2S6!#{U,6!#{U%6!#{U'Q6m!$f]7!t//1Q!so%!${j,6!${j%6s!so<S6t!#AI46tO1S6u!#AI%uQ!$D}'!#AI$uQ6t!we%ei2]5Hfull!v\$]i2^2W!%5M$^f0O1Q2<Q1HO1Q4{!$mf5!$E\&!s?5!#Dg$!$qL1Q4=!$FN%G!wI3!$FQ,!sB/@!ss-@!ss21!$uN>!$sA$B!$sA/B!xZ,v!$sA+6vO!$sA46wO1S6x!vi$!s1$yO2S6z!$sAG6w!y9'yQ6x!sw'{O!$m{-6|O1!$sA66|!$m{/6!$HI+Q6!|{$5!s-$!$$<'6~!yB-~!yB&~!sG'Q6|!$m{16w!$sA@B!$sA6!vV,70O1S7!uj$!s1%2O2S73!u>270!u+&72Q7!sa+4O2S7!${},7!${}%7!${}+70!$nx>!xV2!wTE1Q!w<276!w<1!$r9&76!w<077!w<,77!w<%77!w<-78!u=-8!u=&8!u=,6!w<I!vW/1Q!v?%9!t$-!%WS$!s-$!v?HS7:!~h57:O1S7!#|~%7;!#Ms%!~h'7;Q7:O!$Lx-!xg/!$PO$4TQ!$q9-!$pu2B!$,b[!#Cs/3!$iE7!#p1'7<!$qG{4lO6S7=!sdC!$ZL[!$dtD21Q4l!$ZLa2!#Dza!$?j$4j!#D'&7>!#Ca+q!#a`]!#CS94^Q4tQ4t!#a3$f7Q4w!#a318O2!%jG%6f7!#A{K!$+}DF!#AOA3f:fE!#AG,!s+$n!#We8S7?Q!$sP9!#nCA!#O6+WO3!#OS+4e!#m[5!$c$+!$qVC!$pdd2cQ!&:l'!srC!|Ch!#xx;!$pV~Q4pQ!$p%~1jQ2l!~3en!wJF!}^,4qO8S7!$+i1!#z$fi2_4__p!sR%_!{I<4rQ4`!~/$!#Mm&7AQ7A!$IV%2f7!$7s$Q6iQ11f;!#N]$7O!$f~+2xQ11f=!#Nj%9!$IV$7B!~w/2yf>!#D@%8f:O2S7!$p^&9f:!$gL?!#N/Z!#dD/!s+$_!#3P'!&:H%!#{,+IO1O2!s/&!#3nC7f;fFfH!$oD3!#3x%A!#3x4!s+$=!wM$!$oE<!#<o?!#<6D!$nvD!#;r}!${GE1!}o~!}o%2!}od!#nL/!}H1!#mZq2M!#<6%7AQ6G!|V'u!$xa$2xO2S7D!|L,6Vf:O2Q2yQ!$x/e!#mE6!{y%!#<NF!{Z9!$'o5!{T,!$q:A!%dY&QQ!&$u&!#IJ-E!vO$!#Uq2!$OW$!$kz$7F!#Jo9!#Na0!$lg,!#Pe$D!#Hm&f0O2S7G!$p<+D!%[Z,7HO2S7IO1S7J!#O`63PQ7I!#Kr-K!#RK/!#Mg%J!#Q`2O2S7!%B-,7!%B-%7!%B-+7K!#KC17G!#KT8!uuA1Q!u8%MO1S7N!#M\63PQ7M!u8/O!u87N!u87!%@y,7!%@y%7!%@y+7O!u8BS7Q!#Lg5QO1S7R!#Lg%RQ!$lF07RQ7QO!$oq-4{Q7E!#rh+!#W3$!s8/!#rz+7E!$wR$!sD-!#W~$!z:%D!z:1!tH+!#X2+!sN%E!zb3S!#^x'!t;&EO1Q7S!#X:@!zh@G!zh0G!vq+!tO%G!tO3TO2S7U!{#,GO1Q!s;%VO1S7WO2S7XO2S7YO1S7Z!{-;Y!xt/[!xt7Z!xt7\!xt-\!xt&\!u%+7!%bq27U!{-7!v:B1Q!u7%]O1S7^!{,;]!u7/_!u77^!u77!%e;,7!%e;%7!%e;+7_!u7BS7a!{,6aO1S7b!{,&b!w\&!{,+bQ7a!#Tn-!xG%F!xG3cQ!%r&+LQ1CQ7V!#5f7!yeBH!ye0H!t&%dO1S7e!yk+H!tJ3fO2S7g!#5s$hO2S7iO1S7j!yS;i!wB/k!wB7j!wB7l!wB-l!wB&l!wB,k!#^6;!y:8!tv$mO1S7n!y:;m!tv/o!tv7n!tv7p!tv-p!tv&p!tv,o!y%3q!y%6qO1S7r!y%&rQ!#le$!y%+rQ7qO!$}{17UQ7VO!$}{,!$}o1!v,8!$}p$S7s!wo7f0!uv/t!uv6!&:M&!uz1S7uO2S7v!u}-v!u}&v!u},!%^>1S7w!tq73J!wc:3!#<8/x!tk63!#<87!$f[,7!$f[%7!%f,+7x!td3!%ei57zO1S7!$fY%7!$fY27{Q7z!wc-Cf>!%#%9!#uQ6!#~c3!$~I5S7|!$~GP!#|I02Q5P!#_a2}!$E0_!$5l$!#zC+7~!#G~B!$9_D!#J~D!$:%D!${F[2l!$/#F!#_0+80O7S81!#KvY!&QWD2nQ2kO7O8S82!uI[!&P=;:O6O7S83!wXD\!tuC!#b\@zQ1{Q!$iD+84Q6SO7!#Wq2!$]`mB!#Wq?1C!#<;$!%W?$f4O2S8!$<T$f1O2S86Q4t!%G`+:f!&{]$S87O2S88!#X,'5!&Na$S89!$#$$f>Q5i!#Wu&S8:Q11Q6jf?O2S8;Q6j!#3P&!#VO%3Qf9f:O2S8<O2S8=Q1:Q8<!$_3V!#X9HE!#X?C!#X<0KO!v'$>!#5T'!s8'?!s2&!${68!#9Y+!si$f4f9f=fHfIfJ!#Ox4BS8!$#x5!vG2!${H$7g!#9m%HO1Q7f!w@%AO1S8BO2S8!xA$8B!${D,!$zn2!#;Q:5sO2S8D!#@>75r!#9a,8E!#9a55s!#;J38FO2S8G!#9d+8G!#9d$8!#Hq+8E!#@A7!tU/1Q!so%H!so-H!so&H!so<S8I!#:U48IO1S8J!#:U$8JQ!${M/Q8JQ8I!#E=%0Q5vQ5wQ2|!#?4&CQ!&HD$Q!#E$@f0O2S8K!#?371!vc/L!vc5!%y_0O1S8MO2S8NO2S8O!ut-O!ut&!%jg'Q8L!ve9K!ve0!so$!#Q<,8!#Q<%8P!so<S8!#Q'58QO1S8!#Q'%8RQ19fO!ve-RQ8!#Q'0!&;n'!#z8$!%$V%!{'$N!~_$Q15!s0$!ut/2!sW'3g01;b!sY,O!sY+O!sY3S!%8%%!we1!wT:!#{z-8T!wT0!w>%UO2S8V!vM-V!vM&V!vM,T!w>G!so$W!so-!&7%%8W!so<S8X!w>6XO1S8Y!w>&YQ19fP!w>-YQ8XO!#UC1!~=,8S!$-H58!%n~%8S!zL1O!sJ2!$-O2!wP%P!wP+P!wP3!$-j8!s]%Q!s]+Q!x/5Z!t_&!#SB/!x@2!%N]3!x?%5!x?/!#T?/S8\!#G8&!tP$S!tP+S!tP1S8]O2S8!#RV/S8_O1S8`O2S8aO2S8b!x8-b!x8&b!x8,[!#T_9!y$/!sn$c!sn-c!sn&c!sn<S8d!y$6dO1S8e!vR&e!uR&!y$+eQ8dO!$%-7!u~%R!u~+R!wP5f!#SM'8_!|d0!wB76!wB/g!v]1h!#5j$iO2S8!&8=,8!&8=%8!&8=,!vA-!sU$k!sU-k!sU&k!sU'S8l!v06lO1S8m!v0&mQ19fT!v0-mQ8lO!#PE18\Q8_!#PE7!%NG'!%N4-U!su&!%N%2!%MN'!%M;-!tJ'5IO2S8nQ5KfJ!%L}G!%LM9!%p=+Z!$wO$8oO3S8pO3S8q!#M;28r!%p0G4gO4!$vh/8s!$T44!sF-!$wG'6D!%p'38t!%LOe!%1t%i!$J}&}Q2bO3!$J-'S8u!#IxC!t3E!':++8v!#NjC!$kdC!%K{[22Q5YO7S8w!#MQY!%I<D4pQ4o!#MQ$x!ttZ5`!$wo$8y!#QICp!sH+!%Gh2!$x=|1:f0Q3Qf3!$L^$0!~@%S8z!%6m$3O2S8{Q4_Q7AQ5g!%GF$f;!$0\,S8|Q4xQ2!%7728O2S8}Q87!$Kfq!#s\8!#K#'WO1!#A6$WO1Q15!s,%!#Jy4f4fEfIfTfU!#Jp4?S8~!#Jp,W!s+$X!uU1!#Jp%8h!#;`+T!#8`'TO!#8`290!s731O1S9!s0$3Q1:Q92!#K==1Q!%Ff-V!#5n&u!#H;-!%ET7!%EJ,Z!s\'!%Dm;!u<%Y!u<+Y!u<3!#:9/94!#8v$94!s\&!#8v&94!#_X6!&CZ$!#;+$!#@,/94O2S95O2S96!#:P+96!#:P$96!#:P'97O2S98!#8NE!&0N=!$>P14gO4O4S99!#]W`L!#6x,b!s/'fQ6LO3S9:O3S9;!#6/&9<!~dD!$?'86MO6S9=!sdZ5^O6S9>!#7SCR!#6HZ^!#6HE6MO7O8S9?!#6HY!$?EE!%1P'S9@!#6u$9A!#;7_!s}%!$zs+9B!u_C!suG!y8$9;!y8&C!t'+D!sdA9C!$ip5!#8q~!#8q'2!#Si$3Qf!%T0$9E!#4t$F!#]}%6U!$6Z%:!$,&$9!$,@&!$6P$;!$,&$!#3t0f7Q3Q!$]\%9HO2S9I!s2%!#Vc%9J!$7b-!#9-}5f\O!%I3;!#Im'!sM'9f\O1f9fNfYf[!#934>!#905!%I1-97O!%I1:!#7#$[!#7#'[O!#7#=O!$^;S98!%IO595O1S9K!w8&K!#7r2KQ9!wJ$eQ!%IG$i2`3K5'!yD$`i2a3K4!s3%a!%IUC8neO4Q6?fKf0Q18!%II%!#8c,!%IN&91O!#[4+!%ISF!#Hz,!#GjD!#G#D!#FR~!#FR+!#F3D!#EHD!#E%O6@!#E%~!#E%-8zQ!#Da-!#DN-8}Q12!#j'%!#DF~Q!#CH:93!{O$!#BL'g01<>!u-$2g01<l!s1+=aO3Q18O4!|:'8!%=^B!$u>35NO3S9L!$N':!%/wEe!zHe!#O5F!$qG'9M!ygDh!#>`Y!#tUE1!#N&&9N!unD4!{`N!uyAd!x'$tQ2bO3!%`$/!|;`!$si:BQ1Cf1f2O3Q28!$L6+9O!#sB$4O2S9PQ2v!#N#%8Q2u!#N#'9QQ!%n:$9O2S9RQ6VQ!%7m$!'D]$f8!#;re!$Wq3!$B?4!#M[,DfIfPfT!#;L4<!}47!tz&Q92O!%9i6b2f!'ai$bQ8`Q6QQ8_!#[3T!#[&&2XQ8oO3S9S!$%749T!}:+!#IpD!#I#D!#J:E!%fl+9U!suC!#IZD!#I>D!#Y#=bO7S9V!t1D!#HrC!#G~D!#GQD!#FnE!%;6-!#~,4!#:`z9FQ1:f3!#Fi$WQ7A!$VQ%8Q1:f4!'HJ&9X!#}K%;!#}K-9YQ!#}K$<O2S9Z!#}K,!#Fv&8Q8!sB$[f:O2S9!z[$:Q9\!#;\~B!#X|8V!#Fm>VO1!sJ&f3fDfHfS!~I7?!~I5!%;}$c2C!wO%c!%;~&8f!#UQ/!%;}'8[Q8[!#h^5[O1S9]!#Er%]Q!#kh09]Q8[!wN%^!%;}%8[!#k>'!&tW$!s0$!#XX2!#iJ+f0Q8gO2!#X_78^!tF%8^!tF28^!t6$S9_!%67B!#W-1!#Vda9:!%tn09`!}7D!#3r~!#3r+!s=9!#UhD22!#Uh%!#4|Y9@!%Py$9a!#48d!#TcE!#Zb,b!wpB;!#TU|!#TL6Q9Ef0O2S9cQ!#4['2xQ!$Z6-2y!$Z6&!{G+9I!|g&I!#Smv!#?#6!#3b9?!#3b$!$ZJ@!#?''!%BI%!%6L'18Q9!#i'%!%@^i9L!$p1>!%=c[!'cFI!#Ee&!#[j$6!#r0,5SO3S9dO3S9e!%=7j9eQ1{Q5S!st&!srC!#KWD!#b^:TO6S9f!tz`5S!#Ks1g!t[D!#Ks}lQ5TO7S9h!#4nD!'j#-!unV!#c`%!wj'S9i!su+2rO8S9jO8O8S9k!#3kc!%@rQ!}<13Qf5!&&?$!'_C/2Q3Qf6!%U`$4O2S9l!$@}$Q6hQ6iQ1:f7f6O2S9mQ2x!#M#,n!#B:%!$qc&:Q18O3S9o!#4X&Q6k!#4x$f;O2S9p!#BT$Q1:!$@a$O!$@N|F!#5?89fXO1Q15!s,%!#5C+!%@j;EfJfQ!#t/6A!#B16!wV$!%@p38[O!&+8=U!#b&'UO!$3+3O!#avR_!#av5!#r>'S!$ZX/S!#qm&Q8]O2Q8^O2O1S9q!#9i%q!#CR2q!#CR%eQ!#tq$f7O6Q9^!%BF&c!$kd&!%BA7!v@$!%B;'9f7O1f0!%Rw%=Q!$U|$f2O6!u/$BQ10Q!$UD'!$Vy-1Q7uO2S9!%A],9!%A]%9!%A]+!$V839s!#F849sO1S9t!ud&tQ!$<\$!ud+tQ9s!wF%ei2d2f!}R%d!ua$!&/T81!#d}36?f?f0Q7d!#dw%7e!#dr-8AO1Q7e!#dm:!~16!$U+,!$T>D!$Si~!$Sip!$RuD!$R2D!$QSf84!#U~A6Q!&010!#Db0O!$QP~!$QP385Q!$Q7'88Q89Q8:Q!$PN'8=Q12!$P5~!$P5<Q!$Ni:8C!tb$B!&0TL!#[K,!$6m-6C!%=x2cO4!%5'd!{SE!&-1{6L!$[t/!&-1}4pQ2kO7S9u!#AJD!&,m,!|bF!#|AJ!+5p%!&ER$!#|L%v!#fMf!#{rL!%Zd%0O3S9wQ4_!&/0'4vO2!%?3%:!%?3-6HQ2tQ!#[f'2J!+&V$f9O!#{B~Q1FQ8>!%yE0KO!#@F7f8f=fH!$Y16!&{'5!u?&7d!&-tS!'3]+X!%?c+!'3R/!#NL5!}q/2\!}qV!yqA!%dG$=O2S9x!&-,O!~NF2!~pf!s_\!#Oz?x!&-OU!%eq$9x!|{-!#3n{22!$h^%!v`DN!#3kj!#3_$9v!#TE&LQ2f!zV%{!uk1!#3jk!#:P5wQ4_Q9W!%6K%1:f8!&Qh$!'/=%9!&-412uQ!$0U-6V!$0U'2Q2J!#3r%8f9O2f:O2Q3Qf:!#3{$!'0N+!#4,p!#MA+!#3|JDfH!&-O5!#4+@2JQ7dQ8B!#sj5!sK$YQ7WQ6QQ7V!#sdM8p!#40:!#sHE!#f#~!#f#M!#rT~!#rTO!#dmD!#rT~!#rT=!#dn,9XQ9YQ!#qu19[!#qa%[!#qa~!#qa9JO1O2S9y!#e$:JO1!sM&f3f8f<fGfH!#qd@!&-c/e2C!#Va$e!&-d,FO1Q7c!#qa-7UQ7U!#RO47UO1S9z!#RO%zQ!%2c09zQ7UO2O2S9{!#qa%7U!s|&1Q5l!t<&!'~l,!sR$|Q2!+#+'7UO2S9}!}i/Q6[Q!&%d0!uy$!&%d3JO1!%L2$!&%d8S9!'/l'2Q7d!%wQ/7dQ!%-z+!#h/=!#h2G!&%&'6^!x9$:0Q8qO!&$t9_!#hg24d!&&02!&HQ5!&#P~!#hh%qQ5SO3!&#[$:1Q!&#[X:1Q!&#Kr9d!#i:k!#hvD!#hIg!#h#;!+V+~Q2nQ5T!#AsF!#XD,!#h0$!#7'e!#h/6B!&}0@!&&++Q2Jf2f3!%%d%:2!}`0:2!&&3/Q9l!#h1'9mQ9nQ11f<Q12f:!#uD$Q7BQ11f?!#At%;!#h+$:3!#NU'11Q7Cf@!#5$$18f<O2!s:%Q1:f:f;!#8M+S:4!#8VU!#8\B!#h95!#8h5!%%a+LO!$]N%L!s6+!#hSG9f>fE!&mj$!#8z2C!#8z6!wv$!#hU37UO!&&G:!%9S%!#h:7S:5!#h=<}eO4Q9{!#g&&e!#g&L3VQ7EO1Q6QQ7E!#Q<P!#xW+!$8X&4eQ5L!#Q<L6Cf2Q6D!%:A0!#Q<_!'[P%q!#56J!#eP~!#eP'!#NY<80!#4lf!#\2F!tR;m!#U+Aq!#E61!vND!#P3+!&MC-!#Ece!#\-<2O3Q!%7k-8!&d8$!#4j$!$Xy$;Q2x!#4]-2yQ87!$'k2H!#F0%H!$9k&:6!#4Uo!#OA+!#4@3!&MR%!%6_B!&M_$4f8fC!%u,6!#OL5O!#r&/!%1~+!&/{&C!#t9/C!#qq&S:!&%m'5Q:7O!#ug0!sG$8O1S:9Q19Q!s1%:O2S:;!%NJ9!$|z0:8!t'&::Q:9!sw'<O!%-i-:=O1!%Pd6:=!tY/S:!'~6'9Q:!+Re$!s-$!s{%O2S:?!#tQ+:!+Qr$!s-$!#tQ%:=!#tQ/1Q:8!%/Q7!uPE1Q!u83@!u81!$kg&:@!u81A!u8-!'T[$!s-$!u8,B!u8-!+PE$!s-$!u8'@!u8BS:C!#KK4:CO1S:D!#=I$:DQ!&R@0:DQ:C!#:$$e!y^$]i2f2C!+Gu$f!#Lc'!'Vn%!$?M,!&,511!&lT7O2S:Ef0Q4VQ!%|a9!~B-!$=o1!'3_g!$/>+:!#jyC!#aWD!$/`[!s_E!tm-!'_[$!sWC!$T|q4n!#7_$S:G!#7jY!#7d::!$iS$Q9OQ7AQ2vQ1:!&]U$!#7|%5f6!#`119QQ!$T6&!#ld$!#6|4S:H!#7?Q!$T1P4f;fF!#_K<!&fz5!s+$!%x2BQ!#B?;[!%Uk6!{rk1q!$Yy/!{oe!$]hO!yht2!%O5$Q9OQ!$Zt$!x{~!%uQ&A!#<t6!xu8!%uMG:EQ!'g\$!vV$!%n{0!s<31!&b{+!#=N%!#=n$!&c60!'gW&D!s;%!%nx1!%nu&!%nf4!+]e%!'gWF!%nT&!#@7/!%Lh'S:I!%n@0!sC'S:JO1S:KO2S:LO2S:!+7B,:!+7B%:!+7B+:I!%?UD!sn%N!sn-N!sn&N!sn<S:O!#;c5OO1S:P!#;c%PQ!#`00:PQ:O!#;c$!%?U%!&i_-O!$Rt&:J!zU$!%?48!%kE,!vV0!%kL$:QO1S:RO2S:Sf0O2S:TO2S:U!uP-U!uP&U!uP+!v#/!sU$!%II,:!%II%:!%II'S:W!un6WO1S:!&jZ%:XQ!%hZ0:XQ:W!un%!{6$MQ3UQ:IQ:JO!%?;K!%dl&!%?;G!tJ'5IO2S:YQ5K!%e7;!~f-C!#aV<Z!#QT%!$c'2:Z!#QU1!%>X9c!%?#0O4S:[!#7%B!'cBa!'=e%!$Eg':\!#7+C!$Ipf!'\m+:!'@dD!$v~e!#QU95[!$Vu$:^!sgD!tj:!#q~+9hO8S:!'`AZ5`!vUBU!#S/1S:!#tyD!$J{+!%?&4O!%,;~:f0f3O2S:aQ12!%>x%:b!#{p%!$JZ$:c!$:0%11Q4uf;O2S:d!%d#'!$J9+S:eQ!$J++!#S@'fQ!$JD$!#RE+f:O2S:gQ1:f:!$:mb!#=Z<!#r}8!%,S'!%cM/O2Q!%cc,!#a66!%cY-D!%c[:AS:h!#>14!us1!%?i%:S!#;P%!&ep+!vM%iO1S:jO2S:kQ1:Q:j!%?HK!%`g&!%?HP!$GH&!']7?M!ts%M!#8~$l!#8e%l!sA&!#8e'l!#RA13PfM!#:z6!#=c,lO2S:mO2S:n!#:C,n!#:C%n!#:C+oO2S:p!%?-[!%?%/!&sw,!'Gk$!%uq1:q!$~bC!'/[D!'s/\;!,L4&4O1O!#S+%r!'8?0:sO6S:t!#H4M!u?;!%>zZ!#pBD4pQ:s!$h8]2m!+<k1!#:bU!$@5$:r!vV+!%3N+6!#6a~!#6a,69Q!&L^$6U!%#E%:!$tg,Q!%#B$;O2!$ta1!#R8$S:v!|{&v!%<E~!%<E/PO!%<E1!#5f8!sM$9fPO1f9fBfMfO!%<ET:oO!$Y>=!+XM$!%k0&O2!$Y/P:p!$Y/5:mO1S:w!vr&w!#4o2wQ:oO!%<#,!xF$!'^HJ:Y!%;q%?f0Q:Q!$Ux%:RO!$Ux,:iO1Q:R!%;gG!#Eb,!#E3f!#D^f!#D1~!#D1+!#CjD!#CCD!#BRO!%<S4!~o~Q:aQ!#B@$!#B7':dQ:eQ!#A`':gQ12!#AQ~!#AQ5Q!#@H::k!|9$j!$U:<!uS-!#eyS!&VTD!#eLf!#d:q!'Z0_!#]K92M!#d/&u!$Qo$5e!#8q-6Vf8O2Q6:Q!'YO_!#]n=!$DA1!&'B$!#7x4!&if5!#6\%:Q!$Q3E!%&{p!#Rq$!%U='!yae!%&V~2!%A^%!tRDa!zIO!'St~12!,|{%9O!%@j-!zX-9R!zQ$!'SAr!#eG9!za38!za9!'S?<:QQ:jO!$Kh;:KQ6QQ:J!$l'H!$Y>1eQ8o!#kg<!#Jpf!#Ief!$KTD!z}:63!'Rj1!|,P!$}pG!#JKH!$}mD!#IZ-!$,OpB!$l7E!#Ie'!'jg$:f3!#<$%!#XR15!$bK$!$,l%<Q!&o6,2zQ7CQ!$,Ix!s+$!&=U6!$L9%!#In,9y!#Iq:!$Lc/<fGfHfI!}>5!'>07!#Gz%Z!$L]1!$-w'!$La':IQ:!&:/5:IO1S:x!#I7%xQ!#kW1xQ:I!#Y>$y!$La%:I!s|%!$LF/:IO2S:zQ!$KK-:Q!$@i0QQ!$KKG!~s1!~y7!$Jt-9SO!'M9::0!#hk+!,~8,S:{!sP&!s/+!t$88o!$Kk7!$Ko~!$Ko/5S!$Kd%|!$KdZ|!$KdP!'K\bi!%6BO!$Kd~!$Kd,!s_[!$-<-!#lBA!+nb-O!$+w-!%490!%4;~!%4;+!%3o$!+}N$:}!}71}!$Jz'6g!s%$!$Js&5i!%3x'Q6l!$Jj&!$e`3!$K2$>Q!$J}3?O2Q!$J\~!$J\-!#6b+!$JBS:!$JB$!$,<<B!#6_6!w:$!$JH3:IO1Q!$Im=:zeO4Q:y!'M9/!%1qI!'M-9C!#fx6!$>U,~O1S;0Q19Q!s1%1O2S;!$==2:!,Br&;1Q;!&v2&;3O2S;!,A{,;!,A{%;!,A{+:!,Aj8!t//1Q!so%!'Dk,;!'Dk%;5!so<S;6!#:44;6O1S;7!#:4$;7Q!$;J0;7Q;6O!%3@&g4Hwn!#Ss$!,y}$f!w2L!sU$^f0O1i2h1ri2i1ei2j1nn1!sc$12h!sc%12i1112j!s]'212h!z$&2O1p,4EXwsO!'Eu&!s9+n!$Ch/!-A,%:O!-A,+:O2S;8!uv68O1S;!'X'$Q;9Q!,l^%!uv'!sG$!uv'k2KL!t`$ki2l3CP!#aN$li2m3Hwh!uY$mi2n3Hwn!s3$n!#__Bi2o3Hnz!s3$oi2p4Hle!sa%pi2q3Hop!s3$q!s+$Co").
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
    ltac2:(KReplay.run1z (kr_t_RefInflateEqF ()) [] "#$=rp%1p%2p%3p'2g01>FS10g01>eQ10g009AS11Q11g0000S12p,3okDf1O1g008gS13Q11f3g01?FS14p,2s1g01@YS15!s3$O1f2O3O3S16g001@S17g001[S18g005[S19g0069S1:f2O1O2g007IS1;Q!s7%g007eg0027S1<g008BS1=g002US1>O1O1Q1<Q1=!s%1!s?$O1O1S1?O1S1@O1O2S1AO2O2S1BQ13g01B0S1Cg01CBS1Df6p,2x2p,2s2f5f3O5Q!s;'1!u>$!s;%O3pB1000!s+/i201fpB1120i211i!s1$1i224here!s4$2S1Ei231kpB0123Q!vq$Q!vl/Q16Q1Bg00PHS1FQ1CQ1Dg00B1!tP42i244Hlen!sr$4i252Eh!s2$5i262Hi!s2$6!s+$0!s+$1!s+$2Q10Q1E!tJ?[mS1GQ!v3$DSS1Hf5O!xj%1EhS1If4f0O2S1JQ12g01G8S1Kf7!sI&0PbS1L!sc%HKS1Mg00kkS1Ng01HiS1Of0!wp$!wV$PO2Q19O2O1S1Qg01IGS1Rf1g01J[S1Sf8!wv%TQ12Q1Of1Q!xi$JTS1UQ!s%&!xQ-VO2S1W!uL$L!ti$0lHS1Xg00hhS1Yf1O1!u/%Zg01KoS1[!xZ$f1O2!t/$L!s+$XQ1Yf0O1f!tI$\Q!sL'!s`$]f0n010!s#$20!xi$2120f1!s<1!so$Rf0g00oiS1^g00Z1S1_g00ccS1`f0O1Q1OQ!s@$gWS1af0O!|Z$1M?S1bf1O1O2O!{n$S1c!su$If0f!zu$d!s5$^g00n9S1eg012IS1ff0!sf$NOS1g!u$$!si$1!v,'CQ1Xf0Q1`!t&%S1hQ1^Q1e!s8&f0!wL%i!sV+g01O_S1jQ!v`$4IS1k!s}&f0O2Q1MQ!xB$P=S1l!s?&!x:+mO2g01QNS1ng00`bS1of!v`&pg01R`S1qg01SoS1r!yo%TQO2S1sO3S1tg01V@S1ug01WRS1v!t+$g00SFS1w!s3$Q1p!v=%!w=1i272op!wY$7Q!sf$XoS1x!xT+!sV3!sP%!x1%!s+47S1y!s5%!v^'NQ!z|+=Q1@!z3%z!{%&S1{Q1Df:!#3E+Q!#5]$2Q!#5X$!v>$_Q!{<%!xk$a!}'%b!xj$2S1|O2S1}O3f1O5Q1nf1Q1qQ!v?'ZGO2S1~O3S2!zA2!s4-1!uJ67S21!u5$3Q1Cf0!#3V$ARS22f8O!#3]-6f4!#5/$0!uj$G!s[$!~Z'Q!~L$Q!~G+!v2'QQ!}T&!}-,Q1Z!|C&1!|i2!|['!yX$!|XN!{g%!{^&!zr$!{T$Q!{O%1!{O4hQ!{--Q!{%$Q!z|%1!z|/Q!zw%1!zw,23O2Q1tQ1uQ!z5%1Q!z0%1!z0:!z&+Q!y}%1!y}U!yz1!y[,!w\%!y[&1Q!#<5'Q!y9+!xwU4!xw+Q1Hf6!vS&If5!v3%!xN$8!xN3Rf1Q1Sf9O!x;'y!u%6;!{^F9O1Q1|O2!u5Zf0!z[-g01[nS25!v6-25!uQ'!tf%!xQ%OQ1K!u`%!#9c,26!#5j'!yh+Q1IQ1R!#8T-!s5$If4!vJ&O2S27Q1S!s2'!}}'!t,&VO2S29O2S2:!sk1!#96$Q28O2S2;O1Q29O2!s=,;O2Q2;!{\228!v+1S2<!tw$_Q1`Q2<!tH&^Q1a!s4$O1Q1bQ29O1S2=!#9/&!t6$S2>O1S2?Q!#8c/S2@!so$!sB$AO2!|86!w}$!v9$2AQ2@!s\%BO2Q1mO2Q1nQ1oQ2>Q2BO2S2CQ1qQ1sO3!|H,2!|H&2Q2C!|H4101!|B,2Q2>!t,%D!sI3!#6v+!w,+!#6n'2EQ1Df8!z65f0!z-&6!vE&aQ27!v@%!sk%!#<J$S2FO3Q27O5Q1nQ27!u9$~O3S2G!zV>!tc'!yXD!xt81!xt&H!xt&S2I!s@,HO2Q2H!xwDJ!xw-J!xw0J!xw$!xo4KO!#6$1S2L!sd$KO1S2M!xl81!xl,MQ2L!s\%NO2Q!#5x$!xl%KQ2NO2S2O!xl5!#66+2O!xlA1Q2K!sF7!w+%!xR,!#5e;!x5,!x#AS2PO3i281cpB0128Q1GQ1!v8-!s3$!#3F,!xP52?!#A\%2QQ!|DHQ!sT%R!|D5RO2S2S!|D@S!vV8!|2:!{s<!vGHS2T!t53!vJ$91z!vJ$9!vJ'k!vJN!z23U!vR$S2V!vU/f0!vM-U!sO%W!vM5WO2S2X!vM'S2Y!vP8X!vP%S2Z!vSC!uf8!ua1l!uaC!u?1!v:-!u7%MQ1Nf0!#9g%O2Q2YQ!tfe!#9,&1!#:9%3!#C#%O2Q1S!s/%S2[O2S2\!sS$!wi@!#4_?f0!#:G'!#Lb3!#4C0!yV$]!#4C,]!#4C/]!#4C8^!#4C4!sd%^O1S2`!#4CB`Q2_!s\%a!#4C1^Q2aO2S2b!|k@b!#:1C^!}37!we<0!we22\O2!wH]2If0!#8YA!w<$c!w<-c!w<0c!w<9d!w<5e!sd$dO1S2f!w<CfQ2e!s\%g!w<2dQ2gO2S2h!w<@h!w<Dd!w<S!#Ck,5O!#Ck/!uA$FQ1Lf0O2S2i!wR$LQ26f0O!s0$!s6%!sh/8!sh1!sO%!x0,f1!x/B!#Dd-7Q1H!#GZ$S2j!#Gf'S2k!wn&K!#G5$VO2S2lO!#V|/!y\,kO2S2mO1Q!sI%!s='mO2Q2m!y53k!vE00S2n!y5-n!y50n!#Da'lO!#Vg'!t3$S2o!y:5p!si$oO1S2qO2S2r!y=AqQ2p!s_%s!y=&S2t!y@'oQ2sO2S2u!#7t+v!yC8u!yCDoO!#>v:!x@+!w&$!#Da+w!#Kq@!u:$!#Kq+!#Di$jO!#Di&9!#Di+xO3Q2j!#Di%j!#Di+y!w[1!tk7!y\+!ve+2tQ!uz/!#Ar,u!#ArC!uz=!uc-!#Ar<!u>+!u0AO3i2:3B16pB112:f1!|K67!|K1S2zg00QBS2{O3g01]C!|9<6Q1H!#`y$Q!#a&'2|!|6+8!|6+}O2S2~!|99|O2S30O1Q!sL$31!s@+30O2S32Q3!#:d3|!|?233!|?,33!|?/33!|?+}!xq&34!|B%!t<$5!#>t&:Q2|O1S36!s4$7Q18Q19!#Sc$;f0Q!#hH$!#=g$S37f3!sJ+Q36!sK$Q36!sL&eQ1!#8^'!uj'31Q!u@$i2;2c2n0112;!uF-i2<2c1!s=$<!uL'O1g01^dQ2~Q3!vE$3O6!tD,1:Q35O1S38!tL&8!tL'g01`EQ34O!u>,!v6$!sT$9!sT&9!sT'!#77%:!#6c&zg01a_S3:O3!#6]1!}C'!sM$!#7;'w!#7;1!sY';!sY/!#766Df>!~,F!#S7&aQ1If:Q1Hf<!y|$3;!~;+<!~;+3<O3Q3;!~;%3;!~;+3=!yW2!tS3!|u<!sx,!sj3O3i2=3B64!|g$=!|g,!uw':!#4o/3>Q2{!vG&7!}:+f0O1Q!w1%3Q1Lf1!sK$!#nS$S3?!s<&0!sa&!s['1!s[&S3@!sQ%Q3@!sQ&2!sg-g01b?!#j-$n20!u3'1!u4$000i2>1b!xj$>Q1LQ3?!u?$>f0!u9,<!~w/S3Af4O!#AO$LQ3A!tc&1!|>'!ut&f!#`5$!u$+1f2f1!uJ,B!s;&!#=9+!s[$!#l9$2{O3S3C!uK'!#^/$1f3f2!uJ/a!t1%!uL;?1m!uL$?i2@1!#pq$@S3D!tx&3B!u]$!uc%@S3Ef0!uc&>!uc&S3FQ19f1!u6'Q!s6$O3Q3DQ!sU-@!xM&S3GQ19f5!sU,G!sU%!#3^%!yi3f@O3S3HQ11!#qu$!{N&0!{N/@Q1H!#h%$!{K+0!{K'O!#rj%p,3HD2f@!sY&?Q1HQ3H!sZ%f>g01;bS3IQ11fA!#Lw&!#7=&0!xE-!#Kj%f2Q3Hf=O6Q!sZ?z!sZ10!sZ&O5fAf=O6!uG0A!uG/?Q1HfA!uG0A!uG,!vI;!sp&B!v94B!~a%J!ss+B!~a,KO3S3L!#Ob,DfE!#3n+f0Q1IfAQ1HfC!sk%M!#xv$E!~e@!tW%C!tW+3M!tI+C!u>+3Q3M!#kM'9fCQ3LQ3KQ3Jf0Q1F!y1$LO2g01cA!u=-!|J'1g00fHS3NQ!uN$3Nf@O!zB$!sE&Q1f!s@%1f!s@4:!s@&:!s@4`!s@&`!s@2g003:S3O!t;&O!sE/g00V8S3Pg00WLS3Q!sJ&Q!sJ'3g01dcS3Rg01elS3S!sG&S!sG%!v&$!s$&!tX,3N!vS%3N!xh$!uN2!vm$f!s@4:!s@&:!s@4`!s@&`!s@33O!t6&O!s@03PQ3Q!s@&Q!s@'3Q3RQ3S!s=&!zq$!u5/!#<Z/1IfBQ1HfD!{'%S3T!#<7%T!#<7%f0!u`,1IfCQ1HfE!{X&3N!y=$!uk11IfDQ1HfF!zF%U!uy%D!uy5!s@$:!s@4`!s@&`!s@33O!s@%3O!s@0!uy&!s@$Q!s@'!uy+!s=$S!s=%!x-7!u#%EQ1HfG!u#%V!u#%E!u#5!s@$:!s@4`!s@&`!s@33O!s@%3O!s@0!u#&!s@$Q!s@'!u#+!s=$S!s=%!wx;FQ1Hf!#5j%S3W!wx&W!wx3!uR%GQ1HfI!#4R&f!u]$!uO11IfHQ1HfJ!uw%X!u]%H!u]5!s@$`!s@33O!s@%3O!s@0!u]&!s@$Q!s@'!u]+!s=$S!s=%!w\6!tc$IQ1HfK!tc%Y!tc%I!tc5!s@$`!s@33O!s@%3O!s@0!tc&!s@$Q!s@'!tc+!s=$S!s=%!w@9JQ1HfL!w@'Z!w@&Z!w@4!sS$KQ1HfM!w@':!uA$!u311IfLQ1HfN!u[%[!uA%L!uA5[!uA%L!uA5!s@$Q!s@'!uA+!s=$S!s=%!uA'!#J/%f!~u$7fJ!tu&MQ1HfO!tu%f1O6i2A3_H!#<}$Ai2B1L!s1$B!#@,$!#@'/!s/&i2C1H!sK$Ci2D3_H!$1T$D!sX+1!sX3!sS'E2_!s_%E!sR?212CO6!#Gr53KO3p,3HD0Q3Kf0O2O6i2F3Hi'!s[$F!s+$=!sg%!s+$:!s27012=!w2$LQ3>!#F5%!$4W$nQ1If9Q1Hf;!#:r$!#HG$!#MG%=n0112>01!#LF$f0O1!t?->!#KF$!sJ01!sJ+!tK%>!#vs+\O2g01g;S3\Q2\O1O6!sB,[O2Q3\Q2[!s=%!$-[&p,6EXsaneO6!#l[+p,4EXwhO6!#v^+p,5EXbegO6!#{G+p,2EDO6!um$CQ21Q24O3eQ1DQ22f7O!$7C3g01hXS3]f7!s@3O6!s\1!$9`/!sW'!s;/O!$7h$4!s+$5!s+$!$7z5i2G2I!y2%G!s+$3f0O!sZ%3o").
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
    ltac2:(KReplay.run1z (kr_t_RefInflateEqF ()) [] "#%6/p%1p%2p%3p%4p%5p'2p'3g0000p,2HQg01j0p,2s1p,2s2O2g01;bS10g009AS11g01k@S12!sJ$O1Q11g001@S13Q13g008gS14Q11Q!sI%2O1f0O3Q13Q!s=$g01lSS15!sB&Q!s0%1O1O3S16!sM/mfS17!sM+7!sM-8!sM/o9S19!sM+9!sM-:!sM-20PS1;!sM+;!sM-<!sM/1dS1=!sM+=!sM->!sM/37S1?!sM+?!sM-@!sM/4KS1A!sM+A!sM-B!sM/5^S1C!sM+C!sM-D!sM/72S1E!sM+E!sM-F!sM/8FS1G!sM+G!sM-H!sM/9ZS1I!sM+I!sM-J!sM%g02:nS1Kg02;PS1LO1g02<XS1M!s\+M!s\-N!t'/>1S1O!sM+O!sM-P!sM/?DS1Q!sM+Q!sM-R!tR'1[nS1Sg02@WS1T!sR+T!sR-U!sy'Sg01@YS1V!sM+V!sM-W!tH/AmS1X!sM+X!sM-Y!sM/C@S1Z!sM+Z!sM-[!sM/DSS1\!sM+\!sM-]!sM'Lg02EfS1^!sM+^!sM-_!st/G=S1`!s1%HJS1a!sX&O2Q!s=$Q!s8%1O1O2S1bO3S1c!se+Q!s`'I_S1d!s`4d!s`-eO3S1f!s`5K2S1g!s`4g!s`-hO3S1i!s]2LES1j!s]4j!s]-kO3S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23O2S24O2!u\-!~Y'g005[S25O3S26!wB+MYS2!#3{'2!#3{,28pB1000S29!zY'0PbS2:g02NmS2;f0!sz$QBS2<O!x;,PES2!#3W'2!#3W,2>!sw%!ti&!so$QZS2?f0O1Q!sj0S2S2@!sj+@!sj-A!sj5TGS2B!sj5U^S2!#3j'2!#3j,2D!sj5W2S2E!sj5XKS2F!sj+F!sj-G!sj5YaS2H!sj+S2I!sm+[8S2J!sm+J!sm-K!sm011f0g02\OS2LO3S2M!sh+]bS2N!sh+N!sh-O!tW5_6S2P!uC-!uF,`LS2!#4,'2!#4,+!sJ/a_S2R!sJ+R!sJ-!sG&c3S2S!sG+S!sG+O!z?$T!t^-1!#;g$1[S2UQ25f!zj$Vg007IS2Wf0!#7S,!sb$X!t2+dFS2Y!~Y,2O1f1O3Q!s:/1!s:%O3!t?%i201ipB1120S2ZQ13Q2M!tP%Q2VQ!t<$!tz,!t<$[!t<%!s{'!#3B&!s6%g02eSf!w$$\!tG,!#3T&Q2\!tH/11k!tH$1S2]!x?7ffS2^O3S2_!t$%h:!te-g0027S2`g00JTS2aQ2ag008BS2bQ2bg002US2cO1O1S2dO1S2eO!u9&Q2[O2!u;9!vL/d!vL6!vG'f!t},2_g02hTS2g!#4s+Q!#57'g02ig!#9|+!{s-5S2h!sl&2I!so$!sg;k=!sg;i!s[=lS!#:s+!|J-5S2jO2S2k!tI%O2!s$;i221zpB0122!#Cu%2miS2lp,1EO!#B]$!#6$'!#CF&Q2lO3S2mQ24O2S2n!uL$9!|q+Q2;Q2l!|m'!#5,&S2o!sH-?!sH/!#4c%S2p!sH-B!sH/!#4A%S2q!sH-E!sH/!#3w%S2r!sH-H!sH,S2sQ!#3U&S2t!uL,2lQ!#3T$uQ!#33&S2v!sk-P!t5/!}u&S2w!uk$!|W%uQ!{>'S2x!t$1!{=$yQ!y_'S2z!sX$yQ!y''S2{Q2sQ!wo'S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:f0Q3!|P%nQ39!#Ak$B0S3;g02o8S3<g030LS3!#9|$p,1cp,1rO3S3>!s8$f4O3Q3<Q!sG%1!sG/!#FW$f4O3O3f0Q!xi&mQ24!t8%Q3;!s`$!so&8!so&!s]&8!|o,f0!s]&13Q16Q23!sf8<!sf1<!sf0!s]%13Q18Q22!sf8@!sf1@!sf1!s]$13Q1:Q21!sf8D!sf1D!sf1!s]$13Q1<Q20!sf8H!sf1H!sf1!s]$13Q1>Q1~!sf8L!sf1L!sf1!s]$13Q1@Q1}!sf8P!sf1P!sf1!s]$13Q1BQ1|!sf8T!sf1T!sf1!s]$13Q1DQ1{!sf8X!sf1X!sf1!s]$13Q1FQ1z!sf8\!sf1\!sf1!s]$13Q1HQ1y!sf8`!sf1`!sf1!s]$13Q1JQ1x!sf8d!sf1d!sf1!s]$13Q1NQ1w!sf8h!sf1h!sf1!s]$13Q1PQ1v!sf8l!sf1l!sf1!s]$13Q1RQ1u!sf8p!sf1p!sf1!s]$13Q1UQ1t!sf8t!sf1t!sf1!s]$13Q1WQ1s!sf8x!sf1x!sf1!s]$13Q1YQ1r!sf8|!sf1|!sf1!s]$13Q1[Q1q!sf7p+01A!si0!s8&!sl/!sc$13Q1]Q1p!sl;E!sl4E!sl1!sc$13Q1_Q1o!sl;I!sl4I!sl1!sc$13Q1cQ1n!sl;M!sl4M!sl1!sc$13Q1fQ1m!sl;Q!sl4Q!sl1!sc$13Q1iQ1l!sl;U!sl4U!sl1!sc+3Q29Q38!sl8Y!sl4YO!#9W%!sZ%3Q2oQ37!sc8]!sc4]!sc'!sZ%3Q2pQ36!sc8a!sc4a!sc'!sZ%3Q2qQ35!sc8e!sc4e!sc'!sZ%3Q2rQ34!sc8i!sc4i!sc'!sZ%3Q2tQ33!sc8m!sc4m!sc'!sZ%3Q2vQ32!sc721!sc321!sc'!sZ%3Q2wQ31!sc85!sc45!sc'!sZ%3Q2ZQ30!sc89!sc49!sc'!sZ%3Q2xQ2~!sc8=!sc4=!sc'!sZ%3Q2zQ2}!sc8!~d42A!sc'!sZ%3Q2{Q2|!sc8!~[42E!sc'{Q2|fMg00PHS3@Q2:Q2<O2S3AO1Q2GfJQ!s0%KQ!#D@%`Q2b!s%'a!s/1a!s%1cO1!s$3S3B!s3/C!su$!sc+bQ!sE%S3D!sH'EO3S3FQ10Q11Q3CQ11Q11p-0f0g00<CS3Gg031]S3H!s;$Q3Gg00=HS3IQ3Gi231pn01123000310000!s'$00S3JQ3G!sB$200030010123!s'$i241epB0124g01:7S3KQ3Ef0O6!t,$32BQ3Gf0O2S3Li252H0pB2125i261H!s^$6g00RmS3MQ3FO1S3NeS3OQ3NQ!s+%!vh%!ut&!uq$!ug,PO3S3Q!ug7Q3GQ!u],Q!u7,!uS&!u5'00!uP<!uK%Q3KQ3P!uF&Q3L!u4%!u/%Q3MQ3QO1S3ReS3SQ3RQ!s+$f6!xv&k!z#$iQ2j!z#8P!z#4P!z#'iQ2jp,2HCg032!#U6&Q1!#K1$KQ1L!#eT-g00LcS3T!s=$O3S3U!vT&!#gJ'Q25O3S3V!#7O$S3WQ13!u4$U!s|,1Q1bg0344!w0$cO!#hX-2S3XO!sX$!sP&C!t#1YO1O2!t''Z!t''VO1S3[!tZ43X!#9$&S3\!v@$UQ25!#XK-S3]!s>-I!s>-^!t&$V!u&-G!tX/!s;'I!s;/!th,_!sd$[!t&$W!sL-!#jj+2Q2U!sz-!s?-!sl,`!sl&2W!sP9!tS4!#kJ,!sj%!sp'a!sp$Y!s+$U!v|-7!u50!vy-b!uo-e!#3e0!#3n1!#Xp$3!#3]23S3d!sj-h!sj7e!sX3e!sX-k!sX-!#5$33!#4t5O3S3!#h3-!#jb&!y|'O3S3g!x\,!#dP+2Q2W!s5,g007!uh+!uS&!u42d!s<%iO1S3jO1S3kO2S3lO2O2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3y!}t8!#AB32U!}t&3WQ3y!xC$ZQ3x!sc8!#A932!#A9&!sZ&3Q3\Q3w!sc8!#A932!#A9&!sZ&3Q3]Q3v!sc8!#A932!#A9&!sZ&3Q3^Q3u!sc8!#A932!#A9&!sZ&3Q3_Q3t!sc8!#A932!#A9&!sZ&3Q3`Q3s!sc8!#A932!#A9&!sZ&3Q3aQ3r!sc73!#A933!#A9&!sZ&3Q3bQ3q!sc8!#A933!#A9&!sZ&3Q3dQ3p!sc8!#A933!#A9&!sZ&3Q3eQ3o!sc8!#A933!#A9&!sZ&3Q3fQ3n!sc8!#A933!#A9&!sZ&3Q3gQ3m!sc8!#A933!#A9&!sZ$g035!sA&,2s2ffO3g036TS3z!#<o$!#4^$!s213Q11f1f0O1!~i%g01?FS3{!si$!#d8+f!ws$!s<$1!s<1O3S3|!#6?'12!sz+g01HiS3}f0g01M?S3~!#d},1S40O2S41O1i271h!sa$7!#>i$f2f1O1!t<62O3S42Q11!#7;'g01G8S43!#m^$5O3O1S44!#5'%3}Q43f!#5'%3iO1S45O2!#;b$46!sK02!#5P%bQ3j!tl%7!sP+8f7g00Z1S49g01J[S4:f3O1Q3}f5Q3~Q43f3O1!#kv%4;O1!#9D-!s+'2124!vC-7!vI%!sY%<i283okLpB0128S4=O2Q!wy24=!y#8J!y#4J!y#&!sc0!$&%$1f2!vE$!wt82Q41!u0$!wL,!vY%!w6%44Q46Q48f8Q!uXS!u/8N!u/4N!u/+f4!tu=5!tu56!tu7;!tuV!t/$6!t/57!t/7<!t/R!u|8R!u|4R!u|,8!tX5:!tX7?!tXRg036n!#3+,rO3Q!#3#NQ!~z+V!~z8V!~z14>!x56!|K$0Q3~!#p:,1S4?O2S4@!uk2!~k2V!~k0A!sK$!~#-0O1Q!~D-B!~i4!~7-Cf6Q49Q4:!~]$3}f4!~,&2!~,,D!vy3!~#?Ei293okD!~#$9S4F!~#6F!xx8W!xx4W!~#7E!~#0!vy82Q!v`4!uo&!vJ$4BQ4Cf7Q!uOM!t~8[!t~4[!}v3!tl85!tl56!tl4:!tlP!}m'@!}m9!s~-;!s~L!uj8_!uj4_!}d0@!}d9!tO->!tOLg038D!#P702g015ES4GQ3VQ3[O2Q!s1'Q!#NS+!#MH-W!#OC-!#H>$4Hf0Q3Vg038dS4IQ1_!#<5&39KS4JQ!$4v'O1S4KQ!s8+!}W&LO3S4Mg039ig03:NS4N!}7&4NO1!sU$4Q1!um$NQ4Ng03:l!}8&4J!v,%Jf0!$'-&4Nf1f0O3g03;I!s1$2O3i2:1y!|O$:i2;1x!s1$;!tg,Q4KQ3@!sx$KO2!tm,Q4L!s>'LO2O<S4Op+02LO4Q4MQ4I!#w3%13Q2!#e#$!#|D$!$?Z$!sA%!#;m$!$>O$!$>-$!$=e$!$=D$!$<{$!$<Z$!$<9$!$;a$!$;@$!$:w$!$:Q$!$:0$!$9g$!$9F$]Q13Q4MQ1oO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4dQ39O2S4eg03;jS4f!#y}%4dQ13p-0p-0f1f!zJ+012:!w0&26Q28O2Q38O2S4gQ4f!#xr%2mQ4cg03<SS4hQ2mO1Q4f!#xN&6Q4bQ4hQ16!s=&!#w}$8Q4a!s=$8!s=&!#wT$:Q4`!s=$:!s=&!#w'$<Q4_!s=$<!s=&!#vZ$>Q4^!s=$>!s=&!#v1$@Q4]!s=$@!s=&!#u`$BQ4\!s=$B!s=&!#u7$DQ4[!s=$D!s=&!#tf$FQ4Z!s=$F!s=&!#t=$HQ4Y!s=$H!s=&!#sl$JQ4X!s=$J!s=&!#sC$NQ4W!s=$N!s=&!#rr$PQ4V!s=$P!s=&!#rI$RQ4U!s=$R!s=&!#qx$UQ4T!s=$U!s=&!#qO$WQ4S!s=$W!s=&!#p~$YQ4R!s=$Y!s=&!#pO$[Q4Q!s=$[!s=&!#ox$]Q4P!s=$]!s=&_Q1o!zO%Q4O!s@$oO1O6!s$Kg03=1!ye$gQ3@p-0Q4gO2Q14p-0!s=%O3eO3O6p+03dO4Q!zF$=WS4i!#3i-!#4d%!~#$!s@+1!s@/LO2g00<`Q3hQ3k!#V{%5Q3h!#[Y$25!s<0l!#Z1&!s+%!sH'hO2S4jQ3Ig00=d!sq%f1O3pB0000i2<2Ha!{c$<Q!sM$!s^'!su/12<Q11g00>Hg00>hS4kg00?Tg00@@!#KO$5e!s-%6N!s-&o!#Xa$2g00@iS4l!sg%ARg00B1S4mO1O2O3Q!s?$Q4mO2O3g00BP!sX$C<Q4kO1!s9$C\!s2$g00DZQ11f!sz%EVQ1!#Yy$F4g00FXS4n!s8'GCS4og00GbS4pQ4pg00HBS4qg00HbS4rQ!sQ&Q4oQ!sG$Q!sB$IFS4s!tu%J1Q11Q2cO2S4tg00K9g00K`S4u!s>$5O2S4vO4g00LCS4wO7Q3TQ4p!tL$ME!t-7Q!tE9Q!t@$Q4vg00MiQ4tO4Q!sv$!sUAtg00]bg018S!s6$!te$3hO2g0196!#O,$3!sq&O7O8g00O4!sw,q!va$OVf0f2Q3AQ!$?<%0Qbf0f2O2Q2<O3dg00RN!uf%f!su$i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!yt$@!#;q%11f0!#dE%!#=N%f!#=F$f!#=>&!z4-@f0!#=]+f7O2i2A7__arith!t2$Ai2B7__sat15!s7$Bi2C!s7&6!s7$Ci2D5cstr!#?T$Di2E4cstr!s4$Ei2F3HQ1!s3$Fi2G6Qself!sQ%Gi2H2Z!#8m$!$Cz$3[g00[mS4x!w5$X!uI$!$?b+!u5'0122g01`Eg03>:!#i06!#iW$!|w&X!}y%3X!sg&e!ui-vf0O1O6!tR,i2I1si2J1nn200112I0002111241112J!u0$IQ4Hg03>ZQ3?!#CJ%!#L]$Q3@g01dcS4yg03@2S4zp,1c!#gG&4yQ!s7'!s/+O3S4{eQ4{e!sH%g03AFS4|Q3>O1Q4|Q3?O1O3e!#?e$g00n9S4}g03BX!sg%g00oiQ!s9$Cop,1rO1g03EA!tG'O1O2S4~!#hq'4~Q4~O3S50eQ50e!#C%&1NOS51!tD%51!tD'p+036Q1Fe!s&%!sQ%09_S52!sQ&2!sQ$S53!sT&2Q1He!s&%!sT&4IS54!sT&4!sT&5!sT%2nQ1Je!s&%!sT&;1S56!sT&6!sT&7O3eQ!y'%!#[&'!{U+Q3~!#J0$0O!#qu$2!#C0&0O2Q!$KA'p+01KO!#Z6'~!s@,!sb&S58eQ58!tX+3FYS59!tX&9!tX&:!tX-J!tX<?!tX3?O2Q!$L+'p+01J!tX0J!tX-?O3S5;eQ5;!tX,GkS5<!tX&<!tX&=!v`&RQ1[e!s&%!x7&P=S5>!sT&>!sT&?!sT%1Y!u0$!$JB%!$Ht&3I=S5@!sX$!$Fr,5@!sb$!$J>0K1jpB112Ke!so%g03JP!{l%f1O3S5A!#3d,!sK%!}w-55O2O2Q!sK2flQ3^e!s&$!}h%57O2ef0Q4He!s&$!~%+53!~%%53!~%'fhQ3_e!s&$!uI%53!#T,$5!$^j+Q55!#s--57!#s#/efdQ3`e!s&%MQ5BO1S5C!tB$WQ57!tB&UQ5!tM%!s],`Q3ae!s&$5C!sR$!tn&!t4+55!#rY0efLQ3ge!s&$!sK&?!#ow+!x;$^Q1Ue!s&'p+02ZQ1We!s&'fGf:fCQ11fH!#]Z5S5DeQ!s&&f?!sL$!#[&,S5EeQ5Ee!s>%3}f0Q5:O2!sE'ef>!wr$1fI!#X_$!#tE&43Q42!#d+'!zr'}Q4!#f-63!sJ$!#Xo'!sTB4!sT%!#Y$&fM!#X}$!sP6!x?$F!#Y</Q5F!#Y=&!#]581!#RR1S5GeQ5Ge!u]0!#^'1N!#^'Qef6Q11f;!#W85S5HeQ!s&&f2!sL$!#Tr,S5IeQ5I!wT$;!wT&=!wT/!#3[$1f<!tu$!vf/4A!w%EV!wW2!w%+?!w%3V!wS-S5J!w%%3!w%'J!w%B!v{-KeQ5!~N&!u+'!#WB-@!#WBKep+03cONi2L3Xws!sM$Li2M3HD!#>9$Mi2N3HD!#A+$!#U:$2n2011!$-6$12!s/&!$'5$i2O3HD!s3%O!sSC!s+$9!sL712;!u&+i2P3HL!t[%Pi2Q3HL!t[%Q!t[ER3HL!s3%R!t[H8!t[ES3C14!sS$Si2T3C1!#9r$T!s`+0!t[;U3C1!u=%U!sSEV3C1!u]%V!u]EW3C1!s3%W!sSEX2C9!s2$X!sREY2C8!s2$Y!sREZ2C7!s2$Z!sRE[2C!w7%[!sRE\2C!$2&$\!sRE]2C!wb%]!sRE^2C!x%%^!sRE_2C!x$%_!sRE`2C!x#%`!sR?2!sR$a5Qtbl!#h1$ai2b!s5$!#sA$b!y:=i2c!sO$!}d%c!ss%!s+5i2d9Qdistbit!sQ%di2e8Qlen!s8+!$8e$ci2f5Qctbl!s5$f!z]Eg6Qlens!v3%g!sVEh!sV%!v7%h!vcEi4Qwin!s4$i!sTEj5Qnle!sU%j!sUEk6Qncod!ur%k!sVC!s+$d!sLHe!tJEl6Qextr!#WI$l!sVEm7Qoffset!s7$m!sWEn7Qlength!s7$n!sWEo6Qcheck!s6$o!sVEp7QLcodes!s7$pi2q6QLwor!sg%q!xz21!sg5r6QLlen!sf%r!sVEs5QL!x{'s!sUEt5Qself!s5$t!uE2!sU6u5Qba!ut&u!sUEv5Qsan!yQ%v!sUEw5Qnex!x'%w!sUEx!}g%!z[+x!sYEy!~/$!sX+y!sXEz5Q!~^%012z!sUE{5Qhold!s5${!sUE|5Qwbl!vn%|!sUE}6Qw!v@+}!sVE~6Qwhav!uc%~!sVD306Qwsiz!sV$30!sVE16Qw!v<'31!sVE25Qhea!v<$32!sUE36Qtotal!sV$3!sVE45Qdmax!sU$4!sUE56Qflag!u4%5!sVE69Qhavedic!wG$36!sYE75Qwrap!sU$7!sUE85Qlas!t+%8!sUE95Qm!{1&39!sUC!sF'1!sF%!#;h-3:1apB213:i3;2HQ!s2$;i3<3HQ0!s3$<i3=1f!t7$=o").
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
