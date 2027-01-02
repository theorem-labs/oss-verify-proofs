(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_MemFill () := KReplay.lz_vm "##G|I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6modulo!sF<3subK!t%?1!sD@2!sD=8positive!sKI3!tq<4land!tT@!sb=3add!tLG!u\-4Init5Logic2ex01I!s@;0!s@83and!sA:2eq!wp>2le!sB>t!uY=mul!t=9or!t=>3divK!u7<!v-;q01!sx<=mod_pos_bou!ww/!sg$9Datatypes4list01I4!sm&9micromega:ZM!s1';!t&%Proof!vl4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!w]%!tXK!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4findC!{q78eq_ind_r!{u<7div_mod!ywF7!wOI!#4985False!z889SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW3!#356not!~qAneg!~q%!sM+5!t;$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3eA2K!xn@!#3e/2!wDD5Psatz06!sOK4!}2>3Pol!}0F!sp&2!u^<3nat!sEC1!u|N1!#6C?3!sD@2!{JF8!ty<6option!sl8!#4`14!sIE!slF3!sIE5!}HI3!uoF5C99OSSVerify6!w3$s4zlib:api_driver3lib<ubsan_agrees2E17MemFill7land_m4!x:N3!yuK5!sOK7!u_F!v'G6!v'b6!v'$4!slb8!vq%32".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Definition filled (m : word -> option byte) (lo hi : Z) (bb : byte) : Prop :=
  forall x : word, lo <= bv_unsigned x < hi -> m x = Some bb.

Definition same_outside (mem m : word -> option byte) (lo hi : Z) : Prop :=
  forall x : word, ~ (lo <= bv_unsigned x < hi) -> m x = mem x.

Lemma filled_nil : forall m lo bb, filled m lo lo bb.
Proof. intros m lo bb x Hx. lia. Qed.

Lemma filled_sub : forall m lo hi lo' hi' bb,
  filled m lo hi bb -> lo <= lo' -> hi' <= hi -> filled m lo' hi' bb.
Proof. intros m lo hi lo' hi' bb H H1 H2 x Hx. apply H. lia. Qed.

Lemma filled_join : forall m a b c d bb,
  filled m a b bb -> filled m c d bb -> c <= b -> filled m a d bb.
Proof.
  intros m a b c d bb H1 H2 Hcb x Hx.
  destruct (Z_lt_le_dec (bv_unsigned x) b); [apply H1; lia | apply H2; lia].
Qed.

Lemma zw_succ : forall a, 0 <= a -> a + 1 < 2 ^ 64 -> (zw a + 1)%bv = zw (a + 1).
Proof.
  intros a H0 H1. apply bv_eq. rewrite u_add1 by (rewrite u_zw_small; lia).
  rewrite !u_zw_small by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma wbytes_const_lookup : forall k m (a : Z) (bb : byte) (x : word),
  0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  wbytes m (zw a) (repeat bb k) x
  = if (a <=? bv_unsigned x) && (bv_unsigned x <? a + Z.of_nat k) then Some bb else m x.
Proof.
  induction k as [|k IH]; intros m a bb x Ha Hk.
  - cbn [repeat wbytes]. change (Z.of_nat 0) with 0.
    destruct (Z.leb_spec a (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (a + 0)); cbn [andb]; try reflexivity; lia.
  - cbn [repeat wbytes].
    destruct (Z.eq_dec (a + 1) (2 ^ 64)) as [E|NE].
    + (* [comment removed for export] *)
      assert (k = 0%nat) by lia. subst k. cbn [repeat wbytes].
      pose proof (u64_range x).
      destruct (bv_eqb x (zw a)) eqn:Hq.
      * assert (x = zw a) by (apply bv_eq; unfold bv_eqb in Hq; lia). subst x. rewrite u_zw_small by lia.
        destruct (Z.leb_spec a a), (Z.ltb_spec a (a + Z.of_nat 1)); cbn [andb]; try reflexivity; lia.
      * assert (bv_unsigned x <> a).
        { intros E2. unfold bv_eqb in Hq. rewrite u_zw_small in Hq by lia. apply Z.eqb_neq in Hq. lia. }
        destruct (Z.leb_spec a (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (a + Z.of_nat 1)); cbn [andb]; try reflexivity; lia.
    + rewrite zw_succ by lia. rewrite IH by lia. cbv beta.
      pose proof (u64_range x).
      destruct (bv_eqb x (zw a)) eqn:Hq.
      * assert (x = zw a) by (apply bv_eq; unfold bv_eqb in Hq; lia). subst x. rewrite u_zw_small by lia.
        destruct (Z.leb_spec (a + 1) a); [lia|]. cbn [andb].
        destruct (Z.leb_spec a a), (Z.ltb_spec a (a + Z.of_nat (S k))); cbn [andb]; try reflexivity; lia.
      * assert (bv_unsigned x <> a).
        { intros E2. unfold bv_eqb in Hq. rewrite u_zw_small in Hq by lia. apply Z.eqb_neq in Hq. lia. }
        destruct (Z.leb_spec (a + 1) (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (a + 1 + Z.of_nat k)),
                 (Z.leb_spec a (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (a + Z.of_nat (S k)));
          cbn [andb]; try reflexivity; lia.
Qed.

Lemma filled_wbytes_new : forall k m a bb,
  0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  filled (wbytes m (zw a) (repeat bb k)) a (a + Z.of_nat k) bb.
Proof.
  intros k m a bb Ha Hk x Hx. rewrite wbytes_const_lookup by lia.
  destruct (Z.leb_spec a (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (a + Z.of_nat k)); cbn [andb]; try reflexivity; lia.
Qed.

Lemma filled_wbytes_keep : forall k m a bb lo hi,
  0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  filled m lo hi bb -> filled (wbytes m (zw a) (repeat bb k)) lo hi bb.
Proof.
  intros k m a bb lo hi Ha Hk H x Hx. rewrite wbytes_const_lookup by lia.
  destruct (_ && _); [reflexivity | apply H; exact Hx].
Qed.

Lemma same_outside_refl : forall mem lo hi, same_outside mem mem lo hi.
Proof. intros mem lo hi x _. reflexivity. Qed.

Lemma same_outside_wbytes : forall k mem m a bb lo hi,
  0 <= a -> a + Z.of_nat k <= 2 ^ 64 -> lo <= a -> a + Z.of_nat k <= hi ->
  same_outside mem m lo hi -> same_outside mem (wbytes m (zw a) (repeat bb k)) lo hi.
Proof.
  intros k mem m a bb lo hi Ha Hk H1 H2 H x Hx. rewrite wbytes_const_lookup by lia.
  destruct (Z.leb_spec a (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (a + Z.of_nat k)); cbn [andb];
    try (apply H; exact Hx). lia.
Qed.

Lemma grows_wbytes : forall (mem m : word -> option byte) (a : word) bs,
  (forall x, mem x <> None -> m x <> None) -> forall x, mem x <> None -> wbytes m a bs x <> None.
Proof. intros mem m a bs H x Hx. apply wbytes_grows. exact (H x Hx). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)Definition ms_bb (c : Z) : byte := Z_to_bv 8 (c mod 2 ^ 8).

Lemma Z_to_bv8_mod : forall c, Z_to_bv 8 c = ms_bb c.
Proof.
  intros c. unfold ms_bb. apply bv_eq. rewrite !Z_to_bv_unsigned.
  change (bv_wrap 8 c = bv_wrap 8 (c mod 2 ^ 8)). unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma rep1 : forall c, Z_to_le_bytes 1 c = repeat (ms_bb c) 1.
Proof. intros c. cbn [Z_to_le_bytes repeat]. rewrite Z_to_bv8_mod. reflexivity. Qed.

(* [comment removed for export] *)
Fixpoint allb (n : nat) (f : Z -> bool) : bool :=
  match n with O => true | S n' => f (Z.of_nat n') && allb n' f end.

Lemma allb_ok : forall n f, allb n f = true -> forall z, 0 <= z < Z.of_nat n -> f z = true.
Proof.
  induction n as [|n IH]; intros f H z Hz; [lia|].
  cbn [allb] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec z (Z.of_nat n)) as [->|Hne]; [exact H1|]. apply IH; [exact H2 | lia].
Qed.

Definition bytes_eqb (l1 l2 : list byte) : bool :=
  forallb (fun p => bv_eqb (fst p) (snd p)) (combine l1 l2) && Nat.eqb (length l1) (length l2).

Lemma bytes_eqb_eq : forall l1 l2, bytes_eqb l1 l2 = true -> l1 = l2.
Proof.
  unfold bytes_eqb. induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply andb_prop in H1 as [H0 H1].
  f_equal; [apply bv_eq; unfold bv_eqb in H0; lia | apply IH; rewrite H1, H2; reflexivity].
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma filled_wbytes_new' : forall k m a bb lo hi,
  0 <= a -> a + Z.of_nat k <= 2 ^ 64 -> lo = a -> hi = a + Z.of_nat k ->
  filled (wbytes m (zw a) (repeat bb k)) lo hi bb.
Proof. intros k m a bb lo hi Ha Hk -> ->. apply filled_wbytes_new; assumption. Qed.

Lemma filled_transport : forall m1 m2 lo hi L R bb,
  filled m1 lo hi bb -> filled m2 L R bb -> (forall x : word, ~ (L <= bv_unsigned x < R) -> m2 x = m1 x) ->
  filled m2 lo hi bb.
Proof.
  intros m1 m2 lo hi L R bb H1 H2 Hs x Hx.
  destruct (Z_le_gt_dec L (bv_unsigned x)); [destruct (Z_lt_le_dec (bv_unsigned x) R)|].
  - apply H2. lia.
  - rewrite Hs by lia. apply H1. exact Hx.
  - rewrite Hs by lia. apply H1. exact Hx.
Qed.

(* [comment removed for export] *)
Fixpoint ctower (m : word -> option byte) (bb : byte) (L : list (Z * nat)) : word -> option byte :=
  match L with
  | [] => m
  | (a, k) :: L' => wbytes (ctower m bb L') (zw a) (repeat bb k)
  end.

Definition cst_ok (lo hi : Z) (p : Z * nat) : Prop :=
  0 <= fst p /\ fst p + Z.of_nat (snd p) <= 2 ^ 64 /\ lo <= fst p /\ fst p + Z.of_nat (snd p) <= hi.

Lemma ctower_filled : forall m bb lo hi L a k,
  Forall (cst_ok lo hi) L -> In (a, k) L -> filled (ctower m bb L) a (a + Z.of_nat k) bb.
Proof.
  intros m bb lo hi L. induction L as [|[a0 k0] L IH]; intros a k HF Hin; [destruct Hin|].
  inversion HF as [|x l Hok HF']; subst. unfold cst_ok in Hok. cbn [fst snd] in Hok.
  cbn [ctower]. destruct Hin as [E|Hin].
  - injection E as -> ->. apply filled_wbytes_new; lia.
  - apply filled_wbytes_keep; [lia | lia |]. apply IH; assumption.
Qed.

Lemma ctower_same : forall m bb lo hi L,
  Forall (cst_ok lo hi) L -> same_outside m (ctower m bb L) lo hi.
Proof.
  intros m bb lo hi L. induction L as [|[a0 k0] L IH]; intros HF; cbn [ctower].
  - apply same_outside_refl.
  - inversion HF as [|x l Hok HF']; subst. unfold cst_ok in Hok. cbn [fst snd] in Hok.
    apply same_outside_wbytes; try lia. apply IH. exact HF'.
Qed.

Lemma ctower_grows : forall m bb L x, m x <> None -> ctower m bb L x <> None.
Proof.
  intros m bb L. induction L as [|[a0 k0] L IH]; intros x Hx; cbn [ctower]; [exact Hx|].
  apply wbytes_grows. apply IH. exact Hx.
Qed.

End FXG.
Ltac reify_tower t :=
  lazymatch t with
  | wbytes ?m (zw ?a) (repeat _ ?k) => let L := reify_tower m in constr:((a, k) :: L)
  | _ => constr:(@nil (Z * nat))
  end.
Ltac tower_base t :=
  lazymatch t with
  | wbytes ?m (zw _) (repeat _ _) => tower_base m
  | _ => t
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac fold_tower t bb :=
  let L := reify_tower t in let b := tower_base t in
  change t with (ctower b bb L).
Ltac prove_In := cbn [In]; repeat (first [ left; reflexivity | right ]).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac ffind :=
  first [ apply filled_wbytes_new'; [lia | lia | lia | lia]
        | apply filled_wbytes_keep; [lia | lia | ffind] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac fsame :=
  first [ apply same_outside_refl
        | apply same_outside_wbytes; [lia | lia | lia | lia | fsame] ].
Ltac fgrows :=
  first [ exact (fun x H => H)
        | apply grows_wbytes; fgrows ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma land_neg_pow2 : forall x n, 0 <= n -> Z.land x (- 2 ^ n) = x - x mod 2 ^ n.
Proof.
  intros x n Hn.
  replace (- 2 ^ n) with (Z.lnot (Z.ones n)) by (unfold Z.ones; rewrite Z.shiftl_1_l; unfold Z.lnot; lia).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x (2 ^ n) ltac:(lia)). lia.
Qed.

Lemma land_m4 : forall x, Z.land x (-4) = x - x mod 4.
Proof. intros x. exact (land_neg_pow2 x 2 ltac:(lia)). Qed.
Lemma land_m32 : forall x, Z.land x (-32) = x - x mod 32.
Proof. intros x. exact (land_neg_pow2 x 5 ltac:(lia)). Qed.

Lemma land_4 : forall y, Z.land y 4 = y mod 8 - y mod 4.
Proof.
  intros y.
  assert (E7 : Z.land y 7 = y mod 8) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  assert (E : Z.land y 4 = Z.land (Z.land y 7) 4).
  { rewrite <- Z.land_assoc. reflexivity. }
  rewrite E, E7.
  pose proof (Z.mod_pos_bound y 8 ltac:(lia)) as Hr.
  assert (H8 : forall r, 0 <= r < 8 -> Z.land r 4 = r - r mod 4).
  { intros r Hr8.
    pose proof (allb_ok 8 (fun r => Z.eqb (Z.land r 4) (r - r mod 4)) ltac:(vm_compute; reflexivity) r Hr8) as Hb.
    apply Z.eqb_eq in Hb. exact Hb. }
  rewrite H8 by lia.
  enough (E4 : (y mod 8) mod 4 = y mod 4) by lia.
  apply Z.mod_mod_divide. exists 2. reflexivity.
Qed.

(* [comment removed for export] *)
Definition iv (a : Z) (k : nat) : Z * Z := (a, a + Z.of_nat k).

End FXG.
Ltac fentry HF :=
  first [ eapply (ctower_filled _ _ _ _ _ _ _ HF); prove_In | assumption ].
Ltac faccT HF H l :=
  lazymatch l with
  | nil => idtac
  | ?e :: ?rest =>
      let cd := eval cbv beta delta [iv] in e in
      lazymatch type of H with
      | filled ?M ?a ?b ?bb =>
          lazymatch cd with (?c, ?d) =>
            let H2 := fresh "F" in
            assert (H2 : filled M c d bb) by fentry HF;
            let H3 := fresh "F" in
            pose proof (filled_join M a b c d bb H H2 ltac:(lia)) as H3;
            clear H H2; rename H3 into H; faccT HF H rest
          end
      end
  end.
Ltac fcoverT HF l :=
  lazymatch goal with
  | |- filled ?M ?lo ?hi ?bb =>
      lazymatch l with
      | ?e :: ?rest =>
          let cd := eval cbv beta delta [iv] in e in
          lazymatch cd with (?c, ?d) =>
            let H := fresh "F" in
            assert (H : filled M c d bb) by fentry HF;
            faccT HF H rest;
            eapply (filled_sub M _ _ lo hi bb H); lia
          end
      end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.



(* [comment removed for export] *)
Lemma memset_lin_facts : forall s n : Z, exists K N1 B N2 q1 q2 : Z,
  K = (0 - s) mod 4 /\ N1 = Z.land (n - K) (-4) /\ B = Z.land (s + K) 4 /\
  N2 = Z.land (N1 - B + -24) (-32) /\
  0 <= K < 4 /\ N1 = 4 * q1 /\ n - K - 3 <= N1 <= n - K /\ (B = 0 \/ B = 4) /\
  N2 = 32 * q2 /\ N1 - B - 24 - 31 <= N2 <= N1 - B - 24.
Proof.
  ltac2:(KReplay.run1z (kr_t_MemFill ()) [] "#%\|p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g000NS11g000nS12g001KS13f1O!s2$iS14g002GS15Q15g002lS16O1O1S17O1S18O2!sn%3QS19Q12f1f0O2S1:g003oS1;Q!sO%<!sO$Q19g004MS1=f!t4$Q!sh&Q19Q1=Q1:Q1;Q!t;$!t>%4jS1>Q!tA'?!s,%@O1S1AO2!sR/!t5&B!sH%CO1S1D!tj'5OS1EQ!uh'5iS1F!s4%Q!s/Fg006CS1Gg006^S1HQ10f5f9O3Q1GQ!s5%4!u4$2f:f5O2S1IQ1<O2!sG/3!uU%f;f5!ui&!sD/2!us'2f4f3O2S1JQ!uU%DO2O3S1K!sR$Gg0078S1LQ13!t7%Mg007TS1Nf5!s{%2S1O!te-g0080S1PQ18f1O2S1QO3S1R!st%Q1LQ12Q1IQ14Q!w&-SO2f4O2Q1Lf4Q1IO2O2!tJ%8MS1T!uG,3O3!s3,8O!u-$U!uK0P!t$$!wQ$V!y'%WO3S1X!tK-2Q1J!sL$!xA$YO2S1Z!t^'!s%+!tg&[O1S1\!s2%]O2f!tg$Lf2Q1ZO2!s$%S1^!s1'!s$%i202q2pB0120O2i212q1!s4$1O2i222N!sB%!sP$31B!s3$3O2i242N!sO%4O2i251K!s3$5f3Q!y`'!yRG!v,,8f8!yH79f8O2S1_!yH<:!sG%`!xN$S1a!sJ&K!x2-3f!|Q$Nf8!xs&!s?$!xT2_Q!xG2_!sP%!vN2!vH'!vB'!v<'!v7'!v1%f2!u|I!uC'7f7!uR/6!us&8f7O2S1b!us<9!sG%c!us&d!|C:6!|C%e!|C/!v>0!sl$fQ1Nf7!sq&g!vD&!t^'Q!sX02Q1b!vN%6!vN%6Q1b!vx+!{K%!{+2eQ!z|%hQ!zZ2h!w#1!w/If1!w#@!u/+f6!v1/5!vv&7f6O2S1i!vv$S1j!z75=f8!sJ%k!#4;>5f4O2S1l!vv$S1m!vy$S1n!v|2!vB$Nf6!z</!t^'!vv4i!vv%5!v>%5Q1i!sZ+T!tq,!#3b+4!#3b%!w:7l!w:&o!w:$S1p!w=-o!w=Of0!w57!u=+f5!}q76!#7&$q!z|<7!sG%r!z1&s!}q0!#7M$!}[2q!v;$S1t!}^-qO!}^Eg008gS1uQ1J!t;&v!uG-!u/+f4!tu5l!y;&w!xr6f6!tV%!y821!y8,3f2O2S1x!}0<!yW$yQ1N!x7%!sT$z!tR0PQ18Q1u!tX$!sG&{O3S1|!v91l!yN%!xx$Lf3Q1l!sR%}!sJ$T!u/,!yQ,2!yQ/!u0'W!to&!y[+x!y[&~!}o%1!t/%1Q1~O!yX>!u$$!uy$!sY$S20!|3%21Q1VO2S22g009DS2!#;j'f3!w$5J!wC%24O3S25!w$4f5!uf%8O2S26O3S27!sJ,0Q19Q21!}J%28O3S29!wA0!sa$N!#=3$2S2:O2S2;!tP0!wA%v!w{2!#=%$S!#4s/JO!}[31!w0/1!w040!t+$VQ22!t++!w8'20!w8%2<!w8%0!t4%0Q2<!w01S2=O2S2>O2S2?O!vo$_S2@!vl$O2Q23Q25Q2?Q!s9$Q24!s:&7Q2>!s:'6!s:&9Q2=!s:'8!sq$:9S2A!t`$!#B&$2BQ18g00:`S2Cg00;@S2DO1g00;lS2EQ!s3&<LS2FQ10!s3%jS2G!s3'=HS2Hg00=lS2I!s;'>WS2Jg00?6S2KQ2Kg00?VS2Lg00@6S2M!#E5$@aS2N!}a$3O2S2Og00ADS2PQ!s<&!x-$QO4g00AkS2RO7S2Sg00BKQ!t9&Q2LO2S2Tg00Bmf0f2Q2@g00C_S2Ug00D?S2VO2Q1HQ!s6%_f0!xL$2VO3dg00EK!tM%f1O3O4S2Wi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q1NQ1!z$'Xf0i297__arith!sG$9S2YO3Q2;g00EjS2Z!t=$!~5%1!~Y'S2[O2!#4`/0!~}-q!~}&!yd,t!yQ,!#5|$O2i2:1z!}X$:g00FHS2\!t+%Q2C!x1$Q!x9&Q!x4&Q!x/,FiS2]!vo,JQ!wx$Q2LQ2H!s=9M!yf$Qg00GMS2^Q2OO4Q2RO7O6S2_Q2TQ2W!v_%!vS%!vJ'H!xD%!|P$S2`g00H4S2apB1000S2bf0!vS'c!|q'!u<$=Q1{Q2[!uz$2A!v1%Q!vw$!~S'!vl$!vH%S2d!~_$Q2d!#=/&!{g%!#7c&Q1j!#8,$!#7a&S2e!y:%10f3Q2eO3S2feQ2f!s_'d!sE+5Q1dO3S2geQ2g!sE'1!|]&:!#4b'h!sW+8Q2hO3S2ieQ2ig00HQS2j!#MI$9O2S2!#?n$!u;&2k!s1+!sn%l!uT-2f<f;O2S2m!uM&!vU%!s+%Q!s{$Q13f<O2S2n!s|0nO2Q!sq1Q13f>!t|&!so1g00IBS2oQ!t5&!sj'm!sj0uQ12f>f=O2S2p!tz&q!t`3\Q12f=!t_%!#>J$g00J3S2sQ2`O1S2t!xQ&2p!w_$!{X$2qO2Q11Q!s}&O2O3!sv'A!s;'Q2X!xg12f?f>O2S2u!tZ&v!xp&v!uX0g00JLS2wQ!sN&!}s$8!#4'%x!sy$!s7%!sy$@f?O2S2y!sy&z!v&%2z!sV$!sy-K3S2{Q!sN&Q2`!zv'!vB$Af@O2S2|!sk&}!{a$!sa,YS2~Q!sD&!sa-!tN$BfAO2S3!#5]%31Q30!v&+1uQ!s?&!sV,CfBO2S3!#VW+!wG$Q13fE!xX&Q!w8+!s>%FO2S33!wB,1uQ3!z8%!wJ%!s3+!wJ/!s;&!wJ5Q13fGO2S3!#A#$S35!w$%35!wK0Q2wQ!sI&Q!w;4Q13fHO2S3!#Gz$S37!w<%37!w<0Q2{Q!sI&!w72Q13fIO2S3!#Oy$!w5-Q2~Q!s<'!w01Q13fJO2S39!sD%39!w-09!w-1Q13fKO!#Z],GQ1fQ1g!#7c'!#>+$fLfKO2S3!#Q}$3;!w%%!~R$3<!#>W-3:Q1SO2Q3;!ua&;Q3:!#7{$fD!v~%f9!vh$f:!tC&!#@w&N!s=%N!s=,!tN-PfOO2S3!}6%3>!tN&=!#?|03=!tK&>!tK&>Q3=!tK&J!t4&P!t4%Q!uh,!s%&g00L?S3?Q2Dg00L_S3@g00MKS3A!sD%N4S3B!s1&]!sZ$;!#Wz$2S3Cg00O>S3D!sF%OgS3Eg00PFS3F!sH%GO3Q!sE$Q3!zg$HO3g00PeS3IO2!#:u&O3S3JQ!#@5+QQS3K!sZ$K!t#%QoS3LQ10f4O2S3Mf2!#;G&O4f1Q!sA%3O2O4S3N!#;Z,RMS3O!#;C7!s=:2_g00S1S3PQ2KO1!#<%?g00SSS3Q!s1%T6S3R!v<$6O2S3SQ!s4&5!vJ+TO3S3UQ2^g00TYS3V!s_%U<S3W!~G$Q!sZ'7O2S3XO3S3Y!s9'>!sm+ZO3!#==%S3[O8Q!ty'!uH;!#>;>3ZQ2PQ2Q!sw&!sr`2Og00U_S3\Q3Z!tp+]!szC3[!sH'g00VFS3^!u=VQ!s+$UQ3ZO3S3_Q2^Q3Y!uK+!sx_!#FA%SO2S3`O3Q3\Q3_!t$'!siA_!sS$U!#B2&7O7O8!s$%!#B9:i2;4__x!#`G$;i2<4__x!#Np$<i2=4__x3!s4$=i2>4__x4!s4$>Q!~,-Q2b!#3G'f1f2O2S3a!#8k'!|N%b!|:$!#6P':Q1y!sZ,!#RS$3c!sZ,6!#X?$!#Of,!#4K%4f5O2S3df!{Y$e!sU&!z|$f!#4N/d!#4N%e!#4N%eQ3d!#4N$!#?R-!s+212;!s+$<!s+$=!s+$>f0fAf@fSfTfFf5f6fNO8!#ED$i2?3H1!v>%?i2@3H1!vY%@!#lA$n20010!s#$12!s/&i2A3H1!w6%Ai2B2H0!s2$B!sY?C2r!#F_$Ci2D2q!s2%Di2E3H1!s3%Ei2F2H9!s2$Fi2G2H!tr%Gi2H2H!x[%Hi2I2H!xm%Ii2J1r!s1$Ji2K1q!s1$Ki2L2H5!s2$Li2M2H4!s2$Mi2N2H3!s2$Ni2O2H2!s2$Oi2P2H1!s2$Pi2Q6__sat!sN%Qi2R!s6%!sj%Ri2S!s6%!t-%Si2T5heq_K!s5$Ti2U!s5$B!s5$Ui2V6heq_N!t8%V!s+$Bi2W1H!s1$WQ1wg00VjQ1lO1O6!xi$|Q1}O2Q!#MC+1Q1rQ14Q1BO1S3gO2S3h!s<'!#@<%0!#TP+0!#TP-0Q!#TP$!#M2$Q2AQ1rQ3g!#M,B!#4`BQ!#Q['!t]%i!#4f'j!#Lm<NQ13!sV&k!#LY&!#L2-3h!#Ah%h!sL$O2!t}$k!#L[8!#JW$S3l!sZ&!#\4&Q2\Q1c!uYH!#O[U3iQ!#OV13m!#OVA3g!#OV$3nQ!#OQ'3o!uv/!~w%!#3>&3gQ1u!u9%!#E_&!s3+O3!uU$`!v1$!#P2,`!#FC/!#mK%!sb&!s3'O3!#On1f8!#\\%;!#B?$!sY&!#O|'3pO!#O+&6Q3pO3S3qeQ3q!sm-2f;f:O2S3r!#]g$3s!sY+9Q3sO3S3teQ3t!#P82=O2S3!#Ks%3v!sZ+;Q3vO3S3weQ3wQ2oQ1=f>!#CG$x!#B]%!y?%x!#NL2=f@!#O79!#P$+?O2S3y!sn0y!#P$7A!so:o!#MO+!#O{$u!se/2}!tG6=fA!tF%z!x0$!tF'z!s1,!{u${!tQ-=fC!#Lh$|!xc&!tS31=fBf@O2S3}!s{0}O2Q!sp,!v3$D!#M&$~!sp8jQ3|!v+0|!v+3=fEfCO2S40!v-8\Q!t$&Q2sQ3nO1!zM&40!{1040!{1-!s3+!#Mj-!s;&Q3k!~B1=fFfDO2S41!vF%4!sk$NQ42!uG0Q2wQ!sI&!~i$!}#$!#J/$!s4%!sq$GfEO2S4!w9&4!#k/$Q44!#Mp3!sI&Q3n!#Mp,=fHfFO2S45!t6&!#Mo/!s<'!sY,!tA$IfGO2S46!sC%46!#Mn-!s<'!sS+JfHO2!s:+2\Q1=fKfIO!#Qr3=fLfJO2S47!~T047!~T-!s3+!w,0!s;%!#Qq3=fMfKO2S4!#P,$S4!#N-$Q49!xe0!w,$!#PP&!#Qp1=fNfLO2S4!#Nb$S4!#O4%4;!v}5!#O,%!#Qo/=fOfMO2S4<!zP&!v}1<!sY3!tA$PfNO2S4=!sC%4=!v}0!s<&!sS+QfOO!#Ur1fQ!#OC$!v}12fRfQO2S4>!v}1>!v}/>!v}7>!v}92fSfRO2S4?!v:&@!v}&@!v}5?!v}92fTfSO2S4A!si&B!v}&B!v}5A!v}62fUfTO2S4C!v}8C!v}62fVfUO2S4D!v}&D!v}0D!v}02fWfVO!#Yq5YO!#Yq8ZO2S4E!w#1E!w#/E!w#7E!w#:Q13f[O2S4F!v=&G!w$&G!w$5F!w$:Q13f\O2S4H!sj&I!w%&I!w%5H!w%7Q13f]O2S4J!w&8J!w&7Q13f^O2S4K!w'&K!w'0K!w'1Q13f_O!#Yq0LQ!#cQ$S4LQ1Nf!zA&!#D:&Q12fFf?O2S4M!#DD,Q4MQ!#DE$fW!si&@O2S4NQ1Nf!yV&!t'+!u~$NfI!#4I%!t$-J!#8k$O!t$0O!t$'\!sf&K!sf%L!sf&!s}'f!s=%f!u#5N!#64$P!s}0P!s}'b!sf&!#DZ$fi!sf$p-!#O-,!s%2!#Z?&X1S4QQ3A!s:$B!s+$C!#YW&E!s%:FO1O1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO2O3S4Y!t&'!sy$4!|J$ZQ3GO3O3Q!tH,!t?44XO1S4[O1S4\O1S4]O1S4!y'$_!sx1!z\$`!s:1!{\$a!uF34SO2O3!s$%Q3@Q!#]#&X]S4b!s1%Y!$$|$!{P$c!tt$S4d!t&&!sJ$Q4cQ3HO3S4e!vS<4^O1!us%f!sa'a!sS94W!sN%g!s6'TO2S4h!ts'O3Q3I!~M$2S4i!wy%!vR34]O2!s71VO2S4j!tH'Z!tB4RO2S4k!t0+!sv+!ts54jO3S4l!wt'!vQ'Q!v1,!u{'!u`,_!sk4`O3Q!uJ:m!uJ3!yE+4Z!w,$!tn84lQ!u6%!t`,3G!sU$!t%-n!t%'!s/+!t;+i!s/4m!sS4!s\7!#b;'!s$9!#Mh'!#bI,!s+'LQ10f5O2S4of8!#bJ,!#bV1!sY46O2S4pf8!s5&7O2S4qO4f3!sL&!sd&f4!sG&8O2O4O4O4!#O5'!#c6QS!#_F+!#]}U2OQ3\!#bA,?O1O2S4r!#O~%g00Yo!se7f:O6O7!#b[D!#e<;Q!#e7F!#_l%2O!tp'[O2S4sO3Q2^Q3V!sH$!#dh1\O2O3Q4r!#dR'!tr]!vxhT!#aaHT!#e]/!vx~!vx+!v\$4s!#d`$4t!vp=>Q17!y+%uO3Q3T!vxe3j!vxgS!#ZI&4v!uaBSQ2PQ!#Zy'!u/_m!v{I!vm53i!vm'BO2S4wO3Q3S!zbf!vFE4t!vF+x!#lMa!w=$!ve'!v$I!tR&w!u_+!ua\!u4h!#oO4!u4Gu!u4N!zHAZQ2^Q!#6\'!sr'g00ZSS4y!swVU!#`U/!sSH!#3k-!s$3!#a9:!#nN$!#nF$!#n>$!#n6$i2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x7!s4$Zi2[4__x!sp%[i2\4__p!#k>$\!#Ft>!#M:%ff9!#L$+!#oF&2BQ1=Q3<f8!#Mv-XQ1z!sP31=!$J2$!sV&5!sV-!#ZJ%MQ1Nf5!#Z,03o!se,!$Q^$4z!#[X'f:!$M4$!#LW+LQ13Q4z!#]T,f<!#\Y1!#OR%=!$2T$O2Q2lQ4L!sI1HQ10f:f>O3!#Jl/9f:O2S4{!#Jl/{!#Jl%!sh/!s+P!#pq7!s+$X!s+$Y!s+$Z!s+$[!s+$\f0Q1Nf!#W=$f>f=fLfSfmfkfKfRfBfCfPfQfWfXfZf^f_O!#mW$9i2]3H2!y1%]i2^3H2!yL%^!#px>_3H2!#u9$_!s+$W!sS?`3H2!#r\$`!#qzDa2r!#o1$a!s+$0i2b3H2!s9%bi2c3H2!#pW$ci2d3H2!#i]$di2e3H1!#r7$ei2f3H1!#r8$fi2g2r!sY%g!s+$1i2h3H1!|P%hi2i3H1!|c%ii2j3H1!#q/$ji2k3H1!#qL$k!s+$?!s+$C!s+$D!s+$@!s+$A!s+$E!s+$F!s+$G!s+$J!s+$!#qo$!#qE$I!s+$L!s+$M!s+$N!s+$Q!s+$R!s+$Si2l!#r`$!td%li2m!s6%!u%%mi2n!s6%!uX%n!s+$Ti2o!#rh$!ub%o!s+$!#rn$O!s+$P!s+$!xe%WQ1sg00[7Q1r!#ru$U!#rm,mQ11!s+$VO2S4|O!$A26V!#_=$Q1q!$J~$4}!sU$O!$G{21q!$G{$4~!$G{14!$L5%!#s?&\!t@%!#pdw!#~j%VO2S50!#po251!$AGBV!#po$52!#po+53!#po4m!#\]&!v:%!v^%O2S54Q4|!#p-$AQ!vF$!#utf50!#9S'!#uf?!ul%5!#uf611!t]%O2S5!$Xz$Q56!u+&!#p`&aO!#qZ+1aO3S57eS58Q57!#q]+2k!#qT$59!sS+8Q59O3S5:eS5;Q5:!#qW+!$A2%S5<!sS+:Q5<O3S5=eS5>Q5=Q2jQ!#qt&5?!t{&3!#os/11Q!#py%!#6c0S5@!#o~$Q3r!zW%5A!uH$!s^&5A!s1+!un%B!sw,1=Q2!s['C!u}&!#8Q/2o!$@p'!s[%2p!tb0u!$?L&S5D!sa5!sz&!tW'CO2Q!tL,!|Z$2u!tL&E!tk&F!sl3\!sM$p!sM&G!sw%2sQ52O1S5H!zH&5!#d#'VQ5FO2Q11Q!sz&!#cw0!s;&Q55!#kw1!u?$!t2$I!tY&J!y6&J!v70Q2wQ!sI&!z,$!|8$2S5K!#d'&V!sv'|!sv&L!sv&M!v$%5M!#d+3!sI&Q5!y5&!v;&3!$Wo%5N!t=&!#d,/!s<'!s[,!tE$3!#yf$S5O!sE&O!#d--!s<'!sU+12fDfCO2S5P!s^&Q!sH+!#l@$GfFO2S5R!xt%!#lC-HfGO2S5S!#hB/5S!zb&!wI$!s3'!wI0!s;%!#lC5IfHO2S5T!yh&U!wG&U!{\0!wG$!sI%!#lC5JfIO2S5V!si&W!w:&W!w:5!sI%!#lC2KfJO2S5X!{Z&!w81X!sY31Q3!#q1%3:!w,/!s<'!w,&2fMfLO!#l:5OO2S5Y!vx4Q!$@r$S5Z!vy1Z!vy/!s3%S5[!v|2Z!v|:Q13fQO2S5\!s_&]!v}&]!v}5\!v}:Q13fRO2S5^!sj&_!v~&_!v~5^!v~7Q13fSO2S5!$pS%5a!w&3`!w&5!s]%TO2S5b!s]&cQ5b!{>0b!w71Q13fUO!#lF/!#l<'!{D$!$8K-=Q4A!{c$f?O2S5d!#3N$f@!#=p34A!#=p$5eQ1]O2Q5d!uu&dQ5e!#=r$fLQ!#lb'!t7'LQ13fX!w4$f!yo'!tN112fXfWO2S5f!tW%!}H$g!tW&D!tW45f!tW&!$oI$Q5!$$B%5gQ5!$oK%fT!tG&Z!tG%[!v&,!#l5'!$E}'Q!$E@+!#RjQ51!#['N!$?k+AO2O3S5i!#WD250Q3XO3S5jQ!$DL-5k!$DLg!#?$+!#UPB!$CrC5k!#\$_!#b,$5i!#^3$5lQ2^Q5j!tl+!$Cm\!$Cs1!y<$mO3S5n!s9']O2S5o!$D-$5l!#T^G5l!sS$n!#T^+7!#TVZQ!z@/5!#Dx'=Q3a!$5?%!#=^%f4!$mz$!~E,Nf!#@Q$!$Ci,=Q3c!s]26O2S5p!$Ck6=Q3d!|m%!sJ$q!sW&7!|m43d!vW&r!|m&q!|m&qQ5rO!$CrZHfGf[f\fMf5f6fV!$Cr&!v5$f!s+$h!#P511!#P5+!sF$i!#P[7!sL0!#OZ+!s+$j!s+$!#O2-!#N~-!#O>-!#O24!#N~-!#O>-!#O24!#N+%i2p!#Nd$!#Qr$!$hm$!#ON/!s+$T!s+$!#Nl$U!s+$!#N`'ng00\=Q1m!$BW'HQ10f3Q54!wi,p!$t$,!$yQ%!#Hg+4}!$;p$5!$;=+4Q5sO3S5teQ5tQ!#I?$!#Hp$!#HI$5?Q5@Q2oQ!$aI%!#;{%2r!#Fh2u!#;o/!#:R&oQ1=Q2m!#At%u!z`&!#Fp$u!#Fp1!#F>%!#Fb4!$:d&!$b_+y!#>9+5DO2Q2z!#=~0!$`l'!#=~0!$`f&5!$bN%5v!#=t3!$`k'!#=t,3!$vj$Q31!#=_3!$`d&!#=_-!$`a'!$]b02!#=R45P!s:%5P!#=E/P!#=E0fEf!w{$w!s=+2\Q!#E`&!#I['1=Q5w!w-&xQ!#Q0-5x!vv&!tA$!s3'!#AM/!s;%!#In512fF!$bn$!t#$y!#H|%z!v^&z!wx0Q2wQ!sI&Q!#Ii45R!sk&{!sk&|!#3>%|!#AU4!sI%!#Ii25S!sh&!#Q[$!#AS2}!s[3!tE%T!s[&~!sE&~!w20!s<&!sU,V!#60%!#I]-Q!$`K&!zD05YQ!#EW/!#F%$!w,&!s3'!w,0Y!zT55[!vi&[!zI4!#F''!zI-!#En$LQ5]!vS5\!zI5!#E>&!vH2^!zI6!#E1%5`!sP+5a!u\$c!sH$!#C0&S!t}$f!#Kl%1!$}],T!s@%T!u|+!#4O&S!vB%!#Da,!#9D&4C!$}V$!s{$LfSQ4C!sa+!$P+&R!#dw,fRQ!$}V2Q!#:F%9!#Ef4?!#:F$6!#=l$fQ!t3%QQ60!#5n$!s$'fO!u8&!#Mi$fV!}5,!s%4!$$A$!$%T+!$&j'aO3!$%_+S61!sP34gQ!$dP$!sE$2!so=Z!so13!sP&!s/,2!t%7!sW'!sK'1!$&28!$&$8Mf2Q4p!$%_,4of3Q4q!$$}G!#BkV!#v`$?O2S64Q2^!#F\+4s!#FT'!#Cmd!s+%T!#{f,!$ey%1O2S65O3Q5mO3S66Q!#Cw&64!#CwG64!sS$6!#Cw,S6!#G\C!#s>V65!#s>M!sS&!#s>+S6!#wkD!w'WT!wz,2Q!#KP/69!w}eXQ3SO3S6:Q!$e^'!$&{K3\Q6:!uv-;!$iaa!$#y$!vq+S6<!xTDv!#LhB!s=:4vQ6<!{]=!vx=6;!s@<8Q6!#KU$!#y;/!#K[R!s+$X!s+$Y!s+$!#m/$!s%5!#7:&5Q5p!#le22f1!%'K$YO2S6=!#79$!%AS'6!$ts%!#8E+5!#8E-5!#8E33Q3b!t11f5f2O2S6>!%<-16>!t%&!$it%!%?y'!sn$6Q!$i7'!sq-8f5O2S6?!%GA16?!#:<39!tu/9!tu4:!#:<%;!#on42f6!$]]$!v/$@!v/%:!t9%:Q6@!#:B0!#=%$!s+>!#xoIf0f=fUfVfYfDfWfXfQfRfSf1f2O<!xt$!#N0$j!s+$k!#MbM!#MV4!#MJ-!#Mb-!#MV4!#MJ-!#Mb-!#MV/!s+$!#Lz%!s+$!#MRFVi2q3L!$iC%qi2r2L!si%ri2s3L!#ur%si2t2L!tB%t!$=<$!s$1!s@$!sk%!$k+$!s8%5i2u1n!vI$ui2v1s!s1$vo").
Qed.
End FXG.
