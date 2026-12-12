(* [comment removed for export]









 *)

From Stdlib Require Import ZArith List Lia Bool Btauto.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkXt CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CkMathCrc () := KReplay.lz_vm "##8YI47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z4lxorC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3cks9CkMathCrc4xtnlK!tQ19Datatypes3nat02!sEA1I!u772eq00!tm[4CkXt3xtn!v:86!v:%!sB23Nat3addK!t\;1!t\`7xtn_add!w8e7xtnl_at!spe8!sp$!xuh5comb5!z'<9bits_inj'!sI<2leK!{N?!y=3!y\,4bool!{n4!sF-xorb!tF<7testbitC4!sG'btauto7ReflectPreduce_poly_of_formula_sound_alt!{D<4lis!{d?!sF%1K!tG:7!t8&07!sHD1!vX=8positive!tW/!sK=!spH3I!t_3Algebra4poly00K!sE@1K!x7A2C!se:6!wP%!sE;8!wh$add!x8;?!x12!zl=lxor_spec!~Qe!|lh8combine5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(* ========================================================================= *)
(** ** byte lists, list helpers                                              *)
(* ========================================================================= *)

Definition bytes (bs : list Z) : Prop := Forall (fun b => 0 <= b < 256) bs.

Lemma bytes_firstn : forall n bs, bytes bs -> bytes (firstn n bs).
Proof.
  unfold bytes. intros n bs H. revert n. induction H; intros [|n]; cbn; try constructor; auto.
Qed.

Lemma bytes_skipn : forall n bs, bytes bs -> bytes (skipn n bs).
Proof.
  unfold bytes. intros n bs H. revert n. induction H; intros [|n]; cbn; try constructor; auto.
Qed.

Lemma bytes_app : forall xs ys, bytes xs -> bytes ys -> bytes (xs ++ ys).
Proof. intros. apply Forall_app. split; assumption. Qed.

Lemma bytes_In : forall bs, bytes bs -> forall b, In b bs -> 0 <= b < 256.
Proof. intros bs H. apply Forall_forall. exact H. Qed.

Lemma firstn_add_skipn : forall {A} (a b : nat) (l : list A),
  firstn a l ++ firstn b (skipn a l) = firstn (a + b) l.
Proof.
  intros A a. induction a as [|a IH]; intros b l; [reflexivity|].
  destruct l as [|x l]; cbn; [now rewrite firstn_nil | now rewrite IH].
Qed.

Lemma skipn_skipn' : forall {A} (a b : nat) (l : list A), skipn a (skipn b l) = skipn (b + a) l.
Proof. intros. rewrite skipn_skipn. f_equal. lia. Qed.

(** the length-[n] prefix of a long enough list, as explicit elements *)
(* ========================================================================= *)
(** ** the rodata tables ARE the mathematical tables                         *)
(* ========================================================================= *)

Lemma ctab_xtn : forall i, 0 <= i < 256 -> ctab i = xtn 8 i.
Proof.
  intros i Hi. unfold ctab.
  replace i with (Z.of_nat (Z.to_nat i)) at 2 by lia.
  apply Z.eqb_eq.
  apply (forallb_seq_nth (fun j => nth j crc_table 0 =? xtn 8 (Z.of_nat j)) 0 256 (Z.to_nat i)); [|lia].
  vm_compute. reflexivity.
Qed.

Lemma ctab_crc_tab : forall i, 0 <= i < 256 -> ctab i = crc_tab i.
Proof. exact ctab_xtn. Qed.

Lemma btab_braid_tab : forall (k : nat) i, (k < 4)%nat -> 0 <= i < 256 ->
  btab (Z.of_nat k) i = braid_tab k i.
Proof.
  intros k i Hk Hi. unfold btab. rewrite Nat2Z.id.
  replace i with (Z.of_nat (Z.to_nat i)) at 2 by lia.
  apply Z.eqb_eq.
  apply (forallb_seq_nth (fun j => nth j (nth k crc_braid_table []) 0 =? braid_tab k (Z.of_nat j)) 0 256 (Z.to_nat i)); [|lia].
  destruct k as [|[|[|[|k]]]]; [vm_compute; reflexivity .. | lia].
Qed.

(** all table entries are 32-bit values *)
Lemma ctab_range : forall i, 0 <= ctab i < 2 ^ 32.
Proof.
  intros i. unfold ctab.
  pose proof (forallb_nth (fun v => (0 <=? v) && (v <? 2 ^ 32)) crc_table 0 (Z.to_nat i)
                ltac:(vm_compute; reflexivity) eq_refl) as H.
  cbn beta in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma btab_range : forall k i, 0 <= btab k i < 2 ^ 32.
Proof.
  intros k i. unfold btab.
  set (P := fun v => (0 <=? v) && (v <? 2 ^ 32)).
  assert (HP : forall v, P v = true -> 0 <= v < 2 ^ 32).
  { intros v Hv. unfold P in Hv. apply andb_prop in Hv as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. }
  apply HP.
  assert (Hrow : forall r, In r crc_braid_table -> forallb P r = true).
  { intros r Hr. cbn in Hr.
    destruct Hr as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity. }
  destruct (nth_in_or_default (Z.to_nat k) crc_braid_table []) as [Hin|Hdef].
  - apply forallb_nth; [apply Hrow; exact Hin | reflexivity].
  - rewrite Hdef. destruct (Z.to_nat i); reflexivity.
Qed.

(* ========================================================================= *)
(** ** the model's primitives are the [xtn] algebra                          *)
(* ========================================================================= *)

Lemma land_255 : forall x, Z.land x 255 = x mod 256.
Proof. intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land_M32 : forall x, Z.land x M32 = x mod 2 ^ 32.
Proof. intros x. change M32 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land_M32_small : forall x, 0 <= x < 2 ^ 32 -> Z.land x M32 = x.
Proof. intros x Hx. rewrite land_M32. apply Z.mod_small. exact Hx. Qed.

Lemma xtn8_shiftl8 : forall y, 0 <= y -> xtn 8 (Z.shiftl y 8) = y.
Proof. intros y Hy. change (Z.shiftl y 8) with (Z.shiftl y (Z.of_nat 8)). apply xtn_shiftl_exact. exact Hy. Qed.

Lemma split8 : forall x, 0 <= x -> x = Z.lxor (Z.shiftl (Z.shiftr x 8) 8) (x mod 256).
Proof.
  intros x Hx. rewrite Z.lxor_comm.
  assert (Hs : Z.shiftr x 8 = x / 256) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite (lxor_shiftl_add (x mod 256) (Z.shiftr x 8) 8); rewrite ?Hs; change (2 ^ 8) with 256; lia.
Qed.

(** [xtn 8] of a non-negative value, split at bit 8 *)
Lemma xtn8_split : forall x, 0 <= x -> xtn 8 x = Z.lxor (Z.shiftr x 8) (xtn 8 (x mod 256)).
Proof.
  intros x Hx. rewrite (split8 x Hx) at 1. rewrite xtn_xor, xtn8_shiftl8; [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. lia.
Qed.

Lemma crc_word1_xtn : forall x, 0 <= x -> crc_word1 x = xtn 8 x.
Proof.
  intros x Hx. unfold crc_word1. rewrite land_255, (xtn8_split x Hx).
  rewrite ctab_xtn by lia. reflexivity.
Qed.

Lemma crc_word_xtn : forall x, 0 <= x -> crc_word x = xtn 32 x.
Proof.
  intros x Hx. unfold crc_word.
  rewrite (crc_word1_xtn x Hx).
  rewrite (crc_word1_xtn (xtn 8 x)) by (apply xtn_nonneg; exact Hx).
  rewrite (crc_word1_xtn (xtn 8 (xtn 8 x))) by (apply xtn_nonneg, xtn_nonneg; exact Hx).
  rewrite (crc_word1_xtn (xtn 8 (xtn 8 (xtn 8 x)))) by (apply xtn_nonneg, xtn_nonneg, xtn_nonneg; exact Hx).
  rewrite <- !xtn_add. reflexivity.
Qed.

(** the byte step of the model = [crc_step] of CkXt *)
Lemma crc_byte_step : forall c b, 0 <= c -> 0 <= b < 256 -> crc_byte c b = crc_step c b.
Proof.
  intros c b Hc Hb. unfold crc_byte, crc_step.
  assert (Hx : 0 <= Z.lxor c b) by (apply Z.lxor_nonneg; lia).
  rewrite (xtn8_split _ Hx).
  rewrite shiftr_lxor.
  replace (Z.shiftr b 8) with 0
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 8) with 256; symmetry; apply Z.div_small; lia).
  rewrite Z.lxor_0_r. rewrite land_255, (Z.lxor_comm b c).
  rewrite ctab_xtn by lia. reflexivity.
Qed.

Lemma crc_bytes_fold : forall bs c, bytes bs -> 0 <= c < 2 ^ 32 -> crc_bytes c bs = crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c Hbs Hc; [reflexivity|].
  inversion Hbs as [|b' bs' Hb Hbs']; subst.
  rewrite crc_bytes_cons, crc_fold_cons. rewrite crc_byte_step by lia.
  apply IH; [exact Hbs'|]. unfold crc_step. apply xtn_range. apply lxor_bound32; lia.
Qed.

(** one lane round of the model = [xtn 160] of lane XOR word *)
Lemma braid1_lane : forall c w, 0 <= c < 2 ^ 32 -> 0 <= w < 2 ^ 32 ->
  braid1 c w = xtn 160 (Z.lxor c w).
Proof.
  intros c w Hc Hw. unfold braid1.
  pose proof (lxor_bound32 c w Hc Hw) as Hx.
  set (x := Z.lxor c w) in *.
  change (Z.land x 255) with (byteZ x 0).
  change (Z.land (Z.shiftr x 8) 255) with (byteZ x 1).
  change (Z.land (Z.shiftr x 16) 255) with (byteZ x 2).
  change (Z.land (Z.shiftr x 24) 255) with (byteZ x 3).
  change 0 with (Z.of_nat 0) at 1. change 1 with (Z.of_nat 1) at 1.
  change 2 with (Z.of_nat 2) at 1. change 3 with (Z.of_nat 3) at 1.
  rewrite !btab_braid_tab by (lia || apply byteZ_range).
  rewrite <- (wordLE_bytes x Hx) at 5.
  rewrite <- braid_round4_xtn by (apply (proj1 (byteZ_range _ _))).
  unfold braid_round4. rewrite !Z.lxor_assoc. reflexivity.
Qed.

(** [wle] (arithmetic) is [wordLE] (xor of shifts) on bytes *)
Lemma wle_wordLE : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  wle b0 b1 b2 b3 = wordLE b0 b1 b2 b3.
Proof.
  intros. unfold wle. rewrite wordLE_sum by assumption.
  change (2 ^ 8) with 256. change (2 ^ 16) with 65536. change (2 ^ 24) with 16777216. lia.
Qed.

Lemma wle_range : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= wle b0 b1 b2 b3 < 2 ^ 32.
Proof.
  intros. unfold wle.
  change (2 ^ 8) with 256. change (2 ^ 16) with 65536. change (2 ^ 24) with 16777216. lia.
Qed.

(* ========================================================================= *)
(** ** the braid invariant (after the prior tree's Lib/CrcBraid)              *)
(* ========================================================================= *)

(** locked iterate: [xtnl n c = xtn n c] but Qed-opaque, so that no tactic can
    weak-head reduce a 160-deep tower by accident *)
Lemma xtnl_locked : { f : nat -> Z -> Z | f = xtn }. Proof. exists xtn. reflexivity. Qed.
Definition xtnl : nat -> Z -> Z := proj1_sig xtnl_locked.
Lemma xtnl_eq : xtnl = xtn. Proof. exact (proj2_sig xtnl_locked). Qed.
Lemma xtnl_at : forall n c, xtnl n c = xtn n c. Proof. intros. rewrite xtnl_eq. reflexivity. Qed.
Lemma xtnl_xor : forall n a b, xtnl n (Z.lxor a b) = Z.lxor (xtnl n a) (xtnl n b).
Proof. intros. rewrite !xtnl_at. apply xtn_xor. Qed.
Lemma xtnl_0 : forall n, xtnl n 0 = 0.
Proof. intros. rewrite xtnl_at. apply xtn_0. Qed.
Lemma xtnl_range : forall n c, 0 <= c < 2 ^ 32 -> 0 <= xtnl n c < 2 ^ 32.
Proof. intros. rewrite xtnl_at. apply (xtn_range n c). assumption. Qed.

(** the five-word combination A^5 x0 ^ A^4 x1 ^ A^3 x2 ^ A^2 x3 ^ A x4, A = xtn 32 *)
Definition comb5 (x0 x1 x2 x3 x4 : Z) : Z :=
  Z.lxor (xtnl 160 x0) (Z.lxor (xtnl 128 x1) (Z.lxor (xtnl 96 x2) (Z.lxor (xtnl 64 x3) (xtnl 32 x4)))).

Lemma comb5_xor : forall a0 a1 a2 a3 a4 b0 b1 b2 b3 b4,
  comb5 (Z.lxor a0 b0) (Z.lxor a1 b1) (Z.lxor a2 b2) (Z.lxor a3 b3) (Z.lxor a4 b4)
  = Z.lxor (comb5 a0 a1 a2 a3 a4) (comb5 b0 b1 b2 b3 b4).
Proof. intros. unfold comb5. rewrite !xtnl_xor. xor_ac. Qed.

Lemma comb5_shift : forall x0 x1 x2 x3 x4,
  comb5 (xtnl 160 x0) (xtnl 160 x1) (xtnl 160 x2) (xtnl 160 x3) (xtnl 160 x4)
  = xtnl 160 (comb5 x0 x1 x2 x3 x4).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkMathCrc ()) [] "##e8p%1p%2p'2g0000S10Q!s%-g000NS11!s1&lS12g001JS13g002QS14Q!s%~!s%~!s%~!s%~!s%~!s%8g0030O1!s$aS15!sKE!s$AS16!sKE!s$AS17!sKE!s$AS18!sKE!s$AS19Q13Q19f4O2S1:O2S1;!s8%Q12!s/$8f3O2S1<!s6'7f2O2S1=!s6'6f1O2S1>!s3$5f0O2S1?O2S1@O2S1AO2S1BO2S1CO2!}m%3OS1D!~-$2!t8'!tP$5O!t#$E!tG+Q1:O2!tE+!sL&!t[$F!s>,6!s>&!sb$GO!s;%5!s;&!th$HO2S1IO2S1JO2S1KO2S1LO2S1Mf0O3i201zpB0120Q11!te1<O2S1N!s4'!uA$O!u<$Q!u7&M!sS$Ef0O2O3!sk:=O2S1P!s4'!v3$Q!sk7!v,18f4!v,%R!t'$!t,=>O2S1S!s4'!w?$T!t,<R!t317f3!t3%U!t3&!t52g003iS1V!sV$:!s|02f0Q1L!wM$f0!t&-U!t016f!s}$!s8-5f1!tB%WO2S1XO2S1YO2S1Z!uZ5V!zV+[!tH/!s?&!z#$\!tS'Q1\Q!sj:8Q!yF%!sh3!sn&!z5&]!u@&K!t~%2Q1]!sw$S1^!tf8!zF$_!s|1]!t&'8f0O2!sr+!sg77Q!zk%!se9Q1[O2S1`!tb&J!wc%!sp9!{a&a!sr7`!sx'7!t_%!so@6Q1H!ta9!sm,Q1_O2S1b!tg&I!yL&!ti<!}7$c!sz=b!t$'6!to%!swB!~6'!xj$d!t{?!t#,Q1aO2S1e!{I+!t&7\!spCe!tN%!tH%f!umBQ1<!tjE!sx&Q1cO2S1gO2S1hO2S1iO2S1jO2S1k!s`+f0Q1YO2!{E9!zI%l!t>-!s_,!uP$!s`;!#4K$!s^:!|0+!#48'm!tW&XO2!sw:!#8i%n!sy:m!t_'!sh=!#5#$!sf@!tg+!#4l'o!tg&W!w]'!{C7!zI%p!t%@o!to'!sp?!#6d$!snF!tw+!#5[%S1q!zB,!t#3f!swFqQ1\!sf3g004jS1r!tl%g005FS1s!tH$9O2S1t!#6?$u!t,-!vJ$jO!#7a,!t32!u/+!#7R'vO2S1wO2S1xO2S1y!u6/!tI&Q!tD&8O2S1z!zR%{!tD/!sJ$tf5O2S1|!tJ&iO!#6k&|Q1yO2S1}!t#<7O2S1~!yx$20!t#1|!t,'z!ud$21!t,&h!vJ%Q!s|>6O2S22!y3$23!s|6!sr$!sV$~!uJ$24!t&&g!wP'!t+?5O2S2!#3;$26!t+<!sz$Q1VQ22!uU%7!#4Z-!t+:8!xO%2!~]%29!t+B27!t/$!x@&!s$%S2:!sS+f0Q1x!yo/!t<17!t<&;!to%<!t<,!sj-!t0$8!wI%=!sz&wO2!s|=6!s|&>!wF%?!s|9!sr$!t&$;!ub%@!t&&vO2!t+?5!t+$!wC%A!t%?!sw$!t/$>f2!sX%!s~1g005]!vy'V!#K~U!s%~!s%~!s%~!s%~!s%f9!#MOD!s$AS2B!sKE!s$AS2C!sKE!s$AS2D!sKE!s$AS2E!sKE!s$Af4!#81%VQ2Ef3!s3,Df2!s3,Cf1O!s0%B!}6-!sG$!#5''u!s+${!}i$!s8$23Q26!sO,!sI'29!s+$<!s+$?Q2A!~-,!#BS$9Q1fO2g0067S2F!#30$f0O3O6!sE'pO2Q2F!#4P$f1!s@/n!s@&7!#HH$!s@-l!s@&8!#J=$!s@'5Q1\!s@&9!#Dp$!s@'6Q1c!s@,6!t6-7Q1a!s@,7!t6-8Q1_!s@,8!t6-9Q1[!s@,9f4!s@%?g007<S2G!#F<%O6Q1TQ2G!sL$?!s6%>!s6$6f1!s5%S!sE'>!s6%=!s6$7f2!s5%P!sE'=!s6%<!s6$8f3!s5%N!sE'<!s6%d!s6%!tJ'!#TL$dO2!s=$!s1%O6Q1H!sM&1!sM+!#KV%!ti$!s1$O6Q1G!sM&2!sM+!#M`%!tq$!s1$O6Q1F!sM&3!sM+!#Ol%!ty$!s1$O6Q1:!sM&4!s5%;!u1':!s6%Qg008FS2H!v+%Q1?!vr%OQ!s9&=Q1@!s9%C!s9'<Q1A!s9%!#RQ$2Q1:Q1B!z`$!sI&!s6$!sI$D!#Sk$9QS2I!s>$FQ1GQ1HQ1dO!#LZ%Q2If4f3f2f1f0O5!{'$i212x4pB0121i222x!#:F$2i232x2!s2$3i242x1!s2$4i252x0!s2$5o").
Qed.

(** sequential CRC of one word / one 20-byte block *)
Lemma fold_word : forall q b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  crc_fold q [b0; b1; b2; b3] = xtnl 32 (Z.lxor q (wordLE b0 b1 b2 b3)).
Proof. intros. cbn [crc_fold fold_left]. rewrite xtnl_at. apply crc_step4; assumption. Qed.

Lemma fold_block : forall q b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19,
  Forall (fun b => 0 <= b) [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19] ->
  crc_fold q [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19]
  = Z.lxor (xtnl 160 q) (comb5 (wordLE b0 b1 b2 b3) (wordLE b4 b5 b6 b7) (wordLE b8 b9 b10 b11)
                            (wordLE b12 b13 b14 b15) (wordLE b16 b17 b18 b19)).
Proof.
  intros. repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  change [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19]
    with ([b0;b1;b2;b3] ++ ([b4;b5;b6;b7] ++ ([b8;b9;b10;b11] ++ ([b12;b13;b14;b15] ++ [b16;b17;b18;b19])))).
  rewrite !crc_fold_app. rewrite !fold_word by assumption.
  unfold comb5. rewrite !xtnl_at. rewrite !xtn_xor. rewrite <- !xtn_add. cbn [Nat.add].
  xor_ac.
Qed.

Definition lane_step (l w : Z) : Z := xtnl 160 (Z.lxor l w).

Lemma lane_step_range : forall l w, 0 <= l < 2 ^ 32 -> 0 <= w < 2 ^ 32 ->
  0 <= lane_step l w < 2 ^ 32.
Proof. intros. unfold lane_step. apply xtnl_range. apply lxor_bound32; assumption. Qed.

(** the COMBINE block in the model's association: r := A(l0^w0); r := A((l1^w1)^r); ... *)
Definition combine5 (l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 : Z) : Z :=
  xtnl 32 (Z.lxor (Z.lxor l4 w4) (xtnl 32 (Z.lxor (Z.lxor l3 w3) (xtnl 32 (Z.lxor (Z.lxor l2 w2)
    (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0))))))))).

Lemma combine_split : forall l0 l1 l2 l3 l4 w0 w1 w2 w3 w4,
  combine5 l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 = Z.lxor (comb5 l0 l1 l2 l3 l4) (comb5 w0 w1 w2 w3 w4).
Proof.
  ltac2:(KReplay.run1z (kr_t_CkMathCrc ()) [] "#$K`p%1p%2p%3p%4p'2g0000S10Q!s%=g000NS11!s1%3iS12g002QS13Q!s%~3g0030O1!s$aS14g000lS15Q15f5f0O2S16g001JS17Q14Q!s@%6f1O2S18Q!s;/7f2O2S19!s;08f3O2S1:!s;+f9f4O2S1;O2S1<O2S1=O2S1>O2S1?O2S1@O2S1AO2S1BO2S1CO2!vj&OS1DQ10f0!t%%!sx$3!s%~!s%~!s%~!s%~!s%64!ykE!s$AS1E!sKE!s$AS1F!sKE!s$AS1G!sKE!s$AS1Hf:O2!zW'Gf9!s3,Ff8!s3,Ef7O2!{u%f6O2S1IO2S1JO2S1KO2S1L!sQ,Hf5!sx/4!sx/3!sx/2!sx+!}N$MO2S1NO2S1OO2S1PO2S1QO2S1RO3i201zpB0120Q11Q10Q12!}P$A!|w$Q!|r$!s:'5Q18f0O!t,$RO3!s]7?!s]:!s2-9!si%!sm@=!smF!s2-:!sy,!s}@;O2S1S!t$P!s2-;!t41!t8=Hf9O2S1T!t7\!s2+f:f5O2O2S1U!s,%V!s,%W!s,%X!s,%Y!s\$5f0Q!yE%QO2!td6Gf8O2S1Z!td-!s_&!u'&:O2S1[!so&K!uU%!sq9Ff7O2S1\!sq7[!sw'!{Z$S1]!sw&J!vP'!sy9E!{d%^!sy=]!t#'!|N$S1_!t#&I!wS,!t%94f5O2S1`!t%C_!t/'!}J$S1a!zg/!t%9H!#:\$b!t%Ia!t]&!u`$c!t&'S1d!u@&P!s7$!x$73O2S1e!t44d!u$'!~y$S1f!so&O!t&&!x$7!t@$g!sq:f!sw'G!uO%h!sw&N!t{'!x$81O2S1i!sy@h!t#'F!uB%j!t#&M!t#+!x$90O2S1k!t%Fj!t/'E!uX%l!}c0!t%2!sP%4Q1!wP$m!s4'!}[GS!wy%n!s,%o!s,%pO2!#4_,!#?y%!tr;l!uQ&!vT$q!ts,S1r!tv6`Q1kO2S1s!uz-!vX$!tc%!~`$Q!s`8!sG%!|9$t!s4'oO2S1uO2S1v!sv/!s%$cQ1qO2S1w!t@$!sz?tO2!s1'u!up0!sJ$wf0!se8w!sM2!s+$k!wB1!#5-%x!uLCcO2S1y!s4'!u,$z!tV4!vG&!ssD9O2S1{!s4'nO2S1|O2S1}!u#75!u#/!#3-$~O2S20!s>02O2S21O2S2!s0$3!sC'kO2S24!t_C{O2S2!s4+|O2S26O2S27!t_623!s|$!sw@25!ww+26!ww6!sn%!#=p&!sm7~Q!uD%8!tP:5Q24!x81!s+%V!{A&29!s/%!t+523!sy<1kQ!s^=!uS,0O2S2!#<,&!w6%;!uY:!y$%!s{F1:O2S2<!s4'SO2S2=O2S2>!t|=5!uw5f8O2S2?O2S2@O2S2A!sI63O2S2BO2S2CO2S2DO2S2E!uD'4O2S2F!uzE<O2S2G!s4'!tx$HO2S2I!wv=E!t+$!t#CGO2S2J!s4'!sz$KO2S2L!t#?!zO%!t#AJ!zQ,K!zQ<!sv%!#7p&!su82?Q!v\%M!t`@5Q2F!wC5!s+'UO!#7&&2!#;0'!t<9@Q!wm%O!t<C4Q!sq?2E!sfB1kQ!tYB!v[&AO2S2P!s4'!yT$Q!vl@!{j&!t'Ff9O2S2R!s3&!zI$!{o$T!u2C!{p6Q2RO2S2UO2S2VO2S2W!sJ7!t,$XO2S2YO2S2ZO2S2[!sC'!{m&!wb=UQ!sb%\!wbC[!ss-!sq9VQ!tP%]!sqF4!xU>[!sfE!|;'!xUAWO2S2^!s4'!v7$_!xUCQ2[!#F@-!t'+g004jS2!#G6$2g005FS2a!wM$!xS$bf6O2S2c!t+6!yR%!su$!u9/!x_7!s+-f:!x%/!sP;`!sI'S2dO2S2eO2S2fO2S2g!v<3!u2'Q2bf1O2S2h!tz8!sH&7O2S2if0O2Q!sq@Q!#=`$j!sr92i!su&!tr&k!v-,DO2Q2f!w-4S2l!t,-!w#$2bO2S2m!ta%nQ!sG0b!#<R%o!xD7k!uH-m!#9M$p!uH%!tF7q!s}-m!#?s$rQ!s<0bQ!#:0$s!t;?2p!sh&3!ui%t!ui,ZO2Q2eO!ys5S2u!tK/Q!#;D$vQ!s=0!v&%mO2S2w!uC%x!sG1b!#6e%y!tm<!t['!sU$w!#4Y$z!v0%!te9{!te1BO2S2|Q!s=0w!#<{$}!s<1bQ!#4`$~!tZE2z!sn&!~r$S30!vL&dO2!tb731!tb1UO2S32Q!s=0w!#68$33!s=1!v`%wO2S3!#7N$35!sG1b!#4p$36!u+B3!#3l&3!}]$!#ML-!ty07!ty1XO2S38Q!s=0w!#7g$39!s=03!#91$3:Q37g00:!#O#$s!x+'^Q1i!#3U$15Q1\Q1g!s4,ZQ1e!s4&TQ1b!th,S3;!sJ'T!sP'!sd%!sx%!#3Q'!s7$b!s+$e!s+$g!s+$i!#6t,O2S3<!#gz$;<g00;X!#L-$1g00<6S3=g00<VS3>g00=4S3?Q28f1O2S3@Q3?!tU'2Q1E!{0$3!#Cj$E!ya$3BO2S3C!sK-F!ws%D!s3&!v8$EO2S3F!sK-Gf:O2S3!#CV$Gf5O2S3HO2S3I!sH'Hf;O2S3!#Bw$Hf6O2S3KO2S3LO2S3MO2S3NO2S3O!tx%PO2Q3=Q1DQ3=f0!u,1Hf<O2S3Q!tK,!t%$R!u$,!t[$S!u],!u8$T!~8$!w+-!sq$7O2S3U!sq,!tg$V!sq,!uA$W!sq,!uv$X!}D$!wR'YO2f!s/$ZO3i211b!z@$1Q11Q3=Q3>!u4$~!uN%[Q3?Q21!s3%\!u[-Q3>!u^/3TQ3X!yn+3SQ3W!s4,RQ3V!s4%3QQ3!}:$]O2S3^O2S3_!t\%O2Q3Z!{s&!tY13C!tL%`!s3$N!s3%a!tY1!sQ&2?!uO%b!s3$B!s3%cO2S3d!z1$!t0;A!s{%e!s3$B!s3%f!t03d!ui+3_f!w^'!sx;F!sk%g!s3$M!s3%h!sx7!sW'T!t{%i!s3$X!#;I%3j!#PA%!t5;D!t$%k!s3$!#[m$3l!t59j!u5,^!u5'!t$>I!ss%m!s3$L!s3%n!t$=!s]'S!u=%o!s3$W!s3%pO2S3q!#K&'!t@;G!t3%r!s3$H!s3%s!t@?q!uH,]!uH,!t0>J!s{%t!s3$K!s3%u!t0C!sc'R!uC%v!s3$V!s3%wO2S3x!#D1,!tH:15Q3J!s+$G!s+$D!s+$A!#AE$3yO2S3zO2S3{O2S3|!tg%}!s_'K!s+$H!s+$E!s+$B!#@V$3~O2S40O2S41O2S42!s_$43!uHEx!uK'Q!u>$44!s3$U!s3%5!vh,S46f0!uH6!v`%{!t>%7!t>/46!w[,Y!sv%8!#aT'!si/!xU%z!si%9!si4Q3>Q44!}k$!sg:!{Z%y!sg%:!sg:!s/$v!|S&!so:eQ3[!se@!s+$o!z~+!sm:uQ3?Q4!#6$$4;!swF!s+$iQ3!#<d'S4<!t3$!t&5s!t&$0!t&%=!t&54<!s+$5!tr&!sg5l!vK$!#7z$4>!sg=!sS$w!{7+!so5fQ!#8T0!se7!s+$p!#@v,!sm'3=!s%>g00=Ug00>NS4?!#<4$!s-%1!s-&2!s-&3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9g00>nQ3=O1O3!s$5g00?NS4@Q4@g00@0S4Ag00@RS4Bg00A7S4CQ!s1%\S4DO1O1S4E!s,%FQ4AQ!sE$!s%$!sC&G!s,%HO2Q!s|$!sK$BQ!s>'I!s['C!sX&O1S4J!sS3!sC/K!s;$EO1S4L!sN0GO1S4M!sv'!tM&N!sI&A!tb/O!s6$DO1!~:/P!sq'O!s+$M!s+$K!s+$IQ4!#Tn+!st&DO1!s1$N!s+$L!s+$JQ4H!sy/Qg005]g00BAS4Rg00B`S4Sg00C?S4TO1O2Q1DQ!s@$C_g00D>g00D_S4UQ4PO1Q4UQ4Q!tt$1Q4SQ!sY$3dO4i222b8!y]$2Q3?!#AB%?O2f:O2O1i232b7!sE$3!sE,CO2f9!sE%42b6!sE$4!sE'Gf<O2f8!sE%52b5!sE$5!sE,@O2f7!sE%62b4!sE$6!|U$Df6!s>%72b!{A%7!s]'Ff=O2f5!sE%82b2!sE$8!sE$^f4!s>%92b1!s>$9!s]'Ef:O2f3!sE%:2b0!sE$:Q3cO1!|J'[O1Q4>g00EGS4V!#8S$f1O3O6Q4=Q4VQ3E!~@%!s8$;!s8$H!#3;$!s8$3!s8$K!#4Q$!s8$:!s8$A!#Cr$!s8$9!s8$D!#6U$!s8$7!s8$G!#7P$3O6Q3}!s8$J!#8M$!s8$!#:E$|Q42O2f1O2!sG$|Q42!sG'n!sY'K!s8'm!s}'H!s8'h!s8$I!#?R$!s8$g!t['E!s8'a!s8$F!#B/$!s8$`!u9&3B!s8'P!s8$C!#DW$!s8$@Q4V!#j~$!u#028Q3O!u#,!s5$!sG%i2;2Hn!w>$;i2<1!s1%<O3Q!#OL$3;Q3<O3eQ!#O[+!#N'&2cQ2h!#Fw'2nQ2r!s4,xQ2}!#G,%5Q3!#ZP-!su%39g0067S4W!#Q1$f4!t}%8Q!s8&mQ2S!s9%6!s9'bQ2X!s9$2_!s9&14Q2Y!sL%3!sL'wf9!s8%2!sq-R!s^%~!sq-U!s9%^!sq-V!s9%|!s_+f3!s8%y!s^-B!s9%Q!s^-C!s9%v!s^,8!s8%s!s^-?!s9%P!s^-@!s9%o!sL+f2!s8%;!sK-!x6%2j!sK,7!s8%:!sK,1~!s9$1z!s9+!xm&1y!s8,6!s8%!#a&$[O2g00EjS4X!s6$WQ2Z!sF/]O2Q!sA&V!w&'!sA&\!sA,U!wX'!sA&T!sA,R!x-'1S!s9%f9!xR&!sR&E!sR,AQ2D!sA/O!sA,@!v|'!sA&M!sA,?!wR+<!t0&8!wv&!sR&L!sR,JQ2K!sA/I!sA,GQ2H!sA/>!sA,<Q2=!sA%n!s9&!#}J$!sT-3!sT,0Q22!sA/8!sA+!#uG$!sA${!ty&7f!sR07!sm,5Q2!wp/1}!sm,{Q1|!sA%o!s9'9Q1n!sT/w!sT,cQ1q!sA%t!tC&6!y+'!sR%v!sR,tQ1u!sA%p!s9'8Q1o!s9%m!se&5f0!se/5Q16Q!$$;%!sZ&!s6$!sI$7!$&M%g007<S4Y!s5&!sA&E!#48$Y!s0&!s<&Ff2!s<&!s0$!s<&Gf3!s<&!s0$!s<&Hf4!s<&!s0$!tA+5!s<&!s0$!t<+6!t<+6!t<-7!t<+7!t<-8!t<+8!t<-9!t<+9!s<%<!t5%Q1;!s6%>!s6'=!s6%@!s6'?!s6%B!s6'A!t|,Q1C!t}'!s1$O6!#6e$g00Fof9f8f7f6f5f4f3f2f1f0O:Q15g009QS4Z!sG,O5Q4Z!sL-5O2O3ei2=2w!#=b$=i2>2w!#=V$>i2?2w!#=C$?i2@2w!#<e$@i2A2w!#<|$Ai2B2l!sb%Bi2C2l!sb%Ci2D2l!sb%Di2E2l!sb%Ei2F2l!sb%Fo").
Qed.

Definition binv (l0 l1 l2 l3 l4 q : Z) : Prop := comb5 l0 l1 l2 l3 l4 = xtnl 160 q.

Lemma binv_init : forall c, binv c 0 0 0 0 c.
Proof. intros c. unfold binv, comb5. rewrite !xtnl_0, !Z.lxor_0_r. reflexivity. Qed.

Lemma binv_step : forall l0 l1 l2 l3 l4 q w0 w1 w2 w3 w4 q',
  binv l0 l1 l2 l3 l4 q ->
  q' = Z.lxor (xtnl 160 q) (comb5 w0 w1 w2 w3 w4) ->
  binv (lane_step l0 w0) (lane_step l1 w1) (lane_step l2 w2) (lane_step l3 w3) (lane_step l4 w4) q'.
Proof.
  intros l0 l1 l2 l3 l4 q w0 w1 w2 w3 w4 q' HI Hq. unfold binv in *. unfold lane_step.
  rewrite comb5_shift, comb5_xor, HI, Hq. reflexivity.
Qed.

Lemma binv_combine : forall l0 l1 l2 l3 l4 q w0 w1 w2 w3 w4,
  binv l0 l1 l2 l3 l4 q ->
  combine5 l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 = Z.lxor (xtnl 160 q) (comb5 w0 w1 w2 w3 w4).
Proof. intros * HI. rewrite combine_split. unfold binv in HI. rewrite HI. reflexivity. Qed.

(* ========================================================================= *)
(** ** the model's braid phase computes [crc_fold]                            *)
(* ========================================================================= *)

(** a 20-byte block of bytes, as twenty named bytes *)
Lemma block20 : forall blk : list Z, length blk = 20%nat ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19,
    blk = [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15;b16;b17;b18;b19].
Proof.
  intros blk H.
  destruct blk as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 [|x l]]]]]]]]]]]]]]]]]]]]];
    cbn in H; try lia.
  now exists b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19.
Qed.

(** lanes: a 5-list of 32-bit values satisfying the invariant w.r.t. [q] *)
Definition lanes_ok (cs : list Z) (q : Z) : Prop :=
  exists l0 l1 l2 l3 l4, cs = [l0; l1; l2; l3; l4] /\
    0 <= l0 < 2 ^ 32 /\ 0 <= l1 < 2 ^ 32 /\ 0 <= l2 < 2 ^ 32 /\ 0 <= l3 < 2 ^ 32 /\ 0 <= l4 < 2 ^ 32 /\
    binv l0 l1 l2 l3 l4 q.

Lemma lanes_ok_init : forall c, 0 <= c < 2 ^ 32 -> lanes_ok [c; 0; 0; 0; 0] c.
Proof.
  intros c Hc. exists c, 0, 0, 0, 0. repeat split; try lia. apply binv_init.
Qed.

Lemma braid_step_ok : forall cs q blk, lanes_ok cs q -> bytes blk -> length blk = 20%nat ->
  lanes_ok (braid_step cs blk) (crc_fold q blk).
Proof.
  intros cs q blk (l0 & l1 & l2 & l3 & l4 & -> & H0 & H1 & H2 & H3 & H4 & HI) Hb Hlen.
  destruct (block20 blk Hlen) as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&b12&b13&b14&b15&b16&b17&b18&b19&->).
  unfold bytes in Hb.
  repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  cbn [braid_step words_le List.combine map fst snd].
  pose proof (wle_range b0 b1 b2 b3) as W0. pose proof (wle_range b4 b5 b6 b7) as W1.
  pose proof (wle_range b8 b9 b10 b11) as W2. pose proof (wle_range b12 b13 b14 b15) as W3.
  pose proof (wle_range b16 b17 b18 b19) as W4.
  rewrite !braid1_lane by (assumption || (apply W0 || apply W1 || apply W2 || apply W3 || apply W4; assumption)).
  rewrite <- !xtnl_at. fold (lane_step l0 (wle b0 b1 b2 b3)). 
  exists (lane_step l0 (wle b0 b1 b2 b3)), (lane_step l1 (wle b4 b5 b6 b7)), (lane_step l2 (wle b8 b9 b10 b11)),
         (lane_step l3 (wle b12 b13 b14 b15)), (lane_step l4 (wle b16 b17 b18 b19)).
  split; [reflexivity|].
  repeat match goal with |- _ /\ _ => split end;
    try (apply lane_step_range; [assumption | (apply W0 || apply W1 || apply W2 || apply W3 || apply W4); assumption]).
  eapply binv_step; [exact HI|].
  rewrite !wle_wordLE by assumption.
  apply fold_block. repeat constructor; lia.
Qed.

(** unfolding of [braid_state] at both ends *)
Lemma braid_state_0 : forall cs bs, braid_state cs 0 bs = cs.
Proof. reflexivity. Qed.

Lemma braid_state_S_front : forall cs i bs,
  braid_state cs (S i) bs = braid_state (braid_step cs (firstn 20 bs)) i (skipn 20 bs).
Proof. reflexivity. Qed.

Lemma blocks_of_S : forall n bs, blocks_of (S n) bs = firstn 20 bs :: blocks_of n (skipn 20 bs).
Proof. reflexivity. Qed.

Lemma block_S : forall i bs, block i (skipn 20 bs) = block (S i) bs.
Proof. intros. unfold block. rewrite skipn_skipn'. f_equal. f_equal. lia. Qed.

Lemma blocks_of_S_snoc : forall i bs, blocks_of (S i) bs = blocks_of i bs ++ [block i bs].
Proof.
  induction i as [|i IH]; intros bs.
  - cbn. unfold block. cbn [Nat.mul skipn]. reflexivity.
  - rewrite blocks_of_S, (IH (skipn 20 bs)), blocks_of_S, block_S. reflexivity.
Qed.

Lemma braid_run_app : forall cs bl1 bl2, braid_run cs (bl1 ++ bl2) = braid_run (braid_run cs bl1) bl2.
Proof. intros cs bl1; revert cs; induction bl1 as [|b bl1 IH]; intros; cbn; [reflexivity | apply IH]. Qed.

(** the main-loop step as the walker sees it: one more block at the END *)
Lemma braid_state_S : forall cs i bs,
  braid_state cs (S i) bs = braid_step (braid_state cs i bs) (block i bs).
Proof. intros. unfold braid_state. rewrite blocks_of_S_snoc, braid_run_app. reflexivity. Qed.

Lemma block_length : forall i bs, (20 * S i <= length bs)%nat -> length (block i bs) = 20%nat.
Proof. intros i bs H. unfold block. rewrite length_firstn, length_skipn. lia. Qed.

Lemma braid_state_ok : forall i cs q bs, lanes_ok cs q -> bytes bs -> (20 * i <= length bs)%nat ->
  lanes_ok (braid_state cs i bs) (crc_fold q (firstn (20 * i) bs)).
Proof.
  induction i as [|i IH]; intros cs q bs Hcs Hbs Hlen.
  - cbn [Nat.mul firstn]. rewrite crc_fold_nil. exact Hcs.
  - rewrite braid_state_S.
    replace (20 * S i)%nat with (20 * i + 20)%nat by lia.
    rewrite <- (firstn_add_skipn (20 * i) 20 bs), crc_fold_app.
    apply braid_step_ok.
    + apply IH; [exact Hcs | exact Hbs | lia].
    + apply bytes_firstn, bytes_skipn, Hbs.
    + apply block_length. exact Hlen.
Qed.

Lemma crc_word_range : forall x, 0 <= x < 2 ^ 32 -> 0 <= crc_word x < 2 ^ 32.
Proof. intros x Hx. rewrite crc_word_xtn by lia. apply (xtn_range 32 x Hx). Qed.

Lemma crc_word_xtnl : forall x, 0 <= x < 2 ^ 32 -> crc_word x = xtnl 32 x.
Proof. intros x Hx. rewrite xtnl_at. apply crc_word_xtn. lia. Qed.

(** the last-block combination of the model, with every [crc_word] turned into
    [xtnl 32] from the inside out (explicit steps: no tactic may search through
    [crc_word] by unification, it unfolds into table lookups) *)
Lemma braid_last_combine5 : forall l0 l1 l2 l3 l4 w0 w1 w2 w3 w4,
  0 <= l0 < 2 ^ 32 -> 0 <= l1 < 2 ^ 32 -> 0 <= l2 < 2 ^ 32 -> 0 <= l3 < 2 ^ 32 -> 0 <= l4 < 2 ^ 32 ->
  0 <= w0 < 2 ^ 32 -> 0 <= w1 < 2 ^ 32 -> 0 <= w2 < 2 ^ 32 -> 0 <= w3 < 2 ^ 32 -> 0 <= w4 < 2 ^ 32 ->
  crc_word (Z.lxor (Z.lxor l4 w4) (crc_word (Z.lxor (Z.lxor l3 w3) (crc_word (Z.lxor (Z.lxor l2 w2)
    (crc_word (Z.lxor (Z.lxor l1 w1) (crc_word (Z.lxor l0 w0)))))))))
  = combine5 l0 l1 l2 l3 l4 w0 w1 w2 w3 w4.
Proof.
  intros l0 l1 l2 l3 l4 w0 w1 w2 w3 w4 L0 L1 L2 L3 L4 W0 W1 W2 W3 W4. unfold combine5.
  assert (R0 : 0 <= Z.lxor l0 w0 < 2 ^ 32) by (apply lxor_bound32; assumption).
  rewrite (crc_word_xtnl _ R0).
  assert (R1 : 0 <= Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R0]. }
  rewrite (crc_word_xtnl _ R1).
  assert (R2 : 0 <= Z.lxor (Z.lxor l2 w2) (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)))) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R1]. }
  rewrite (crc_word_xtnl _ R2).
  assert (R3 : 0 <= Z.lxor (Z.lxor l3 w3) (xtnl 32 (Z.lxor (Z.lxor l2 w2)
                 (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)))))) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R2]. }
  rewrite (crc_word_xtnl _ R3).
  assert (R4 : 0 <= Z.lxor (Z.lxor l4 w4) (xtnl 32 (Z.lxor (Z.lxor l3 w3) (xtnl 32 (Z.lxor (Z.lxor l2 w2)
                 (xtnl 32 (Z.lxor (Z.lxor l1 w1) (xtnl 32 (Z.lxor l0 w0)))))))) < 2 ^ 32).
  { apply lxor_bound32; [apply lxor_bound32; assumption | apply xtnl_range; exact R3]. }
  rewrite (crc_word_xtnl _ R4).
  reflexivity.
Qed.

Lemma braid_last_ok : forall cs q blk, lanes_ok cs q -> bytes blk -> length blk = 20%nat ->
  braid_last cs blk = crc_fold q blk.
Proof.
  intros cs q blk (l0 & l1 & l2 & l3 & l4 & -> & H0 & H1 & H2 & H3 & H4 & HI) Hb Hlen.
  destruct (block20 blk Hlen) as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&b12&b13&b14&b15&b16&b17&b18&b19&->).
  unfold bytes in Hb.
  repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
  cbn [braid_last words_le].
  assert (V0 : 0 <= wle b0 b1 b2 b3 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V1 : 0 <= wle b4 b5 b6 b7 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V2 : 0 <= wle b8 b9 b10 b11 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V3 : 0 <= wle b12 b13 b14 b15 < 2 ^ 32) by (apply wle_range; assumption).
  assert (V4 : 0 <= wle b16 b17 b18 b19 < 2 ^ 32) by (apply wle_range; assumption).
  rewrite (braid_last_combine5 l0 l1 l2 l3 l4) by assumption.
  rewrite (binv_combine l0 l1 l2 l3 l4 q) by exact HI.
  rewrite !wle_wordLE by assumption.
  symmetry. apply fold_block. repeat constructor; lia.
Qed.

(** THE BRAID PHASE: it is [crc_fold] over the bytes it consumes *)
Lemma align4_range : forall adr, 0 <= align4 adr <= 3.
Proof. intros adr. unfold align4. lia. Qed.

Theorem crc_braid_phase_fold : forall adr c bs,
  bytes bs -> 0 <= c < 2 ^ 32 -> 23 <= Zlen bs ->
  let na := Z.to_nat (align4 adr) in
  let blks := Z.to_nat ((Zlen bs - align4 adr) / 20) in
  crc_braid_phase adr c bs
  = (crc_fold c (firstn (na + 20 * blks) bs), skipn (na + 20 * blks) bs).
Proof.
  intros adr c bs Hbs Hc Hlen na blks. unfold crc_braid_phase.
  pose proof (align4_range adr) as Hna.
  unfold Zlen in *.
  set (bs1 := skipn (Z.to_nat (align4 adr)) bs).
  assert (L1 : Z.of_nat (length bs1) = Z.of_nat (length bs) - align4 adr).
  { subst bs1. rewrite length_skipn. lia. }
  rewrite L1. fold na.
  set (B := (Z.of_nat (length bs) - align4 adr) / 20) in *.
  assert (HB : 1 <= B) by (subst B; apply Z.div_le_lower_bound; lia).
  assert (HB20 : 20 * B <= Z.of_nat (length bs) - align4 adr) by (subst B; lia).
  rewrite crc_bytes_fold by (try apply bytes_firstn; assumption).
  assert (Hq : lanes_ok [crc_fold c (firstn na bs); 0; 0; 0; 0] (crc_fold c (firstn na bs))).
  { apply lanes_ok_init. apply crc_fold_range; [exact Hc|]. apply bytes_In. apply bytes_firstn. exact Hbs. }
  assert (Hbs1 : bytes bs1) by (apply bytes_skipn; exact Hbs).
  assert (Hlen1 : (20 * S (Z.to_nat (B - 1)) <= length bs1)%nat) by lia.
  pose proof (braid_state_ok (Z.to_nat (B - 1)) _ _ bs1 Hq Hbs1 ltac:(lia)) as Hst.
  rewrite (braid_last_ok _ _ _ Hst) by (try apply block_length; try (apply bytes_firstn, bytes_skipn); assumption).
  rewrite <- crc_fold_app. unfold block. rewrite firstn_add_skipn.
  rewrite <- crc_fold_app. subst bs1. rewrite firstn_add_skipn, skipn_skipn'.
  replace (Z.to_nat (align4 adr) + (20 * Z.to_nat (B - 1) + 20))%nat with (na + 20 * blks)%nat by lia.
  replace (na + (20 * Z.to_nat (B - 1) + 20))%nat with (na + 20 * blks)%nat by lia.
  replace (Z.to_nat (align4 adr) + Z.to_nat (20 * B))%nat with (na + 20 * blks)%nat by lia.
  reflexivity.
Qed.

(* ========================================================================= *)
(** ** crc32_z_model = the mathematical CRC-32                               *)
(* ========================================================================= *)

Definition crc32_spec (c : Z) (bs : list Z) : Z := Z.lxor (crc_fold (crc_pre c) bs) M32.

Lemma crc_pre_range : forall c, 0 <= crc_pre c < 2 ^ 32.
Proof. intros c. unfold crc_pre. rewrite land_M32. apply Z.mod_pos_bound. lia. Qed.

Lemma testbit_M32 : forall m, 0 <= m -> Z.testbit M32 m = (m <? 32).
Proof.
  intros m Hm. change M32 with (Z.ones 32). rewrite Z.testbit_ones by lia.
  destruct (Z.leb_spec 0 m); [reflexivity | lia].
Qed.

Lemma crc_pre_xor : forall c, 0 <= c < 2 ^ 32 -> crc_pre c = Z.lxor c M32.
Proof.
  intros c Hc. unfold crc_pre. apply Z.bits_inj'. intros m Hm.
  rewrite Z.land_spec, Z.lnot_spec, Z.lxor_spec, testbit_M32 by lia.
  destruct (Z.ltb_spec m 32).
  - destruct (Z.testbit c m); reflexivity.
  - rewrite (testbit_high c 32 m) by lia. reflexivity.
Qed.

Lemma crc_pre_0 : crc_pre 0 = M32.
Proof. reflexivity. Qed.

Lemma lxor_M32_range : forall x, 0 <= x < 2 ^ 32 -> 0 <= Z.lxor x M32 < 2 ^ 32.
Proof. intros. apply lxor_bound32; [assumption | unfold M32; lia]. Qed.

Lemma crc32_spec_range : forall c bs, bytes bs -> 0 <= crc32_spec c bs < 2 ^ 32.
Proof.
  intros c bs Hbs. unfold crc32_spec. apply lxor_M32_range.
  apply crc_fold_range; [apply crc_pre_range | apply bytes_In; exact Hbs].
Qed.

Theorem crc32_z_model_spec : forall adr c bs, bytes bs ->
  crc32_z_model adr c bs = crc32_spec c bs.
Proof.
  intros adr c bs Hbs. unfold crc32_z_model, crc32_spec.
  pose proof (crc_pre_range c) as Hc0.
  destruct (Z.ltb_spec (Zlen bs) 23) as [Hlt|Hge].
  - cbn [fst snd]. rewrite crc_bytes_fold by assumption. reflexivity.
  - rewrite (crc_braid_phase_fold adr (crc_pre c) bs Hbs Hc0) by lia. cbn [fst snd].
    rewrite crc_bytes_fold.
    + rewrite <- crc_fold_app, firstn_skipn. reflexivity.
    + apply bytes_skipn. exact Hbs.
    + apply crc_fold_range; [exact Hc0|]. apply bytes_In, bytes_firstn. exact Hbs.
Qed.

(** in particular the value does not depend on the buffer's address *)
Corollary crc32_z_model_adr : forall adr adr' c bs, bytes bs ->
  crc32_z_model adr c bs = crc32_z_model adr' c bs.
Proof. intros. rewrite !crc32_z_model_spec by assumption. reflexivity. Qed.

Corollary crc32_z_model_range : forall adr c bs, bytes bs -> 0 <= crc32_z_model adr c bs < 2 ^ 32.
Proof. intros. rewrite crc32_z_model_spec by assumption. apply crc32_spec_range. assumption. Qed.

(* ========================================================================= *)
(** ** streaming and the combine identity                                     *)
(* ========================================================================= *)

Theorem crc32_spec_app : forall c xs ys, bytes xs ->
  crc32_spec (crc32_spec c xs) ys = crc32_spec c (xs ++ ys).
Proof.
  intros c xs ys Hxs. unfold crc32_spec at 1 3.
  rewrite (crc_pre_xor (crc32_spec c xs)) by (apply crc32_spec_range; exact Hxs).
  unfold crc32_spec. rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
  rewrite crc_fold_app. reflexivity.
Qed.

Corollary crc32_spec_nil : forall c, 0 <= c < 2 ^ 32 -> crc32_spec c [] = c.
Proof.
  intros c Hc. unfold crc32_spec. rewrite crc_fold_nil, (crc_pre_xor c Hc).
  rewrite Z.lxor_assoc, Z.lxor_nilpotent. apply Z.lxor_0_r.
Qed.

(** the raw LFSR fold is affine in its seed *)
Theorem crc_fold_affine : forall bs c,
  crc_fold c bs = Z.lxor (xtn (8 * length bs) c) (crc_fold 0 bs).
Proof.
  induction bs as [|b bs IH]; intros c.
  - cbn [length Nat.mul crc_fold fold_left xtn]. symmetry. apply Z.lxor_0_r.
  - rewrite !crc_fold_cons. rewrite (IH (crc_step c b)), (IH (crc_step 0 b)).
    unfold crc_step. rewrite Z.lxor_0_l, xtn_xor.
    cbn [length]. replace (8 * S (length bs))%nat with (8 + 8 * length bs)%nat by lia.
    rewrite (xtn_add 8 (8 * length bs) c). rewrite !xtn_xor. xor_ac.
Qed.

Theorem crc32_spec_affine : forall c bs, 0 <= c < 2 ^ 32 ->
  crc32_spec c bs = Z.lxor (xtn (8 * length bs) c) (crc32_spec 0 bs).
Proof.
  intros c bs Hc. unfold crc32_spec. rewrite (crc_pre_xor c Hc), crc_pre_0.
  rewrite (crc_fold_affine bs (Z.lxor c M32)), (crc_fold_affine bs M32).
  rewrite xtn_xor. xor_ac.
Qed.

(** assert #1 of checksum_fuzzer.c, at the level of the specifications:
    [crc32_combine_op(crc1, crc32_z(0, B), crc32_combine_gen(|B|)) = crc32_z(crc1, B)] *)
Theorem crc32_combine_op_spec : forall c bs,
  bytes bs -> 0 <= c < 2 ^ 32 -> Zlen bs < 2 ^ 29 ->
  crc32_combine_op c (crc32_spec 0 bs) (crc32_combine_gen (Zlen bs)) = crc32_spec c bs.
Proof.
  intros c bs Hbs Hc Hlen. unfold crc32_combine_op, crc32_combine_gen, crc32_combine_gen64.
  unfold Zlen in *.
  (* 1.4 (       's 1.4 edition): the length is not negative, and op = x^(8 len) is not 0, so neither new branch
     is taken *)
  rewrite (proj2 (Z.ltb_ge (Z.of_nat (length bs)) 0)) by lia.
  rewrite (proj2 (Z.eqb_neq (x2nmodp (Z.of_nat (length bs)) 3) 0))
    by (apply x2nmodp_nz; [lia | change (2 ^ (32 - 3)) with (2 ^ 29); lia]).
  rewrite (land_M32_small c Hc).
  rewrite multmodp_x2nmodp_3 by lia.
  rewrite land_M32_small by (apply crc32_spec_range; exact Hbs).
  rewrite (crc32_spec_affine c bs Hc).
  replace (Z.to_nat (8 * Z.of_nat (length bs))) with (8 * length bs)%nat by lia.
  reflexivity.
Qed.

(** and [crc32_combine] agrees with [crc32_combine_op] o [crc32_combine_gen] *)
Lemma crc32_combine_gen_op : forall c1 c2 len,
  crc32_combine c1 c2 len = crc32_combine_op c1 c2 (crc32_combine_gen len).
Proof.
  (* 1.4: crc32_combine64 is crc32_combine_op at crc32_combine_gen64, by definition *)
  intros. unfold crc32_combine, crc32_combine64, crc32_combine_gen.
  reflexivity.
Qed.
