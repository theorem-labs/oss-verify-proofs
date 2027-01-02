(* [comment removed for export]





 *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Printf_convs () := KReplay.lz_vm "##>TI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC!v878eq_ind_r!vV29Datatypes4list!vv4!sF-bool!v{>3eqb!vB@1K!tIA2!sFB!uk=3ltbC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees6Common7PrintfL<!s-%_model:dec_digits!z-82eq00C4!te&5Lists4List6concat!tck=!tc&piecesApct_d_conv!s8&K!tk;!vR>div!sC=add!sC<6moduloC!wt;3app!v279app_nil_r!v5c3Dsl8DslBytes5sdecZ!xmsconvs@!t%$_!xs/!uM&9micromega:ZM!s1';!vG%!tL$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!z`,!su35eKind!~Q=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr06!sIE7!sIE1!#5$=N02!u$D3Op203!t6E!#5R=!wJ$1!t8I5!sm<6option02!xz<8B!v|&!sH6!{K-CZ!sT$Checker_soundK!#9&@1!sxA=!sx0!sR6!|#&4find".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================= *)
(** ** digits: fuel independence, accumulator, length *)
(* ================================================================= *)
Lemma digits_aux_acc : forall fuel b dig x acc,
  Printf_model.digits_aux fuel b dig x acc = Printf_model.digits_aux fuel b dig x [] ++ acc.
Proof.
  induction fuel as [|fuel IH]; intros; cbn [Printf_model.digits_aux]; [reflexivity|].
  destruct (x =? 0); [reflexivity|]. rewrite (IH b dig (x / b) (dig (x mod b) :: acc)), (IH b dig (x / b) [dig (x mod b)]).
  rewrite <- app_assoc. reflexivity.
Qed.

Lemma digits_aux_fuel : forall f g b dig x acc, 1 < b -> 0 <= x < b ^ Z.of_nat f -> (f <= g)%nat ->
  Printf_model.digits_aux g b dig x acc = Printf_model.digits_aux f b dig x acc.
Proof.
  induction f as [|f IH]; intros g b dig x acc Hb Hx Hfg.
  - cbn [Z.of_nat Z.pow_pos Pos.iter] in Hx. rewrite Z.pow_0_r in Hx. assert (x = 0) by lia. subst x.
    destruct g; cbn [Printf_model.digits_aux]; [reflexivity|]. rewrite Z.eqb_refl. reflexivity.
  - destruct g as [|g]; [lia|]. cbn [Printf_model.digits_aux]. destruct (Z.eqb_spec x 0); [reflexivity|].
    apply IH; [lia| |lia]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx by lia.
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. lia.
Qed.

Lemma digits_aux_len : forall fuel b dig x, 1 < b -> 0 <= x ->
  (length (Printf_model.digits_aux fuel b dig x []) <= fuel)%nat.
Proof. intros. pose proof (digits_aux_length fuel b dig x []). cbn [length] in H1. lia. Qed.

(** the number of digits is exact below the fuel: x < b^len and (x > 0 -> b^(len-1) <= x) *)
Lemma digits_aux_bound : forall fuel b dig x, 1 < b -> 0 <= x < b ^ Z.of_nat fuel ->
  x < b ^ Z.of_nat (length (Printf_model.digits_aux fuel b dig x [])).
Proof.
  induction fuel as [|fuel IH]; intros b dig x Hb Hx.
  - cbn [Z.of_nat] in Hx. rewrite Z.pow_0_r in Hx. cbn. rewrite Z.pow_0_r. lia.
  - cbn [Printf_model.digits_aux]. destruct (Z.eqb_spec x 0) as [->|NZ]. { cbn. rewrite Z.pow_0_r. lia. }
    rewrite digits_aux_acc, length_app. cbn [length].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx by lia.
    assert (Hd : 0 <= x / b < b ^ Z.of_nat fuel) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    specialize (IH b dig (x / b) Hb Hd). rewrite Nat2Z.inj_add. cbn [Z.of_nat Pos.of_succ_nat]. rewrite Z.pow_add_r, Z.pow_1_r by lia.
    pose proof (Z.mul_div_le x b ltac:(lia)). pose proof (Z_div_mod_eq_full x b). pose proof (Z.mod_pos_bound x b ltac:(lia)). nia.
Qed.

(* ================================================================= *)
(** ** decimal: Printf_model.dec_digits = the kit's udecZ / sdecZ *)
(* ================================================================= *)
Lemma udigits_aux_digits : forall fuel x, 0 <= x ->
  udigits_aux x fuel = Printf_model.digits_aux fuel 10 (fun v => 48 + v) x [].
Proof.
  induction fuel as [|fuel IH]; intros x Hx; cbn [udigits_aux Printf_model.digits_aux]; [reflexivity|].
  destruct (Z.eqb_spec x 0); [reflexivity|]. rewrite digits_aux_acc. rewrite IH by (apply Z.div_pos; lia). reflexivity.
Qed.

Lemma two64_lt_10_20 : 2^64 < 10 ^ 20.
Proof. vm_compute. reflexivity. Qed.

Lemma udecZ_dec_digits : forall x, 0 <= x < 2^64 ->
  udecZ x = if x =? 0 then [48] else dec_digits x.
Proof.
  intros x Hx. unfold udecZ, dec_digits, dec_fuel. destruct (Z.eqb_spec x 0); [reflexivity|].
  rewrite udigits_aux_digits by lia. apply (digits_aux_fuel 20 24); [lia| |lia].
  change (Z.of_nat 20) with 20. pose proof two64_lt_10_20. lia.
Qed.

Lemma sdecZ_dec_digits : forall x, -2^63 <= x < 2^64 ->
  sdecZ x = if x =? 0 then [48] else if x <? 0 then 45 :: dec_digits (- x) else dec_digits x.
Proof.
  intros x Hx. unfold sdecZ. destruct (Z.ltb_spec x 0).
  - rewrite udecZ_dec_digits by lia. replace (x =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (- x =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - rewrite udecZ_dec_digits by lia. destruct (x =? 0); reflexivity.
Qed.

Lemma dec_digits_len64 : forall x, 0 <= x -> zlength (dec_digits x) <= 20.
Proof. intros. apply dec_digits_length. Qed.

(* ================================================================= *)
(** ** hexadecimal: zero-padded Printf_model.hex_digits = the kit's hex16 *)
(* ================================================================= *)
Lemma xdigit_lower : forall d, 0 <= d < 16 -> Z.lor (znth XDIGITS d) 32 = hexdigit d.
Proof.
  intros d Hd.
  assert (E : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9 \/ d = 10 \/ d = 11 \/ d = 12 \/ d = 13 \/ d = 14 \/ d = 15) by lia.
  repeat (destruct E as [->|E]; [vm_compute; reflexivity|]). subst d. vm_compute. reflexivity.
Qed.

Lemma hex_digits_lower_eq : forall fuel x acc, 0 <= x ->
  Printf_model.digits_aux fuel 16 (fun v => Z.lor (znth XDIGITS v) 32) x acc = Printf_model.digits_aux fuel 16 hexdigit x acc.
Proof.
  induction fuel as [|fuel IH]; intros x acc Hx; cbn [Printf_model.digits_aux]; [reflexivity|].
  destruct (Z.eqb_spec x 0); [reflexivity|]. rewrite xdigit_lower by (pose proof (Z.mod_pos_bound x 16 ltac:(lia)); lia).
  apply IH. apply Z.div_pos; lia.
Qed.

Lemma zrepeat_app : forall c a b, 0 <= a -> 0 <= b -> zrepeat c a ++ zrepeat c b = zrepeat c (a + b).
Proof. intros c a b Ha Hb. unfold zrepeat. rewrite <- repeat_app. f_equal. lia. Qed.
Lemma zrepeat_cons : forall c n, 0 <= n -> c :: zrepeat c n = zrepeat c (n + 1).
Proof. intros c n Hn. unfold zrepeat. rewrite Z.add_1_r, Z2Nat.inj_succ by lia. reflexivity. Qed.
Lemma zlength_zrepeat' : forall c n, 0 <= n -> zlength (zrepeat c n) = n.
Proof. intros. unfold zlength, zrepeat. rewrite repeat_length. lia. Qed.

(** k fixed digits = zero pad ++ the significant digits *)
Lemma hex_aux_digits : forall k x acc, 0 <= x < 16 ^ Z.of_nat k ->
  hex_aux k x acc = zrepeat 48 (Z.of_nat k - zlength (Printf_model.digits_aux k 16 hexdigit x [])) ++ Printf_model.digits_aux k 16 hexdigit x [] ++ acc.
Proof.
  induction k as [|k IH]; intros x acc Hx.
  - cbn. reflexivity.
  - rewrite hex_aux_step. cbn [Printf_model.digits_aux].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx by lia.
    assert (Hd : 0 <= x / 16 < 16 ^ Z.of_nat k) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite (IH (x / 16) _ Hd).
    pose proof (digits_aux_len k 16 hexdigit (x / 16) ltac:(lia) ltac:(lia)) as LEN.
    destruct (Z.eqb_spec x 0) as [->|NZ].
    + replace (0 / 16) with 0 by reflexivity.
      assert (D0 : forall f, Printf_model.digits_aux f 16 hexdigit 0 [] = []) by (intros [|f]; reflexivity).
      rewrite D0. change (zlength (@nil Z)) with 0. rewrite !Z.sub_0_r. cbn [app].
      change (hexdigit (0 mod 16)) with 48.
      replace (zrepeat 48 (Z.of_nat k) ++ 48 :: acc) with ((zrepeat 48 (Z.of_nat k) ++ zrepeat 48 1) ++ acc)
        by ((rewrite app_assoc + rewrite <- app_assoc); reflexivity).
      rewrite (zrepeat_app 48 (Z.of_nat k) 1) by lia. f_equal. f_equal. lia.
    + rewrite (digits_aux_acc k 16 hexdigit (x / 16) [hexdigit (x mod 16)]).
      unfold zlength in *. rewrite length_app. cbn [length]. rewrite Nat2Z.inj_succ, Nat2Z.inj_add.
      match goal with |- _ = _ ++ ((?D ++ [?h]) ++ ?ac) => replace ((D ++ [h]) ++ ac) with (D ++ h :: ac) by ((rewrite app_assoc + rewrite <- app_assoc); reflexivity) end.
      f_equal. f_equal. change (Z.of_nat 1) with 1. lia.
Qed.

Lemma hex16_hex_digits : forall x, 0 <= x < 2^64 ->
  hex16 x = zrepeat 48 (16 - zlength (hex_digits 32 x)) ++ hex_digits 32 x.
Proof.
  intros x Hx. unfold hex16, hex_digits. rewrite m64_mod. unfold two64. rewrite Z.mod_small by lia.
  rewrite hex_digits_lower_eq by lia.
  rewrite (hex_aux_digits 16 x []) by (change (16 ^ Z.of_nat 16) with (2^64); lia).
  rewrite app_nil_r. reflexivity.
Qed.

Lemma hex_digits_len64 : forall x, 0 <= x < 2^64 -> zlength (hex_digits 32 x) <= 16 /\ (0 < x -> 1 <= zlength (hex_digits 32 x)).
Proof.
  intros x Hx. unfold hex_digits, zlength. split.
  - pose proof (digits_aux_len 16 16 (fun v => Z.lor (znth XDIGITS v) 32) x ltac:(lia) ltac:(lia)). lia.
  - intros Hp. change 16%nat with (S 15). rewrite digits_aux_unfold.
    replace (x =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite digits_aux_acc, length_app. cbn [length]. lia.
Qed.
Lemma hex_digits_0 : forall l, hex_digits l 0 = [].
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** the directives and their piece lists *)
(* ================================================================= *)
(** the directives exactly as [vm_compute] of [parse_dir] spells them (numerals: T_UINT = 11, T_ULONG = 14,
    T_INT = 10, T_LONG = 13, T_ULLONG = 12, T_PTR = 9, ZERO_PAD = 65536), so that the lemmas below
    rewrite the terms the stepping tactic produces *)
Notation DIR_u   := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 117; d_ty := 11 |}.
Notation DIR_lu  := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 117; d_ty := 14 |}.
Notation DIR_d   := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 100; d_ty := 10 |}.
Notation DIR_ld  := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 100; d_ty := 13 |}.
Notation DIR_x16 := {| d_fl := 65536; d_w := 16; d_p := -1; d_xp := false; d_t := 120; d_ty := 12 |}.
Notation DIR_s   := {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := 9 |}.

(** %u / %lu *)
Definition udec_pieces (u : Z) : list (list Z) := if u =? 0 then [[]; [48]; []] else [[]; dec_digits u].
Definition udec_len (u : Z) : Z := if u =? 0 then 1 else zlength (dec_digits u).

Lemma udec_len_bound : forall u, 0 <= u -> 1 <= udec_len u <= 20.
Proof.
  intros u Hu. unfold udec_len. destruct (Z.eqb_spec u 0); [lia|].
  pose proof (dec_digits_pos u ltac:(lia)). pose proof (dec_digits_length u). lia.
Qed.

Lemma concat_udec_pieces : forall u, 0 <= u < 2^64 -> concat (udec_pieces u) = udecZ u.
Proof.
  intros u Hu. rewrite udecZ_dec_digits by lia. unfold udec_pieces. destruct (u =? 0); cbn; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma int_pieces_udec : forall cnt u, 0 <= cnt -> cnt + 24 <= INT_MAX -> 0 <= u ->
  int_pieces cnt 0 0 (-1) false u [] (dec_digits u) = Some (udec_pieces u, cnt + udec_len u).
Proof.
  intros cnt u Hc Hi Hu. unfold int_pieces, udec_pieces, udec_len. cbn [andb].
  destruct (Z.eqb_spec u 0) as [->|NZ].
  - cbn -[tail_pieces]. rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
    change (zlength (@nil Z)) with 0. cbn. reflexivity.
  - pose proof (dec_digits_pos u ltac:(lia)) as DP. pose proof (dec_digits_length u) as DL.
    cbn [andb]. rewrite Z.add_0_r. rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
    replace (Z.max (Z.max (-1) (zlength (dec_digits u))) (zlength (dec_digits u))) with (zlength (dec_digits u)) by lia.
    rewrite Z.leb_refl. change (zlength (@nil Z)) with 0. cbn [app]. rewrite Z.add_0_l. reflexivity.
Qed.

Lemma conv_pieces_u : forall cnt u, 0 <= cnt -> cnt + 24 <= INT_MAX -> 0 <= u < 2^32 ->
  conv_pieces cnt DIR_u (PA_u u) = Some (udec_pieces u, cnt + udec_len u).
Proof. intros cnt u Hc Hi Hu. unfold conv_pieces. cbn -[int_pieces dec_digits udec_pieces udec_len Z.add]. apply int_pieces_udec; lia. Qed.

Lemma conv_pieces_lu : forall cnt u, 0 <= cnt -> cnt + 24 <= INT_MAX -> 0 <= u < 2^64 ->
  conv_pieces cnt DIR_lu (PA_lu u) = Some (udec_pieces u, cnt + udec_len u).
Proof. intros cnt u Hc Hi Hu. unfold conv_pieces. cbn -[int_pieces dec_digits udec_pieces udec_len Z.add]. apply int_pieces_udec; lia. Qed.

(** %d / %ld: Printf_pieces' [pct_d_conv_pieces] / [pct_d_conv_len] *)
Lemma pct_d_conv_len_bound : forall v, 1 <= pct_d_conv_len v <= 21.
Proof.
  intros v. unfold pct_d_conv_len. destruct (Z.eqb_spec v 0); [lia|]. destruct (Z.ltb_spec v 0).
  - pose proof (dec_digits_pos (- v) ltac:(lia)). pose proof (dec_digits_length (- v)). lia.
  - pose proof (dec_digits_pos v ltac:(lia)). pose proof (dec_digits_length v). lia.
Qed.

Lemma concat_pct_d_pieces : forall v, -2^63 <= v < 2^63 -> concat (pct_d_conv_pieces v) = sdecZ v.
Proof.
  ltac2:(KReplay.run1z (kr_t_Printf_convs ()) [] "#$0np%1p%2p%3p'2g0000S10g000NS11g000iS12g001ES13g001bS14g002?S15g002]S16g003BS17O1O1S18Q!s@$3gS19Q!s%0!sG$!s$%S1:O1O2S1;O1S1<f0O2g004LS1=f0Q1;O2O2S1>g004hS1?g005FS1@Q10O1g005fS1AQ!s6,6FS1Bf!s0$cS1CO2S1Dg007AS1EQ10Q15Q16!s%-!t[1O1S1Fg007aS1G!sy$O3S1HQ!t108AS1If1Q1CO2Q!s|,9!sv'!s/%!uz&J!t#,Kg008^S1LQ13f!s<%3Q1Lf1O1n010!s#$20000!s41S1M!tK-:>S1N!s6/XS1OQ!wp$;3S1Pf2O1O2f0O3i201lpB0120Q1D!u9$AQ!sb,Q!s]$!uP'!s:%O1S1Qf0!uK$!sL'!u}%!s90H!sG8G!sl/RO3O3O3S1S!t0$QQ1If3!vP$S1T!se0!v^%KQ!w6-U!sG0!vM$3!s}%VQ!t$%S1W!tsCLf3O1!sU+X!w$>1O2!xO-f0Q!x_0Q!t~&!ts%VO3S1Y!t+&!w|?O3f0g00<[S1Z!vX-O2!wI6SO2Q1HO3eQ1If2!yn&!wu=!wh3!vM64!vM%[!uv&!vJE4!vJ+!u=2!v93!v$+[!z{%4!u}3O3f0Q1?!t',!vh-B!x9&!uY&G!sH6g00=5S1\!sP+!}f%!|U$S1]O2S1^!}0-g00=RS1_Q!}m$=oS1`!s`+]O2!t4,O3S1a!t[3\Q1^!sN$S1b!~,0_Q1FQ1`!sE'O2Q1aO3S1c!sh6b!sh&d!sh9b!sh+cO3S1e!sh6d!sh&f!sh9d!sh+eO3S1g!sh6f!sh&h!sh9f!sh+gO3S1i!sh6h!sh&j!sh9h!sh+iO3S1k!sh6j!sh&l!sh9j!sh+kO3S1m!sh6l!sh&n!sh9l!sh+mO3S1o!sh6n!sh&p!sh9n!sh+oO3S1q!sh6p!sh&r!sh9p!sh+qO3S1s!sh6r!sh&t!sh9r!sh+sO3S1u!sh6t!sh&v!sh9t!sh+uO3S1w!sh6v!sh&x!sh9v!sh+wO3S1y!sh6x!sh&z!sh9x!sh+yO3S1{!sh6z!sh&|!sh9z!sh+{O3S1}!sh6|!sh&~!sh9|!sh+}O3S20!sh6~!sh%21!sh9~!sh'20O3S22!sh52!#3N$S23!sh82!#3m'22O3S24!sh63!sh&5!sh93!sh+4O3S26!sG45!sG+6!#7D/101!s4~!s4~!s4f0!s43S27!w>,!#;{,!vj%Kf0!#;K%!#:Z$!wj13!#;D$!wc$!#:16!y`$!sK&!x8$8!yd9!sI,O!#9m-29!y'68!sq&:!y'98!xb+9O3S2;!sh6:!sh&<!sh9:!sh+;O3S2=!sh6<!sh&>!sh9<!sh+=O3S2?!sh6>!sh&@!sh9>!sh+?O3S2A!sh6@!sh&B!sh9@!sh+AO3S2C!sh6B!sh&D!sh9B!sh+CO3S2E!sh6D!sh&F!sh9D!sh+EO3S2G!sh6F!sh&H!sh9F!sh+GO3S2I!sh6H!sh&J!sh9H!sh+IO3S2K!sh6J!sh&L!sh9J!sh+KO3S2M!sh6L!sh&N!sh9L!sh+MO3S2O!sh6N!sh&P!sh9N!sh+OO3S2Q!sh6P!sh&R!sh9P!sh+QO3S2S!sh6R!sh&T!sh9R!sh+SO3S2U!sh6T!sh&V!sh9T!sh+UO3S2W!sh6V!sh&X!sh9V!sh+WO3S2Y!sh6X!sh&Z!sh9X!sh+YO3S2[!sh6Z!sh&\!sh9Z!sh+[O3S2]!sG4\!sG+]!#9m~!#9m~!#9m~!#9m$O3O3!#Si&!#OM,!vi%KQ27O3O2g00>OS2^Q10Q27!#8h+g00>lS2_!s>%O2O6!#OV5WO2Q1YO3e!#Mj;!#S^%!#:Z;f!#?g&`!xx7f!#?f'!#:P,!#M?52`!sl&!#M?8!sE&O2Q2aO3S2!#M?52!#M?%2!#M?82!#M?'2cO3S2!#M?52!#M?%2!#M?82!#M?'2eO3S2!#M?52!#M?%2!#M?82!#M?'2gO3S2!#M?52!#M?%2!#M?82!#M?'2iO3S2!#M?52!#M?%2!#M?82!#M?'2kO3S2!#M?52!#M?%2!#M?82!#M?'2mO3S2!#M?52!#M?%2!#M?82!#M?'2oO3S2!#M?52!#M?%2!#M?82!#M?'2qO3S2!#M?52!#M?%2!#M?82!#M?'2sO3S2!#M?52!#M?%2!#M?82!#M?'2uO3S2!#M?52!#M?%2!#M?82!#M?'2wO3S2!#M?52!#M?%2!#M?82!#M?'2yO3S2!#M?52!#M?%2!#M?82!#M?'2{O3S2!#M?52!#M?%2!#M?82!#M?'2}O3S3!#M?52!#M?%3!#M?82!#M?'30O3S3!#M?53!#GC%3!#M?83!#G?'32O3S3!#M?53!#4V%3!#M?83!#4W'34O3S3!#M?33!#M?'3!#M?~!#M?~!#M?~!#M?&3!#M?6f!y&2f4!wJ&!#9J:4!wr&!#Ly7!sD&O!#9J-3!#Lt53!#Lt%3!#Lt83!#Lt'39O3S3!#Lt53!#Lt%3!#Lt83!#Lt'3;O3S3!#Lt53!#Lt%3!#Lt83!#Lt'3=O3S3!#Lt53!#Lt%3!#Lt83!#Lt'3?O3S3!#Lt53!#Lt%3!#Lt83!#Lt'3AO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3CO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3EO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3GO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3IO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3KO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3MO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3OO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3QO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3SO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3UO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3WO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3YO3S3!#Lt53!#Lt%3!#Lt83!#Lt'3[O3S3!#Lt33!#Lt'3!#Lt~!#Lt~!#Lt~!#Lt'!#Lr437O2Q!#Lb$3!#Lb,Q!#L]$3!#L]:XO2!#v[%O3ei211bn0112101!tU%pB2121!s:7!ss6Pf1O1O2Q1MO3eg00?Jf1O1g00@]f1!sH$Gg00BCS3^O1Q1@Q3^!sE$BoQ10f1O2g00CM!sy$g00Ckg00DOS3_!s8'E:S3`g00EYS3aQ3ag00F9S3bg00FYS3cQ!sQ&Q3`Q!sG$Q!sB$G=S3d!sB;aS3e!#u-$HL!s-&oS3f!s1%IR!u+$8O2S3gg00J5S3hQ1:!#<P$i!u#$JSg00K:!sO$7O2S3jO4g00K]S3kO7S3lQ!tK9Q!tF$Q3jg00L=S3mQ3iO4Q3kO7O7g00LdQ3aO1Q!uM9Q!s~EQ3mQ!u?$Q3gQ3h!$&e06!$%j+!$%g'3nO1O3!tR+O8g00MF!t2,b!uf$Mhf0f2!z9$Ag00NZS3oO!#|T$Ag00O:f0f!}w$oO3dg00O!tQ$1Cf!t&$i224__ff!yZ$2i238__varmap!s8$3i245__wit!s5$4i254__x1!{V$5!so$>Q11Q12Q1<f!z&$=f1Q14Q18Q15Q!u9$2O2O2pB1000pB1125f0f2f1O2i267__arith!t,$6O2O6i272Hv!t/$7i281!s1%8o").
Qed.

Lemma conv_pieces_d' : forall cnt v, 0 <= cnt -> cnt + 24 <= INT_MAX -> -2^31 <= v < 2^31 ->
  conv_pieces cnt DIR_d (PA_i v) = Some (pct_d_conv_pieces v, cnt + pct_d_conv_len v).
Proof. intros. apply conv_pieces_d; assumption. Qed.

Lemma conv_pieces_ld : forall cnt v, 0 <= cnt -> cnt + 24 <= INT_MAX -> -2^63 <= v < 2^63 ->
  conv_pieces cnt DIR_ld (PA_li v) = Some (pct_d_conv_pieces v, cnt + pct_d_conv_len v).
Proof.
  intros cnt v Hc Hi Hv.
  unfold conv_pieces, pct_d_conv_pieces, pct_d_conv_len, int_pieces.
  destruct (Z.eq_dec v 0) as [->|NZ].
  - cbv -[tail_pieces].
    rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
    change (zlength (@nil Z)) with 0. cbn. reflexivity.
  - destruct (Z.lt_ge_cases v 0) as [NEG|POS].
    + replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      assert (M1 : v mod 2^64 = v + 2^64) by (Z.div_mod_to_equations; nia).
      rewrite M1.
      replace (9223372036854775807 <? v + 2^64) with true by (symmetry; apply Z.ltb_lt; lia).
      replace ((- (v + 2^64)) mod 2^64) with (- v) by (Z.div_mod_to_equations; nia).
      replace (- v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      pose proof (dec_digits_pos (- v) ltac:(lia)) as DP. pose proof (dec_digits_length (- v)) as DL.
      rewrite Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength [45]) with 1; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits (- v)))) (zlength (dec_digits (- v)))) with (zlength (dec_digits (- v))) by lia.
      rewrite Z.leb_refl. change (zlength [45]) with 1. cbn [app]. reflexivity.
    + replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      rewrite (Z.mod_small v (2^64)) by lia.
      replace (9223372036854775807 <? v) with false by (symmetry; apply Z.ltb_ge; lia).
      change (0 =? 0) with true. cbv beta iota zeta.
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota zeta.
      pose proof (dec_digits_pos v ltac:(lia)) as DP. pose proof (dec_digits_length v) as DL.
      rewrite ?Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits v))) (zlength (dec_digits v))) with (zlength (dec_digits v)) by lia.
      rewrite Z.leb_refl. change (zlength (@nil Z)) with 0. cbn [app]. rewrite ?Z.add_0_l. reflexivity.
Qed.

(** %016llx *)
Definition x16_pieces (u : Z) : list (list Z) :=
  let body := hex_digits 32 u in
  let n := zlength body + (if u =? 0 then 1 else 0) in
  [[]] ++ (if 16 <=? n then [] else [zrepeat 48 (16 - n)]) ++ (if u =? 0 then [[48]] else []) ++ [body].

Lemma concat_x16_pieces : forall u, 0 <= u < 2^64 -> concat (x16_pieces u) = hex16 u.
Proof.
  intros u Hu. rewrite hex16_hex_digits by lia. unfold x16_pieces. destruct (hex_digits_len64 u Hu) as [L16 L1].
  destruct (Z.eqb_spec u 0) as [->|NZ].
  - rewrite hex_digits_0. change (zlength (@nil Z)) with 0. cbn. reflexivity.
  - specialize (L1 ltac:(lia)). rewrite Z.add_0_r.
    destruct (Z.leb_spec 16 (zlength (hex_digits 32 u))) as [LE|GT].
    + replace (16 - zlength (hex_digits 32 u)) with 0 by lia. cbn. rewrite app_nil_r. reflexivity.
    + cbn. rewrite app_nil_r. reflexivity.
Qed.

(** [tail_pieces] with the 0 flag and width 16 (no precision): left zero pad to 16 *)
Lemma tail_pieces_zpad16 : forall cnt p body,
  0 <= cnt -> cnt + 24 <= INT_MAX -> 0 <= p <= 16 -> zlength body <= p ->
  tail_pieces cnt ZERO_PAD 16 p [] body =
    Some ([[]] ++ (if 16 <=? p then [] else [zrepeat 48 (16 - p)]) ++ (if p <=? zlength body then [] else [zrepeat 48 (p - zlength body)]) ++ [body], cnt + 16).
Proof.
  intros cnt p body Hc Hi Hp Hb. pose proof (zlength_nonneg' body) as B0.
  unfold tail_pieces. change (zlength (@nil Z)) with 0.
  replace (Z.max p (zlength body)) with p by lia.
  replace (INT_MAX - 0 <? p) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
  replace (Z.max 16 (0 + p)) with 16 by lia.
  replace (INT_MAX - cnt <? 16) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold pad_pieces. rewrite Z.add_0_l.
  change (Z.land ZERO_PAD (Z.lor LEFT_ADJ ZERO_PAD) =? 0) with false.
  change (Z.lxor ZERO_PAD ZERO_PAD) with 0. change (Z.land 0 (Z.lor LEFT_ADJ ZERO_PAD) =? 0) with true.
  change (Z.lxor ZERO_PAD LEFT_ADJ) with 73728. change (Z.land 73728 (Z.lor LEFT_ADJ ZERO_PAD) =? 0) with false.
  cbn [negb orb].
  destruct (Z.leb_spec 16 p) as [LE|GT]; [|replace (256 <=? 16 - p) with false by (symmetry; apply Z.leb_gt; lia)];
  destruct (Z.leb_spec p (zlength body)) as [LE'|GT']; try replace (256 <=? p - zlength body) with false by (symmetry; apply Z.leb_gt; lia);
  cbn [app]; reflexivity.
Qed.

Lemma conv_pieces_x16 : forall cnt u, 0 <= cnt -> cnt + 24 <= INT_MAX -> 0 <= u < 2^64 ->
  conv_pieces cnt DIR_x16 (PA_lu u) = Some (x16_pieces u, cnt + 16).
Proof.
  intros cnt u Hc Hi Hu. destruct (hex_digits_len64 u Hu) as [L16 L1]. pose proof (zlength_nonneg' (hex_digits 32 u)) as L0.
  unfold conv_pieces, int_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  change (Z.land 65536 LEFT_ADJ =? 0) with true. cbv iota.
  change (negb ((12 =? T_ULONG) || (12 =? T_ULLONG))) with false. cbv iota.
  change (120 =? 117) with false. change (negb ((120 =? 120) || (120 =? 88))) with false. cbv iota.
  change (Z.land 65536 ALT_FORM =? 0) with true. cbn [negb andb]. rewrite Bool.andb_false_r. cbv iota.
  change (Z.land 120 32) with 32. change (false && (-1 <? 0))%bool with false. cbv iota.
  replace ((u =? 0) && (-1 =? 0))%bool with false by (rewrite Bool.andb_comm; reflexivity).
  replace (negb (u =? 0) && false)%bool with false by (rewrite Bool.andb_comm; reflexivity). cbv iota.
  unfold x16_pieces. cbv zeta.
  destruct (Z.eqb_spec u 0) as [->|NZ].
  - rewrite hex_digits_0. change (zlength (@nil Z)) with 0. change (Z.max (-1) (0 + 1)) with 1. change 65536 with ZERO_PAD.
    rewrite tail_pieces_zpad16 by (try change (zlength (@nil Z)) with 0; lia). change (zlength (@nil Z)) with 0. reflexivity.
  - specialize (L1 ltac:(lia)). rewrite Z.add_0_r.
    replace (Z.max (-1) (zlength (hex_digits 32 u))) with (zlength (hex_digits 32 u)) by lia. change 65536 with ZERO_PAD.
    rewrite tail_pieces_zpad16 by lia. rewrite Z.leb_refl. reflexivity.
Qed.

(** %0<W>lx / %0<W>llx / %0<W>x for any width 1 <= W <= 32 (dsl.c: %08lx, %02x; the VM: %016llx) *)
Lemma tail_pieces_zpadW : forall W cnt p body,
  1 <= W <= 32 -> 0 <= cnt -> cnt + 40 <= INT_MAX -> 0 <= p <= 24 -> zlength body <= p ->
  tail_pieces cnt ZERO_PAD W p [] body =
    Some ([[]] ++ (if W <=? p then [] else [zrepeat 48 (W - p)]) ++ (if p <=? zlength body then [] else [zrepeat 48 (p - zlength body)]) ++ [body], cnt + Z.max W p).
Proof.
  intros W cnt p body HW Hc Hi Hp Hb. pose proof (zlength_nonneg' body) as B0.
  unfold tail_pieces. change (zlength (@nil Z)) with 0.
  replace (Z.max p (zlength body)) with p by lia.
  replace (INT_MAX - 0 <? p) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
  rewrite Z.add_0_l.
  replace (INT_MAX - cnt <? Z.max W p) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold pad_pieces.
  change (Z.land ZERO_PAD (Z.lor LEFT_ADJ ZERO_PAD) =? 0) with false.
  change (Z.lxor ZERO_PAD ZERO_PAD) with 0. change (Z.land 0 (Z.lor LEFT_ADJ ZERO_PAD) =? 0) with true.
  change (Z.lxor ZERO_PAD LEFT_ADJ) with 73728. change (Z.land 73728 (Z.lor LEFT_ADJ ZERO_PAD) =? 0) with false.
  cbn [negb orb].
  destruct (Z.leb_spec W p) as [LE|GT].
  - replace (Z.max W p) with p by lia. rewrite Z.leb_refl.
    destruct (Z.leb_spec p (zlength body)) as [LE'|GT']; try replace (256 <=? p - zlength body) with false by (symmetry; apply Z.leb_gt; lia); cbn [app]; reflexivity.
  - replace (Z.max W p) with W by lia. replace (W <=? p) with false by (symmetry; apply Z.leb_gt; lia).
    replace (256 <=? W - p) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (Z.leb_spec p (zlength body)) as [LE'|GT']; try replace (256 <=? p - zlength body) with false by (symmetry; apply Z.leb_gt; lia); cbn [app]; reflexivity.
Qed.

Definition x0w_pieces (W u : Z) : list (list Z) :=
  let body := hex_digits 32 u in
  let n := zlength body + (if u =? 0 then 1 else 0) in
  [[]] ++ (if W <=? n then [] else [zrepeat 48 (W - n)]) ++ (if u =? 0 then [[48]] else []) ++ [body].

Lemma conv_pieces_x0w_lu : forall W ty cnt u, (ty = 14 \/ ty = 12) -> 1 <= W <= 32 -> 0 <= cnt -> cnt + 40 <= INT_MAX -> 0 <= u < 2^64 ->
  conv_pieces cnt {| d_fl := 65536; d_w := W; d_p := -1; d_xp := false; d_t := 120; d_ty := ty |} (PA_lu u)
  = Some (x0w_pieces W u, cnt + Z.max W (zlength (hex_digits 32 u) + (if u =? 0 then 1 else 0))).
Proof.
  intros W ty cnt u Hty HW Hc Hi Hu. destruct (hex_digits_len64 u Hu) as [L16 L1]. pose proof (zlength_nonneg' (hex_digits 32 u)) as L0.
  unfold conv_pieces, int_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  change (Z.land 65536 LEFT_ADJ =? 0) with true. cbv iota.
  replace (negb ((ty =? T_ULONG) || (ty =? T_ULLONG))) with false by (unfold T_ULONG, T_ULLONG; destruct Hty as [-> | ->]; reflexivity). cbv iota.
  change (120 =? 117) with false. change (negb ((120 =? 120) || (120 =? 88))) with false. cbv iota.
  change (Z.land 65536 ALT_FORM =? 0) with true. cbn [negb andb]. rewrite Bool.andb_false_r. cbv iota.
  change (Z.land 120 32) with 32. change (false && (-1 <? 0))%bool with false. cbv iota.
  replace ((u =? 0) && (-1 =? 0))%bool with false by (rewrite Bool.andb_comm; reflexivity).
  unfold x0w_pieces. cbv zeta. change 65536 with ZERO_PAD.
  destruct (Z.eqb_spec u 0) as [->|NZ].
  - rewrite hex_digits_0. change (zlength (@nil Z)) with 0. change (Z.max (-1) (0 + 1)) with 1. change (0 + 1) with 1.
    rewrite tail_pieces_zpadW by (try change (zlength (@nil Z)) with 0; lia). change (zlength (@nil Z)) with 0. reflexivity.
  - specialize (L1 ltac:(lia)). rewrite Z.add_0_r.
    replace (Z.max (-1) (zlength (hex_digits 32 u))) with (zlength (hex_digits 32 u)) by lia.
    rewrite tail_pieces_zpadW by lia. rewrite Z.leb_refl. reflexivity.
Qed.

Lemma conv_pieces_x0w_u : forall W cnt u, 1 <= W <= 32 -> 0 <= cnt -> cnt + 40 <= INT_MAX -> 0 <= u < 2^32 ->
  conv_pieces cnt {| d_fl := 65536; d_w := W; d_p := -1; d_xp := false; d_t := 120; d_ty := 11 |} (PA_u u)
  = Some (x0w_pieces W u, cnt + Z.max W (zlength (hex_digits 32 u) + (if u =? 0 then 1 else 0))).
Proof.
  intros W cnt u HW Hc Hi Hu. destruct (hex_digits_len64 u ltac:(lia)) as [L16 L1]. pose proof (zlength_nonneg' (hex_digits 32 u)) as L0.
  unfold conv_pieces, int_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty].
  change (Z.land 65536 LEFT_ADJ =? 0) with true. cbv iota.
  change (negb (11 =? T_UINT)) with false. cbv iota.
  change (120 =? 117) with false. cbv iota.
  change (Z.land 65536 ALT_FORM =? 0) with true. cbn [negb andb]. rewrite Bool.andb_false_r. cbv iota.
  change (Z.land 120 32) with 32. change (false && (-1 <? 0))%bool with false. cbv iota.
  replace ((u =? 0) && (-1 =? 0))%bool with false by (rewrite Bool.andb_comm; reflexivity).
  unfold x0w_pieces. cbv zeta. change 65536 with ZERO_PAD.
  destruct (Z.eqb_spec u 0) as [->|NZ].
  - rewrite hex_digits_0. change (zlength (@nil Z)) with 0. change (Z.max (-1) (0 + 1)) with 1. change (0 + 1) with 1.
    rewrite tail_pieces_zpadW by (try change (zlength (@nil Z)) with 0; lia). change (zlength (@nil Z)) with 0. reflexivity.
  - specialize (L1 ltac:(lia)). rewrite Z.add_0_r.
    replace (Z.max (-1) (zlength (hex_digits 32 u))) with (zlength (hex_digits 32 u)) by lia.
    rewrite tail_pieces_zpadW by lia. rewrite Z.leb_refl. reflexivity.
Qed.

(** the two dsl.c widths with their exact counts (8 digits at least; %02x of a byte: exactly 2) *)
Lemma hex_digits_len_lt : forall k x, 0 <= x < 16 ^ Z.of_nat k -> (k <= 16)%nat -> zlength (hex_digits 32 x) <= Z.of_nat k.
Proof.
  intros k x Hx Hk. unfold hex_digits, zlength. rewrite hex_digits_lower_eq by lia.
  rewrite (digits_aux_fuel k 16) by (first [lia | exact Hx | exact Hk]).
  pose proof (digits_aux_len k 16 hexdigit x ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma conv_pieces_x8 : forall cnt u, 0 <= cnt -> cnt + 40 <= INT_MAX -> 0 <= u < 2^64 ->
  conv_pieces cnt {| d_fl := 65536; d_w := 8; d_p := -1; d_xp := false; d_t := 120; d_ty := 14 |} (PA_lu u)
  = Some (x0w_pieces 8 u, cnt + Z.max 8 (zlength (hex_digits 32 u))).
Proof.
  intros cnt u Hc Hi Hu. rewrite conv_pieces_x0w_lu by lia. do 2 f_equal.
  destruct (Z.eqb_spec u 0) as [->|NZ]; [rewrite hex_digits_0; reflexivity | rewrite Z.add_0_r; reflexivity].
Qed.

Lemma conv_pieces_x2 : forall cnt u, 0 <= cnt -> cnt + 40 <= INT_MAX -> 0 <= u < 256 ->
  conv_pieces cnt {| d_fl := 65536; d_w := 2; d_p := -1; d_xp := false; d_t := 120; d_ty := 11 |} (PA_u u)
  = Some (x0w_pieces 2 u, cnt + 2).
Proof.
  intros cnt u Hc Hi Hu. rewrite conv_pieces_x0w_u by lia. do 2 f_equal.
  pose proof (hex_digits_len_lt 2 u ltac:(change (16 ^ Z.of_nat 2) with 256; lia) ltac:(lia)) as L2. change (Z.of_nat 2) with 2 in L2.
  destruct (Z.eqb_spec u 0) as [->|NZ]; [rewrite hex_digits_0; reflexivity | lia].
Qed.

(** %s (re-export under the DIR name) *)
Lemma conv_pieces_s' : forall cnt s, 0 <= cnt -> zlength s < INT_MAX - cnt ->
  conv_pieces cnt DIR_s (PA_s s) = Some ([[]; s], cnt + zlength s).
Proof. intros. apply conv_pieces_s; assumption. Qed.

(* ================================================================= *)
(** ** stepping [printf_pieces_loop] over a concrete format with symbolic arguments *)
(* ================================================================= *)
Lemma ppl_nul : forall fuel s args cnt, printf_pieces_loop (S fuel) (0 :: s) args cnt = Some ([], cnt).
Proof. reflexivity. Qed.

(** [lit] is a maximal literal run: no NUL / '%' inside, and what follows starts the next item *)
Definition lit_ok (lit rest : list Z) : bool :=
  negb (match lit with [] => true | _ => false end)
  && forallb (fun c => negb ((c =? 0) || (c =? 37))) lit
  && match rest with
     | [] => false
     | c1 :: s2 => ((c1 =? 0) || (c1 =? 37)) && negb ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)
     end.

Lemma lit_run_app : forall lit rest, forallb (fun c => negb ((c =? 0) || (c =? 37))) lit = true ->
  match rest with [] => True | c1 :: _ => ((c1 =? 0) || (c1 =? 37)) = true end ->
  lit_run (lit ++ rest) = lit.
Proof.
  induction lit as [|c lit IH]; intros rest HF HR.
  - cbn [app]. destruct rest as [|c1 r]; [reflexivity|]. cbn [lit_run]. rewrite HR. reflexivity.
  - cbn [forallb] in HF. apply andb_prop in HF. destruct HF as [Hc HF]. cbn [app lit_run].
    destruct ((c =? 0) || (c =? 37))%bool; [discriminate|]. f_equal. apply IH; assumption.
Qed.

Lemma ppl_lit : forall fuel lit rest args cnt,
  lit_ok lit rest = true -> 0 <= cnt -> cnt + zlength lit <= INT_MAX ->
  printf_pieces_loop (S fuel) (lit ++ rest) args cnt =
    match printf_pieces_loop fuel rest args (cnt + zlength lit) with Some (ps, r) => Some (lit :: ps, r) | None => None end.
Proof.
  intros fuel lit rest args cnt OK Hc Hl. unfold lit_ok in OK.
  apply andb_prop in OK. destruct OK as [OK HR]. apply andb_prop in OK. destruct OK as [NE HF].
  destruct lit as [|c lit']; [discriminate|]. clear NE.
  destruct rest as [|c1 s2]; [discriminate|]. apply andb_prop in HR. destruct HR as [HR1 HR2].
  rewrite ppl_unfold. cbn [app].
  cbn [forallb] in HF. apply andb_prop in HF. destruct HF as [Hc0 HF'].
  replace (c =? 0) with false by (destruct (c =? 0); [discriminate|reflexivity]).
  cbv zeta. change (c :: lit' ++ c1 :: s2) with ((c :: lit') ++ (c1 :: s2)).
  rewrite (lit_run_app (c :: lit') (c1 :: s2)) by (first [cbn [forallb]; rewrite Hc0, HF'; reflexivity | exact HR1]).
  rewrite skipn_app, skipn_all, Nat.sub_diag by lia. cbn [skipn app].
  apply negb_true_iff in HR2. rewrite HR2.
  replace (0 <? zlength (c :: lit')) with true by (symmetry; apply Z.ltb_lt; unfold zlength; cbn [length]; lia).
  replace (INT_MAX - cnt <? zlength (c :: lit')) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma ppl_conv : forall fuel s2 d s3 a args cnt,
  parse_dir s2 = Some (d, s3) -> match s2 with [] => false | c2 :: _ => negb (c2 =? 37) end = true ->
  printf_pieces_loop (S fuel) (37 :: s2) (a :: args) cnt =
    match conv_pieces cnt d a with
    | Some (ps1, cnt') => match printf_pieces_loop fuel s3 args cnt' with Some (ps, r) => Some ([] :: ps1 ++ ps, r) | None => None end
    | None => None
    end.
Proof.
  intros fuel s2 d s3 a args cnt PD H2. rewrite ppl_unfold. change (37 =? 0) with false. cbv iota zeta.
  change (lit_run (37 :: s2)) with (@nil Z). cbn [Datatypes.length skipn zlength Z.of_nat Z.ltb].
  change (37 =? 37) with true. destruct s2 as [|c2 s2']; [discriminate|]. apply negb_true_iff in H2. rewrite H2. cbn [andb].
  rewrite PD. destruct (conv_pieces cnt d a) as [[ps1 cnt']|]; [|reflexivity].
  destruct (printf_pieces_loop fuel s3 args cnt') as [[ps r]|]; reflexivity.
Qed.

(** Ltac kit.  Goal shape: [printf_pieces_loop (S f) S ARGS CNT = ?RHS] or any goal containing such a
    subterm with S a CLOSED list (never [vm_compute] a goal mentioning the symbolic arguments: the
    digit functions unfold exponentially); [pp_lit] rewrites a leading literal run, [pp_conv LEMMA] a leading
    directive with the conversion lemma LEMMA (conv_pieces_u / _lu / _d' / _ld / _x16 / _s'), [pp_nul]
    the final NUL.  The count stays symbolic; side conditions go to [lia] (give it the *_bound facts). *)
Ltac pp_lit :=
  match goal with |- context [printf_pieces_loop (S ?f) ?s ?args ?cnt] =>
    let lit := eval vm_compute in (lit_run s) in
    let rest := eval vm_compute in (skipn (Datatypes.length (lit_run s)) s) in
    let n := eval vm_compute in (zlength lit) in
    change (printf_pieces_loop (S f) s args cnt) with (printf_pieces_loop (S f) (lit ++ rest) args cnt);
    rewrite (ppl_lit f lit rest args cnt)
      by (lazymatch goal with |- lit_ok _ _ = true => vm_compute; reflexivity | |- _ => change (zlength lit) with n; unfold INT_MAX in *; lia end);
    change (zlength lit) with n
  end.
Ltac pp_conv L :=
  match goal with |- context [printf_pieces_loop (S ?f) (37 :: ?s2) (?a :: ?args) ?cnt] =>
    lazymatch eval vm_compute in (parse_dir s2) with Some (?d, ?s3) =>
      rewrite (ppl_conv f s2 d s3 a args cnt) by (vm_compute; reflexivity);
      rewrite (L cnt) by (unfold INT_MAX in *; lia)
    end
  end.
Ltac pp_nul :=
  match goal with |- context [printf_pieces_loop (S ?f) (0 :: ?s) ?args ?cnt] => rewrite (ppl_nul f s args cnt) end.

(** smoke test: "allocs n=%u\n" with a symbolic u *)
Example pp_allocs_ex : forall u, 0 <= u < 2^32 ->
  exists r, printf_pieces (str "allocs n=%u" ++ [10; 0]) [PA_u u] = Some ([str "allocs n="; []] ++ udec_pieces u ++ [[10]], r).
Proof.
  intros u Hu. pose proof (udec_len_bound u ltac:(lia)).
  unfold printf_pieces. match goal with |- context [Datatypes.length ?l] => let n := eval vm_compute in (Datatypes.length l) in change (Datatypes.length l) with n end.
  pp_lit. pp_conv conv_pieces_u. pp_lit. pp_nul.
  eexists. cbn [app]. unfold udec_pieces. destruct (u =? 0); reflexivity.
Qed.
