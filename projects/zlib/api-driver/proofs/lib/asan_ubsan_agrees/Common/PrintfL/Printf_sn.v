(* [comment removed for export]













 *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

(* ================================================================= *)
(** ** The abstract memory sink *)
(* ================================================================= *)
Definition OUT_sn (bs : list Z) : M (list Z) unit := mupd (fun o => o ++ bs).
Definition OUTFP_sn (y w p fl t : Z) : M (list Z) Z := munr.

(* ================================================================= *)
(** ** Computation rules *)
(* ================================================================= *)
Lemma zlength_app : forall {A} (a b : list A), zlength (a ++ b) = zlength a + zlength b.
Proof. intros. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_nil : zlength (@nil Z) = 0.
Proof. reflexivity. Qed.
Lemma zlength_concat_cons : forall {A} (p : list A) ps, zlength (concat (p :: ps)) = zlength p + zlength (concat ps).
Proof. intros. cbn [concat]. apply zlength_app. Qed.
Lemma zlength_concat_app : forall {A} (ps qs : list (list A)), zlength (concat (ps ++ qs)) = zlength (concat ps) + zlength (concat qs).
Proof. intros. rewrite concat_app. apply zlength_app. Qed.
Lemma zlength_nonneg : forall {A} (l : list A), 0 <= zlength l.
Proof. intros. unfold zlength. lia. Qed.
Lemma zlength_zrepeat : forall c n, 0 <= n -> zlength (zrepeat c n) = n.
Proof. intros c n Hn. unfold zlength, zrepeat. rewrite repeat_length. lia. Qed.

Lemma mbind_eq : forall {St A B} (m : M St A) (f : A -> M St B) s a s',
  m s = ITree.Ret (Ok (a, s')) -> mbind m f s = f a s'.
Proof. intros St A B m f s a s' H. unfold mbind, ebind. rewrite H. reflexivity. Qed.
Lemma mbind_mbind_eq : forall {St A B C} (m : M St A) (f : A -> M St B) (g : B -> M St C) s a s',
  m s = ITree.Ret (Ok (a, s')) -> mbind (mbind m f) g s = mbind (f a) g s'.
Proof. intros St A B C m f g s a s' H. unfold mbind, ebind. rewrite H. reflexivity. Qed.

Lemma OUT_sn_eq : forall bs o, OUT_sn bs o = ITree.Ret (Ok (tt, o ++ bs)).
Proof. intros. reflexivity. Qed.

Lemma mpad_sn_eq : forall c w l fl o ps,
  pad_pieces c w l fl = Some ps ->
  mpad OUT_sn c w l fl o = ITree.Ret (Ok (tt, o ++ concat ps)).
Proof.
  intros c w l fl o ps P. unfold mpad, pad_pieces in *.
  destruct (negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l))%bool.
  - inversion P; subst. cbn [concat]. rewrite app_nil_r. reflexivity.
  - destruct (256 <=? w - l); [discriminate|]. inversion P; subst. cbn [concat]. rewrite app_nil_r. apply OUT_sn_eq.
Qed.

(** peel the head action of [mbind (a ;;; rest) k s] / [mbind a k s] given its equation *)
Ltac msn E := first [ rewrite (mbind_mbind_eq _ _ _ _ _ _ E) | rewrite (mbind_eq _ _ _ _ _ E) ]; cbv beta.

Lemma conv_tail_sn : forall cnt fl w p prefix body (k : Z -> M (list Z) Z) o ps r,
  tail_pieces cnt fl w p prefix body = Some (ps, r) ->
  mbind (conv_tail OUT_sn cnt fl w p prefix body) k o = k r (o ++ concat ps).
Proof.
  intros cnt fl w p prefix body k o ps r T. unfold conv_tail, tail_pieces in *. cbv zeta in T. cbv zeta.
  destruct (INT_MAX - zlength prefix <? Z.max p (zlength body)); [discriminate|].
  destruct (INT_MAX - cnt <? Z.max w (zlength prefix + Z.max p (zlength body))); [discriminate|].
  destruct (pad_pieces 32 _ _ fl) as [p1|] eqn:P1; [|discriminate].
  destruct (pad_pieces 48 _ _ (Z.lxor fl ZERO_PAD)) as [p2|] eqn:P2; [|discriminate].
  destruct (pad_pieces 48 _ _ 0) as [p3|] eqn:P3; [|discriminate].
  destruct (pad_pieces 32 _ _ (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:P4; [|discriminate].
  inversion T; subst. clear T.
  pose proof (mpad_sn_eq _ _ _ _ o _ P1) as E1. msn E1.
  pose proof (OUT_sn_eq prefix (o ++ concat p1)) as E2. msn E2.
  pose proof (mpad_sn_eq _ _ _ _ ((o ++ concat p1) ++ prefix) _ P2) as E3. msn E3.
  pose proof (mpad_sn_eq _ _ _ _ (((o ++ concat p1) ++ prefix) ++ concat p2) _ P3) as E4. msn E4.
  pose proof (OUT_sn_eq body ((((o ++ concat p1) ++ prefix) ++ concat p2) ++ concat p3)) as E5. msn E5.
  pose proof (mpad_sn_eq _ _ _ _ (((((o ++ concat p1) ++ prefix) ++ concat p2) ++ concat p3) ++ body) _ P4) as E6. msn E6.
  rewrite mbind_mret. rewrite ?concat_app. cbn [concat]. rewrite ?concat_app. cbn [concat]. rewrite ?app_nil_r, <- ?app_assoc. reflexivity.
Qed.

Lemma conv_int_sn : forall cnt fl w p xp argi prefix body (k : Z -> M (list Z) Z) o ps r,
  int_pieces cnt fl w p xp argi prefix body = Some (ps, r) ->
  mbind (conv_int OUT_sn cnt fl w p xp argi prefix body) k o = k r (o ++ concat ps).
Proof.
  intros cnt fl w p xp argi prefix body k o ps r T. unfold conv_int, int_pieces in *.
  destruct (xp && (p <? 0))%bool; [discriminate|]. cbv zeta in T. cbv zeta.
  destruct ((argi =? 0) && (p =? 0))%bool; eapply conv_tail_sn; eassumption.
Qed.

Lemma conv_sn : forall cnt d a (k : Z -> M (list Z) Z) o ps r,
  conv_pieces cnt d a = Some (ps, r) ->
  mbind (conv OUT_sn OUTFP_sn cnt d a) k o = k r (o ++ concat ps).
Proof.
  intros cnt d a k o ps r T. unfold conv, conv_pieces in *. cbv zeta in T. cbv zeta.
  destruct a as [s|i|u|dd|i|u].
  - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
    destruct ((d_p d <? 0) && (INT_MAX <=? zlength s))%bool; [discriminate|].
    eapply conv_tail_sn; eassumption.
  - destruct (negb (d_ty d =? T_INT)); [discriminate|].
    destruct (INTMAX_MAX <? i mod 2 ^ 64);
      [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
      eapply conv_int_sn; eassumption.
  - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
    destruct (d_t d =? 117); eapply conv_int_sn; eassumption.
  - discriminate.
  - destruct (negb ((d_ty d =? T_LONG) || (d_ty d =? T_LLONG))); [discriminate|].
    destruct (negb ((d_t d =? 100) || (d_t d =? 105))); [discriminate|].
    destruct (INTMAX_MAX <? i mod 2 ^ 64);
      [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
      eapply conv_int_sn; eassumption.
  - destruct (negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG))); [discriminate|].
    destruct (d_t d =? 117); [eapply conv_int_sn; eassumption|].
    destruct (negb ((d_t d =? 120) || (d_t d =? 88))); [discriminate|].
    eapply conv_int_sn; eassumption.
Qed.

Lemma printf_loop_sn : forall fuel s args cnt o ps r,
  printf_pieces_loop fuel s args cnt = Some (ps, r) ->
  printf_loop OUT_sn OUTFP_sn fuel s args cnt o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt o ps r P; [discriminate|].
  cbn [printf_pieces_loop] in P. cbn [printf_loop].
  destruct s as [|c s1]; [discriminate|].
  destruct (c =? 0). { inversion P; subst. cbn [concat]. rewrite app_nil_r. reflexivity. }
  cbv zeta in P. cbv zeta. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
  destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
  destruct (0 <? zlength lit).
  - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
    destruct (printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
    inversion P; subst. clear P.
    pose proof (OUT_sn_eq lit o) as E1. msn E1.
    rewrite (IH _ _ _ _ _ _ R). cbn [concat]. rewrite <- ?app_assoc. reflexivity.
  - destruct (parse_dir s2) as [[d s3]|]; [|discriminate]. destruct args as [|a args']; [discriminate|].
    destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
    destruct (printf_pieces_loop fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
    inversion P; subst. clear P.
    pose proof (OUT_sn_eq [] o) as E1. msn E1. rewrite app_nil_r.
    rewrite (conv_sn _ _ _ _ _ _ _ C).
    rewrite (IH _ _ _ _ _ _ R). cbn [concat]. rewrite ?concat_app. rewrite <- ?app_assoc. reflexivity.
Qed.

Theorem printf_model_sn : forall fmt args ps r o,
  printf_pieces fmt args = Some (ps, r) ->
  printf_model OUT_sn OUTFP_sn fmt args o = ITree.Ret (Ok (r, o ++ concat ps)).
Proof. intros fmt args ps r o P. unfold printf_model, printf_pieces in *. exact (printf_loop_sn _ _ _ _ o _ _ P). Qed.

(* ================================================================= *)
(** ** The count returned is the number of bytes appended (from count 0) *)
(* ================================================================= *)
Lemma land_lxor_distr_l : forall a b c, Z.land (Z.lxor a b) c = Z.lxor (Z.land a c) (Z.land b c).
Proof.
  intros a b c. apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.lxor_spec, !Z.land_spec.
  destruct (Z.testbit a n), (Z.testbit b n), (Z.testbit c n); reflexivity.
Qed.
Lemma land_bit_cases : forall x n, 0 <= n -> Z.land x (2^n) = 0 \/ Z.land x (2^n) = 2^n.
Proof.
  intros x n Hn. destruct (Z.testbit x n) eqn:Tb.
  - right. apply Z.bits_inj'. intros m Hm. rewrite Z.land_spec. rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec n m); [subst; rewrite Tb; reflexivity | apply andb_false_r].
  - left. apply Z.bits_inj'. intros m Hm. rewrite Z.land_spec, Z.bits_0. rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec n m); [subst; rewrite Tb; reflexivity | apply andb_false_r].
Qed.
(** the three width-pad masks of [conv_tail] as functions of fl's bits 13 (LEFT_ADJ) and 16 (ZERO_PAD) *)
Lemma pad_masks : forall fl, exists a b,
  (a = 0 \/ a = 8192) /\ (b = 0 \/ b = 65536) /\ Z.land fl LEFT_ADJ = a /\ Z.land fl ZERO_PAD = b /\
  Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) = a + b /\
  Z.land (Z.lxor fl ZERO_PAD) (Z.lor LEFT_ADJ ZERO_PAD) = a + (65536 - b) /\
  Z.land (Z.lxor fl LEFT_ADJ) (Z.lor LEFT_ADJ ZERO_PAD) = (8192 - a) + b.
Proof.
  intros fl. exists (Z.land fl 8192), (Z.land fl 65536).
  pose proof (land_bit_cases fl 13 ltac:(lia)) as A. pose proof (land_bit_cases fl 16 ltac:(lia)) as B.
  change (2^13) with 8192 in A. change (2^16) with 65536 in B.
  change LEFT_ADJ with 8192. change ZERO_PAD with 65536.
  split; [exact A|]. split; [exact B|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite !Z.land_lor_distr_r, !land_lxor_distr_l.
  change (Z.land 65536 8192) with 0. change (Z.land 65536 65536) with 65536.
  change (Z.land 8192 8192) with 8192. change (Z.land 8192 65536) with 0.
  destruct A as [A|A]; destruct B as [B|B]; rewrite A, B; repeat split; reflexivity.
Qed.

Lemma pad_pieces_length : forall c w l fl ps, pad_pieces c w l fl = Some ps ->
  zlength (concat ps) = (if negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l) then 0 else w - l).
Proof.
  intros c w l fl ps P. unfold pad_pieces in P.
  destruct (negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l))%bool eqn:E.
  - inversion P; subst. reflexivity.
  - destruct (Z.leb_spec0 256 (w - l)); [discriminate|]. inversion P; subst. cbn [concat]. rewrite app_nil_r.
    apply orb_false_iff in E. destruct E as [_ E]. apply Z.leb_gt in E. apply zlength_zrepeat. lia.
Qed.

Lemma tail_pieces_length : forall cnt fl w p prefix body ps r,
  Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  tail_pieces cnt fl w p prefix body = Some (ps, r) -> r = cnt + zlength (concat ps).
Proof.
  intros cnt fl w p prefix body ps r EX T. unfold tail_pieces in T. cbv zeta in T.
  destruct (INT_MAX - zlength prefix <? Z.max p (zlength body)); [discriminate|].
  destruct (INT_MAX - cnt <? Z.max w (zlength prefix + Z.max p (zlength body))); [discriminate|].
  destruct (pad_pieces 32 _ _ fl) as [p1|] eqn:P1; [|discriminate].
  destruct (pad_pieces 48 _ _ (Z.lxor fl ZERO_PAD)) as [p2|] eqn:P2; [|discriminate].
  destruct (pad_pieces 48 _ _ 0) as [p3|] eqn:P3; [|discriminate].
  destruct (pad_pieces 32 _ _ (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:P4; [|discriminate].
  inversion T; subst. clear T.
  pose proof (pad_pieces_length _ _ _ _ _ P1) as L1. pose proof (pad_pieces_length _ _ _ _ _ P2) as L2.
  pose proof (pad_pieces_length _ _ _ _ _ P3) as L3. pose proof (pad_pieces_length _ _ _ _ _ P4) as L4.
  repeat first [rewrite zlength_concat_app | rewrite zlength_concat_cons]. cbn [concat]. rewrite ?app_nil_r, ?zlength_nil.
  rewrite L1, L2, L3, L4. clear L1 L2 L3 L4 P1 P2 P3 P4.
  pose proof (zlength_nonneg prefix). pose proof (zlength_nonneg body).
  destruct (pad_masks fl) as (a & b & Ha & Hb & Ea & Eb & -> & -> & ->).
  rewrite Ea, Eb in EX. change (Z.land 0 (Z.lor LEFT_ADJ ZERO_PAD)) with 0. change (0 =? 0) with true.
  destruct (Z.eqb_spec (a + b) 0); destruct (Z.eqb_spec (a + (65536 - b)) 0); destruct (Z.eqb_spec (8192 - a + b) 0); cbn [negb orb];
    destruct (Z.leb_spec0 (Z.max w (zlength prefix + Z.max p (zlength body))) (zlength prefix + Z.max p (zlength body)));
    destruct (Z.leb_spec0 (Z.max p (zlength body)) (zlength body)); cbn [orb]; lia.
Qed.

Lemma int_pieces_length : forall cnt fl w p xp argi prefix body ps r,
  Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  int_pieces cnt fl w p xp argi prefix body = Some (ps, r) -> r = cnt + zlength (concat ps).
Proof.
  intros cnt fl w p xp argi prefix body ps r EX T. unfold int_pieces in T.
  destruct (xp && (p <? 0))%bool; [discriminate|]. cbv zeta in T.
  assert (EX' : let fl' := if xp then Z.land fl (Z.lnot ZERO_PAD) else fl in Z.land fl' LEFT_ADJ = 0 \/ Z.land fl' ZERO_PAD = 0).
  { cbv zeta. destruct xp; [|exact EX]. right. rewrite <- Z.land_assoc. change (Z.land (Z.lnot ZERO_PAD) ZERO_PAD) with 0. apply Z.land_0_r. }
  cbv zeta in EX'.
  destruct ((argi =? 0) && (p =? 0))%bool; eapply tail_pieces_length; eassumption.
Qed.

Lemma conv_fl_excl : forall fl, let fl' := (if Z.land fl LEFT_ADJ =? 0 then fl else Z.land fl (Z.lnot ZERO_PAD)) in
  Z.land fl' LEFT_ADJ = 0 \/ Z.land fl' ZERO_PAD = 0.
Proof.
  intros fl. cbv zeta. destruct (Z.eqb_spec (Z.land fl LEFT_ADJ) 0) as [E|N]; [left; exact E|].
  right. rewrite <- Z.land_assoc. change (Z.land (Z.lnot ZERO_PAD) ZERO_PAD) with 0. apply Z.land_0_r.
Qed.

Lemma conv_pieces_length : forall cnt d a ps r, conv_pieces cnt d a = Some (ps, r) -> r = cnt + zlength (concat ps).
Proof.
  intros cnt d a ps r T. unfold conv_pieces in T. cbv zeta in T.
  pose proof (conv_fl_excl (d_fl d)) as EX. cbv zeta in EX.
  set (fl' := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD)) in *.
  destruct a as [s|i|u|dd|i|u].
  - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
    destruct ((d_p d <? 0) && (INT_MAX <=? zlength s))%bool; [discriminate|].
    eapply tail_pieces_length; [|exact T]. right. rewrite <- Z.land_assoc. change (Z.land (Z.lnot ZERO_PAD) ZERO_PAD) with 0. apply Z.land_0_r.
  - destruct (negb (d_ty d =? T_INT)); [discriminate|].
    destruct (INTMAX_MAX <? i mod 2 ^ 64);
      [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
      eapply int_pieces_length; eassumption.
  - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
    destruct (d_t d =? 117); eapply int_pieces_length; eassumption.
  - discriminate.
  - destruct (negb ((d_ty d =? T_LONG) || (d_ty d =? T_LLONG))); [discriminate|].
    destruct (negb ((d_t d =? 100) || (d_t d =? 105))); [discriminate|].
    destruct (INTMAX_MAX <? i mod 2 ^ 64);
      [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
      eapply int_pieces_length; eassumption.
  - destruct (negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG))); [discriminate|].
    destruct (d_t d =? 117); [eapply int_pieces_length; eassumption|].
    destruct (negb ((d_t d =? 120) || (d_t d =? 88))); [discriminate|].
    eapply int_pieces_length; eassumption.
Qed.

Lemma printf_pieces_loop_length : forall fuel s args cnt ps r,
  printf_pieces_loop fuel s args cnt = Some (ps, r) -> r = cnt + zlength (concat ps).
Proof.
  induction fuel as [|fuel IH]; intros s args cnt ps r P; [discriminate|].
  cbn [printf_pieces_loop] in P.
  destruct s as [|c s1]; [discriminate|].
  destruct (c =? 0). { inversion P; subst. cbn [concat]. rewrite zlength_nil. lia. }
  cbv zeta in P. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
  destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
  destruct (0 <? zlength lit).
  - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
    destruct (printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
    inversion P; subst. clear P. rewrite zlength_concat_cons. pose proof (IH _ _ _ _ _ R). lia.
  - destruct (parse_dir s2) as [[d s3]|]; [|discriminate]. destruct args as [|a args']; [discriminate|].
    destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
    destruct (printf_pieces_loop fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
    inversion P; subst. clear P. rewrite zlength_concat_cons, zlength_concat_app, zlength_nil.
    pose proof (conv_pieces_length _ _ _ _ _ C). pose proof (IH _ _ _ _ _ R). lia.
Qed.

Theorem printf_pieces_length : forall fmt args ps r,
  printf_pieces fmt args = Some (ps, r) -> r = zlength (concat ps).
Proof. intros fmt args ps r P. pose proof (printf_pieces_loop_length _ _ _ _ _ _ P). lia. Qed.

(** every piece byte is a byte, provided the format's and the %s arguments' are *)
(* (stated when needed by the machine side: DP/Pf/F_vsnprintf.v derives it from printf_core's POST) *)
