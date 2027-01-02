(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * AS.AsanGapWit — free-interval witnesses for the cut-proof placement clause [i_pl] of ZL2.RtMSpecANRa's INV
      (       ,                           route (b2)).  NEW.

    A witness [W] is a list of pairwise apart intervals [(lo, len)] (the range [lo, lo + len)), each free in a map list
    [L] ([zfree]: apart from every entry, lps region_free's test read in Z: [zfree_of_rf], [rf_of_zfree]).  Its excess
    over [WP] is the sum of [Z.max 0 (len - WP)] ([wex]).
    - a ledger that only loses ranges keeps every witness ([wok_mono]; a munmap cut: [zfree_subtract]);
    - a grant of [r, r + n) cuts the witness ([wcut], [wok_cut]) and lowers its excess by at most [n + WP]
      ([wex_cut]): the intervals are apart, so the grant meets them in at most [n] points in all ([sov_le]) and lies
      strictly inside at most one of them ([ssp_le1]);
    - a positive excess holds an interval longer than [WP] ([wex_pos]), so a page-aligned free gap of any length up
      to [WP - 4095] ([wfit]). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.NodesA_mm.
Import ListNotations.
Local Open Scope Z_scope.

Definition wiv : Type := (Z * Z)%type.

(** [lo, lo + len) misses every entry of [L] *)
Definition zfree (L : list (word * word)) (lo len : Z) : Prop :=
  forall e, In e L -> lo + len <= bv_unsigned (fst e) \/ bv_unsigned (fst e) + bv_unsigned (snd e) <= lo.

Definition wapart (x y : wiv) : Prop := fst x + snd x <= fst y \/ fst y + snd y <= fst x.

Definition wok (L : list (word * word)) (lo hi : Z) (W : list wiv) : Prop :=
  Forall (fun w => lo <= fst w /\ 0 <= snd w /\ fst w + snd w <= hi /\ zfree L (fst w) (snd w)) W
  /\ ForallOrdPairs wapart W.

Fixpoint wex (WP : Z) (W : list wiv) : Z :=
  match W with [] => 0 | w :: t => Z.max 0 (snd w - WP) + wex WP t end.

(** ** 1. zfree and lps's region_free *)

Lemma zfree_of_rf : forall L lo len, 0 <= lo < 2 ^ 64 -> 0 <= len < 2 ^ 64 ->
  region_free L (Z_to_bv 64 lo) (Z_to_bv 64 len) = true -> zfree L lo len.
Proof.
  intros L lo len Hl Hn H [a sz] He.
  pose proof (region_free_In L _ _ a sz H He) as Ho. unfold iv_overlap in Ho.
  rewrite (BackingAlgebra.fg_lit lo Hl), (BackingAlgebra.fg_lit len Hn) in Ho. cbn [fst snd].
  apply andb_false_iff in Ho as [Ho|Ho]; apply Z.ltb_ge in Ho; lia.
Qed.

Lemma rf_of_zfree : forall L lo len, 0 <= lo < 2 ^ 64 -> 0 <= len < 2 ^ 64 ->
  zfree L lo len -> region_free L (Z_to_bv 64 lo) (Z_to_bv 64 len) = true.
Proof.
  induction L as [|[a sz] L IH]; intros lo len Hl Hn H; [reflexivity|].
  cbn [region_free]. apply andb_true_intro. split.
  - apply negb_true_iff. unfold iv_overlap.
    rewrite (BackingAlgebra.fg_lit lo Hl), (BackingAlgebra.fg_lit len Hn).
    destruct (H (a, sz) (or_introl eq_refl)) as [X|X]; cbn [fst snd] in X;
      apply andb_false_iff; [right| left]; apply Z.ltb_ge; lia.
  - apply IH; [exact Hl| exact Hn|]. intros e He. exact (H e (or_intror He)).
Qed.

Lemma zfree_sub : forall L lo len lo' len', zfree L lo len -> lo <= lo' -> 0 <= len' -> lo' + len' <= lo + len ->
  zfree L lo' len'.
Proof. intros L lo len lo' len' H H1 H2 H3 e He. destruct (H e He); lia. Qed.

Lemma zfree_app : forall L1 L2 lo len, zfree L1 lo len -> zfree L2 lo len -> zfree (L1 ++ L2) lo len.
Proof. intros L1 L2 lo len H1 H2 e He. apply in_app_iff in He as [He|He]; [exact (H1 e He)| exact (H2 e He)]. Qed.

Lemma zfree_app_l : forall L1 L2 lo len, zfree (L1 ++ L2) lo len -> zfree L1 lo len.
Proof. intros L1 L2 lo len H e He. apply H. apply in_or_app. left. exact He. Qed.

Lemma zfree_app_r : forall L1 L2 lo len, zfree (L1 ++ L2) lo len -> zfree L2 lo len.
Proof. intros L1 L2 lo len H e He. apply H. apply in_or_app. right. exact He. Qed.

Lemma zfree_cons : forall e L lo len,
  (lo + len <= bv_unsigned (fst e) \/ bv_unsigned (fst e) + bv_unsigned (snd e) <= lo) -> zfree L lo len ->
  zfree (e :: L) lo len.
Proof. intros e L lo len He H e' [<-|He']; [exact He| exact (H e' He')]. Qed.

Lemma zfree_cons_r : forall e L lo len, zfree (e :: L) lo len -> zfree L lo len.
Proof. intros e L lo len H e' He'. exact (H e' (or_intror He')). Qed.

(** a munmap cut only loses ranges: every piece of [maps_subtract M a b] lies inside an entry of [M] *)
Lemma zfree_subtract : forall M a b lo len, BackingAlgebra.ivs_wf M -> zfree M lo len ->
  zfree (maps_subtract M a b) lo len.
Proof.
  intros M a b lo len Hw H q Hq.
  destruct (NodesA_mm.maps_subtract_pieces' M a b q Hw Hq) as (r & Hr & H1 & H2 & _).
  destruct (H r Hr); lia.
Qed.

(** ** 2. Witnesses: the frame and the fit *)

Lemma wok_nil : forall L lo hi, wok L lo hi [].
Proof. intros L lo hi. split; constructor. Qed.

Lemma wok_mono : forall L L' lo hi W, (forall a len, zfree L a len -> zfree L' a len) ->
  wok L lo hi W -> wok L' lo hi W.
Proof.
  intros L L' lo hi W HL [HF HP]. split; [|exact HP].
  eapply Forall_impl; [|exact HF]. intros w (H1 & H2 & H3 & H4).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. exact (HL _ _ H4).
Qed.

Lemma wex_pos : forall WP W, wex WP W > 0 -> exists w, In w W /\ snd w > WP.
Proof.
  intros WP W. induction W as [|w W IH]; cbn [wex]; intros H; [lia|].
  destruct (Z_lt_le_dec WP (snd w)) as [Hl|Hl].
  - exists w. split; [left; reflexivity| lia].
  - destruct IH as (w' & Hw' & Hs); [lia|]. exists w'. split; [right; exact Hw'| exact Hs].
Qed.

Lemma wfit : forall L lo hi W WP nZ, wok L lo hi W -> wex WP W > 0 -> 0 <= nZ -> nZ + 4095 <= WP ->
  exists G, G mod 4096 = 0 /\ lo <= G /\ G + nZ <= hi /\ zfree L G nZ.
Proof.
  intros L lo hi W WP nZ [HF _] Hx Hn HW.
  destruct (wex_pos WP W Hx) as (w & Hw & Hs).
  rewrite Forall_forall in HF. destruct (HF w Hw) as (H1 & H2 & H3 & H4).
  set (G := (fst w + 4095) / 4096 * 4096).
  assert (HG : fst w <= G /\ G < fst w + 4096).
  { unfold G. pose proof (Z.div_mod (fst w + 4095) 4096 ltac:(lia)).
    pose proof (Z.mod_pos_bound (fst w + 4095) 4096 ltac:(lia)). lia. }
  exists G. split; [unfold G; apply Z_mod_mult|]. split; [lia|]. split; [lia|].
  apply (zfree_sub L (fst w) (snd w) G nZ H4); lia.
Qed.

(** ** 3. The cut of a grant [r, r + n) *)

Definition wpieces (r n : Z) (w : wiv) : list wiv :=
  (if fst w <? r then [(fst w, Z.min (fst w + snd w) r - fst w)] else [])
  ++ (if r + n <? fst w + snd w then [(Z.max (fst w) (r + n), fst w + snd w - Z.max (fst w) (r + n))] else []).

Definition wcut (r n : Z) (W : list wiv) : list wiv := flat_map (wpieces r n) W.

Lemma wpieces_in : forall r n w p, 0 <= n -> 0 <= snd w -> In p (wpieces r n w) ->
  fst w <= fst p /\ 0 <= snd p /\ fst p + snd p <= fst w + snd w /\ (fst p + snd p <= r \/ r + n <= fst p).
Proof.
  intros r n [lo len] p Hn Hl Hp. cbn [fst snd] in *. unfold wpieces in Hp. cbn [fst snd] in Hp.
  apply in_app_iff in Hp as [Hp|Hp].
  - destruct (lo <? r) eqn:E; [|destruct Hp]. apply Z.ltb_lt in E. destruct Hp as [<-|[]]. cbn [fst snd]. lia.
  - destruct (r + n <? lo + len) eqn:E; [|destruct Hp]. apply Z.ltb_lt in E. destruct Hp as [<-|[]]. cbn [fst snd].
    lia.
Qed.

Lemma wpieces_fop : forall r n w, 0 <= n -> ForallOrdPairs wapart (wpieces r n w).
Proof.
  intros r n [lo len] Hn. unfold wpieces. cbn [fst snd].
  destruct (lo <? r) eqn:E1; destruct (r + n <? lo + len) eqn:E2; cbn [app].
  - apply FOP_cons; [| apply FOP_cons; [apply Forall_nil| apply FOP_nil]].
    apply Forall_cons; [| apply Forall_nil]. unfold wapart. cbn [fst snd]. left. lia.
  - apply FOP_cons; [apply Forall_nil| apply FOP_nil].
  - apply FOP_cons; [apply Forall_nil| apply FOP_nil].
  - apply FOP_nil.
Qed.

Lemma fop_app : forall (R : wiv -> wiv -> Prop) l1 l2, ForallOrdPairs R l1 -> ForallOrdPairs R l2 ->
  (forall x y, In x l1 -> In y l2 -> R x y) -> ForallOrdPairs R (l1 ++ l2).
Proof.
  intros R l1. induction l1 as [|x l1 IH]; intros l2 H1 H2 H; [exact H2|].
  inversion H1 as [|? ? Hx H1']; subst. cbn [app]. apply FOP_cons.
  - apply Forall_app. split; [exact Hx|]. apply Forall_forall. intros y Hy. apply H; [left; reflexivity| exact Hy].
  - apply IH; [exact H1'| exact H2|]. intros a b Ha Hb. apply H; [right; exact Ha| exact Hb].
Qed.

Lemma wok_cut : forall L L' lo hi W r n, 0 <= n ->
  (forall a len, zfree L a len -> 0 <= len -> (a + len <= r \/ r + n <= a) -> zfree L' a len) ->
  wok L lo hi W -> wok L' lo hi (wcut r n W).
Proof.
  intros L L' lo hi W r n Hn HL. induction W as [|w W IH]; intros [HF HP].
  - split; constructor.
  - inversion HF as [|? ? Hw HF']; subst. inversion HP as [|? ? Hwp HP']; subst.
    destruct (IH (conj HF' HP')) as [IF IP].
    destruct Hw as (Hw1 & Hw2 & Hw3 & Hw4).
    cbn [wcut flat_map]. fold (wcut r n W). split.
    + apply Forall_app. split; [|exact IF].
      apply Forall_forall. intros p Hp. destruct (wpieces_in r n w p Hn Hw2 Hp) as (P1 & P2 & P3 & P4).
      split; [lia|]. split; [exact P2|]. split; [lia|].
      apply HL; [| exact P2| exact P4]. exact (zfree_sub L (fst w) (snd w) (fst p) (snd p) Hw4 P1 P2 P3).
    + apply fop_app; [exact (wpieces_fop r n w Hn)| exact IP|].
      intros x y Hx Hy. unfold wcut in Hy. apply in_flat_map in Hy as (w' & Hw' & Hy).
      rewrite Forall_forall in Hwp. specialize (Hwp w' Hw').
      rewrite Forall_forall in HF'. destruct (HF' w' Hw') as (_ & Hw2' & _).
      destruct (wpieces_in r n w x Hn Hw2 Hx) as (X1 & X2 & X3 & _).
      destruct (wpieces_in r n w' y Hn Hw2' Hy) as (Y1 & Y2 & Y3 & _).
      unfold wapart in *. lia.
Qed.

(** ** 4. The excess a cut loses *)

Definition ov (r n : Z) (w : wiv) : Z := Z.max 0 (Z.min (fst w + snd w) (r + n) - Z.max (fst w) r).
Fixpoint sov (r n : Z) (W : list wiv) : Z := match W with [] => 0 | w :: t => ov r n w + sov r n t end.
Definition sp (r n : Z) (w : wiv) : Z := if (fst w <? r) && (r + n <? fst w + snd w) then 1 else 0.
Fixpoint ssp (r n : Z) (W : list wiv) : Z := match W with [] => 0 | w :: t => sp r n w + ssp r n t end.

Lemma sp_01 : forall r n w, 0 <= sp r n w <= 1.
Proof. intros r n w. unfold sp. destruct (_ && _); lia. Qed.

Lemma ssp_nn : forall r n W, 0 <= ssp r n W.
Proof. intros r n W. induction W as [|w W IH]; cbn [ssp]; [lia|]. pose proof (sp_01 r n w). lia. Qed.

Lemma sov_split : forall r n r1 n1 r2 n2 W, (forall w, In w W -> ov r n w <= ov r1 n1 w + ov r2 n2 w) ->
  sov r n W <= sov r1 n1 W + sov r2 n2 W.
Proof.
  intros r n r1 n1 r2 n2 W. induction W as [|w W IH]; intros H; cbn [sov]; [lia|].
  pose proof (H w (or_introl eq_refl)).
  assert (sov r n W <= sov r1 n1 W + sov r2 n2 W) by (apply IH; intros w' Hw'; apply H; right; exact Hw').
  lia.
Qed.

Lemma ov_nn : forall r n w, 0 <= ov r n w.
Proof. intros r n w. unfold ov. lia. Qed.

(** an interval left of [lo0] meets [r, r + n) only below [lo0] *)
Lemma ov_left : forall r n w lo0, fst w + snd w <= lo0 -> ov r n w <= ov r (Z.max 0 (Z.min (r + n) lo0 - r)) w.
Proof. intros r n [lo len] lo0 H. unfold ov. cbn [fst snd] in *. lia. Qed.

(** an interval right of [hi0] meets [r, r + n) only above [hi0] *)
Lemma ov_right : forall r n w hi0, hi0 <= fst w ->
  ov r n w <= ov (Z.max r hi0) (Z.max 0 (r + n - Z.max r hi0)) w.
Proof. intros r n [lo len] hi0 H. unfold ov. cbn [fst snd] in *. lia. Qed.

(** [w0] cuts [r, r + n) into its part, a left rest and a right rest *)
Lemma ov_parts : forall r n w0, 0 <= n -> 0 <= snd w0 ->
  ov r n w0 + Z.max 0 (Z.min (r + n) (fst w0) - r) + Z.max 0 (r + n - Z.max r (fst w0 + snd w0)) <= n.
Proof. intros r n [lo len] Hn Hl. unfold ov. cbn [fst snd] in *. lia. Qed.

Lemma sov_le : forall W r n, 0 <= n -> Forall (fun w => 0 <= snd w) W -> ForallOrdPairs wapart W -> sov r n W <= n.
Proof.
  induction W as [|w0 W IH]; intros r n Hn HF HP; cbn [sov]; [lia|].
  inversion HF as [|? ? H0 HF']; subst. inversion HP as [|? ? Hap HP']; subst.
  pose proof (ov_parts r n w0 Hn H0) as HPt.
  assert (HS : sov r n W <= sov r (Z.max 0 (Z.min (r + n) (fst w0) - r)) W
                 + sov (Z.max r (fst w0 + snd w0)) (Z.max 0 (r + n - Z.max r (fst w0 + snd w0))) W).
  { apply sov_split. intros w Hw. rewrite Forall_forall in Hap. specialize (Hap w Hw).
    pose proof (ov_nn r (Z.max 0 (Z.min (r + n) (fst w0) - r)) w).
    pose proof (ov_nn (Z.max r (fst w0 + snd w0)) (Z.max 0 (r + n - Z.max r (fst w0 + snd w0))) w).
    destruct Hap as [Ha|Ha].
    - pose proof (ov_right r n w (fst w0 + snd w0) Ha). lia.
    - pose proof (ov_left r n w (fst w0) Ha). lia. }
  pose proof (IH r (Z.max 0 (Z.min (r + n) (fst w0) - r)) ltac:(lia) HF' HP').
  pose proof (IH (Z.max r (fst w0 + snd w0)) (Z.max 0 (r + n - Z.max r (fst w0 + snd w0))) ltac:(lia) HF' HP').
  set (nL := Z.max 0 (Z.min (r + n) (fst w0) - r)) in *.
  set (nR := Z.max 0 (r + n - Z.max r (fst w0 + snd w0))) in *.
  set (rR := Z.max r (fst w0 + snd w0)) in *.
  set (o0 := ov r n w0) in *.
  lia.
Qed.

Lemma ssp_le1 : forall W r n, 0 <= n -> ForallOrdPairs wapart W -> ssp r n W <= 1.
Proof.
  induction W as [|w0 W IH]; intros r n Hn HP; cbn [ssp]; [lia|].
  inversion HP as [|? ? Hap HP']; subst. pose proof (IH r n Hn HP') as IHr.
  unfold sp at 1. destruct ((fst w0 <? r) && (r + n <? fst w0 + snd w0)) eqn:E0; [|lia].
  apply andb_true_iff in E0 as [E1 E2]. apply Z.ltb_lt in E1, E2.
  assert (Z0 : ssp r n W = 0).
  { clear IH IHr HP' HP. induction W as [|w W IHW]; [reflexivity|]. inversion Hap as [|? ? Hw Hap']; subst.
    cbn [ssp]. rewrite (IHW Hap'). unfold sp.
    destruct ((fst w <? r) && (r + n <? fst w + snd w)) eqn:E; [|lia].
    apply andb_true_iff in E as [E3 E4]. apply Z.ltb_lt in E3, E4. unfold wapart in Hw. lia. }
  lia.
Qed.

Lemma wex_app : forall WP l1 l2, wex WP (l1 ++ l2) = wex WP l1 + wex WP l2.
Proof. intros WP l1 l2. induction l1 as [|w l1 IH]; cbn [app wex]; lia. Qed.

Lemma wex_pieces : forall WP r n w, 0 <= WP -> 0 <= n -> 0 <= snd w ->
  wex WP (wpieces r n w) >= Z.max 0 (snd w - WP) - ov r n w - WP * sp r n w.
Proof.
  intros WP r n [lo len] HW Hn Hl. unfold wpieces, ov, sp. cbn [fst snd] in *.
  destruct (lo <? r) eqn:E1; destruct (r + n <? lo + len) eqn:E2; cbn [app wex fst snd andb];
    first [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1]; first [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia.
Qed.

Lemma wex_cut_ge : forall WP r n W, 0 <= WP -> 0 <= n -> Forall (fun w => 0 <= snd w) W ->
  wex WP (wcut r n W) >= wex WP W - sov r n W - WP * ssp r n W.
Proof.
  intros WP r n W HW Hn. induction W as [|w W IH]; intros HF; cbn [wcut flat_map wex sov ssp]; [lia|].
  inversion HF as [|? ? H0 HF']; subst. fold (wcut r n W). rewrite wex_app.
  pose proof (wex_pieces WP r n w HW Hn H0). pose proof (IH HF'). lia.
Qed.

Theorem wex_cut : forall L lo hi WP r n W, 0 <= WP -> 0 <= n -> wok L lo hi W ->
  wex WP (wcut r n W) >= wex WP W - n - WP.
Proof.
  intros L lo hi WP r n W HW Hn [HF HP].
  assert (HF0 : Forall (fun w => 0 <= snd w) W).
  { eapply Forall_impl; [|exact HF]. intros w (_ & H & _). exact H. }
  pose proof (wex_cut_ge WP r n W HW Hn HF0). pose proof (sov_le W r n Hn HF0 HP).
  pose proof (ssp_le1 W r n Hn HP). pose proof (ssp_nn r n W). nia.
Qed.

(** ** 5. A witness of any map list (the main entry): cut the whole window by every entry in turn *)

Fixpoint lsz (L : list (word * word)) : Z := match L with [] => 0 | e :: t => bv_unsigned (snd e) + lsz t end.

Theorem wok_of_list : forall L lo hi WP, 0 <= WP -> lo <= hi ->
  exists W, wok L lo hi W /\ wex WP W >= hi - lo - lsz L - (Z.of_nat (length L) + 1) * WP.
Proof.
  intros L lo hi WP HW Hlh. induction L as [|e L IH].
  - exists [(lo, hi - lo)]. split.
    + split; [| apply FOP_cons; [apply Forall_nil| apply FOP_nil]].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. split; [lia|]. split; [lia|]. split; [lia|].
      intros e' [].
    + cbn [wex fst snd lsz length]. lia.
  - destruct IH as (W & HW' & HX).
    pose proof (bv_unsigned_in_range 64 (snd e)) as Rn.
    exists (wcut (bv_unsigned (fst e)) (bv_unsigned (snd e)) W). split.
    + apply (wok_cut L (e :: L) lo hi W (bv_unsigned (fst e)) (bv_unsigned (snd e))); [lia| |exact HW'].
      intros a len Hz _ Hap. apply zfree_cons; [exact Hap| exact Hz].
    + pose proof (wex_cut L lo hi WP (bv_unsigned (fst e)) (bv_unsigned (snd e)) W HW ltac:(lia) HW').
      cbn [lsz length]. rewrite Nat2Z.inj_succ. nia.
Qed.
