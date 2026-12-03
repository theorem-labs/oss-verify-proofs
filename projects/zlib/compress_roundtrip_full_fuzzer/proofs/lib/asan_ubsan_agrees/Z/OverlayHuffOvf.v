(*                         (B2b): zlib's overflow repair of the bit-length tree costs at most W over Huffman.
   For a tree with [tree_facts z 19 7 F Fl] that overflows (a leaf deeper than 7), the repaired cost
   sum over leaves of weight * len is at most sum over leaves of weight * (depth + 1) = H + W.
   How: zlib gives longer codes to lighter leaves (zo_len_rank), so each level set {len >= b} is a lightest set;
   by layer-cake, comparing the weights of nested level sets reduces to a count condition between the repaired
   length histogram and the depth histogram, which OverlayRepairShapes checks for every depth-count tuple.
   NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff2 OverlayTF
  OverlayHuffOpt OverlayRepairShapes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** generic list-sum facts *)
Lemma rangeZ_length lo n : length (rangeZ lo n) = n.
Proof. revert lo. induction n as [|n IH]; intros lo; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma lsum_ind01_le (P : Z -> bool) (l : list Z) : lsum (fun x => if P x then 1 else 0) l <= Z.of_nat (length l).
Proof. induction l as [|x r IH]; cbn [lsum length]; [lia|]. destruct (P x); lia. Qed.

Lemma lsum_count_le (lo v : Z) (n : nat) : lo - 1 <= v ->
  lsum (fun t => if t <=? v then 1 else 0) (rangeZ lo n) = Z.min (v - lo + 1) (Z.of_nat n).
Proof.
  revert lo. induction n as [|n IH]; intros lo H; cbn [rangeZ lsum]; [lia|].
  destruct (Z.leb_spec lo v) as [L|L]; cbv iota.
  - rewrite IH by lia. lia.
  - rewrite (lsum_ext _ (fun _ => 0)); [rewrite lsum_zero; lia|].
    intros t It. cbv beta. apply rangeZ_in in It. destruct (Z.leb_spec t v); cbv iota; lia.
Qed.

Lemma lsum_swap (F : Z -> Z -> Z) (L1 L2 : list Z) :
  lsum (fun x => lsum (fun t => F x t) L2) L1 = lsum (fun t => lsum (fun x => F x t) L1) L2.
Proof.
  induction L1 as [|a r IH]; cbn [lsum].
  - symmetry. apply lsum_zero.
  - rewrite IH, <- lsum_add. reflexivity.
Qed.

Lemma nth_map_rangeZ (f : Z -> Z) (lo : Z) (n k : nat) : (k < n)%nat ->
  nth k (map f (rangeZ lo n)) 0 = f (lo + Z.of_nat k).
Proof.
  revert lo k. induction n as [|n IH]; intros lo k H; [lia|]. destruct k as [|k]; cbn [rangeZ map nth].
  - f_equal. lia.
  - rewrite IH by lia. f_equal. lia.
Qed.

Lemma wsum_map (f : Z -> Z) (d : Z) (n : nat) :
  wsum d (map f (rangeZ d n)) = lsum (fun e => f e * 2 ^ (7 - e)) (rangeZ d n).
Proof. revert d. induction n as [|n IH]; intros d; cbn [rangeZ map wsum lsum]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma lsum_id_map (f : Z -> Z) l : lsum (fun x => x) (map f l) = lsum f l.
Proof. induction l as [|x r IH]; cbn [map lsum]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma rep_find_ext f h1 h2 bits : (forall b, h1 b = h2 b) -> rep_find f h1 bits = rep_find f h2 bits.
Proof.
  revert bits. induction f as [|f IH]; intros bits H; cbn [rep_find]; [reflexivity|].
  rewrite H. destruct (h2 bits =? 0); cbv iota; [apply IH; exact H|reflexivity].
Qed.

Lemma rep_iter_ext n ML h1 h2 : (forall b, h1 b = h2 b) -> forall b, rep_iter n ML h1 b = rep_iter n ML h2 b.
Proof.
  revert h1 h2. induction n as [|n IH]; intros h1 h2 H b; cbn [rep_iter]; [apply H|].
  rewrite (rep_find_ext (Z.to_nat ML) h1 h2 (ML - 1) H). apply IH. intros b'. unfold rep_step. cbv beta.
  rewrite !H. reflexivity.
Qed.

Lemma repair_ext ML (h1 h2 : hist) : (forall b, h1 b = h2 b) -> forall b, repair ML h1 b = repair ML h2 b.
Proof.
  intros H b. unfold repair.
  replace (kraftZ ML h1) with (kraftZ ML h2) by (unfold kraftZ; apply zsum_ext; intros; cbv beta; rewrite H; reflexivity).
  apply rep_iter_ext. exact H.
Qed.

(** ** layer cake over a list of nodes with nonnegative weights *)
Section LC.
Variable LV : list Z.
Variable w : Z -> Z.
Hypothesis Wnn : forall x, In x LV -> 0 <= w x.

Definition cntL (P : Z -> bool) : Z := lsum (fun x => if P x then 1 else 0) LV.
Definition wtL (P : Z -> bool) : Z := lsum (fun x => if P x then w x else 0) LV.
Definition mth (t : Z) : Z := cntL (fun x => w x <? t).
Definition THs : list Z := rangeZ 1 (Z.to_nat (lsum w LV)).
Definition lightest (P : Z -> bool) : Prop :=
  forall x y, In x LV -> In y LV -> P x = true -> P y = false -> w x <= w y.

Lemma cnt_nonneg P : 0 <= cntL P.
Proof. unfold cntL. apply lsum_nonneg. intros x _. destruct (P x); lia. Qed.

Lemma cnt_le_len P : cntL P <= Z.of_nat (length LV).
Proof. apply lsum_ind01_le. Qed.

Lemma cnt_mono P Q : (forall x, In x LV -> P x = true -> Q x = true) -> cntL P <= cntL Q.
Proof.
  intros H. unfold cntL. apply lsum_le. intros x Ix.
  destruct (P x) eqn:Px; [rewrite (H x Ix Px); lia|]. destruct (Q x); lia.
Qed.

Lemma cnt_split P t : cntL P = cntL (fun x => P x && (t <=? w x)) + cntL (fun x => P x && (w x <? t)).
Proof.
  unfold cntL. rewrite <- lsum_add. apply lsum_ext. intros x _. cbv beta.
  destruct (P x); cbn [andb]; [|lia]. destruct (Z.leb_spec t (w x)); destruct (Z.ltb_spec (w x) t); cbv iota; lia.
Qed.

Lemma wtL_layer P : wtL P = lsum (fun t => cntL (fun x => P x && (t <=? w x))) THs.
Proof.
  unfold wtL, THs.
  pose proof (lsum_swap (fun x t => if P x && (t <=? w x) then 1 else 0) LV (rangeZ 1 (Z.to_nat (lsum w LV)))) as S.
  cbv beta in S. unfold cntL. rewrite <- S. apply lsum_ext. intros x Ix. cbv beta.
  pose proof (Wnn x Ix). pose proof (lsum_ge_member w LV x Wnn Ix).
  destruct (P x); cbn [andb].
  - rewrite lsum_count_le by lia. lia.
  - rewrite lsum_zero. reflexivity.
Qed.

Lemma light_cnt P t : lightest P -> cntL (fun x => P x && (t <=? w x)) = Z.max 0 (cntL P - mth t).
Proof.
  intros LP. pose proof (cnt_split P t) as S. pose proof (cnt_nonneg (fun x => P x && (t <=? w x))) as N1.
  destruct (existsb (fun x => P x && (t <=? w x)) LV) eqn:Ex.
  - apply existsb_exists in Ex. destruct Ex as (x0 & I0 & E0). apply andb_true_iff in E0 as [P0 T0].
    apply Z.leb_le in T0.
    assert (EQ : cntL (fun x => P x && (w x <? t)) = mth t).
    { unfold mth, cntL. apply lsum_ext. intros y Iy. cbv beta. destruct (P y) eqn:Py; cbn [andb]; [reflexivity|].
      pose proof (LP x0 y I0 Iy P0 Py). destruct (Z.ltb_spec (w y) t); cbv iota; lia. }
    lia.
  - assert (Z0 : cntL (fun x => P x && (t <=? w x)) = 0).
    { unfold cntL. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros x Ix. cbv beta.
      destruct (P x && (t <=? w x)) eqn:E; [|reflexivity]. exfalso.
      apply not_true_iff_false in Ex. apply Ex. apply existsb_exists. exists x. auto. }
    assert (cntL (fun x => P x && (w x <? t)) <= mth t).
    { unfold mth. apply cnt_mono. intros x _ Hx. cbv beta in Hx |- *. apply andb_true_iff in Hx. destruct Hx as [_ Hx]. exact Hx. }
    pose proof (cnt_nonneg P). lia.
Qed.

Lemma any_cnt Q t : Z.max 0 (cntL Q - mth t) <= cntL (fun x => Q x && (t <=? w x)).
Proof.
  pose proof (cnt_split Q t) as S. pose proof (cnt_nonneg (fun x => Q x && (t <=? w x))).
  assert (cntL (fun x => Q x && (w x <? t)) <= mth t).
  { unfold mth. apply cnt_mono. intros x _ Hx. cbv beta in Hx |- *. apply andb_true_iff in Hx. destruct Hx as [_ Hx]. exact Hx. }
  lia.
Qed.

Lemma mth_range t : 0 <= mth t <= Z.of_nat (length LV).
Proof. unfold mth. split; [apply cnt_nonneg|apply cnt_le_len]. Qed.

Lemma lc_main (A C : Z -> Z -> bool) (IA IC : list Z) :
  (forall i, In i IA -> lightest (A i)) ->
  (forall m, 0 <= m <= Z.of_nat (length LV) ->
     lsum (fun i => Z.max 0 (cntL (A i) - m)) IA <= lsum (fun j => Z.max 0 (cntL (C j) - m)) IC) ->
  lsum (fun i => wtL (A i)) IA <= lsum (fun j => wtL (C j)) IC.
Proof using LV w Wnn.
  intros LA HM.
  assert (EA : lsum (fun i => wtL (A i)) IA
               = lsum (fun t => lsum (fun i => cntL (fun x => A i x && (t <=? w x))) IA) THs).
  { pose proof (lsum_swap (fun i t => cntL (fun x => A i x && (t <=? w x))) IA THs) as S. cbv beta in S.
    rewrite <- S. apply lsum_ext. intros i _. apply wtL_layer. }
  assert (EC : lsum (fun j => wtL (C j)) IC
               = lsum (fun t => lsum (fun j => cntL (fun x => C j x && (t <=? w x))) IC) THs).
  { pose proof (lsum_swap (fun j t => cntL (fun x => C j x && (t <=? w x))) IC THs) as S. cbv beta in S.
    rewrite <- S. apply lsum_ext. intros j _. apply wtL_layer. }
  rewrite EA, EC. apply lsum_le. intros t _. cbv beta.
  rewrite (lsum_ext (fun i => cntL (fun x => A i x && (t <=? w x))) (fun i => Z.max 0 (cntL (A i) - mth t)) IA)
    by (intros i Ii; apply light_cnt; exact (LA i Ii)).
  eapply Z.le_trans; [apply HM; apply mth_range|].
  apply lsum_le. intros j _. cbv beta. apply any_cnt.
Qed.

End LC.

(** ** the bit-length tree *)
Section Bl.
Variable z : ztree.
Variables (F : Z -> Z) (Fl : list Z).
Hypothesis TF : tree_facts z 19 7 F Fl.

Lemma GOK : gtree_ok (zt_g z). Proof using z F Fl TF. exact (zo_g z (tf_ok z 19 7 F Fl TF)). Qed.
Lemma ZOK : ztree_ok z. Proof using z F Fl TF. exact (tf_ok z 19 7 F Fl TF). Qed.
Lemma ML7 : zt_ML z = 7. Proof using z F Fl TF. exact (tf_ML z 19 7 F Fl TF). Qed.
Lemma E19 : zt_E z = 19. Proof. exact (tf_E z 19 7 F Fl TF). Qed.

Lemma WNN : forall x, In x (leaves (zt_g z)) -> 0 <= g_wt (zt_g z) x.
Proof using z F Fl TF. intros x Ix. apply (leaves_in _ GOK) in Ix. destruct Ix as [Px _]. exact (wt_nonneg _ GOK x Px). Qed.

Lemma leaf_len i : In i (leaves (zt_g z)) -> 1 <= zt_len z (g_code (zt_g z) i) <= 7.
Proof.
  intros Ii. apply (leaves_in _ GOK) in Ii. destruct Ii as [Pi Li]. rewrite <- ML7.
  apply (zo_len_used z ZOK (g_code (zt_g z) i) i). unfold zt_is_leaf_of. split; [exact Pi|]. split; [exact Li|reflexivity].
Qed.

Lemma leaf_depth i : In i (leaves (zt_g z)) -> 1 <= g_depth (zt_g z) i.
Proof.
  intros Ii. apply (leaves_in _ GOK) in Ii. destruct Ii as [Pi Li].
  destruct (Z.eq_dec i (g_lo (zt_g z))) as [E|E]; [subst i; rewrite (root_internal _ GOK) in Li; discriminate|].
  apply (depth_pos _ GOK). lia.
Qed.

Lemma hist_cnt (f : Z -> Z) b : g_hist (zt_g z) f b = cntL (leaves (zt_g z)) (fun i => f i =? b).
Proof.
  unfold g_hist, cntL, leaves. rewrite lsum_filter. unfold allpos, npos. rewrite lsum_zsum. apply zsum_ext.
  intros i _. cbv beta. unfold zind. destruct (g_leaf (zt_g z) i); reflexivity.
Qed.

Definition csz : list Z := map (fun d => cntL (leaves (zt_g z)) (fun i => g_depth (zt_g z) i =? d)) (rangeZ 1 7).
Definition moz : Z := cntL (leaves (zt_g z)) (fun i => 8 <=? g_depth (zt_g z) i).

Lemma csz_nth d : 1 <= d <= 7 -> nth (Z.to_nat (d - 1)) csz 0 = cntL (leaves (zt_g z)) (fun i => g_depth (zt_g z) i =? d).
Proof.
  intros Hd. unfold csz. rewrite nth_map_rangeZ by lia. cbv beta.
  replace (1 + Z.of_nat (Z.to_nat (d - 1))) with d by lia. reflexivity.
Qed.

Lemma hclamp_eq b : hclamp csz moz b = g_hist (zt_g z) (fun i => Z.min (g_depth (zt_g z) i) 7) b.
Proof.
  rewrite hist_cnt. unfold hclamp.
  destruct ((1 <=? b) && (b <=? 6)) eqn:B; cbv iota.
  - apply andb_true_iff in B as [B1 B2]. apply Z.leb_le in B1. apply Z.leb_le in B2.
    rewrite csz_nth by lia. unfold cntL. apply lsum_ext. intros i Ii. cbv beta. pose proof (leaf_depth i Ii).
    destruct (Z.eqb_spec (g_depth (zt_g z) i) b); destruct (Z.eqb_spec (Z.min (g_depth (zt_g z) i) 7) b); cbv iota; lia.
  - destruct (Z.eqb_spec b 7) as [E|E]; cbv iota.
    + subst b. change 6%nat with (Z.to_nat (7 - 1)). rewrite csz_nth by lia. unfold moz, cntL. rewrite <- lsum_add.
      apply lsum_ext. intros i Ii. cbv beta. pose proof (leaf_depth i Ii).
      destruct (Z.eqb_spec (g_depth (zt_g z) i) 7); destruct (Z.leb_spec 8 (g_depth (zt_g z) i));
        destruct (Z.eqb_spec (Z.min (g_depth (zt_g z) i) 7) 7); cbv iota; lia.
    + apply andb_false_iff in B. unfold cntL. rewrite (lsum_ext _ (fun _ => 0)); [symmetry; apply lsum_zero|].
      intros i Ii. cbv beta. pose proof (leaf_depth i Ii).
      destruct (Z.eqb_spec (Z.min (g_depth (zt_g z) i) 7) b); cbv iota; [|reflexivity].
      destruct B as [B|B]; [apply Z.leb_gt in B|apply Z.leb_gt in B]; lia.
Qed.

Lemma Np_eq b : 1 <= b <= 7 ->
  Np (repair 7 (hclamp csz moz)) b = cntL (leaves (zt_g z)) (fun i => b <=? zt_len z (g_code (zt_g z) i)).
Proof.
  intros Hb. unfold Np.
  rewrite (lsum_ext _ (fun b' => cntL (leaves (zt_g z)) (fun i => zt_len z (g_code (zt_g z) i) =? b'))).
  2:{ intros b' Ib'. cbv beta. apply rangeZ_in in Ib'.
      rewrite (repair_ext 7 (hclamp csz moz) (g_hist (zt_g z) (fun i => Z.min (g_depth (zt_g z) i) 7)) hclamp_eq).
      rewrite <- hist_cnt. pose proof (zo_len_hist z ZOK b') as H. rewrite ML7 in H. rewrite H by lia. reflexivity. }
  unfold cntL.
  pose proof (lsum_swap (fun b' i => if zt_len z (g_code (zt_g z) i) =? b' then 1 else 0)
                        (rangeZ b (Z.to_nat (8 - b))) (leaves (zt_g z))) as S.
  cbv beta in S. rewrite S. apply lsum_ext. intros i Ii. cbv beta. pose proof (leaf_len i Ii).
  rewrite (lsum_ext _ (fun b' => if b' =? zt_len z (g_code (zt_g z) i) then 1 else 0))
    by (intros x _; cbv beta; rewrite Z.eqb_sym; reflexivity).
  destruct (Z.leb_spec b (zt_len z (g_code (zt_g z) i))); cbv iota.
  - rewrite lsum_point; [reflexivity|apply rangeZ_nodup|apply rangeZ_in; lia].
  - rewrite lsum_point_out; [reflexivity|]. rewrite rangeZ_in. lia.
Qed.

Lemma Dc_eq b : 1 <= b <= 9 -> Dc csz moz (b - 1) = cntL (leaves (zt_g z)) (fun i => b <=? g_depth (zt_g z) i + 1).
Proof.
  intros Hb. unfold Dc.
  rewrite (lsum_ext _ (fun d => cntL (leaves (zt_g z)) (fun i => g_depth (zt_g z) i =? d)))
    by (intros d Id; apply rangeZ_in in Id; cbv beta; apply csz_nth; lia).
  unfold moz, cntL.
  pose proof (lsum_swap (fun d i => if g_depth (zt_g z) i =? d then 1 else 0)
                        (rangeZ (Z.max 1 (b - 1)) (Z.to_nat (8 - Z.max 1 (b - 1)))) (leaves (zt_g z))) as S.
  cbv beta in S. rewrite S, <- lsum_add. apply lsum_ext. intros i Ii. cbv beta. pose proof (leaf_depth i Ii).
  rewrite (lsum_ext _ (fun d => if d =? g_depth (zt_g z) i then 1 else 0))
    by (intros x _; cbv beta; rewrite Z.eqb_sym; reflexivity).
  destruct (Z.leb_spec b (g_depth (zt_g z) i + 1)); destruct (Z.leb_spec 8 (g_depth (zt_g z) i)); cbv iota.
  - rewrite lsum_point_out by (rewrite rangeZ_in; lia). lia.
  - rewrite lsum_point; [lia|apply rangeZ_nodup|apply rangeZ_in; lia].
  - lia.
  - rewrite lsum_point_out by (rewrite rangeZ_in; lia). lia.
Qed.

Lemma leaves_le19 : Z.of_nat (length (leaves (zt_g z))) <= 19.
Proof.
  assert (ND : NoDup (map (g_code (zt_g z)) (leaves (zt_g z)))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply leaves_nodup].
    intros i j Ii Ij E. apply (leaves_in _ GOK) in Ii. apply (leaves_in _ GOK) in Ij.
    destruct Ii as [Pi Li], Ij as [Pj Lj]. exact (go_code_inj _ GOK i j Pi Pj Li Lj E). }
  assert (IN : incl (map (g_code (zt_g z)) (leaves (zt_g z))) (rangeZ 0 19)).
  { intros c Ic. apply in_map_iff in Ic. destruct Ic as (i & <- & Ii). apply (leaves_in _ GOK) in Ii.
    destruct Ii as [Pi Li]. apply rangeZ_in. pose proof (zo_E z ZOK i Pi Li) as H. rewrite E19 in H. lia. }
  pose proof (NoDup_incl_length ND IN) as H. rewrite length_map, rangeZ_length in H. lia.
Qed.

Lemma csz_len : length csz = 7%nat.
Proof. unfold csz. rewrite length_map, rangeZ_length. reflexivity. Qed.

Lemma csz_nonneg : Forall (fun x => 0 <= x) csz.
Proof.
  unfold csz. apply Forall_forall. intros y Iy. apply in_map_iff in Iy. destruct Iy as (d & <- & _). apply cnt_nonneg.
Qed.

(* the depth-<= 7 leaves, counted with Kraft weight and with weight 1 *)
Lemma csz_kraft (Dm : Z) : 7 <= Dm ->
  2 ^ (Dm - 7) * wsum 1 csz
  = lsum (fun i => if g_depth (zt_g z) i <=? 7 then 2 ^ (Dm - g_depth (zt_g z) i) else 0) (leaves (zt_g z)).
Proof.
  intros HD. unfold csz. rewrite wsum_map, <- lsum_scale.
  rewrite (lsum_ext _ (fun d => lsum (fun i => if g_depth (zt_g z) i =? d then 2 ^ (Dm - d) else 0) (leaves (zt_g z)))).
  2:{ intros d Id. apply rangeZ_in in Id. cbv beta. unfold cntL. cbv beta.
      replace (2 ^ (Dm - 7) * (lsum (fun x => if g_depth (zt_g z) x =? d then 1 else 0) (leaves (zt_g z)) * 2 ^ (7 - d)))
        with (2 ^ (Dm - d) * lsum (fun x => if g_depth (zt_g z) x =? d then 1 else 0) (leaves (zt_g z)))
        by (replace (Dm - d) with ((Dm - 7) + (7 - d)) by lia; rewrite Z.pow_add_r by lia; ring).
      rewrite <- lsum_scale. apply lsum_ext. intros i _. cbv beta.
      destruct (g_depth (zt_g z) i =? d); cbv iota; lia. }
  pose proof (lsum_swap (fun d i => if g_depth (zt_g z) i =? d then 2 ^ (Dm - d) else 0) (rangeZ 1 7) (leaves (zt_g z))) as S.
  cbv beta in S. rewrite S. apply lsum_ext. intros i Ii. cbv beta. pose proof (leaf_depth i Ii).
  rewrite (lsum_ext _ (fun d => if d =? g_depth (zt_g z) i then 2 ^ (Dm - g_depth (zt_g z) i) else 0)).
  2:{ intros d _. cbv beta.
      destruct (Z.eqb_spec (g_depth (zt_g z) i) d) as [E1|E1]; destruct (Z.eqb_spec d (g_depth (zt_g z) i)) as [E2|E2];
        cbv iota; [subst d; reflexivity|lia|lia|reflexivity]. }
  destruct (Z.leb_spec (g_depth (zt_g z) i) 7); cbv iota.
  - rewrite lsum_point; [reflexivity|apply rangeZ_nodup|apply rangeZ_in; lia].
  - rewrite lsum_point_out; [reflexivity|]. rewrite rangeZ_in. lia.
Qed.

Lemma lsum_const1 (l : list Z) : lsum (fun _ => 1) l = Z.of_nat (length l).
Proof. induction l as [|x r IH]; cbn [lsum length]; lia. Qed.

Lemma csz_sum : lsum (fun x => x) csz + moz = Z.of_nat (length (leaves (zt_g z))).
Proof.
  unfold csz, moz. rewrite lsum_id_map. unfold cntL. cbv beta.
  pose proof (lsum_swap (fun d i => if g_depth (zt_g z) i =? d then 1 else 0) (rangeZ 1 7) (leaves (zt_g z))) as S.
  cbv beta in S. rewrite S, <- lsum_add, <- lsum_const1. apply lsum_ext.
  intros i Ii. cbv beta. pose proof (leaf_depth i Ii).
  rewrite (lsum_ext _ (fun d => if d =? g_depth (zt_g z) i then 1 else 0))
    by (intros x _; cbv beta; rewrite Z.eqb_sym; reflexivity).
  destruct (Z.leb_spec 8 (g_depth (zt_g z) i)); cbv iota.
  - rewrite lsum_point_out by (rewrite rangeZ_in; lia). lia.
  - rewrite lsum_point; [lia|apply rangeZ_nodup|apply rangeZ_in; lia].
Qed.

Section Ovf.
Hypothesis OVF : exists i, g_pos (zt_g z) i /\ g_leaf (zt_g z) i = true /\ 7 < g_depth (zt_g z) i.

Lemma light_len b : lightest (leaves (zt_g z)) (g_wt (zt_g z)) (fun i => b <=? zt_len z (g_code (zt_g z) i)).
Proof.
  intros x y Ix Iy Px Py. cbv beta in Px, Py. apply Z.leb_le in Px. apply Z.leb_gt in Py.
  destruct (Z_le_gt_dec (g_wt (zt_g z) x) (g_wt (zt_g z) y)) as [L|L]; [exact L|exfalso].
  apply (leaves_in _ GOK) in Ix. apply (leaves_in _ GOK) in Iy. destruct Ix as [Px' Lx], Iy as [Py' Ly].
  pose proof (zo_len_rank z ZOK ltac:(rewrite ML7; exact OVF) y x Py' Px' Ly Lx ltac:(lia)). lia.
Qed.

Lemma tuple_ok : 1 <= 128 - wsum 1 csz /\ 2 * (128 - wsum 1 csz) <= moz /\ lsum (fun x => x) csz + moz <= 19.
Proof.
  destruct OVF as (i0 & P0 & L0 & D0).
  set (Dm := lmax (fun i => g_depth (zt_g z) i) (leaves (zt_g z))).
  assert (I0 : In i0 (leaves (zt_g z))) by (apply (leaves_in _ GOK); split; [exact P0|exact L0]).
  assert (HD : forall i, g_lo (zt_g z) <= i <= g_hi (zt_g z) -> g_leaf (zt_g z) i = true -> g_depth (zt_g z) i <= Dm).
  { intros i Pi Li. unfold Dm. apply (lmax_ge (fun i => g_depth (zt_g z) i)). apply (leaves_in _ GOK).
    exact (conj Pi Li). }
  pose proof (HD i0 P0 L0) as HD0.
  pose proof (kraft_eq _ GOK Dm HD) as K.
  pose proof (csz_kraft Dm ltac:(lia)) as CK.
  set (R := lsum (fun i => if 8 <=? g_depth (zt_g z) i then 2 ^ (Dm - g_depth (zt_g z) i) else 0) (leaves (zt_g z))).
  assert (KS : 2 ^ (Dm - 7) * wsum 1 csz + R = 2 ^ Dm).
  { rewrite CK. unfold R. rewrite <- lsum_add, <- K. apply lsum_ext. intros i _. cbv beta.
    destruct (Z.leb_spec (g_depth (zt_g z) i) 7); destruct (Z.leb_spec 8 (g_depth (zt_g z) i)); cbv iota; lia. }
  assert (R1 : 1 <= R).
  { unfold R. eapply Z.le_trans; [|apply (lsum_ge_member _ _ i0); [|exact I0]].
    - cbv beta. replace (8 <=? g_depth (zt_g z) i0) with true by (symmetry; apply Z.leb_le; lia). cbv iota.
      assert (0 < 2 ^ (Dm - g_depth (zt_g z) i0)) by (apply Z.pow_pos_nonneg; lia). lia.
    - intros y Iy. cbv beta.
      destruct (8 <=? g_depth (zt_g z) y); cbv iota; [apply Z.pow_nonneg; lia|lia]. }
  assert (R2 : R <= 2 ^ (Dm - 8) * moz).
  { unfold R, moz, cntL. rewrite <- lsum_scale. apply lsum_le. intros i Ii. cbv beta.
    assert (Hi : g_depth (zt_g z) i <= Dm) by (apply (leaves_in _ GOK) in Ii; destruct Ii as [Pi Li]; exact (HD i Pi Li)).
    destruct (Z.leb_spec 8 (g_depth (zt_g z) i)); cbv iota; [|lia].
    rewrite Z.mul_1_r. apply Z.pow_le_mono_r; lia. }
  assert (E7 : 2 ^ Dm = 2 ^ (Dm - 7) * 128) by (change 128 with (2 ^ 7); rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (E8 : 2 ^ (Dm - 7) = 2 * 2 ^ (Dm - 8)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (P8 : 0 < 2 ^ (Dm - 8)) by (apply Z.pow_pos_nonneg; lia).
  pose proof csz_sum as CS. pose proof leaves_le19 as L19.
  rewrite E7, E8 in KS.
  split; [|split].
  - nia.
  - nia.
  - lia.
Qed.

Theorem ovf_cost :
  lsum (fun i => g_wt (zt_g z) i * zt_len z (g_code (zt_g z) i)) (leaves (zt_g z))
  <= lsum (fun i => g_wt (zt_g z) i * (g_depth (zt_g z) i + 1)) (leaves (zt_g z)).
Proof using z F Fl TF OVF.
  destruct tuple_ok as (T1 & T2 & T3).
  assert (SL : lsum (fun b => wtL (leaves (zt_g z)) (g_wt (zt_g z)) (fun i => b <=? zt_len z (g_code (zt_g z) i))) (rangeZ 1 7)
               = lsum (fun i => g_wt (zt_g z) i * zt_len z (g_code (zt_g z) i)) (leaves (zt_g z))).
  { unfold wtL.
    pose proof (lsum_swap (fun b i => if b <=? zt_len z (g_code (zt_g z) i) then g_wt (zt_g z) i else 0)
                          (rangeZ 1 7) (leaves (zt_g z))) as S.
    cbv beta in S. rewrite S. apply lsum_ext. intros i Ii. cbv beta. pose proof (leaf_len i Ii).
    rewrite (lsum_ext _ (fun b => g_wt (zt_g z) i * (if b <=? zt_len z (g_code (zt_g z) i) then 1 else 0)))
      by (intros b _; cbv beta; destruct (b <=? zt_len z (g_code (zt_g z) i)); cbv iota; lia).
    rewrite lsum_scale, lsum_count_le by lia. f_equal. lia. }
  assert (SD : lsum (fun b => wtL (leaves (zt_g z)) (g_wt (zt_g z)) (fun i => b <=? g_depth (zt_g z) i + 1)) (rangeZ 1 9)
               <= lsum (fun i => g_wt (zt_g z) i * (g_depth (zt_g z) i + 1)) (leaves (zt_g z))).
  { unfold wtL.
    pose proof (lsum_swap (fun b i => if b <=? g_depth (zt_g z) i + 1 then g_wt (zt_g z) i else 0)
                          (rangeZ 1 9) (leaves (zt_g z))) as S.
    cbv beta in S. rewrite S. apply lsum_le. intros i Ii. cbv beta. pose proof (leaf_depth i Ii). pose proof (WNN i Ii).
    rewrite (lsum_ext _ (fun b => g_wt (zt_g z) i * (if b <=? g_depth (zt_g z) i + 1 then 1 else 0)))
      by (intros b _; cbv beta; destruct (b <=? g_depth (zt_g z) i + 1); cbv iota; lia).
    rewrite lsum_scale, lsum_count_le by lia. apply Z.mul_le_mono_nonneg_l; lia. }
  rewrite <- SL. eapply Z.le_trans; [|exact SD].
  apply (lc_main (leaves (zt_g z)) (g_wt (zt_g z)) WNN
           (fun b i => b <=? zt_len z (g_code (zt_g z) i)) (fun b i => b <=? g_depth (zt_g z) i + 1)
           (rangeZ 1 7) (rangeZ 1 9)).
  - intros b _. apply light_len.
  - intros m Hm. pose proof (shapes_ok csz moz csz_len csz_nonneg T1 T2 T3) as SO.
    unfold ovf_ok in SO. cbv zeta in SO. rewrite forallb_forall in SO.
    pose proof leaves_le19.
    specialize (SO m ltac:(apply rangeZ_in; lia)). cbv beta in SO. apply Z.leb_le in SO.
    rewrite (lsum_ext _ (fun b => Z.max 0 (Np (repair 7 (hclamp csz moz)) b - m)) (rangeZ 1 7))
      by (intros b Ib; apply rangeZ_in in Ib; cbv beta; rewrite Np_eq by lia; reflexivity).
    rewrite (lsum_ext _ (fun b => Z.max 0 (Dc csz moz (b - 1) - m)) (rangeZ 1 9))
      by (intros b Ib; apply rangeZ_in in Ib; cbv beta; rewrite Dc_eq by lia; reflexivity).
    exact SO.
Qed.

End Ovf.
End Bl.
