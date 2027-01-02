(*                         (B2b): Huffman optimality for S5's code trees ([gtree_ok]): the tree's cost
   sum over leaves of weight * depth is at most the cost sum of weight * len of ANY length assignment on its leaves
   with 0 <= len <= K and Kraft (sum 2 ^ (K - len) <= 2 ^ K).  The classic merge-round induction over
   OverlayHuff3's [alive] / [rest]: at every merge time T that is not the middle of a sibling pair, every Kraft
   assignment on the nodes alive at T costs at least the weight of the internal nodes still to be born; one merge
   round is the exchange argument (raise the two lightest alive nodes to the deepest length, then merge them).
   NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import OverlayIface OverlayHuff1 OverlayHuff2 OverlayHuff3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** generic list-sum facts *)
Lemma lmax_le (sg : Z -> Z) (F : list Z) (M : Z) : 0 <= M -> (forall x, In x F -> sg x <= M) -> lmax sg F <= M.
Proof.
  induction F as [|y r IH]; cbn; intros H0 H; [lia|].
  pose proof (H y (or_introl eq_refl)). pose proof (IH H0 (fun x Hx => H x (or_intror Hx))). lia.
Qed.

Lemma lmax_nonneg (sg : Z -> Z) (F : list Z) : 0 <= lmax sg F.
Proof. induction F as [|y r IH]; cbn; lia. Qed.

Lemma lsum_point_out (c x : Z) (l : list Z) : ~ In x l -> lsum (fun z => if z =? x then c else 0) l = 0.
Proof.
  induction l as [|y r IH]; cbn; intros N; [reflexivity|].
  destruct (Z.eqb_spec y x) as [E|E]; [exfalso; apply N; left; exact E|].
  rewrite IH by (intros I; apply N; right; exact I). lia.
Qed.

Lemma lsum_point (c x : Z) (l : list Z) : NoDup l -> In x l -> lsum (fun z => if z =? x then c else 0) l = c.
Proof.
  induction l as [|y r IH]; cbn; intros ND I; [destruct I|].
  inversion ND as [|y' r' Ny NDr]; subst.
  destruct (Z.eqb_spec y x) as [E|E]; cbv iota.
  - subst y. rewrite lsum_point_out by exact Ny. lia.
  - destruct I as [I|I]; [congruence|]. rewrite IH by assumption. lia.
Qed.

Lemma lsum_upd1 (F G : Z -> Z) (x : Z) (l : list Z) : NoDup l -> In x l ->
  (forall z, In z l -> z <> x -> G z = F z) -> lsum G l = lsum F l + (G x - F x).
Proof.
  intros ND I E.
  rewrite (lsum_ext G (fun z => F z + (if z =? x then G x - F x else 0))).
  - rewrite lsum_add, lsum_point by assumption. reflexivity.
  - intros z Iz. destruct (Z.eqb_spec z x) as [Ez|Nz]; cbv iota; [subst z; lia|]. rewrite (E z Iz Nz). lia.
Qed.

Lemma lsum_upd2 (F G : Z -> Z) (x y : Z) (l : list Z) : NoDup l -> In x l -> In y l -> x <> y ->
  (forall z, In z l -> z <> x -> z <> y -> G z = F z) -> lsum G l = lsum F l + (G x - F x) + (G y - F y).
Proof.
  intros ND Ix Iy NE E.
  rewrite (lsum_ext G (fun z => (F z + (if z =? x then G x - F x else 0)) + (if z =? y then G y - F y else 0))).
  - rewrite lsum_add, lsum_add, !lsum_point by assumption. reflexivity.
  - intros z Iz. destruct (Z.eqb_spec z x) as [Ex|Nx]; destruct (Z.eqb_spec z y) as [Ey|Ny]; cbv iota.
    + exfalso. apply NE. congruence.
    + subst z. lia.
    + subst z. lia.
    + rewrite (E z Iz Nx Ny). lia.
Qed.

Section Opt.
Variable g : gtree.
Hypothesis GO : gtree_ok g.

Local Notation lo := (g_lo g).
Local Notation hi := (g_hi g).
Local Notation par := (g_par g).
Local Notation leaf := (g_leaf g).
Local Notation wt := (g_wt g).
Local Notation ext := (g_ext g).
Local Notation depth := (g_depth g).

(** ** the path-length identity: sum over leaves of weight * depth = sum of the internal weights *)
Lemma path_length : lsum (fun i => wt i * depth i) (leaves g) = lsum wt (internals g).
Proof.
  pose proof (lsum_nonroot_split g GO (fun i => wt i * depth i)) as S. cbv beta in S.
  rewrite (depth_root g GO), Z.mul_0_r, Z.add_0_r in S.
  pose proof (regroup g GO (fun i => wt i * depth i)) as R. cbv beta in R.
  rewrite (lsum_ext (fun p => lsum (fun c => if par c =? p then wt c * depth c else 0) (nonroot g))
                    (fun p => wt p + wt p * depth p) (internals g)) in R.
  - pose proof (lsum_add wt (fun p => wt p * depth p) (internals g)) as A. cbv beta in A. lia.
  - intros p Ip. cbv beta. apply (internals_in g GO) in Ip. destruct Ip as [Hp L].
    rewrite (lsum_ext _ (fun c => if par c =? p then wt c * (1 + depth p) else 0)).
    + destruct (children_sum g GO (fun c => wt c * (1 + depth p)) p Hp L) as (a & b & NE & Ha & Hb & Pa & Pb & E & W).
      cbv beta in E. rewrite E, W. ring.
    + intros c Ic. cbv beta. apply (nonroot_in g GO) in Ic. destruct (Z.eqb_spec (par c) p) as [E|E]; [|reflexivity].
      rewrite (depth_step g GO c Ic), E. reflexivity.
Qed.

(** ** births and merge times *)
Lemma born_leaf x : leaf x = true -> born g x = 0.
Proof. intros L. unfold born. rewrite L. reflexivity. Qed.

Lemma born_nonneg x : 0 <= born g x.
Proof.
  unfold born. destruct (leaf x); cbv iota; [lia|].
  pose proof (lmax_nonneg (fun c => if par c =? x then ext c else 0) (nonroot g)). lia.
Qed.

Lemma ext_child_lt_born c : lo < c <= hi -> ext c < born g (par c).
Proof.
  intros Hc. unfold born. rewrite (go_par_int g GO c Hc). cbv iota.
  pose proof (lmax_ge (fun c' => if par c' =? par c then ext c' else 0) (nonroot g) c
                ltac:(apply (nonroot_in g GO); exact Hc)) as M.
  cbv beta in M. rewrite Z.eqb_refl in M. cbv iota in M. lia.
Qed.

Lemma born_le_ext x : lo < x <= hi -> born g x <= ext x.
Proof.
  intros Hx. unfold born. destruct (leaf x) eqn:L; cbv iota; [exact (go_ext_nonneg g GO x Hx)|].
  destruct (go_two g GO x ltac:(unfold g_pos; lia) L) as (a & b & NE & Ha & Hb & Pa & Pb & _).
  pose proof (go_ext_par g GO a Ha ltac:(rewrite Pa; lia)) as Ea. rewrite Pa in Ea.
  pose proof (go_ext_nonneg g GO a Ha).
  enough (lmax (fun c => if par c =? x then ext c else 0) (nonroot g) <= ext x - 1) by lia.
  apply lmax_le; [lia|]. intros c Ic. cbv beta. apply (nonroot_in g GO) in Ic.
  destruct (Z.eqb_spec (par c) x) as [E|E]; cbv iota; [|lia].
  pose proof (go_ext_par g GO c Ic ltac:(rewrite E; lia)) as Ec. rewrite E in Ec. lia.
Qed.

Lemma born_child x : lo <= x <= hi -> leaf x = false ->
  exists c, lo < c <= hi /\ par c = x /\ ext c = born g x - 1.
Proof.
  intros Hx L.
  destruct (go_two g GO x ltac:(unfold g_pos; lia) L) as (a & b & NE & Ha & Hb & Pa & Pb & _).
  set (sg := fun c => if par c =? x then ext c else 0).
  assert (Bx : born g x = 1 + lmax sg (nonroot g)) by (unfold born, sg; rewrite L; reflexivity).
  assert (NE0 : nonroot g <> []).
  { intros N. pose proof (proj2 (nonroot_in g GO a) Ha) as I. rewrite N in I. destruct I. }
  assert (NN0 : forall y, In y (nonroot g) -> 0 <= sg y).
  { intros y Iy. unfold sg. cbv beta. apply (nonroot_in g GO) in Iy.
    destruct (par y =? x); cbv iota; [exact (go_ext_nonneg g GO y Iy)|lia]. }
  destruct (lmax_in sg (nonroot g) NE0 NN0) as (c & Ic & Ec).
  pose proof (lmax_ge sg (nonroot g) a ltac:(apply (nonroot_in g GO); exact Ha)) as Ma.
  unfold sg in Ec, Ma. cbv beta in Ec, Ma. rewrite Pa, Z.eqb_refl in Ma. cbv iota in Ma.
  fold sg in Ec, Ma.
  destruct (Z.eqb_spec (par c) x) as [E|E]; cbv iota in Ec.
  - exists c. apply (nonroot_in g GO) in Ic. split; [exact Ic|]. split; [exact E|]. lia.
  - exists a. split; [exact Ha|]. split; [exact Pa|]. pose proof (go_ext_nonneg g GO a Ha). lia.
Qed.

Lemma born_pos_child x t : lo <= x <= hi -> born g x = t + 1 -> 0 <= t ->
  exists c, lo < c <= hi /\ par c = x /\ ext c = t.
Proof.
  intros Hx B Ht. destruct (leaf x) eqn:L.
  - rewrite (born_leaf x L) in B. lia.
  - destruct (born_child x Hx L) as (c & Hc & Pc & Ec). exists c. split; [exact Hc|]. split; [exact Pc|]. lia.
Qed.

Lemma ext_lt_Tend x : lo < x <= hi -> ext x < Tend g.
Proof.
  intros Hx. remember (Z.to_nat (x - lo)) as n eqn:E. revert x Hx E.
  induction n as [n IH] using lt_wf_ind; intros x Hx E.
  pose proof (go_par_lt g GO x Hx) as P. pose proof (ext_child_lt_born x Hx) as B. unfold Tend.
  destruct (Z.eq_dec (par x) lo) as [R|R]; [rewrite R in B; exact B|].
  pose proof (born_le_ext (par x) ltac:(lia)) as Bp.
  pose proof (IH (Z.to_nat (par x - lo)) ltac:(lia) (par x) ltac:(lia) eq_refl) as IHp. unfold Tend in IHp. lia.
Qed.

Lemma born_le_Tend x : lo <= x <= hi -> born g x <= Tend g.
Proof.
  intros Hx. destruct (Z.eq_dec x lo) as [E|NE]; [subst x; unfold Tend; lia|].
  pose proof (born_le_ext x ltac:(lia)). pose proof (ext_lt_Tend x ltac:(lia)). lia.
Qed.

(** ** what is alive when *)
Lemma alive_spec T x : alive g T x = true <-> born g x <= T /\ (x = lo \/ T <= ext x).
Proof. unfold alive. rewrite andb_true_iff, orb_true_iff, Z.leb_le, Z.eqb_eq, Z.leb_le. tauto. Qed.

Lemma alive_zero x : lo <= x <= hi -> (alive g 0 x = true <-> leaf x = true).
Proof.
  intros Hx. rewrite alive_spec. split.
  - intros [B _]. destruct (leaf x) eqn:L; [reflexivity|]. exfalso.
    destruct (go_two g GO x ltac:(unfold g_pos; lia) L) as (a & b & NE & Ha & Hb & Pa & Pb & _).
    pose proof (ext_child_lt_born a Ha) as C. rewrite Pa in C. pose proof (go_ext_nonneg g GO a Ha). lia.
  - intros L. rewrite (born_leaf x L). split; [lia|].
    destruct (Z.eq_dec x lo) as [E|NE]; [left; exact E|].
    right. exact (go_ext_nonneg g GO x ltac:(lia)).
Qed.

Lemma rest_eq T : rest g T = lsum (fun p => if negb (leaf p) && (T <? born g p) then wt p else 0) (allpos g).
Proof. reflexivity. Qed.

Lemma rest_end T : Tend g <= T -> rest g T = 0.
Proof.
  intros HT. rewrite rest_eq. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros p Ip. cbv beta.
  apply (allpos_in g GO) in Ip. pose proof (born_le_Tend p Ip).
  replace (T <? born g p) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. reflexivity.
Qed.

Lemma rest_zero : rest g 0 = lsum wt (internals g).
Proof.
  rewrite rest_eq. unfold internals. rewrite lsum_filter. apply lsum_ext. intros p Ip. cbv beta.
  apply (allpos_in g GO) in Ip. destruct (leaf p) eqn:L; cbn [negb andb]; [reflexivity|].
  replace (0 <? born g p) with true; [reflexivity|]. symmetry. apply Z.ltb_lt.
  unfold born. rewrite L. cbv iota. pose proof (lmax_nonneg (fun c => if par c =? p then ext c else 0) (nonroot g)). lia.
Qed.

(** ** Kraft assignments on the alive nodes *)
Section K.
Variable K : Z.

Definition aok (T : Z) (sg : Z -> Z) : Prop :=
  (forall x, lo <= x <= hi -> alive g T x = true -> 0 <= sg x <= K) /\
  lsum (fun x => if alive g T x then 2 ^ (K - sg x) else 0) (allpos g) <= 2 ^ K.
Definition acost (T : Z) (sg : Z -> Z) : Z := lsum (fun x => if alive g T x then wt x * sg x else 0) (allpos g).
Definition QA (T : Z) : Prop := forall sg, aok T sg -> rest g T <= acost T sg.

Definition swp (sg : Z -> Z) (x y : Z) : Z -> Z := fun z => if z =? x then sg y else if z =? y then sg x else sg z.

Lemma swp_sum T (h : Z -> Z -> Z) sg x y : lo <= x <= hi -> lo <= y <= hi -> alive g T x = true -> alive g T y = true ->
  lsum (fun z => if alive g T z then h z (swp sg x y z) else 0) (allpos g)
  = lsum (fun z => if alive g T z then h z (sg z) else 0) (allpos g) + (h x (sg y) - h x (sg x)) + (h y (sg x) - h y (sg y)).
Proof.
  intros Hx Hy Ax Ay. destruct (Z.eq_dec x y) as [E|N].
  - subst y. rewrite (lsum_ext _ (fun z => if alive g T z then h z (sg z) else 0)); [lia|].
    intros z _. cbv beta. unfold swp. cbv beta. destruct (Z.eqb_spec z x) as [Ez|Ez]; [subst z|]; reflexivity.
  - rewrite (lsum_upd2 (fun z => if alive g T z then h z (sg z) else 0)
                       (fun z => if alive g T z then h z (swp sg x y z) else 0)
                       x y (allpos g) (allpos_nodup g) (proj2 (allpos_in g GO x) Hx) (proj2 (allpos_in g GO y) Hy) N).
    + cbv beta. unfold swp. cbv beta. rewrite Ax, Ay, Z.eqb_refl, Z.eqb_refl.
      replace (y =? x) with false by (symmetry; apply Z.eqb_neq; congruence). cbv iota. lia.
    + intros z _ Nx Ny. cbv beta. unfold swp. cbv beta.
      replace (z =? x) with false by (symmetry; apply Z.eqb_neq; exact Nx).
      replace (z =? y) with false by (symmetry; apply Z.eqb_neq; exact Ny). reflexivity.
Qed.

Lemma swp_ok T sg x y : lo <= x <= hi -> lo <= y <= hi -> alive g T x = true -> alive g T y = true ->
  aok T sg -> aok T (swp sg x y).
Proof.
  intros Hx Hy Ax Ay OK. unfold aok in *. destruct OK as [Bd Kr]. split.
  - intros z Hz Az. unfold swp. cbv beta.
    destruct (z =? x); cbv iota; [exact (Bd y Hy Ay)|].
    destruct (z =? y); cbv iota; [exact (Bd x Hx Ax)|exact (Bd z Hz Az)].
  - pose proof (swp_sum T (fun _ v => 2 ^ (K - v)) sg x y Hx Hy Ax Ay) as S. cbv beta in S. lia.
Qed.

Lemma swp_cost T sg x y : lo <= x <= hi -> lo <= y <= hi -> alive g T x = true -> alive g T y = true ->
  wt x <= wt y -> sg x <= sg y -> acost T (swp sg x y) <= acost T sg.
Proof.
  intros Hx Hy Ax Ay W S. unfold acost.
  pose proof (swp_sum T (fun z v => wt z * v) sg x y Hx Hy Ax Ay) as E. cbv beta in E. rewrite E. nia.
Qed.

Lemma qa_end T : Tend g <= T -> QA T.
Proof.
  intros HT sg OK. unfold aok in OK. destruct OK as [Bd _]. rewrite (rest_end T HT). unfold acost.
  apply lsum_nonneg. intros x Ix. cbv beta. apply (allpos_in g GO) in Ix.
  destruct (alive g T x) eqn:A; cbv iota; [|lia].
  pose proof (Bd x Ix A). pose proof (wt_nonneg g GO x Ix). nia.
Qed.

Lemma qa_skip T : 0 <= T -> T < Tend g -> (forall x, lo < x <= hi -> ext x <> T) -> QA (T + 1) -> QA T.
Proof.
  intros HT0 HTe NO Q sg OK.
  assert (AS : forall x, lo <= x <= hi -> alive g (T + 1) x = alive g T x).
  { intros x Hx. apply eq_true_iff_eq. rewrite !alive_spec.
    assert (born g x <> T + 1).
    { intros B. destruct (born_pos_child x T Hx B HT0) as (c & Hc & _ & Ec). exact (NO c Hc Ec). }
    destruct (Z.eq_dec x lo) as [E|E]; [split; intros [B C]; split; [lia|left; exact E|lia|left; exact E]|].
    assert (ext x <> T) by (apply NO; lia).
    split; intros [B C]; (split; [lia|]); destruct C as [C|C]; [left; exact C|right; lia|left; exact C|right; lia]. }
  assert (RS : rest g (T + 1) = rest g T).
  { rewrite !rest_eq. apply lsum_ext. intros q Iq. cbv beta. apply (allpos_in g GO) in Iq.
    assert (born g q <> T + 1).
    { intros B. destruct (born_pos_child q T Iq B HT0) as (c & Hc & _ & Ec). exact (NO c Hc Ec). }
    destruct (negb (leaf q)); cbn [andb]; [|reflexivity].
    destruct (Z.ltb_spec (T + 1) (born g q)); destruct (Z.ltb_spec T (born g q)); cbv iota; lia. }
  rewrite <- RS.
  assert (CS : acost (T + 1) sg = acost T sg).
  { unfold acost. apply lsum_ext. intros x Ix. cbv beta. apply (allpos_in g GO) in Ix. rewrite (AS x Ix). reflexivity. }
  rewrite <- CS. apply Q. unfold aok in *. destruct OK as [Bd Kr]. split.
  - intros x Hx A. rewrite (AS x Hx) in A. exact (Bd x Hx A).
  - rewrite (lsum_ext _ (fun x => if alive g T x then 2 ^ (K - sg x) else 0)); [exact Kr|].
    intros x Ix. cbv beta. apply (allpos_in g GO) in Ix. rewrite (AS x Ix). reflexivity.
Qed.

(** ** one merge round: the exchange argument *)
Section Merge.
Variables T a b : Z.
Hypothesis HT0 : 0 <= T.
Hypothesis HTe : T < Tend g.
Hypothesis Ha : lo < a <= hi.
Hypothesis Hb : lo < b <= hi.
Hypothesis NEab : a <> b.
Hypothesis Pab : par b = par a.
Hypothesis Ea : ext a = T.
Hypothesis Eb : ext b = T + 1.

Lemma m_only c : lo < c <= hi -> par c = par a -> c = a \/ c = b.
Proof.
  intros Hc Pc. destruct (sibling g GO a Ha) as (b0 & Hb0 & N0 & P0 & ONLY & _).
  destruct (ONLY b Hb Pab) as [E|E]; [congruence|]. subst b0. exact (ONLY c Hc Pc).
Qed.

Lemma m_wt : wt (par a) = wt a + wt b.
Proof.
  destruct (sibling g GO a Ha) as (b0 & Hb0 & N0 & P0 & ONLY & _ & W0).
  destruct (ONLY b Hb Pab) as [E|E]; [congruence|]. subst b0. exact W0.
Qed.

Lemma m_born : born g (par a) = T + 2.
Proof.
  unfold born. rewrite (go_par_int g GO a Ha). cbv iota.
  enough (lmax (fun c => if par c =? par a then ext c else 0) (nonroot g) = T + 1) by lia.
  apply Z.le_antisymm.
  - apply lmax_le; [lia|]. intros c Ic. cbv beta. apply (nonroot_in g GO) in Ic.
    destruct (Z.eqb_spec (par c) (par a)) as [E|E]; cbv iota; [|lia].
    destruct (m_only c Ic E) as [F|F]; subst c; lia.
  - pose proof (lmax_ge (fun c => if par c =? par a then ext c else 0) (nonroot g) b
                  ltac:(apply (nonroot_in g GO); exact Hb)) as M.
    cbv beta in M. rewrite Pab, Z.eqb_refl in M. cbv iota in M. lia.
Qed.

Lemma m_born_ne x : lo <= x <= hi -> x <> par a -> born g x <> T + 1 /\ born g x <> T + 2.
Proof.
  intros Hx Nx. split; intros B.
  - destruct (born_pos_child x T Hx B HT0) as (c & Hc & Pc & Ec).
    assert (c = a) by (apply (go_ext_inj g GO c a Hc Ha); lia). subst c. congruence.
  - destruct (born_pos_child x (T + 1) Hx ltac:(lia) ltac:(lia)) as (c & Hc & Pc & Ec).
    assert (c = b) by (apply (go_ext_inj g GO c b Hc Hb); lia). subst c. congruence.
Qed.

Lemma m_b_born : born g b <= T.
Proof.
  pose proof (born_le_ext b Hb).
  destruct (Z.eq_dec (born g b) (T + 1)) as [B|B]; [|lia].
  exfalso. destruct (born_pos_child b T ltac:(lia) B HT0) as (c & Hc & Pc & Ec).
  assert (c = a) by (apply (go_ext_inj g GO c a Hc Ha); lia). subst c.
  pose proof (go_par_lt g GO b Hb) as P. rewrite Pab, Pc in P. lia.
Qed.

Lemma m_alive_a : alive g T a = true.
Proof. apply alive_spec. split; [pose proof (born_le_ext a Ha); lia | right; lia]. Qed.

Lemma m_alive_b : alive g T b = true.
Proof. apply alive_spec. split; [exact m_b_born | right; lia]. Qed.

Lemma m_alive_p : alive g T (par a) = false.
Proof. apply not_true_iff_false. rewrite alive_spec, m_born. intros [B _]. lia. Qed.

Lemma m_alive2_a : alive g (T + 2) a = false.
Proof. apply not_true_iff_false. rewrite alive_spec. intros [_ [E|E]]; lia. Qed.

Lemma m_alive2_b : alive g (T + 2) b = false.
Proof. apply not_true_iff_false. rewrite alive_spec. intros [_ [E|E]]; lia. Qed.

Lemma m_alive2_p : alive g (T + 2) (par a) = true.
Proof.
  apply alive_spec. rewrite m_born. split; [lia|].
  destruct (Z.eq_dec (par a) lo) as [E|E]; [left; exact E|right].
  pose proof (go_ext_par g GO b Hb ltac:(rewrite Pab; pose proof (go_par_lt g GO a Ha); lia)) as X.
  rewrite Pab in X. lia.
Qed.

Lemma m_alive_same x : lo <= x <= hi -> x <> a -> x <> b -> x <> par a -> alive g (T + 2) x = alive g T x.
Proof.
  intros Hx Na Nb Np. apply eq_true_iff_eq. rewrite !alive_spec.
  destruct (m_born_ne x Hx Np) as [B1 B2].
  destruct (Z.eq_dec x lo) as [E|E]; [split; intros [B C]; split; [lia|left; exact E|lia|left; exact E]|].
  assert (ext x <> T) by (intros X; apply Na; apply (go_ext_inj g GO x a ltac:(lia) Ha); lia).
  assert (ext x <> T + 1) by (intros X; apply Nb; apply (go_ext_inj g GO x b ltac:(lia) Hb); lia).
  split; intros [B C]; (split; [lia|]); destruct C as [C|C]; [left; exact C|right; lia|left; exact C|right; lia].
Qed.

Lemma m_rest : rest g T = rest g (T + 2) + wt (par a).
Proof.
  rewrite !rest_eq.
  rewrite (lsum_upd1 (fun q => if negb (leaf q) && (T + 2 <? born g q) then wt q else 0)
                     (fun q => if negb (leaf q) && (T <? born g q) then wt q else 0) (par a) (allpos g)
                     (allpos_nodup g) (proj2 (allpos_in g GO (par a)) ltac:(pose proof (go_par_lt g GO a Ha); lia))).
  - cbv beta. rewrite (go_par_int g GO a Ha), m_born. cbn [negb andb].
    replace (T + 2 <? T + 2) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (T <? T + 2) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota. lia.
  - intros q Iq Nq. cbv beta. apply (allpos_in g GO) in Iq. destruct (m_born_ne q Iq Nq) as [B1 B2].
    destruct (negb (leaf q)); cbn [andb]; [|reflexivity].
    destruct (Z.ltb_spec (T + 2) (born g q)); destruct (Z.ltb_spec T (born g q)); cbv iota; lia.
Qed.

Lemma m_light x : lo <= x <= hi -> alive g T x = true -> x <> a -> wt a <= wt x /\ (x <> b -> wt b <= wt x).
Proof.
  intros Hx Ax Na. apply alive_spec in Ax. destruct Ax as [Bx Cx].
  assert (Nlo : x <> lo) by (intros E; subst x; unfold Tend in HTe; lia).
  assert (Hx' : lo < x <= hi) by lia.
  assert (Ext : T <= ext x) by (destruct Cx; [contradiction|assumption]).
  assert (ext x <> T) by (intros E; apply Na; apply (go_ext_inj g GO x a Hx' Ha); lia).
  assert (G : forall i, lo < i <= hi -> T <= ext i -> ext i < ext x -> wt i <= wt x).
  { intros i Hi Ti Lt. apply (go_greedy g GO i x Hi Hx' Lt).
    destruct (leaf x) eqn:L; [left; reflexivity|right].
    destruct (born_child x Hx L) as (c & Hc & Pc & Ec). exists c. split; [exact Hc|]. split; [exact Pc|]. lia. }
  split; [apply G; [exact Ha|lia|lia]|].
  intros Nb. assert (ext x <> T + 1) by (intros E; apply Nb; apply (go_ext_inj g GO x b Hx' Hb); lia).
  apply G; [exact Hb|lia|lia].
Qed.

(** sums over the alive nodes, split around a, b (at T) and par a (at T + 2) *)
Definition rk (h : Z -> Z -> Z) (s : Z -> Z) : Z :=
  lsum (fun z => if alive g T z && negb (z =? a) && negb (z =? b) then h z (s z) else 0) (allpos g).

Lemma dec2 h s : lsum (fun z => if alive g T z then h z (s z) else 0) (allpos g) = rk h s + h a (s a) + h b (s b).
Proof.
  unfold rk.
  rewrite (lsum_upd2 (fun z => if alive g T z && negb (z =? a) && negb (z =? b) then h z (s z) else 0)
                     (fun z => if alive g T z then h z (s z) else 0) a b (allpos g) (allpos_nodup g)
                     (proj2 (allpos_in g GO a) ltac:(lia)) (proj2 (allpos_in g GO b) ltac:(lia)) NEab).
  - cbv beta. rewrite m_alive_a, m_alive_b, Z.eqb_refl, Z.eqb_refl.
    replace (b =? a) with false by (symmetry; apply Z.eqb_neq; congruence).
    cbn [andb negb]. lia.
  - intros z _ Na Nb. cbv beta.
    replace (z =? a) with false by (symmetry; apply Z.eqb_neq; exact Na).
    replace (z =? b) with false by (symmetry; apply Z.eqb_neq; exact Nb).
    cbn [negb]. rewrite !andb_true_r. reflexivity.
Qed.

Lemma dec1 h s : lsum (fun z => if alive g (T + 2) z then h z (s z) else 0) (allpos g) = rk h s + h (par a) (s (par a)).
Proof.
  unfold rk.
  rewrite (lsum_upd1 (fun z => if alive g T z && negb (z =? a) && negb (z =? b) then h z (s z) else 0)
                     (fun z => if alive g (T + 2) z then h z (s z) else 0) (par a) (allpos g) (allpos_nodup g)
                     (proj2 (allpos_in g GO (par a)) ltac:(pose proof (go_par_lt g GO a Ha); lia))).
  - cbv beta. rewrite m_alive2_p, m_alive_p. cbn [andb]. lia.
  - intros z Iz Np. cbv beta. apply (allpos_in g GO) in Iz.
    destruct (Z.eqb_spec z a) as [E|Na].
    + subst z. rewrite m_alive2_a, m_alive_a. cbn [andb negb]. reflexivity.
    + destruct (Z.eqb_spec z b) as [E|Nb].
      * subst z. rewrite m_alive2_b, m_alive_b. cbn [andb negb]. reflexivity.
      * cbn [negb]. rewrite !andb_true_r, (m_alive_same z Iz Na Nb Np). reflexivity.
Qed.

Lemma rk_ext h s s' : (forall z, lo <= z <= hi -> alive g T z = true -> z <> a -> z <> b -> s z = s' z) ->
  rk h s = rk h s'.
Proof.
  intros E. unfold rk. apply lsum_ext. intros z Iz. cbv beta. apply (allpos_in g GO) in Iz.
  destruct (alive g T z) eqn:A; cbn [andb]; [|reflexivity].
  destruct (Z.eqb_spec z a) as [Ez|Na]; cbn [negb andb]; [reflexivity|].
  destruct (Z.eqb_spec z b) as [Ez|Nb]; cbn [negb andb]; [reflexivity|].
  rewrite (E z Iz A Na Nb). reflexivity.
Qed.

Lemma rk_scale (s : Z -> Z) (m : Z) : 0 <= m <= K ->
  (forall z, lo <= z <= hi -> alive g T z = true -> z <> a -> z <> b -> 0 <= s z <= m) ->
  rk (fun _ v => 2 ^ (K - v)) s
  = 2 ^ (K - m) * lsum (fun z => if alive g T z && negb (z =? a) && negb (z =? b) then 2 ^ (m - s z) else 0) (allpos g).
Proof.
  intros Hm Bs. unfold rk. rewrite <- lsum_scale. apply lsum_ext. intros z Iz. cbv beta. apply (allpos_in g GO) in Iz.
  destruct (alive g T z && negb (z =? a) && negb (z =? b)) eqn:C; cbv iota; [|lia].
  apply andb_true_iff in C as [C Nb]. apply andb_true_iff in C as [A Na].
  apply negb_true_iff, Z.eqb_neq in Na. apply negb_true_iff, Z.eqb_neq in Nb.
  pose proof (Bs z Iz A Na Nb). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma m_step : QA (T + 2) -> QA T.
Proof using All.
  intros Q2 sg OK. pose proof OK as OK0. unfold aok in OK0. destruct OK0 as [Bd Kr].
  assert (PA : lo <= a <= hi) by lia. assert (PB : lo <= b <= hi) by lia.
  pose proof m_alive_a as Aa. pose proof m_alive_b as Ab.
  set (FL := forest g T).
  assert (FLin : forall x, In x FL <-> lo <= x <= hi /\ alive g T x = true).
  { intros x. unfold FL, forest. rewrite filter_In, (allpos_in g GO). tauto. }
  (* u: a longest alive node *)
  assert (NE0 : FL <> []).
  { intros N. pose proof (proj2 (FLin a) (conj PA Aa)) as I. rewrite N in I. destruct I. }
  assert (NN0 : forall x, In x FL -> 0 <= sg x).
  { intros x Ix. apply FLin in Ix. destruct Ix as [Hx Ax]. exact (proj1 (Bd x Hx Ax)). }
  destruct (lmax_in sg FL NE0 NN0) as (u & Iu & Eu).
  apply FLin in Iu. destruct Iu as [Hu Au].
  assert (Mu : forall x, lo <= x <= hi -> alive g T x = true -> sg x <= sg u).
  { intros x Hx Ax. rewrite Eu. apply lmax_ge. apply FLin. exact (conj Hx Ax). }
  set (sg1 := swp sg a u).
  assert (OK1 : aok T sg1) by (unfold sg1; exact (swp_ok T sg a u PA Hu Aa Au OK)).
  assert (C1 : acost T sg1 <= acost T sg).
  { unfold sg1. apply (swp_cost T sg a u PA Hu Aa Au).
    - destruct (Z.eq_dec u a) as [E|N]; [subst u; lia|]. exact (proj1 (m_light u Hu Au N)).
    - exact (Mu a PA Aa). }
  assert (S1a : sg1 a = sg u) by (unfold sg1, swp; cbv beta; rewrite Z.eqb_refl; reflexivity).
  assert (M1 : forall x, lo <= x <= hi -> alive g T x = true -> sg1 x <= sg u).
  { intros x Hx Ax. unfold sg1, swp. cbv beta.
    destruct (x =? a); cbv iota; [lia|]. destruct (x =? u); cbv iota; apply Mu; assumption. }
  pose proof OK1 as OK1'. unfold aok in OK1'. destruct OK1' as [Bd1 _].
  (* v: a longest alive node other than a, under sg1 *)
  set (FL2 := filter (fun x => negb (x =? a)) FL).
  assert (FL2in : forall x, In x FL2 <-> (lo <= x <= hi /\ alive g T x = true) /\ x <> a).
  { intros x. unfold FL2. rewrite filter_In, FLin, negb_true_iff, Z.eqb_neq. tauto. }
  assert (NE2 : FL2 <> []).
  { intros N. pose proof (proj2 (FL2in b) (conj (conj PB Ab) (not_eq_sym NEab))) as I. rewrite N in I. destruct I. }
  assert (NN2 : forall x, In x FL2 -> 0 <= sg1 x).
  { intros x Ix. apply FL2in in Ix. destruct Ix as [[Hx Ax] _]. exact (proj1 (Bd1 x Hx Ax)). }
  destruct (lmax_in sg1 FL2 NE2 NN2) as (v & Iv & Ev).
  apply FL2in in Iv. destruct Iv as [[Hv Av] Nva].
  assert (M2 : forall x, lo <= x <= hi -> alive g T x = true -> x <> a -> sg1 x <= sg1 v).
  { intros x Hx Ax Nx. rewrite Ev. apply lmax_ge. apply FL2in. exact (conj (conj Hx Ax) Nx). }
  set (sg2 := swp sg1 b v).
  assert (OK2 : aok T sg2) by (unfold sg2; exact (swp_ok T sg1 b v PB Hv Ab Av OK1)).
  assert (C2 : acost T sg2 <= acost T sg1).
  { unfold sg2. apply (swp_cost T sg1 b v PB Hv Ab Av).
    - destruct (Z.eq_dec v b) as [E|N]; [subst v; lia|]. exact (proj2 (m_light v Hv Av Nva) N).
    - exact (M2 b PB Ab (not_eq_sym NEab)). }
  assert (S2a : sg2 a = sg u).
  { unfold sg2, swp. cbv beta.
    replace (a =? b) with false by (symmetry; apply Z.eqb_neq; exact NEab).
    replace (a =? v) with false by (symmetry; apply Z.eqb_neq; congruence). cbv iota. exact S1a. }
  assert (S2b : sg2 b = sg1 v) by (unfold sg2, swp; cbv beta; rewrite Z.eqb_refl; reflexivity).
  assert (M3 : forall x, lo <= x <= hi -> alive g T x = true -> x <> a -> sg2 x <= sg1 v).
  { intros x Hx Ax Nx. unfold sg2, swp. cbv beta.
    destruct (Z.eqb_spec x b) as [E|Nb]; cbv iota; [lia|].
    destruct (Z.eqb_spec x v) as [E|Nv]; cbv iota; [exact (M2 b PB Ab (not_eq_sym NEab))|exact (M2 x Hx Ax Nx)]. }
  pose proof OK2 as OK2'. unfold aok in OK2'. destruct OK2' as [Bd2 Kr2].
  assert (m2b : 0 <= sg1 v <= K) by exact (Bd1 v Hv Av).
  assert (m2le : sg1 v <= sg u) by exact (M1 v Hv Av).
  (* the Kraft room: the alive nodes other than a, b fill a multiple of 2 ^ (K - sg1 v) *)
  pose proof (dec2 (fun _ w => 2 ^ (K - w)) sg2) as K2. cbv beta in K2. rewrite S2a, S2b in K2.
  assert (RS : rk (fun _ w => 2 ^ (K - w)) sg2
               = 2 ^ (K - sg1 v) * lsum (fun z => if alive g T z && negb (z =? a) && negb (z =? b)
                                                 then 2 ^ (sg1 v - sg2 z) else 0) (allpos g)).
  { apply rk_scale; [exact m2b|]. intros z Hz Az Na Nb. split; [exact (proj1 (Bd2 z Hz Az))|exact (M3 z Hz Az Na)]. }
  set (s := lsum (fun z => if alive g T z && negb (z =? a) && negb (z =? b) then 2 ^ (sg1 v - sg2 z) else 0) (allpos g))
    in RS.
  assert (s0 : 0 <= s).
  { unfold s. apply lsum_nonneg. intros z _. cbv beta.
    destruct (alive g T z && negb (z =? a) && negb (z =? b)); cbv iota; [apply Z.pow_nonneg; lia|lia]. }
  assert (HP : 0 < 2 ^ (K - sg1 v)) by (apply Z.pow_pos_nonneg; lia).
  assert (HQ : 0 < 2 ^ (K - sg u)) by (apply Z.pow_pos_nonneg; [lia|]; pose proof (Bd u Hu Au); lia).
  assert (HK : 2 ^ K = 2 ^ (K - sg1 v) * 2 ^ (sg1 v)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Hs : s + 2 <= 2 ^ (sg1 v)).
  { assert (s + 1 < 2 ^ (sg1 v)); [|lia].
    apply (proj2 (Z.mul_lt_mono_pos_l (2 ^ (K - sg1 v)) (s + 1) (2 ^ (sg1 v)) HP)). rewrite <- HK. lia. }
  assert (m2pos : 1 <= sg1 v).
  { destruct (Z.eq_dec (sg1 v) 0) as [E|E]; [|lia]. rewrite E in Hs. change (2 ^ 0) with 1 in Hs. lia. }
  (* the merged assignment *)
  set (sg' := fun z => if z =? par a then sg1 v - 1 else sg2 z).
  assert (SE : forall z, lo <= z <= hi -> alive g T z = true -> z <> a -> z <> b -> sg' z = sg2 z).
  { intros z Hz Az Na Nb. unfold sg'. destruct (Z.eqb_spec z (par a)) as [E|Np]; cbv iota; [|reflexivity].
    subst z. rewrite m_alive_p in Az. discriminate. }
  assert (OK' : aok (T + 2) sg').
  { unfold aok. split.
    - intros x Hx Ax. unfold sg'. destruct (Z.eqb_spec x (par a)) as [E|Np]; cbv iota; [lia|].
      assert (Na : x <> a) by (intros E; subst x; rewrite m_alive2_a in Ax; discriminate).
      assert (Nb : x <> b) by (intros E; subst x; rewrite m_alive2_b in Ax; discriminate).
      rewrite (m_alive_same x Hx Na Nb Np) in Ax. exact (Bd2 x Hx Ax).
    - pose proof (dec1 (fun _ w => 2 ^ (K - w)) sg') as K1. cbv beta in K1. rewrite K1.
      rewrite (rk_ext (fun _ w => 2 ^ (K - w)) sg' sg2 SE).
      unfold sg'. cbv beta. rewrite Z.eqb_refl. cbv iota.
      replace (K - (sg1 v - 1)) with (Z.succ (K - sg1 v)) by lia. rewrite Z.pow_succ_r by lia.
      rewrite RS, HK.
      pose proof (Z.mul_le_mono_nonneg_l (s + 2) (2 ^ (sg1 v)) (2 ^ (K - sg1 v)) ltac:(lia) Hs). lia. }
  (* costs *)
  pose proof (Q2 sg' OK') as R2. unfold acost in R2.
  pose proof (dec1 (fun z w => wt z * w) sg') as D1. cbv beta in D1. rewrite D1 in R2.
  rewrite (rk_ext (fun z w => wt z * w) sg' sg2 SE) in R2.
  unfold sg' in R2. cbv beta in R2. rewrite Z.eqb_refl in R2. cbv iota in R2.
  pose proof (dec2 (fun z w => wt z * w) sg2) as D2. cbv beta in D2. rewrite S2a, S2b in D2.
  unfold acost in C1, C2 |- *. rewrite D2 in C2.
  pose proof m_rest as MR. pose proof m_wt as MW. pose proof (wt_nonneg g GO a PA) as Wa.
  pose proof (Z.mul_le_mono_nonneg_l (sg1 v) (sg u) (wt a) Wa m2le) as Mm.
  rewrite MW in R2, MR. nia.
Qed.

End Merge.

Lemma ext_dec T : {exists x, lo < x <= hi /\ ext x = T} + {forall x, lo < x <= hi -> ext x <> T}.
Proof.
  destruct (existsb (fun x => ext x =? T) (nonroot g)) eqn:E.
  - left. apply existsb_exists in E. destruct E as (x & Ix & Ex). apply Z.eqb_eq in Ex.
    apply (nonroot_in g GO) in Ix. exists x. split; assumption.
  - right. intros x Hx Ex. apply not_true_iff_false in E. apply E. apply existsb_exists.
    exists x. split; [apply (nonroot_in g GO); exact Hx | apply Z.eqb_eq; exact Ex].
Qed.

Theorem QA_all : forall n T, Z.to_nat (Tend g - T) = n -> 0 <= T -> ~ mid g T -> QA T.
Proof.
  intros n. induction n as [n IH] using lt_wf_ind. intros T En HT0 NM.
  destruct (Z_lt_le_dec T (Tend g)) as [Lt|Ge]; [|exact (qa_end T Ge)].
  destruct (ext_dec T) as [(a & Ha & Ea)|NO].
  - destruct (sibling g GO a Ha) as (b & Hb & Nba & Pba & ONLY & SX & _).
    destruct SX as [SX|SX].
    + exfalso. apply NM. exists b, a. split; [exact Hb|]. split; [exact Ha|]. split; [exact Nba|].
      split; [congruence|]. split; lia.
    + apply (m_step T a b HT0 Lt Ha Hb (not_eq_sym Nba) Pba Ea ltac:(lia)).
      apply (IH (Z.to_nat (Tend g - (T + 2)))); [lia|reflexivity|lia|].
      intros (a' & b' & Ha' & Hb' & N' & P' & E1 & E2).
      assert (a' = b) by (apply (go_ext_inj g GO a' b Ha' Hb); lia). subst a'.
      destruct (ONLY b' Hb' ltac:(congruence)) as [E|E]; subst b'; [lia|congruence].
  - apply (qa_skip T HT0 Lt NO). apply (IH (Z.to_nat (Tend g - (T + 1)))); [lia|reflexivity|lia|].
    intros (a' & b' & Ha' & Hb' & N' & P' & E1 & E2). exact (NO a' Ha' ltac:(lia)).
Qed.

(** ** Huffman optimality *)
Theorem huff_opt (sg : Z -> Z) :
  (forall x, In x (leaves g) -> 0 <= sg x <= K) ->
  lsum (fun x => 2 ^ (K - sg x)) (leaves g) <= 2 ^ K ->
  lsum (fun i => wt i * depth i) (leaves g) <= lsum (fun x => wt x * sg x) (leaves g).
Proof using g GO K.
  intros B Kr. rewrite path_length, <- rest_zero.
  assert (E : forall h : Z -> Z, lsum h (leaves g) = lsum (fun x => if alive g 0 x then h x else 0) (allpos g)).
  { intros h. unfold leaves. rewrite lsum_filter. apply lsum_ext. intros x Ix. cbv beta. apply (allpos_in g GO) in Ix.
    replace (alive g 0 x) with (leaf x); [reflexivity|]. apply eq_true_iff_eq. rewrite alive_zero by exact Ix. tauto. }
  rewrite (E (fun x => wt x * sg x)). cbv beta.
  pose proof (QA_all (Z.to_nat (Tend g - 0)) 0 eq_refl ltac:(lia)) as Q.
  assert (NM : ~ mid g 0).
  { intros (a & b & Ha & Hb & _ & _ & Ea & _). pose proof (go_ext_nonneg g GO a Ha). lia. }
  specialize (Q NM sg). unfold acost in Q. apply Q. unfold aok. split.
  - intros x Hx Ax. apply B. apply (leaves_in g GO). split; [exact Hx|]. apply alive_zero; assumption.
  - rewrite (E (fun x => 2 ^ (K - sg x))) in Kr. cbv beta in Kr. exact Kr.
Qed.

End K.
End Opt.
