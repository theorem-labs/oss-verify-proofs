(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpecANRa — NR-a: the accounting invariant of the narrowed ASan model and its node facts (          ,
                 each memory node is granted under an accounting invariant, then a tree induction).                ,
                   NEW.

    [INV A m g]: the model [m] can still grant every request a spend of [g] can make.
    - the address space: the interval lists are well formed (BackingAlgebra.model_ivs_wf, with the stack top at
      or above the ASan ceiling), the maps are pairwise apart ([disj]), each runtime reservation (the primary space
      R = [a_rb, a_rb + A_RSZ) and the chunk table's block PAB) lies inside ONE map and clear of the image's
      reservations, R and PAB are apart and below the ceiling;
    - the touch ghost: [MInv A m] (AsanAcct: every materialized page is an allowed page of [A], so touches cost at
      most [A_bytes A]);
    - the budget: eager use + RES + A_bytes A + g fits under the limit, where RES counts the bytes of R and PAB that
      are not charged yet (still no-access or lazy), so every MAP_FIXED commit inside R / PAB is prepaid;
    - the placement (       ,     route (b2)): a witness list of pairwise apart free intervals of the placement
      rule's second window [task_unmapped_base, alloc_top) whose excess over WP pays for the budget
      (AS.AsanGapWit), so a grant of any length the budget allows finds a free gap; a munmap, which only frees,
      keeps the witness, and a grant cuts it (one split at most).
    PART 1 (this file, sections 1-4): the frames, the invariant, the observable nodes, madvise and munmap. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Madvise.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Placement.   (*          the lps 7706 placement rule *)
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct Asan.AS.AsanCeil
  Asan.AS.AsanPlacement.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.BackingAlgebra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanGapWit.   (*         (    b2): the
  cut-proof placement witness *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.NodesA_mm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtMSpecA AsanUbsan.ZL2.RtMSpecASpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtPairMem.   (*
  RtPairMem.obs_vm_eq for obs_vm3 *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation BB := BackingAlgebra.B.
Local Notation SS := BackingAlgebra.S.
Local Notation covd := BackingAlgebra.covered.
Local Notation inr := BackingAlgebra.in_rng.
Local Notation zcnt := BackingAlgebra.zcount.

(** ** 1. Small facts *)

Lemma u64l : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. exact BackingAlgebra.fg_lit. Qed.

Lemma wrange : forall (w : word), 0 <= bv_unsigned w < 2 ^ 64.
Proof. intros w. pose proof (bv_unsigned_in_range 64 w) as H. unfold bv_modulus in H. exact H. Qed.

Lemma pru_ge : forall z, z <= page_round_up_Z z.
Proof.
  intros z. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)).
  lia.
Qed.

Lemma pru_lt : forall z, page_round_up_Z z < z + 4096.
Proof.
  intros z. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)).
  lia.
Qed.

Lemma pru_al : forall z, page_round_up_Z z mod 4096 = 0.
Proof. intros z. unfold page_round_up_Z, page_size. apply Z_mod_mult. Qed.

Lemma pru_le_al : forall z p, p mod 4096 = 0 -> z <= p -> page_round_up_Z z <= p.
Proof.
  intros z p Hp Hzp. unfold page_round_up_Z, page_size in *.
  remember (p / 4096) as q eqn:Hqdef.
  assert (Hq : p = 4096 * q) by (subst q; pose proof (Z.div_mod p 4096 ltac:(lia)); lia).
  assert (Hle : (z + 4096 - 1) / 4096 < q + 1) by (apply Z.div_lt_upper_bound; lia).
  remember ((z + 4096 - 1) / 4096) as k eqn:Hkdef.
  nia.
Qed.

Lemma map_has_In' : forall maps a n, map_has maps a n = true -> In (a, n) maps.
Proof.
  intros maps a n H. unfold map_has in H.
  apply existsb_exists in H as [[b s] [Hin Hb]].
  apply andb_true_iff in Hb as [H1 H2]. cbn [fst snd] in *.
  apply bv_eqb_eq in H1. apply bv_eqb_eq in H2. subst. exact Hin.
Qed.

Lemma w_is0_true : forall w, w_is0 w = true -> bv_unsigned w = 0.
Proof. intros w H. unfold w_is0 in H. apply bv_eqb_eq in H. subst w. reflexivity. Qed.

Lemma errno_of_small : forall r, bv_unsigned r < 2 ^ 64 - 4095 -> errno_of r = None.
Proof. intros r H. unfold errno_of. destruct (2 ^ 64 - 4095 <=? bv_unsigned r) eqn:E; [apply Z.leb_le in E; lia| reflexivity]. Qed.

Ltac bdecomp H :=
  repeat match type of H with
  | (_ && _) = true => let H' := fresh H in apply andb_prop in H as [H H']
  | (_ || _) = true => apply orb_prop in H
  end.

(** ** 2. Apart maps *)

Definition apart (e e' : word * word) : Prop := BB e + SS e <= BB e' \/ BB e' + SS e' <= BB e.

Fixpoint disj (l : list (word * word)) : Prop :=
  match l with [] => True | e :: r => (forall e', In e' r -> apart e e') /\ disj r end.

Lemma apart_sym : forall e e', apart e e' -> apart e' e.
Proof. unfold apart. intros e e' [H|H]; [right|left]; exact H. Qed.

Lemma disj_two : forall l x y, disj l -> In x l -> In y l -> x <> y -> apart x y.
Proof.
  induction l as [|e l IH]; intros x y Hd Hx Hy Hne; [destruct Hx|].
  destruct Hd as [He Hd]. destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - congruence.
  - exact (He y Hy).
  - exact (apart_sym _ _ (He x Hx)).
  - exact (IH x y Hd Hx Hy Hne).
Qed.

Lemma disj_filter : forall f l, disj l -> disj (List.filter f l).
Proof.
  induction l as [|e l IH]; intros Hd; [exact I|]. destruct Hd as [He Hd]. cbn [List.filter].
  destruct (f e); [|exact (IH Hd)]. split; [|exact (IH Hd)].
  intros e' Hin. apply filter_In in Hin as [Hin _]. exact (He e' Hin).
Qed.

Definition holds (lo sz : Z) (l : list (word * word)) : Prop :=
  exists e, In e l /\ BB e <= lo /\ lo + sz <= BB e + SS e.

(** a range inside one map of an apart list meets no other map *)
Lemma disj_other_off : forall l e e' lo hi, disj l -> In e l -> In e' l -> e' <> e ->
  BB e <= lo -> hi <= BB e + SS e -> lo < hi -> BB e' + SS e' <= lo \/ hi <= BB e'.
Proof.
  intros l e e' lo hi Hd He He' Hne H1 H2 H3. destruct (disj_two l e' e Hd He' He Hne) as [H|H]; lia.
Qed.

(**         (    b2, step 2): the apart / holds facts under a GENERAL [maps_subtract] cut.  Pieces of one entry lie
    left of [lo] or right of [hi] ([disj_iv_msub]); pieces of different entries lie inside apart entries
    ([NodesA_mm.maps_subtract_pieces']); an entry that holds a range apart from the cut keeps it in one piece
    ([holds_msub]). *)
Lemma disj_app_msub : forall l1 l2, disj l1 -> disj l2 -> (forall x y, In x l1 -> In y l2 -> apart x y) ->
  disj (l1 ++ l2).
Proof.
  induction l1 as [|e l1 IH]; intros l2 D1 D2 H; [exact D2|].
  destruct D1 as [He D1]. cbn [app disj]. split.
  - intros e' Hin. apply in_app_iff in Hin as [Hin|Hin]; [exact (He e' Hin)| exact (H e e' (or_introl eq_refl) Hin)].
  - apply IH; [exact D1| exact D2|]. intros x y Hx Hy. exact (H x y (or_intror Hx) Hy).
Qed.

Lemma apart_inside_msub : forall e e' x y, apart e e' ->
  BB e <= BB x -> BB x + SS x <= BB e + SS e -> BB e' <= BB y -> BB y + SS y <= BB e' + SS e' -> apart x y.
Proof. unfold apart. intros e e' x y [H|H] H1 H2 H3 H4; [left|right]; lia. Qed.

Lemma disj_iv_msub : forall (a sz : word) lo hi, BackingAlgebra.iv_wf (a, sz) -> lo <= hi ->
  disj (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi Hwf Hlh. unfold BackingAlgebra.iv_wf, BackingAlgebra.B, BackingAlgebra.S in Hwf.
  cbn [fst snd] in Hwf. pose proof (wrange a) as Ra. pose proof (wrange sz) as Rs.
  unfold iv_subtract. cbv zeta.
  destruct (bv_unsigned a <? lo) eqn:El; destruct (hi <? bv_unsigned a + bv_unsigned sz) eqn:Er; cbn [app disj].
  - apply Z.ltb_lt in El. apply Z.ltb_lt in Er.
    split; [| split; [intros e' []| exact I]].
    intros e' [<-|[]]. unfold apart, BackingAlgebra.B, BackingAlgebra.S. cbn [fst snd].
    assert (E1 : bv_unsigned (Z_to_bv 64 (Z.min (bv_unsigned sz) (lo - bv_unsigned a)))
                 = Z.min (bv_unsigned sz) (lo - bv_unsigned a)) by (apply u64l; lia).
    assert (E2 : bv_unsigned (Z_to_bv 64 (Z.max (bv_unsigned a) hi)) = Z.max (bv_unsigned a) hi)
      by (apply u64l; lia).
    rewrite E1, E2. left. lia.
  - split; [intros e' []| exact I].
  - split; [intros e' []| exact I].
  - exact I.
Qed.

Lemma disj_msub : forall l lo hi, BackingAlgebra.ivs_wf l -> lo <= hi -> disj l -> disj (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hw Hlh Hd; [exact I|].
  apply BackingAlgebra.ivs_wf_cons_inv in Hw as [Ha Hw]. destruct Hd as [He Hd]. cbn [maps_subtract].
  apply disj_app_msub; [exact (disj_iv_msub a sz lo hi Ha Hlh)| exact (IH lo hi Hw Hlh Hd)|].
  intros x y Hx Hy.
  destruct (NodesA_mm.iv_subtract_pieces' a sz lo hi x Ha Hx) as (X1 & X2 & _).
  destruct (NodesA_mm.maps_subtract_pieces' l lo hi y Hw Hy) as (r & Hr & Y1 & Y2 & _).
  exact (apart_inside_msub (a, sz) r x y (He r Hr) X1 X2 Y1 Y2).
Qed.

Lemma In_msub : forall l lo hi (b s : word) q, In (b, s) l -> In q (iv_subtract b s lo hi) ->
  In q (maps_subtract l lo hi).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi b s q He Hq; [destruct He|].
  cbn [maps_subtract]. apply in_or_app. destruct He as [He|He].
  - injection He as Hb Hs. subst b s. left. exact Hq.
  - right. exact (IH lo hi b s q He Hq).
Qed.

Lemma holds_msub : forall l lo hi lo0 sz0, BackingAlgebra.ivs_wf l -> lo <= hi -> 0 < sz0 ->
  (hi <= lo0 \/ lo0 + sz0 <= lo) -> holds lo0 sz0 l -> holds lo0 sz0 (maps_subtract l lo hi).
Proof.
  intros l lo hi lo0 sz0 Hw Hlh Hsz Hap (e & He & H1 & H2). destruct e as [b s].
  pose proof (Hw _ He) as Hb. unfold BackingAlgebra.iv_wf, BackingAlgebra.B, BackingAlgebra.S in Hb, H1, H2.
  cbn [fst snd] in Hb, H1, H2. pose proof (wrange b) as Rb. pose proof (wrange s) as Rs.
  destruct Hap as [Hap|Hap].
  - (* the cut lies left of the range: the right piece of the entry holds it *)
    exists (Z_to_bv 64 (Z.max (bv_unsigned b) hi), Z_to_bv 64 (bv_unsigned b + bv_unsigned s - Z.max (bv_unsigned b) hi)).
    split.
    + apply (In_msub l lo hi b s); [exact He|]. unfold iv_subtract. cbv zeta. apply in_or_app. right.
      destruct (hi <? bv_unsigned b + bv_unsigned s) eqn:Er; [left; reflexivity|].
      apply Z.ltb_ge in Er. lia.
    + unfold BackingAlgebra.B, BackingAlgebra.S. cbn [fst snd].
      assert (E1 : bv_unsigned (Z_to_bv 64 (Z.max (bv_unsigned b) hi)) = Z.max (bv_unsigned b) hi)
        by (apply u64l; lia).
      assert (E2 : bv_unsigned (Z_to_bv 64 (bv_unsigned b + bv_unsigned s - Z.max (bv_unsigned b) hi))
                   = bv_unsigned b + bv_unsigned s - Z.max (bv_unsigned b) hi) by (apply u64l; lia).
      rewrite E1, E2. lia.
  - (* the cut lies right of the range: the left piece of the entry holds it *)
    exists (b, Z_to_bv 64 (Z.min (bv_unsigned s) (lo - bv_unsigned b))).
    split.
    + apply (In_msub l lo hi b s); [exact He|]. unfold iv_subtract. cbv zeta. apply in_or_app. left.
      destruct (bv_unsigned b <? lo) eqn:El; [left; reflexivity|].
      apply Z.ltb_ge in El. lia.
    + unfold BackingAlgebra.B, BackingAlgebra.S. cbn [fst snd].
      assert (E1 : bv_unsigned (Z_to_bv 64 (Z.min (bv_unsigned s) (lo - bv_unsigned b)))
                   = Z.min (bv_unsigned s) (lo - bv_unsigned b)) by (apply u64l; lia).
      rewrite E1. lia.
Qed.

(** ** 3. The invariant *)

Section NRa.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Variable A : list (Z * Z).

Notation G0 := (2 ^ 37).
Notation WP := (2 ^ 37 + 8192).

Definition maps_of (m : Model) : list (word * word) := vm_maps (m_vmmaps m).
Definition rsv_of (m : Model) : list (word * word) := vm_reserved (m_vmmaps m).
Definition cov (m : Model) (x : Z) : bool := covd (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x.
(* the two lengths are written through the reservation bases (Context variables), so that no conversion check can
   ever evaluate them to a unary nat of 2^37 *)
Definition nR : nat := Z.to_nat ((a_rb + A_RSZ) - a_rb).
Definition nP : nat := Z.to_nat ((a_pab + A_PABSZ) - a_pab).
Lemma nR_val : Z.of_nat nR = A_RSZ. Proof. unfold nR, A_RSZ. rewrite Z2Nat.id; lia. Qed.
Lemma nP_val : Z.of_nat nP = A_PABSZ. Proof. unfold nP, A_PABSZ. rewrite Z2Nat.id; lia. Qed.
Definition RES (m : Model) : Z := zcnt (cov m) a_rb nR + zcnt (cov m) a_pab nP.
Definition PLs (m : Model) : Z := gw_sizes (rsv_of m ++ maps_of m).
Definition PLn (m : Model) : Z := Z.of_nat (length (rsv_of m ++ maps_of m)).

Record INV (m : Model) (g : Z) : Prop := mkINV {
  i_wf : BackingAlgebra.model_ivs_wf m;
  i_minv : MInv A m;
  i_awf : A_wf A;
  i_disj : disj (maps_of m);
  i_holdR : holds a_rb A_RSZ (maps_of m);
  i_holdP : holds a_pab A_PABSZ (maps_of m);
  i_rsvR : region_free (rsv_of m) (Z_to_bv 64 a_rb) (Z_to_bv 64 A_RSZ) = true;
  i_rsvP : region_free (rsv_of m) (Z_to_bv 64 a_pab) (Z_to_bv 64 A_PABSZ) = true;
  i_RP : a_rb + A_RSZ <= a_pab \/ a_pab + A_PABSZ <= a_rb;
  (* r10d (         ,               ): at or below alloc_top, the kernel placement bound, NOT alloc_ceiling; the
     startup grants end at l_ACEIL = l_sp0 - STACK_WIN = alloc_top, which is above alloc_ceiling at every entry sp
     but the lowest *)
  i_top : a_rb + A_RSZ <= alloc_top (m_vmmaps m) /\ a_pab + A_PABSZ <= alloc_top (m_vmmaps m);
  i_bud : eager_used m + RES m + A_bytes A + g <= vm_limit (m_vmmaps m);
  i_g : 0 <= g <= G0;
  (*         (    b2): the witness form; the count form it replaces is i_pl_of_totals's premise *)
  i_pl : exists W, AsanGapWit.wok (rsv_of m ++ maps_of m) task_unmapped_base (alloc_top (m_vmmaps m)) W
                  /\ g * (KG + WP) + KG * WP <= KG * AsanGapWit.wex WP W
}.

(** the invariant reads the model through its address space, its lazy ranges and its materialized pages only *)
Lemma INV_vm3 : forall m m' g,
  m_vmmaps m' = m_vmmaps m -> m_vm_lazy m' = m_vm_lazy m -> m_vm_materialized m' = m_vm_materialized m ->
  INV m g -> INV m' g.
Proof.
  intros m m' g E1 E2 E3 [W M Aw D HR HP RR RP RPa T Bu Gg Pl].
  assert (Ee : eager_used m' = eager_used m) by (unfold eager_used, vm_backed_maps; rewrite E1, E2; reflexivity).
  assert (Ec : cov m' = cov m) by (unfold cov; rewrite E1, E2; reflexivity).
  constructor.
  - unfold BackingAlgebra.model_ivs_wf in *. rewrite E1, E2. exact W.
  - apply (MInv_transport A m m' M E3 E2). rewrite Ee, E1. destruct M. unfold page_size in *. lia.
  - exact Aw.
  - unfold maps_of in *. rewrite E1. exact D.
  - unfold maps_of in *. rewrite E1. exact HR.
  - unfold maps_of in *. rewrite E1. exact HP.
  - unfold rsv_of in *. rewrite E1. exact RR.
  - unfold rsv_of in *. rewrite E1. exact RP.
  - exact RPa.
  - rewrite E1. exact T.
  - unfold RES in *. rewrite Ee, Ec, E1. exact Bu.
  - exact Gg.
  - unfold maps_of, rsv_of in *. rewrite E1. exact Pl.
Qed.

Lemma INV_mono : forall m g g', INV m g -> 0 <= g' <= g -> INV m g'.
Proof.
  intros m g g' [W M Aw D HR HP RR RP RPa T Bu Gg Pl] Hg. destruct Pl as (Wt & Hwt & Hxt).
  constructor; try assumption; try lia. exists Wt. split; [exact Hwt| lia].
Qed.

Lemma lsz_gw : forall L, AsanGapWit.lsz L = gw_sizes L.
Proof. induction L as [|e L IH]; cbn [AsanGapWit.lsz gw_sizes]; [reflexivity| rewrite IH; reflexivity]. Qed.

(*         (    b2): the old count form of the placement clause gives the witness form (W5D/InvMainA's one
   step): cut the whole window by every map in turn (AsanGapWit.wok_of_list) *)
Lemma i_pl_of_totals : forall m g, 0 <= g -> task_unmapped_base <= bottomup_floor ->
  alloc_ceiling <= alloc_top (m_vmmaps m) ->
  KG * (bottomup_floor + 2 * WP + PLs m + g) + (KG * (PLn m + 1) + g) * WP <= KG * alloc_ceiling ->
  exists W, AsanGapWit.wok (rsv_of m ++ maps_of m) task_unmapped_base (alloc_top (m_vmmaps m)) W
            /\ g * (KG + WP) + KG * WP <= KG * AsanGapWit.wex WP W.
Proof.
  intros m g Hg Hfl Hct Hold.
  assert (Hn0 : 0 <= PLn m) by (unfold PLn; lia).
  assert (Hs0 : 0 <= PLs m).
  { unfold PLs. generalize (rsv_of m ++ maps_of m). intros L0.
    induction L0 as [|e L0 IH]; cbn [gw_sizes]; [lia| pose proof (wrange (snd e)); lia]. }
  destruct (AsanGapWit.wok_of_list (rsv_of m ++ maps_of m) task_unmapped_base (alloc_top (m_vmmaps m)) WP
              ltac:(lia) ltac:(nia)) as (W & HW & HX).
  exists W. split; [exact HW|]. rewrite lsz_gw in HX. fold (PLs m) in HX. fold (PLn m) in HX. nia.
Qed.

(** ** 4. The observable nodes keep the address space; madvise and munmap *)

Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.
Ltac vm3r := split; [reflexivity| split; reflexivity].

Lemma obs_vm3 : forall n mo eff mo' evs, obs_node n -> nstep_rt n mo eff mo' evs ->
  m_vmmaps mo' = m_vmmaps mo /\ m_vm_lazy mo' = m_vm_lazy mo /\ m_vm_materialized mo' = m_vm_materialized mo.
Proof.
  (*         (               (c), 7706): read from RtPairMem's obs_vm_eq (every obs_node keeps the address space) *)
  intros n mo eff mo' evs Hn H. unfold m_vmmaps, m_vm_lazy, m_vm_materialized.
  rewrite (RtPairMem.obs_vm_eq n mo eff mo' evs Hn H). vm3r.
Qed.

Lemma obs_keep : forall n mo g eff mo' evs, obs_node n -> nstep_rt n mo eff mo' evs -> INV mo g -> INV mo' g.
Proof.
  intros n mo g eff mo' evs Hn H HI. destruct (obs_vm3 n mo eff mo' evs Hn H) as (E1 & E2 & E3).
  exact (INV_vm3 mo mo' g E1 E2 E3 HI).
Qed.

(*          the ported Lib/Nodes has no madvise reading (nstep_madvise_iff is gone); its forward half from nstep's
   memory-node arm, as the api lineage's Iface/NodesMem.nstep_madvise_iffA *)
Lemma nstep_madvise_fwd : forall addr len advice mo eff mo' evs,
  nstep (NMadvise addr len advice) mo eff mo' evs ->
  check_madvise (Z_to_bv 64 addr) (Z_to_bv 64 len) (int32 (Z_to_bv 64 advice)) eff mo = CheckOk mo' evs
  /\ ~ spurious_refusal_cfg alloc_forced_cfg
         (pure_input 233 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 advice]) mo eff.
Proof.
  intros addr len advice mo eff mo' evs H. cbn [nstep node_input] in H. destruct H as (_ & H & Hns).
  rewrite <- check_syscall_ok_iff in H. rewrite check_syscall_madvise in H by reflexivity.
  cbn [in_arg in_args nth pure_input] in H. split; assumption.
Qed.

(** madvise: lps grants every answer (mem_granted is True); a DONTNEED success drops materialized pages only *)
Lemma madvise_keep : forall a l v mo g eff mo' evs, nstep (NMadvise a l v) mo eff mo' evs -> INV mo g -> INV mo' g.
Proof.
  intros a l v mo g eff mo' evs H HI. apply nstep_madvise_fwd in H as [H _].
  unfold check_madvise in H.
  destruct (negb (bv_unsigned (Z_to_bv 64 a) mod page_size =? 0)) eqn:Eal.
  { apply check_ret_only_ok_iff in H. destruct H as (_ & -> & _). exact HI. }
  destruct (negb (madvise_dontneed_b (int32 (Z_to_bv 64 v)))); [discriminate|].
  destruct (w_is0 (Z_to_bv 64 l)).
  { apply check_ret_only_ok_iff in H. destruct H as (_ & -> & _). exact HI. }
  destruct (two_pow_64 <=? bv_unsigned (Z_to_bv 64 a) + page_round_up_Z (bv_unsigned (Z_to_bv 64 l))) eqn:Ebig.
  { apply check_ret_only_ok_iff in H. destruct H as (_ & -> & _). exact HI. }
  destruct (madvise_dontneed_ok _ _ _); [|discriminate].
  destruct eff as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (w_is0 r && listNN_eqb zs _); [|discriminate]. injection H as <- _.
  apply negb_false_iff, Z.eqb_eq in Eal. apply Z.leb_gt in Ebig. unfold two_pow_64 in Ebig.
  set (lo := bv_unsigned (Z_to_bv 64 a)) in *.
  set (nZ := page_round_up_Z (bv_unsigned (Z_to_bv 64 l))) in *.
  pose proof (wrange (Z_to_bv 64 a)) as Ra. pose proof (wrange (Z_to_bv 64 l)) as Rl.
  pose proof (pru_ge (bv_unsigned (Z_to_bv 64 l))) as Hge. fold nZ in Hge.
  assert (Hn : bv_unsigned (Z_to_bv 64 nZ) = nZ) by (apply u64l; fold lo in Ra; lia).
  assert (Hhi : (lo + bv_unsigned (Z_to_bv 64 nZ)) mod 4096 = 0).
  { rewrite Hn. pose proof (pru_al (bv_unsigned (Z_to_bv 64 l))) as Hal. fold nZ in Hal. unfold page_size in Eal.
    rewrite Z.add_mod by lia. rewrite Eal, Hal. reflexivity. }
  destruct HI as [W M Aw D HR HP RR RP RPa T Bu Gg Pl].
  constructor; try assumption.
  refine (NodesA_mm.MInv_cut A A mo _ lo (lo + bv_unsigned (Z_to_bv 64 nZ)) M (fun p Hp => Hp) _ Hhi _ _ _).
  - unfold page_size in Eal. exact Eal.
  - reflexivity.
  - intros p _ Hp. exact Hp.
  - change (eager_used mo + A_bytes A <= vm_limit (m_vmmaps mo)). destruct M. unfold page_size in *. lia.
Qed.

(** munmap of a good release range (       , F1, lps 7706): check_munmap answers ENOMEM (model unchanged) in its exact
    and in its partial arm, and its success cuts the range out of the ledger (maps_subtract).  Under the node's
    not-spurious conjunct the ENOMEM answer is excluded (munmap's family is off in alloc_forced_cfg and the success
    answer is the witness), so a good release is never an errno; either nothing moves, or the range leaves the ledger *)
Ltac bsplit := repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H; destruct H end.
Ltac zb := repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.

Lemma al_sub : forall x y, x mod 4096 = 0 -> y mod 4096 = 0 -> (y - x) mod 4096 = 0.
Proof. intros x y Hx Hy. rewrite Zminus_mod, Hx, Hy. reflexivity. Qed.

Lemma al_add : forall x y, x mod 4096 = 0 -> y mod 4096 = 0 -> (x + y) mod 4096 = 0.
Proof. intros x y Hx Hy. rewrite Z.add_mod, Hx, Hy by lia. reflexivity. Qed.

Lemma pru_below : forall a l T, a mod 4096 = 0 -> T mod 4096 = 0 -> a + l <= T -> a + page_round_up_Z l <= T.
Proof. intros a l T Ha HT H. pose proof (pru_le_al l (T - a) (al_sub a T Ha HT) ltac:(lia)). lia. Qed.

Lemma rel_apart : forall a l, good_unmap a l = true ->
  (a + page_round_up_Z l <= a_rb \/ a_rb + A_RSZ <= a) /\ (a + page_round_up_Z l <= a_pab \/ a_pab + A_PABSZ <= a)
  /\ 0 <= a /\ a mod 4096 = 0 /\ 0 < l /\ a + page_round_up_Z l <= 2 ^ 47 /\ l <= page_round_up_Z l.
Proof.
  intros a l Hg. unfold good_unmap, a_rel_ok in Hg. bsplit. zb.
  repeat match goal with H : (_ || _) = true |- _ => apply orb_prop in H end.
  pose proof a_rb_al. pose proof a_pab_al. pose proof (pru_ge l).
  assert (Ht : a + page_round_up_Z l <= 2 ^ 47) by (apply pru_below; [assumption| reflexivity| assumption]).
  repeat match goal with H : (_ <=? _) = true \/ (_ <=? _) = true |- _ =>
           destruct H as [H|H]; apply Z.leb_le in H end;
  repeat split; try assumption; try lia;
  first [ left; apply pru_below; assumption | right; lia ].
Qed.

(*         (F1, lps 7706): the post-state of munmap's exact and partial arm (= AS.MmapSim.munmap_model) *)
Definition munmap_post (a l : Z) (mo : Model) : Model :=
  with_mmap_destroyed (Z_to_bv 64 a) (Z_to_bv 64 (page_round_up_Z l))
    (mmap_fixed_destroyed_next (m_vmmaps mo) (Z_to_bv 64 a) (Z_to_bv 64 (page_round_up_Z l))) mo.

(*          a check_munmap answer is a syscall_spec outcome of the node's input *)
Lemma munmap_spec_ok : forall a l eff mo mo' evs,
  check_munmap (Z_to_bv 64 a) (Z_to_bv 64 l) eff mo = CheckOk mo' evs ->
  syscall_spec (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 l]) mo (Ok eff mo' evs).
Proof.
  intros a l eff mo mo' evs H. apply check_syscall_ok_iff.
  rewrite check_syscall_munmap by reflexivity. cbn [in_arg in_args nth pure_input]. exact H.
Qed.

(*          munmap's success answer in its exact arm and in its partial arm (lps 7706 check_munmap) *)
Lemma munmap_success_ok : forall a l mo, good_unmap a l = true ->
  (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (page_round_up_Z l)) = true
   \/ (munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (page_round_up_Z l) = false
       /\ munmap_cut_ok (m_vmmaps mo) (Z_to_bv 64 a) (page_round_up_Z l) = true)) ->
  check_munmap (Z_to_bv 64 a) (Z_to_bv 64 l)
    (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 a, Z_to_bv 64 (page_round_up_Z l))] [] []) mo
  = CheckOk (munmap_post a l mo) [].
Proof.
  intros a l mo Hg Harm.
  destruct (rel_apart a l Hg) as (_ & _ & Ha0 & Hal & Hl0 & Htop & Hlle).
  assert (Ha : bv_unsigned (Z_to_bv 64 a) = a) by (apply u64l; lia).
  assert (Hl : bv_unsigned (Z_to_bv 64 l) = l) by (apply u64l; lia).
  unfold check_munmap. cbv zeta. rewrite Ha, Hl.
  rewrite (w_is0_pos (Z_to_bv 64 l)) by (rewrite Hl; lia).
  replace (a mod page_size =? 0) with true by (symmetry; apply Z.eqb_eq; unfold page_size; lia).
  cbn [negb orb].
  replace (TASK_SIZE <? a + page_round_up_Z l) with false by (symmetry; apply Z.ltb_ge; unfold TASK_SIZE; lia).
  cbv beta iota.
  replace (errno_ret_in munmap_errnos (Z_to_bv 64 0)) with false by reflexivity.
  replace (w_is0 (Z_to_bv 64 0)) with true by reflexivity.
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). cbn [andb].
  unfold munmap_post.
  destruct Harm as [Hm | [Hf Hc]].
  - rewrite Hm. reflexivity.
  - destruct (map_has _ _ _); [reflexivity|]. rewrite Hf, Hc. reflexivity.
Qed.

(*          the ENOMEM answer of munmap's exact and partial arm is a spurious refusal under alloc_forced_cfg (munmap's
   family is off; the success answer is the witness), so the node's not-spurious conjunct excludes it *)
Lemma munmap_errno_spurious : forall a l mo eff, good_unmap a l = true ->
  (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (page_round_up_Z l)) = true
   \/ (munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (page_round_up_Z l) = false
       /\ munmap_cut_ok (m_vmmaps mo) (Z_to_bv 64 a) (page_round_up_Z l) = true)) ->
  errno_ret_in munmap_errnos (eff_ret eff) = true ->
  spurious_refusal_cfg alloc_forced_cfg (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 l]) mo eff.
Proof.
  intros a l mo eff Hg Harm Er. unfold spurious_refusal_cfg. split; [vm_compute; reflexivity|]. split.
  - destruct (proj1 (errno_ret_in_true _ _) Er) as (e & He & Hr). rewrite Hr.
    destruct He as [<-|[]]. vm_compute. reflexivity.
  - exists (mkEffectU (Z_to_bv 64 0) [] [] [(Z_to_bv 64 a, Z_to_bv 64 (page_round_up_Z l))] [] []),
      (munmap_post a l mo), [].
    split; [apply munmap_spec_ok; exact (munmap_success_ok a l mo Hg Harm)| vm_compute; reflexivity].
Qed.

(*         (F1, lps 7706): the statement takes the node's not-spurious conjunct (Lib/Nodes nstep_munmap_iff) and
   names 7706's outcomes: nothing moves (the free arm), or the range is cut out of the ledger (munmap_post) in the
   exact arm (the range is an entry) or in the partial arm (it is no entry and not free) *)
Lemma munmap_char : forall a l mo eff mo' evs, good_unmap a l = true ->
  check_munmap (Z_to_bv 64 a) (Z_to_bv 64 l) eff mo = CheckOk mo' evs ->
  ~ spurious_refusal_cfg alloc_forced_cfg (pure_input 215 [Z_to_bv 64 a; Z_to_bv 64 l]) mo eff ->
  errno_of (eff_ret eff) = None /\
  (mo' = mo
   \/ (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (page_round_up_Z l)) = true
       /\ mo' = munmap_post a l mo)
   \/ (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (page_round_up_Z l)) = false
       /\ munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (page_round_up_Z l) = false
       /\ mo' = munmap_post a l mo)).
Proof.
  intros a l mo eff mo' evs Hg H Hns.
  destruct (rel_apart a l Hg) as (_ & _ & Ha0 & Hal & Hl0 & Htop & Hlle).
  assert (Ha : bv_unsigned (Z_to_bv 64 a) = a) by (apply u64l; lia).
  assert (Hl : bv_unsigned (Z_to_bv 64 l) = l) by (apply u64l; lia).
  unfold check_munmap in H. cbv zeta in H. rewrite Ha, Hl in H.
  rewrite (w_is0_pos (Z_to_bv 64 l)) in H by (rewrite Hl; lia).
  replace (a mod page_size =? 0) with true in H by (symmetry; apply Z.eqb_eq; unfold page_size; lia).
  cbn [negb orb] in H.
  replace (TASK_SIZE <? a + page_round_up_Z l) with false in H by (symmetry; apply Z.ltb_ge; unfold TASK_SIZE; lia).
  destruct (map_has (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 (page_round_up_Z l))) eqn:Emh.
  - destruct eff as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct zs; [|discriminate].
    destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_ret_in munmap_errnos r) eqn:Er.
    + exfalso. apply Hns. apply munmap_errno_spurious; [exact Hg| left; exact Emh| exact Er].
    + destruct (w_is0 r && listNN_eqb us _) eqn:E; [|discriminate]. injection H as <- <-.
      apply andb_prop in E as [E1 _]. split.
      * cbn [eff_ret]. apply errno_of_small. rewrite (w_is0_true r E1). lia.
      * right. left. split; [first [exact Emh | reflexivity]| reflexivity].
  - destruct (munmap_free_ok (m_vmmaps mo) (Z_to_bv 64 a) (page_round_up_Z l)) eqn:Ef.
    + apply check_ret_only_ok_iff in H. destruct H as (-> & -> & _). split; [reflexivity| left; reflexivity].
    + destruct (munmap_cut_ok (m_vmmaps mo) (Z_to_bv 64 a) (page_round_up_Z l)) eqn:Ec; [|discriminate].
      destruct eff as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct zs; [|discriminate].
      destruct cs; [|discriminate]. destruct ci; [|discriminate].
      destruct (errno_ret_in munmap_errnos r) eqn:Er.
      * exfalso. apply Hns. apply munmap_errno_spurious; [exact Hg| right; split; [exact Ef| exact Ec]| exact Er].
      * destruct (w_is0 r && listNN_eqb us _) eqn:E; [|discriminate]. injection H as <- <-.
        apply andb_prop in E as [E1 _]. split.
        -- cbn [eff_ret]. apply errno_of_small. rewrite (w_is0_true r E1). lia.
        -- right. right. split; [first [exact Emh | reflexivity]|].
           split; [first [exact Ef | reflexivity]| reflexivity].
Qed.

(*         (F1): statement unchanged; on lps 7706 the ENOMEM answer is excluded by the node's not-spurious conjunct *)
Lemma munmap_ok : forall a l mo eff mo' evs, good_unmap a l = true -> nstep (NMunmap a l) mo eff mo' evs ->
  errno_of (eff_ret eff) = None.
Proof.
  intros a l mo eff mo' evs Hg H. apply nstep_munmap_iff in H. destruct H as [H Hns].
  exact (proj1 (munmap_char a l mo eff mo' evs Hg H Hns)).
Qed.

Lemma sum_count_zero : forall P l, (forall e, In e l -> BackingAlgebra.iv_count P e = 0) -> BackingAlgebra.sum_count P l = 0.
Proof.
  intros P l. induction l as [|e l IH]; intros H; [reflexivity|]. cbn [BackingAlgebra.sum_count].
  rewrite (H e (or_introl eq_refl)), IH; [reflexivity|]. intros e' He'. exact (H e' (or_intror He')).
Qed.

Lemma gw_sizes_app : forall l1 l2, gw_sizes (l1 ++ l2) = gw_sizes l1 + gw_sizes l2.
Proof. induction l1 as [|e l1 IH]; intros l2; cbn [gw_sizes app]; [reflexivity| rewrite IH; lia]. Qed.

Lemma gw_sizes_nn : forall l, 0 <= gw_sizes l.
Proof. induction l as [|e l IH]; cbn [gw_sizes]; [lia| pose proof (wrange (snd e)); lia]. Qed.

Lemma gw_sizes_filter : forall f l, gw_sizes (List.filter f l) <= gw_sizes l.
Proof.
  intros f l. induction l as [|e l IH]; cbn [List.filter gw_sizes]; [lia|].
  pose proof (wrange (snd e)). destruct (f e); cbn [gw_sizes]; lia.
Qed.

Lemma RES_nn : forall m, 0 <= RES m.
Proof. intros m. unfold RES. pose proof (BackingAlgebra.zcount_nonneg (cov m) a_rb nR).
  pose proof (BackingAlgebra.zcount_nonneg (cov m) a_pab nP). lia. Qed.

(*         (    b2, step 2): munmap's post-state for a GENERAL cut [lo, hi) (both arms of check_munmap: the exact
   entry and the partial cut), and the invariant kept under it.  [munmap_keep] then needs no premise beyond the good
   release:        's two premises (exact-or-free, cut = map_remove) are gone. *)
Definition cut_mdl (lo hi : Z) (mo : Model) : Model :=
  vm_forget_range lo hi
    (with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps mo)) (maps_subtract (vm_maps (m_vmmaps mo)) lo hi)
                    (maps_subtract (vm_noaccess (m_vmmaps mo)) lo hi) (vm_start_brk (m_vmmaps mo))
                    (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo)) (vm_mmap_base (m_vmmaps mo))
                    (vm_init_sp (m_vmmaps mo))) mo).

Lemma cut_mdl_vmmaps : forall lo hi mo, m_vmmaps (cut_mdl lo hi mo)
  = mkVmMapsFull (vm_reserved (m_vmmaps mo)) (maps_subtract (vm_maps (m_vmmaps mo)) lo hi)
      (maps_subtract (vm_noaccess (m_vmmaps mo)) lo hi) (vm_start_brk (m_vmmaps mo))
      (vm_brk (m_vmmaps mo)) (vm_limit (m_vmmaps mo)) (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo)).
Proof. reflexivity. Qed.

Lemma cut_mdl_lazy : forall lo hi mo, m_vm_lazy (cut_mdl lo hi mo) = maps_subtract (m_vm_lazy mo) lo hi.
Proof. reflexivity. Qed.

Lemma cut_mdl_mat : forall lo hi mo,
  m_vm_materialized (cut_mdl lo hi mo) = List.filter (page_outside_range lo hi) (m_vm_materialized mo).
Proof. reflexivity. Qed.

Lemma munmap_post_cut : forall a l mo, 0 <= a < 2 ^ 64 -> 0 <= page_round_up_Z l < 2 ^ 64 ->
  munmap_post a l mo = cut_mdl a (a + page_round_up_Z l) mo.
Proof.
  intros a l mo Ha Hl. unfold munmap_post, with_mmap_destroyed, mmap_fixed_destroyed_next, cut_mdl.
  rewrite (u64l a Ha), (u64l (page_round_up_Z l) Hl). reflexivity.
Qed.

(* a cut never raises the eager (backed) bytes: on every byte the cut model's predicate implies the old one *)
Lemma eager_cut_le : forall lo hi mo, BackingAlgebra.model_ivs_wf mo -> lo <= hi ->
  eager_used (cut_mdl lo hi mo) <= eager_used mo.
Proof.
  intros lo hi mo (Wm & Wn & Wl & _) Hlh.
  assert (Wm' : BackingAlgebra.ivs_wf (vm_maps (m_vmmaps (cut_mdl lo hi mo)))).
  { rewrite cut_mdl_vmmaps. cbn [vm_maps]. apply BackingAlgebra.maps_subtract_wf; [exact Wm| exact Hlh]. }
  rewrite (NodesA_mm.eager_used_sem' _ Wm'), (NodesA_mm.eager_used_sem' _ Wm).
  rewrite cut_mdl_vmmaps, cut_mdl_lazy. cbn [vm_maps vm_noaccess].
  destruct (BackingAlgebra.maps_subtract_sem _ lo hi Wm Hlh) as (_ & Sm & _). rewrite Sm.
  apply BackingAlgebra.sum_count_mono. intros x Hx. cbv beta in Hx |- *.
  rewrite !BackingAlgebra.covered_app in Hx |- *.
  rewrite (NodesA_mm.covered_subtract _ lo hi x Wn Hlh), (NodesA_mm.covered_subtract _ lo hi x Wl Hlh) in Hx.
  destruct (covd (vm_noaccess (m_vmmaps mo)) x), (covd (m_vm_lazy mo) x), (inr lo hi x);
    cbn [negb andb orb] in Hx |- *; congruence.
Qed.

Lemma cut_mdl_keep : forall lo hi mo g, lo <= hi -> lo mod 4096 = 0 -> hi mod 4096 = 0 ->
  (hi <= a_rb \/ a_rb + A_RSZ <= lo) -> (hi <= a_pab \/ a_pab + A_PABSZ <= lo) ->
  INV mo g -> INV (cut_mdl lo hi mo) g.
Proof.
  intros lo hi mo g Hlh Hlo Hhi HaR HaP HI.
  destruct HI as [W M Aw D HR HP RR RP RPa T Bu Gg Pl].
  pose proof W as (Wm & Wn & Wl & Wsp).
  assert (Hcov : forall x, (x < lo \/ hi <= x) -> cov (cut_mdl lo hi mo) x = cov mo x).
  { intros x Hx. unfold cov. rewrite cut_mdl_vmmaps, cut_mdl_lazy. cbn [vm_noaccess].
    rewrite !BackingAlgebra.covered_app.
    rewrite (NodesA_mm.covered_subtract _ _ _ x Wn Hlh), (NodesA_mm.covered_subtract _ _ _ x Wl Hlh).
    replace (inr lo hi x) with false.
    2:{ symmetry. unfold BackingAlgebra.in_rng. apply andb_false_iff.
        destruct Hx; [left; apply Z.leb_gt| right; apply Z.ltb_ge]; lia. }
    destruct (covd (vm_noaccess (m_vmmaps mo)) x), (covd (m_vm_lazy mo) x); reflexivity. }
  assert (HRES : RES (cut_mdl lo hi mo) = RES mo).
  { unfold RES. f_equal; apply BackingAlgebra.zcount_ext; intros x Hx; apply Hcov.
    - rewrite nR_val in Hx. lia.
    - rewrite nP_val in Hx. lia. }
  pose proof (eager_cut_le lo hi mo W Hlh) as Heag.
  pose proof (RES_nn mo).
  constructor.
  - unfold BackingAlgebra.model_ivs_wf. rewrite cut_mdl_vmmaps, cut_mdl_lazy. cbn [vm_maps vm_noaccess].
    split; [apply BackingAlgebra.maps_subtract_wf; [exact Wm| exact Hlh]|].
    split; [apply BackingAlgebra.maps_subtract_wf; [exact Wn| exact Hlh]|].
    split; [apply BackingAlgebra.maps_subtract_wf; [exact Wl| exact Hlh]|]. exact Wsp.
  - refine (NodesA_mm.MInv_cut A A mo _ lo hi M (fun p Hp => Hp) Hlo Hhi _ _ _).
    + apply cut_mdl_mat.
    + intros p Hp Hlz. rewrite cut_mdl_lazy.
      apply NodesA_mm.page_in_ranges_subtract_keep; [exact Wl| exact Hlh| exact Hp| exact Hlz].
    + rewrite cut_mdl_vmmaps. cbn [vm_limit]. lia.
  - exact Aw.
  - unfold maps_of. rewrite cut_mdl_vmmaps. cbn [vm_maps]. exact (disj_msub _ lo hi Wm Hlh D).
  - unfold maps_of. rewrite cut_mdl_vmmaps. cbn [vm_maps].
    apply holds_msub; [exact Wm| exact Hlh| unfold A_RSZ; lia| lia| exact HR].
  - unfold maps_of. rewrite cut_mdl_vmmaps. cbn [vm_maps].
    apply holds_msub; [exact Wm| exact Hlh| unfold A_PABSZ; lia| lia| exact HP].
  - unfold rsv_of. rewrite cut_mdl_vmmaps. cbn [vm_reserved]. exact RR.
  - unfold rsv_of. rewrite cut_mdl_vmmaps. cbn [vm_reserved]. exact RP.
  - exact RPa.
  - unfold alloc_top in *. rewrite cut_mdl_vmmaps. cbn [vm_init_sp]. exact T.
  - rewrite HRES. rewrite cut_mdl_vmmaps. cbn [vm_limit]. lia.
  - exact Gg.
  - (* a cut only frees: the witness stays (       's step 1 argument, now for any cut) *)
    destruct Pl as (Wt & Hwt & Hxt). exists Wt. split; [| exact Hxt].
    apply (AsanGapWit.wok_mono (rsv_of mo ++ maps_of mo)); [| exact Hwt].
    intros x0 len0 Hz. unfold rsv_of, maps_of. rewrite cut_mdl_vmmaps. cbn [vm_reserved vm_maps].
    apply AsanGapWit.zfree_app; [exact (AsanGapWit.zfree_app_l _ _ _ _ Hz)|].
    apply AsanGapWit.zfree_subtract; [exact Wm|]. exact (AsanGapWit.zfree_app_r _ _ _ _ Hz).
Qed.

(*         (    b2, step 2):        's two premises removed.  munmap_char's three arms: nothing moves, or the range
   is cut out of the ledger (exact entry or partial cut); [cut_mdl_keep] keeps INV under any cut. *)
Lemma munmap_keep : forall a l mo g eff mo' evs, good_unmap a l = true ->
  nstep (NMunmap a l) mo eff mo' evs -> INV mo g -> INV mo' g.
Proof.
  intros a l mo g eff mo' evs Hg H HI. apply nstep_munmap_iff in H. destruct H as [H Hns].
  destruct (rel_apart a l Hg) as (HaR & HaP & Ha0 & Hal & Hl0 & Htop & Hlle).
  pose proof (pru_al l) as Hpa. pose proof (pru_ge l) as Hpg.
  assert (Hpost : INV (munmap_post a l mo) g).
  { rewrite (munmap_post_cut a l mo ltac:(lia) ltac:(lia)).
    apply cut_mdl_keep; [lia| exact Hal| apply al_add; [exact Hal| exact Hpa]| exact HaR| exact HaP| exact HI]. }
  destruct (munmap_char a l mo eff mo' evs Hg H Hns) as [_ [-> | [[_ ->] | (_ & _ & ->)]]]; assumption.
Qed.

(** ** 5. The fresh grant: mmap(0, l, rw, private|anon) *)

Lemma g34 : mmap_off_aligned_b (Z_to_bv 64 0) = true /\ mmap_anon_b (Z_to_bv 64 34) = true
  /\ mmap_modeled_b (Z_to_bv 64 3) (Z_to_bv 64 34) (Z_to_bv 64 0) = true /\ mmap_noreserve_b (Z_to_bv 64 34) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma mmap_refusal : forall args m r, refusal_b (pure_input 222 args) m r = errno_ret_in mmap_errnos r.
Proof. intros args m r. reflexivity. Qed.

Lemma mmap_family_off : forall args, injected_family_off alloc_forced_cfg (pure_input 222 args) = true.
Proof. intros args. reflexivity. Qed.

Lemma below_top_not_errno : forall (r : word) h, bv_unsigned r <= alloc_top h -> errno_ret_in mmap_errnos r = false
  /\ errno_of r = None.
Proof.
  intros r h H. pose proof (alloc_top_room h) as Hr. unfold two_pow_64, stack_max_size in Hr. split.
  - apply errno_ret_in_below; [reflexivity| unfold two_pow_64; lia].
  - apply errno_of_small. lia.
Qed.

(*         (F1, lps 7706): a hint-0 mmap is placed by Linux's rule (Checks.Placement.linux_place_is), no longer at
   any free gap.  The rule answers whenever a free gap of the right length lies in its second window
   [task_unmapped_base, alloc_top) (Placement.linux_place_exists); its answer is aligned, positive, below alloc_top and
   free (Placement.linux_place_is_admissible). *)
Lemma place_of_gap : forall (h : VmMaps) thp nZ G,
  0 < nZ -> nZ mod page_size = 0 ->
  G mod page_size = 0 -> task_unmapped_base <= G -> G + nZ <= alloc_top h ->
  region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 G) (Z_to_bv 64 nZ) = true ->
  exists r, Placement.linux_place_is h thp (Z_to_bv 64 0) nZ r = true.
Proof.
  intros h thp nZ G Hp Ha HGa HGlo HGhi HGf.
  destruct (Placement.linux_place_exists h thp (Z_to_bv 64 0) nZ Hp Ha) as (z & Hz).
  { exists G. right. unfold gap_fits. split; [exact HGa|]. split; [exact HGlo|]. split; [exact HGhi| exact HGf]. }
  pose proof (Placement.linux_place_admissible _ _ _ _ _ Hp Ha Hz) as (Z1 & Z2 & Z3 & _).
  pose proof (Placement.alloc_top_lt_two_pow_64 h) as ATL. unfold two_pow_64 in ATL.
  assert (Hz0 : 0 <= z < 2 ^ 64) by (clear - Z2 Z3 ATL Hp; lia).
  exists (Z_to_bv 64 z). apply (proj2 (Placement.linux_place_is_iff _ _ _ _ _ Hp Ha)).
  rewrite (u64l z) by exact Hz0. exact Hz.
Qed.

Section Grant.
Variable l : Z.
Hypothesis Hl : 0 < l < 2 ^ 62.
Let nZ := page_round_up_Z l.
Let n' := Z_to_bv 64 nZ.

Lemma grant_eq : forall m eff,
  check_mmap (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 3) (Z_to_bv 64 34) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff m
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mmap_errnos r then match zs with [] => CheckOk m [] | _ => CheckReject end
        (*         (lps 7706): the placement rule's answer, in place of the old free-gap test *)
        else if Placement.linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) (Z_to_bv 64 0) nZ r
                && mmap_noreserve_backed_ok (Z_to_bv 64 34) m nZ && listNN_eqb zs [(r, n')]
        then CheckOk (NodesA_mm.mdl_mmap_rw m r n') [] else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros m eff. destruct g34 as (G1 & G2 & G3 & G4).
  assert (El : bv_unsigned (Z_to_bv 64 l) = l) by (apply u64l; lia).
  unfold check_mmap. rewrite G1, G2, (w_is0_pos (Z_to_bv 64 l)) by (rewrite El; lia). rewrite G3.
  cbn [negb]. cbv beta iota zeta. rewrite El. fold nZ. fold n'.
  (* a NULL hint is never declined (Mmap.place_declined_b) *)
  replace (place_declined_b (m_kernel m) (m_vmmaps m) (Z_to_bv 64 0) nZ) with false by reflexivity.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity]. destruct us; [|reflexivity].
  destruct cs; [|reflexivity]. destruct ci; [|reflexivity].
  destruct (errno_ret_in mmap_errnos r); [reflexivity|].
  destruct (_ && _); reflexivity.
Qed.

Lemma grant_char : forall m eff m' evs,
  check_mmap (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 3) (Z_to_bv 64 34) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff m
    = CheckOk m' evs ->
  errno_ret_in mmap_errnos (eff_ret eff) = true \/
  (bv_unsigned (eff_ret eff) + nZ <= alloc_top (m_vmmaps m)
   /\ region_free (rsv_of m ++ maps_of m) (eff_ret eff) n' = true
   /\ m' = NodesA_mm.mdl_mmap_rw m (eff_ret eff) n').
Proof.
  intros m eff m' evs H. rewrite grant_eq in H.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate]. cbn [eff_ret].
  destruct (errno_ret_in mmap_errnos r) eqn:Ee; [left; reflexivity|]. right.
  destruct (_ && _) eqn:Eg; [|discriminate]. injection H as <- _.
  (*         (lps 7706): the placement rule's answer is below alloc_top and free *)
  apply andb_prop in Eg as [Eg _]. apply andb_prop in Eg as [Epl _].
  pose proof (pru_ge l) as Hge. fold nZ in Hge.
  destruct (Placement.linux_place_is_admissible (m_vmmaps m) (kb_thp (m_kernel m)) (Z_to_bv 64 0) nZ r
              ltac:(lia) (pru_al l) Epl) as (_ & _ & P3 & P4).
  split; [exact P3| split; [exact P4| reflexivity]].
Qed.

(** the witness: under the invariant, a free gap of the right length below the ceiling exists and the budget holds *)
Lemma grant_succ : forall m g, INV m g -> l + KG <= g ->
  exists r, check_mmap (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 3) (Z_to_bv 64 34) (Z_to_bv 64 (-1)) (Z_to_bv 64 0)
              (mkEffectU r [] [(r, n')] [] [] []) m = CheckOk (NodesA_mm.mdl_mmap_rw m r n') []
         /\ bv_unsigned r + nZ <= alloc_top (m_vmmaps m).
Proof.
  intros m g [W M Aw D HR HP RR RP RPa T Bu Gg Pl] Hlg.
  pose proof (pru_ge l) as Hge. pose proof (pru_lt l) as Hlt. fold nZ in Hge, Hlt.
  destruct Pl as (Wt & Hwt & Hxt).
  destruct (AsanGapWit.wfit _ _ _ Wt WP nZ Hwt ltac:(lia) ltac:(lia) ltac:(lia)) as (G & Gal & Glo & Ghi & Gz).
  pose proof W as (Wm & Wn & Wl & Wsp).
  pose proof (Placement.alloc_top_lt_two_pow_64 (m_vmmaps m)) as ATL. unfold two_pow_64 in ATL.
  assert (Gfree : region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) (Z_to_bv 64 G) (Z_to_bv 64 nZ)
                  = true).
  { apply AsanGapWit.rf_of_zfree; [unfold task_unmapped_base in Glo; lia| lia| exact Gz]. }
  (*         (    b2): the witness's long interval gives a free gap G in the placement rule's second window,
     so the rule answers; the witness is the rule's answer r, below alloc_top *)
  destruct (place_of_gap (m_vmmaps m) (kb_thp (m_kernel m)) nZ G ltac:(lia) (pru_al l)
              ltac:(first [exact Gal| unfold page_size; exact Gal]) Glo Ghi Gfree) as (r & Hr).
  destruct (Placement.linux_place_is_admissible (m_vmmaps m) (kb_thp (m_kernel m)) (Z_to_bv 64 0) nZ r
              ltac:(lia) (pru_al l) Hr) as (_ & _ & R3 & _).
  exists r. split; [| exact R3].
  rewrite grant_eq. rewrite (proj1 (below_top_not_errno r (m_vmmaps m) ltac:(lia))).
  rewrite Hr.
  replace (mmap_noreserve_backed_ok (Z_to_bv 64 34) m nZ) with true.
  2:{ symmetry. unfold mmap_noreserve_backed_ok. destruct g34 as (_ & _ & _ & G4). rewrite G4. apply Z.leb_le.
      rewrite vm_backing_used_split. destruct M as [M1 M2 M3 M4 M5].
      pose proof (allowed_pages_bound A _ Aw M1 M2 M3). pose proof (RES_nn m). unfold page_size in *. lia. }
  cbn [andb]. unfold listNN_eqb. rewrite !(proj2 (bv_eqb_eq _ _) eq_refl). reflexivity.
Qed.

(** every answer lps gives to the grant is granted *)
Lemma grant_ok : forall mo g eff mo' evs, INV mo g -> l + KG <= g ->
  nstep (NMmap 0 l 3 34) mo eff mo' evs -> errno_of (eff_ret eff) = None.
Proof.
  intros mo g eff mo' evs HI Hlg H. destruct g34 as (_ & _ & _ & G4).
  apply nstep_mmap_iff in H as [Hc Hns]; [|exact G4].
  destruct (grant_char mo eff mo' evs Hc) as [Herr | (Htop & _ & _)].
  - exfalso. apply Hns. split; [apply mmap_family_off|]. split; [rewrite mmap_refusal; exact Herr|].
    destruct (grant_succ mo g HI Hlg) as (r & Hck & Hrc).
    exists (mkEffectU r [] [(r, n')] [] [] []), (NodesA_mm.mdl_mmap_rw mo r n'), []. split.
    + apply check_syscall_ok_iff. rewrite check_syscall_mmap by reflexivity. cbn [in_arg in_args nth pure_input].
      exact Hck.
    + rewrite mmap_refusal. cbn [eff_ret]. destruct HI as [W _ _ _ _ _ _ _ _ _ _ _ _]. destruct W as (_ & _ & _ & Wsp).
      pose proof (alloc_ceiling_le_alloc_top _ Wsp).
      exact (proj1 (below_top_not_errno r (m_vmmaps mo) ltac:(pose proof (pru_ge l) as Hq; fold nZ in Hq; lia))).
  - exact (proj2 (below_top_not_errno (eff_ret eff) (m_vmmaps mo) ltac:(pose proof (pru_ge l) as Hq; fold nZ in Hq; lia))).
Qed.

(** a granted grant keeps the invariant at the budget less its cost *)
Lemma grant_keep : forall mo g eff mo' evs, INV mo g -> l + KG <= g ->
  nstep (NMmap 0 l 3 34) mo eff mo' evs -> INV mo' (g - (l + KG)).
Proof.
  intros mo g eff mo' evs HI Hlg H. destruct g34 as (_ & _ & _ & G4).
  apply nstep_mmap_iff in H as [Hc Hns]; [|exact G4].
  destruct (grant_char mo eff mo' evs Hc) as [Herr | (Htop & Hfree & ->)].
  - (* a refusal: the model is unchanged *)
    rewrite grant_eq in Hc. destruct eff as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct us; [|discriminate].
    destruct cs; [|discriminate]. destruct ci; [|discriminate]. cbn [eff_ret] in Herr. rewrite Herr in Hc.
    destruct zs; [|discriminate]. injection Hc as <- _. apply (INV_mono mo g); [exact HI|]. destruct HI. lia.
  - set (r := eff_ret eff) in *.
    pose proof (pru_ge l) as Hge. pose proof (pru_lt l) as Hlt. fold nZ in Hge, Hlt.
    destruct HI as [W M Aw D HR HP RR RP RPa T Bu Gg Pl]. pose proof W as (Wm & Wn & Wl & Wsp).
    pose proof (alloc_top_room (m_vmmaps mo)) as Hroom. unfold two_pow_64, stack_max_size in Hroom.
    assert (En : bv_unsigned n' = nZ) by (apply u64l; lia).
    assert (Hrn : bv_unsigned r + bv_unsigned n' <= 2 ^ 64) by lia.
    pose proof (NodesA_mm.eager_used_mmap_rw_le mo r n' Wm Hrn) as Heag.
    assert (HRES : RES (NodesA_mm.mdl_mmap_rw mo r n') = RES mo) by reflexivity.
    assert (Hfm : region_free (vm_maps (m_vmmaps mo)) r n' = true).
    { unfold rsv_of, maps_of in Hfree. clear -Hfree. induction (vm_reserved (m_vmmaps mo)) as [|[b0 s0] l0 IH]; [exact Hfree|].
      cbn [app region_free] in Hfree. apply andb_prop in Hfree as [_ Hf]. exact (IH Hf). }
    assert (Hap : forall e, In e (vm_maps (m_vmmaps mo)) -> apart (r, n') e).
    { intros e He. destruct (NodesA_mm.region_free_disjoint _ r n' e Hfm He) as [Hx|Hx]; unfold apart, BB, SS; cbn [fst snd];
        [left| right]; lia. }
    pose proof (RES_nn mo).
    constructor.
    + unfold BackingAlgebra.model_ivs_wf. rewrite NodesA_mm.mdl_mmap_rw_vmmaps, NodesA_mm.mdl_mmap_rw_lazy.
      cbn [vm_maps vm_noaccess]. split; [apply BackingAlgebra.ivs_wf_cons; [exact Hrn| exact Wm]|].
      split; [exact Wn|]. split; [exact Wl| exact Wsp].
    + apply (MInv_transport A mo (NodesA_mm.mdl_mmap_rw mo r n') M eq_refl eq_refl). rewrite NodesA_mm.mdl_mmap_rw_vmmaps. cbn [vm_limit]. lia.
    + exact Aw.
    + unfold maps_of. rewrite NodesA_mm.mdl_mmap_rw_vmmaps. cbn [vm_maps disj]. split; [exact Hap| exact D].
    + destruct HR as (e & He & H1 & H2). exists e. split; [right; exact He| split; assumption].
    + destruct HP as (e & He & H1 & H2). exists e. split; [right; exact He| split; assumption].
    + exact RR.
    + exact RP.
    + exact RPa.
    + unfold alloc_top in *. rewrite NodesA_mm.mdl_mmap_rw_vmmaps. cbn [vm_init_sp]. exact T.
    + rewrite HRES. rewrite NodesA_mm.mdl_mmap_rw_vmmaps. cbn [vm_limit]. lia.
    + lia.
    + (*         (    b2): the grant cuts the witness; it loses at most nZ + WP, which l + KG pays for *)
      destruct Pl as (Wt & Hwt & Hxt).
      exists (AsanGapWit.wcut (bv_unsigned r) nZ Wt).
      assert (Hok : AsanGapWit.wok (rsv_of (NodesA_mm.mdl_mmap_rw mo r n') ++ maps_of (NodesA_mm.mdl_mmap_rw mo r n'))
                      task_unmapped_base (alloc_top (m_vmmaps mo)) (AsanGapWit.wcut (bv_unsigned r) nZ Wt)).
      { apply (AsanGapWit.wok_cut (rsv_of mo ++ maps_of mo)); [lia| | exact Hwt].
        intros x0 len0 Hz _ Hapz. unfold rsv_of, maps_of. rewrite NodesA_mm.mdl_mmap_rw_vmmaps.
        cbn [vm_reserved vm_maps].
        apply AsanGapWit.zfree_app; [exact (AsanGapWit.zfree_app_l _ _ _ _ Hz)|].
        apply AsanGapWit.zfree_cons; [cbn [fst snd]; rewrite En; exact Hapz| exact (AsanGapWit.zfree_app_r _ _ _ _ Hz)]. }
      pose proof (AsanGapWit.wex_cut _ _ _ WP (bv_unsigned r) nZ Wt ltac:(lia) ltac:(lia) Hwt) as Hdrop.
      split; [exact Hok| lia].
Qed.
End Grant.

(** ** 6. The commit inside a reservation: mmap(a, l, rw, private|anon|fixed), a page of R or PAB *)

Lemma g50 : mmap_anon_b (Z_to_bv 64 50) = true
  /\ mmap_modeled_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0) = false
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0) = false
  /\ mmap_fixed_rw_b (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 0) = true
  /\ mmap_noreserve_b (Z_to_bv 64 50) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma region_free_sub : forall l (lo n lo' n' : word), region_free l lo n = true ->
  bv_unsigned lo <= bv_unsigned lo' -> bv_unsigned lo' + bv_unsigned n' <= bv_unsigned lo + bv_unsigned n ->
  region_free l lo' n' = true.
Proof.
  induction l as [|[b s] l IH]; intros lo n lo' n' H H1 H2; [reflexivity|].
  cbn [region_free] in *. apply andb_prop in H as [Ho Hr]. rewrite (IH lo n lo' n' Hr H1 H2), andb_true_r.
  unfold iv_overlap in *. apply negb_true_iff in Ho. apply negb_true_iff.
  apply andb_false_iff in Ho as [Ho|Ho]; apply andb_false_iff; [left|right]; zb;
    first [apply Z.ltb_ge in Ho | idtac]; apply Z.ltb_ge; lia.
Qed.

Lemma disj_mid : forall l1 E l2, disj (l1 ++ E :: l2) -> forall e, In e (l1 ++ l2) -> apart e E.
Proof.
  induction l1 as [|x l1 IH]; intros E l2 Hd e He.
  - cbn [app] in *. destruct Hd as [HE _]. exact (apart_sym _ _ (HE e He)).
  - cbn [app] in Hd. destruct Hd as [Hx Hd]. destruct He as [<-|He].
    + apply Hx. apply in_or_app. right. left. reflexivity.
    + exact (IH E l2 Hd e He).
Qed.

Lemma zcount_restrict : forall Q lo0 N r0 n0, lo0 <= r0 -> r0 + Z.of_nat n0 <= lo0 + Z.of_nat N ->
  (forall y, Q y = true -> r0 <= y < r0 + Z.of_nat n0) -> zcnt Q lo0 N = zcnt Q r0 n0.
Proof.
  intros Q lo0 N r0 n0 H1 H2 HQ.
  set (k1 := Z.to_nat (r0 - lo0)). set (k2 := (N - k1 - n0)%nat).
  assert (HN : N = (k1 + (n0 + k2))%nat) by (subst k1 k2; lia).
  rewrite HN, !BackingAlgebra.zcount_split.
  assert (Hk1 : lo0 + Z.of_nat k1 = r0) by (subst k1; lia). rewrite Hk1.
  rewrite (BackingAlgebra.zcount_false Q lo0 k1), (BackingAlgebra.zcount_false Q (r0 + Z.of_nat n0) k2); [lia| |];
    intros y Hy; destruct (Q y) eqn:E; [exfalso; apply HQ in E; lia| reflexivity| exfalso; apply HQ in E; lia| reflexivity].
Qed.

(** the bytes of a range inside the one map that holds a reservation are counted by that map alone *)
Lemma sum_home : forall Q maps E r0 n0 lo hi, disj maps -> In E maps -> BB E <= r0 ->
  r0 + Z.of_nat n0 <= BB E + SS E -> r0 <= lo -> hi <= r0 + Z.of_nat n0 ->
  (forall y, Q y = true -> lo <= y < hi) -> BackingAlgebra.sum_count Q maps <= zcnt Q r0 n0.
Proof.
  intros Q maps E r0 n0 lo hi Hd HE H1 H2 H3 H4 HQ.
  destruct (in_split E maps HE) as (l1 & l2 & ->).
  rewrite BackingAlgebra.sum_count_app. cbn [BackingAlgebra.sum_count].
  assert (Hz : forall e, In e (l1 ++ l2) -> BackingAlgebra.iv_count Q e = 0).
  { intros e He. pose proof (disj_mid l1 E l2 Hd e He) as Hap. unfold BackingAlgebra.iv_count.
    apply BackingAlgebra.zcount_false. intros y Hy. pose proof (BackingAlgebra.S_range e).
    rewrite Z2Nat.id in Hy by lia. destruct (Q y) eqn:Eq; [|reflexivity]. exfalso. apply HQ in Eq.
    unfold apart in Hap. lia. }
  rewrite (sum_count_zero Q l1), (sum_count_zero Q l2);
    [| intros e He; apply Hz; apply in_or_app; right; exact He| intros e He; apply Hz; apply in_or_app; left; exact He].
  unfold BackingAlgebra.iv_count. pose proof (BackingAlgebra.S_range E).
  rewrite (zcount_restrict Q (BB E) (Z.to_nat (SS E)) r0 n0); [lia| lia| rewrite Z2Nat.id by lia; lia|].
  intros y Hy. apply HQ in Hy. lia.
Qed.

Section Fixed.
Variables a l : Z.
Hypothesis Hgf : good_fixed a l = true.
Let nZ := page_round_up_Z l.
Let a' := Z_to_bv 64 a.
Let n' := Z_to_bv 64 nZ.

Lemma fixed_facts : (a_rb <= a /\ a + nZ <= a_rb + A_RSZ) \/ (a_pab <= a /\ a + nZ <= a_pab + A_PABSZ).
Proof.
  pose proof Hgf as H. unfold good_fixed, RtMSpecASpend.in_rng in H. bsplit. zb.
  pose proof a_rb_al. pose proof a_pab_al.
  match goal with Ho : (_ || _) = true |- _ => apply orb_prop in Ho as [Ho|Ho] end; bsplit; zb; [left|right]; (split; [lia|]); apply pru_below; try assumption;
    apply al_add; first [assumption | reflexivity].
Qed.

Lemma fixed_base : 0 < a /\ a mod 4096 = 0 /\ 0 < l /\ l <= nZ /\ a + nZ <= 2 ^ 47.
Proof.
  pose proof Hgf as H. unfold good_fixed, RtMSpecASpend.in_rng in H. bsplit. zb.
  pose proof a_rb_rng. pose proof a_pab_rng. pose proof fixed_facts. pose proof (pru_ge l) as Hq. fold nZ in Hq.
  unfold A_RSZ, A_PABSZ in *. lia.
Qed.

Lemma fixed_words : bv_unsigned a' = a /\ bv_unsigned n' = nZ /\ bv_unsigned (Z_to_bv 64 l) = l.
Proof.
  destruct fixed_base as (H1 & H2 & H3 & H4 & H5). pose proof (pru_lt l) as Hq. fold nZ in Hq.
  split; [apply u64l; lia|]. split; [apply u64l; lia| apply u64l; lia].
Qed.

Lemma fixed_char : forall m eff m' evs, a + nZ <= alloc_top (m_vmmaps m) ->
  region_free (vm_reserved (m_vmmaps m)) a' n' && map_contains (vm_maps (m_vmmaps m)) a' n' = true ->
  check_mmap a' (Z_to_bv 64 l) (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff m = CheckOk m' evs ->
  errno_ret_in mmap_errnos (eff_ret eff) = true \/ (eff_ret eff = a' /\ m' = NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n').
Proof.
  intros m eff m' evs Htop Hcont H. destruct g34 as (G1 & _). destruct g50 as (G2 & G3 & G4 & G5 & G6 & _).
  destruct fixed_base as (B1 & B2 & B3 & B4 & B5). destruct fixed_words as (Ea & En & El).
  unfold check_mmap in H. rewrite G1, G2, (w_is0_pos (Z_to_bv 64 l)) in H by (rewrite El; lia).
  rewrite G3, G4, G5, G6 in H. cbn [negb] in H. cbv beta iota zeta in H. rewrite El in H. fold nZ n' in H.
  fold a' in H. rewrite Ea in H.
  replace (two_pow_64 <=? a + nZ) with false in H by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
  replace (a + nZ <=? alloc_top (m_vmmaps m)) with true in H by (symmetry; apply Z.leb_le; lia).
  replace (a mod page_size =? 0) with true in H by (symmetry; apply Z.eqb_eq; exact B2).
  replace (0 <? a) with true in H by (symmetry; apply Z.ltb_lt; exact B1).
  rewrite Hcont in H. cbn [negb] in H. cbv beta iota in H.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|discriminate]. destruct cs; [|discriminate].
  destruct ci; [|discriminate]. cbn [eff_ret].
  destruct (errno_ret_in mmap_errnos r) eqn:Ee; [left; reflexivity|]. right.
  destruct us; [|discriminate].
  destruct (bv_eqb r a' && listNN_eqb zs [(a', n')] && mmap_fixed_rw_budget_ok (Z_to_bv 64 50) m a' n') eqn:Eg;
    [|discriminate].
  injection H as <- _. bsplit. apply bv_eqb_eq in H. split; [exact H| reflexivity].
Qed.

Lemma fixed_succ : forall m, a + nZ <= alloc_top (m_vmmaps m) ->
  region_free (vm_reserved (m_vmmaps m)) a' n' && map_contains (vm_maps (m_vmmaps m)) a' n' = true ->
  mmap_fixed_rw_budget_ok (Z_to_bv 64 50) m a' n' = true ->
  check_mmap a' (Z_to_bv 64 l) (Z_to_bv 64 3) (Z_to_bv 64 50) (Z_to_bv 64 (-1)) (Z_to_bv 64 0)
    (mkEffectU a' [] [(a', n')] [] [] []) m = CheckOk (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n') [].
Proof.
  intros m Htop Hcont Hbud. destruct g34 as (G1 & _). destruct g50 as (G2 & G3 & G4 & G5 & G6 & _).
  destruct fixed_base as (B1 & B2 & B3 & B4 & B5). destruct fixed_words as (Ea & En & El).
  unfold check_mmap. rewrite G1, G2, (w_is0_pos (Z_to_bv 64 l)) by (rewrite El; lia).
  rewrite G3, G4, G5, G6. cbn [negb]. cbv beta iota zeta. rewrite El. fold nZ n'. fold a'. rewrite Ea.
  replace (two_pow_64 <=? a + nZ) with false by (symmetry; apply Z.leb_gt; unfold two_pow_64; lia).
  replace (a + nZ <=? alloc_top (m_vmmaps m)) with true by (symmetry; apply Z.leb_le; lia).
  replace (a mod page_size =? 0) with true by (symmetry; apply Z.eqb_eq; exact B2).
  replace (0 <? a) with true by (symmetry; apply Z.ltb_lt; exact B1).
  rewrite Hcont. cbn [negb]. cbv beta iota.
  rewrite (proj1 (below_top_not_errno a' (m_vmmaps m) ltac:(rewrite Ea; lia))).
  unfold listNN_eqb. rewrite !(proj2 (bv_eqb_eq _ _) eq_refl). cbn [andb]. rewrite Hbud. reflexivity.
Qed.

Lemma cov_fixed : forall m y, BackingAlgebra.model_ivs_wf m ->
  cov (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n') y = cov m y && negb (inr a (a + nZ) y).
Proof.
  intros m y (Wm & Wn & Wl & _). destruct fixed_words as (Ea & En & _). destruct fixed_base as (_ & _ & B3 & B4 & _).
  unfold cov. rewrite NodesA_mm.mdl_fixed_vmmaps, NodesA_mm.mdl_fixed_lazy50. unfold mmap_fixed_rw_next.
  cbn [vm_noaccess]. rewrite !BackingAlgebra.covered_app.
  rewrite (NodesA_mm.covered_subtract _ _ _ y Wn) by lia. rewrite (NodesA_mm.covered_subtract _ _ _ y Wl) by lia.
  rewrite Ea, En. destruct (covd (vm_noaccess (m_vmmaps m)) y), (covd (m_vm_lazy m) y), (inr a (a + nZ) y); reflexivity.
Qed.

Lemma eager_fixed : forall m, BackingAlgebra.model_ivs_wf m ->
  eager_used (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n')
  <= eager_used m + BackingAlgebra.sum_count (fun y => cov m y && inr a (a + nZ) y) (maps_of m).
Proof.
  intros m W. pose proof W as (Wm & Wn & Wl & _).
  assert (Wm' : BackingAlgebra.ivs_wf (vm_maps (m_vmmaps (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n'))))
    by (rewrite NodesA_mm.mdl_fixed_vmmaps; exact Wm).
  rewrite (NodesA_mm.eager_used_sem' _ Wm'), (NodesA_mm.eager_used_sem' _ Wm).
  change (vm_maps (m_vmmaps (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n'))) with (vm_maps (m_vmmaps m)).
  eapply Z.le_trans; [| apply (BackingAlgebra.sum_count_or_le _ (fun y => cov m y && inr a (a + nZ) y))].
  apply BackingAlgebra.sum_count_mono. intros y Hy.
  change (covd (vm_noaccess (m_vmmaps (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n'))
                ++ m_vm_lazy (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n')) y)
    with (cov (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n') y) in Hy.
  rewrite (cov_fixed m y W) in Hy.
  change (covd (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) y) with (cov m y).
  destruct (cov m y), (inr a (a + nZ) y); cbn in *; congruence.
Qed.

(** the potential falls (or stays): the bytes the commit charges were prepaid in RES *)
Lemma fixed_pot : forall m g, INV m g ->
  eager_used (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n') + RES (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n')
  <= eager_used m + RES m.
Proof.
  intros m g [W M Aw D HR HP RR RP RPa T Bu Gg Pl].
  pose proof (eager_fixed m W) as He. pose proof fixed_facts as Hf. destruct fixed_base as (_ & _ & B3 & B4 & _).
  pose proof nR_val as ER. pose proof nP_val as EP.
  set (Q := fun y => cov m y && inr a (a + nZ) y).
  assert (HQ : forall y, Q y = true -> a <= y < a + nZ).
  { intros y Hy. unfold Q, BackingAlgebra.in_rng in Hy. apply andb_prop in Hy as [_ Hy]. bsplit. zb. lia. }
  assert (Hsplit : forall r0 n0, zcnt (cov m) r0 n0 = zcnt Q r0 n0
            + zcnt (cov (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n')) r0 n0).
  { intros r0 n0. rewrite (BackingAlgebra.zcount_and_split (cov m) (inr a (a + nZ)) r0 n0). f_equal.
    apply BackingAlgebra.zcount_ext. intros y _. rewrite (cov_fixed m y W). reflexivity. }
  assert (Haway : forall r0 n0, (a + nZ <= r0 \/ r0 + Z.of_nat n0 <= a) ->
            zcnt (cov (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n')) r0 n0 = zcnt (cov m) r0 n0).
  { intros r0 n0 Hap. apply BackingAlgebra.zcount_ext. intros y Hy. rewrite (cov_fixed m y W).
    replace (inr a (a + nZ) y) with false; [destruct (cov m y); reflexivity|].
    symmetry. unfold BackingAlgebra.in_rng. apply andb_false_iff.
    destruct Hap; [right; apply Z.ltb_ge| left; apply Z.leb_gt]; lia. }
  unfold RES. destruct Hf as [(Hf1 & Hf2) | (Hf1 & Hf2)].
  - destruct HR as (E & HE & H1 & H2).
    pose proof (sum_home Q (maps_of m) E a_rb nR a (a + nZ) D HE H1 ltac:(lia) Hf1 ltac:(lia) HQ) as Hs.
    rewrite (Haway a_pab nP) by lia. pose proof (Hsplit a_rb nR). subst Q. lia.
  - destruct HP as (E & HE & H1 & H2).
    pose proof (sum_home Q (maps_of m) E a_pab nP a (a + nZ) D HE H1 ltac:(lia) Hf1 ltac:(lia) HQ) as Hs.
    rewrite (Haway a_rb nR) by lia. pose proof (Hsplit a_pab nP). subst Q. lia.
Qed.

Lemma fixed_pre : forall m g, INV m g ->
  a + nZ <= alloc_top (m_vmmaps m)
  /\ region_free (vm_reserved (m_vmmaps m)) a' n' && map_contains (vm_maps (m_vmmaps m)) a' n' = true
  /\ mmap_fixed_rw_budget_ok (Z_to_bv 64 50) m a' n' = true.
Proof.
  intros m g HI. pose proof (fixed_pot m g HI) as Hpot.
  destruct HI as [W M Aw D HR HP RR RP RPa T Bu Gg Pl]. pose proof W as (Wm & Wn & Wl & Wsp).
  pose proof (alloc_ceiling_le_alloc_top _ Wsp) as Hct. pose proof fixed_facts as Hf.
  destruct fixed_words as (Ea & En & _). destruct fixed_base as (B1 & B2 & B3 & B4 & B5).
  pose proof a_rb_rng. pose proof a_pab_rng.
  assert (ER : bv_unsigned (Z_to_bv 64 a_rb) = a_rb) by (apply u64l; unfold A_RSZ in *; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 A_RSZ) = A_RSZ) by (apply u64l; unfold A_RSZ; lia).
  assert (EP : bv_unsigned (Z_to_bv 64 a_pab) = a_pab) by (apply u64l; unfold A_PABSZ in *; lia).
  assert (ET : bv_unsigned (Z_to_bv 64 A_PABSZ) = A_PABSZ) by (apply u64l; unfold A_PABSZ; lia).
  split; [destruct T; destruct Hf; lia|]. split.
  - apply andb_true_intro. split.
    + unfold rsv_of in *. destruct Hf as [(Hf1 & Hf2) | (Hf1 & Hf2)];
        [apply (region_free_sub _ _ _ _ _ RR)| apply (region_free_sub _ _ _ _ _ RP)]; rewrite ?ER, ?ES, ?EP, ?ET, ?Ea, ?En; lia.
    + unfold map_contains. apply existsb_exists. unfold maps_of in *.
      destruct Hf as [(Hf1 & Hf2) | (Hf1 & Hf2)]; [destruct HR as (E & HE & H1 & H2)| destruct HP as (E & HE & H1 & H2)];
        exists E; split; [exact HE| | exact HE|]; unfold BB, SS in *; rewrite Ea, En; apply andb_true_intro;
        (split; apply Z.leb_le; lia).
  - unfold mmap_fixed_rw_budget_ok, vm_backing_within_limit. apply Z.leb_le.
    fold (NodesA_mm.mdl_fixed (Z_to_bv 64 50) m a' n'). change (Z_to_bv 64 50) with NodesA_mm.flags50.
    rewrite vm_backing_used_split. rewrite NodesA_mm.mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_limit].
    rewrite NodesA_mm.mdl_fixed_mat. destruct M as [M1 M2 M3 M4 M5].
    assert (Hb : Z.of_nat (length (List.filter (page_outside_range (bv_unsigned a') (bv_unsigned a' + bv_unsigned n'))
                   (m_vm_materialized m))) * page_size <= A_bytes A).
    { apply allowed_pages_bound; [exact Aw| apply NoDup_filter; exact M1| |];
        intros p Hp; apply filter_In in Hp as [Hp _]; [exact (M2 p Hp)| exact (M3 p Hp)]. }
    pose proof (RES_nn (NodesA_mm.mdl_fixed NodesA_mm.flags50 m a' n')). unfold page_size in *. lia.
Qed.

Lemma fixed_ok : forall mo g eff mo' evs, INV mo g ->
  nstep (NMmap a l 3 50) mo eff mo' evs -> errno_of (eff_ret eff) = None.
Proof.
  intros mo g eff mo' evs HI H. destruct g50 as (_ & _ & _ & _ & _ & G6).
  apply nstep_mmap_iff in H as [Hc Hns]; [|exact G6].
  destruct (fixed_pre mo g HI) as (Htop & Hcont & Hbud). fold a' in Hc.
  destruct fixed_words as (Ea & _ & _).
  destruct (fixed_char mo eff mo' evs Htop Hcont Hc) as [Herr | (Hr & _)].
  - exfalso. apply Hns. split; [apply mmap_family_off|]. split; [rewrite mmap_refusal; exact Herr|].
    exists (mkEffectU a' [] [(a', n')] [] [] []), (NodesA_mm.mdl_fixed NodesA_mm.flags50 mo a' n'), []. split.
    + apply check_syscall_ok_iff. rewrite check_syscall_mmap by reflexivity. cbn [in_arg in_args nth pure_input].
      fold a'. exact (fixed_succ mo Htop Hcont Hbud).
    + rewrite mmap_refusal. cbn [eff_ret].
      exact (proj1 (below_top_not_errno a' (m_vmmaps mo) ltac:(rewrite Ea; pose proof (pru_ge l) as Hq; fold nZ in Hq;
               destruct fixed_base as (_ & _ & B3 & _); lia))).
  - rewrite Hr. exact (proj2 (below_top_not_errno a' (m_vmmaps mo)
      ltac:(rewrite Ea; pose proof (pru_ge l) as Hq; fold nZ in Hq; destruct fixed_base as (_ & _ & B3 & _); lia))).
Qed.

Lemma fixed_keep : forall mo g eff mo' evs, INV mo g ->
  nstep (NMmap a l 3 50) mo eff mo' evs -> INV mo' g.
Proof.
  intros mo g eff mo' evs HI H. destruct g50 as (_ & _ & _ & _ & _ & G6).
  apply nstep_mmap_iff in H as [Hc Hns]; [|exact G6].
  destruct (fixed_pre mo g HI) as (Htop & Hcont & Hbud). fold a' in Hc.
  pose proof (fixed_pot mo g HI) as Hpot.
  destruct fixed_words as (Ea & En & _). destruct fixed_base as (B1 & B2 & B3 & B4 & B5).
  destruct (fixed_char mo eff mo' evs Htop Hcont Hc) as [Herr | (Hr & ->)].
  - (* a refusal is spurious here (the commit is possible), so no step is a refusal *)
    exfalso. apply Hns. split; [apply mmap_family_off|]. split; [rewrite mmap_refusal; exact Herr|].
    exists (mkEffectU a' [] [(a', n')] [] [] []), (NodesA_mm.mdl_fixed NodesA_mm.flags50 mo a' n'), []. split.
    + apply check_syscall_ok_iff. rewrite check_syscall_mmap by reflexivity. cbn [in_arg in_args nth pure_input].
      fold a'. exact (fixed_succ mo Htop Hcont Hbud).
    + rewrite mmap_refusal. cbn [eff_ret]. exact (proj1 (below_top_not_errno a' (m_vmmaps mo) ltac:(rewrite Ea; lia))).
  - destruct HI as [W M Aw D HR HP RR RP RPa T Bu Gg Pl]. pose proof W as (Wm & Wn & Wl & Wsp).
    pose proof (RES_nn (NodesA_mm.mdl_fixed NodesA_mm.flags50 mo a' n')).
    constructor.
    + unfold BackingAlgebra.model_ivs_wf. rewrite NodesA_mm.mdl_fixed_vmmaps, NodesA_mm.mdl_fixed_lazy50.
      unfold mmap_fixed_rw_next. cbn [vm_maps vm_noaccess].
      split; [exact Wm|]. split; [apply BackingAlgebra.maps_subtract_wf; [exact Wn| lia]|].
      split; [apply BackingAlgebra.maps_subtract_wf; [exact Wl| lia]| exact Wsp].
    + refine (NodesA_mm.MInv_cut A A mo _ (bv_unsigned a') (bv_unsigned a' + bv_unsigned n') M (fun p Hp => Hp)
                _ _ _ _ _).
      * rewrite Ea. exact B2.
      * rewrite Ea, En. apply al_add; [exact B2| apply pru_al].
      * apply NodesA_mm.mdl_fixed_mat.
      * intros p Hp Hlz. rewrite NodesA_mm.mdl_fixed_lazy50.
        apply NodesA_mm.page_in_ranges_subtract_keep; [exact Wl| lia| exact Hp| exact Hlz].
      * rewrite NodesA_mm.mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_limit]. lia.
    + exact Aw.
    + exact D.
    + exact HR.
    + exact HP.
    + exact RR.
    + exact RP.
    + exact RPa.
    + unfold alloc_top in *. rewrite NodesA_mm.mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_init_sp]. exact T.
    + rewrite NodesA_mm.mdl_fixed_vmmaps. unfold mmap_fixed_rw_next. cbn [vm_limit]. lia.
    + exact Gg.
    + exact Pl.
Qed.
End Fixed.

End NRa.
