(*                               (                    ; RULING    ): D17b/DP/Tr2/Sp/ZtLawsPfP.v = the 11-15 D17b/DP/ZtLawsPfP.v
   (w2 md5                                 ) over the r2 vocabulary: ONLY its imports retargeted (D17b/DslSpec LibRepP, ArmStmtP
   -> D17b/DP/Tr2; D17b/DP ZtRepP, ZtLawsP, ZtRepLawsP -> D17b/DP/Tr2/Sp/ (      's ZtRepP          and the two     ports of
   this claim)); statements, proofs and names unchanged. Gives trep_win_get_ok / trep_win_set_ok / trep_win_tfp_ok, the
   instances of LibRepWin_r2_proof's WIN_GET / WIN_SET / WIN_TFP at trep := ZtRepP.trep. Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtLawsPfP. *)
(* mmap-port             the PLAIN twin of unit-d's                (md5         ): the proofs of           's trep laws
   for unit-d's DP/ZtRepP trep (the same definitions over the plain image), ported by                         NEW. *)
(* unit-d (Part D, M4,           ): proofs of             's arm-facing trep laws (DU/ZtLawsU.v r2) for DU/ZtRepU.v r3's
   trep (cleared header buffers represented through the driver view). TREP_IBUF_PUT carries one extra premise,
   [zt_ihdr t <> id] (unit-d         false without it). TREP_HEAD_PUT_SYNC is in DU/ZtSyncU.v. TREP_HEAD_READ (ZtLawsU r3,
   outside the record) is the last theorem here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtLawsP ZtRepLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** *** lists *)
Lemma apart_idx : forall rs i j r1 r2 x, ranges_apart rs -> nth_error rs i = Some r1 -> nth_error rs j = Some r2 -> i <> j ->
  fst r1 <= x < fst r1 + snd r1 -> fst r2 <= x < fst r2 + snd r2 -> False.
Proof. intros rs i j r1 r2 x RA E1 E2 NE H1 H2. destruct (RA i j r1 r2 NE E1 E2); lia. Qed.

Lemma apart_app_mid : forall A B C r1 r2 x, ranges_apart (A ++ B ++ C) -> In r1 B -> In r2 (A ++ C) ->
  fst r1 <= x < fst r1 + snd r1 -> fst r2 <= x < fst r2 + snd r2 -> False.
Proof.
  intros A B C r1 r2 x RA H1 H2 X1 X2.
  destruct (In_nth_error _ _ H1) as [k1 K1].
  assert (I1 : nth_error (A ++ B ++ C) (length A + k1) = Some r1).
  { rewrite nth_error_app2 by lia. replace (length A + k1 - length A)%nat with k1 by lia.
    rewrite nth_error_app1; [exact K1|]. apply nth_error_Some. congruence. }
  apply in_app_or in H2. destruct H2 as [H2|H2].
  - destruct (In_nth_error _ _ H2) as [k2 K2].
    assert (L2 : (k2 < length A)%nat) by (apply nth_error_Some; congruence).
    apply (apart_idx _ (length A + k1) k2 r1 r2 x RA I1); [rewrite nth_error_app1 by lia; exact K2| lia| exact X1| exact X2].
  - destruct (In_nth_error _ _ H2) as [k2 K2].
    assert (LB : (k1 < length B)%nat) by (apply nth_error_Some; congruence).
    apply (apart_idx _ (length A + k1) (length A + length B + k2) r1 r2 x RA I1); [| lia| exact X1| exact X2].
    rewrite nth_error_app2 by lia. rewrite nth_error_app2 by lia.
    replace (length A + length B + k2 - length A - length B)%nat with k2 by lia. exact K2.
Qed.

(** the first entry of an id, and what hd_update / hd_lookup do there *)
Lemma hd_split : forall (l : list (Z * gz_header)) id g', In id (map fst l) ->
  exists pre g0 post, l = pre ++ (id, g0) :: post /\ ~ In id (map fst pre) /\ DslZlib.hd_lookup l id = g0
    /\ DslZlib.hd_update l id g' = pre ++ (id, g') :: post.
Proof.
  induction l as [|[i h] l IH]; intros id g' Hin; [destruct Hin|].
  cbn in Hin |- *. destruct (Z.eqb_spec i id) as [<-|NE].
  - exists [], h, l. split; [reflexivity| split; [intros []| split; reflexivity]].
  - destruct Hin as [E|Hin]; [congruence|].
    destruct (IH id g' Hin) as (pre & g0 & post & E & NI & L & U).
    exists ((i, h) :: pre), g0, post. split; [rewrite E; reflexivity|]. split; [cbn; intros [E'|E']; [congruence| exact (NI E')]|].
    split; [exact L| rewrite U; reflexivity].
Qed.

Lemma hd_lookup_update_other : forall (l : list (Z * gz_header)) id g' i, i <> id ->
  DslZlib.hd_lookup (DslZlib.hd_update l id g') i = DslZlib.hd_lookup l i.
Proof.
  induction l as [|[k h] l IH]; intros id g' i NE; cbn.
  - destruct (Z.eqb_spec id i); [congruence| reflexivity].
  - destruct (Z.eqb_spec k id) as [<-|NK]; cbn.
    + destruct (Z.eqb_spec k i); [congruence| reflexivity].
    + destruct (Z.eqb k i); [reflexivity| apply IH; exact NE].
Qed.

Lemma hd_lookup_update_same : forall (l : list (Z * gz_header)) id g', DslZlib.hd_lookup (DslZlib.hd_update l id g') id = g'.
Proof.
  induction l as [|[k h] l IH]; intros id g'; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id) as [<-|NK]; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id); [congruence| apply IH].
Qed.

Lemma hd_update_fresh : forall (l : list (Z * gz_header)) id g, ~ In id (map fst l) -> DslZlib.hd_update l id g = l ++ [(id, g)].
Proof.
  induction l as [|[k h] l IH]; intros id g NI; cbn; [reflexivity|].
  cbn in NI. destruct (Z.eqb_spec k id) as [<-|NK]; [exfalso; apply NI; left; reflexivity|].
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.

Lemma ib_update_in : forall (l : list (Z * DslZlib.ibufs)) id b i b', In (i, b') (DslZlib.ib_update l id b) ->
  (i = id /\ b' = b) \/ In (i, b') l.
Proof.
  induction l as [|[k x] l IH]; intros id b i b' H; cbn in H.
  - destruct H as [E|[]]. injection E as -> ->. left. auto.
  - destruct (Z.eqb_spec k id) as [<-|NK].
    + destruct H as [E|H]; [injection E as -> ->; left; auto| right; right; exact H].
    + destruct H as [E|H]; [right; left; exact E|]. destruct (IH id b i b' H) as [P|P]; [left; exact P| right; right; exact P].
Qed.

(** hkey's are negative and injective over k = 1..3 *)
Lemma hkey_neg : forall id k, 0 < id -> 0 < k -> hkey id k < 0.
Proof. intros. unfold hkey. lia. Qed.
Lemma hkey_inj : forall i j k k', 1 <= k <= 3 -> 1 <= k' <= 3 -> hkey i k = hkey j k' -> i = j.
Proof. intros. unfold hkey in *. lia. Qed.

(** *** a header under another header map that agrees on its four keys *)
Definition ha_agree (HA HA' : Z -> option Z) (id : Z) : Prop :=
  HA' id = HA id /\ HA' (hkey id 1) = HA (hkey id 1) /\ HA' (hkey id 2) = HA (hkey id 2) /\ HA' (hkey id 3) = HA (hkey id 3).

Lemma obuf_ptr_ha : forall HA HA' key o p, HA' key = HA key -> obuf_ptr HA key o p -> obuf_ptr HA' key o p.
Proof. intros HA HA' key [l|] p E H; cbn in *; [rewrite E; exact H| exact H]. Qed.
Lemma obuf_cells_ha : forall m LA HA HA' key o, HA' key = HA key -> obuf_cells m LA HA key o -> obuf_cells m LA HA' key o.
Proof. intros m LA HA HA' key [l|] E H; cbn in *; [rewrite E; exact H| exact H]. Qed.
Lemma obuf_range_ha : forall HA HA' key o, HA' key = HA key -> obuf_range HA' key o = obuf_range HA key o.
Proof. intros HA HA' key o E. unfold obuf_range. rewrite E. reflexivity. Qed.

Lemma head_rep_ha : forall m LA HA HA' id g, ha_agree HA HA' id -> head_rep m LA HA (id, g) -> head_rep m LA HA' (id, g).
Proof.
  intros m LA HA HA' id g (E0 & E1 & E2 & E3) (Hid & (s & Hs & IA & GC) & OE & ON & OC).
  split; [exact Hid|]. split; [| split; [eapply obuf_cells_ha; eassumption| split; eapply obuf_cells_ha; eassumption]].
  exists s. split; [rewrite E0; exact Hs|]. split; [exact IA|].
  destruct GC as (S0 & S8 & SB & ex & nm & cm & P1 & P2 & P3 & REST).
  split; [exact S0|]. split; [exact S8|]. split; [exact SB|]. exists ex, nm, cm.
  split; [eapply obuf_ptr_ha; eassumption|]. split; [eapply obuf_ptr_ha; eassumption|]. split; [eapply obuf_ptr_ha; eassumption| exact REST].
Qed.

Lemma head_ranges_ha : forall HA HA' id g, ha_agree HA HA' id -> head_ranges HA' (id, g) = head_ranges HA (id, g).
Proof.
  intros HA HA' id g (E0 & E1 & E2 & E3). unfold head_ranges. rewrite E0, !(obuf_range_ha HA HA') by assumption. reflexivity.
Qed.

(** same buffers (pointers via HA, lengths) give the same ranges *)
Lemma obuf_range_same : forall HA key o o', (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) -> obuf_range HA key o' = obuf_range HA key o.
Proof.
  intros HA key [l|] o' H1 H2.
  - destruct (H1 l eq_refl) as (l' & -> & EL). unfold obuf_range. rewrite EL. reflexivity.
  - rewrite (H2 eq_refl). reflexivity.
Qed.
Lemma head_ranges_same : forall HA id g g', same_bufs g g' -> head_ranges HA (id, g') = head_ranges HA (id, g).
Proof.
  intros HA id g g' (X1 & X2 & N1 & N2 & C1 & C2 & _). unfold head_ranges.
  rewrite (obuf_range_same HA _ (gzh_extra g) (gzh_extra g') X1 X2), (obuf_range_same HA _ (gzh_name g) (gzh_name g') N1 N2),
    (obuf_range_same HA _ (gzh_comment g) (gzh_comment g') C1 C2). reflexivity.
Qed.
Lemma obuf_ptr_same : forall HA key o o' p, (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) -> obuf_ptr HA key o p -> obuf_ptr HA key o' p.
Proof.
  intros HA key [l|] o' p H1 H2 H.
  - destruct (H1 l eq_refl) as (l' & -> & _). exact H.
  - rewrite (H2 eq_refl). exact H.
Qed.

(** the arena grows at the head *)
Lemma in_lib_arena_app : forall pre LA p n, (3 <= length LA)%nat -> LibRepP.in_lib_arena LA p n -> LibRepP.in_lib_arena (pre ++ LA) p n.
Proof.
  induction pre as [|b pre IH]; intros LA p n HL H; [exact H|].
  cbn [app]. apply LibRepP.in_lib_arena_cons; [rewrite length_app; lia| apply IH; assumption].
Qed.
Lemma obuf_cells_app : forall m pre LA HA key o, (3 <= length LA)%nat -> obuf_cells m LA HA key o -> obuf_cells m (pre ++ LA) HA key o.
Proof.
  intros m pre LA HA key [l|] HL H; [| exact I].
  destruct H as (p & Hp & IA & RW). exists p. split; [exact Hp| split; [apply in_lib_arena_app; assumption| exact RW]].
Qed.
Lemma head_rep_app : forall m pre LA HA e, (3 <= length LA)%nat -> head_rep m LA HA e -> head_rep m (pre ++ LA) HA e.
Proof.
  intros m pre LA HA [id g] HL (Hid & (s & Hs & IA & GC) & OE & ON & OC).
  split; [exact Hid|]. split; [exists s; split; [exact Hs| split; [apply in_lib_arena_app; assumption| exact GC]]|].
  split; [apply obuf_cells_app; assumption|]. split; apply obuf_cells_app; assumption.
Qed.
Lemma sc_win_blk_app : forall pre LA, (4 <= length LA)%nat -> sc_win_blk (pre ++ LA) = sc_win_blk LA.
Proof.
  intros pre LA HL. unfold sc_win_blk. rewrite length_app, nth_error_app2 by lia.
  f_equal. lia.
Qed.

(** a trep range of a header or of the window, against the ihdr bytes *)
Lemma win_range_arena : forall m t LA b x, win_rep m t LA -> sc_win_blk LA = Some b ->
  blk_addr b + 16 <= x < blk_addr b + 16 + Z.of_N DslZlib.SC_WIN -> Malloc_iface.in_block (ArmStmtP.lib_arena LA) x.
Proof.
  intros m t LA b x (L4 & b' & Eb & Sz & _) E Hx. rewrite E in Eb. injection Eb as <-.
  exists b. split; [apply sc_win_lib_arena; assumption| lia].
Qed.

(** the window's bytes depend on zt_win only. NEVER let the kernel decide [win_bytes t' = win_bytes t] by conversion: it
    unfolds the 32768-element seq (65 s per check, measured: work/ProbeConv.v); rewrite with these instead, and apply
    them with the target state taken from the GOAL ([apply (win_rep_proj m t); [reflexivity| ..]]): an [eq_refl]
    argument elaborated first unifies t' := t and brings the slow conversion back *)
Lemma win_bytes_proj : forall t t', DslZlib.zt_win t' = DslZlib.zt_win t -> win_bytes t' = win_bytes t.
Proof. intros t t' E. unfold win_bytes. rewrite E. reflexivity. Qed.
Lemma win_rep_proj : forall m t t' LA, DslZlib.zt_win t' = DslZlib.zt_win t -> win_rep m t LA -> win_rep m t' LA.
Proof. intros m t t' LA E W. unfold win_rep in *. rewrite (win_bytes_proj t t' E). exact W. Qed.
Lemma win_rep_frame : forall m m' t LA b, win_rep m t LA -> sc_win_blk LA = Some b ->
  (forall x, blk_addr b + 16 <= x < blk_addr b + 16 + Z.of_N DslZlib.SC_WIN -> m' (wa x) = m (wa x)) -> win_rep m' t LA.
Proof.
  intros m m' t LA b (L4 & b' & Eb & Sz & RW) E AG. rewrite E in Eb. injection Eb as <-.
  split; [exact L4|]. exists b. split; [exact E|]. split; [exact Sz|].
  eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx. rewrite zbytes_size, win_bytes_length, zof_ntonat in Hx.
  apply AG. lia.
Qed.

(** *** more list facts *)
Lemma map_fst_update : forall (l : list (Z * gz_header)) id g', In id (map fst l) ->
  map fst (DslZlib.hd_update l id g') = map fst l.
Proof.
  intros l id g' Hin. destruct (hd_split l id g' Hin) as (pre & g0 & post & E & _ & _ & U).
  rewrite U, E, !map_app. reflexivity.
Qed.
(** [NoDup] here is stdpp's (as in ZtRepP); the proof goes through Stdlib's *)
Lemma nodup_snoc {A} : forall (l : list A) x, NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros l x ND NI. apply NoDup_ListNoDup. apply NoDup_ListNoDup in ND. revert ND NI.
  induction l as [|y l IH]; intros ND NI; [apply List.NoDup_cons; [intros []| apply List.NoDup_nil]|].
  rewrite <- app_comm_cons. apply List.NoDup_cons_iff in ND. destruct ND as [NY ND']. apply List.NoDup_cons.
  - intros H. apply in_app_or in H. destruct H as [H|[E|[]]]; [exact (NY H)| subst; apply NI; left; reflexivity].
  - apply IH; [exact ND'| intros H; apply NI; right; exact H].
Qed.
Lemma heads_pos : forall m LA HA heads i, Forall (head_rep m LA HA) heads -> In i (map fst heads) -> 0 < i.
Proof.
  intros m LA HA heads i HR Hi. apply in_map_iff in Hi. destruct Hi as ([i' g] & E & He). cbn in E. subst i'.
  exact (proj1 (proj1 (Forall_forall _ _) HR (i, g) He)).
Qed.
Lemma win_rep_app : forall m t pre LA, win_rep m t LA -> win_rep m t (pre ++ LA).
Proof.
  intros m t pre LA (L4 & b & Eb & Sz & RW). split; [rewrite length_app; lia|]. exists b.
  rewrite sc_win_blk_app by exact L4. auto.
Qed.
(** an old header's four keys are none of the new id's four *)
Lemma old_key_agree : forall (HA HA' : Z -> option Z) id i, 0 < id -> 0 < i -> i <> id ->
  (forall k, k <> id -> k <> hkey id 1 -> k <> hkey id 2 -> k <> hkey id 3 -> HA' k = HA k) -> ha_agree HA HA' i.
Proof.
  intros HA HA' id i Pid Pi NE HAg. unfold ha_agree, hkey in *.
  split; [apply HAg; lia|]. split; [apply HAg; lia|]. split; [apply HAg; lia| apply HAg; lia].
Qed.

Lemma ib_lookup_update_other : forall (l : list (Z * DslZlib.ibufs)) id b i, i <> id ->
  DslZlib.ib_lookup (DslZlib.ib_update l id b) i = DslZlib.ib_lookup l i.
Proof.
  induction l as [|[k x] l IH]; intros id b i NE; cbn.
  - destruct (Z.eqb_spec id i); [congruence| reflexivity].
  - destruct (Z.eqb_spec k id) as [<-|NK]; cbn.
    + destruct (Z.eqb_spec k i); [congruence| reflexivity].
    + destruct (Z.eqb k i); [reflexivity| apply IH; exact NE].
Qed.
Lemma ib_lookup_update_same : forall (l : list (Z * DslZlib.ibufs)) id b, DslZlib.ib_lookup (DslZlib.ib_update l id b) id = b.
Proof.
  induction l as [|[k x] l IH]; intros id b; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id) as [<-|NK]; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id); [congruence| apply IH].
Qed.
Lemma map_fst_ib_update : forall (l : list (Z * DslZlib.ibufs)) id b,
  map fst (DslZlib.ib_update l id b) = if existsb (Z.eqb id) (map fst l) then map fst l else map fst l ++ [id].
Proof.
  induction l as [|[k x] l IH]; intros id b; cbn; [reflexivity|].
  destruct (Z.eqb_spec k id) as [<-|NK]; cbn; [rewrite Z.eqb_refl; reflexivity|].
  rewrite IH. destruct (Z.eqb_spec id k); [congruence|]. cbn. destruct (existsb (Z.eqb id) (map fst l)); reflexivity.
Qed.
Lemma nodup_ib_update : forall (l : list (Z * DslZlib.ibufs)) id b, NoDup (map fst l) -> NoDup (map fst (DslZlib.ib_update l id b)).
Proof.
  intros l id b ND. rewrite map_fst_ib_update. destruct (existsb (Z.eqb id) (map fst l)) eqn:E; [exact ND|].
  apply nodup_snoc; [exact ND|]. intros H. assert (X : existsb (Z.eqb id) (map fst l) = true).
  { apply existsb_exists. exists id. split; [exact H| apply Z.eqb_refl]. }
  congruence.
Qed.
(** with distinct keys, the entries after ib_update are the new one and the old ones at other keys *)
Lemma ib_update_in_nd : forall (l : list (Z * DslZlib.ibufs)) id b i b', NoDup (map fst l) ->
  In (i, b') (DslZlib.ib_update l id b) -> (i = id /\ b' = b) \/ (i <> id /\ In (i, b') l).
Proof.
  intros l id b i b' ND. apply NoDup_ListNoDup in ND. revert ND. induction l as [|[k x] l IH]; intros ND H.
  - cbn in H. destruct H as [E|[]]. injection E as -> ->. left. auto.
  - cbn in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NK ND]. cbn in H.
    destruct (Z.eqb_spec k id) as [<-|NE].
    + destruct H as [E|H]; [injection E as -> ->; left; auto|].
      right. split; [intros ->; apply NK; apply in_map_iff; exists (k, b'); auto| right; exact H].
    + destruct H as [E|H]; [injection E as -> ->; right; split; [exact NE| left; reflexivity]|].
      destruct (IH ND H) as [P|[P1 P2]]; [left; exact P| right; split; [exact P1| right; exact P2]].
Qed.

(** *** ranges_apart: by head and tail, under sublists and permutations *)
Definition disj (a b : Z * Z) : Prop := fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Lemma apart_cons : forall r rs, ranges_apart (r :: rs) <-> (Forall (disj r) rs /\ ranges_apart rs).
Proof.
  intros r rs. split.
  - intros RA. split.
    + apply Forall_forall. intros x Hx. destruct (In_nth_error _ _ Hx) as [k Ek].
      exact (RA 0%nat (S k) r x ltac:(lia) eq_refl Ek).
    + intros i j a b NE Hi Hj. exact (RA (S i) (S j) a b ltac:(lia) Hi Hj).
  - intros [F RA] i j a b NE Hi Hj. destruct i as [|i], j as [|j]; cbn in Hi, Hj; [lia| | |].
    + injection Hi as <-. exact (proj1 (Forall_forall _ _) F b (nth_error_In _ _ Hj)).
    + injection Hj as <-. pose proof (proj1 (Forall_forall _ _) F a (nth_error_In _ _ Hi)) as D. unfold disj in D. lia.
    + exact (RA i j a b ltac:(lia) Hi Hj).
Qed.

Inductive subl {A} : list A -> list A -> Prop :=
| subl_nil : subl [] []
| subl_skip x l l' : subl l l' -> subl l (x :: l')
| subl_keep x l l' : subl l l' -> subl (x :: l) (x :: l').
Lemma subl_refl {A} : forall (l : list A), subl l l.
Proof. induction l; constructor; assumption. Qed.
Lemma subl_nil_l {A} : forall (l : list A), subl [] l.
Proof. induction l; constructor; assumption. Qed.
Lemma subl_app {A} : forall (a a' b b' : list A), subl a a' -> subl b b' -> subl (a ++ b) (a' ++ b').
Proof. intros a a' b b' H1 H2. induction H1; cbn; [exact H2| constructor; assumption| constructor; assumption]. Qed.
Lemma subl_incl {A} : forall (l l' : list A) x, subl l l' -> In x l -> In x l'.
Proof. intros l l' x H. induction H; cbn; intros Hx; [exact Hx| right; auto| destruct Hx as [E|Hx]; [left; exact E| right; auto]]. Qed.

Lemma apart_subl : forall l l', subl l l' -> ranges_apart l' -> ranges_apart l.
Proof.
  intros l l' H. induction H; intros RA.
  - intros i j a b _ Hi. destruct i; discriminate Hi.
  - apply IHsubl. exact (proj2 (proj1 (apart_cons _ _) RA)).
  - apply (proj1 (apart_cons _ _)) in RA. destruct RA as [F RA'].
    apply (proj2 (apart_cons _ _)). split; [| exact (IHsubl RA')].
    apply Forall_forall. intros y Hy. exact (proj1 (Forall_forall _ _) F y (subl_incl _ _ _ H Hy)).
Qed.
Lemma apart_perm : forall l l', Permutation l l' -> ranges_apart l -> ranges_apart l'.
Proof.
  intros l l' P. induction P; intros RA.
  - exact RA.
  - apply (proj1 (apart_cons _ _)) in RA. destruct RA as [F RA]. apply (proj2 (apart_cons _ _)).
    split; [| exact (IHP RA)].
    apply Forall_forall. intros y Hy. apply (proj1 (Forall_forall _ _) F). eapply Permutation_in; [symmetry; exact P| exact Hy].
  - apply (proj1 (apart_cons _ _)) in RA. destruct RA as [F1 RA]. apply (proj1 (apart_cons _ _)) in RA. destruct RA as [F2 RA].
    inversion F1 as [|y0 l0 Dyx F1']; subst.
    apply (proj2 (apart_cons _ _)). split; [constructor; [unfold disj in *; lia| exact F2]|].
    apply (proj2 (apart_cons _ _)). split; [exact F1'| exact RA].
  - exact (IHP2 (IHP1 RA)).
Qed.

(** *** views over a table whose headers did not change *)
Lemma view_ranges_heads : forall HA t t' e, DslZlib.zt_heads t' = DslZlib.zt_heads t -> view_ranges HA t' e = view_ranges HA t e.
Proof. intros HA t t' [i b] E. unfold view_ranges. rewrite E. reflexivity. Qed.
Lemma view_rep_heads : forall m LA HA t t' e, DslZlib.zt_heads t' = DslZlib.zt_heads t -> view_rep m LA HA t e -> view_rep m LA HA t' e.
Proof. intros m LA HA t t' [i b] E H. unfold view_rep in *. rewrite E. exact H. Qed.
Lemma flat_views_heads : forall HA t t' ibs, DslZlib.zt_heads t' = DslZlib.zt_heads t ->
  flat_map (view_ranges HA t') ibs = flat_map (view_ranges HA t) ibs.
Proof. intros HA t t' ibs E. induction ibs as [|e r IH]; cbn; [reflexivity|]. rewrite (view_ranges_heads HA t t' e E), IH. reflexivity. Qed.
Lemma flat_views_update_subl : forall HA t t' id b ibs, DslZlib.zt_heads t' = DslZlib.zt_heads t -> view_ranges HA t' (id, b) = [] ->
  subl (flat_map (view_ranges HA t') (DslZlib.ib_update ibs id b)) (flat_map (view_ranges HA t) ibs).
Proof.
  intros HA t t' id b ibs E V0. induction ibs as [|[k x] r IH]; cbn [DslZlib.ib_update flat_map]; [rewrite V0; constructor|].
  destruct (Z.eqb_spec k id) as [->|NK]; cbn [flat_map].
  - rewrite V0, (flat_views_heads HA t t' r E). cbn. rewrite <- (app_nil_l (flat_map (view_ranges HA t) r)) at 1.
    apply subl_app; [apply subl_nil_l| apply subl_refl].
  - rewrite (view_ranges_heads HA t t' (k, x) E). apply subl_app; [apply subl_refl| exact IH].
Qed.
Lemma cleared_none : forall (o v : option (list Z)), (o = None -> v = None) -> cleared o v = None.
Proof. intros [l|] v H; [reflexivity| exact (H eq_refl)]. Qed.

(** *** the laws *)
Theorem trep_win_get_ok : TREP_WIN_GET.
Proof. intros m t LA HA (IH & WR & _). destruct WR as (_ & b & Eb & _ & RW). exists b. auto. Qed.

Theorem trep_win_tfp_ok : TREP_WIN_TFP.
Proof. intros t w LA HA a. reflexivity. Qed.

Theorem trep_ibuf_put_ok : TREP_IBUF_PUT.
Proof.
  intros m t LA HA id b (IH & WR & HR & ND & HK & RA & IB & VR & NDV) ZI VB.
  cbv zeta in VB. destruct VB as (V1 & V2 & V3 & N1 & N2 & N3).
  set (t' := DslZlib.zt_set_ibufs t (DslZlib.ib_update (DslZlib.zt_ibufs t) id b)).
  assert (EH : DslZlib.zt_heads t' = DslZlib.zt_heads t) by reflexivity.
  assert (V0 : view_ranges HA t' (id, b) = []).
  { unfold view_ranges. rewrite EH, (cleared_none _ _ N1), (cleared_none _ _ N2), (cleared_none _ _ N3). reflexivity. }
  split; [| split; [| split; [exact HR| split; [exact ND| split; [exact HK| split; [| split; [| split]]]]]]].
  - destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [exact RW|]. split; [exact PL|].
    change (DslZlib.zt_ihdr t') with (DslZlib.zt_ihdr t). change (DslZlib.zt_heads t') with (DslZlib.zt_heads t).
    destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. unfold hview in *.
    change (DslZlib.zt_ibufs t') with (DslZlib.ib_update (DslZlib.zt_ibufs t) id b).
    rewrite ib_lookup_update_other by exact ZI. exact REL.
  - apply (win_rep_proj m t); [reflexivity| exact WR].
  - eapply apart_subl; [| exact RA]. unfold trep_ranges.
    change (DslZlib.zt_ibufs t') with (DslZlib.ib_update (DslZlib.zt_ibufs t) id b). rewrite EH.
    apply subl_app; [apply subl_refl|]. apply subl_app; [| apply subl_refl].
    exact (flat_views_update_subl HA t t' id b (DslZlib.zt_ibufs t) EH V0).
  - intros i b' Hin. change (DslZlib.zt_heads t') with (DslZlib.zt_heads t).
    destruct (ib_update_in _ _ _ _ _ Hin) as [[-> ->]|H]; [split; [exact V1| split; [exact V2| exact V3]]| exact (IB i b' H)].
  - apply Forall_forall. intros [i b'] Hin. change (DslZlib.zt_ibufs t') with (DslZlib.ib_update (DslZlib.zt_ibufs t) id b) in Hin.
    destruct (ib_update_in _ _ _ _ _ Hin) as [[-> ->]|H].
    + unfold view_rep. rewrite EH, (cleared_none _ _ N1), (cleared_none _ _ N2), (cleared_none _ _ N3). cbn. tauto.
    + apply (view_rep_heads m LA HA t t' _ EH). exact (proj1 (Forall_forall _ _) VR _ H).
  - exact (nodup_ib_update _ id b NDV).
Qed.

Theorem trep_set_ihdr_ok : TREP_SET_IHDR.
Proof.
  intros m m' t LA HA id (IH & WR & HR & ND & HK & RA & IB & VR & NDV) AP Hid IH' AG.
  set (t' := DslZlib.zt_set_ihdr t id).
  assert (EH : DslZlib.zt_heads t' = DslZlib.zt_heads t) by reflexivity.
  split; [exact IH'|]. split; [| split; [| split; [exact ND| split; [exact HK| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]].
  - apply (win_rep_proj m' t); [reflexivity|].
    destruct (proj2 WR) as (b & Eb & _). apply (win_rep_frame m m' t LA b WR Eb). intros x Hx. apply AG.
    + apply (tfp_of_range t LA HA (blk_addr b + 16, Z.of_N DslZlib.SC_WIN));
        [unfold trep_ranges; rewrite Eb; left; reflexivity| cbn [fst snd]; lia].
    + apply AP. exact (win_range_arena m t LA b x WR Eb Hx).
  - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) HR e He) as HE.
    apply (head_rep_frame m m' LA HA e HE). intros r x Hr Hx. apply AG.
    + apply (tfp_of_range t LA HA r x); [eapply head_range_in; eassumption| exact Hx].
    + apply AP. exact (head_range_arena m LA HA e r x HE Hr Hx).
  - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) VR e He) as VE.
    apply (view_rep_heads m' LA HA t t' e EH). apply (view_rep_frame m m' LA HA t e VE). intros r x Hr Hx. apply AG.
    + apply (tfp_of_range t LA HA r x); [eapply view_range_in; eassumption| exact Hx].
    + apply AP. exact (view_range_arena m LA HA t e r x VE Hr Hx).
Qed.

Theorem trep_win_set_ok : TREP_WIN_SET.
Proof.
  intros m m' t LA HA b w (IH & WR & HR & ND & HK & RA & IB & VR & NDV) AP Eb RW' AG.
  set (t' := DslZlib.zt_set_win t w).
  assert (EH : DslZlib.zt_heads t' = DslZlib.zt_heads t) by reflexivity.
  assert (WA : forall x, blk_addr b + 16 <= x < blk_addr b + 16 + Z.of_N DslZlib.SC_WIN -> Malloc_iface.in_block (ArmStmtP.lib_arena LA) x)
    by (intros x Hx; exact (win_range_arena m t LA b x WR Eb Hx)).
  (* the window's range is apart from every other trep range *)
  assert (WOUT : forall r x, In r (flat_map (view_ranges HA t) (DslZlib.zt_ibufs t) ++ flat_map (head_ranges HA) (DslZlib.zt_heads t)) ->
                   fst r <= x < fst r + snd r -> ~ (blk_addr b + 16 <= x < blk_addr b + 16 + Z.of_N DslZlib.SC_WIN)).
  { intros r x Hr Hx Hw. unfold trep_ranges in RA. rewrite Eb in RA. cbn [app] in RA.
    exact (apart_app_mid [] [(blk_addr b + 16, Z.of_N DslZlib.SC_WIN)] _ (blk_addr b + 16, Z.of_N DslZlib.SC_WIN) r x RA
             (or_introl eq_refl) Hr Hw Hx). }
  split; [| split; [| split; [| split; [exact ND| split; [exact HK| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]]].
  - destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL| exact REL]].
    eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx.
    cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
    assert (HI : LibRepP.ihdr_range x) by (unfold LibRepP.ihdr_range; lia).
    apply AG; [left; exact HI|]. intros Hw. exact (AP x (WA x Hw) HI).
  - destruct WR as (L4 & b' & Eb' & Sz & _). split; [exact L4|]. rewrite Eb in Eb'. injection Eb' as <-.
    exists b. split; [exact Eb|]. split; [exact Sz| exact RW'].
  - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) HR e He) as HE.
    apply (head_rep_frame m m' LA HA e HE). intros r x Hr Hx. apply AG; [exact (tfp_of_range t LA HA r x (head_range_in t LA HA e r He Hr) Hx)|].
    apply (WOUT r x); [apply in_or_app; right; apply in_flat_map; exists e; auto| exact Hx].
  - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) VR e He) as VE.
    apply (view_rep_heads m' LA HA t t' e EH). apply (view_rep_frame m m' LA HA t e VE). intros r x Hr Hx.
    apply AG; [exact (tfp_of_range t LA HA r x (view_range_in t LA HA e r He Hr) Hx)|].
    apply (WOUT r x); [apply in_or_app; left; apply in_flat_map; exists e; auto| exact Hx].
Qed.

(** *** same buffers: the views and the saved pointers see the same Some / None *)
Lemma cleared_same : forall (o o' v : option (list Z)), (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) -> cleared o' v = cleared o v.
Proof. intros [l|] o' v H1 H2; [destruct (H1 l eq_refl) as (l' & -> & _)| rewrite (H2 eq_refl)]; reflexivity. Qed.
Lemma sync_ptr_same : forall HA key (o o' v : option (list Z)) p, (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) -> obuf_ptr HA key (match o with Some c => Some c | None => v end) p ->
  obuf_ptr HA key (match o' with Some c => Some c | None => v end) p.
Proof. intros HA key [l|] o' v p H1 H2 H; [destruct (H1 l eq_refl) as (l' & -> & _)| rewrite (H2 eq_refl)]; exact H. Qed.
Lemma sync_len_same : forall (o o' v : option (list Z)) cap, (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) ->
  (forall l, match o with Some c => Some c | None => v end = Some l -> Z.of_nat (length l) = cap) ->
  (forall l, match o' with Some c => Some c | None => v end = Some l -> Z.of_nat (length l) = cap).
Proof.
  intros [l0|] o' v cap H1 H2 H l E.
  - destruct (H1 l0 eq_refl) as (l' & -> & EL). injection E as <-. rewrite EL. apply (H l0 eq_refl).
  - rewrite (H2 eq_refl) in E. exact (H l E).
Qed.
Lemma view_put_same : forall HA t id g' e, same_bufs (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
  view_ranges HA (DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')) e = view_ranges HA t e
  /\ forall m LA, view_rep m LA HA t e -> view_rep m LA HA (DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')) e.
Proof.
  intros HA t id g' [i b] SB. unfold view_ranges, view_rep. cbn [DslZlib.zt_set_heads DslZlib.zt_heads].
  destruct (Z.eq_dec i id) as [->|NE].
  - rewrite hd_lookup_update_same. destruct SB as (X1 & X2 & N1 & N2 & C1 & C2 & _).
    rewrite (cleared_same _ _ _ X1 X2), (cleared_same _ _ _ N1 N2), (cleared_same _ _ _ C1 C2). auto.
  - rewrite hd_lookup_update_other by exact NE. auto.
Qed.

Theorem trep_head_put_ok : TREP_HEAD_PUT.
Proof.
  intros m m' t LA HA id g' (IH & WR & HR & ND & HK & RA & IB & VR & NDV) AP Hid SB HN AG VB.
  set (t' := DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')).
  destruct (hd_split (DslZlib.zt_heads t) id g' Hid) as (pre & g0 & post & EH & NI & EL & EU).
  pose proof SB as SB0. rewrite EL in SB0.
  assert (ER : head_ranges HA (id, g') = head_ranges HA (id, g0)) by (apply head_ranges_same; exact SB0).
  set (W := match sc_win_blk LA with Some b => [(blk_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end
              ++ flat_map (view_ranges HA t) (DslZlib.zt_ibufs t)).
  assert (ETR : trep_ranges t LA HA
                = (W ++ flat_map (head_ranges HA) pre) ++ head_ranges HA (id, g0) ++ flat_map (head_ranges HA) post).
  { unfold trep_ranges, W. rewrite EH, flat_map_app. cbn [flat_map]. rewrite !app_assoc. reflexivity. }
  assert (EV : flat_map (view_ranges HA t') (DslZlib.zt_ibufs t') = flat_map (view_ranges HA t) (DslZlib.zt_ibufs t)).
  { change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t).
    assert (GEN : forall ibs, flat_map (view_ranges HA t') ibs = flat_map (view_ranges HA t) ibs).
    { intros ibs. induction ibs as [|e r IHr]; cbn [flat_map]; [reflexivity|].
      rewrite (proj1 (view_put_same HA t id g' e SB)), IHr. reflexivity. }
    apply GEN. }
  assert (ETR' : trep_ranges t' LA HA = trep_ranges t LA HA).
  { rewrite ETR. unfold trep_ranges. rewrite EV. change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g').
    rewrite EU, flat_map_app. cbn [flat_map]. rewrite ER. unfold W. rewrite !app_assoc. reflexivity. }
  (* every other trep range misses the header's ranges *)
  assert (OUT : forall r x, In r (head_ranges HA (id, g')) -> fst r <= x < fst r + snd r ->
                  forall r2, In r2 ((W ++ flat_map (head_ranges HA) pre) ++ flat_map (head_ranges HA) post) ->
                  ~ (fst r2 <= x < fst r2 + snd r2)).
  { intros r x Hr Hx r2 Hr2 Hx2. rewrite ER in Hr. rewrite ETR in RA. exact (apart_app_mid _ _ _ r r2 x RA Hr Hr2 Hx Hx2). }
  assert (INT : forall r, In r ((W ++ flat_map (head_ranges HA) pre) ++ flat_map (head_ranges HA) post) -> In r (trep_ranges t LA HA)).
  { intros r Hr. rewrite ETR. apply in_app_or in Hr. apply in_or_app.
    destruct Hr as [Hr|Hr]; [left; exact Hr| right; apply in_or_app; right; exact Hr]. }
  assert (FRm : forall r x, In r ((W ++ flat_map (head_ranges HA) pre) ++ flat_map (head_ranges HA) post) ->
                  fst r <= x < fst r + snd r -> m' (wa x) = m (wa x)).
  { intros r x Hr Hx. apply AG; [exact (tfp_of_range t LA HA r x (INT r Hr) Hx)|]. intros r' Hr' Hxr'. exact (OUT r' x Hr' Hxr' r Hr Hx). }
  assert (MF : map fst (DslZlib.hd_update (DslZlib.zt_heads t) id g') = map fst (DslZlib.zt_heads t))
    by (apply map_fst_update; exact Hid).
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  - (* ihdr *)
    destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL|]].
    + eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx.
      cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      assert (HI : LibRepP.ihdr_range x) by (unfold LibRepP.ihdr_range; lia).
      apply AG; [left; exact HI|]. intros r Hr Hxr. exact (AP x (head_range_arena m' LA HA (id, g') r x HN Hr Hxr) HI).
    + unfold hview in *. change (DslZlib.zt_ihdr t') with (DslZlib.zt_ihdr t). change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t).
      change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g').
      destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. cbv zeta in REL |- *.
      destruct REL as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      rewrite MF. split; [exact I1|]. split; [exact I2|].
      destruct (Z.eq_dec (DslZlib.zt_ihdr t) id) as [E|NE].
      * rewrite E in *. rewrite hd_lookup_update_same. rewrite EL in I3, I4, I5, I6, I7, I8.
        cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm] in I3, I4, I5, I8 |- *.
        destruct SB0 as (X1 & X2 & N1 & N2 & C1 & C2 & M1 & M2 & M3). destruct I8 as (I8 & L1 & L2 & L3).
        split; [eapply sync_ptr_same; eassumption|]. split; [eapply sync_ptr_same; eassumption|].
        split; [eapply sync_ptr_same; eassumption|].
        split; [rewrite M1; exact I6|]. split; [rewrite M2; exact I7|]. split; [rewrite M3; exact I8|].
        split; [exact (sync_len_same _ _ _ _ X1 X2 L1)|]. split; [exact (sync_len_same _ _ _ _ N1 N2 L2)| exact (sync_len_same _ _ _ _ C1 C2 L3)].
      * rewrite hd_lookup_update_other by exact NE. tauto.
  - (* window *)
    apply (win_rep_proj m' t); [reflexivity|].
    destruct (proj2 WR) as (b & Eb & _). apply (win_rep_frame m m' t LA b WR Eb). intros x Hx.
    apply (FRm (blk_addr b + 16, Z.of_N DslZlib.SC_WIN)); [| cbn [fst snd]; lia].
    apply in_or_app; left. apply in_or_app; left. unfold W. rewrite Eb. left. reflexivity.
  - (* the headers *)
    change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g'). rewrite EU. rewrite EH in HR.
    apply Forall_app in HR. destruct HR as [HRp HRq]. inversion HRq as [|e0 l0 _ HRq']; subst.
    apply Forall_app. split; [| constructor; [exact HN|]].
    + apply Forall_forall. intros e He. apply (head_rep_frame m m' LA HA e (proj1 (Forall_forall _ _) HRp e He)).
      intros r x Hr Hx. apply (FRm r x); [| exact Hx]. apply in_or_app. left. apply in_or_app. right. apply in_flat_map. exists e. auto.
    + apply Forall_forall. intros e He. apply (head_rep_frame m m' LA HA e (proj1 (Forall_forall _ _) HRq' e He)).
      intros r x Hr Hx. apply (FRm r x); [| exact Hx]. apply in_or_app. right. apply in_flat_map. exists e. auto.
  - change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g'). rewrite MF. exact ND.
  - change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g'). rewrite MF. exact HK.
  - rewrite ETR'. exact RA.
  - intros i b Hin. change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t) in Hin.
    change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g').
    destruct (Z.eq_dec i id) as [->|NE].
    + rewrite hd_lookup_update_same. exact (VB b Hin).
    + rewrite hd_lookup_update_other by exact NE. exact (IB i b Hin).
  - change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t). apply Forall_forall. intros e He.
    apply (proj2 (view_put_same HA t id g' e SB)). apply (view_rep_frame m m' LA HA t e (proj1 (Forall_forall _ _) VR e He)).
    intros r x Hr Hx. apply (FRm r x); [| exact Hx]. apply in_or_app; left. apply in_or_app; left. unfold W.
    apply in_or_app; right. apply in_flat_map. exists e. auto.
  - exact NDV.
Qed.

(** *** a new header: an old view's buffers under the new header map *)
Lemma obuf_cells_ha_some : forall m LA HA HA' key o, obuf_cells m LA HA key o ->
  (forall p, HA key = Some p -> HA' key = HA key) -> obuf_cells m LA HA' key o.
Proof.
  intros m LA HA HA' key [l|] H E; [| exact I].
  destruct H as (p & Hp & REST). exists p. rewrite (E p Hp). split; [exact Hp| exact REST].
Qed.

Theorem trep_new_head_ok : TREP_NEW_HEAD.
Proof.
  intros m m' t LA LA' HA HA' g pre (IH & WR & HR & ND & HK & RA & IB & VR & NDV) Hpos Hfresh Hibf ELA HAg HN RA' AG.
  cbv zeta in HAg. set (id := fst (DslZlib.zt_new_head t g)) in *.
  assert (EU : DslZlib.zt_heads (snd (DslZlib.zt_new_head t g)) = DslZlib.hd_update (DslZlib.zt_heads t) id g) by reflexivity.
  assert (EH : DslZlib.zt_heads (snd (DslZlib.zt_new_head t g)) = DslZlib.zt_heads t ++ [(id, g)])
    by (rewrite EU; apply hd_update_fresh; exact Hfresh).
  assert (EB : DslZlib.zt_ibufs (snd (DslZlib.zt_new_head t g)) = DslZlib.zt_ibufs t) by reflexivity.
  assert (L3 : (3 <= length LA)%nat) by (pose proof (proj1 WR); lia).
  assert (NEh : forall i gi, In (i, gi) (DslZlib.zt_heads t) -> i <> id).
  { intros i gi Hin E. apply Hfresh. rewrite <- E. apply in_map_iff. exists (i, gi). auto. }
  assert (NEv : forall i b, In (i, b) (DslZlib.zt_ibufs t) -> i <> id).
  { intros i b Hin E. apply Hibf. rewrite <- E. apply in_map_iff. exists (i, b). auto. }
  (* a key HA files for a view's buffer is not one of the new id's keys *)
  assert (VKEY : forall i k p, In i (map fst (DslZlib.zt_ibufs t)) -> 1 <= k <= 3 -> HA (hkey i k) = Some p ->
                   HA' (hkey i k) = HA (hkey i k)).
  { intros i k p Hi Hk Hp. apply HAg.
    - intros E. rewrite E in Hp. apply Hfresh. exact (HK id p Hpos Hp).
    - intros E. apply Hibf. rewrite <- (hkey_inj i id k 1 Hk ltac:(lia) E). exact Hi.
    - intros E. apply Hibf. rewrite <- (hkey_inj i id k 2 Hk ltac:(lia) E). exact Hi.
    - intros E. apply Hibf. rewrite <- (hkey_inj i id k 3 Hk ltac:(lia) E). exact Hi. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  - (* ihdr *)
    destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL|]].
    + eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx.
      cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      apply AG. left. unfold LibRepP.ihdr_range. lia.
    + unfold hview in *. change (DslZlib.zt_ihdr (snd (DslZlib.zt_new_head t g))) with (DslZlib.zt_ihdr t). rewrite EU, EB.
      destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. cbv zeta in REL |- *.
      destruct REL as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      assert (Pi : 0 < DslZlib.zt_ihdr t) by exact (heads_pos m LA HA _ _ HR I1).
      assert (NEi : DslZlib.zt_ihdr t <> id) by (intros E; apply Hfresh; rewrite <- E; exact I1).
      pose proof (old_key_agree HA HA' id (DslZlib.zt_ihdr t) Hpos Pi NEi HAg) as (A0 & A1 & A2 & A3).
      rewrite hd_lookup_update_other by exact NEi.
      split; [rewrite hd_update_fresh by exact Hfresh; rewrite map_app; apply in_or_app; left; exact I1|].
      split; [rewrite A0; exact I2|].
      split; [eapply obuf_ptr_ha; [exact A1| exact I3]|]. split; [eapply obuf_ptr_ha; [exact A2| exact I4]|].
      split; [eapply obuf_ptr_ha; [exact A3| exact I5]|]. tauto.
  - (* window *)
    apply (win_rep_proj m' t); [reflexivity|]. subst LA'. apply win_rep_app.
    destruct (proj2 WR) as (b & Eb & _). apply (win_rep_frame m m' t LA b WR Eb). intros x Hx. apply AG.
    apply (tfp_of_range t LA HA (blk_addr b + 16, Z.of_N DslZlib.SC_WIN));
      [unfold trep_ranges; rewrite Eb; left; reflexivity| cbn [fst snd]; lia].
  - (* the headers *)
    rewrite EH. apply Forall_app. split; [| constructor; [exact HN| constructor]].
    apply Forall_forall. intros [i gi] He. pose proof (proj1 (Forall_forall _ _) HR (i, gi) He) as HE.
    apply (head_rep_ha m' LA' HA HA' i gi (old_key_agree HA HA' id i Hpos (proj1 HE) (NEh i gi He) HAg)).
    subst LA'. apply head_rep_app; [exact L3|].
    apply (head_rep_frame m m' LA HA (i, gi) HE). intros r x Hr Hx. apply AG.
    apply (tfp_of_range t LA HA r x); [eapply head_range_in; eassumption| exact Hx].
  - rewrite EH, map_app. apply nodup_snoc; [exact ND| exact Hfresh].
  - intros k a Pk Ek. rewrite EH, map_app. apply in_or_app.
    destruct (Z.eq_dec k id) as [->|NEk]; [right; left; reflexivity|]. left. apply (HK k a Pk). rewrite <- Ek. symmetry.
    apply HAg; [exact NEk| unfold hkey; lia| unfold hkey; lia| unfold hkey; lia].
  - exact RA'.
  - intros i b Hin. rewrite EB in Hin. rewrite EU.
    rewrite hd_lookup_update_other by exact (NEv i b Hin). exact (IB i b Hin).
  - (* the views *)
    rewrite EB. apply Forall_forall. intros [i b] Hin. pose proof (proj1 (Forall_forall _ _) VR (i, b) Hin) as VE.
    assert (Hi : In i (map fst (DslZlib.zt_ibufs t))) by (apply in_map_iff; exists (i, b); auto).
    assert (VE' : view_rep m' LA HA t (i, b)).
    { apply (view_rep_frame m m' LA HA t (i, b) VE). intros r x Hr Hx. apply AG.
      exact (tfp_of_range t LA HA r x (view_range_in t LA HA (i, b) r Hin Hr) Hx). }
    destruct VE' as (OE & ON & OC). unfold view_rep. rewrite EU, hd_lookup_update_other by exact (NEv i b Hin).
    subst LA'.
    split; [| split]; (apply obuf_cells_app; [exact L3|]); (eapply obuf_cells_ha_some; [eassumption|]); intros p Hp;
      [exact (VKEY i 1 p Hi ltac:(lia) Hp)| exact (VKEY i 2 p Hi ltac:(lia) Hp)| exact (VKEY i 3 p Hi ltac:(lia) Hp)].
  - rewrite EB. exact NDV.
Qed.

(** ZtLawsP r3 (       's ser_gzhead read): a filed header is represented, trep's Forall head_rep at the looked-up entry *)
Theorem trep_head_read_ok : TREP_HEAD_READ.
Proof.
  intros m t LA HA id (_ & _ & HR & _) Hid.
  destruct (hd_split (DslZlib.zt_heads t) id (DslZlib.hd_lookup (DslZlib.zt_heads t) id) Hid) as (pre & g0 & post & E & _ & L & _).
  rewrite L. rewrite Forall_forall in HR. apply HR. rewrite E. apply in_or_app. right. left. reflexivity.
Qed.
