(*                               (                      ;              's word       ;            /     ): D17b/DP/Tr2/Sp/ZtSyncP.v
   = the PLAIN (DP) twin of              's fresh plain-tactic                          (md5         , below its own header
   unchanged): ONLY its imports moved to the DP vocabulary (DUImg -> DPImg; D17b/DU/Tr2 LibRepP, ArmStmtP -> D17b/DP/Tr2;
   D17b/DU/Tr2/Sp ZtRepU, ZtLawsU ->       's D17b/DP/Tr2/Sp/ZtRepP and my D17b/DP/Tr2/Sp/ZtLawsP         ). ZtRepP and ZtRepU
   (r3) are the same trep, and ZtLawsP and ZtLawsU state the same TREP_HEAD_PUT_SYNC, so the proof reads the same.
   Gives trep_head_put_sync_ok : ZtLawsP.TREP_HEAD_PUT_SYNC (the plain HEAD_PUT_SYNC of                 ) with NO replay text in
   its closure; the 11-15 REPLAY copy D17b/DP/ZtSyncP (        ) stays unbuilt-on. Tool                      Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtSyncP. The UBSan text's own comment follows. *)
(*                                 (             's assignment       ;                            ; RULING    ): D17b/DU/Tr2/Sp/ZtSyncU.v
   = a FRESH plain-tactic proof of the UBSan law TREP_HEAD_PUT_SYNC (D17b/DU/Tr2/Sp/ZtLawsU, the 11-15 DU/ZtLawsP.v l.121 ported)
   for       's r2 DU trep (D17b/DU/Tr2/Sp/ZtRepU 166639ee). The 11-15 proof D17b/DU/ZtSyncU.v is replay form over ArmStmtU and
   cannot compile on r2; through the replay filter it shows only its lemma names and statements, which are kept here (ib_split,
   ib_lookup_notin, ib_update_fresh, ib_lookup_in, obuf_range_kept, head_ranges_kept, sync_ptr_kept, sync_len_kept, rdec,
   field_count, view_put_other, flat_views_other, trep_head_put_sync_ok); every proof below is new, in the form of the 11-15
   trep_head_put_ok (D17b/DU/ZtLawsPfU.v l.459, tactic form in       's r2a K00 copy         ).
   Helpers copied under their names (RULING    ; imports re-pointed: LibRepU -> DU Tr2 LibRepP, ArmStmtU -> DU Tr2 ArmStmtP,
   the D17b.DU ZtRepU -> D17b.DU.Tr2.Sp ZtRepU): from 11-15 D17b/DU/ZtRepLawsU.v (r2a 24b64489) l.19-150 (zof_ntonat,
   nth_error_firstn_in, sc_win_lib_arena, win_bytes_length, zbytes_size, tfp_of_range, the cleaves / cagree / hsplit tactics,
   obuf_cells_frame, head_rep_frame, obuf_range_arena, head_range_arena, view_rep_frame) and from 11-15 D17b/DU/ZtLawsPfU.v
   (r2a 1d3faeaf) l.22-341 (apart_idx, apart_app_mid, hd_split, hd_lookup_update_other / _same, win_bytes_proj, win_rep_proj,
   win_rep_frame, map_fst_update, nodup_snoc, ib_lookup_update_other / _same, map_fst_ib_update, nodup_ib_update,
   ib_update_in_nd, disj, apart_cons, subl and its lemmas, apart_subl, apart_perm).
   THE ARGUMENT. put_sync = hd_put + the re-sync of header id's driver view (ib_sync keeps the old view for a field the new
   header lacks). A buffer inflate CLEARED moves its range from the header's ranges to the view's: when id had a view, the new
   trep_ranges is a PERMUTATION of the old (field_count, by count_occ); when it had none, the new view adds no range and the
   new list is a SUBLIST of the old. The memory frame (the law's premise) protects every old range but the new header's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP ZtLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** * helpers of 11-15 D17b/DU/ZtRepLawsU.v (    copies)                  *)
(* ===================================================================== *)
(** ZtRepLawsU.v l.19 *)
Lemma zof_ntonat n : Z.of_nat (N.to_nat n) = Z.of_N n.
Proof. lia. Qed.
(** ZtRepLawsU.v l.22 *)
Lemma nth_error_firstn_in {A} : forall (l : list A) n k x, nth_error l k = Some x -> (k < n)%nat -> In x (firstn n l).
Proof.
  induction l as [|y l IH]; intros n k x E L; [destruct k; discriminate E|].
  destruct n as [|n]; [lia|]. destruct k as [|k]; cbn in E |- *; [left; congruence| right; apply (IH n k x E); lia].
Qed.
(** ZtRepLawsU.v l.28 *)
Lemma sc_win_lib_arena : forall LA b, sc_win_blk LA = Some b -> (4 <= length LA)%nat -> In b (ArmStmtP.lib_arena LA).
Proof. intros LA b E L. unfold sc_win_blk, ArmStmtP.lib_arena in *. apply (nth_error_firstn_in LA _ _ b E). lia. Qed.
(** ZtRepLawsU.v l.36, l.39 *)
Lemma win_bytes_length t : length (win_bytes t) = N.to_nat DslZlib.SC_WIN.
Proof. unfold win_bytes. rewrite length_map, length_seq. reflexivity. Qed.
Lemma zbytes_size l : cells_size [zbytes l] = length l.
Proof. unfold zbytes. cbn [cells_size csize]. lia. Qed.
(** ZtRepLawsU.v l.43 *)
Lemma tfp_of_range : forall t LA HA r x, In r (trep_ranges t LA HA) -> fst r <= x < fst r + snd r -> tfp t LA HA x.
Proof. intros t LA HA r x Hr Hx. right. exists r. auto. Qed.
(** ZtRepLawsU.v l.50 *)
Lemma view_range_in : forall t LA HA e r, In e (DslZlib.zt_ibufs t) -> In r (view_ranges HA t e) -> In r (trep_ranges t LA HA).
Proof.
  intros t LA HA e r He Hr. unfold trep_ranges. apply in_or_app. right. apply in_or_app. left.
  apply in_flat_map. exists e. auto.
Qed.

(** ZtRepLawsU.v l.57-60 *)
Ltac cleaves tac := first [ assumption | lazymatch goal with |- _ /\ _ => split; [cleaves tac| cleaves tac] end | tac ].
Ltac cagree AG := eapply LibRepP.rw_cells_agree; [eassumption| intros ?x ?Hx; apply AG;
  cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia].
Ltac hsplit H := repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.

(** ZtRepLawsU.v l.63 *)
Lemma obuf_cells_frame : forall m m' LA HA key o, obuf_cells m LA HA key o ->
  (forall r x, In r (obuf_range HA key o) -> fst r <= x < fst r + snd r -> m' (wa x) = m (wa x)) -> obuf_cells m' LA HA key o.
Proof.
  intros m m' LA HA key [l|] H AG; [| exact I].
  destruct H as (p & Hp & IA & RW & B). exists p. split; [exact Hp|]. split; [exact IA|]. split; [| exact B].
  eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx. rewrite zbytes_size in Hx.
  apply (AG (p, Z.of_nat (length l))); [unfold obuf_range; rewrite Hp; left; reflexivity| cbn [fst snd]; lia].
Qed.
(** ZtRepLawsU.v l.72 *)
Lemma head_rep_frame : forall m m' LA HA e, head_rep m LA HA e ->
  (forall r x, In r (head_ranges HA e) -> fst r <= x < fst r + snd r -> m' (wa x) = m (wa x)) -> head_rep m' LA HA e.
Proof.
  intros m m' LA HA [id g] (Hid & (s & Hs & IA & GC) & OE & ON & OC) AG.
  unfold head_ranges in AG. rewrite Hs in AG.
  assert (AGs : forall x, s <= x < s + 80 -> m' (wa x) = m (wa x)).
  { intros x Hx. apply (AG (s, Z.of_N SIZEOF_gz_header)); [left; reflexivity| cbn [fst snd]; unfold SIZEOF_gz_header; lia]. }
  split; [exact Hid|]. split; [| split; [| split]].
  - exists s. split; [exact Hs|]. split; [exact IA|].
    destruct GC as (S0 & S8 & SB & ex & nm & cm & GC).
    split; [exact S0|]. split; [exact S8|]. split; [exact SB|]. exists ex, nm, cm.
    hsplit GC. cleaves ltac:(cagree AGs).
  - eapply obuf_cells_frame; [exact OE|]. intros r x Hr Hx. apply (AG r x); [| exact Hx].
    apply in_or_app; right. apply in_or_app; left. exact Hr.
  - eapply obuf_cells_frame; [exact ON|]. intros r x Hr Hx. apply (AG r x); [| exact Hx].
    apply in_or_app; right. apply in_or_app; right. apply in_or_app; left. exact Hr.
  - eapply obuf_cells_frame; [exact OC|]. intros r x Hr Hx. apply (AG r x); [| exact Hx].
    apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. exact Hr.
Qed.
(** ZtRepLawsU.v l.106 *)
Lemma obuf_range_arena : forall m LA HA key o r x, obuf_cells m LA HA key o -> In r (obuf_range HA key o) ->
  fst r <= x < fst r + snd r -> Malloc_iface.in_block (ArmStmtP.lib_arena LA) x.
Proof.
  intros m LA HA key [l|] r x H Hr Hx; [| destruct Hr].
  destruct H as (p & Hp & IA & RW). unfold obuf_range in Hr. rewrite Hp in Hr. destruct Hr as [<-|[]].
  eapply LibRepP.in_lib_arena_bytes; [exact IA| cbn [fst snd] in Hx; exact Hx].
Qed.
(** ZtRepLawsU.v l.114 *)
Lemma head_range_arena : forall m LA HA e r x, head_rep m LA HA e -> In r (head_ranges HA e) ->
  fst r <= x < fst r + snd r -> Malloc_iface.in_block (ArmStmtP.lib_arena LA) x.
Proof.
  intros m LA HA [id g] r x (Hid & (s & Hs & IA & GC) & OE & ON & OC) Hr Hx.
  unfold head_ranges in Hr. rewrite Hs in Hr.
  apply in_app_or in Hr. destruct Hr as [[<-|[]]|Hr].
  - eapply LibRepP.in_lib_arena_bytes; [exact IA| cbn [fst snd] in Hx; exact Hx].
  - apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena m LA HA _ _ r x OE Hr Hx)|].
    apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena m LA HA _ _ r x ON Hr Hx)|].
    exact (obuf_range_arena m LA HA _ _ r x OC Hr Hx).
Qed.
(** ZtRepLawsU.v l.127 *)
Lemma view_rep_frame : forall m m' LA HA t e, view_rep m LA HA t e ->
  (forall r x, In r (view_ranges HA t e) -> fst r <= x < fst r + snd r -> m' (wa x) = m (wa x)) -> view_rep m' LA HA t e.
Proof.
  intros m m' LA HA t [id b] (OE & ON & OC) AG. unfold view_ranges in AG.
  split; [| split].
  - eapply obuf_cells_frame; [exact OE|]. intros r x Hr Hx. apply (AG r x); [| exact Hx]. apply in_or_app; left. exact Hr.
  - eapply obuf_cells_frame; [exact ON|]. intros r x Hr Hx. apply (AG r x); [| exact Hx].
    apply in_or_app; right. apply in_or_app; left. exact Hr.
  - eapply obuf_cells_frame; [exact OC|]. intros r x Hr Hx. apply (AG r x); [| exact Hx].
    apply in_or_app; right. apply in_or_app; right. exact Hr.
Qed.

(* ===================================================================== *)
(** * helpers of 11-15 D17b/DU/ZtLawsPfU.v (    copies)                   *)
(* ===================================================================== *)
(** ZtLawsPfU.v l.22, l.26 *)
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
(** ZtLawsPfU.v l.46 *)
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
(** ZtLawsPfU.v l.59, l.69 *)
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
(** ZtLawsPfU.v l.182-193 (never let the kernel decide [win_bytes t' = win_bytes t] by conversion: rewrite with these) *)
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
(** ZtLawsPfU.v l.196, l.203 *)
Lemma map_fst_update : forall (l : list (Z * gz_header)) id g', In id (map fst l) ->
  map fst (DslZlib.hd_update l id g') = map fst l.
Proof.
  intros l id g' Hin. destruct (hd_split l id g' Hin) as (pre & g0 & post & E & _ & _ & U).
  rewrite U, E, !map_app. reflexivity.
Qed.
Lemma nodup_snoc {A} : forall (l : list A) x, NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros l x ND NI. apply NoDup_ListNoDup. apply NoDup_ListNoDup in ND. revert ND NI.
  induction l as [|y l IH]; intros ND NI; [apply List.NoDup_cons; [intros []| apply List.NoDup_nil]|].
  rewrite <- app_comm_cons. apply List.NoDup_cons_iff in ND. destruct ND as [NY ND']. apply List.NoDup_cons.
  - intros H. apply in_app_or in H. destruct H as [H|[E|[]]]; [exact (NY H)| subst; apply NI; left; reflexivity].
  - apply IH; [exact ND'| intros H; apply NI; right; exact H].
Qed.
(** ZtLawsPfU.v l.229-270 *)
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
(** ZtLawsPfU.v l.273-321 *)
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

(* ===================================================================== *)
(** * the 11-15 ZtSyncU lemmas (their statements; fresh proofs)          *)
(* ===================================================================== *)
(** the views' list around the header's id *)
Lemma ib_split : forall (l : list (Z * DslZlib.ibufs)) id b', In id (map fst l) ->
  exists pre b0 post, l = pre ++ (id, b0) :: post /\ ~ In id (map fst pre) /\ DslZlib.ib_lookup l id = b0
    /\ DslZlib.ib_update l id b' = pre ++ (id, b') :: post.
Proof.
  induction l as [|[i h] l IH]; intros id b' Hin; [destruct Hin|].
  cbn in Hin |- *. destruct (Z.eqb_spec i id) as [<-|NE].
  - exists [], h, l. split; [reflexivity| split; [intros []| split; reflexivity]].
  - destruct Hin as [E|Hin]; [congruence|].
    destruct (IH id b' Hin) as (pre & b0 & post & E & NI & L & U).
    exists ((i, h) :: pre), b0, post. split; [rewrite E; reflexivity|]. split; [cbn; intros [E'|E']; [congruence| exact (NI E')]|].
    split; [exact L| rewrite U; reflexivity].
Qed.
Lemma ib_lookup_notin : forall (l : list (Z * DslZlib.ibufs)) id, ~ In id (map fst l) -> DslZlib.ib_lookup l id = DslZlib.ib_empty.
Proof.
  induction l as [|[k x] l IH]; intros id NI; cbn; [reflexivity|].
  cbn in NI. destruct (Z.eqb_spec k id) as [<-|NK]; [exfalso; apply NI; left; reflexivity|].
  apply IH. intros H; apply NI; right; exact H.
Qed.
Lemma ib_update_fresh : forall (l : list (Z * DslZlib.ibufs)) id b, ~ In id (map fst l) -> DslZlib.ib_update l id b = l ++ [(id, b)].
Proof.
  induction l as [|[k x] l IH]; intros id b NI; cbn; [reflexivity|].
  cbn in NI. destruct (Z.eqb_spec k id) as [<-|NK]; [exfalso; apply NI; left; reflexivity|].
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.
Lemma ib_update_has : forall (l : list (Z * DslZlib.ibufs)) id b, In (id, b) (DslZlib.ib_update l id b).
Proof.
  induction l as [|[k x] l IH]; intros id b; cbn; [left; reflexivity|].
  destruct (Z.eqb_spec k id) as [<-|NK]; [left; reflexivity| right; apply IH].
Qed.
Lemma ib_lookup_in : forall (l : list (Z * DslZlib.ibufs)) id, In id (map fst l) -> In (id, DslZlib.ib_lookup l id) l.
Proof.
  induction l as [|[k x] l IH]; intros id Hin; [destruct Hin|].
  cbn in Hin |- *. destruct (Z.eqb_spec k id) as [<-|NK]; [left; reflexivity|].
  right. apply IH. destruct Hin as [E|H]; [congruence| exact H].
Qed.

(** the two shapes of an optional buffer's range *)
Lemma obuf_range_none : forall HA key, obuf_range HA key None = [].
Proof. reflexivity. Qed.
Lemma obuf_range_some : forall HA key l,
  obuf_range HA key (Some l) = match HA key with Some p => [(p, Z.of_nat (length l))] | None => [] end.
Proof. reflexivity. Qed.

(** kept buffers: ranges and the saved pointers *)
Lemma obuf_range_kept : forall HA key o o', buf_kept o o' -> subl (obuf_range HA key o') (obuf_range HA key o).
Proof.
  intros HA key o [l'|] K; cbn in K.
  - destruct K as (l & -> & EL). rewrite !obuf_range_some, EL. apply subl_refl.
  - rewrite obuf_range_none. apply subl_nil_l.
Qed.
Lemma head_ranges_kept : forall HA id g g', bufs_kept g g' -> subl (head_ranges HA (id, g')) (head_ranges HA (id, g)).
Proof.
  intros HA id g g' (K1 & K2 & K3 & _). unfold head_ranges.
  apply subl_app; [apply subl_refl|]. apply subl_app; [apply obuf_range_kept; exact K1|].
  apply subl_app; [apply obuf_range_kept; exact K2| apply obuf_range_kept; exact K3].
Qed.
Lemma sync_ptr_kept : forall HA key (o o' v : option (list Z)) p, buf_kept o o' -> (forall l, o = Some l -> v = Some l) ->
  obuf_ptr HA key (match o with Some c => Some c | None => v end) p ->
  obuf_ptr HA key (match o' with Some c => Some c | None => match o' with Some c => Some c | None => v end end) p.
Proof.
  intros HA key o [l'|] v p K V H; cbn in K |- *.
  - destruct K as (l & -> & _). exact H.
  - destruct o as [l|]; [rewrite (V l eq_refl); exact H| exact H].
Qed.
Lemma sync_len_kept : forall (o o' v : option (list Z)) cap, buf_kept o o' -> (forall l, o = Some l -> v = Some l) ->
  (forall l, match o with Some c => Some c | None => v end = Some l -> Z.of_nat (length l) = cap) ->
  (forall l, match o' with Some c => Some c | None => match o' with Some c => Some c | None => v end end = Some l ->
             Z.of_nat (length l) = cap).
Proof.
  intros o [l'|] v cap K V H l E; cbn in K, E.
  - destruct K as (l0 & -> & EL). injection E as <-. rewrite EL. apply (H l0 eq_refl).
  - destruct o as [l0|].
    + rewrite (V l0 eq_refl) in E. injection E as <-. apply (H l0 eq_refl).
    + exact (H l E).
Qed.

(** the count of each range in one field's view part and header part *)
Definition rdec (a b : Z * Z) : {a = b} + {a <> b}.
Proof. decide equality; apply Z.eq_dec. Defined.
Lemma field_count : forall HA key (o o' v : option (list Z)), buf_kept o o' -> (forall l, o = Some l -> v = Some l) -> forall x,
  count_occ rdec (obuf_range HA key (cleared o' (match o' with Some c => Some c | None => v end)) ++ obuf_range HA key o') x
  = count_occ rdec (obuf_range HA key (cleared o v) ++ obuf_range HA key o) x.
Proof.
  intros HA key o [l'|] v K V x; cbn in K.
  - destruct K as (l & -> & EL). cbn [cleared]. rewrite !obuf_range_some, EL. reflexivity.
  - cbn [cleared]. destruct o as [l|].
    + rewrite (V l eq_refl). cbn [cleared]. rewrite !count_occ_app, !obuf_range_none. cbn [count_occ]. lia.
    + reflexivity.
Qed.
(** a field of the new view: what it represents, from the old header's buffer or the old view (id had a view), or nothing *)
Lemma vfield_src : forall m LA HA key (o o' v : option (list Z)), buf_kept o o' -> (forall l, o = Some l -> v = Some l) ->
  obuf_cells m LA HA key o -> obuf_cells m LA HA key (cleared o v) ->
  obuf_cells m LA HA key (cleared o' (match o' with Some c => Some c | None => v end)).
Proof.
  intros m LA HA key o [l'|] v K V H1 H2; cbn in K |- *; [exact I|].
  destruct o as [l|]; [rewrite (V l eq_refl); exact H1| exact H2].
Qed.
Lemma vfield_fresh_cells : forall m LA HA key (o' : option (list Z)),
  obuf_cells m LA HA key (cleared o' (match o' with Some c => Some c | None => None end)).
Proof. intros m LA HA key [l'|]; exact I. Qed.
Lemma vfield_fresh_range : forall HA key (o' : option (list Z)),
  obuf_range HA key (cleared o' (match o' with Some c => Some c | None => None end)) = [].
Proof. intros HA key [l'|]; reflexivity. Qed.

(** views of ids other than the header's are unchanged by the write-back *)
Lemma view_put_other : forall HA t t' id g' i b, DslZlib.zt_heads t' = DslZlib.hd_update (DslZlib.zt_heads t) id g' -> i <> id ->
  view_ranges HA t' (i, b) = view_ranges HA t (i, b) /\ forall m LA, view_rep m LA HA t (i, b) -> view_rep m LA HA t' (i, b).
Proof.
  intros HA t t' id g' i b E NE. unfold view_ranges, view_rep. rewrite E, hd_lookup_update_other by exact NE. auto.
Qed.
Lemma flat_views_other : forall HA t t' id g' l, DslZlib.zt_heads t' = DslZlib.hd_update (DslZlib.zt_heads t) id g' ->
  ~ In id (map fst l) -> flat_map (view_ranges HA t') l = flat_map (view_ranges HA t) l.
Proof.
  intros HA t t' id g' l E. induction l as [|[i b] l IH]; intros NI; cbn [flat_map]; [reflexivity|].
  cbn in NI. rewrite (proj1 (view_put_other HA t t' id g' i b E ltac:(intros ->; apply NI; left; reflexivity))).
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.

(* ===================================================================== *)
(** * THE LAW                                                             *)
(* ===================================================================== *)
Theorem trep_head_put_sync_ok : TREP_HEAD_PUT_SYNC.
Proof.
  intros m m' t LA HA id g' (IH & WR & HR & ND & HK & RA & IB & VR & NDV) AP Hid IHV BK HN AG.
  destruct (hd_split (DslZlib.zt_heads t) id g' Hid) as (pre & g0 & post & EH & NI & EL & EU).
  pose proof BK as BK0. rewrite EL in BK0.
  (* the table after the write-back *)
  assert (ET2H : DslZlib.zt_heads (put_sync t id g') = DslZlib.hd_update (DslZlib.zt_heads t) id g') by reflexivity.
  assert (ET2I : DslZlib.zt_ibufs (put_sync t id g')
                 = DslZlib.ib_update (DslZlib.zt_ibufs t) id (DslZlib.ib_sync (DslZlib.ib_lookup (DslZlib.zt_ibufs t) id) g'))
    by reflexivity.
  assert (ET2R : DslZlib.zt_ihdr (put_sync t id g') = DslZlib.zt_ihdr t) by reflexivity.
  assert (HL2 : DslZlib.hd_lookup (DslZlib.zt_heads (put_sync t id g')) id = g') by (rewrite ET2H; apply hd_lookup_update_same).
  set (b0 := DslZlib.ib_lookup (DslZlib.zt_ibufs t) id) in *.
  set (b' := DslZlib.ib_sync b0 g') in *.
  set (t2 := put_sync t id g') in *.
  (* the old ranges: window, views, then the headers around id *)
  set (W := match sc_win_blk LA with Some b => [(blk_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end).
  set (VF := flat_map (view_ranges HA t) (DslZlib.zt_ibufs t)).
  assert (ETR : trep_ranges t LA HA = (W ++ VF ++ flat_map (head_ranges HA) pre) ++ head_ranges HA (id, g0) ++ flat_map (head_ranges HA) post).
  { unfold trep_ranges, W, VF. rewrite EH, flat_map_app. cbn [flat_map]. rewrite !app_assoc. reflexivity. }
  set (O := (W ++ VF ++ flat_map (head_ranges HA) pre) ++ flat_map (head_ranges HA) post).
  pose proof (head_ranges_kept HA id g0 g' BK0) as KEPT.
  assert (OUT : forall r x, In r (head_ranges HA (id, g')) -> fst r <= x < fst r + snd r ->
                  forall r2, In r2 O -> ~ (fst r2 <= x < fst r2 + snd r2)).
  { intros r x Hr Hx r2 Hr2 Hx2. rewrite ETR in RA. exact (apart_app_mid _ _ _ r r2 x RA (subl_incl _ _ _ KEPT Hr) Hr2 Hx Hx2). }
  assert (INT : forall r, In r O -> In r (trep_ranges t LA HA)).
  { intros r Hr. rewrite ETR. apply in_app_or in Hr. apply in_or_app.
    destruct Hr as [Hr|Hr]; [left; exact Hr| right; apply in_or_app; right; exact Hr]. }
  assert (FRm : forall r x, In r O -> fst r <= x < fst r + snd r -> m' (wa x) = m (wa x)).
  { intros r x Hr Hx. apply AG; [exact (tfp_of_range t LA HA r x (INT r Hr) Hx)|]. intros r' Hr' Hxr'. exact (OUT r' x Hr' Hxr' r Hr Hx). }
  assert (MF : map fst (DslZlib.hd_update (DslZlib.zt_heads t) id g') = map fst (DslZlib.zt_heads t)) by (apply map_fst_update; exact Hid).
  (* the view facts of the new header's own entry *)
  assert (HF : head_rep m LA HA (id, g0)).
  { apply (proj1 (Forall_forall _ _) HR). rewrite EH. apply in_or_app. right. left. reflexivity. }
  assert (VR2 : view_ranges HA t2 (id, b')
                = obuf_range HA (hkey id 1) (cleared (gzh_extra g') (match gzh_extra g' with Some c => Some c | None => DslZlib.ib_extra b0 end))
                  ++ obuf_range HA (hkey id 2) (cleared (gzh_name g') (match gzh_name g' with Some c => Some c | None => DslZlib.ib_name b0 end))
                  ++ obuf_range HA (hkey id 3) (cleared (gzh_comment g') (match gzh_comment g' with Some c => Some c | None => DslZlib.ib_comm b0 end))).
  { unfold view_ranges. rewrite HL2. reflexivity. }
  assert (EHR2 : flat_map (head_ranges HA) (DslZlib.zt_heads t2) = flat_map (head_ranges HA) pre ++ head_ranges HA (id, g') ++ flat_map (head_ranges HA) post).
  { rewrite ET2H, EU, flat_map_app. reflexivity. }
  (* the new range list, against the old one: a permutation (id had a view) or a sublist (it had none); and the new view's
     own representation at the OLD memory *)
  assert (NEW : ranges_apart (trep_ranges t2 LA HA)
                /\ (forall r, In r (trep_ranges t2 LA HA) -> In r (trep_ranges t LA HA))
                /\ (forall r x, In r (view_ranges HA t2 (id, b')) -> fst r <= x < fst r + snd r ->
                      forall r', In r' (head_ranges HA (id, g')) -> ~ (fst r' <= x < fst r' + snd r'))
                /\ view_rep m LA HA t2 (id, b')).
  { destruct (in_dec Z.eq_dec id (map fst (DslZlib.zt_ibufs t))) as [IV|NIV].
    - (* id had a view b0 *)
      destruct (ib_split (DslZlib.zt_ibufs t) id b' IV) as (vpre & b0' & vpost & EV & NIp & ELv & EUv).
      assert (Eb : b0' = b0) by (subst b0; rewrite ELv; reflexivity). subst b0'.
      assert (NIq : ~ In id (map fst vpost)).
      { pose proof NDV as ND2. apply NoDup_ListNoDup in ND2. rewrite EV, map_app in ND2. cbn [map fst] in ND2.
        apply List.NoDup_remove_2 in ND2. intros H. apply ND2. apply in_or_app. right. exact H. }
      assert (INb0 : In (id, b0) (DslZlib.zt_ibufs t)) by (rewrite EV; apply in_or_app; right; left; reflexivity).
      pose proof (IB id b0 INb0) as IBb. cbv zeta in IBb. rewrite EL in IBb. destruct IBb as (V1 & V2 & V3).
      pose proof (proj1 (Forall_forall _ _) VR (id, b0) INb0) as VOLD.
      assert (VR0 : view_ranges HA t (id, b0)
                    = obuf_range HA (hkey id 1) (cleared (gzh_extra g0) (DslZlib.ib_extra b0))
                      ++ obuf_range HA (hkey id 2) (cleared (gzh_name g0) (DslZlib.ib_name b0))
                      ++ obuf_range HA (hkey id 3) (cleared (gzh_comment g0) (DslZlib.ib_comm b0))).
      { unfold view_ranges. rewrite EL. reflexivity. }
      assert (ETR2 : trep_ranges t2 LA HA
                     = W ++ (flat_map (view_ranges HA t) vpre ++ view_ranges HA t2 (id, b') ++ flat_map (view_ranges HA t) vpost)
                         ++ (flat_map (head_ranges HA) pre ++ head_ranges HA (id, g') ++ flat_map (head_ranges HA) post)).
      { unfold trep_ranges. rewrite ET2I, EUv, EHR2, flat_map_app. cbn [flat_map].
        rewrite (flat_views_other HA t t2 id g' vpre ET2H NIp), (flat_views_other HA t t2 id g' vpost ET2H NIq). reflexivity. }
      assert (ETR0 : trep_ranges t LA HA
                     = W ++ (flat_map (view_ranges HA t) vpre ++ view_ranges HA t (id, b0) ++ flat_map (view_ranges HA t) vpost)
                         ++ (flat_map (head_ranges HA) pre ++ head_ranges HA (id, g0) ++ flat_map (head_ranges HA) post)).
      { unfold trep_ranges. rewrite EV, EH, !flat_map_app. reflexivity. }
      assert (PERM : Permutation (trep_ranges t LA HA) (trep_ranges t2 LA HA)).
      { rewrite ETR0, ETR2. apply (Permutation_count_occ rdec). intros x.
        destruct BK0 as (K1 & K2 & K3 & _).
        pose proof (field_count HA (hkey id 1) _ _ _ K1 V1 x) as F1. pose proof (field_count HA (hkey id 2) _ _ _ K2 V2 x) as F2.
        pose proof (field_count HA (hkey id 3) _ _ _ K3 V3 x) as F3.
        rewrite !count_occ_app in F1, F2, F3. rewrite VR2, VR0. unfold head_ranges. rewrite !count_occ_app. lia. }
      split; [exact (apart_perm _ _ PERM RA)|].
      split; [intros r Hr; exact (Permutation_in _ (Permutation_sym PERM) Hr)|].
      split.
      + intros r x Hr Hx r' Hr' Hx'. pose proof (apart_perm _ _ PERM RA) as RA2.
        assert (ESPL : trep_ranges t2 LA HA
                       = (W ++ flat_map (view_ranges HA t) vpre) ++ view_ranges HA t2 (id, b')
                         ++ (flat_map (view_ranges HA t) vpost
                             ++ (flat_map (head_ranges HA) pre ++ head_ranges HA (id, g') ++ flat_map (head_ranges HA) post))).
        { rewrite ETR2. rewrite <- !app_assoc. reflexivity. }
        rewrite ESPL in RA2.
        apply (apart_app_mid _ _ _ r r' x RA2 Hr); [| exact Hx| exact Hx'].
        apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. exact Hr'.
      + (* view_rep m LA HA t2 (id, b') *)
        unfold view_rep. rewrite HL2. destruct HF as (_ & _ & OE & ON & OC). destruct VOLD as (WE & WN & WC). rewrite EL in WE, WN, WC.
        destruct BK0 as (K1 & K2 & K3 & _).
        split; [| split]; cbn [b' DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm]; eapply vfield_src; eassumption.
    - (* id had no view: b0 = ib_empty *)
      assert (Eb : b0 = DslZlib.ib_empty) by (subst b0; apply ib_lookup_notin; exact NIV).
      assert (VR2n : view_ranges HA t2 (id, b') = []).
      { rewrite VR2, Eb. cbn [DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm DslZlib.ib_empty]. rewrite !vfield_fresh_range. reflexivity. }
      assert (ETR2 : trep_ranges t2 LA HA
                     = W ++ VF ++ (flat_map (head_ranges HA) pre ++ head_ranges HA (id, g') ++ flat_map (head_ranges HA) post)).
      { unfold trep_ranges, VF. rewrite ET2I, (ib_update_fresh _ _ _ NIV), EHR2, flat_map_app. cbn [flat_map].
        fold b0 b'. rewrite VR2n, (flat_views_other HA t t2 id g' _ ET2H NIV). cbn [app]. rewrite app_nil_r. reflexivity. }
      assert (SUB : subl (trep_ranges t2 LA HA) (trep_ranges t LA HA)).
      { rewrite ETR2. unfold trep_ranges. fold VF. rewrite EH, flat_map_app. cbn [flat_map].
        apply subl_app; [apply subl_refl|]. apply subl_app; [apply subl_refl|].
        apply subl_app; [apply subl_refl|]. apply subl_app; [exact KEPT| apply subl_refl]. }
      split; [exact (apart_subl _ _ SUB RA)|].
      split; [intros r Hr; exact (subl_incl _ _ _ SUB Hr)|].
      split; [intros r x Hr; rewrite VR2n in Hr; destruct Hr|].
      unfold view_rep. rewrite HL2. subst b'. rewrite Eb. cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm DslZlib.ib_empty].
      split; [| split]; apply vfield_fresh_cells. }
  destruct NEW as (RA2 & INC & OUT2 & VNEWm).
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  - (* ihdr *)
    destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL|]].
    + eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx.
      cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      assert (HI : LibRepP.ihdr_range x) by (unfold LibRepP.ihdr_range; lia).
      apply AG; [left; exact HI|]. intros r Hr Hxr. exact (AP x (head_range_arena m' LA HA (id, g') r x HN Hr Hxr) HI).
    + unfold hview in *. rewrite ET2R, ET2I, ET2H.
      destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. cbv zeta in REL |- *.
      destruct REL as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      rewrite MF. split; [exact I1|]. split; [exact I2|].
      destruct (Z.eq_dec (DslZlib.zt_ihdr t) id) as [E|NE].
      * pose proof (IHV E) as IV. pose proof (ib_lookup_in _ _ IV) as INb0. fold b0 in INb0.
        pose proof (IB id b0 INb0) as IBb. cbv zeta in IBb. rewrite EL in IBb. destruct IBb as (V1 & V2 & V3).
        rewrite E in *. rewrite hd_lookup_update_same, ib_lookup_update_same. rewrite EL in I3, I4, I5, I6, I7, I8. fold b0 in I3, I4, I5, I8.
        subst b'. cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm] in I3, I4, I5, I8 |- *.
        destruct BK0 as (K1 & K2 & K3 & M1 & M2 & M3). destruct I8 as (I8 & L1 & L2 & L3).
        split; [eapply sync_ptr_kept; eassumption|]. split; [eapply sync_ptr_kept; eassumption|]. split; [eapply sync_ptr_kept; eassumption|].
        split; [rewrite M1; exact I6|]. split; [rewrite M2; exact I7|]. split; [rewrite M3; exact I8|].
        split; [exact (sync_len_kept _ _ _ _ K1 V1 L1)|]. split; [exact (sync_len_kept _ _ _ _ K2 V2 L2)| exact (sync_len_kept _ _ _ _ K3 V3 L3)].
      * rewrite hd_lookup_update_other, ib_lookup_update_other by exact NE. tauto.
  - (* window *)
    apply (win_rep_proj m' t); [reflexivity|].
    destruct (proj2 WR) as (b & Eb & _). apply (win_rep_frame m m' t LA b WR Eb). intros x Hx.
    apply (FRm (blk_addr b + 16, Z.of_N DslZlib.SC_WIN)); [| cbn [fst snd]; lia].
    apply in_or_app; left. apply in_or_app; left. unfold W. rewrite Eb. left. reflexivity.
  - (* the headers *)
    rewrite ET2H, EU. rewrite EH in HR.
    apply Forall_app in HR. destruct HR as [HRp HRq]. apply Forall_cons_iff in HRq. destruct HRq as [_ HRq'].
    apply Forall_app. split; [| constructor; [exact HN|]].
    + apply Forall_forall. intros e He. apply (head_rep_frame m m' LA HA e (proj1 (Forall_forall _ _) HRp e He)).
      intros r x Hr Hx. apply (FRm r x); [| exact Hx]. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists e. auto.
    + apply Forall_forall. intros e He. apply (head_rep_frame m m' LA HA e (proj1 (Forall_forall _ _) HRq' e He)).
      intros r x Hr Hx. apply (FRm r x); [| exact Hx]. apply in_or_app. right. apply in_flat_map. exists e. auto.
  - rewrite ET2H, MF. exact ND.
  - rewrite ET2H, MF. exact HK.
  - exact RA2.
  - (* the driver view stays the header's own buffer where the header has one *)
    intros i b Hin. cbv zeta. rewrite ET2I in Hin. rewrite ET2H. fold b0 b' in Hin.
    destruct (ib_update_in_nd _ _ _ _ _ NDV Hin) as [(-> & ->)|(NE & Hin0)].
    + rewrite hd_lookup_update_same. subst b'. cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm].
      split; [intros l E; rewrite E; reflexivity|]. split; intros l E; rewrite E; reflexivity.
    + rewrite hd_lookup_update_other by exact NE. exact (IB i b Hin0).
  - (* the views *)
    rewrite ET2I. fold b0 b'. apply Forall_forall. intros [i b] Hin.
    destruct (ib_update_in_nd _ _ _ _ _ NDV Hin) as [(-> & ->)|(NE & Hin0)].
    + apply (view_rep_frame m m' LA HA t2 (id, b') VNEWm). intros r x Hr Hx.
      assert (IN2 : In (id, b') (DslZlib.zt_ibufs t2)) by (rewrite ET2I; apply ib_update_has).
      apply AG; [exact (tfp_of_range t LA HA r x (INC r (view_range_in t2 LA HA (id, b') r IN2 Hr)) Hx)|].
      intros r' Hr' Hx'. exact (OUT2 r x Hr Hx r' Hr' Hx').
    + apply (proj2 (view_put_other HA t t2 id g' i b ET2H NE)).
      apply (view_rep_frame m m' LA HA t (i, b) (proj1 (Forall_forall _ _) VR (i, b) Hin0)). intros r x Hr Hx.
      apply (FRm r x); [| exact Hx]. apply in_or_app; left. apply in_or_app; right. apply in_or_app; left.
      unfold VF. apply in_flat_map. exists (i, b). auto.
  - rewrite ET2I. apply nodup_ib_update. exact NDV.
Qed.
