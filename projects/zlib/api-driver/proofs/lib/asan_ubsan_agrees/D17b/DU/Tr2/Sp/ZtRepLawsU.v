(*                               (                    ;     's               option (a),     ,           ):
   D17b/DU/Tr2/Sp/ZtRepLawsU.v = the 11-15 D17b/DU/ZtRepLawsU.v (       r2a md5                                 , 0 replay
   lines) over the r2 vocabulary: ONLY its imports retargeted (D17b/DslSpec LibRepU, ArmStmtU -> D17b/DU/Tr2 LibRepP, ArmStmtP;
   D17b/DU ZtRepU ->       's D17b/DU/Tr2/Sp/ZtRepU 166639ee), with the qualified names those moves force (LibRepU. ->
   LibRepP., ArmStmtU. -> ArmStmtP., D17b.DU.ZtRepU. -> D17b.DU.Tr2.Sp.ZtRepU.); statements, proofs and names unchanged.
   Tool                          Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU. *)
(* unit-d (Part D, M4,           ): the six laws LibRepU asks of the tables representation (DU/ZtRepU.v: [trep], [tfp]),
   stated exactly as LibRepU's section hypotheses trep_frame / trep_fp / trep_arena / trep_cells / trep_begin / trep_t. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZtRepU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** *** small facts *)
Lemma zof_ntonat n : Z.of_nat (N.to_nat n) = Z.of_N n.
Proof. lia. Qed.

Lemma nth_error_firstn_in {A} : forall (l : list A) n k x, nth_error l k = Some x -> (k < n)%nat -> In x (firstn n l).
Proof.
  induction l as [|y l IH]; intros n k x E L; [destruct k; discriminate E|].
  destruct n as [|n]; [lia|]. destruct k as [|k]; cbn in E |- *; [left; congruence| right; apply (IH n k x E); lia].
Qed.

Lemma sc_win_lib_arena : forall LA b, sc_win_blk LA = Some b -> (4 <= length LA)%nat -> In b (ArmStmtP.lib_arena LA).
Proof. intros LA b E L. unfold sc_win_blk, ArmStmtP.lib_arena in *. apply (nth_error_firstn_in LA _ _ b E). lia. Qed.

(** the same bytes in another cell split *)
Lemma rw_cells_resplit : forall segs m A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  cells_size cs' = cells_size cs -> rw_cells segs m A cs'.
Proof. intros segs m A cs cs' [[WF BY] WR] WF' EB ES. split; [split; [exact WF'| rewrite EB; exact BY]| rewrite ES; exact WR]. Qed.

Lemma win_bytes_length t : length (win_bytes t) = N.to_nat DslZlib.SC_WIN.
Proof. unfold win_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Lemma zbytes_size l : cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes l] = length l.
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes. cbn [cells_size csize]. lia. Qed.

(** a range of [trep_ranges] lies in [tfp] *)
Lemma tfp_of_range : forall t LA HA r x, In r (trep_ranges t LA HA) -> fst r <= x < fst r + snd r -> tfp t LA HA x.
Proof. intros t LA HA r x Hr Hx. right. exists r. auto. Qed.
Lemma head_range_in : forall t LA HA e r, In e (DslZlib.zt_heads t) -> In r (head_ranges HA e) -> In r (trep_ranges t LA HA).
Proof.
  intros t LA HA e r He Hr. unfold trep_ranges. apply in_or_app. right. apply in_or_app. right.
  apply in_flat_map. exists e. auto.
Qed.
Lemma view_range_in : forall t LA HA e r, In e (DslZlib.zt_ibufs t) -> In r (view_ranges HA t e) -> In r (trep_ranges t LA HA).
Proof.
  intros t LA HA e r He Hr. unfold trep_ranges. apply in_or_app. right. apply in_or_app. left.
  apply in_flat_map. exists e. auto.
Qed.

(** leaves of a conjunction: an assumption, or [tac] *)
Ltac cleaves tac := first [ assumption | lazymatch goal with |- _ /\ _ => split; [cleaves tac| cleaves tac] end | tac ].
Ltac cagree AG := eapply LibRepP.rw_cells_agree; [eassumption| intros ?x ?Hx; apply AG;
  cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia].
Ltac hsplit H := repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.

(** *** one header: the frame and the arena step *)
Lemma obuf_cells_frame : forall m m' LA HA key o, obuf_cells m LA HA key o ->
  (forall r x, In r (obuf_range HA key o) -> fst r <= x < fst r + snd r -> m' (wa x) = m (wa x)) -> obuf_cells m' LA HA key o.
Proof.
  intros m m' LA HA key [l|] H AG; [| exact I].
  destruct H as (p & Hp & IA & RW & B). exists p. split; [exact Hp|]. split; [exact IA|]. split; [| exact B].
  eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx. rewrite zbytes_size in Hx.
  apply (AG (p, Z.of_nat (length l))); [unfold obuf_range; rewrite Hp; left; reflexivity| cbn [fst snd]; lia].
Qed.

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

Lemma obuf_cells_cons : forall m LA HA key o blk, (3 <= length LA)%nat -> obuf_cells m LA HA key o -> obuf_cells m (blk :: LA) HA key o.
Proof.
  intros m LA HA key [l|] blk HL H; [| exact I].
  destruct H as (p & Hp & IA & RW). exists p. split; [exact Hp|]. split; [apply LibRepP.in_lib_arena_cons; assumption| exact RW].
Qed.

Lemma head_rep_cons : forall m LA HA e blk, (3 <= length LA)%nat -> head_rep m LA HA e -> head_rep m (blk :: LA) HA e.
Proof.
  intros m LA HA [id g] blk HL (Hid & (s & Hs & IA & GC) & OE & ON & OC).
  split; [exact Hid|]. split; [exists s; split; [exact Hs| split; [apply LibRepP.in_lib_arena_cons; assumption| exact GC]]|].
  split; [apply obuf_cells_cons; assumption|]. split; apply obuf_cells_cons; assumption.
Qed.

(** a header range lies in a non-scratch arena block *)
Lemma obuf_range_arena : forall m LA HA key o r x, obuf_cells m LA HA key o -> In r (obuf_range HA key o) ->
  fst r <= x < fst r + snd r -> Malloc_iface.in_block (ArmStmtP.lib_arena LA) x.
Proof.
  intros m LA HA key [l|] r x H Hr Hx; [| destruct Hr].
  destruct H as (p & Hp & IA & RW). unfold obuf_range in Hr. rewrite Hp in Hr. destruct Hr as [<-|[]].
  eapply LibRepP.in_lib_arena_bytes; [exact IA| cbn [fst snd] in Hx; exact Hx].
Qed.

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

(** *** one driver view (r3): the same three steps *)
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
Lemma view_rep_cons : forall m LA HA t e blk, (3 <= length LA)%nat -> view_rep m LA HA t e -> view_rep m (blk :: LA) HA t e.
Proof.
  intros m LA HA t [id b] blk HL (OE & ON & OC).
  split; [apply obuf_cells_cons; assumption|]. split; apply obuf_cells_cons; assumption.
Qed.
Lemma view_range_arena : forall m LA HA t e r x, view_rep m LA HA t e -> In r (view_ranges HA t e) ->
  fst r <= x < fst r + snd r -> Malloc_iface.in_block (ArmStmtP.lib_arena LA) x.
Proof.
  intros m LA HA t [id b] r x (OE & ON & OC) Hr Hx. unfold view_ranges in Hr.
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena m LA HA _ _ r x OE Hr Hx)|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [exact (obuf_range_arena m LA HA _ _ r x ON Hr Hx)|].
  exact (obuf_range_arena m LA HA _ _ r x OC Hr Hx).
Qed.

(** *** the six laws *)
Theorem trep_frame_ok : forall m m' t LA HA, trep m t LA HA ->
    (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
Proof.
  intros m m' t LA HA (IH & WR & HR & ND & HK & RA & IB & VR & NDV) AG.
  split; [| split; [| split; [| split; [exact ND| split; [exact HK| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]]].
  - destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
    exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL| exact REL]].
    eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx. apply AG. left. unfold LibRepP.ihdr_range.
    cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia.
  - destruct WR as (L4 & b & Eb & Sz & RW). split; [exact L4|]. exists b. split; [exact Eb|]. split; [exact Sz|].
    eapply LibRepP.rw_cells_agree; [exact RW|]. intros x Hx. rewrite zbytes_size, win_bytes_length, zof_ntonat in Hx.
    apply AG. apply (tfp_of_range t LA HA (blk_addr b + 16, Z.of_N DslZlib.SC_WIN));
      [unfold trep_ranges; rewrite Eb; left; reflexivity| cbn [fst snd]; lia].
  - apply Forall_forall. intros e He. apply (head_rep_frame m m' LA HA e); [exact (proj1 (Forall_forall _ _) HR e He)|].
    intros r x Hr Hx. apply AG. apply (tfp_of_range t LA HA r x); [eapply head_range_in; eassumption| exact Hx].
  - apply Forall_forall. intros e He. apply (view_rep_frame m m' LA HA t e); [exact (proj1 (Forall_forall _ _) VR e He)|].
    intros r x Hr Hx. apply AG. apply (tfp_of_range t LA HA r x); [eapply view_range_in; eassumption| exact Hx].
Qed.

Theorem trep_fp_ok : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a ->
    LibRepP.ihdr_range a \/ Malloc_iface.in_block (ArmStmtP.lib_arena LA) a.
Proof.
  intros m t LA HA a (IH & WR & HR & ND & HK & RA & IB & VR & NDV) [Hi|(r & Hr & Ra)]; [left; exact Hi| right].
  unfold trep_ranges in Hr. apply in_app_or in Hr. destruct Hr as [Hw|Hh].
  - destruct WR as (L4 & b & Eb & Sz & RW). rewrite Eb in Hw. destruct Hw as [<-|[]].
    exists b. split; [apply sc_win_lib_arena; assumption| cbn [fst snd] in Ra; lia].
  - apply in_app_or in Hh. destruct Hh as [Hv|Hh].
    + apply in_flat_map in Hv. destruct Hv as (e & He & Hr).
      eapply view_range_arena; [exact (proj1 (Forall_forall _ _) VR e He)| exact Hr| exact Ra].
    + apply in_flat_map in Hh. destruct Hh as (e & He & Hr).
      eapply head_range_arena; [exact (proj1 (Forall_forall _ _) HR e He)| exact Hr| exact Ra].
Qed.

Theorem trep_cells_ok : forall m t LA HA, trep m t LA HA ->
    exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
Proof.
  intros m t LA HA (IH & _). destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
  eexists. split; [| exact RW]. reflexivity.
Qed.

Theorem trep_t_ok : forall m t t' LA HA, trep m t LA HA -> DslZlib.zt_win t' = DslZlib.zt_win t ->
    DslZlib.zt_ihdr t' = DslZlib.zt_ihdr t -> DslZlib.zt_heads t' = DslZlib.zt_heads t ->
    DslZlib.zt_ibufs t' = DslZlib.zt_ibufs t -> trep m t' LA HA.
Proof.
  intros m t t' LA HA (IH & WR & HR & ND & HK & RA & IB & VR & NDV) Ew Ei Eh Eb.
  assert (EWB : win_bytes t' = win_bytes t) by (unfold win_bytes; rewrite Ew; reflexivity).
  assert (ER : trep_ranges t' LA HA = trep_ranges t LA HA) by (unfold trep_ranges, view_ranges; rewrite Eh, Eb; reflexivity).
  split; [| split; [| split; [rewrite Eh; exact HR| split; [rewrite Eh; exact ND| split; [rewrite Eh; exact HK|
    split; [rewrite ER; exact RA| split; [rewrite Eb, Eh; exact IB| split; [| rewrite Eb; exact NDV]]]]]]]].
  - unfold ihdr_rep, hview. rewrite Ei, Eh, Eb. exact IH.
  - unfold win_rep. rewrite EWB. exact WR.
  - unfold view_rep. rewrite Eb, Eh. exact VR.
Qed.

Theorem trep_arena_ok : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
    trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
Proof.
  intros m t LA HA blk (IH & WR & HR & ND & HK & RA & IB & VR & NDV) HL.
  assert (L4 : (4 <= length LA)%nat) by exact (proj1 WR).
  assert (EW : sc_win_blk (blk :: LA) = sc_win_blk LA).
  { unfold sc_win_blk. cbn [length]. replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. reflexivity. }
  assert (ER : trep_ranges t (blk :: LA) HA = trep_ranges t LA HA) by (unfold trep_ranges; rewrite EW; reflexivity).
  split; [| intros a Ha; unfold tfp in *; rewrite ER in Ha; exact Ha].
  unfold trep. rewrite ER. split; [exact IH|].
  split; [| split; [| split; [exact ND| split; [exact HK| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]].
  - destruct WR as (_ & b & Eb & Sz & RW). split; [cbn [length]; lia|]. exists b. rewrite EW. auto.
  - eapply Forall_impl; [| exact HR]. intros e He. apply head_rep_cons; assumption.
  - eapply Forall_impl; [| exact VR]. intros e He. apply view_rep_cons; assumption.
Qed.

Theorem trep_begin_ok : forall m t (p1 p2 p3 p4 : ProgDeps.bptr) (A1 A2 A3 A4 : Z),
    DslZlib.zt_ihdr t = 0 -> DslZlib.zt_heads t = [] -> DslZlib.zt_ibufs t = [] ->
    DslZlib.zt_win t = arr_make (Z.of_N DslZlib.SC_WIN) 0 ->
    rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
Proof.
  intros m t p1 p2 p3 p4 A1 A2 A3 A4 Ei Eh Eb Ew IH WIN.
  split; [| split; [| split; [rewrite Eh; constructor| split; [rewrite Eh; constructor|
    split; [intros k a _ E; discriminate E| split]]]]].
  - exists 0, 0, 0, 0, 0, 0, 0, (repeat (Z_to_bv 8 0) 4). split; [| split; [reflexivity| rewrite Ei; reflexivity]].
    eapply rw_cells_resplit; [exact IH| cbn; tauto| vm_compute; reflexivity| reflexivity].
  - split; [cbn [length]; lia|]. exists (p4, A4, 32784). split; [reflexivity|]. split; [reflexivity|].
    assert (WB : win_bytes t = repeat 0 (Z.to_nat 32768)).
    { unfold win_bytes. rewrite Ew.
      rewrite (map_ext _ (fun _ => 0) (fun i => arr_get_make (Z.of_N DslZlib.SC_WIN) 0 (Z.of_nat i))).
      rewrite map_const, length_seq. reflexivity. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes. rewrite WB, repeat_length, map_repeat. exact WIN.
  - unfold trep_ranges. rewrite Eh, Eb. cbn [flat_map app].
    intros i j a b NE Hi Hj. destruct i as [|i], j as [|j]; [lia| | |]; cbn in Hi, Hj;
      first [destruct j; discriminate Hj| destruct i; discriminate Hi].
  - split; [rewrite Eb; intros id b []|]. split; rewrite Eb; constructor.
Qed.
