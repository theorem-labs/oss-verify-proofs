(*                      (                       ): the AU RELABEL of the GREEN ASan r2 text                          (placed in
        ) to D17b/DUAU/Tr2/ZtLawsPfA.v by            's                     (                RELABEL RULE): 10 path rewrites, 2
   AddrA. qualifiers (the Require and AddrAU.d_ihdr: dsl.c's ihdr static, the same object on both pins); no statement or proof
   line changed. REVIEW lines: three REVIEW-VOCAB (ArmStmtA): the text names AU-vocabulary terms only and builds over the AU
   ArmStmtA r5 (round ip-7 rc 0 over       alone after l0bn, 3.18 s u); every lemma's Print Assumptions is the kernel
   primitives or closed (check Chk_ZtLawsPfA_ipushHA).               row ZtLawsPfA (NEED, owner "-"). The               header
   below is the ASan text's. *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/ZtLawsPfA.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtLawsPfA. *)
(* mmap-port (ASan arms 8 / 18's header tables, r0           ;           item 1): THE PROOFS of ZtLawsA r3's four
   header-table laws for the concrete trepA / tfpA (DUA/ZtRepA): TREP_IBUF_PUT_A, TREP_SET_IHDR_A, TREP_HEAD_PUT_A and
   TREP_NEW_HEAD_A. The port of unit-d's DU/ZtLawsPfU onto pc-inflate's DUA/ZtRepLawsA (the client-wise frame: agreement
   below 2^64, taken from each law's keepsA premise). One change of substance from U: ZtRepA's trepA has, in place of
   ZtRepU's "positive HA keys are header ids", "view ids are positive" (route 1). So in NEW_HEAD a view's buffer key is
   apart from the new id because hkeyA of a positive id is negative, not by that conjunct. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA ZtRepLawsA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Notation in_ablk3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3.
#[local] Notation lib_arenaA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA.
#[local] Notation ab3_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr.

(* ===================================================================== *)
(** ** lists                                                             *)
(* ===================================================================== *)
Lemma apart_idxA : forall rs i j r1 r2 x, ranges_apartA rs -> nth_error rs i = Some r1 -> nth_error rs j = Some r2 -> i <> j ->
  fst r1 <= x < fst r1 + snd r1 -> fst r2 <= x < fst r2 + snd r2 -> False.
Proof. intros rs i j r1 r2 x RA E1 E2 NE H1 H2. destruct (RA i j r1 r2 NE E1 E2); lia. Qed.

Lemma apart_app_midA : forall A B C r1 r2 x, ranges_apartA (A ++ B ++ C) -> In r1 B -> In r2 (A ++ C) ->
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
    apply (apart_idxA _ (length A + k1) k2 r1 r2 x RA I1); [rewrite nth_error_app1 by lia; exact K2| lia| exact X1| exact X2].
  - destruct (In_nth_error _ _ H2) as [k2 K2].
    assert (LB : (k1 < length B)%nat) by (apply nth_error_Some; congruence).
    apply (apart_idxA _ (length A + k1) (length A + length B + k2) r1 r2 x RA I1); [| lia| exact X1| exact X2].
    rewrite nth_error_app2 by lia. rewrite nth_error_app2 by lia.
    replace (length A + length B + k2 - length A - length B)%nat with k2 by lia. exact K2.
Qed.

(** the first entry of an id, and what hd_update / hd_lookup do there *)
Lemma hd_splitA : forall (l : list (Z * gz_header)) id g', In id (map fst l) ->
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

Lemma hd_lookup_update_otherA : forall (l : list (Z * gz_header)) id g' i, i <> id ->
  DslZlib.hd_lookup (DslZlib.hd_update l id g') i = DslZlib.hd_lookup l i.
Proof.
  induction l as [|[k h] l IH]; intros id g' i NE; cbn.
  - destruct (Z.eqb_spec id i); [congruence| reflexivity].
  - destruct (Z.eqb_spec k id) as [<-|NK]; cbn.
    + destruct (Z.eqb_spec k i); [congruence| reflexivity].
    + destruct (Z.eqb k i); [reflexivity| apply IH; exact NE].
Qed.

Lemma hd_lookup_update_sameA : forall (l : list (Z * gz_header)) id g', DslZlib.hd_lookup (DslZlib.hd_update l id g') id = g'.
Proof.
  induction l as [|[k h] l IH]; intros id g'; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id) as [<-|NK]; cbn; [rewrite Z.eqb_refl; reflexivity|].
  destruct (Z.eqb_spec k id); [congruence| apply IH].
Qed.

Lemma hd_update_freshA : forall (l : list (Z * gz_header)) id g, ~ In id (map fst l) -> DslZlib.hd_update l id g = l ++ [(id, g)].
Proof.
  induction l as [|[k h] l IH]; intros id g NI; cbn; [reflexivity|].
  cbn in NI. destruct (Z.eqb_spec k id) as [<-|NK]; [exfalso; apply NI; left; reflexivity|].
  rewrite IH; [reflexivity| intros H; apply NI; right; exact H].
Qed.

Lemma ib_update_inA : forall (l : list (Z * DslZlib.ibufs)) id b i b', In (i, b') (DslZlib.ib_update l id b) ->
  (i = id /\ b' = b) \/ In (i, b') l.
Proof.
  induction l as [|[k x] l IH]; intros id b i b' H; cbn in H.
  - destruct H as [E|[]]. injection E as -> ->. left. auto.
  - destruct (Z.eqb_spec k id) as [<-|NK].
    + destruct H as [E|H]; [injection E as -> ->; left; auto| right; right; exact H].
    + destruct H as [E|H]; [right; left; exact E|]. destruct (IH id b i b' H) as [P|P]; [left; exact P| right; right; exact P].
Qed.

Lemma hkeyA_inj : forall i j k k', 1 <= k <= 3 -> 1 <= k' <= 3 -> hkeyA i k = hkeyA j k' -> i = j.
Proof. intros. unfold hkeyA in *. lia. Qed.

(** *** a header under another header map that agrees on its four keys *)
Definition ha_agreeA (HA HA' : Z -> option Z) (id : Z) : Prop :=
  HA' id = HA id /\ HA' (hkeyA id 1) = HA (hkeyA id 1) /\ HA' (hkeyA id 2) = HA (hkeyA id 2)
  /\ HA' (hkeyA id 3) = HA (hkeyA id 3).

Lemma obuf_ptrA_ha : forall HA HA' key o p, HA' key = HA key -> obuf_ptrA HA key o p -> obuf_ptrA HA' key o p.
Proof. intros HA HA' key [l|] p E H; cbn in *; [rewrite E; exact H| exact H]. Qed.
(** an old header's four keys are none of the new id's four *)
Lemma old_key_agreeA : forall (HA HA' : Z -> option Z) id i, 0 < id -> 0 < i -> i <> id ->
  (forall k, k <> id -> k <> hkeyA id 1 -> k <> hkeyA id 2 -> k <> hkeyA id 3 -> HA' k = HA k) -> ha_agreeA HA HA' i.
Proof.
  intros HA HA' id i Pid Pi NE HAg. unfold ha_agreeA, hkeyA in *.
  split; [apply HAg; lia|]. split; [apply HAg; lia|]. split; [apply HAg; lia| apply HAg; lia].
Qed.

Section Rep.
  (* no run constants: ZtRepA reads psegs only *)

  Lemma obuf_cellsA_ha_some : forall m LA HA HA' key o, obuf_cellsA m LA HA key o ->
    (forall p, HA key = Some p -> HA' key = HA key) -> obuf_cellsA m LA HA' key o.
  Proof.
    intros m LA HA HA' key [l|] H E; [| exact I].
    destruct H as (p & Hp & REST). exists p. rewrite (E p Hp). split; [exact Hp| exact REST].
  Qed.
  Lemma obuf_cellsA_ha : forall m LA HA HA' key o, HA' key = HA key -> obuf_cellsA m LA HA key o -> obuf_cellsA m LA HA' key o.
  Proof. intros m LA HA HA' key o E H. eapply obuf_cellsA_ha_some; [exact H|]. intros p _. exact E. Qed.

  Lemma head_repA_ha : forall m LA HA HA' id g, ha_agreeA HA HA' id -> head_repA m LA HA (id, g) -> head_repA m LA HA' (id, g).
  Proof.
    intros m LA HA HA' id g (E0 & E1 & E2 & E3) (Hid & (s & Hs & IA & GC) & OE & ON & OC).
    split; [exact Hid|]. split; [| split; [eapply obuf_cellsA_ha; eassumption| split; eapply obuf_cellsA_ha; eassumption]].
    exists s. split; [rewrite E0; exact Hs|]. split; [exact IA|].
    destruct GC as (S0 & S8 & SB & ex & nm & cm & P1 & P2 & P3 & REST).
    split; [exact S0|]. split; [exact S8|]. split; [exact SB|]. exists ex, nm, cm.
    split; [eapply obuf_ptrA_ha; eassumption|]. split; [eapply obuf_ptrA_ha; eassumption|].
    split; [eapply obuf_ptrA_ha; eassumption| exact REST].
  Qed.

  (** the arena grows at the head *)
  Lemma in_lib_arenaA_appZ : forall pre LA p n, (3 <= length LA)%nat -> LibRepA.in_lib_arenaA LA p n ->
    LibRepA.in_lib_arenaA (pre ++ LA) p n.
  Proof.
    induction pre as [|b pre IH]; intros LA p n HL H; [exact H|].
    cbn [app]. apply LibRepAP.in_lib_arenaA_cons; [rewrite length_app; lia| apply IH; assumption].
  Qed.
  Lemma obuf_cellsA_app : forall m pre LA HA key o, (3 <= length LA)%nat -> obuf_cellsA m LA HA key o ->
    obuf_cellsA m (pre ++ LA) HA key o.
  Proof.
    intros m pre LA HA key [l|] HL H; [| exact I].
    destruct H as (p & Hp & IA & RW). exists p. split; [exact Hp| split; [apply in_lib_arenaA_appZ; assumption| exact RW]].
  Qed.
  Lemma head_repA_app : forall m pre LA HA e, (3 <= length LA)%nat -> head_repA m LA HA e -> head_repA m (pre ++ LA) HA e.
  Proof.
    intros m pre LA HA [id g] HL (Hid & (s & Hs & IA & GC) & OE & ON & OC).
    split; [exact Hid|]. split; [exists s; split; [exact Hs| split; [apply in_lib_arenaA_appZ; assumption| exact GC]]|].
    split; [apply obuf_cellsA_app; assumption|]. split; apply obuf_cellsA_app; assumption.
  Qed.
  Lemma sc_win_blkA_appZ : forall (pre LA : list ablk3), (4 <= length LA)%nat -> sc_win_blkA (pre ++ LA) = sc_win_blkA LA.
  Proof. intros pre LA HL. unfold sc_win_blkA. rewrite length_app, nth_error_app2 by lia. f_equal. lia. Qed.

  (** the window: its range lies in the library arena; its bytes depend on zt_win only (never by conversion: see
      DU/ZtLawsPfU's note on the 32768-element seq) *)
  Lemma win_rangeA_arena : forall m t LA b x, win_repA m t LA -> sc_win_blkA LA = Some b ->
    ab3_addr b + 16 <= x < ab3_addr b + 16 + Z.of_N DslZlib.SC_WIN -> in_ablk3 (lib_arenaA LA) x.
  Proof.
    intros m t LA b x (L4 & b' & Eb & Sz & _) E Hx. rewrite E in Eb. injection Eb as <-.
    exists b. split; [apply sc_win_lib_arenaA; assumption| lia].
  Qed.
  Lemma win_bytesA_proj : forall t t', DslZlib.zt_win t' = DslZlib.zt_win t -> win_bytesA t' = win_bytesA t.
  Proof. intros t t' E. unfold win_bytesA. rewrite E. reflexivity. Qed.
  Lemma win_repA_proj : forall m t t' LA, DslZlib.zt_win t' = DslZlib.zt_win t -> win_repA m t LA -> win_repA m t' LA.
  Proof. intros m t t' LA E W. unfold win_repA in *. rewrite (win_bytesA_proj t t' E). exact W. Qed.
  Lemma win_repA_frame : forall m m' t LA b, win_repA m t LA -> sc_win_blkA LA = Some b ->
    (forall x, 0 <= x < 2^64 -> ab3_addr b + 16 <= x < ab3_addr b + 16 + Z.of_N DslZlib.SC_WIN -> m' (Mem.wa x) = m (Mem.wa x)) ->
    win_repA m' t LA.
  Proof.
    intros m m' t LA b (L4 & b' & Eb & Sz & RW) E AG. rewrite E in Eb. injection Eb as <-.
    split; [exact L4|]. exists b. split; [exact E|]. split; [exact Sz|].
    eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx. rewrite zbytesA_size, win_bytesA_length, zof_ntonatA in Hx.
    apply AG; [exact Hx0| lia].
  Qed.
  Lemma win_repA_app : forall m t pre LA, win_repA m t LA -> win_repA m t (pre ++ LA).
  Proof.
    intros m t pre LA (L4 & b & Eb & Sz & RW). split; [rewrite length_app; lia|]. exists b.
    rewrite sc_win_blkA_appZ by exact L4. auto.
  Qed.

  (** ihdr's 48 cells keep their bytes when ihdr is kept *)
  Lemma ihdr_cellsA_keep : forall (m m' : mem) h e n c emax nmax cmax pad,
    rw_cells psegs m AddrAU.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad] ->
    (forall x, 0 <= x < 2^64 -> LibRepA.ihdr_rangeA x -> m' (Mem.wa x) = m (Mem.wa x)) ->
    rw_cells psegs m' AddrAU.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad].
  Proof.
    intros m m' h e n c emax nmax cmax pad RW AG. eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros x Hx0 Hx.
    cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
    apply AG; [exact Hx0| unfold LibRepA.ihdr_rangeA; lia].
  Qed.

  Lemma heads_posA : forall m LA HA heads i, Forall (head_repA m LA HA) heads -> In i (map fst heads) -> 0 < i.
  Proof.
    intros m LA HA heads i HR Hi. apply in_map_iff in Hi. destruct Hi as ([i' g] & E & He). cbn in E. subst i'.
    exact (proj1 (proj1 (Forall_forall _ _) HR (i, g) He)).
  Qed.
End Rep.

(** same buffers (pointers via HA, lengths) give the same ranges *)
Lemma obuf_rangeA_same : forall HA key o o', (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) -> obuf_rangeA HA key o' = obuf_rangeA HA key o.
Proof.
  intros HA key [l|] o' H1 H2.
  - destruct (H1 l eq_refl) as (l' & -> & EL). unfold obuf_rangeA. rewrite EL. reflexivity.
  - rewrite (H2 eq_refl). reflexivity.
Qed.
Lemma head_rangesA_same : forall HA id g g', ZtLawsA.same_bufsA g g' -> head_rangesA HA (id, g') = head_rangesA HA (id, g).
Proof.
  intros HA id g g' (X1 & X2 & N1 & N2 & C1 & C2 & _). unfold head_rangesA.
  rewrite (obuf_rangeA_same HA _ (gzh_extra g) (gzh_extra g') X1 X2), (obuf_rangeA_same HA _ (gzh_name g) (gzh_name g') N1 N2),
    (obuf_rangeA_same HA _ (gzh_comment g) (gzh_comment g') C1 C2). reflexivity.
Qed.

(** *** more list facts *)
Lemma map_fst_updateA : forall (l : list (Z * gz_header)) id g', In id (map fst l) ->
  map fst (DslZlib.hd_update l id g') = map fst l.
Proof.
  intros l id g' Hin. destruct (hd_splitA l id g' Hin) as (pre & g0 & post & E & _ & _ & U).
  rewrite U, E, !map_app. reflexivity.
Qed.
(** [NoDup] here is stdpp's (as in ZtRepA); the proof goes through Stdlib's *)
Lemma nodup_snocA {A} : forall (l : list A) x, NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros l x ND NI. apply NoDup_ListNoDup. apply NoDup_ListNoDup in ND. revert ND NI.
  induction l as [|y l IH]; intros ND NI; [apply List.NoDup_cons; [intros []| apply List.NoDup_nil]|].
  rewrite <- app_comm_cons. apply List.NoDup_cons_iff in ND. destruct ND as [NY ND']. apply List.NoDup_cons.
  - intros H. apply in_app_or in H. destruct H as [H|[E|[]]]; [exact (NY H)| subst; apply NI; left; reflexivity].
  - apply IH; [exact ND'| intros H; apply NI; right; exact H].
Qed.
Lemma ib_lookup_update_otherA : forall (l : list (Z * DslZlib.ibufs)) id b i, i <> id ->
  DslZlib.ib_lookup (DslZlib.ib_update l id b) i = DslZlib.ib_lookup l i.
Proof.
  induction l as [|[k x] l IH]; intros id b i NE; cbn.
  - destruct (Z.eqb_spec id i); [congruence| reflexivity].
  - destruct (Z.eqb_spec k id) as [<-|NK]; cbn.
    + destruct (Z.eqb_spec k i); [congruence| reflexivity].
    + destruct (Z.eqb k i); [reflexivity| apply IH; exact NE].
Qed.
Lemma map_fst_ib_updateA : forall (l : list (Z * DslZlib.ibufs)) id b,
  map fst (DslZlib.ib_update l id b) = if existsb (Z.eqb id) (map fst l) then map fst l else map fst l ++ [id].
Proof.
  induction l as [|[k x] l IH]; intros id b; cbn; [reflexivity|].
  destruct (Z.eqb_spec k id) as [<-|NK]; cbn; [rewrite Z.eqb_refl; reflexivity|].
  rewrite IH. destruct (Z.eqb_spec id k); [congruence|]. cbn. destruct (existsb (Z.eqb id) (map fst l)); reflexivity.
Qed.
Lemma nodup_ib_updateA : forall (l : list (Z * DslZlib.ibufs)) id b, NoDup (map fst l) -> NoDup (map fst (DslZlib.ib_update l id b)).
Proof.
  intros l id b ND. rewrite map_fst_ib_updateA. destruct (existsb (Z.eqb id) (map fst l)) eqn:E; [exact ND|].
  apply nodup_snocA; [exact ND|]. intros H. assert (X : existsb (Z.eqb id) (map fst l) = true).
  { apply existsb_exists. exists id. split; [exact H| apply Z.eqb_refl]. }
  congruence.
Qed.

(** *** ranges_apartA: by head and tail, under sublists *)
Definition disjA (a b : Z * Z) : Prop := fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Lemma apart_consA : forall r rs, ranges_apartA (r :: rs) <-> (Forall (disjA r) rs /\ ranges_apartA rs).
Proof.
  intros r rs. split.
  - intros RA. split.
    + apply Forall_forall. intros x Hx. destruct (In_nth_error _ _ Hx) as [k Ek].
      exact (RA 0%nat (S k) r x ltac:(lia) eq_refl Ek).
    + intros i j a b NE Hi Hj. exact (RA (S i) (S j) a b ltac:(lia) Hi Hj).
  - intros [F RA] i j a b NE Hi Hj. destruct i as [|i], j as [|j]; cbn in Hi, Hj; [lia| | |].
    + injection Hi as <-. exact (proj1 (Forall_forall _ _) F b (nth_error_In _ _ Hj)).
    + injection Hj as <-. pose proof (proj1 (Forall_forall _ _) F a (nth_error_In _ _ Hi)) as D. unfold disjA in D. lia.
    + exact (RA i j a b ltac:(lia) Hi Hj).
Qed.

Inductive sublA {A} : list A -> list A -> Prop :=
| sublA_nil : sublA [] []
| sublA_skip x l l' : sublA l l' -> sublA l (x :: l')
| sublA_keep x l l' : sublA l l' -> sublA (x :: l) (x :: l').
Lemma sublA_refl {A} : forall (l : list A), sublA l l.
Proof. induction l; constructor; assumption. Qed.
Lemma sublA_nil_l {A} : forall (l : list A), sublA [] l.
Proof. induction l; constructor; assumption. Qed.
Lemma sublA_app {A} : forall (a a' b b' : list A), sublA a a' -> sublA b b' -> sublA (a ++ b) (a' ++ b').
Proof. intros a a' b b' H1 H2. induction H1; cbn; [exact H2| constructor; assumption| constructor; assumption]. Qed.
Lemma sublA_incl {A} : forall (l l' : list A) x, sublA l l' -> In x l -> In x l'.
Proof. intros l l' x H. induction H; cbn; intros Hx; [exact Hx| right; auto| destruct Hx as [E|Hx]; [left; exact E| right; auto]]. Qed.
Lemma apart_sublA : forall l l', sublA l l' -> ranges_apartA l' -> ranges_apartA l.
Proof.
  intros l l' H. induction H; intros RA.
  - intros i j a b _ Hi. destruct i; discriminate Hi.
  - apply IHsublA. exact (proj2 (proj1 (apart_consA _ _) RA)).
  - apply (proj1 (apart_consA _ _)) in RA. destruct RA as [F RA'].
    apply (proj2 (apart_consA _ _)). split; [| exact (IHsublA RA')].
    apply Forall_forall. intros y Hy. exact (proj1 (Forall_forall _ _) F y (sublA_incl _ _ _ H Hy)).
Qed.

(** *** views over a table whose headers did not change *)
Lemma view_rangesA_heads : forall HA t t' e, DslZlib.zt_heads t' = DslZlib.zt_heads t -> view_rangesA HA t' e = view_rangesA HA t e.
Proof. intros HA t t' [i b] E. unfold view_rangesA. rewrite E. reflexivity. Qed.
Lemma view_repA_heads : forall m LA HA t t' e, DslZlib.zt_heads t' = DslZlib.zt_heads t ->
  view_repA m LA HA t e -> view_repA m LA HA t' e.
Proof. intros m LA HA t t' [i b] E H. unfold view_repA in *. rewrite E. exact H. Qed.
Lemma flat_viewsA_heads : forall HA t t' ibs, DslZlib.zt_heads t' = DslZlib.zt_heads t ->
  flat_map (view_rangesA HA t') ibs = flat_map (view_rangesA HA t) ibs.
Proof.
  intros HA t t' ibs E. induction ibs as [|e r IH]; cbn; [reflexivity|]. rewrite (view_rangesA_heads HA t t' e E), IH.
  reflexivity.
Qed.
Lemma flat_viewsA_update_subl : forall HA t t' id b ibs, DslZlib.zt_heads t' = DslZlib.zt_heads t ->
  view_rangesA HA t' (id, b) = [] ->
  sublA (flat_map (view_rangesA HA t') (DslZlib.ib_update ibs id b)) (flat_map (view_rangesA HA t) ibs).
Proof.
  intros HA t t' id b ibs E V0. induction ibs as [|[k x] r IH]; cbn [DslZlib.ib_update flat_map]; [rewrite V0; constructor|].
  destruct (Z.eqb_spec k id) as [->|NK]; cbn [flat_map].
  - rewrite V0, (flat_viewsA_heads HA t t' r E). cbn. rewrite <- (app_nil_l (flat_map (view_rangesA HA t) r)) at 1.
    apply sublA_app; [apply sublA_nil_l| apply sublA_refl].
  - rewrite (view_rangesA_heads HA t t' (k, x) E). apply sublA_app; [apply sublA_refl| exact IH].
Qed.
Lemma clearedA_none : forall (o v : option (list Z)), (o = None -> v = None) -> clearedA o v = None.
Proof. intros [l|] v H; [reflexivity| exact (H eq_refl)]. Qed.

(** *** same buffers: the views and the saved pointers see the same Some / None *)
Lemma clearedA_same : forall (o o' v : option (list Z)), (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) -> clearedA o' v = clearedA o v.
Proof. intros [l|] o' v H1 H2; [destruct (H1 l eq_refl) as (l' & -> & _)| rewrite (H2 eq_refl)]; reflexivity. Qed.
Lemma sync_ptrA_same : forall HA key (o o' v : option (list Z)) p,
  (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) ->
  (o = None -> o' = None) -> obuf_ptrA HA key (match o with Some c => Some c | None => v end) p ->
  obuf_ptrA HA key (match o' with Some c => Some c | None => v end) p.
Proof. intros HA key [l|] o' v p H1 H2 H; [destruct (H1 l eq_refl) as (l' & -> & _)| rewrite (H2 eq_refl)]; exact H. Qed.
Lemma sync_lenA_same : forall (o o' v : option (list Z)) cap,
  (forall l, o = Some l -> exists l', o' = Some l' /\ length l' = length l) -> (o = None -> o' = None) ->
  (forall l, match o with Some c => Some c | None => v end = Some l -> Z.of_nat (length l) = cap) ->
  (forall l, match o' with Some c => Some c | None => v end = Some l -> Z.of_nat (length l) = cap).
Proof.
  intros [l0|] o' v cap H1 H2 H l E.
  - destruct (H1 l0 eq_refl) as (l' & -> & EL). injection E as <-. rewrite EL. apply (H l0 eq_refl).
  - rewrite (H2 eq_refl) in E. exact (H l E).
Qed.
Lemma view_put_sameA : forall HA t id g' e, ZtLawsA.same_bufsA (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
  view_rangesA HA (DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')) e = view_rangesA HA t e
  /\ forall m LA, view_repA m LA HA t e -> view_repA m LA HA (DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')) e.
Proof.
  intros HA t id g' [i b] SB. unfold view_rangesA, view_repA. cbn [DslZlib.zt_set_heads DslZlib.zt_heads].
  destruct (Z.eq_dec i id) as [->|NE].
  - rewrite hd_lookup_update_sameA. destruct SB as (X1 & X2 & N1 & N2 & C1 & C2 & _).
    rewrite (clearedA_same _ _ _ X1 X2), (clearedA_same _ _ _ N1 N2), (clearedA_same _ _ _ C1 C2). auto.
  - rewrite hd_lookup_update_otherA by exact NE. auto.
Qed.

(* ===================================================================== *)
(** ** THE LAWS                                                          *)
(* ===================================================================== *)
Section Laws.
  (* no run constants *)

  Theorem trepA_ibuf_put_ok : ZtLawsA.TREP_IBUF_PUT_A.
  Proof.
    intros m t LA HA id b (IH & WR & HR & ND & VP & RA & IB & VR & NDV) Pid ZI VB.
    cbv zeta in VB. destruct VB as (V1 & V2 & V3 & N1 & N2 & N3).
    set (t' := DslZlib.zt_set_ibufs t (DslZlib.ib_update (DslZlib.zt_ibufs t) id b)).
    assert (EH : DslZlib.zt_heads t' = DslZlib.zt_heads t) by reflexivity.
    assert (V0 : view_rangesA HA t' (id, b) = []).
    { unfold view_rangesA. rewrite EH, (clearedA_none _ _ N1), (clearedA_none _ _ N2), (clearedA_none _ _ N3). reflexivity. }
    split; [| split; [| split; [exact HR| split; [exact ND| split; [| split; [| split; [| split]]]]]]].
    - destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
      exists h, e, n, c, emax, nmax, cmax, pad. split; [exact RW|]. split; [exact PL|].
      change (DslZlib.zt_ihdr t') with (DslZlib.zt_ihdr t). change (DslZlib.zt_heads t') with (DslZlib.zt_heads t).
      destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. unfold hviewA in *.
      change (DslZlib.zt_ibufs t') with (DslZlib.ib_update (DslZlib.zt_ibufs t) id b).
      rewrite ib_lookup_update_otherA by exact ZI. exact REL.
    - apply (win_repA_proj m t); [reflexivity| exact WR].
    - (* view ids positive: the new one by the premise, the old ones by trepA *)
      intros i b' Hin. change (DslZlib.zt_ibufs t') with (DslZlib.ib_update (DslZlib.zt_ibufs t) id b) in Hin.
      destruct (ib_update_inA _ _ _ _ _ Hin) as [[-> ->]|H]; [exact Pid| exact (VP i b' H)].
    - eapply apart_sublA; [| exact RA]. unfold trep_rangesA.
      change (DslZlib.zt_ibufs t') with (DslZlib.ib_update (DslZlib.zt_ibufs t) id b). rewrite EH.
      apply sublA_app; [apply sublA_refl|]. apply sublA_app; [| apply sublA_refl].
      exact (flat_viewsA_update_subl HA t t' id b (DslZlib.zt_ibufs t) EH V0).
    - intros i b' Hin. change (DslZlib.zt_heads t') with (DslZlib.zt_heads t).
      destruct (ib_update_inA _ _ _ _ _ Hin) as [[-> ->]|H]; [split; [exact V1| split; [exact V2| exact V3]]| exact (IB i b' H)].
    - apply Forall_forall. intros [i b'] Hin.
      change (DslZlib.zt_ibufs t') with (DslZlib.ib_update (DslZlib.zt_ibufs t) id b) in Hin.
      destruct (ib_update_inA _ _ _ _ _ Hin) as [[-> ->]|H].
      + unfold view_repA. rewrite EH, (clearedA_none _ _ N1), (clearedA_none _ _ N2), (clearedA_none _ _ N3). cbn. tauto.
      + apply (view_repA_heads m LA HA t t' _ EH). exact (proj1 (Forall_forall _ _) VR _ H).
    - exact (nodup_ib_updateA _ id b NDV).
  Qed.

  Theorem trepA_set_ihdr_ok : ZtLawsA.TREP_SET_IHDR_A.
  Proof.
    intros m m' t LA HA id (IH & WR & HR & ND & VP & RA & IB & VR & NDV) AP Hid IH' KP.
    set (t' := DslZlib.zt_set_ihdr t id).
    assert (EH : DslZlib.zt_heads t' = DslZlib.zt_heads t) by reflexivity.
    assert (AG : forall x, 0 <= x < 2^64 -> tfpA t LA HA x -> ~ LibRepA.ihdr_rangeA x -> m' (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx0 Ht Hn; exact (proj1 (KP x Hx0 (conj Ht Hn)))).
    split; [exact IH'|].
    split; [| split; [| split; [exact ND| split; [exact VP| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]].
    - apply (win_repA_proj m' t); [reflexivity|].
      destruct (proj2 WR) as (b & Eb & _). apply (win_repA_frame m m' t LA b WR Eb). intros x Hx0 Hx. apply AG; [exact Hx0| |].
      + apply (tfpA_of_range t LA HA (ab3_addr b + 16, Z.of_N DslZlib.SC_WIN));
          [unfold trep_rangesA; rewrite Eb; left; reflexivity| cbn [fst snd]; lia].
      + apply AP. exact (win_rangeA_arena m t LA b x WR Eb Hx).
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) HR e He) as HE.
      apply (head_repA_frame m m' LA HA e HE). intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0| |].
      + apply (tfpA_of_range t LA HA r x); [eapply head_rangeA_in; eassumption| exact Hx].
      + apply AP. exact (head_rangeA_arena m LA HA e r x HE Hr Hx).
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) VR e He) as VE.
      apply (view_repA_heads m' LA HA t t' e EH). apply (view_repA_frame m m' LA HA t e VE). intros x Hx0 (r & Hr & Hx).
      apply AG; [exact Hx0| |].
      + apply (tfpA_of_range t LA HA r x); [eapply view_rangeA_in; eassumption| exact Hx].
      + apply AP. exact (view_rangeA_arena m LA HA t e r x VE Hr Hx).
  Qed.

  Theorem trepA_head_put_ok : ZtLawsA.TREP_HEAD_PUT_A.
  Proof.
    intros m m' t LA HA id g' (IH & WR & HR & ND & VP & RA & IB & VR & NDV) AP Hid SB HN KP VB.
    assert (AG : forall x, 0 <= x < 2^64 -> tfpA t LA HA x ->
                 (forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= x < fst r + snd r)) -> m' (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx0 Ht Hn; exact (proj1 (KP x Hx0 (conj Ht Hn)))).
    set (t' := DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')).
    destruct (hd_splitA (DslZlib.zt_heads t) id g' Hid) as (pre & g0 & post & EH & NI & EL & EU).
    pose proof SB as SB0. rewrite EL in SB0.
    assert (ER : head_rangesA HA (id, g') = head_rangesA HA (id, g0)) by (apply head_rangesA_same; exact SB0).
    set (W := match sc_win_blkA LA with Some b => [(ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end
                ++ flat_map (view_rangesA HA t) (DslZlib.zt_ibufs t)).
    assert (ETR : trep_rangesA t LA HA
                  = (W ++ flat_map (head_rangesA HA) pre) ++ head_rangesA HA (id, g0) ++ flat_map (head_rangesA HA) post).
    { unfold trep_rangesA, W. rewrite EH, flat_map_app. cbn [flat_map]. rewrite !app_assoc. reflexivity. }
    assert (EV : flat_map (view_rangesA HA t') (DslZlib.zt_ibufs t') = flat_map (view_rangesA HA t) (DslZlib.zt_ibufs t)).
    { change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t).
      assert (GEN : forall ibs, flat_map (view_rangesA HA t') ibs = flat_map (view_rangesA HA t) ibs).
      { intros ibs. induction ibs as [|e r IHr]; cbn [flat_map]; [reflexivity|].
        rewrite (proj1 (view_put_sameA HA t id g' e SB)), IHr. reflexivity. }
      apply GEN. }
    assert (ETR' : trep_rangesA t' LA HA = trep_rangesA t LA HA).
    { rewrite ETR. unfold trep_rangesA. rewrite EV.
      change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g').
      rewrite EU, flat_map_app. cbn [flat_map]. rewrite ER. unfold W. rewrite !app_assoc. reflexivity. }
    (* every other trep range misses the header's ranges *)
    assert (OUT : forall r x, In r (head_rangesA HA (id, g')) -> fst r <= x < fst r + snd r ->
                    forall r2, In r2 ((W ++ flat_map (head_rangesA HA) pre) ++ flat_map (head_rangesA HA) post) ->
                    ~ (fst r2 <= x < fst r2 + snd r2)).
    { intros r x Hr Hx r2 Hr2 Hx2. rewrite ER in Hr. rewrite ETR in RA. exact (apart_app_midA _ _ _ r r2 x RA Hr Hr2 Hx Hx2). }
    assert (INT : forall r, In r ((W ++ flat_map (head_rangesA HA) pre) ++ flat_map (head_rangesA HA) post) ->
                    In r (trep_rangesA t LA HA)).
    { intros r Hr. rewrite ETR. apply in_app_or in Hr. apply in_or_app.
      destruct Hr as [Hr|Hr]; [left; exact Hr| right; apply in_or_app; right; exact Hr]. }
    assert (FRm : forall r x, In r ((W ++ flat_map (head_rangesA HA) pre) ++ flat_map (head_rangesA HA) post) ->
                    0 <= x < 2^64 -> fst r <= x < fst r + snd r -> m' (Mem.wa x) = m (Mem.wa x)).
    { intros r x Hr Hx0 Hx. apply AG; [exact Hx0| exact (tfpA_of_range t LA HA r x (INT r Hr) Hx)|].
      intros r' Hr' Hxr'. exact (OUT r' x Hr' Hxr' r Hr Hx). }
    assert (MF : map fst (DslZlib.hd_update (DslZlib.zt_heads t) id g') = map fst (DslZlib.zt_heads t))
      by (apply map_fst_updateA; exact Hid).
    split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
    - (* ihdr *)
      destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
      exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL|]].
      + eapply ihdr_cellsA_keep; [exact RW|]. intros x Hx0 HI.
        apply AG; [exact Hx0| left; exact HI|]. intros r Hr Hxr. exact (AP x (head_rangeA_arena m' LA HA (id, g') r x HN Hr Hxr) HI).
      + unfold hviewA in *. change (DslZlib.zt_ihdr t') with (DslZlib.zt_ihdr t).
        change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t).
        change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g').
        destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. cbv zeta in REL |- *.
        destruct REL as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
        rewrite MF. split; [exact I1|]. split; [exact I2|].
        destruct (Z.eq_dec (DslZlib.zt_ihdr t) id) as [E|NE].
        * rewrite E in *. rewrite hd_lookup_update_sameA. rewrite EL in I3, I4, I5, I6, I7, I8.
          cbn [DslZlib.ib_sync DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm] in I3, I4, I5, I8 |- *.
          destruct SB0 as (X1 & X2 & N1 & N2 & C1 & C2 & M1 & M2 & M3). destruct I8 as (I8 & L1 & L2 & L3).
          split; [eapply sync_ptrA_same; eassumption|]. split; [eapply sync_ptrA_same; eassumption|].
          split; [eapply sync_ptrA_same; eassumption|].
          split; [rewrite M1; exact I6|]. split; [rewrite M2; exact I7|]. split; [rewrite M3; exact I8|].
          split; [exact (sync_lenA_same _ _ _ _ X1 X2 L1)|].
          split; [exact (sync_lenA_same _ _ _ _ N1 N2 L2)| exact (sync_lenA_same _ _ _ _ C1 C2 L3)].
        * rewrite hd_lookup_update_otherA by exact NE. tauto.
    - (* window *)
      apply (win_repA_proj m' t); [reflexivity|].
      destruct (proj2 WR) as (b & Eb & _). apply (win_repA_frame m m' t LA b WR Eb). intros x Hx0 Hx.
      apply (FRm (ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)); [| exact Hx0| cbn [fst snd]; lia].
      apply in_or_app; left. apply in_or_app; left. unfold W. rewrite Eb. left. reflexivity.
    - (* the headers *)
      change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g'). rewrite EU. rewrite EH in HR.
      apply Forall_app in HR. destruct HR as [HRp HRq]. inversion HRq as [|e0 l0 _ HRq']; subst.
      apply Forall_app. split; [| constructor; [exact HN|]].
      + apply Forall_forall. intros e He. apply (head_repA_frame m m' LA HA e (proj1 (Forall_forall _ _) HRp e He)).
        intros x Hx0 (r & Hr & Hx). apply (FRm r x); [| exact Hx0| exact Hx].
        apply in_or_app. left. apply in_or_app. right. apply in_flat_map. exists e. auto.
      + apply Forall_forall. intros e He. apply (head_repA_frame m m' LA HA e (proj1 (Forall_forall _ _) HRq' e He)).
        intros x Hx0 (r & Hr & Hx). apply (FRm r x); [| exact Hx0| exact Hx].
        apply in_or_app. right. apply in_flat_map. exists e. auto.
    - change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g'). rewrite MF. exact ND.
    - change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t). exact VP.
    - rewrite ETR'. exact RA.
    - intros i b Hin. change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t) in Hin.
      change (DslZlib.zt_heads t') with (DslZlib.hd_update (DslZlib.zt_heads t) id g').
      destruct (Z.eq_dec i id) as [->|NE].
      + rewrite hd_lookup_update_sameA. exact (VB b Hin).
      + rewrite hd_lookup_update_otherA by exact NE. exact (IB i b Hin).
    - change (DslZlib.zt_ibufs t') with (DslZlib.zt_ibufs t). apply Forall_forall. intros e He.
      apply (proj2 (view_put_sameA HA t id g' e SB)).
      apply (view_repA_frame m m' LA HA t e (proj1 (Forall_forall _ _) VR e He)).
      intros x Hx0 (r & Hr & Hx). apply (FRm r x); [| exact Hx0| exact Hx]. apply in_or_app; left. apply in_or_app; left.
      unfold W. apply in_or_app; right. apply in_flat_map. exists e. auto.
    - exact NDV.
  Qed.

  Theorem trepA_new_head_ok : ZtLawsA.TREP_NEW_HEAD_A.
  Proof.
    intros m m' t LA LA' HA HA' g pre (IH & WR & HR & ND & VP & RA & IB & VR & NDV) Hpos Hfresh Hibf ELA HAg HN RA' KP.
    assert (AG : forall x, 0 <= x < 2^64 -> tfpA t LA HA x -> m' (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx0 Ht; exact (proj1 (KP x Hx0 Ht))).
    cbv zeta in HAg. set (id := fst (DslZlib.zt_new_head t g)) in *.
    assert (EU : DslZlib.zt_heads (snd (DslZlib.zt_new_head t g)) = DslZlib.hd_update (DslZlib.zt_heads t) id g)
      by reflexivity.
    assert (EH : DslZlib.zt_heads (snd (DslZlib.zt_new_head t g)) = DslZlib.zt_heads t ++ [(id, g)])
      by (rewrite EU; apply hd_update_freshA; exact Hfresh).
    assert (EB : DslZlib.zt_ibufs (snd (DslZlib.zt_new_head t g)) = DslZlib.zt_ibufs t) by reflexivity.
    assert (L3 : (3 <= length LA)%nat) by (pose proof (proj1 WR); lia).
    assert (NEh : forall i gi, In (i, gi) (DslZlib.zt_heads t) -> i <> id).
    { intros i gi Hin E. apply Hfresh. rewrite <- E. apply in_map_iff. exists (i, gi). auto. }
    assert (NEv : forall i b, In (i, b) (DslZlib.zt_ibufs t) -> i <> id).
    { intros i b Hin E. apply Hibf. rewrite <- E. apply in_map_iff. exists (i, b). auto. }
    (* a key HA files for a view's buffer is not one of the new id's keys: view ids are positive, so their keys are
       negative (not id), and hkeyA is injective (not the new id's keys) *)
    assert (VKEY : forall i k p, In i (map fst (DslZlib.zt_ibufs t)) -> 1 <= k <= 3 -> HA (hkeyA i k) = Some p ->
                     HA' (hkeyA i k) = HA (hkeyA i k)).
    { intros i k p Hi Hk Hp.
      assert (Pi : 0 < i).
      { apply in_map_iff in Hi. destruct Hi as ([i' b'] & Ei & Hin). cbn [fst] in Ei. subst i'. exact (VP i b' Hin). }
      apply HAg.
      - unfold hkeyA. lia.
      - intros E. apply Hibf. rewrite <- (hkeyA_inj i id k 1 Hk ltac:(lia) E). exact Hi.
      - intros E. apply Hibf. rewrite <- (hkeyA_inj i id k 2 Hk ltac:(lia) E). exact Hi.
      - intros E. apply Hibf. rewrite <- (hkeyA_inj i id k 3 Hk ltac:(lia) E). exact Hi. }
    split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
    - (* ihdr *)
      destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
      exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL|]].
      + eapply ihdr_cellsA_keep; [exact RW|]. intros x Hx0 HI. apply AG; [exact Hx0| left; exact HI].
      + unfold hviewA in *. change (DslZlib.zt_ihdr (snd (DslZlib.zt_new_head t g))) with (DslZlib.zt_ihdr t). rewrite EU, EB.
        destruct (DslZlib.zt_ihdr t =? 0); [exact REL|]. cbv zeta in REL |- *.
        destruct REL as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
        assert (Pi : 0 < DslZlib.zt_ihdr t) by exact (heads_posA m LA HA _ _ HR I1).
        assert (NEi : DslZlib.zt_ihdr t <> id) by (intros E; apply Hfresh; rewrite <- E; exact I1).
        pose proof (old_key_agreeA HA HA' id (DslZlib.zt_ihdr t) Hpos Pi NEi HAg) as (A0 & A1 & A2 & A3).
        rewrite hd_lookup_update_otherA by exact NEi.
        split; [rewrite hd_update_freshA by exact Hfresh; rewrite map_app; apply in_or_app; left; exact I1|].
        split; [rewrite A0; exact I2|].
        split; [eapply obuf_ptrA_ha; [exact A1| exact I3]|]. split; [eapply obuf_ptrA_ha; [exact A2| exact I4]|].
        split; [eapply obuf_ptrA_ha; [exact A3| exact I5]|]. tauto.
    - (* window *)
      apply (win_repA_proj m' t); [reflexivity|]. subst LA'. apply win_repA_app.
      destruct (proj2 WR) as (b & Eb & _). apply (win_repA_frame m m' t LA b WR Eb). intros x Hx0 Hx. apply AG; [exact Hx0|].
      apply (tfpA_of_range t LA HA (ab3_addr b + 16, Z.of_N DslZlib.SC_WIN));
        [unfold trep_rangesA; rewrite Eb; left; reflexivity| cbn [fst snd]; lia].
    - (* the headers *)
      rewrite EH. apply Forall_app. split; [| constructor; [exact HN| constructor]].
      apply Forall_forall. intros [i gi] He. pose proof (proj1 (Forall_forall _ _) HR (i, gi) He) as HE.
      apply (head_repA_ha m' LA' HA HA' i gi (old_key_agreeA HA HA' id i Hpos (proj1 HE) (NEh i gi He) HAg)).
      subst LA'. apply head_repA_app; [exact L3|].
      apply (head_repA_frame m m' LA HA (i, gi) HE). intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|].
      apply (tfpA_of_range t LA HA r x); [eapply head_rangeA_in; eassumption| exact Hx].
    - rewrite EH, map_app. apply nodup_snocA; [exact ND| exact Hfresh].
    - rewrite EB. exact VP.
    - exact RA'.
    - intros i b Hin. rewrite EB in Hin. rewrite EU.
      rewrite hd_lookup_update_otherA by exact (NEv i b Hin). exact (IB i b Hin).
    - (* the views *)
      rewrite EB. apply Forall_forall. intros [i b] Hin. pose proof (proj1 (Forall_forall _ _) VR (i, b) Hin) as VE.
      assert (Hi : In i (map fst (DslZlib.zt_ibufs t))) by (apply in_map_iff; exists (i, b); auto).
      assert (VE' : view_repA m' LA HA t (i, b)).
      { apply (view_repA_frame m m' LA HA t (i, b) VE). intros x Hx0 (r & Hr & Hx). apply AG; [exact Hx0|].
        exact (tfpA_of_range t LA HA r x (view_rangeA_in t LA HA (i, b) r Hin Hr) Hx). }
      destruct VE' as (OE & ON & OC). unfold view_repA. rewrite EU, hd_lookup_update_otherA by exact (NEv i b Hin).
      subst LA'.
      split; [| split]; (apply obuf_cellsA_app; [exact L3|]); (eapply obuf_cellsA_ha_some; [eassumption|]); intros p Hp;
        [exact (VKEY i 1 p Hi ltac:(lia) Hp)| exact (VKEY i 2 p Hi ltac:(lia) Hp)| exact (VKEY i 3 p Hi ltac:(lia) Hp)].
    - rewrite EB. exact NDV.
  Qed.
End Laws.
