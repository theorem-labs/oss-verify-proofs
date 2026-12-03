(* [comment removed for export]





 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts LiveD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(** ** The pure effect of a replayed log on the block table, given the grants' results [ps] (in order) *)
Fixpoint rapply (l : list zev) (ps : list bptr) (bs : list (N * (bptr * Z))) : list (N * (bptr * Z)) :=
  match l with
  | [] => bs
  | ZA b req :: l' => match ps with p :: ps' => rapply l' ps' ((b, (p, req)) :: bs) | [] => bs end
  | ZD _ :: l' => rapply l' ps bs
  | ZF b :: l' => rapply l' ps (match blk_lookup b bs with Some _ => blk_remove b bs | None => bs end)
  end.
(** ... and of a whole [zliftD]: the block table and the tick counter *)
Definition zapply (l : list zev) (ps : list bptr) (tick : Z) (d : DS) : DS := sd_alloc_n (sd_blocks d (rapply l ps (d_blocks d))) tick.

(** the requests of a log are malloc-able in the pruned kernel *)
Definition req_okP (e : zev) : Prop := match e with ZA _ r => 0 <= r /\ size_overflows r = false | _ => True end.

(** ** What an entry point's LOG LEMMA states (schedule-parametric, from an empty log): the run answers [MRet]; the schedule
    word / config are untouched; the tick counter advanced by the number of zalloc CALLS (at most [n], through [m32]);
    every grant requests [1 .. LIBREQ_MAX] bytes; at most [n] grants; and the log is BALANCED: replaying it leaves the
    block table as it was (every grant freed again, in reverse order: the Init; codec; End entry points — compress2,
    uncompress2 — and every failure path of an Init).  Entry points that KEEP blocks (new streams, the Copy functions) get
    a different lemma shape in M2 (their arm files thread M2's own library invariant through [zliftD_G]'s general post). *)
Fixpoint nZA (l : list zev) : nat := match l with [] => O | ZA _ _ :: l' => S (nZA l') | _ :: l' => nZA l' end.
Fixpoint ticks (k : nat) (t : Z) : Z := match k with O => t | S k' => m32 (ticks k' t + 1) end.
Definition req_okT (e : zev) : Prop := match e with ZA _ r => 1 <= r <= LIBREQ_MAX | _ => True end.
Definition balanced (l : list zev) : Prop :=
  forall ps (bs : list (N * (bptr * Z))), (nZA l <= length ps)%nat -> rapply (rev l) ps bs = bs.
Record logT (n : Z) (g g' : zghost) : Prop := mkLogT {
  lt_sched : zg_sched32 g' = zg_sched32 g;  lt_cfg : zg_cfg g' = zg_cfg g;
  lt_tick : exists k, zg_tick g' = ticks k (zg_tick g) /\ Z.of_nat k <= n;
  lt_req : Forall req_okT (zg_log g');
  lt_nza : Z.of_nat (nZA (zg_log g')) <= n;
  lt_bal : balanced (zg_log g') }.
Definition log_lemma (n : Z) {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) : Prop :=
  forall g, zg_log g = [] -> exists a g', m (hooksD req garb) g = Prog.MRet (a, g') /\ logT n g g'.
(** ... with a fact [R] about the entry point's RESULT (e.g. its output bytes are bytes) *)
Definition log_lemmaR (n : Z) {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (R : A -> Prop) : Prop :=
  forall g, zg_log g = [] -> exists a g', m (hooksD req garb) g = Prog.MRet (a, g') /\ logT n g g' /\ R a.
Lemma log_lemmaR_weak n {A} req garb (m : zhooks zghost -> SM zghost A) R : log_lemmaR n req garb m R -> log_lemma n req garb m.
Proof. intros H g Hg. destruct (H g Hg) as (a & g' & E & LT & _). exists a, g'. auto. Qed.

Lemma ticks_eq : forall k t, 0 <= t -> t + Z.of_nat k < 2^32 -> ticks k t = t + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros t Ht Hk; cbn [ticks]; [lia|].
  rewrite IH by lia. unfold m32, ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.mod_small; lia.
Qed.
Lemma nZA_app l1 l2 : nZA (l1 ++ l2) = (nZA l1 + nZA l2)%nat.
Proof. induction l1 as [|[b r| t| b] l1 IH]; cbn; rewrite ?IH; reflexivity. Qed.
Lemma nZA_rev l : nZA (rev l) = nZA l.
Proof. induction l as [|[b r| t| b] l IH]; cbn; rewrite ?nZA_app, ?IH; cbn; lia. Qed.
Lemma req_okT_P e : req_okT e -> req_okP e.
Proof.
  destruct e as [b r| t| b]; cbn; [| tauto| tauto]. intros Hr. split; [lia|].
  unfold size_overflows. unfold LIBREQ_MAX in Hr. apply Z.leb_gt. lia.
Qed.
Lemma req_okT_P_all l : Forall req_okT l -> Forall req_okP l.
Proof. intros H. eapply Forall_impl; [| exact H]. intros e. apply req_okT_P. Qed.

Lemma blk_lookup_in b (bs : list (N * (bptr * Z))) pq : blk_lookup b bs = Some pq -> Permutation (map snd bs) (pq :: map snd (blk_remove b bs)).
Proof.
  induction bs as [|[b' pq'] bs IH]; cbn; intros Hl; [discriminate|].
  destruct (b' =? b)%N; [injection Hl as ->; apply Permutation_refl|]. cbn. etransitivity; [apply perm_skip; apply IH; exact Hl| apply perm_swap].
Qed.

Lemma perm_front {A} (p : A) (l1 l2 l3 : list A) : Permutation (p :: (l1 ++ l2) ++ l3) ((l1 ++ p :: l2) ++ l3).
Proof. rewrite <- !app_assoc. cbn. apply Permutation_middle. Qed.
Lemma perm_free {A} (p : A) (l1 l2 l2' l3 : list A) : Permutation l2 (p :: l2') -> Permutation ((l1 ++ l2) ++ l3) (p :: l1 ++ l2' ++ l3).
Proof.
  intros HP. etransitivity; [apply Permutation_app; [apply Permutation_app_head; exact HP| apply Permutation_refl]|].
  rewrite <- !app_assoc. cbn. apply Permutation_sym. apply Permutation_middle.
Qed.

Section Lift.
  Implicit Types (d : DS).

  Lemma dheld_blocks : forall d bs, dheld (sd_blocks d bs) = map fst (d_arena d) ++ map fst (map snd bs).
  Proof. intros d bs. unfold dheld, held. cbn. rewrite map_app. reflexivity. Qed.
  Lemma dheld_eq : forall d, dheld d = map fst (d_arena d) ++ map fst (map snd (d_blocks d)).
  Proof. intros d. unfold dheld, held. rewrite map_app. reflexivity. Qed.
  Lemma sd_blocks_blocks : forall d bs bs', sd_blocks (sd_blocks d bs) bs' = sd_blocks d bs'.
  Proof. intros d bs bs'. destruct d; reflexivity. Qed.
  Lemma d_blocks_sd : forall d bs, d_blocks (sd_blocks d bs) = bs.
  Proof. intros d bs. destruct d; reflexivity. Qed.
  Lemma sd_blocks_same : forall d, sd_blocks d (d_blocks d) = d.
  Proof. intros d. destruct d; reflexivity. Qed.

  (** THE REPLAY in the pruned logic: from [sd_blocks d0 bs] owning [dheld] ++ X, to [sd_blocks d0 (rapply l ps bs)] for some [ps] *)
  Lemma replayD_G : forall (l : list zev) X d0 (bs : list (N * (bptr * Z))), Forall req_okP l ->
    dspecP (atG X (sd_blocks d0 bs)) (replayD raw_malloc raw_free l)
           (fun _ d s mo => exists ps, length ps = nZA l /\ d = sd_blocks d0 (rapply l ps bs) /\ GI (dheld d ++ X) s mo).
  Proof.
    induction l as [|e l IH]; intros X d0 bs Hok; cbn [replayD rapply].
    - eapply dspecP_post; [apply ret_G|]. intros [] d s mo (_ & -> & HG). exists []. split; [reflexivity|]. split; [reflexivity| exact HG].
    - apply Forall_cons_iff in Hok as [He Hl]. destruct e as [b req| tick| b].
      + (* a grant: raw_malloc, never refused; the block joins the table *)
        destruct He as [Hr Hov].
        eapply dspecP_bind.
        { eapply dspecP_liftP_pt. apply (raw_malloc_specP (dheld (sd_blocks d0 bs) ++ X) Gso req frame_ok_Gso Hr Hov). }
        intros [p|]; [| eapply dspecP_pre; [apply dspecP_false|]; intros d s mo [_ []]].
        eapply (bind_G _ _ X _ tt (sd_blocks d0 ((b, (p, req)) :: bs))).
        { unfold modify. apply dspecP_modify. intros d s mo [-> [HO _]]. split; [reflexivity|].
          split; [rewrite d_blocks_sd, sd_blocks_blocks; reflexivity|].
          eapply GI_perm; [| exact HO]. rewrite !dheld_blocks. cbn [map fst snd]. apply perm_front. }
        eapply dspecP_post; [apply (IH X d0 ((b, (p, req)) :: bs) Hl)|]. intros [] d s mo (ps & Hlen & -> & HG). exists (p :: ps).
        split; [cbn; rewrite Hlen; reflexivity|]. split; [reflexivity| exact HG].
      + (* a denied tick: nothing *)
        apply IH. exact Hl.
      + (* a free of a listed block, or nothing *)
        eapply bind_G; [apply getD_G|]. rewrite d_blocks_sd.
        destruct (blk_lookup b bs) as [[p n]|] eqn:HL; [| apply IH; exact Hl].
        eapply dspecP_bind.
        { eapply dspecP_pre; [eapply dspecP_liftP_pt; apply (raw_free_specP (map fst (d_arena d0) ++ map fst (map snd (blk_remove b bs)) ++ X) Gso p frame_ok_Gso)|].
          intros d s mo [-> HG]. split; [reflexivity|]. eapply GI_perm; [| exact HG].
          rewrite dheld_blocks. apply perm_free.
          change (p :: map fst (map snd (blk_remove b bs))) with (map fst ((p, n) :: map snd (blk_remove b bs))).
          apply Permutation_map. apply blk_lookup_in. exact HL. }
        intros []. eapply (bind_G _ _ X _ tt (sd_blocks d0 (blk_remove b bs))).
        { unfold modify. apply dspecP_modify. intros d s mo [-> HO]. split; [reflexivity|].
          split; [rewrite d_blocks_sd, sd_blocks_blocks; reflexivity|].
          rewrite dheld_blocks, <- app_assoc. exact HO. }
        apply IH. exact Hl.
  Qed.

  (** THE P-LOGIC ATOM of a zmodel entry point under the logging hooks, given its log lemma at the D-state's schedule *)
  Theorem zliftD_G : forall {A} X d0 (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (a : A) (g : zghost),
    m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
    Forall req_okP (zg_log g) ->
    dspecP (atG X d0) (zliftD raw_malloc raw_free req garb m)
           (fun a' d s mo => a' = a /\ (exists ps, length ps = nZA (zg_log g) /\ d = zapply (rev (zg_log g)) ps (zg_tick g) d0) /\ GI (dheld d ++ X) s mo).
  Proof.
    intros A X d0 req garb m a g Hm Hok. unfold zliftD.
    eapply bind_G; [apply getD_G|]. rewrite Hm.
    eapply dspecP_bind.
    { eapply dspecP_pre; [apply (replayD_G (rev (zg_log g)) X d0 (d_blocks d0)); apply Forall_rev; exact Hok|].
      intros d s mo [-> HG]. split; [symmetry; apply sd_blocks_same| exact HG]. }
    intros []. cbv beta. apply dspecP_pointwise. intros d1 s1 mo1 (ps & Hlen & -> & HG1).
    eapply dspecP_pre with (P := atG X (sd_blocks d0 (rapply (rev (zg_log g)) ps (d_blocks d0)))); [| intros d s mo (-> & -> & ->); split; [reflexivity| exact HG1]].
    eapply bind_G; [apply modify_G; reflexivity|].
    eapply dspecP_post; [apply ret_G|]. intros a' d s mo (-> & -> & HG). split; [reflexivity|]. split; [| exact HG].
    exists ps. split; [rewrite Hlen; apply nZA_rev| reflexivity].
  Qed.
End Lift.

(* ===================================================================== *)
(** ** The same replay in the LIVE-BYTE logic: FREES-ONLY logs (the destructors), then ALLOCATING logs under the TRANSIENT
    library bound (DESIGN_GS 10.7): at an arm boundary the library holds <= LIB_CAP blocks (<= LIB_BIG_CAP big ones); inside
    an entry point each grant still in the log counts against CapsD's SLACK, and [lib_room] shows the caps [Pdsl] admit it. *)
(* ===================================================================== *)

Definition frees_onlyZ (l : list zev) : Prop := Forall (fun e => match e with ZA _ _ => False | _ => True end) l.

Section LiftL.
  Implicit Types (d : DS).

  Lemma held_blocks : forall d bs, held (sd_blocks d bs) = d_arena d ++ map snd bs.
  Proof. intros d bs. unfold held. destruct d; reflexivity. Qed.

  Lemma replayD_frees_L : forall (l : list zev) X d0 (bs : list (N * (bptr * Z))), frees_onlyZ l ->
    dspecL (atQ X (sd_blocks d0 bs)) (replayD raw_malloc raw_free l)
           (fun _ d s mo => d = sd_blocks d0 (rapply l [] bs) /\ QC X d s mo).
  Proof.
    induction l as [|e l IH]; intros X d0 bs Hok; cbn [replayD rapply].
    - eapply dspecL_post; [apply ret_Q|]. intros [] d s mo (_ & -> & HQ). split; [reflexivity| exact HQ].
    - apply Forall_cons_iff in Hok as [He Hl]. destruct e as [b req| tick| b]; [destruct He| apply IH; exact Hl|].
      eapply bind_Q; [apply getD_Q|]. rewrite d_blocks_sd.
      destruct (blk_lookup b bs) as [[p n]|] eqn:HL; [| apply IH; exact Hl].
      eapply dspecL_bind.
      { eapply dspecL_pre; [eapply (dspecL_liftP_pt _ _ _ (fun _ s mo => QI (d_arena d0 ++ map snd (blk_remove b bs) ++ X) Pdsl s mo /\ callerX X))|].
        - apply mspecL_pure. intros HC. eapply mspecL_post; [apply (raw_free_L (d_arena d0 ++ map snd (blk_remove b bs) ++ X) Pdsl p n)|].
          intros [] s mo H. split; [exact H| exact HC].
        - intros d s mo [-> [HQ HC]]. split; [reflexivity|]. split; [| exact HC]. unfold QD in HQ. eapply QI_perm; [| exact HQ].
          rewrite held_blocks. apply perm_free. apply blk_lookup_in. exact HL. }
      intros []. eapply (bind_Q _ _ X _ tt (sd_blocks d0 (blk_remove b bs))).
      { unfold modify. apply dspecL_modify. intros d s mo [-> [HQ HC]]. split; [reflexivity|].
        split; [rewrite d_blocks_sd, sd_blocks_blocks; reflexivity|]. split; [| exact HC]. unfold QD. rewrite held_blocks, <- app_assoc. exact HQ. }
      apply IH. exact Hl.
  Qed.

  Theorem zliftD_frees_L : forall {A} X d0 (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (a : A) (g : zghost),
    m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
    frees_onlyZ (zg_log g) ->
    dspecL (atQ X d0) (zliftD raw_malloc raw_free req garb m)
           (fun a' d s mo => a' = a /\ d = zapply (rev (zg_log g)) [] (zg_tick g) d0 /\ QC X d s mo).
  Proof.
    intros A X d0 req garb m a g Hm Hok. unfold zliftD.
    eapply bind_Q; [apply getD_Q|]. rewrite Hm.
    eapply dspecL_bind.
    { eapply dspecL_pre; [apply (replayD_frees_L (rev (zg_log g)) X d0 (d_blocks d0)); apply Forall_rev; exact Hok|].
      intros d s mo [-> HQ]. split; [symmetry; apply sd_blocks_same| exact HQ]. }
    intros []. cbv beta. apply dspecL_pointwise. intros d1 s1 mo1 (-> & HQ1).
    eapply dspecL_pre with (P := atQ X (sd_blocks d0 (rapply (rev (zg_log g)) [] (d_blocks d0)))); [| intros d s mo (-> & -> & ->); split; [reflexivity| exact HQ1]].
    eapply bind_Q; [apply modify_Q; rewrite !held_blocks; destruct d0; reflexivity|].
    eapply dspecL_post; [apply ret_Q|]. intros a' d s mo (-> & -> & HQ). split; [reflexivity|]. split; [reflexivity| exact HQ].
  Qed.
End LiftL.

(* ===================================================================== *)
(** ** Allocating logs in the live-byte logic *)
(* ===================================================================== *)
Section LiftLA.
  Implicit Types (d : DS) (bs : list (N * (bptr * Z))).

  (** the library's blocks DURING an entry point: sizes filed, and [j] more grants still fit under the slack *)
  Definition lib_transient (j : nat) bs : Prop :=
    Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) bs
    /\ Z.of_nat (length bs) + Z.of_nat j <= LIB_CAP + SLACK - 1
    /\ n63X (map snd bs) + Z.of_nat j <= BIG_CAP - 1.

  Lemma lib_transient_start : forall (j : nat) bs, lib_facts bs -> Z.of_nat j <= 7 -> lib_transient j bs.
  Proof.
    intros j bs [LS LC LB] Hj. unfold lib_transient, LIB_CAP, SLACK, BIG_CAP, LIB_BIG_CAP in *. split; [exact LS| lia].
  Qed.

  Lemma n63X_perm (l1 l2 : list (bptr * Z)) : Permutation l1 l2 -> n63X l1 = n63X l2.
  Proof.
    intros HP. unfold n63X. induction HP as [|x l1 l2 HP IH| x y l| l1 l2 l3 H1 IH1 H2 IH2]; [reflexivity| | | lia].
    - rewrite !zcount_cons, IH. reflexivity.
    - rewrite !zcount_cons. lia.
  Qed.
  Lemma n63X_remove b bs pq : blk_lookup b bs = Some pq -> n63X (map snd (blk_remove b bs)) <= n63X (map snd bs).
  Proof.
    intros HL. rewrite (n63X_perm _ _ (blk_lookup_in b bs pq HL)). destruct pq as [p n]. rewrite n63X_cons. destruct (_ <=? n); lia.
  Qed.
  Lemma length_remove b bs : (length (blk_remove b bs) <= length bs)%nat.
  Proof. induction bs as [|[b' pq] bs IH]; cbn; [lia|]. destruct (b' =? b)%N; cbn; lia. Qed.
  Lemma sizes_remove b bs : Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) bs -> Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) (blk_remove b bs).
  Proof. induction bs as [|[b' pq] bs IH]; cbn; intros HF; [constructor|]. apply Forall_cons_iff in HF as [H1 H2]. destruct (b' =? b)%N; [exact H2| constructor; [exact H1| apply IH; exact H2]]. Qed.

  (** THE ROOM LEMMA for a library request: arena (classes 0..47, each block >= its class minimum, total <= 4 MiB) +
      library (at most LIB_CAP + SLACK - 2 blocks now) + the caller's one buffer fit the caps, small or big *)
  Theorem lib_room : forall d (X : list (bptr * Z)) bs r,
    dinv d -> Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) bs ->
    Z.of_nat (length bs) + 2 <= LIB_CAP + SLACK -> n63X (map snd bs) + 2 <= BIG_CAP ->
    callerX X -> 1 <= r <= LIBREQ_MAX ->
    ROOMX (d_arena d ++ map snd bs ++ X) Pdsl r /\ r <= NREQ /\ PHI Pdsl + R63X (d_arena d ++ map snd bs ++ X) + bigb r <= LBUDGET.
  Proof.
    intros d X bs r Hd LS LC LB (b & j & -> & Hj) Hr.
    pose proof (di_arena _ Hd) as Har. pose proof (di_live _ Hd) as Hl. pose proof (vw_live _ (di_wf _ Hd)) as Hlv.
    assert (Hpow : 1 <= 2 ^ Z.of_nat j <= 1024).
    { split; [pose proof (Z.pow_pos_nonneg 2 (Z.of_nat j)); lia| change 1024 with (2^10); apply Z.pow_le_mono_r; lia]. }
    split; [| split].
    - split.
      + (* small request: class c in 0..47 *)
        intros Hsmall. pose proof (size_to_class_ok r ltac:(lia)) as [Hc _]. set (c := size_to_class r) in *.
        rewrite !LRX_app.
        set (m := Z.max 16 (minreq c)).
        assert (Hmin : forall t, 16 <= t <= 16 + 65536 -> size_to_class t = c -> m <= t).
        { intros t Ht Htc. subst m c. rewrite <- Htc. pose proof (minreq_le t ltac:(lia)). lia. }
        pose proof (arena_LRX_bound (d_arena d) c m Har ltac:(lia) Hmin) as HA.
        assert (HA' : m * LRX (d_arena d) c <= ARENA_LIVE_MAX) by (unfold ARENA_LIVE_MAX; rewrite <- Hl in HA; lia).
        assert (Hcap : LRX (d_arena d) c <= arena_cap c).
        { unfold arena_cap. fold m. apply Z.div_le_lower_bound; [lia|]. lia. }
        pose proof (LRX_le_len (map snd bs) c) as HLb. unfold zlen in HLb. rewrite length_map in HLb.
        assert (HX : LRX [(b, 65536 * 2 ^ Z.of_nat j)] c <= 1) by (rewrite LRX_cons; unfold LRX, zcount, zlen; cbn; destruct (_ && _); lia).
        unfold Pdsl. replace ((0 <=? c) && (c <? 48)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
        unfold LIB_CAP, SLACK in *. lia.
      + (* big request: class 63 *)
        intros Hbig. rewrite !n63X_app. destruct (arena_R63X _ Har) as [_ ->].
        assert (HX : n63X [(b, 65536 * 2 ^ Z.of_nat j)] <= 1) by (rewrite n63X_cons; unfold n63X, zcount, zlen; cbn; destruct (_ <=? _); lia).
        replace (Pdsl 63) with BIG_CAP by reflexivity. unfold BIG_CAP in *. lia.
    - unfold NREQ, LIBREQ_MAX in *. lia.
    - rewrite !R63X_app. destruct (arena_R63X _ Har) as [-> _].
      pose proof (lib_R63X bs LS) as HR. rewrite bigb_LIBREQ_MAX in HR.
      assert (HX : R63X [(b, 65536 * 2 ^ Z.of_nat j)] <= 2^26 + 4115).
      { rewrite R63X_cons. pose proof (bigb_le (65536 * 2 ^ Z.of_nat j) (2^26) ltac:(lia)). cbv [R63X zsum map fold_right]; lia. }
      pose proof (bigb_mono r LIBREQ_MAX ltac:(lia)) as Hbr. rewrite bigb_LIBREQ_MAX in Hbr.
      pose proof (n63X_nonneg (map snd bs)).
      rewrite PHI_Pdsl_eq. unfold BIG_CAP, LBUDGET in *. nia.
  Qed.

  (** THE REPLAY of an allocating log in the live-byte logic, under the transient bound *)
  Lemma replayD_L : forall (l : list zev) X d0 bs, Forall req_okT l -> dinv d0 -> lib_transient (nZA l) bs ->
    dspecL (atQ X (sd_blocks d0 bs)) (replayD raw_malloc raw_free l)
           (fun _ d s mo => exists ps, length ps = nZA l /\ d = sd_blocks d0 (rapply l ps bs) /\ QC X d s mo).
  Proof.
    induction l as [|e l IH]; intros X d0 bs Hok Hd HT; cbn [replayD rapply nZA] in *.
    - eapply dspecL_post; [apply ret_Q|]. intros [] d s mo (_ & -> & HQ). exists []. split; [reflexivity|]. split; [reflexivity| exact HQ].
    - apply Forall_cons_iff in Hok as [He Hl]. destruct e as [b req| tick| b].
      + (* a grant *)
        cbn in He. destruct HT as (TS & TC & TB).
        apply atQ_cx. intros HX.
        destruct (lib_room d0 X bs req Hd TS ltac:(lia) ltac:(lia) HX He) as (R1 & R2 & R3).
        eapply dspecL_bind.
        { eapply dspecL_liftP_pt. eapply mspecL_pre; [apply (raw_malloc_LQ (held (sd_blocks d0 bs) ++ X) Pdsl req); lia|].
          intros s mo [HQ _]. rewrite held_blocks, <- app_assoc. split; [| split; [exact R1| split; [exact R2| exact R3]]].
          unfold QD in HQ. rewrite held_blocks, <- app_assoc in HQ. exact HQ. }
        intros [p|].
        * eapply (bind_Q _ _ X _ tt (sd_blocks d0 ((b, (p, req)) :: bs))).
          { unfold modify. apply dspecL_modify. intros d s mo [-> [HQ _]]. split; [reflexivity|].
            split; [rewrite d_blocks_sd, sd_blocks_blocks; reflexivity|]. split; [| exact HX].
            unfold QD. rewrite held_blocks. rewrite held_blocks in HQ. cbn [map snd]. eapply QI_perm; [| exact HQ]. apply perm_front. }
          eapply dspecL_post; [apply (IH X d0 ((b, (p, req)) :: bs) Hl Hd)|].
          { split; [constructor; [cbn; lia| exact TS]|]. cbn [length map snd]. rewrite n63X_cons. destruct (_ <=? req); lia. }
          intros [] d s mo (ps & Hlen & -> & HQ). exists (p :: ps). split; [cbn; rewrite Hlen; reflexivity|]. split; [reflexivity| exact HQ].
        * (* refused below the budget: the VM halts (unrD) — harmless here *)
          eapply dspecL_pre; [apply dspecL_unr|]. intros d s mo H0. exact I.
      + (* a denied tick *)
        apply IH; [exact Hl| exact Hd| exact HT].
      + (* a free *)
        eapply bind_Q; [apply getD_Q|]. rewrite d_blocks_sd.
        destruct (blk_lookup b bs) as [[p n]|] eqn:HL; [| apply IH; [exact Hl| exact Hd| exact HT]].
        eapply dspecL_bind.
        { eapply dspecL_pre; [eapply (dspecL_liftP_pt _ _ _ (fun _ s mo => QI (d_arena d0 ++ map snd (blk_remove b bs) ++ X) Pdsl s mo /\ callerX X))|].
          - apply mspecL_pure. intros HC. eapply mspecL_post; [apply (raw_free_L (d_arena d0 ++ map snd (blk_remove b bs) ++ X) Pdsl p n)|].
            intros [] s mo H. split; [exact H| exact HC].
          - intros d s mo [-> [HQ HC]]. split; [reflexivity|]. split; [| exact HC]. unfold QD in HQ. eapply QI_perm; [| exact HQ].
            rewrite held_blocks. apply perm_free. apply blk_lookup_in. exact HL. }
        intros []. eapply (bind_Q _ _ X _ tt (sd_blocks d0 (blk_remove b bs))).
        { unfold modify. apply dspecL_modify. intros d s mo [-> [HQ HC]]. split; [reflexivity|].
          split; [rewrite d_blocks_sd, sd_blocks_blocks; reflexivity|]. split; [| exact HC]. unfold QD. rewrite held_blocks, <- app_assoc. exact HQ. }
        apply IH; [exact Hl| exact Hd|].
        destruct HT as (TS & TC & TB). split; [apply sizes_remove; exact TS|].
        pose proof (length_remove b bs). pose proof (n63X_remove b bs (p, n) HL). lia.
  Qed.

  (** THE L-LOGIC ATOM of a zmodel entry point under the logging hooks, given its run from the D-state's schedule *)
  Theorem zliftD_L : forall {A} X d0 (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (a : A) (g : zghost),
    m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
    Forall req_okT (zg_log g) -> dinv d0 -> lib_transient (nZA (zg_log g)) (d_blocks d0) ->
    dspecL (atQ X d0) (zliftD raw_malloc raw_free req garb m)
           (fun a' d s mo => a' = a /\ (exists ps, length ps = nZA (zg_log g) /\ d = zapply (rev (zg_log g)) ps (zg_tick g) d0) /\ QC X d s mo).
  Proof.
    intros A X d0 req garb m a g Hm Hok Hd HT. unfold zliftD.
    eapply bind_Q; [apply getD_Q|]. rewrite Hm.
    eapply dspecL_bind.
    { eapply dspecL_pre; [apply (replayD_L (rev (zg_log g)) X d0 (d_blocks d0)); [apply Forall_rev; exact Hok| exact Hd| rewrite nZA_rev; exact HT]|].
      intros d s mo [-> HQ]. split; [symmetry; apply sd_blocks_same| exact HQ]. }
    intros []. cbv beta. apply dspecL_pointwise. intros d1 s1 mo1 (ps & Hlen & -> & HQ1).
    eapply dspecL_pre with (P := atQ X (sd_blocks d0 (rapply (rev (zg_log g)) ps (d_blocks d0)))); [| intros d s mo (-> & -> & ->); split; [reflexivity| exact HQ1]].
    eapply bind_Q; [apply modify_Q; rewrite !held_blocks; destruct d0; reflexivity|].
    eapply dspecL_post; [apply ret_Q|]. intros a' d s mo (-> & -> & HQ). split; [reflexivity|]. split; [| exact HQ].
    exists ps. split; [rewrite Hlen; apply nZA_rev| reflexivity].
  Qed.
End LiftLA.
