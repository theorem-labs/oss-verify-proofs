(*                (J3 (b),           ): DUA/OwnA.afreeD_STOT_stmt (OwnA r4,          's j3r4), on          NEW.
   - [aev_ok_frame]: an allocator event on a memory node keeps the frame (vm_only from the action's start, minv, not
     halted) along with any agreement it keeps; [EV_F_mem]: free's events are memory nodes.
   - [afreeD_totK_x]: mmap-port's AFreeKT.afreeD_totK on        's afree_total_x, with the frame and the allocator
     facts OWN_A needs in its post.
   - [live_cmem_le]: the live chunks' class memory is at most the owned blocks' prim_sizesA; [alloc_cap_step]: a step
     that moves each class by a carve at most keeps alloc_capA under caps_okA.
   - [afreeD_STOT]: (b) at OWN_A. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad StepB RSim PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA AStot AEvents AKl AFreeK AFreeKE AFreeKT OwnA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** sums                                                                                                           *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Definition zsum {A} (f : A -> Z) (l : list A) : Z := fold_right (fun x acc => f x + acc) 0 l.

Lemma zsum_app : forall {A} (f : A -> Z) l1 l2, zsum f (l1 ++ l2) = zsum f l1 + zsum f l2.
Proof.
  intros A f l1 l2. induction l1 as [|x l1 IH]; cbn [app]; unfold zsum in *; cbn [fold_right]; [lia|].
  rewrite IH. lia.
Qed.

Lemma zsum_nonneg : forall {A} (f : A -> Z) l, (forall x, In x l -> 0 <= f x) -> 0 <= zsum f l.
Proof.
  intros A f l HP. induction l as [|x l IH]; unfold zsum in *; cbn [fold_right]; [lia|].
  assert (0 <= f x) by (apply HP; left; reflexivity).
  assert (0 <= fold_right (fun x acc => f x + acc) 0 l) by (apply IH; intros y Hy; apply HP; right; exact Hy). lia.
Qed.

(** a duplicate-free sublist of nonnegative weights weighs no more than the list *)
Lemma zsum_incl_le : forall {A} (f : A -> Z) (L X : list A), List.NoDup L -> incl L X -> (forall x, In x X -> 0 <= f x) ->
  zsum f L <= zsum f X.
Proof.
  intros A f L. induction L as [|a L IH]; intros X HN HI HP.
  - unfold zsum at 1. cbn [fold_right]. apply zsum_nonneg. exact HP.
  - apply List.NoDup_cons_iff in HN as [NI HN].
    destruct (in_split a X (HI a (or_introl eq_refl))) as (X1 & X2 & ->).
    assert (HI' : incl L (X1 ++ X2)).
    { intros y Hy. assert (y <> a) by (intros ->; exact (NI Hy)).
      pose proof (HI y (or_intror Hy)) as Hy'. apply in_app_or in Hy' as [Hy'|[E|Hy']].
      - apply in_or_app. left. exact Hy'.
      - congruence.
      - apply in_or_app. right. exact Hy'. }
    assert (HP' : forall x, In x (X1 ++ X2) -> 0 <= f x).
    { intros x Hx. apply HP. apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; right; exact Hx]. }
    pose proof (IH (X1 ++ X2) HN HI' HP') as LE.
    rewrite zsum_app in LE |- *. unfold zsum in *. cbn [fold_right]. lia.
Qed.

Lemma zsum_const : forall {A} (f : A -> Z) l k, (forall x, In x l -> f x = k) -> zsum f l = Z.of_nat (length l) * k.
Proof.
  intros A f l k H. induction l as [|x l IH]; unfold zsum in *; cbn [fold_right length]; [lia|].
  rewrite IH by (intros y Hy; apply H; right; exact Hy). rewrite (H x (or_introl eq_refl)). lia.
Qed.

Lemma nodup_map_filter : forall {A B} (f : A -> B) (P : A -> bool) l,
  List.NoDup (map f l) -> List.NoDup (map f (List.filter P l)).
Proof.
  intros A B f P l. induction l as [|x l IH]; intros HN; [constructor|].
  cbn [map] in HN. apply List.NoDup_cons_iff in HN as [NI HN]. cbn [List.filter].
  destruct (P x); [|exact (IH HN)]. cbn [map]. constructor; [|exact (IH HN)].
  intros Hin. apply NI. apply in_map_iff in Hin as (y & Ey & Hy). apply in_map_iff. exists y. split; [exact Ey|].
  apply List.filter_In in Hy as [Hy _]. exact Hy.
Qed.

Lemma nprim_filter : forall c (ml : list (N * achunk)),
  nprim c (map snd ml) = Z.of_nat (length (List.filter (fun x => cprim c (snd x)) ml)).
Proof.
  intros c ml. induction ml as [|x ml IH]; [reflexivity|]. cbn [map List.filter]. rewrite nprim_cons, IH.
  destruct (cprim c (snd x)); cbn [length]; lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the capacity under caps_okA                                                                                   *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma size_of_class_le : forall c, 1 <= c <= 31 -> size_of_class c <= K_MAX_SIZE.
Proof.
  intros c Hc. assert (H : forallb (fun c => size_of_class c <=? K_MAX_SIZE) (zseq 1 31) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Z.leb_le. apply H. apply zseq_spec. lia.
Qed.

Lemma prim_bytes_nonneg : forall m, 0 <= m -> 0 <= prim_bytes m.
Proof.
  intros m Hm. unfold prim_bytes. destruct (is_primary m) eqn:Hp; [|lia].
  pose proof (primary_class_facts m Hm Hp) as F. cbv zeta in F. destruct F as (_ & _ & F3 & _). lia.
Qed.

Lemma live_wf : forall st p ch, Forall achunk_wf (achunks st) -> (a_live st) !! p = Some ch -> achunk_wf ch.
Proof.
  intros st p ch HW Hl. rewrite Forall_forall in HW. apply HW. unfold achunks. apply in_or_app. left.
  apply in_map_iff. exists (p, ch). split; [reflexivity|]. apply list_elem_of_In. apply elem_of_map_to_list. exact Hl.
Qed.

(** the live chunks of class c take at most the owned blocks' class bytes *)
Lemma live_cmem_le : forall (st : astate) (X : list (aptr * Z)) c,
  (forall p ch, (a_live st) !! p = Some ch -> In (p, chunk_size ch) X) ->
  Forall achunk_wf (map snd (map_to_list (a_live st))) ->
  (forall x, In x X -> 0 <= prim_bytes (snd x)) ->
  nprim c (map snd (map_to_list (a_live st))) * size_of_class c <= prim_sizesA X.
Proof.
  intros st X c HO HW HP.
  set (ml := map_to_list (a_live st)) in *.
  set (FL := List.filter (fun x => cprim c (snd x)) ml).
  set (L := map (fun x => (fst x, chunk_size (snd x))) FL).
  assert (KEYS : List.NoDup (map fst ml)) by (subst ml; apply NoDup_ListNoDup; apply NoDup_fst_map_to_list).
  assert (INM : forall x, In x ml -> (a_live st) !! (fst x) = Some (snd x)).
  { intros [k v] Hx. subst ml. cbn [fst snd]. apply elem_of_map_to_list. apply list_elem_of_In. exact Hx. }
  assert (NDL : List.NoDup L).
  { apply (List.NoDup_map_inv fst). subst L. rewrite map_map. exact (nodup_map_filter fst _ ml KEYS). }
  assert (INC : incl L X).
  { intros y Hy. subst L. apply in_map_iff in Hy as (x & <- & Hx). subst FL. apply List.filter_In in Hx as [Hx _].
    apply HO. apply INM. exact Hx. }
  assert (SUM : zsum (fun b => prim_bytes (snd b)) L = Z.of_nat (length L) * size_of_class c).
  { apply zsum_const. intros y Hy. subst L. apply in_map_iff in Hy as (x & <- & Hx). subst FL.
    apply List.filter_In in Hx as [Hx Hc].
    assert (Wx : achunk_wf (snd x)) by (rewrite Forall_forall in HW; apply HW; apply in_map; exact Hx).
    destruct x as [k [c' m|mb ms m]]; cbn [snd cprim] in Hc, Wx |- *; [|discriminate].
    apply Z.eqb_eq in Hc. subst c'. destruct Wx as (_ & Hp & Ec). cbn [chunk_size].
    unfold prim_bytes. rewrite Hp, <- Ec. reflexivity. }
  assert (LEN : Z.of_nat (length L) = nprim c (map snd ml)).
  { subst L. rewrite length_map. rewrite nprim_filter. reflexivity. }
  rewrite <- LEN, <- SUM. exact (zsum_incl_le (fun b => prim_bytes (snd b)) L X NDL INC HP).
Qed.

(** a step that moves each class by a carve at most keeps alloc_capA: the carve's base is the held class memory,
    the live part under PRIM_CAP and the quarantine's under 29 / 8 of its bytes *)
Lemma alloc_cap_step : forall PRIM_CAP ALLOC_CAP CNT_CAP (st st' : astate) (X : list (aptr * Z)),
  caps_okA PRIM_CAP ALLOC_CAP CNT_CAP -> akeep st -> qshape st -> Forall achunk_wf (achunks st) ->
  alloc_capA ALLOC_CAP st ->
  (forall p ch, (a_live st) !! p = Some ch -> In (p, chunk_size ch) X) ->
  (forall x, In x X -> 0 <= prim_bytes (snd x)) -> prim_sizesA X <= PRIM_CAP ->
  (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls st' c)) ->
  alloc_capA ALLOC_CAP st'.
Proof.
  intros PRIM_CAP ALLOC_CAP CNT_CAP st st' X HC HK HS HW HA HO HP HX CV c Hc.
  destruct HK as (Hao & Hwf & Hq & Hcap & Hfr).
  destruct Hcap as (_ & _ & _ & A4). destruct (A4 c Hc) as (C1 & _ & _).
  destruct (HA c Hc) as (H1 & H2). destruct (CV c Hc) as (V1 & V2).
  destruct HC as (K0 & K1 & K2 & _).
  unfold achunks in HW. apply Forall_app in HW as [HWl HWq].
  pose proof (live_cmem_le st X c HO HWl HP) as LV.
  destruct (qmem_state st c Hq HS HWq) as [QV _].
  rewrite held_split in C1.
  pose proof (size_of_class_le c Hc) as SZ. pose proof (size_of_class_ge32 c Hc) as SG.
  unfold Q_MAX, Q_CACHE, K_MAX_SIZE, K_USER_MAP in *.
  split; lia.
Qed.

Lemma cls_room_of_cap : forall PRIM_CAP ALLOC_CAP CNT_CAP st c,
  akeep st -> alloc_capA ALLOC_CAP st -> caps_okA PRIM_CAP ALLOC_CAP CNT_CAP -> 1 <= c <= 31 -> cls_room (get_cls st c).
Proof.
  intros PRIM_CAP ALLOC_CAP CNT_CAP st c (Hao & Hwf & Hq & Hcap & Hfr) HA HC Hc.
  destruct Hwf as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (F1 & F2 & F3 & F4 & F5 & F6).
  destruct Hcap as (_ & _ & _ & A4). destruct (A4 c Hc) as (C1 & C2 & C3).
  destruct (HA c Hc) as (H1 & H2). destruct HC as (K0 & K1 & K2 & _).
  pose proof (size_of_class_ge32 c Hc) as S32.
  assert (Hh : 0 <= held st [] 0 c).
  { unfold held, nprim, nbat. destruct (c =? K_BATCH_CLASS); lia. }
  set (nf := c_num_freed (get_cls st c)) in *. set (sz := size_of_class c) in *.
  set (cn := c_count (get_cls st c)) in *. set (hd := held st [] 0 c) in *.
  assert (B1 : nf * sz <= (nf + cn + hd) * sz) by nia.
  assert (B2 : nf * 32 <= nf * sz) by nia.
  unfold cls_room. unfold K_USER_MAP, UWIN, K_FREEARR_MAX, K_FREEARR_MAP, Q_MAX, Q_CACHE, K_MAX_SIZE in *.
  lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the frame of an allocator action                                                                               *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Section AFreeOwnS. Context {rc : runConstT}.

Definition AKLf (AKL : Model -> Prop) (mo0 mo : Model) : Prop := AKL mo /\ vm_only mo0 mo /\ minv (ModelX.strip mo) /\ m_halted mo = None.

Lemma aev_ok_frame : forall AV AKL mo0 e,
  (forall n dec, aev_tree ATOP e = enode n dec -> mem_node n) -> aev_ok AV AKL e -> aev_ok AV (AKLf AKL mo0) e.
Proof.
  intros AV AKL mo0 e Hm Hok n dec Hn Hg mo (HK & Hv & Hmi & Hh) Hphi.
  destruct (Hok n dec Hn Hg mo HK Hphi) as (H1 & H2 & H3). split; [|split; [exact H2| exact H3]].
  intros rsp mo' evs Hst. destruct (H1 rsp mo' evs Hst) as (Hev & a & Hd & Hga & HK').
  (*            f9 (lps         ): nstep_mm_vm_only now asks a non-NORESERVE mmap and no madvise; the NORESERVE
     test comes from the node's safety in PhiPA (mmap_safe_b refuses NORESERVE first).                        the
     madvise node keeps vm_only by AFreeK.nstep_madvise_vm_only (team-lead's madvise ruling: no Lib/Nodes.nsafe False) *)
  assert (Hv' : vm_only mo mo').
  { pose proof (Hm n dec Hn) as Hmn. destruct Hphi as (_ & _ & Hs & _).
    destruct n; cbn [mem_node] in Hmn; try contradiction;
      try (exact (AFreeK.nstep_madvise_vm_only _ _ _ _ _ _ _ Hst));
      refine (proj1 (nstep_mm_vm_only _ mo rsp mo' evs _ Hst)); try exact I;
      try exact Hmn;   (*                 item 2: NMmap's non-NORESERVE flags from mem_node *)
      cbn [nsafe] in Hs;
      first [ (destruct Hs as [Hs _]; apply andb_prop in Hs as [Hs _]; apply negb_true_iff in Hs; exact Hs)
            | destruct Hs ]. }
  destruct (minv_strip_vm_only mo mo' Hmi Hv') as [Hmi' Hh0].
  assert (Hh' : m_halted mo' = None) by (rewrite Hh0; exact Hh).
  split; [exact Hev|]. exists a. split; [exact Hd|]. split; [exact Hga|].
  split; [exact HK'|]. split; [exact (vm_only_trans _ _ _ Hv Hv')|]. split; [exact Hmi'| exact Hh'].
Qed.

Lemma EV_F_mem : forall FV e, EV_F FV e -> forall n dec, aev_tree ATOP e = enode n dec -> mem_node n.
Proof.
  intros FV e He n dec Hn.
  destruct e as [t|b|ad l p f|ad l|ad l p|ad l adv|w]; cbn [aev_tree] in Hn.
  - destruct He as [He|He]; cbn in He; contradiction.
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - apply enode_inj in Hn as [<- _]. first [exact I | (cbn [EV_F EV_A] in He;
      destruct He as [(_ & _ & [(_ & ->)|(_ & ->)])|[]]; vm_compute; reflexivity)].
  - unfold enode in Hn. discriminate.
Qed.

(** side 2's free of a live block, with the frame and the allocator facts *)
Theorem afreeD_totK_x : forall RESV p s mo ch,
  akeep (psa_m s) -> qshape (psa_m s) -> sec_ok RESV (psa_m s) -> (a_live (psa_m s)) !! p = Some ch ->
  0 <= chunk_size ch <= Q_MAX -> cls_room (get_cls (psa_m s) K_BATCH_CLASS) ->
  AKLw (RESV ++ asec_ranges (psa_m s)) mo -> minv (ModelX.strip mo) -> m_halted mo = None ->
  tglob nstep PhiPA (afreeD p s) mo ->
  STOTA (afreeD p s) mo (fun _ s' mo' => psa_so s' = psa_so s /\ akeep (psa_m s') /\ qshape (psa_m s')
     /\ sec_ok RESV (psa_m s') /\ AKLw (RESV ++ asec_ranges (psa_m s')) mo'
     /\ a_live (psa_m s') = delete p (a_live (psa_m s)) /\ incl (achunks (psa_m s')) (achunks (psa_m s))
     /\ (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls (psa_m s) c) (get_cls (psa_m s') c))
     /\ a_nres (psa_m s') = a_nres (psa_m s)
     /\ vm_only mo mo' /\ minv (ModelX.strip mo') /\ m_halted mo' = None).
Proof.
  intros RESV p s mo ch HK HQS Hsec Hlive Hn Hroom HKL Hmi Hh HT.
  set (st := psa_m s) in *.
  set (FV := RESV ++ asec_ranges (afree_qs st p)).
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  pose proof (afree_qs_perm st p ch Hq Hlive (proj1 Hn)) as PQ.
  assert (PR : Permutation (asec_ranges st) (asec_ranges (afree_qs st p) ++ flat_map sec_iv (rec_chunks st p))).
  { unfold asec_ranges at 1 2. rewrite <- flat_map_app. apply flat_map_perm. exact PQ. }
  pose proof Hsec as (S1 & S2 & S3).
  pose proof (FOP_perm _ _ PR S2) as S2'.
  assert (INI : forall x, In x (asec_ranges (afree_qs st p)) -> In x (asec_ranges st)).
  { intros x Hx. apply (Permutation_in x (Permutation_sym PR)). apply in_or_app. left. exact Hx. }
  assert (CUR : Forall (CUF FV) (rec_chunks st p)).
  { rewrite Forall_forall. intros x Hx. assert (Hx0 : In x (achunks st)).
    { apply (Permutation_in x (Permutation_sym PQ)). apply in_or_app. right. exact Hx. }
    destruct x as [c n0|mb ms n0]; cbn [CUF].
    - destruct Hcap as (A1 & _). rewrite app_nil_r in A1. rewrite Forall_forall in A1. exact (A1 _ Hx0).
    - assert (HR : In (mb, mb + ms) (flat_map sec_iv (rec_chunks st p))) by (apply in_flat_map; exists (CSec mb ms n0); split; [exact Hx| left; reflexivity]).
      assert (HR0 : In (mb, mb + ms) (asec_ranges st)) by (apply (Permutation_in _ (Permutation_sym PR)); apply in_or_app; right; exact HR).
      rewrite Forall_forall in S1, S3. pose proof (S1 _ HR0) as (W1 & W2 & W3 & W4 & W5). cbn [fst snd] in W1, W2, W3, W4, W5.
      split; [lia|]. split; [exact W2|]. split; [lia|]. split; [replace ms with (mb + ms - mb) by lia; exact W4|]. split; [exact W5|].
      apply Forall_app. split.
      + rewrite Forall_forall. intros iv Hiv. pose proof (S3 _ HR0) as SR. rewrite Forall_forall in SR. specialize (SR iv Hiv).
        unfold ivd in SR. cbn [fst snd] in SR. lia.
      + rewrite Forall_forall. intros iv Hiv. pose proof (FOP_app_cross _ _ S2' iv (mb, mb + ms) Hiv HR) as D.
        unfold ivd in D. cbn [fst snd] in D. lia. }
  assert (GEV : gevents FV (EV_F FV) (afree st (Some p))).
  { refine (afree_gev FV (EV_F FV) (EV_A_F FV) (CUF FV) _ _ _ st p ch _ Hlive _).
    - intros c n0 H. exact H.
    - intros mb ms n0 H. right. exact H.
    - intros a l adv. right. exact I.
    - destruct Hao as [A1 _]. split; [lia|]. intros c Hc. destruct Hwf as (_ & _ & _ & _ & _ & W6).
      destruct (W6 c Hc) as (F1 & _ & F3 & _). lia.
    - cbv zeta. intros QC OV. unfold rec_chunks in CUR. rewrite Hlive in CUR. cbv zeta in CUR.
      rewrite (proj2 (Z.ltb_lt _ _) QC), (proj2 (Z.ltb_lt _ _) OV) in CUR. exact CUR. }
  destruct (afree_total_x FV ATOP st p ch Hao Hwf Hq Hcap Hlive Hn Hroom) as [m Htot].
  assert (HK0 : AKLf (AKLw FV) mo mo).
  { split; [eapply AKLw_incl; [|exact HKL]; apply incl_app; [apply incl_appl, incl_refl| apply incl_appr; exact INI]|].
    split; [apply vm_only_refl|]. split; [exact Hmi| exact Hh]. }
  unfold afreeD in HT |- *. unfold mbind at 1 in HT. unfold mbind at 1. unfold mget in HT |- *.
  cbn [ebind ITree.bind fst snd] in HT |- *.
  pose proof (tglob_ebind_l nstep PhiPA _ _ _ HT) as HTm.
  eapply STOT_bind.
  - exact (amembed_stot_g FV (AKLf (AKLw FV) mo) (EV_F FV)
             (fun e He => aev_ok_frame FV (AKLw FV) mo e (EV_F_mem FV e He) (aev_ok_EVF FV e He))
             _ _ m s mo HK0 GEV Htot HTm).
  - intros st' s' mo' (HP & -> & (HK' & Hv' & Hmi' & Hh')). cbv beta.
    change (mupd (set_ma st') s) with (mret tt (set_ma st' s)).
    eapply STOT_mono; [apply STOT_ret|]. intros a s2 mo2 (-> & -> & ->).
    destruct HP as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9) & CV & NR).
    assert (AC : achunks st' = achunks (afree_qs st p)).
    { unfold achunks. rewrite P7, P8, P9, (live_afree_qs st p ch Hlive). reflexivity. }
    assert (AR : asec_ranges st' = asec_ranges (afree_qs st p)) by (unfold asec_ranges; rewrite AC; reflexivity).
    cbn [psa_so psa_m set_ma]. split; [reflexivity|].
    split.
    { split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
      intros i c H. rewrite P6. rewrite P7 in H. apply lookup_delete_Some in H as [_ H]. exact (Hfr i c H). }
    split; [apply (qshape_queues (afree_qs st p)); [exact P8| exact P9| apply qshape_afree_qs; exact HQS]|].
    split.
    { unfold sec_ok. rewrite AR. split; [|split].
      - rewrite Forall_forall in S1 |- *. intros x Hx. apply S1. apply INI. exact Hx.
      - exact (FOP_app_l _ _ S2').
      - rewrite Forall_forall in S3 |- *. intros x Hx. apply S3. apply INI. exact Hx. }
    split; [rewrite AR; exact HK'|].
    split; [exact P7|]. split; [exact P5|]. split; [exact CV|]. split; [exact NR|].
    split; [exact Hv'|]. split; [exact Hmi'| exact Hh'].
Qed.

(** (b): free of an owned block at OWN_A *)
Theorem afreeD_STOT : forall RESV PRIM_CAP ALLOC_CAP CNT_CAP, afreeD_STOT_stmt RESV PRIM_CAP ALLOC_CAP CNT_CAP.
Proof.
  intros RESV PRIM_CAP ALLOC_CAP CNT_CAP X p n s mo HC HO HT.
  destruct HO as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14).
  destruct (O11 p n (or_introl eq_refl)) as (ch & Hlive & Hsz).
  pose proof (live_wf _ _ _ O3 Hlive) as Wch.
  assert (Hn0 : 0 <= chunk_size ch <= Q_MAX).
  { destruct Wch as (W1 & _). rewrite Forall_forall in O14. pose proof (O14 (p, n) (or_introl eq_refl)) as Q.
    cbn [snd] in Q. lia. }
  pose proof (cls_room_of_cap PRIM_CAP ALLOC_CAP CNT_CAP (psa_m s) K_BATCH_CLASS O1 O4 HC ltac:(unfold K_BATCH_CLASS; lia))
    as Hroom.
  assert (HP : forall x, In x ((p, n) :: X) -> 0 <= prim_bytes (snd x)).
  { intros [q m] Hx. cbn [snd]. destruct (O11 q m Hx) as (chq & Lq & Sq). apply prim_bytes_nonneg.
    destruct (live_wf _ _ _ O3 Lq) as (Wq & _). lia. }
  assert (NDp : ~ In p (map fst X)).
  { cbn [map] in O13. apply List.NoDup_cons_iff in O13 as [NI _]. exact NI. }
  eapply STOT_mono; [exact (afreeD_totK_x RESV p s mo ch O1 O2 O8 Hlive Hn0 Hroom O7 O9 O10 HT)|].
  intros u s' mo' (E1 & K1 & QS1 & SO1 & KL1 & L1 & INC1 & CV1 & NR1 & V1 & MI1 & H1).
  destruct (vm_only_tables mo mo' V1) as [F1 F2].
  split; [|split; [exact E1| split; [exact F1| exact F2]]].
  split; [exact K1|]. split; [exact QS1|].
  split; [rewrite Forall_forall in O3 |- *; intros x Hx; apply O3; apply INC1; exact Hx|].
  split; [exact (alloc_cap_step PRIM_CAP ALLOC_CAP CNT_CAP (psa_m s) (psa_m s') ((p, n) :: X) HC O1 O2 O3 O4 O12 HP O6 CV1)|].
  split; [rewrite NR1; exact O5|].
  split.
  { change (prim_sizesA ((p, n) :: X)) with (prim_bytes n + prim_sizesA X) in O6.
    pose proof (HP (p, n) (or_introl eq_refl)) as Pn. cbn [snd] in Pn. lia. }
  split; [exact KL1|]. split; [exact SO1|]. split; [exact MI1|]. split; [exact H1|].
  split.
  { intros q m Hq. destruct (O11 q m (or_intror Hq)) as (chq & Lq & Sq). exists chq. split; [|exact Sq].
    rewrite L1. rewrite lookup_delete_ne; [exact Lq|]. intros E. subst q. apply NDp. apply in_map_iff.
    exists (p, m). split; [reflexivity| exact Hq]. }
  split.
  { intros q chq Lq. rewrite L1 in Lq. apply lookup_delete_Some in Lq as [NE Lq].
    destruct (O12 q chq Lq) as [E|Hin]; [|exact Hin]. injection E as Ep _. congruence. }
  split.
  { cbn [map] in O13. apply List.NoDup_cons_iff in O13 as [_ O13']. exact O13'. }
  apply Forall_cons_iff in O14 as [_ O14']. exact O14'.
Qed.

End AFreeOwnS.
