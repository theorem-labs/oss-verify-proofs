(*           (ASan row, 7b' piece 3a; trial, union library e1/envuni): side 2's malloc tree is run-level total and
   keeps the kernel agreement for the NEW must-avoid list. AKLc (RESV ++ asec_ranges st) before amalloc gives
   AKLc (RESV ++ asec_ranges st') after it: the primary path adds no secondary range; the large path's new chunk is
   the anonymous map's answer, which the kernel model holds right after the map (DUA/AKl.anon_step), so that one event
   is taken by hand (AStot.STOT_ebind_enode) and the rest of the tree goes through AKl.amembed_stot_A with the longer
   agreement list. The model-level facts are Spec/AsanCtrlProps' (cache_alloc_total and the large path's steps) with a
   postcondition that also tracks the secondary ranges. The class facts (cls_room) are premises here; keeping them is
   the capacity question (                 ). *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad StepB RSim PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA AStot AEvents AKl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Notation STOTA := (STOT (St:=PStateA) nstep (fun R0 => texit (R:=R0) nstep nexit)).

(** amalloc's finishing step and its two branches, named *)
Definition afinish (n : Z) (st1 : astate) (ch : achunk) : AM (astate * option aptr) :=
  let id := a_next st1 in
  let st2 := set_next (N.succ id) (set_live (<[id := ch]> (a_live st1)) st1) in
  match ch with
  | CPrim _ _ => aret (st2, Some id)
  | CSec _ _ _ => poison0 (chunk_user_beg ch) (Z.land n (Z.lnot 7)) (aret (st2, Some id))
  end.

Lemma amalloc_eq : forall atop RESV st n, ((2^40 <? n) || (2^40 <? needed_size n)) = false ->
  amalloc atop RESV st n =
    if is_primary n
    then cache_alloc st (class_id (needed_size n))
           (fun st1 ok => if ok then afinish n st1 (CPrim (class_id (needed_size n)) n) else aret (st1, None))
    else large_alloc atop RESV st n (fun st1 och => match och with Some ch => afinish n st1 ch | None => aret (st1, None) end).
Proof. intros atop RESV st n G. unfold amalloc. rewrite G. reflexivity. Qed.

Definition large_k {R} (atop : Z) (RESV : list (Z * Z)) (st : astate) (n : Z) (k : astate -> option achunk -> AM R)
  : Z -> AM R := fun mb => match large_alloc atop RESV st n k with SVis _ f => f mb | SRet r => SRet r end.

Lemma large_alloc_eq : forall R atop RESV st n (k : astate -> option achunk -> AM R),
  large_alloc atop RESV st n k = SVis (AMmap 0 (sec_map_size n) PROT_RW F_ANON) (large_k atop RESV st n k).
Proof. reflexivity. Qed.

(** the secondary ranges after a new live entry: the entry's own, or ones that were there *)
Lemma asec_insert_incl : forall st0 id ch k,
  incl (asec_ranges (set_next k (set_live (<[id := ch]> (a_live st0)) st0))) (sec_iv ch ++ asec_ranges st0).
Proof.
  intros st0 id ch k iv Hin. unfold asec_ranges, achunks in *. cbn [a_live a_qloc a_qglob set_next set_live] in Hin.
  apply in_flat_map in Hin as (ch' & Hc & Hiv). apply in_app_or in Hc as [Hc|Hc].
  - apply in_map_iff in Hc as ([i x] & E & Hi). cbn [snd] in E. subst ch'.
    apply (proj2 (list_elem_of_In _ _)) in Hi. apply elem_of_map_to_list in Hi. apply lookup_insert_Some in Hi as [[_ <-]|[_ Hi]].
    + apply in_or_app. left. exact Hiv.
    + apply in_or_app. right. apply in_flat_map. exists x. split; [|exact Hiv].
      apply in_or_app. left. apply in_map_iff. exists (i, x). split; [reflexivity|].
      apply (proj1 (list_elem_of_In _ _)). apply elem_of_map_to_list. exact Hi.
  - apply in_or_app. right. apply in_flat_map. exists ch'. split; [apply in_or_app; right; exact Hc| exact Hiv].
Qed.

Section AMallocT. Context {rc : runConstT}.

Lemma AKLc_incl : forall AV1 AV2 mo, incl AV1 AV2 -> AKLc AV2 mo -> AKLc AV1 mo.
Proof using . intros AV1 AV2 mo Hi [Ht Hc]. split; [exact Ht|]. intros lo hi Hin. exact (Hc lo hi (Hi _ Hin)). Qed.

(** the primary path: no secondary range is added *)
Lemma amalloc_prim_total : forall RESV st n, addr_ok st -> 0 <= n -> is_primary n = true ->
  cls_room (get_cls st (class_id (needed_size n))) -> 0 <= c_count (get_cls st (class_id (needed_size n))) ->
  gtotal (RESV ++ asec_ranges st) ATOP (fun r => snd r <> None /\ incl (asec_ranges (fst r)) (asec_ranges st))
    (cache_alloc st (class_id (needed_size n))
       (fun st1 ok => if ok then afinish n st1 (CPrim (class_id (needed_size n)) n) else aret (st1, None))) 2.
Proof using .
  intros RESV st n Hao Hn Hp Hroom Hcnt.
  pose proof (primary_class_facts n Hn Hp) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & F4 & F5 & F6).
  assert (HAT : ALLOC_TOP_MIN <= ATOP <= 2^47) by (pose proof ATOP_lo; pose proof ATOP_hi; unfold ALLOC_TOP_MIN; lia).
  change 2%nat with (2 + 0)%nat.
  apply cache_alloc_total; [exact HAT| exact Hao| lia| lia| lia| lia| exact Hroom| exact Hcnt|].
  intros st1 r' Hst1 _ _. cbv beta iota. unfold afinish. cbv zeta iota. unfold aret. cbn [gtotal fst snd].
  split; [congruence|]. eapply incl_tran; [apply asec_insert_incl|]. cbn [sec_iv app].
  destruct Hst1 as [-> | ->]; [apply incl_refl|]. unfold init_cache. destruct (a_cinit st); apply incl_refl.
Qed.

(** the large path after a good answer mb of its anonymous map: the one secondary range added is mb's *)
Lemma large_cont_total : forall RESV st n mb, addr_ok st -> sec_room st ->
  good_answer (RESV ++ asec_ranges st) ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) mb ->
  gtotal (RESV ++ asec_ranges st) ATOP
    (fun r => snd r <> None /\ incl (asec_ranges (fst r)) ((mb, mb + sec_map_size n) :: asec_ranges st))
    (large_k ATOP RESV st n (fun st1 och => match och with Some ch => afinish n st1 ch | None => aret (st1, None) end) mb) 1.
Proof using .
  intros RESV st n mb Hao (Hr0 & Hr1) Hg.
  cbn [good_answer Z.eqb] in Hg. destruct Hg as (Hok & Herr & Hav).
  unfold large_k, large_alloc, ev. cbv beta iota zeta. rewrite Hok, Herr, Hav. cbn [negb].
  assert (FIN : forall st1, asec_ranges st1 = asec_ranges st ->
            gtotal (RESV ++ asec_ranges st) ATOP
              (fun r => snd r <> None /\ incl (asec_ranges (fst r)) ((mb, mb + sec_map_size n) :: asec_ranges st))
              (afinish n st1 (CSec mb (sec_map_size n) n)) 0).
  { intros st1 E1. unfold afinish, poison0, aret. cbv zeta iota. cbn [gtotal fst snd].
    split; [congruence|]. eapply incl_tran; [apply asec_insert_incl|]. cbn [sec_iv app]. rewrite E1. apply incl_refl. }
  destruct (Z.eqb_spec (a_nsec st) (a_nres st)); cbv beta iota.
  - destruct (Z.ltb_spec K_PTRARR_RESERVE (8 * (a_nres st + K_CHUNKS_BLOCK))); [lia|]. cbv beta iota.
    apply gtotal_vis.
    + apply good_fixed_exists. unfold addr_ok, K_PTRARR_RESERVE, K_CHUNKS_BLOCK, TWO64 in *. lia.
    + intros r Hr. apply fixed_addr_nonzero_good in Hr; [|unfold addr_ok, K_PTRARR_RESERVE, K_CHUNKS_BLOCK in *; lia].
      destruct Hr as [-> Herr2]. rewrite fixed_answer_ok_self, Herr2. cbn [negb]. apply FIN. reflexivity.
  - apply gtotal_mono with (n := 0%nat)
      (P := fun r => snd r <> None /\ incl (asec_ranges (fst r)) ((mb, mb + sec_map_size n) :: asec_ranges st));
      [auto| lia| apply FIN; reflexivity].
Qed.

(** side 2's malloc tree: total under the guard, Some, and the kernel agreement for the new must-avoid list *)
Theorem amalloc_STOT : forall RESV st n s mo,
  addr_ok st -> 0 <= n <= 2^32 ->
  (forall c, cls_room (get_cls st c) /\ 0 <= c_count (get_cls st c)) -> sec_room st ->
  AKLc (RESV ++ asec_ranges st) mo ->
  tglob nstep PhiPA (amembed (amalloc ATOP RESV st n) s) mo ->
  STOTA (amembed (amalloc ATOP RESV st n) s) mo
        (fun r s' mo' => snd r <> None /\ s' = s /\ AKLc (RESV ++ asec_ranges (fst r)) mo').
Proof using .
  intros RESV st n s mo Hao Hn Hcls Hsr HK HT.
  assert (Hns : needed_size n <= 2^40).
  { unfold needed_size, needed0, rounded_size. pose proof (rup_le (Z.max n 8) 8 ltac:(lia)).
    pose proof (rz_log_range n) as Hrl. pose proof (rz_size_nonneg n).
    assert (rz_size n <= 2048).
    { unfold rz_size. rewrite Z.shiftl_mul_pow2 by lia. change 2048 with (16 * 2^7).
      apply Z.mul_le_mono_nonneg_l; [lia|apply Z.pow_le_mono_r; lia]. }
    destruct (is_primary n); lia. }
  assert (G0 : ((2^40 <? n) || (2^40 <? needed_size n)) = false) by (apply Bool.orb_false_iff; split; apply Z.ltb_ge; lia).
  assert (TE0 : tevents EV_A (amalloc ATOP RESV st n)).
  { apply amalloc_ev; [lia| unfold addr_ok in Hao; lia| unfold addr_ok, sec_room in *; lia|].
    intros c. destruct (Hcls c) as [(R1 & _ & _ & R4 & _) _]. lia. }
  rewrite (amalloc_eq ATOP RESV st n G0) in HT, TE0 |- *.
  revert HT TE0. destruct (is_primary n) eqn:Hp; intros HT TE0.
  - destruct (Hcls (class_id (needed_size n))) as [Hroom Hcnt].
    eapply STOT_mono.
    + exact (amembed_stot_A _ _ _ _ 2 s mo (incl_refl _) HK TE0 (amalloc_prim_total RESV st n Hao ltac:(lia) Hp Hroom Hcnt) HT).
    + intros r s' mo' ((Hne & Hinc) & -> & HK'). split; [exact Hne|]. split; [reflexivity|].
      eapply AKLc_incl; [|exact HK']. apply incl_app; [apply incl_appl, incl_refl| apply incl_appr, Hinc].
  - assert (Hms : 0 < sec_map_size n < 2^63).
    { assert (65536 < needed_size n).
      { unfold needed_size. rewrite Hp. unfold is_primary, K_MAX_SIZE in Hp. apply Z.leb_gt in Hp.
        pose proof (rz_size_nonneg n). lia. }
      pose proof (rup_ge (needed_size n) PG ltac:(unfold PG; lia)). pose proof (rup_le (needed_size n) PG ltac:(unfold PG; lia)).
      unfold sec_map_size, PG in *. lia. }
    rewrite large_alloc_eq in HT, TE0 |- *. cbn [tevents] in TE0. destruct TE0 as [_ TEk].
    cbn [amembed aev_tree] in HT |- *.
    pose proof HT as HT0. unfold ebind, enode in HT0. cbn [tglob ITree.bind] in HT0. destruct HT0 as [Hphi HTk].
    set (AV := RESV ++ asec_ranges st) in *.
    apply (STOT_ebind_enode _ _ _ mo (fun a mo' => good_answer AV ATOP (AMmap 0 (sec_map_size n) PROT_RW F_ANON) a
             /\ AKLc (AV ++ [(a, a + sec_map_size n)]) mo'
             /\ tglob nstep PhiPA (amembed (large_k ATOP RESV st n
                   (fun st1 och => match och with Some ch => afinish n st1 ch | None => aret (st1, None) end) a) s) mo')).
    + intros rsp mo' evs Hs.
      destruct (anon_step AV AV (sec_map_size n) mo rsp mo' evs (incl_refl _) Hms HK (proj2 (proj2 (proj2 Hphi))) Hs)
        as (-> & a & Ha & Hg & HK').
      split; [reflexivity|]. exists a. split; [exact Ha|]. split; [exact Hg|]. split; [exact HK'|].
      specialize (HTk _ _ _ Hs). rewrite Ha in HTk. cbn [ITree.bind] in HTk. exact HTk.
    + intros code mo' Hx. cbn in Hx. exact Hx.
    + destruct Hphi as (_ & _ & Hs & _). apply nstep_progress_mmap; [exact Hs| vm_compute; reflexivity].
    + intros a mo' (Hg & HK' & HT'). eapply STOT_mono.
      * exact (amembed_stot_A AV (AV ++ [(a, a + sec_map_size n)]) _ _ 1 s mo' ltac:(apply incl_appl, incl_refl) HK' (TEk a)
                 (large_cont_total RESV st n a Hao Hsr Hg) HT').
      * intros r s' mo1 ((Hne & Hinc) & -> & HK1). split; [exact Hne|]. split; [reflexivity|].
        eapply AKLc_incl; [|exact HK1]. intros iv Hiv. apply in_app_or in Hiv as [Hiv|Hiv].
        -- apply in_or_app. left. apply in_or_app. left. exact Hiv.
        -- apply Hinc in Hiv as [<-|Hiv]; [apply in_or_app; right; left; reflexivity|].
           apply in_or_app. left. apply in_or_app. right. exact Hiv.
Qed.

(** side 2's malloc action (ModelA.amallocD): total under the guard, returns Some, stdout untouched, and the kernel
    agreement for the new must-avoid list (the capacity facts stay premises:                  ) *)
Theorem amallocD_tot : forall RESV n s mo,
  addr_ok (psa_m s) -> 0 <= n <= 2^32 ->
  (forall c, cls_room (get_cls (psa_m s) c) /\ 0 <= c_count (get_cls (psa_m s) c)) -> sec_room (psa_m s) ->
  AKLc (RESV ++ asec_ranges (psa_m s)) mo ->
  tglob nstep PhiPA (amallocD RESV n s) mo ->
  STOTA (amallocD RESV n s) mo
        (fun r s' mo' => exists p, r = Some p /\ psa_so s' = psa_so s /\ AKLc (RESV ++ asec_ranges (psa_m s')) mo').
Proof using .
  intros RESV n s mo Hao Hn Hcls Hsr HK HT.
  unfold amallocD in HT |- *. unfold mbind at 1 in HT. unfold mbind at 1. unfold mget in HT |- *.
  cbn [ebind ITree.bind fst snd] in HT |- *.
  pose proof (tglob_ebind_l nstep PhiPA _ _ _ HT) as HTm.
  eapply STOT_bind; [exact (amalloc_STOT RESV (psa_m s) n s mo Hao Hn Hcls Hsr HK HTm)|].
  intros [st' r] s' mo' (Hne & -> & HK'). destruct r as [p|]; [|cbn in Hne; congruence].
  cbv beta iota. unfold mbind, mupd. cbn [ebind ITree.bind fst snd].
  eapply STOT_mono; [apply STOT_ret|]. intros a s2 mo2 (-> & -> & ->).
  exists p. split; [reflexivity|]. split; [reflexivity|]. exact HK'.
Qed.
End AMallocT.
