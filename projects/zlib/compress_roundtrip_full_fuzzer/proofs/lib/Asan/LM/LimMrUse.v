(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimMrUse —                   (LimMono route (a), piece (iii): the mremap reverse under Inv).  NEW.
    [post_le_charge]: at a page-aligned destination that misses every live mapping but the source, the moved
    post-state's backed use is AT MOST the mark's destination-free charge [Mremap.mremap_move_charge], given only
    [LimInvDefs.Inv] (every vm_maps entry ends at or below 2^64).  lps's own [mremap_move_charge_at_fresh] proves
    EQUALITY and needs three more ledger hypotheses (no protected byte / lazy reservation / materialized page at the
    destination); the reverse transport needs only this inequality, and the three only LOWER the post-state's use:
    [State.vm_resize_backing] cuts the destination out of the lazy ledger and filters its pages out.
    The one place Inv is used: every remnant of the other mappings stays inside its own entry ([AF]), so cutting the
    destination out of the lazy ledger cannot uncover a backed byte of theirs ([rest_eq]).
                       (lps         ): the post-state keeps the ledger with the source RANGE cut ([maps_subtract],
    #2049's [mremap_maps_next]), not the ledger minus the source entry, so the destination premise is stated on that
    ledger, as lps's own [mremap_move_charge_at_fresh] is; the remnants fit by lps's [maps_subtract_fits]. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mremap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.LM.LimInvDefs.
Import ListNotations.
Open Scope Z_scope.

(** cuts applied in two batches *)
Lemma msa_app_cuts : forall C1 C2 l,
  maps_subtract_all l (C1 ++ C2) = maps_subtract_all (maps_subtract_all l C1) C2.
Proof. induction C1 as [|[a n] C1 IH]; intros C2 l; [reflexivity|]. cbn [app maps_subtract_all]. apply IH. Qed.

Lemma length_filter_le : forall {A} (f : A -> bool) l, (length (List.filter f l) <= length l)%nat.
Proof. intros A f l. induction l as [|x l IH]; [cbn; lia|]. cbn [List.filter length]. destruct (f x); cbn [length]; lia. Qed.

Lemma lb_zero : forall C (y s : word), bv_unsigned s = 0 -> live_bytes (maps_subtract_all [(y, s)] C) = 0.
Proof.
  intros C y s Hs. pose proof (live_bytes_maps_subtract_all_le C [(y, s)]) as H.
  pose proof (live_bytes_nonneg (maps_subtract_all [(y, s)] C)). cbn [live_bytes] in H. lia.
Qed.

Lemma lb_zero_iv : forall C (y s : word) lo hi, lo <= hi -> bv_unsigned s = 0 ->
  live_bytes (maps_subtract_all (iv_subtract y s lo hi) C) = 0.
Proof.
  intros C y s lo hi Hlh Hs. pose proof (live_bytes_maps_subtract_all_le C (iv_subtract y s lo hi)) as H.
  pose proof (live_bytes_iv_subtract_le y s lo hi Hlh).
  pose proof (live_bytes_nonneg (maps_subtract_all (iv_subtract y s lo hi) C)). lia.
Qed.

Section Dst.
Variables dl dh : Z.
Hypothesis Hd0 : 0 <= dl.
Hypothesis Hd1 : dl <= dh.
Hypothesis Hdh : dh < two_pow_64.

Definition away (b s : word) : Prop := bv_unsigned b + bv_unsigned s <= dl \/ dh <= bv_unsigned b.
Definition fitw (b s : word) : Prop := bv_unsigned b + bv_unsigned s <= two_pow_64.
Definition AF (l : list (word * word)) : Prop := forall b s, In (b, s) l -> away b s /\ fitw b s.

Lemma AF_msa : forall C l, AF l -> AF (maps_subtract_all l C).
Proof.
  intros C l H b s Hin.
  destruct (maps_subtract_all_within C l b s (fun a sz Ha => proj2 (H a sz Ha)) Hin) as (a & sz & Ha & H1 & H2).
  destruct (H a sz Ha) as [Hw Hf]. unfold away, fitw in *.
  split; [destruct Hw as [Hw|Hw]; [left|right]; lia | lia].
Qed.

Lemma AF_cons : forall y s l, AF ((y, s) :: l) -> away y s /\ fitw y s /\ AF l.
Proof.
  intros y s l H. split; [exact (proj1 (H y s (or_introl eq_refl)))|].
  split; [exact (proj2 (H y s (or_introl eq_refl)))|]. intros b s' Hin. exact (H b s' (or_intror Hin)).
Qed.

(** one cut, split at the destination, against one away entry: the same bytes under any later cuts *)
Lemma single_cut : forall (y s ra rn : word) C, away y s -> fitw y s ->
  live_bytes (maps_subtract_all (maps_subtract_all [(y, s)] (iv_subtract ra rn dl dh)) C)
  = live_bytes (maps_subtract_all (iv_subtract y s (bv_unsigned ra) (bv_unsigned ra + bv_unsigned rn)) C).
Proof.
  intros y s ra rn C Hw Hf.
  pose proof (mremap_word_range y) as Ry. pose proof (mremap_word_range s) as Rs.
  pose proof (mremap_word_range ra) as Rra. pose proof (mremap_word_range rn) as Rrn.
  unfold away, fitw in *.
  destruct (Z.eq_dec (bv_unsigned s) 0) as [Hs0|Hs0].
  { rewrite (lb_zero_iv C y s (bv_unsigned ra) (bv_unsigned ra + bv_unsigned rn) ltac:(lia) Hs0).
    rewrite <- msa_app_cuts. exact (lb_zero _ y s Hs0). }
  assert (Hs : 0 < bv_unsigned s) by lia. clear Hs0.
  unfold iv_subtract at 1. cbv zeta.
  destruct (bv_unsigned ra <? dl) eqn:EL; [apply Z.ltb_lt in EL | apply Z.ltb_ge in EL];
  destruct (dh <? bv_unsigned ra + bv_unsigned rn) eqn:ER; [apply Z.ltb_lt in ER | apply Z.ltb_ge in ER
                                                         | apply Z.ltb_lt in ER | apply Z.ltb_ge in ER];
  cbn [app maps_subtract_all maps_subtract].
  - (* both pieces *)
    rewrite (mremap_u64 (Z.min (bv_unsigned rn) (dl - bv_unsigned ra))) by lia.
    rewrite (mremap_u64 (Z.max (bv_unsigned ra) dh)) by lia.
    rewrite (mremap_u64 (bv_unsigned ra + bv_unsigned rn - Z.max (bv_unsigned ra) dh)) by lia.
    rewrite app_nil_r.
    destruct Hw as [Hw|Hw].
    + (* y below the destination: the right piece misses every remnant *)
      replace (bv_unsigned ra + Z.min (bv_unsigned rn) (dl - bv_unsigned ra)) with dl by lia.
      rewrite (live_bytes_subtract_free C (iv_subtract y s (bv_unsigned ra) dl)).
      2: lia.
      2: { intros b s' Hin. destruct (iv_subtract_within y s _ _ b s' Hf Hin). left. lia. }
      unfold iv_subtract. cbv zeta.
      destruct (bv_unsigned y <? bv_unsigned ra) eqn:E1;
      destruct (dl <? bv_unsigned y + bv_unsigned s) eqn:E2; [apply Z.ltb_lt in E2; lia| | apply Z.ltb_lt in E2; lia|];
      destruct (bv_unsigned ra + bv_unsigned rn <? bv_unsigned y + bv_unsigned s) eqn:E3;
        try (apply Z.ltb_lt in E3; lia); reflexivity.
    + (* y above the destination: the left piece misses y *)
      rewrite (iv_subtract_disjoint y s (bv_unsigned ra) (bv_unsigned ra + Z.min (bv_unsigned rn) (dl - bv_unsigned ra)))
        by lia.
      cbn [app maps_subtract_all maps_subtract]. rewrite app_nil_r.
      replace (Z.max (bv_unsigned ra) dh + (bv_unsigned ra + bv_unsigned rn - Z.max (bv_unsigned ra) dh))
        with (bv_unsigned ra + bv_unsigned rn) by lia.
      unfold iv_subtract. cbv zeta.
      destruct (bv_unsigned y <? Z.max (bv_unsigned ra) dh) eqn:E1;
        [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1];
      destruct (bv_unsigned y <? bv_unsigned ra) eqn:E2; [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2
                                                         | apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2];
        try lia; rewrite ?Z.max_l by lia; reflexivity.
  - (* the left piece only *)
    rewrite (mremap_u64 (Z.min (bv_unsigned rn) (dl - bv_unsigned ra))) by lia.
    rewrite app_nil_r.
    destruct Hw as [Hw|Hw].
    + unfold iv_subtract. cbv zeta.
      destruct (bv_unsigned y <? bv_unsigned ra) eqn:E1;
      destruct (bv_unsigned ra + Z.min (bv_unsigned rn) (dl - bv_unsigned ra) <? bv_unsigned y + bv_unsigned s) eqn:E2;
      destruct (bv_unsigned ra + bv_unsigned rn <? bv_unsigned y + bv_unsigned s) eqn:E3;
        try reflexivity;
        try (apply Z.ltb_lt in E2; apply Z.ltb_ge in E3; lia);
        try (apply Z.ltb_ge in E2; apply Z.ltb_lt in E3; lia).
      all: replace (bv_unsigned ra + Z.min (bv_unsigned rn) (dl - bv_unsigned ra))
             with (bv_unsigned ra + bv_unsigned rn) by (apply Z.ltb_lt in E2; lia); reflexivity.
    + rewrite (iv_subtract_disjoint y s (bv_unsigned ra) (bv_unsigned ra + Z.min (bv_unsigned rn) (dl - bv_unsigned ra)))
        by lia.
      rewrite (iv_subtract_disjoint y s (bv_unsigned ra) (bv_unsigned ra + bv_unsigned rn)) by lia.
      reflexivity.
  - (* the right piece only *)
    rewrite (mremap_u64 (Z.max (bv_unsigned ra) dh)) by lia.
    rewrite (mremap_u64 (bv_unsigned ra + bv_unsigned rn - Z.max (bv_unsigned ra) dh)) by lia.
    rewrite app_nil_r.
    destruct Hw as [Hw|Hw].
    + rewrite (iv_subtract_disjoint y s (Z.max (bv_unsigned ra) dh)
                 (Z.max (bv_unsigned ra) dh + (bv_unsigned ra + bv_unsigned rn - Z.max (bv_unsigned ra) dh))) by lia.
      rewrite (iv_subtract_disjoint y s (bv_unsigned ra) (bv_unsigned ra + bv_unsigned rn)) by lia.
      reflexivity.
    + replace (Z.max (bv_unsigned ra) dh + (bv_unsigned ra + bv_unsigned rn - Z.max (bv_unsigned ra) dh))
        with (bv_unsigned ra + bv_unsigned rn) by lia.
      unfold iv_subtract. cbv zeta.
      destruct (bv_unsigned y <? Z.max (bv_unsigned ra) dh) eqn:E1;
        [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1];
      destruct (bv_unsigned y <? bv_unsigned ra) eqn:E2; [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2
                                                         | apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2];
        try lia; rewrite ?Z.max_l by lia; reflexivity.
  - (* no piece: the cut lies inside the destination, which y misses *)
    rewrite (iv_subtract_disjoint y s (bv_unsigned ra) (bv_unsigned ra + bv_unsigned rn)) by lia.
    reflexivity.
Qed.

Lemma list_cut : forall Y (ra rn : word) C, AF Y ->
  live_bytes (maps_subtract_all (maps_subtract_all Y (iv_subtract ra rn dl dh)) C)
  = live_bytes (maps_subtract_all (maps_subtract Y (bv_unsigned ra) (bv_unsigned ra + bv_unsigned rn)) C).
Proof.
  induction Y as [|[y s] Y IH]; intros ra rn C HY.
  - rewrite !maps_subtract_all_nil. reflexivity.
  - destruct (AF_cons y s Y HY) as (Hw & Hf & HY').
    change ((y, s) :: Y) with ([(y, s)] ++ Y).
    rewrite maps_subtract_all_app, maps_subtract_all_app, live_bytes_app.
    rewrite maps_subtract_app, maps_subtract_all_app, live_bytes_app.
    rewrite (single_cut y s ra rn C Hw Hf), (IH ra rn C HY').
    cbn [maps_subtract]. rewrite app_nil_r. reflexivity.
Qed.

(** cutting the destination out of the lazy ledger changes no byte of an away ledger *)
Lemma rest_eq : forall KL Y, AF Y ->
  live_bytes (maps_subtract_all Y (maps_subtract KL dl dh)) = live_bytes (maps_subtract_all Y KL).
Proof.
  induction KL as [|[ra rn] KL IH]; intros Y HY; [reflexivity|].
  cbn [maps_subtract]. rewrite msa_app_cuts. rewrite (IH _ (AF_msa _ _ HY)).
  cbn [maps_subtract_all]. exact (list_cut Y ra rn KL HY).
Qed.

Lemma inside_nil : forall l,
  (forall b s, In (b, s) l -> dl <= bv_unsigned b /\ bv_unsigned b + bv_unsigned s <= dh) ->
  maps_subtract l dl dh = [].
Proof.
  induction l as [|[b s] l IH]; intros H; [reflexivity|].
  cbn [maps_subtract]. destruct (H b s (or_introl eq_refl)) as [H1 H2].
  unfold iv_subtract. cbv zeta.
  rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia.
  cbn [app]. apply IH. intros b' s' Hin. exact (H b' s' (or_intror Hin)).
Qed.
End Dst.

(** THE INEQUALITY *)
Theorem post_le_charge : forall m old old_n dst new_n,
  Inv m ->
  bv_unsigned dst mod page_size = 0 -> bv_unsigned new_n mod page_size = 0 -> 0 < bv_unsigned new_n ->
  bv_unsigned dst + bv_unsigned new_n < two_pow_64 ->
  region_free (maps_subtract (vm_maps (m_vmmaps m)) (bv_unsigned old) (bv_unsigned old + bv_unsigned old_n))
    dst new_n = true ->
  vm_backing_used (mremap_model_next m old old_n dst new_n) <= mremap_move_charge m old old_n new_n.
Proof.
  intros m old old_n dst new_n HI Hal Hnal Hpos Hend Hfree.
  pose proof (mremap_word_range dst) as Rd. pose proof (mremap_word_range new_n) as Rn.
  assert (P1 : forall L P m', m_vmmaps (with_vm_backing L P m') = m_vmmaps m') by reflexivity.
  assert (P2 : forall L P m', m_vm_lazy (with_vm_backing L P m') = L) by reflexivity.
  assert (P3 : forall L P m', m_vm_materialized (with_vm_backing L P m') = P) by reflexivity.
  assert (P4 : forall h m', m_vmmaps (with_vmmaps h m') = h) by reflexivity.
  assert (P5 : forall h m', m_vm_lazy (with_vmmaps h m') = m_vm_lazy m') by reflexivity.
  assert (P6 : forall h m', m_vm_materialized (with_vmmaps h m') = m_vm_materialized m') by reflexivity.
  unfold vm_backing_used, mremap_move_charge, mremap_model_next, vm_resize_backing, mremap_maps_next.
  cbv zeta.
  rewrite !P1, !P2, !P3, !P4, !P5, !P6.
  unfold vm_backed_maps. cbn [vm_maps vm_noaccess vm_limit].
  set (dl := bv_unsigned dst) in *.
  set (dh := dl + bv_unsigned new_n) in *.
  set (KL := maps_subtract (m_vm_lazy m) (bv_unsigned old) (bv_unsigned old + bv_unsigned old_n)) in *.
  set (KP := List.filter (page_outside_range (bv_unsigned old) (bv_unsigned old + bv_unsigned old_n))
               (m_vm_materialized m)) in *.
  set (R0 := maps_subtract (vm_maps (m_vmmaps m)) (bv_unsigned old) (bv_unsigned old + bv_unsigned old_n)) in *.
  set (NA := vm_noaccess (m_vmmaps m)) in *.
  assert (HAF : AF dl dh R0).
  { intros b s Hin. split.
    - pose proof (region_free_In R0 dst new_n b s Hfree Hin) as Hov. unfold iv_overlap in Hov.
      apply andb_false_iff in Hov. unfold away.
      destruct Hov as [Hov|Hov]; apply Z.ltb_ge in Hov; [left|right]; unfold dl, dh in *; lia.
    - exact (maps_subtract_fits _ _ _ HI b s Hin). }
  assert (HY : AF dl dh (maps_subtract_all R0 NA)) by (apply AF_msa; try lia; exact HAF).
  assert (HR : live_bytes (maps_subtract_all (maps_subtract_all R0 NA) (maps_subtract KL dl dh))
               = live_bytes (maps_subtract_all (maps_subtract_all R0 NA) KL))
    by (apply rest_eq; try lia; exact HY).
  change ((dst, new_n) :: R0) with ([(dst, new_n)] ++ R0).
  rewrite maps_subtract_all_app, maps_subtract_all_app, live_bytes_app.
  set (Y := maps_subtract_all R0 NA) in *.
  set (D := maps_subtract_all [(dst, new_n)] NA).
  assert (HD : forall b s, In (b, s) D -> dl <= bv_unsigned b /\ bv_unsigned b + bv_unsigned s <= dh).
  { intros b s Hin.
    destruct (maps_subtract_all_within NA [(dst, new_n)] b s) as (a & sz & Ha & H1 & H2).
    - intros a sz [Ha|[]]. injection Ha as <- <-. unfold dl, dh in *. lia.
    - exact Hin.
    - destruct Ha as [Ha|[]]. injection Ha as <- <-. unfold dl, dh in *. lia. }
  pose proof (length_filter_le (page_outside_range dl dh) KP) as Hpg.
  destruct (mremap_source_lazy_b m old old_n);
    rewrite ?length_app, ?length_map; cbn [length app].
  - (* a lazy             new entry is wholly reserved, so it is charged 0 *)
    rewrite (lazy_interior_aligned dst new_n Hal Hnal Hpos).
    cbn [app maps_subtract_all].
    fold dl. fold dh.
    assert (HDn : maps_subtract D dl dh = []) by (apply inside_nil; try lia; exact HD).
    rewrite HDn, maps_subtract_all_nil. cbn [live_bytes].
    rewrite (live_bytes_subtract_free (maps_subtract KL dl dh) Y dl dh) by
      (try lia; intros b s Hin; exact (proj1 (HY b s Hin))).
    rewrite HR.
    unfold page_size. lia.
  - (* an eager             new entry is charged at most its size *)
    pose proof (live_bytes_maps_subtract_all_le (maps_subtract KL dl dh) D) as HD1.
    pose proof (live_bytes_maps_subtract_all_le NA [(dst, new_n)]) as HD2. fold D in HD2.
    cbn [live_bytes] in HD2.
    rewrite HR.
    unfold page_size. lia.
Qed.
