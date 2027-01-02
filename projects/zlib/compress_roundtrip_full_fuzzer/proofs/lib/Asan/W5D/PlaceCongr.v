(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (    item 3,           ): Linux's placement rule (lps 7706 Checks.Placement.linux_place_is) gives the same
   answer at two ledgers that see the same free ranges, the same mmap_top and the same alloc_top.  NEW, model facts only.
   - rf_incl / rf_same: region_free reads its list as a set;
   - rf_pos_same: two lists with the same POSITIVE entries agree on region_free when each zero-size entry of one sits
     inside or at an edge of a positive entry of the other (lps iv_overlap counts a zero-size entry strictly inside a
     range as an overlap);
   - linux_place_congr / linux_place_is_congr: the rule is a function of region_free, mmap_top, alloc_top and thp. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement.
Import ListNotations.
Open Scope Z_scope.

Lemma rf_all : forall l lo n,
  region_free l lo n = true <-> (forall e, In e l -> iv_overlap lo n (fst e) (snd e) = false).
Proof.
  induction l as [|[a s] r IH]; intros lo n; cbn [region_free].
  - split; [intros _ e []| reflexivity].
  - rewrite andb_true_iff, IH. split.
    + intros (H1 & H2) e [<-|He]; [cbn [fst snd]; destruct (iv_overlap lo n a s); [discriminate| reflexivity]|].
      exact (H2 e He).
    + intros H. split.
      * pose proof (H (a, s) (or_introl eq_refl)) as Hh. cbn [fst snd] in Hh. rewrite Hh. reflexivity.
      * intros e He. exact (H e (or_intror He)).
Qed.

Lemma rf_incl : forall l1 l2 lo n, incl l1 l2 -> region_free l2 lo n = true -> region_free l1 lo n = true.
Proof.
  intros l1 l2 lo n Hi H. rewrite rf_all in H |- *. intros e He. exact (H e (Hi e He)).
Qed.

Lemma rf_same : forall l1 l2 lo n, incl l1 l2 -> incl l2 l1 -> region_free l1 lo n = region_free l2 lo n.
Proof.
  intros l1 l2 lo n H12 H21.
  destruct (region_free l2 lo n) eqn:E2.
  - exact (rf_incl l1 l2 lo n H12 E2).
  - destruct (region_free l1 lo n) eqn:E1; [|reflexivity].
    rewrite (rf_incl l2 l1 lo n H21 E1) in E2. discriminate.
Qed.

(** a zero-size entry [e] sits inside or at an edge of a positive entry of [l] *)
Definition z_edge (l : list (word * word)) (e : word * word) : Prop :=
  exists e', In e' l /\ 0 < bv_unsigned (snd e')
    /\ bv_unsigned (fst e') <= bv_unsigned (fst e) <= bv_unsigned (fst e') + bv_unsigned (snd e').

Lemma z_edge_overlap : forall l e lo n, bv_unsigned (snd e) = 0 -> z_edge l e ->
  iv_overlap lo n (fst e) (snd e) = true -> exists e', In e' l /\ iv_overlap lo n (fst e') (snd e') = true.
Proof.
  intros l e lo n Hz (e' & He' & Hp & Hl & Hh) Ho. exists e'. split; [exact He'|].
  unfold iv_overlap in *. rewrite Hz in Ho. apply andb_true_iff in Ho as (O1 & O2).
  apply Z.ltb_lt in O1. apply Z.ltb_lt in O2.
  apply andb_true_iff. split; apply Z.ltb_lt; lia.
Qed.

Lemma rf_pos_incl : forall l1 l2 lo n,
  (forall e, In e l1 -> 0 < bv_unsigned (snd e) -> In e l2) ->
  (forall e, In e l1 -> bv_unsigned (snd e) = 0 -> z_edge l2 e) ->
  region_free l2 lo n = true -> region_free l1 lo n = true.
Proof.
  intros l1 l2 lo n HP HZ H. rewrite rf_all in H |- *. intros e He.
  pose proof (bv_unsigned_in_range 64 (snd e)) as R.
  destruct (Z.eq_dec (bv_unsigned (snd e)) 0) as [Hz|Hnz].
  - destruct (iv_overlap lo n (fst e) (snd e)) eqn:Ho; [|reflexivity].
    destruct (z_edge_overlap l2 e lo n Hz (HZ e He Hz) Ho) as (e' & He' & Ho').
    rewrite (H e' He') in Ho'. discriminate.
  - exact (H e (HP e He ltac:(lia))).
Qed.

Lemma rf_pos_same : forall l1 l2 lo n,
  (forall e, In e l1 -> 0 < bv_unsigned (snd e) -> In e l2) ->
  (forall e, In e l2 -> 0 < bv_unsigned (snd e) -> In e l1) ->
  (forall e, In e l1 -> bv_unsigned (snd e) = 0 -> z_edge l2 e) ->
  (forall e, In e l2 -> bv_unsigned (snd e) = 0 -> z_edge l1 e) ->
  region_free l1 lo n = region_free l2 lo n.
Proof.
  intros l1 l2 lo n P12 P21 Z12 Z21.
  destruct (region_free l2 lo n) eqn:E2.
  - exact (rf_pos_incl l1 l2 lo n P12 Z12 E2).
  - destruct (region_free l1 lo n) eqn:E1; [|reflexivity].
    rewrite (rf_pos_incl l2 l1 lo n P21 Z21 E1) in E2. discriminate.
Qed.

(** the same with zero-size entries that are in BOTH lists allowed (a reservation of size 0, say) *)
Lemma rf_pos_incl2 : forall l1 l2 lo n,
  (forall e, In e l1 -> 0 < bv_unsigned (snd e) -> In e l2) ->
  (forall e, In e l1 -> bv_unsigned (snd e) = 0 -> In e l2 \/ z_edge l2 e) ->
  region_free l2 lo n = true -> region_free l1 lo n = true.
Proof.
  intros l1 l2 lo n HP HZ H. rewrite rf_all in H |- *. intros e He.
  pose proof (bv_unsigned_in_range 64 (snd e)) as R.
  destruct (Z.eq_dec (bv_unsigned (snd e)) 0) as [Hz|Hnz].
  - destruct (HZ e He Hz) as [Hin|Hed]; [exact (H e Hin)|].
    destruct (iv_overlap lo n (fst e) (snd e)) eqn:Ho; [|reflexivity].
    destruct (z_edge_overlap l2 e lo n Hz Hed Ho) as (e' & He' & Ho').
    rewrite (H e' He') in Ho'. discriminate.
  - exact (H e (HP e He ltac:(lia))).
Qed.

Section Congr.
Variables (h1 h2 : VmMaps).
Hypothesis RF : forall lo n, region_free (vm_reserved h1 ++ vm_maps h1) lo n = region_free (vm_reserved h2 ++ vm_maps h2) lo n.
Hypothesis MT : mmap_top h1 = mmap_top h2.
Hypothesis AT : alloc_top h1 = alloc_top h2.

Lemma gap_fits_congr : forall lo hi nZ a,
  gap_fits (vm_reserved h1 ++ vm_maps h1) lo hi nZ a <-> gap_fits (vm_reserved h2 ++ vm_maps h2) lo hi nZ a.
Proof using RF.
  intros lo hi nZ a. unfold gap_fits. rewrite RF. reflexivity.
Qed.

Lemma topdown_congr : forall nZ a, topdown_search h1 nZ a <-> topdown_search h2 nZ a.
Proof using RF MT AT.
  intros nZ a. unfold topdown_search, highest_gap, lowest_gap. rewrite MT, AT.
  split.
  - intros [(F & M)|(N & F & M)].
    + left. split; [apply gap_fits_congr; exact F|]. intros a' Fa'. apply M. apply gap_fits_congr. exact Fa'.
    + right. split; [intros a' Fa'; apply (N a'); apply gap_fits_congr; exact Fa'|].
      split; [apply gap_fits_congr; exact F|]. intros a' Fa'. apply M. apply gap_fits_congr. exact Fa'.
  - intros [(F & M)|(N & F & M)].
    + left. split; [apply gap_fits_congr; exact F|]. intros a' Fa'. apply M. apply gap_fits_congr. exact Fa'.
    + right. split; [intros a' Fa'; apply (N a'); apply gap_fits_congr; exact Fa'|].
      split; [apply gap_fits_congr; exact F|]. intros a' Fa'. apply M. apply gap_fits_congr. exact Fa'.
Qed.

Lemma linux_place_congr : forall thp hint nZ a, linux_place h1 thp hint nZ a <-> linux_place h2 thp hint nZ a.
Proof using RF MT AT.
  intros thp hint nZ a. unfold linux_place. rewrite AT.
  destruct (hint_address hint =? 0); [destruct (thp && (nZ mod pmd_size =? 0))|].
  - split.
    + intros [(ret & T & E)|(N & T)].
      * left. exists ret. split; [apply topdown_congr; exact T| exact E].
      * right. split; [intros ret T'; apply (N ret); apply topdown_congr; exact T'| apply topdown_congr; exact T].
    + intros [(ret & T & E)|(N & T)].
      * left. exists ret. split; [apply topdown_congr; exact T| exact E].
      * right. split; [intros ret T'; apply (N ret); apply topdown_congr; exact T'| apply topdown_congr; exact T].
  - apply topdown_congr.
  - split.
    + intros [(F & E)|(N & T)].
      * left. split; [apply gap_fits_congr; exact F| exact E].
      * right. split; [intros F; apply N; apply gap_fits_congr; exact F| apply topdown_congr; exact T].
    + intros [(F & E)|(N & T)].
      * left. split; [apply gap_fits_congr; exact F| exact E].
      * right. split; [intros F; apply N; apply gap_fits_congr; exact F| apply topdown_congr; exact T].
Qed.

Lemma linux_place_is_congr : forall thp hint nZ r, 0 < nZ -> nZ mod page_size = 0 ->
  linux_place_is h1 thp hint nZ r = linux_place_is h2 thp hint nZ r.
Proof using RF MT AT.
  intros thp hint nZ r Hn Ha.
  pose proof (linux_place_is_iff h1 thp hint nZ r Hn Ha) as I1.
  pose proof (linux_place_is_iff h2 thp hint nZ r Hn Ha) as I2.
  destruct (linux_place_is h2 thp hint nZ r) eqn:E2.
  - apply I1. apply linux_place_congr. apply I2. reflexivity.
  - destruct (linux_place_is h1 thp hint nZ r) eqn:E1; [|reflexivity].
    assert (L : linux_place h2 thp hint nZ (bv_unsigned r)) by (apply linux_place_congr; apply I1; reflexivity).
    apply (proj2 I2) in L. discriminate L.
Qed.
End Congr.

(** STEP 4's model fact: the rule's answer at the machine's ledger [ho] is the answer at the model's ledger [hm].
    Premises 1-5 are MRS's own clauses (JInstS.MRS: reserved, mmap_base, init_sp, incl, Z0); premises 6 and 7 are the
    two NEW clauses (ii) and (iii) of                  ; the kernel clause (i) gives the same [thp] on both sides. *)
Lemma place_mo_to_mm : forall (hm ho : VmMaps) (thp : bool) (hint : word) (nZ : Z) (r : word),
  vm_reserved hm = vm_reserved ho ->
  vm_mmap_base hm = vm_mmap_base ho ->
  vm_init_sp hm = vm_init_sp ho ->
  incl (vm_maps hm) (vm_maps ho) ->
  entries_nonzero (vm_maps hm) ->
  (forall e, In e (vm_maps ho) -> 0 < bv_unsigned (snd e) -> In e (vm_maps hm)) ->
  (forall e, In e (vm_maps ho) -> bv_unsigned (snd e) = 0 -> z_edge (vm_reserved ho ++ vm_maps ho) e) ->
  0 < nZ -> nZ mod page_size = 0 ->
  linux_place_is ho thp hint nZ r = linux_place_is hm thp hint nZ r.
Proof.
  intros hm ho thp hint nZ r ER EB ES INC NZ SUP ZE Hn Ha.
  assert (AT : alloc_top ho = alloc_top hm) by (unfold alloc_top; rewrite ES; reflexivity).
  assert (MT : mmap_top ho = mmap_top hm) by (unfold mmap_top; rewrite EB, AT; reflexivity).
  set (l1 := vm_reserved ho ++ vm_maps ho). set (l2 := vm_reserved hm ++ vm_maps hm).
  assert (P21 : forall e, In e l2 -> 0 < bv_unsigned (snd e) -> In e l1).
  { intros e He _. unfold l1, l2 in *. rewrite ER in He. apply in_app_or in He as [He|He]; apply in_or_app;
      [left; exact He| right; exact (INC e He)]. }
  assert (P12 : forall e, In e l1 -> 0 < bv_unsigned (snd e) -> In e l2).
  { intros e He Hp. unfold l1, l2 in *. rewrite ER. apply in_app_or in He as [He|He]; apply in_or_app;
      [left; exact He| right; exact (SUP e He Hp)]. }
  assert (Z21 : forall e, In e l2 -> bv_unsigned (snd e) = 0 -> In e l1 \/ z_edge l1 e).
  { intros [a s] He Hz. left. unfold l1, l2 in *. rewrite ER in He. apply in_app_or in He as [He|He].
    - apply in_or_app. left. exact He.
    - pose proof (NZ a s He) as Hp. cbn [snd] in Hz. lia. }
  assert (Z12 : forall e, In e l1 -> bv_unsigned (snd e) = 0 -> In e l2 \/ z_edge l2 e).
  { intros e He Hz. unfold l1 in He. apply in_app_or in He as [He|He].
    - left. unfold l2. rewrite ER. apply in_or_app. left. exact He.
    - right. destruct (ZE e He Hz) as (e' & He' & Hp & Hb). exists e'. split; [exact (P12 e' He' Hp)|]. split; assumption. }
  apply linux_place_is_congr; [| exact MT | exact AT | exact Hn | exact Ha].
  intros lo n. fold l1 l2.
  destruct (region_free l2 lo n) eqn:E2.
  - exact (rf_pos_incl2 l1 l2 lo n P12 Z12 E2).
  - destruct (region_free l1 lo n) eqn:E1; [|reflexivity].
    rewrite (rf_pos_incl2 l2 l1 lo n P21 Z21 E1) in E2. discriminate.
Qed.
