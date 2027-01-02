(*              (side-2 MODEL-OK, AMALLOC_SAFE (c); DEV r0           ): the allocator's own invariants (AsanQTotM.akeep,
   HighWaterA.ahw / hw_ok) at the states BETWEEN malloc's mapping events, so MokInvA r5's CAPH gives [within] there
   and a carve or a free-array growth has its room when it happens:
   - [akeep_putm] / [ahw_putm]: a class record whose bookkeeping (allocated, freed, cached) is unchanged and whose two
     mappings only grew, in steps that keep their alignment and the windows' caps;
   - the same for init_cache;
   - [hw_ok_carve]: the high water after populate_free_array's carve, at the request cache_alloc makes on a miss. *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** a class record with the same bookkeeping and grown mappings *)
Definition mgrow (r r' : aclass) : Prop :=
  c_allocated_user r' = c_allocated_user r /\ c_num_freed r' = c_num_freed r /\ c_count r' = c_count r
  /\ c_mapped_user r <= c_mapped_user r' /\ c_mapped_user r' mod K_USER_MAP = 0 /\ c_mapped_user r' + 64 <= UWIN
  /\ c_mapped_free_array r <= c_mapped_free_array r' /\ c_mapped_free_array r' mod K_FREEARR_MAP = 0
  /\ c_mapped_free_array r' <= K_FREEARR_MAX.

(** the two growths malloc makes *)
Lemma mgrow_user : forall st c ums, akeep st -> 1 <= c <= 31 -> 0 <= ums -> ums mod K_USER_MAP = 0 ->
  c_mapped_user (get_cls st c) + ums + 64 <= UWIN ->
  mgrow (get_cls st c) (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)).
Proof.
  intros st c ums (_ & AW & _ & AC & _) Hc U0 UM UW.
  destruct AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (V1 & V2 & V3 & V4 & V5 & V6).
  destruct AC as (_ & _ & _ & A4). destruct (A4 c Hc) as (_ & _ & C3).
  unfold mgrow. cbn [c_allocated_user c_num_freed c_count c_mapped_user c_mapped_free_array cls_set_mapped_user].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [rewrite Zplus_mod, V5, UM; reflexivity|]. split; [lia|]. split; [lia|]. split; [exact V6| exact C3].
Qed.

Lemma mgrow_fa : forall st c nm, akeep st -> 1 <= c <= 31 -> c_mapped_free_array (get_cls st c) <= nm ->
  nm mod K_FREEARR_MAP = 0 -> nm <= K_FREEARR_MAX ->
  mgrow (get_cls st c) (cls_set_mapped_free_array nm (get_cls st c)).
Proof.
  intros st c nm (_ & AW & _ & AC & _) Hc N1 N2 N3.
  destruct AW as (_ & _ & _ & _ & _ & W6). destruct (W6 c Hc) as (V1 & V2 & V3 & V4 & V5 & V6).
  destruct AC as (_ & _ & _ & A4). destruct (A4 c Hc) as (_ & C2 & _).
  unfold mgrow. cbn [c_allocated_user c_num_freed c_count c_mapped_user c_mapped_free_array cls_set_mapped_free_array].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [exact V5|]. split; [exact C2|]. split; [exact N1|]. split; [exact N2| exact N3].
Qed.

Lemma nfresh_init_cache : forall st, nfresh st -> nfresh (init_cache st).
Proof. intros st NF. unfold init_cache. destruct (a_cinit st); exact NF. Qed.

Lemma akeep_putm : forall st c r, akeep st -> 1 <= c <= 31 -> mgrow (get_cls st c) r -> akeep (put_cls c r st).
Proof.
  intros st c r (AO & AW & Q & AC & NF) Hc (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  split; [exact AO|].   (* put_cls reads neither the space nor the pointer array *)
  split.
  { destruct AW as (W1 & W2 & W3 & W4 & W5 & W6). unfold awf.
    split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W5|].
    intros c' Hc'. rewrite max_count_put. destruct (Z.eq_dec c' c) as [->|NE].
    - rewrite get_put_eq. pose proof (W6 c Hc) as (V1 & V2 & V3 & V4 & V5 & V6). unfold cls_wf.
      refine (conj _ (conj _ (conj _ (conj _ (conj G5 G8))))); lia.
    - rewrite get_put_ne by (intros E; apply NE; symmetry; exact E). exact (W6 c' Hc'). }
  split; [exact Q|].
  split.
  { destruct AC as (A1 & A2 & A3 & A4). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
    intros c' Hc'. change (held (put_cls c r st) [] 0 c') with (held st [] 0 c'). destruct (Z.eq_dec c' c) as [->|NE].
    - rewrite get_put_eq. pose proof (A4 c Hc) as (V1 & V2 & V3). unfold cls_cap. rewrite G1, G2, G3. lia.
    - rewrite get_put_ne by (intros E; apply NE; symmetry; exact E). exact (A4 c' Hc'). }
  exact NF.
Qed.

Lemma akeep_init_cache : forall st, akeep st -> akeep (init_cache st).
Proof.
  intros st K. unfold init_cache. destruct (a_cinit st) eqn:CI; [exact K|].
  change (akeep (set_cinit true st)).
  destruct K as (AO & AW & Q & AC & NF).
  split; [exact AO|].
  split.
  { destruct AW as (W1 & W2 & W3 & W4 & W5 & W6). split; [exact W1|]. split; [exact W2|]. split; [exact W3|].
    split; [exact W4|]. split; [exact W5|].
    intros c Hc. pose proof (W6 c Hc) as (V1 & V2 & V3 & V4 & V5 & V6). unfold max_count in V4. rewrite CI in V4.
    unfold cls_wf, max_count. cbn [a_cinit set_cinit]. change (get_cls (set_cinit true st) c) with (get_cls st c).
    refine (conj _ (conj _ (conj _ (conj _ (conj V5 V6))))); unfold max_cached; lia. }
  split; [exact Q|].
  split; [exact AC| exact NF].
Qed.

Lemma ahw_putm : forall st c r, HighWaterA.ahw st -> mgrow (get_cls st c) r -> HighWaterA.ahw (put_cls c r st).
Proof.
  intros st c r AH (G1 & G2 & G3 & _). intros c' Hc'.
  change (held (put_cls c r st) [] 0 c') with (held st [] 0 c'). destruct (Z.eq_dec c' c) as [->|NE].
  - rewrite get_put_eq. rewrite G1, G2, G3. exact (AH c Hc').
  - rewrite get_put_ne by (intros E; apply NE; symmetry; exact E). exact (AH c' Hc').
Qed.

Lemma ahw_init_cache : forall st, HighWaterA.ahw st -> HighWaterA.ahw (init_cache st).
Proof.
  intros st AH. unfold init_cache. destruct (a_cinit st); [exact AH|].
  intros c Hc. exact (AH c Hc).
Qed.

Lemma hw_ok_init_cache : forall H st, HighWaterA.hw_ok H st -> HighWaterA.hw_ok H (init_cache st).
Proof. intros H st HW c Hc. rewrite get_cls_init_cache. exact (HW c Hc). Qed.

(** the free array's growth keeps the user mapping *)
Lemma hw_ok_put_same_user : forall H st c r, HighWaterA.hw_ok H st -> c_mapped_user r = c_mapped_user (get_cls st c) ->
  HighWaterA.hw_ok H (put_cls c r st).
Proof.
  intros H st c r HW E c' Hc'. destruct (Z.eq_dec c' c) as [->|NE].
  - rewrite get_put_eq, E. exact (HW c Hc').
  - rewrite get_put_ne by (intros X; apply NE; symmetry; exact X). exact (HW c' Hc').
Qed.

(** the carve's high water: on a miss (nothing cached), cache_alloc asks for [req] more chunks, with the freed ones
    plus [req] at most half the class's cache; the carve maps up to the user total rounded to K_USER_MAP *)
Lemma hw_ok_carve : forall H st c req ums,
  HighWaterA.hw_ok H st -> 1 <= c <= 31 -> 0 < size_of_class c ->
  c_allocated_user (get_cls st c) = (c_num_freed (get_cls st c) + held st [] 0 c) * size_of_class c ->
  held st [] 0 c <= H c -> 0 <= req -> c_num_freed (get_cls st c) + req <= max_cached c / 2 ->
  ums = rup (c_allocated_user (get_cls st c) + req * size_of_class c - c_mapped_user (get_cls st c)) K_USER_MAP ->
  HighWaterA.hw_ok H (put_cls c (cls_set_mapped_user (c_mapped_user (get_cls st c) + ums) (get_cls st c)) st).
Proof.
  intros H st c req ums HW Hc Hs AL HH R0 R1 Eu c' Hc'. destruct (Z.eq_dec c' c) as [->|NE].
  - rewrite get_put_eq. cbn [c_mapped_user cls_set_mapped_user].
    set (x := c_allocated_user (get_cls st c) + req * size_of_class c - c_mapped_user (get_cls st c)) in Eu.
    assert (RU : rup x K_USER_MAP <= x + K_USER_MAP - 1).
    { unfold rup, K_USER_MAP. pose proof (Z.div_mod (x + 262144 - 1) 262144 ltac:(lia)).
      pose proof (Z.mod_pos_bound (x + 262144 - 1) 262144 ltac:(lia)). lia. }
    rewrite Eu. unfold x in RU |- *. rewrite AL in RU |- *.
    assert (M : (c_num_freed (get_cls st c) + req + held st [] 0 c) * size_of_class c
                <= (H c + max_cached c / 2) * size_of_class c)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    nia.
  - rewrite get_put_ne by (intros X; apply NE; symmetry; exact X). exact (HW c' Hc').
Qed.
