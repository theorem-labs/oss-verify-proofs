(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * EnoughFast: enough.c's table search, computed with a memo that leaves the memory count out.

    examineF (EnoughDP) keeps in its memo the state (syms, left, len, mem, rem).  mem is only added to: what a state
    adds to it depends on the other four numbers.  So the search can store that addition once for all values of mem.
    The cells (286, 9, 12), (286, 9, 13) and (286, 9, 14) of this library are evaluated in this way, each in one run.

    - [ex]: the most that the codes below a state add to mem, or -1 where no code is complete ([dp_max_ex]).
    - [exm]: [ex] with a memo.  An entry holds the four numbers that it belongs to, and a look-up compares them; so
      the key needs no proof of injectivity ([exm_eq]).
    - [fast_phase]: enough_phase over [exm] ([enough_phase_fast]).
    - [enough_run_fast]: enough_run, with its guards computed, as one closed term that the kernel can evaluate. *)

From Stdlib Require Import ZArith List Lia Bool FMapPositive.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.EnoughDP asan_ubsan_halts_any_exit.EnoughFitsDesign
  asan_ubsan_halts_any_exit.EnoughFitsB1 asan_ubsan_halts_any_exit.EnoughFitsB12 asan_ubsan_halts_any_exit.EnoughSplit.
Unset Lia Cache.
Local Open Scope Z_scope.

(** ** 1. What a state adds to mem *)

Fixpoint ex_loop (child : Z -> Z -> Z) (subsz : Z) (n : nat) (use m r acc : Z) : Z :=
  match n with
  | O => acc
  | S n' =>
      let c := child use r in
      let '(m', r') := chain_code subsz m r in
      ex_loop child subsz n' (use + 1) m' r'
        (if c <? 0 then acc else Z.max acc (m + (if r =? 0 then 0 else subsz) + c))
  end.

Fixpoint ex (f : nat) (mx rt syms left len r : Z) : Z :=
  match f with
  | O => -1
  | S f' =>
      let subsz := 2 ^ (len - rt) in
      if syms =? left then let '(_, m1, _) := drain (Z.to_nat left + 2)%nat subsz left 0 r in m1
      else
        let least := dpm_least syms left in
        let '(u1, m1, r1) := drain (Z.to_nat least + 2)%nat subsz least 0 r in
        ex_loop (fun u r => ex f' mx rt (syms - u) (2 * (left - u)) (len + 1) (2 * r)) subsz
          (Z.to_nat (dpm_most mx syms left len - least + 1)) least m1 (r1 - u1) (-1)
  end.

Lemma drain_mem : forall n z x m r, 0 <= z ->
  drain n z x m r = (let '(x', m', r') := drain n z x 0 r in (x', m + m', r'))
  /\ 0 <= snd (fst (drain n z x 0 r)).
Proof.
  induction n as [|n IH]; intros z x m r Hz; cbn [drain].
  - rewrite Z.add_0_r. split; [reflexivity | cbn; lia].
  - destruct (r <? x).
    + destruct (IH z (x - r) (m + z) z Hz) as (E1 & _). destruct (IH z (x - r) (0 + z) z Hz) as (E2 & H0).
      rewrite E1, E2. destruct (drain n z (x - r) 0 z) as [[x' m'] r']. cbn [fst snd] in *.
      split; [f_equal; f_equal; lia | lia].
    + rewrite Z.add_0_r. split; [reflexivity | cbn; lia].
Qed.

Definition ex_val (mem e : Z) : Z := if e <? 0 then 0 else mem + e.

Lemma ex_loop_eq : forall child childx z mem n u m r acc,
  0 <= z -> 0 <= mem -> 0 <= m -> -1 <= acc ->
  (forall u' m' r', 0 <= m' -> child u' m' r' = ex_val m' (childx u' r')) -> (forall u' r', -1 <= childx u' r') ->
  dpm_loop (fun u m r => child u (m + (if r =? 0 then 0 else z)) r) z n u (mem + m) r (ex_val mem acc)
    = ex_val mem (ex_loop childx z n u m r acc)
  /\ -1 <= ex_loop childx z n u m r acc.
Proof.
  intros child childx z mem n. induction n as [|n IH]; intros u m r acc Hz Hmem Hm Ha HC H1; cbn [dpm_loop ex_loop].
  - split; [reflexivity | exact Ha].
  - set (d := if r =? 0 then 0 else z). assert (Hd : 0 <= d) by (unfold d; destruct (r =? 0); lia).
    rewrite HC by lia. pose proof (H1 u r) as Hc. set (c := childx u r) in *. clearbody c.
    set (acc' := if c <? 0 then acc else Z.max acc (m + d + c)).
    assert (E : Z.max (ex_val mem acc) (ex_val (mem + m + d) c) = ex_val mem acc').
    { unfold acc', ex_val. destruct (Z.ltb_spec c 0); destruct (Z.ltb_spec acc 0);
        try destruct (Z.ltb_spec (Z.max acc (m + d + c)) 0); lia. }
    rewrite E. assert (Ha' : -1 <= acc') by (unfold acc'; destruct (c <? 0); lia). clearbody acc'.
    unfold chain_code. destruct (r =? 0).
    + rewrite <- Z.add_assoc. apply IH; try assumption; lia.
    + apply IH; assumption.
Qed.

Lemma dp_max_ex : forall f mx rt syms left len mem r, 0 <= mem ->
  dp_max f mx rt syms left len mem r = ex_val mem (ex f mx rt syms left len r)
  /\ -1 <= ex f mx rt syms left len r.
Proof.
  induction f as [|f IH]; intros mx rt syms left len mem r Hmem; cbn [dp_max ex]; [split; [reflexivity | lia]|].
  assert (Hz : 0 <= 2 ^ (len - rt)) by (apply Z.pow_nonneg; lia).
  destruct (syms =? left).
  - destruct (drain_mem (Z.to_nat left + 2) (2 ^ (len - rt)) left mem r Hz) as (E & H0). rewrite E.
    destruct (drain (Z.to_nat left + 2) (2 ^ (len - rt)) left 0 r) as [[x' m'] r']. cbn [fst snd] in H0.
    unfold ex_val. destruct (Z.ltb_spec m' 0); lia.
  - destruct (drain_mem (Z.to_nat (dpm_least syms left) + 2) (2 ^ (len - rt)) (dpm_least syms left) mem r Hz)
      as (E & H0).
    rewrite E. destruct (drain (Z.to_nat (dpm_least syms left) + 2) (2 ^ (len - rt)) (dpm_least syms left) 0 r)
      as [[u1 m1] r1]. cbn [fst snd] in H0.
    match goal with |- context [dpm_loop ?F ?z ?n ?u ?m ?r 0] =>
      change (dpm_loop F z n u m r 0) with (dpm_loop F z n u m r (ex_val mem (-1))) end.
    apply (ex_loop_eq (fun u m r => dp_max f mx rt (syms - u) (2 * (left - u)) (len + 1) m (2 * r))
             (fun u r => ex f mx rt (syms - u) (2 * (left - u)) (len + 1) (2 * r)) (2 ^ (len - rt)) mem); try lia.
    + intros u' m' r' Hm'. exact (proj1 (IH mx rt _ _ _ m' _ Hm')).
    + intros u' r'. exact (proj2 (IH mx rt _ _ _ 0 _ ltac:(lia))).
Qed.

(** ** 2. The memo *)

(** One entry: the state (syms, left, len, rem) and its value. *)
Inductive ent : Set := Ent (syms left len r v : Z).

Definition ent_key (syms left len r : Z) : positive := Z.to_pos (1 + (r + 128 * (len + 16 * (left + 512 * syms)))).

Definition look (t : PM.t ent) (k : positive) (syms left len r : Z) : option Z :=
  match PM.find k t with
  | Some (Ent s l L r' v) => if ((s =? syms) && (l =? left) && (L =? len) && (r' =? r))%bool then Some v else None
  | None => None
  end.

Fixpoint exm_loop (child : Z -> Z -> PM.t ent -> Z * PM.t ent) (subsz : Z) (n : nat) (use m r acc : Z) (t : PM.t ent)
  : Z * PM.t ent :=
  match n with
  | O => (acc, t)
  | S n' =>
      let '(c, t1) := child use r t in
      let '(m', r') := chain_code subsz m r in
      exm_loop child subsz n' (use + 1) m' r'
        (if c <? 0 then acc else Z.max acc (m + (if r =? 0 then 0 else subsz) + c)) t1
  end.

Fixpoint exm (f : nat) (mx rt syms left len r : Z) (t : PM.t ent) : Z * PM.t ent :=
  match f with
  | O => (-1, t)
  | S f' =>
      if syms =? left then
        let '(_, m1, _) := drain (Z.to_nat left + 2)%nat (2 ^ (len - rt)) left 0 r in (m1, t)
      else
        let k := ent_key syms left len r in
        match look t k syms left len r with
        | Some v => (v, t)
        | None =>
            let subsz := 2 ^ (len - rt) in
            let least := dpm_least syms left in
            let '(u1, m1, r1) := drain (Z.to_nat least + 2)%nat subsz least 0 r in
            let '(v, t1) :=
              exm_loop (fun u r t => exm f' mx rt (syms - u) (2 * (left - u)) (len + 1) (2 * r) t) subsz
                (Z.to_nat (dpm_most mx syms left len - least + 1)) least m1 (r1 - u1) (-1) t in
            (v, PM.add k (Ent syms left len r v) t1)
        end
  end.

(** Every entry holds [ex] of its state, at the fuel that belongs to the state's length ([B] = length + fuel). *)
Definition tok (B mx rt : Z) (t : PM.t ent) : Prop :=
  forall k s l L r v, PM.find k t = Some (Ent s l L r v) -> v = ex (Z.to_nat (B - L)) mx rt s l L r.

Lemma tok_empty : forall B mx rt, tok B mx rt (PM.empty ent).
Proof. intros B mx rt k s l L r v H. rewrite PM.gempty in H. discriminate H. Qed.

Lemma exm_loop_eq : forall B mx rt child childx z,
  (forall u r t, tok B mx rt t -> fst (child u r t) = childx u r /\ tok B mx rt (snd (child u r t))) ->
  forall n u m r acc t, tok B mx rt t ->
  fst (exm_loop child z n u m r acc t) = ex_loop childx z n u m r acc
  /\ tok B mx rt (snd (exm_loop child z n u m r acc t)).
Proof.
  intros B mx rt child childx z HC. induction n as [|n IH]; intros u m r acc t Ht; cbn [exm_loop ex_loop].
  - split; [reflexivity | exact Ht].
  - destruct (HC u r t Ht) as (E & Ht1). destruct (child u r t) as [c t1]. cbn [fst snd] in E, Ht1. subst c.
    destruct (chain_code z m r) as [m' r']. apply IH. exact Ht1.
Qed.

Lemma exm_eq : forall B mx rt f syms left len r t, Z.of_nat f = B - len -> tok B mx rt t ->
  fst (exm f mx rt syms left len r t) = ex f mx rt syms left len r
  /\ tok B mx rt (snd (exm f mx rt syms left len r t)).
Proof.
  intros B mx rt. induction f as [|f IH]; intros syms left len r t Hf Ht; [split; [reflexivity | exact Ht]|].
  assert (HS : Z.to_nat (B - len) = S f) by lia. cbn [exm].
  destruct (syms =? left) eqn:Es.
  { cbn [ex]. rewrite Es. destruct (drain (Z.to_nat left + 2) (2 ^ (len - rt)) left 0 r) as [[x m1] r1].
    split; [reflexivity | exact Ht]. }
  cbv zeta. set (k := ent_key syms left len r).
  destruct (look t k syms left len r) as [v|] eqn:Ek.
  { split; [|exact Ht]. unfold look in Ek. destruct (PM.find k t) as [[s l L r' v']|] eqn:Ef; [|discriminate Ek].
    destruct ((s =? syms) && (l =? left) && (L =? len) && (r' =? r))%bool eqn:Eq; [|discriminate Ek].
    apply andb_prop in Eq as [Eq E4]. apply andb_prop in Eq as [Eq E3]. apply andb_prop in Eq as [E1 E2].
    apply Z.eqb_eq in E1, E2, E3, E4. subst s l L r'. injection Ek as <-.
    rewrite (Ht _ _ _ _ _ _ Ef), HS. reflexivity. }
  assert (EX : ex (S f) mx rt syms left len r
    = (let '(u1, m1, r1) := drain (Z.to_nat (dpm_least syms left) + 2)%nat (2 ^ (len - rt)) (dpm_least syms left) 0 r in
       ex_loop (fun u r => ex f mx rt (syms - u) (2 * (left - u)) (len + 1) (2 * r)) (2 ^ (len - rt))
         (Z.to_nat (dpm_most mx syms left len - dpm_least syms left + 1)) (dpm_least syms left) m1 (r1 - u1) (-1)))
    by (cbn [ex]; rewrite Es; reflexivity).
  destruct (drain (Z.to_nat (dpm_least syms left) + 2) (2 ^ (len - rt)) (dpm_least syms left) 0 r) as [[u1 m1] r1].
  destruct (exm_loop_eq B mx rt (fun u r t => exm f mx rt (syms - u) (2 * (left - u)) (len + 1) (2 * r) t)
              (fun u r => ex f mx rt (syms - u) (2 * (left - u)) (len + 1) (2 * r)) (2 ^ (len - rt))
              (fun u r t H => IH (syms - u) (2 * (left - u)) (len + 1) (2 * r) t ltac:(lia) H)
              (Z.to_nat (dpm_most mx syms left len - dpm_least syms left + 1)) (dpm_least syms left)
              m1 (r1 - u1) (-1) t Ht)
    as (E & Ht1).
  rewrite <- EX in E.
  destruct (exm_loop _ _ _ _ _ _ _ t) as [v t1]. cbn [fst snd] in E, Ht1 |- *. split; [exact E|].
  intros k' s l L r' v' H.
  destruct (PM.E.eq_dec k' k) as [->|Hk]; [|rewrite PM.gso in H by exact Hk; exact (Ht1 _ _ _ _ _ _ H)].
  rewrite PM.gss in H. injection H as <- <- <- <- <-. rewrite HS. exact E.
Qed.

(** ** 3. The table phase *)

(** The larger of [g] and what examineF finds from a seed with 2 ^ rt entries in use. *)
Definition fseed (e : nat) (mx rt syms left : Z) (st : Z * PM.t ent) : Z * PM.t ent :=
  let '(g, t) := st in
  let '(v, t1) := exm e mx rt syms left (rt + 1) 0 t in (Z.max g (ex_val (2 ^ rt) v), t1).

Fixpoint fein (e : nat) (mx rt : Z) (numm : PM.t Z) (n : Z) (j : nat) (left : Z) (st : Z * PM.t ent) : Z * PM.t ent :=
  match j with
  | O => st
  | S j' =>
      let st1 := if (rt + 1 <? mx) && memo_nonzero numm (key3 n left (rt + 1)) then fseed e mx rt n left st else st in
      let st2 := if memo_nonzero numm (key3 n left rt) && (n <=? 2 * left)
                 then fseed e mx rt (2 * (n - left)) (2 * (n - left)) st1 else st1 in
      fein e mx rt numm n j' (left + 2) st2
  end.

Fixpoint feout (e : nat) (mx rt : Z) (numm : PM.t Z) (i : nat) (n : Z) (st : Z * PM.t ent) : Z * PM.t ent :=
  match i with
  | O => st
  | S i' => feout e mx rt numm i' (n + 1) (fein e mx rt numm n (Z.to_nat ((n - 1) / 2)) 2 st)
  end.

Definition fast_phase (mx rt syms : Z) (numm : PM.t Z) : Z :=
  fst (feout (Z.to_nat mx + 1) mx rt numm (Z.to_nat (syms - 2)) 3 (2 ^ rt, PM.empty ent)).

Section Phase.
Variables (mx rt B : Z) (numm : PM.t Z).
Hypothesis HS : SEGH mx rt B.

(** The two searches side by side: the same maximum so far, each memo sound. *)
Definition Same (st : Z * PM.t unit) (sf : Z * PM.t ent) : Prop :=
  fst st = fst sf /\ SINV mx rt B st /\ tok B mx rt (snd sf).

Lemma fseed_same : forall syms left st sf, 0 <= syms <= 2 ^ 21 -> 0 <= left <= syms -> Same st sf ->
  Same (examineF (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0 st) (fseed (Z.to_nat mx + 1) mx rt syms left sf).
Proof using HS.
  intros syms left st [g t] Hs Hl (E & HI & Ht). cbn [fst snd] in E, Ht. subst g.
  destruct (call_eq mx rt B HS syms left st Hs Hl HI) as (E & HI' & _).
  destruct (exm_eq B mx rt (Z.to_nat mx + 1) syms left (rt + 1) 0 t (efuel_link_s mx rt B HS) Ht) as (Ev & Ht').
  unfold fseed. destruct (exm (Z.to_nat mx + 1) mx rt syms left (rt + 1) 0 t) as [v t1]. cbn [fst snd] in Ev, Ht'.
  split; [|split; [exact HI' | exact Ht']]. cbn [fst].
  rewrite E, (proj1 (dp_max_ex (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0
                       ltac:(apply Z.pow_nonneg; lia))), Ev.
  reflexivity.
Qed.

Lemma fein_same : forall j n left st sf,
  3 <= n <= 2 ^ 20 -> 0 <= left -> left + 2 * Z.of_nat j <= n + 1 -> Same st sf ->
  Same (einF (Z.to_nat mx + 1) mx rt numm n j left st) (fein (Z.to_nat mx + 1) mx rt numm n j left sf).
Proof using HS.
  assert (H20 : (2:Z) ^ 20 = 1048576) by (vm_compute; reflexivity).
  assert (H21 : (2:Z) ^ 21 = 2097152) by (vm_compute; reflexivity).
  induction j as [|j IH]; intros n left st sf Hn Hl Hj H; cbn [einF fein]; [exact H|]. cbv zeta.
  apply IH; try lia.
  destruct (memo_nonzero numm (key3 n left rt) && (n <=? 2 * left)); [apply fseed_same; try lia|];
    destruct ((rt + 1 <? mx) && memo_nonzero numm (key3 n left (rt + 1))); try exact H;
    apply fseed_same; try lia; exact H.
Qed.

Lemma feout_same : forall i n st sf, 3 <= n -> n + Z.of_nat i <= 2 ^ 20 + 1 -> Same st sf ->
  Same (eoutF (Z.to_nat mx + 1) mx rt numm i n st) (feout (Z.to_nat mx + 1) mx rt numm i n sf).
Proof using HS.
  induction i as [|i IH]; intros n st sf Hn Hi H; cbn [eoutF feout]; [exact H|]. cbv zeta.
  apply IH; try lia. apply fein_same; try lia; [|exact H].
  rewrite Z2Nat.id by (apply Z.div_pos; lia). pose proof (Z.mul_div_le (n - 1) 2 ltac:(lia)). lia.
Qed.
End Phase.

Theorem enough_phase_fast : forall mx rt syms numm, 1 <= rt -> rt + 1 <= mx - 1 -> mx <= 15 -> 3 <= syms <= 1048576 ->
  enough_phase mx rt syms numm = fast_phase mx rt syms numm.
Proof.
  intros mx rt syms numm Hrt Hlt Hmx Hsy.
  assert (HS : SEGH mx rt (mx + rt + 2)) by (unfold SEGH; lia).
  assert (H20 : (2:Z) ^ 20 = 1048576) by (vm_compute; reflexivity).
  rewrite enough_phase_eq by lia. unfold fast_phase.
  refine (proj1 (feout_same mx rt (mx + rt + 2) numm HS (Z.to_nat (syms - 2)) 3 _ _ ltac:(lia) ltac:(lia) _)).
  split; [reflexivity|]. split; [apply sinv_empty, Z.pow_nonneg; lia | apply tok_empty].
Qed.

(** enough_run at a cell whose guards all pass, as one closed computation: the count phase runs once. *)
Theorem enough_run_fast : forall syms root max mx rt,
  ((syms <? 2) || (root <? 1) || (max <? 1))%bool = false ->
  mx = Z.min max (syms - 1) ->
  (syms - 1 >? 2 ^ mx - 1) = false ->
  ((mx >? 32) || (root >? 32) || (syms >? 2 ^ 20))%bool = false ->
  rt = Z.min root mx ->
  (syms <? 2 ^ (rt + 1)) = true ->
  ((1 <=? rt) && (rt + 1 <=? mx - 1) && (mx <=? 15) && (3 <=? syms) && (syms <=? 1048576))%bool = true ->
  enough_run syms root max = (let c := cntR mx syms in Some (fst c, Some (fast_phase mx rt syms (snd c)))).
Proof.
  intros syms root max mx rt G1 Emx G2 G3 Ert G4 G5.
  rewrite (enough_run_open syms root max mx rt G1 Emx G2 G3 Ert G4). cbv zeta.
  repeat (apply andb_prop in G5 as [G5 ?]). rewrite enough_phase_fast by lia. reflexivity.
Qed.
