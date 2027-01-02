(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc KInv KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWarm.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWarmE () := KReplay.lz_vm "##33K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0!t$<6option00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzMW6MWarmE3wst00C!s~t6warmup!v'<3nat02!sEA1!teu8wclasses!t%u2w!veo5!s{$6WARM_LC!yi<andb!vDwarm_chk!t%u4w_c!wCv6kl!t~y3w_L!~0B2".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ------------------------------------------------------------------------- *)
(* The kernel's answers and the replay with the ledger                       *)
(* ------------------------------------------------------------------------- *)

(** The brk's base, which the run never grows. *)
Definition WB0 : Z := 0x10000000.

(** The answer to [e] when the next free mmap address is [nx], and the next one after it. *)
Definition wanswer (nx : Z) (e : ev) : option (Z * Z) :=
  match e with
  | EBrk _ => Some (WB0, nx)
  | EMmap _ len _ flags => if Z.land flags MAP_FIXED =? 0 then Some (nx, nx + round_up_pg len + PGSZ) else None
  | EMprotect _ _ _ => Some (0, nx)
  | _ => None
  end.

(** Run [t] on [wanswer], checking each answer against the ledger and moving the ledger. *)
Fixpoint lrun {R} (fuel : nat) (nx : Z) (L : mled) (t : stree ev Z R) : option (R * Z * mled) :=
  match fuel with
  | O => None
  | S f =>
      match t with
      | SRet r => Some (r, nx, L)
      | SVis e k =>
          match wanswer nx e with
          | Some (z, nx') => if answer_ok L e z then lrun f nx' (event_post L e z) (k z) else None
          | None => None
          end
      end
  end.

Lemma lrun_cpath : forall R fuel nx L (t : stree ev Z R) r nx' L', lrun fuel nx L t = Some (r, nx', L') ->
  cpath L t L' r.
Proof.
  intros R fuel. induction fuel as [|f IH]; intros nx L t r nx' L' H; [discriminate|].
  destruct t as [r0|e k]; cbn [lrun] in H.
  - injection H as E1 _ E3. subst r0 L'. apply cpath_ret.
  - destruct (wanswer nx e) as [[z nx1]|]; [|discriminate].
    destruct (answer_ok L e z) eqn:Ea; [|discriminate].
    eapply cpath_vis; [exact Ea | exact (IH _ _ _ _ _ _ H)].
Qed.

Lemma w_aptr_eqb_true : forall a b, aptr_eqb a b = true -> a = b.
Proof.
  intros [a1 a2] [b1 b2] H. unfold aptr_eqb in H. cbn [fst snd] in H.
  apply andb_true_iff in H as [H1 H2]. apply N.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The warm-up run                                                           *)
(* ------------------------------------------------------------------------- *)

Record wst := mkW { w_cs : mstate; w_nx : Z; w_L : mled }.

(** The invariant: the model state is reachable with the ledger. *)
Definition wok (w : wst) : Prop := creach (w_cs w) (w_L w).

Definition wmalloc (w : wst) (n : Z) : option (wst * option cptr) :=
  if n <? 0 then None else
  match lrun 100000 (w_nx w) (w_L w) (cmalloc (w_cs w) n) with
  | Some ((cs', r), nx', L') =>
      Some (mkW cs' nx' (match r with Some c => set_live (c :: ld_live L') L' | None => L' end), r)
  | None => None
  end.

Definition wfree (w : wst) (c : cptr) : option wst :=
  if existsb (aptr_eqb c) (ld_live (w_L w)) then
    match lrun 100000 (w_nx w) (w_L w) (cfree (w_cs w) (Some c)) with
    | Some (cs', nx', L') => Some (mkW cs' nx' (set_live (ap_remove c (ld_live L')) L'))
    | None => None
    end
  else None.

Lemma wmalloc_ok : forall w n w' r, wok w -> wmalloc w n = Some (w', r) -> wok w'.
Proof.
  intros w n w' r W H. unfold wmalloc in H.
  destruct (n <? 0) eqn:En; [discriminate|]. apply Z.ltb_ge in En.
  destruct (lrun 100000 (w_nx w) (w_L w) (cmalloc (w_cs w) n)) as [[[[cs' r'] nx'] L']|] eqn:E;
    cbv beta iota in H; [|discriminate].
  injection H as <- <-. unfold wok. cbn [w_cs w_L].
  exact (creach_malloc _ _ _ _ _ _ W En (lrun_cpath _ _ _ _ _ _ _ _ E)).
Qed.

Lemma wfree_ok : forall w c w', wok w -> wfree w c = Some w' -> wok w'.
Proof.
  intros w c w' W H. unfold wfree in H.
  destruct (existsb (aptr_eqb c) (ld_live (w_L w))) eqn:Ex; [|discriminate].
  apply existsb_exists in Ex as (x & Hx & Ec). apply w_aptr_eqb_true in Ec. subst x.
  destruct (lrun 100000 (w_nx w) (w_L w) (cfree (w_cs w) (Some c))) as [[[cs' nx'] L']|] eqn:E;
    cbv beta iota in H; [|discriminate].
  injection H as <-. unfold wok. cbn [w_cs w_L].
  exact (creach_free _ _ _ _ _ W Hx (lrun_cpath _ _ _ _ _ _ _ _ E)).
Qed.

(** A size in class [sc]: its largest. *)
Definition wrep (sc : Z) : Z := UNIT * size_class sc - IB.

(** Allocate in class [sc] until a slot 0 of a group with a last index of at least [target] comes back. *)
Fixpoint wgrow (fuel : nat) (w : wst) (sc target : Z) : option (wst * aptr) :=
  match fuel with
  | O => None
  | S f =>
      match wmalloc w (wrep sc) with
      | Some (w', Some c) =>
          match s_slots (w_cs w') !! c with
          | Some (g, Z0) =>
              if target <=? m_last_idx (get_meta_rec (w_cs w') g) then Some (w', g) else wgrow f w' sc target
          | _ => wgrow f w' sc target
          end
      | _ => None
      end
  end.

Fixpoint wtake (k : nat) (w : wst) (n : Z) (acc : list cptr) : option (wst * list cptr) :=
  match k with
  | O => Some (w, acc)
  | S k' => match wmalloc w n with Some (w', Some c) => wtake k' w' n (c :: acc) | _ => None end
  end.

Fixpoint wfrees (l : list cptr) (w : wst) : option wst :=
  match l with
  | [] => Some w
  | c :: l' => match wfree w c with Some w' => wfrees l' w' | None => None end
  end.

(** [gf]: [wgrow]'s fuel (600 in the run).  It is a parameter, so that no lemma's kernel check meets a concrete
    fuel. *)
Definition wfinish (gf : nat) (w : wst) (sc target : Z) : option wst :=
  match wgrow gf w sc target with
  | Some (w1, g) =>
      match wtake (Z.to_nat (m_last_idx (get_meta_rec (w_cs w1) g))) w1 (wrep sc) [] with
      | Some (w2, l) => wfrees l w2
      | None => None
      end
  | None => None
  end.

Fixpoint warmup (gf : nat) (scs : list Z) (w : wst) (target : Z) : option wst :=
  match scs with
  | [] => Some w
  | sc :: scs' => match wfinish gf w sc target with Some w' => warmup gf scs' w' target | None => None end
  end.

Lemma wgrow_ok : forall fuel w sc target w' g, wok w -> wgrow fuel w sc target = Some (w', g) -> wok w'.
Proof.
  induction fuel as [|f IH]; intros w sc target w' g W H; [discriminate|].
  cbn [wgrow] in H.
  destruct (wmalloc w (wrep sc)) as [[w1 [c|]]|] eqn:E; cbv beta iota in H; [|discriminate|discriminate].
  pose proof (wmalloc_ok _ _ _ _ W E) as W1.
  destruct (s_slots (w_cs w1) !! c) as [[g1 [|p|p]]|]; cbv beta iota in H;
    [destruct (target <=? m_last_idx (get_meta_rec (w_cs w1) g1)); cbv beta iota in H;
       [injection H as <- _; exact W1|] | | |];
    exact (IH _ _ _ _ _ W1 H).
Qed.

Lemma wtake_ok : forall k w n acc w' l, wok w -> wtake k w n acc = Some (w', l) -> wok w'.
Proof.
  induction k as [|k IH]; intros w n acc w' l W H; cbn [wtake] in H.
  - injection H as <- _. exact W.
  - destruct (wmalloc w n) as [[w1 [c|]]|] eqn:E; cbv beta iota in H; [|discriminate|discriminate].
    exact (IH _ _ _ _ _ (wmalloc_ok _ _ _ _ W E) H).
Qed.

Lemma wfrees_ok : forall l w w', wok w -> wfrees l w = Some w' -> wok w'.
Proof.
  induction l as [|c l IH]; intros w w' W H; cbn [wfrees] in H.
  - injection H as <-. exact W.
  - destruct (wfree w c) as [w1|] eqn:E; cbv beta iota in H; [|discriminate].
    exact (IH _ _ (wfree_ok _ _ _ W E) H).
Qed.

Lemma wfinish_ok : forall gf w sc target w', wok w -> wfinish gf w sc target = Some w' -> wok w'.
Proof.
  intros gf w sc target w' W H. unfold wfinish in H.
  destruct (wgrow gf w sc target) as [[w1 g]|] eqn:E1; cbv beta iota in H; [|discriminate].
  destruct (wtake (Z.to_nat (m_last_idx (get_meta_rec (w_cs w1) g))) w1 (wrep sc) []) as [[w2 l]|] eqn:E2;
    cbv beta iota in H; [|discriminate].
  exact (wfrees_ok _ _ _ (wtake_ok _ _ _ _ _ _ (wgrow_ok _ _ _ _ _ _ W E1) E2) H).
Qed.

Lemma warmup_ok : forall gf scs w target w', wok w -> warmup gf scs w target = Some w' -> wok w'.
Proof.
  intros gf. induction scs as [|sc scs IH]; intros w target w' W H; cbn [warmup] in H.
  - injection H as <-. exact W.
  - destruct (wfinish gf w sc target) as [w1|] eqn:E; cbv beta iota in H; [|discriminate].
    exact (IH _ _ _ (wfinish_ok _ _ _ _ _ W E) H).
Qed.

Definition w0 : wst := mkW (strip (minit 0 [])) 0x100000000 (led_init []).

Lemma w0_ok : wok w0.
Proof. exact (creach_init []). Qed.

Definition wclasses : list Z := map Z.of_nat (seq 0 45).

(* ------------------------------------------------------------------------- *)
(* A boolean check of warm [] cs                                             *)
(* ------------------------------------------------------------------------- *)

Definition zrange (a n : Z) : list Z := map (fun k => a + Z.of_nat k) (seq 0 (Z.to_nat n)).

Lemma zrange_in : forall a n x, a <= x < a + n -> In x (zrange a n).
Proof.
  intros a n x Hx. unfold zrange. apply in_map_iff. exists (Z.to_nat (x - a)).
  split; [rewrite Z2Nat.id by lia; lia|]. rewrite in_seq. split; [lia|].
  rewrite Nat.add_0_l. apply Z2Nat.inj_lt; lia.
Qed.

Definition bits_inb (m hi : Z) : bool := (0 <=? m) && (m mod 2 =? 0) && (m <? 2 ^ (hi + 1)).

Lemma bits_inb_sound : forall m hi, 0 <= hi -> bits_inb m hi = true -> bits_in m 1 hi.
Proof.
  intros m hi Hhi H. unfold bits_inb in H.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.eqb_eq in H2. apply Z.ltb_lt in H3.
  split; [exact H1|]. intros j Hj.
  destruct (Z_lt_le_dec j 1) as [Hj1|Hj1].
  - exfalso. destruct (Z_lt_le_dec j 0) as [Hn|Hn].
    + rewrite Z.testbit_neg_r in Hj by exact Hn. discriminate.
    + assert (j = 0) as -> by lia. pose proof (Z.bit0_mod m) as B. rewrite Hj, H2 in B. cbn in B. discriminate.
  - split; [exact Hj1|]. destruct (Z_le_gt_dec j hi) as [Hle|Hgt]; [exact Hle|]. exfalso.
    destruct (Z.eq_dec m 0) as [->|Hm0]; [rewrite Z.testbit_0_l in Hj; discriminate|].
    rewrite Z.bits_above_log2 in Hj; [discriminate | exact H1 |].
    apply Z.log2_lt_pow2 in H3; lia.
Qed.

Definition slot_okb (cs : mstate) (g : aptr) (i : Z) : bool :=
  match s_slots cs !! slot_of cs g i with Some (g', i') => aptr_eqb g' g && (i' =? i) | None => false end.

Definition wg_chk (cs : mstate) (sc : Z) (g base : aptr) : bool :=
  (m_sizeclass (get_meta_rec cs g) =? sc) && optr_eqb (m_next (get_meta_rec cs g)) (Some g)
  && (WARM_L <=? m_last_idx (get_meta_rec cs g)) && (m_last_idx (get_meta_rec cs g) <=? 31)
  && (group_active_idx cs base =? m_last_idx (get_meta_rec cs g))
  && bits_inb (m_avail (get_meta_rec cs g)) (m_last_idx (get_meta_rec cs g))
  && bits_inb (m_freed (get_meta_rec cs g)) (m_last_idx (get_meta_rec cs g))
  && (Z.land (m_avail (get_meta_rec cs g)) (m_freed (get_meta_rec cs g)) =? 0)
  && forallb (slot_okb cs g) (zrange 0 (m_last_idx (get_meta_rec cs g) + 1))
  && forallb (free_bit (get_meta_rec cs g)) (zrange 1 (m_last_idx (get_meta_rec cs g))).

Definition wsc_chk (cs : mstate) (sc : Z) : bool :=
  match active cs sc with
  | Some g => match m_mem (get_meta_rec cs g) with Some base => wg_chk cs sc g base | None => false end
  | None => false
  end.

Definition warm_chk (cs : mstate) : bool := forallb (wsc_chk cs) (zrange 0 (WARM_SC + 1)).

Lemma wg_chk_sound : forall cs sc g base, active cs sc = Some g -> m_mem (get_meta_rec cs g) = Some base ->
  wg_chk cs sc g base = true ->
  wgroup cs sc g base
  /\ forall i, 1 <= i <= m_last_idx (get_meta_rec cs g) -> free_bit (get_meta_rec cs g) i = true.
Proof.
  intros cs sc g base Ha Hm H. unfold wg_chk in H.
  apply andb_true_iff in H as [H C10]. apply andb_true_iff in H as [H C9].
  apply andb_true_iff in H as [H C8]. apply andb_true_iff in H as [H C7].
  apply andb_true_iff in H as [H C6]. apply andb_true_iff in H as [H C5].
  apply andb_true_iff in H as [H C4]. apply andb_true_iff in H as [H C3].
  apply andb_true_iff in H as [C1 C2].
  apply Z.eqb_eq in C1. apply Z.leb_le in C3. apply Z.leb_le in C4. apply Z.eqb_eq in C5. apply Z.eqb_eq in C8.
  rewrite forallb_forall in C9, C10.
  assert (C2' : m_next (get_meta_rec cs g) = Some g).
  { destruct (m_next (get_meta_rec cs g)) as [x|]; [|discriminate].
    change (aptr_eqb x g = true) in C2. apply w_aptr_eqb_true in C2. subst x. reflexivity. }
  assert (HL : 0 <= m_last_idx (get_meta_rec cs g)) by (unfold WARM_L in C3; lia).
  split.
  - constructor.
    + exact Ha.
    + exact Hm.
    + exact C1.
    + exact C2'.
    + split; [exact C3 | exact C4].
    + exact C5.
    + exact (bits_inb_sound _ _ HL C6).
    + exact (bits_inb_sound _ _ HL C7).
    + exact C8.
    + intros i Hi.
      assert (Hin : In i (zrange 0 (m_last_idx (get_meta_rec cs g) + 1))) by (apply zrange_in; lia).
      pose proof (C9 i Hin) as S. unfold slot_okb in S.
      destruct (s_slots cs !! slot_of cs g i) as [[g' i']|]; [|discriminate]. cbv beta iota in S.
      apply andb_true_iff in S as [S1 S2]. apply w_aptr_eqb_true in S1. apply Z.eqb_eq in S2. subst g' i'.
      reflexivity.
  - intros i Hi.
    assert (Hin : In i (zrange 1 (m_last_idx (get_meta_rec cs g)))) by (apply zrange_in; lia).
    exact (C10 i Hin).
Qed.

Lemma warm_chk_sound : forall cs, warm_chk cs = true -> warm [] cs.
Proof.
  intros cs H. unfold warm_chk in H. rewrite forallb_forall in H.
  assert (G : forall sc, 0 <= sc <= WARM_SC -> exists g base, active cs sc = Some g /\ wgroup cs sc g base
             /\ forall i, 1 <= i <= m_last_idx (get_meta_rec cs g) -> free_bit (get_meta_rec cs g) i = true).
  { intros sc Hsc.
    assert (Hin : In sc (zrange 0 (WARM_SC + 1))) by (apply zrange_in; lia).
    pose proof (H sc Hin) as Hs. unfold wsc_chk in Hs.
    destruct (active cs sc) as [g|] eqn:Ha; [|discriminate].
    destruct (m_mem (get_meta_rec cs g)) as [base|] eqn:Hm; [|discriminate].
    destruct (wg_chk_sound cs sc g base Ha Hm Hs) as [W F].
    exists g, base. split; [reflexivity | split; [exact W | exact F]]. }
  unfold warm. split; [| split].
  - intros sc Hsc. destruct (G sc Hsc) as (g & base & _ & W & _). exists g, base. exact W.
  - constructor.
  - intros sc g base i Hsc W Hal. exfalso. destruct (G sc Hsc) as (g0 & b0 & Ha0 & _ & F).
    rewrite (wg_active _ _ _ _ W) in Ha0. injection Ha0 as <-.
    destruct Hal as (Hi & Hav & Hfr). pose proof (F i Hi) as Fb. unfold free_bit in Fb.
    rewrite Hav, Hfr in Fb. discriminate.
Qed.

(* ------------------------------------------------------------------------- *)
(* A boolean check of the ledger facts KL needs                              *)
(* ------------------------------------------------------------------------- *)

(** The least ceiling ([Ceiling.alloc_ceiling_ge]). *)
Definition CEIL_LO : Z := 0x7fff7f800000.

(** The ledger's mapped regions: groups, then meta areas, each as (start, mapped length). *)
Definition zmaps (L : mled) : list (Z * Z) :=
  map (fun g => (fst g, mmap_len (snd g))) (ld_groups L)
  ++ map (fun m => (fst (fst m), mmap_len (snd (fst m)))) (ld_metas L).

(** Each meta area's pages from [1 + k] on: not yet made writable. *)
Definition zna (L : mled) : list (Z * Z) :=
  map (fun m => (fst (fst m) + (1 + snd m) * PGSZ, mmap_len (snd (fst m)) - (1 + snd m) * PGSZ)) (ld_metas L).

Definition grp_okb (g : Z * Z) : bool :=
  (0 <? snd g) && (snd g <? LEN_MAX) && (0 <? fst g) && (fst g mod PGSZ =? 0)
  && (fst g + mmap_len (snd g) <=? CEIL_LO).

Definition meta_okb (m : Z * Z * Z) : bool :=
  grp_okb (fst m) && (0 <=? snd m) && ((1 + snd m) * PGSZ <=? mmap_len (snd (fst m))).

Definition iv_okb (p : Z * Z) : bool := (0 <? fst p) && (0 <? snd p) && (fst p + snd p <=? CEIL_LO).

Fixpoint pw_okb (l : list (Z * Z)) : bool :=
  match l with
  | [] => true
  | p :: l' => forallb (fun q => iv_disjoint (fst p) (snd p) (fst q) (snd q)) l' && pw_okb l'
  end.

Fixpoint nodupb (l : list Z) : bool :=
  match l with
  | [] => true
  | x :: l' => negb (existsb (Z.eqb x) l') && nodupb l'
  end.

Definition kl_chk (L : mled) : bool :=
  match ld_resv L with [] => true | _ => false end
  && match ld_brkreg L with None => true | _ => false end
  && match ld_brk L with BPDead => true | _ => false end
  && forallb grp_okb (ld_groups L) && forallb meta_okb (ld_metas L)
  && forallb iv_okb (zmaps L)
  && nodupb (map fst (ld_groups L) ++ map (fun m => fst (fst m)) (ld_metas L))
  && pw_okb (zmaps L).

Lemma nodupb_sound : forall l, nodupb l = true -> List.NoDup l.
Proof.
  induction l as [|x l IH]; intros H; [constructor|]. cbn [nodupb] in H.
  apply andb_true_iff in H as [H1 H2]. constructor; [| exact (IH H2)].
  intros Hin. apply negb_true_iff in H1.
  assert (existsb (Z.eqb x) l = true) by (apply existsb_exists; exists x; split; [exact Hin | apply Z.eqb_refl]).
  congruence.
Qed.

Lemma went_lo_hi : forall b n, 0 <= b < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> elo (went b n) = b /\ ehi (went b n) = b + n.
Proof. intros b n Hb Hn. unfold elo, ehi, went. cbn [fst snd]. rewrite !unsigned_wz by lia. split; reflexivity. Qed.

Lemma pw_okb_sound : forall l, Forall (fun p => 0 < fst p /\ 0 < snd p /\ fst p + snd p <= CEIL_LO) l ->
  pw_okb l = true -> pwdisj (map (fun p => went (fst p) (snd p)) l).
Proof.
  induction l as [|p l IH]; intros F H; cbn [map]; [constructor|].
  cbn [pw_okb] in H. apply andb_true_iff in H as [H1 H2].
  pose proof (List.Forall_inv F) as Fp. pose proof (List.Forall_inv_tail F) as Fl.
  constructor; [| exact (IH Fl H2)].
  intros e' He'. apply in_map_iff in He' as (q & <- & Hq). cbv beta.
  rewrite forallb_forall in H1. pose proof (H1 q Hq) as D. unfold iv_disjoint in D.
  rewrite List.Forall_forall in Fl. pose proof (Fl q Hq) as Fq.
  destruct Fp as (P1 & P2 & P3). destruct Fq as (Q1 & Q2 & Q3). unfold CEIL_LO in P3, Q3.
  destruct (went_lo_hi (fst p) (snd p) ltac:(lia) ltac:(lia)) as [Ep1 Ep2].
  destruct (went_lo_hi (fst q) (snd q) ltac:(lia) ltac:(lia)) as [Eq1 Eq2].
  unfold edisj. rewrite Ep1, Ep2, Eq1, Eq2.
  apply orb_true_iff in D as [D|D]; apply Z.leb_le in D; [left | right]; lia.
Qed.

Section KLB.
Context {CE : Ceiling}.

Definition wmaps (L : mled) (mo : Model) : VmMaps :=
  mkVmMapsFull [] (map (fun p => went (fst p) (snd p)) (zmaps L)) (map (fun p => went (fst p) (snd p)) (zna L))
    (wz WB0) (wz WB0) (vm_limit (m_vmmaps mo)) (wz 0) (wz (alloc_ceiling + stack_max_size)).

Lemma kl_of : forall L pbrk mo, kl_chk L = true -> minv mo -> m_halted mo = None ->
  KL L pbrk (with_vmmaps (wmaps L mo) mo).
Proof.
  intros L pbrk mo H Hm Hh. unfold kl_chk in H.
  apply andb_true_iff in H as [H K8]. apply andb_true_iff in H as [H K7].
  apply andb_true_iff in H as [H K6]. apply andb_true_iff in H as [H K5].
  apply andb_true_iff in H as [H K4]. apply andb_true_iff in H as [H K3].
  apply andb_true_iff in H as [K1 K2].
  destruct (ld_resv L) eqn:ER; [|discriminate].
  destruct (ld_brkreg L) as [[b0 l0]|] eqn:EB; [discriminate|].
  destruct (ld_brk L) eqn:EP; try discriminate.
  rewrite forallb_forall in K4, K5, K6.
  assert (Eh : m_vmmaps (with_vmmaps (wmaps L mo) mo) = wmaps L mo) by reflexivity.
  pose proof alloc_ceiling_ge as CG. pose proof alloc_ceiling_le as CL.
  assert (ZM : forall b n, In (b, n) (zmaps L) -> In (went b n) (vm_maps (wmaps L mo))).
  { intros b n Hin. unfold wmaps. cbn [vm_maps]. apply in_map_iff. exists (b, n). split; [reflexivity | exact Hin]. }
  constructor.
  - exact Hm.
  - exact Hh.
  - rewrite Eh. split.
    + intros e He. unfold wmaps in He. cbn [vm_maps] in He. apply in_map_iff in He as (p & <- & Hp). cbv beta.
      pose proof (K6 p Hp) as Ip. unfold iv_okb in Ip.
      apply andb_true_iff in Ip as [Ip I3]. apply andb_true_iff in Ip as [I1 I2].
      apply Z.ltb_lt in I1. apply Z.ltb_lt in I2. apply Z.leb_le in I3. unfold CEIL_LO in I3.
      destruct (went_lo_hi (fst p) (snd p) ltac:(lia) ltac:(lia)) as [E1 E2]. rewrite E1, E2. lia.
    + unfold wmaps. cbn [vm_maps]. apply pw_okb_sound; [| exact K8].
      apply List.Forall_forall. intros p Hp. pose proof (K6 p Hp) as Ip. unfold iv_okb in Ip.
      apply andb_true_iff in Ip as [Ip I3]. apply andb_true_iff in Ip as [I1 I2].
      apply Z.ltb_lt in I1. apply Z.ltb_lt in I2. apply Z.leb_le in I3. lia.
  - rewrite Eh, ER. apply List.incl_refl. (* Stock Rocq 9.2's List declares no reflexive
                                              relation instance for [incl], so [reflexivity] has none to use *)
  - rewrite Eh. intros e He. destruct He.
  - rewrite Eh. unfold wmaps. cbn [vm_start_brk vm_brk]. rewrite unsigned_wz by (unfold WB0; lia).
    unfold WB0, PGSZ. split; [lia|]. split; [reflexivity|]. split; lia.
  - intros b l Hin. pose proof (K4 _ Hin) as G. unfold grp_okb in G. cbn [fst snd] in G.
    apply andb_true_iff in G as [G G5]. apply andb_true_iff in G as [G G4].
    apply andb_true_iff in G as [G G3]. apply andb_true_iff in G as [G1 G2].
    apply Z.ltb_lt in G1. apply Z.ltb_lt in G2. apply Z.ltb_lt in G3. apply Z.eqb_eq in G4. apply Z.leb_le in G5.
    unfold CEIL_LO in G5.
    split; [lia|]. split; [lia|]. split; [exact G4|]. split; [lia|]. split.
    + rewrite Eh. apply ZM. unfold zmaps. apply in_or_app. left. apply in_map_iff. exists (b, l).
      split; [reflexivity | exact Hin].
    + intros b1 l1 E. rewrite EB in E. discriminate.
  - intros b l k Hin. pose proof (K5 _ Hin) as G. unfold meta_okb, grp_okb in G. cbn [fst snd] in G.
    apply andb_true_iff in G as [G G7]. apply andb_true_iff in G as [G G6].
    apply andb_true_iff in G as [G G5]. apply andb_true_iff in G as [G G4].
    apply andb_true_iff in G as [G G3]. apply andb_true_iff in G as [G1 G2].
    apply Z.ltb_lt in G1. apply Z.ltb_lt in G2. apply Z.ltb_lt in G3. apply Z.eqb_eq in G4. apply Z.leb_le in G5.
    apply Z.leb_le in G6. apply Z.leb_le in G7. unfold CEIL_LO in G5.
    split; [lia|]. split; [lia|]. split; [exact G4|]. split; [lia|]. split; [exact G6|]. split; [exact G7|].
    split; [| split].
    + rewrite Eh. apply ZM. unfold zmaps. apply in_or_app. right. apply in_map_iff. exists (b, l, k).
      split; [reflexivity | exact Hin].
    + intros b1 l1 E. rewrite EB in E. discriminate.
    + intros q Hq1 Hq2. rewrite Eh.
      exists (went (b + (1 + k) * PGSZ) (mmap_len l - (1 + k) * PGSZ)). split.
      * unfold wmaps. cbn [vm_noaccess]. apply in_map_iff.
        exists (b + (1 + k) * PGSZ, mmap_len l - (1 + k) * PGSZ). split; [reflexivity|].
        unfold zna. apply in_map_iff. exists (b, l, k). split; [reflexivity | exact Hin].
      * unfold PGSZ in *.
        destruct (went_lo_hi (b + (1 + k) * 4096) (mmap_len l - (1 + k) * 4096) ltac:(lia) ltac:(lia))
          as [E1 E2].
        rewrite E1, E2. lia.
  - exact (nodupb_sound _ K7).
  - intros b l E. rewrite EB in E. discriminate.
  - rewrite EP. exact I.
  - rewrite Eh. unfold alloc_top, wmaps. cbn [vm_init_sp].
    rewrite unsigned_wz by (unfold stack_max_size; lia). lia.
  -
    unfold KLV. rewrite Eh. split; [|split].
    + change (vm_start_brk (wmaps L mo)) with (wz WB0).
      rewrite unsigned_wz by (unfold WB0; lia). unfold WB0, VLO, PGSZ. lia.
    + exists []. split; [|intros e He; destruct He].
      assert (Ht : vdso_top (wmaps L mo) <= 0).
      { unfold vdso_top, mmap_top, page_round_down_Z.
        change (vm_mmap_base (wmaps L mo)) with (wz 0).
        rewrite (unsigned_wz 0) by lia.
        set (X := Z.min _ _).
        assert (HX : X <= 0) by apply Z.le_min_l.
        assert (HQ : X / page_size <= 0) by (apply Z.div_le_upper_bound; unfold page_size; lia).
        unfold page_size in *. lia. }
      pose proof (vdso_len_bounds (m_kernel (with_vmmaps (wmaps L mo) mo))) as VB.
      assert (Hv : vdso_reserved (m_kernel (with_vmmaps (wmaps L mo) mo)) (vdso_top (wmaps L mo)) = []).
      { unfold vdso_reserved. cbv zeta.
        rewrite (proj2 (Z.ltb_lt _ _)); [reflexivity|]. unfold page_size in *. lia. }
      rewrite Hv. reflexivity.
    + intros b l _. reflexivity.
Qed.

End KLB.

(* ------------------------------------------------------------------------- *)
(* The warm-up's result                                                      *)
(* ------------------------------------------------------------------------- *)

(** The warm-up run and both checks, computed.  The statement names the run itself (no constant for it), so that
    no later conversion can unfold the run in the kernel. *)
Lemma wu_chk_true :
  match warmup 600 wclasses w0 WARM_L with Some w => warm_chk (w_cs w) && kl_chk (w_L w) | None => false end = true.
Proof. ltac2:(KReplay.run1z (kr_t_MWarmE ()) [] "##Jxp%1p'2g0000g000JS1!s-$jS11O2g001JQ!s8$1dg002F!s3%3^g0057S12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%fg005VO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$2g0065g007Pg008eO4g00:=g00:[g00<6f0!sL&=Mg00>f!s6%O2g00@<i201xi211wn10112000021012100Q11O3do").
Qed.

Theorem warm_exists : exists cs L, warm [] cs /\ creach cs L /\
  forall (CE : Ceiling) pbrk mo, minv mo -> m_halted mo = None ->
    exists mo', m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ KL L pbrk mo'.
Proof.
  pose proof wu_chk_true as C.
  destruct (warmup 600 wclasses w0 WARM_L) as [w|] eqn:EW; [|discriminate].
  apply andb_true_iff in C as [C1 C2].
  exists (w_cs w), (w_L w). split; [exact (warm_chk_sound _ C1)|].
  split; [exact (warmup_ok _ _ _ _ _ w0_ok EW)|].
  intros CE pbrk mo Hm Hh. exists (with_vmmaps (wmaps (w_L w) mo) mo).
  split; [reflexivity|]. split; [reflexivity|]. exact (kl_of (w_L w) pbrk mo C2 Hm Hh).
Qed.
