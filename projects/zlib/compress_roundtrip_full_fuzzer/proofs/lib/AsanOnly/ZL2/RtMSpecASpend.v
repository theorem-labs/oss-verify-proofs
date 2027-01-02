(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMSpecASpend — NR-b (          ,           route (ii),        s4): the SPEND of a model tree, and the
      grant spend of the ASan whole program.                ,              NEW.

    [tsp c t g B]: along every path of [t], the costs [c n] of the nodes met sum to at most [g], and at a leaf [r]
    at least [B r] of [g] is left.  A pure tree fact (no model state, no step relation): it bounds every path, so
    every path of every step relation.  The cost used by the no-refusal theorem (NR-a) is [gcost]: the length of an
    anonymous non-fixed map (the allocator's secondary grant, Lib/Nodes NMmap 0 l _ 34), 0 at every other node.

    This file: the tree laws ([tsp_mono], [tsp_bind], [tsp_bind_all] with Driver_rt's [tall]), the monad laws at a
    state ([msp_*]), the loop law with an invariant ([msp_loop]), and the ASan allocator's entry points' spends. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.RtPairA Asan.ZL2.RtMSpecA
  AsanOnly.ZL2.RtMSpecAPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2.RtMSpecALaws.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

(** ** 1. The spend of a tree *)
Section Tree.
Variable c : node -> Z.
Hypothesis c_nn : forall n, 0 <= c n.

Fixpoint tsp {R} (t : itree node R) (g : Z) (B : R -> Z) : Prop :=
  match t with
  | Ret r => B r <= g
  | Vis n k => c n <= g /\ forall rsp, tsp (k rsp) (g - c n) B
  | Pick k => forall bs, tsp (k bs) g B
  end.

Lemma tsp_mono : forall {R} (t : itree node R) g g' (B B' : R -> Z), g <= g' -> (forall r, B' r <= B r) ->
  tsp t g B -> tsp t g' B'.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; cbn; intros g g' B B' Hg HB H.
  - specialize (HB r). lia.
  - destruct H as [H1 H2]. split; [lia|]. intros rsp. eapply IH; [| exact HB| exact (H2 rsp)]. lia.
  - intros bs. eapply IH; [exact Hg| exact HB| exact (H bs)].
Qed.

Lemma tsp_bind : forall {A B} (t : itree node A) (f : A -> itree node B) g (B1 : A -> Z) (B2 : B -> Z),
  tsp t g B1 -> (forall a, tsp (f a) (B1 a) B2) -> tsp (bind node t f) g B2.
Proof.
  intros A B t f. induction t as [r|n k IH|k IH]; cbn; intros g B1 B2 H F.
  - eapply tsp_mono; [exact H| | exact (F r)]. intros r'; lia.
  - destruct H as [H1 H2]. split; [exact H1|]. intros rsp. exact (IH rsp _ B1 B2 (H2 rsp) F).
  - intros bs. exact (IH bs _ B1 B2 (H bs) F).
Qed.

Lemma tsp_bind_all : forall {A B} (P : A -> Prop) (t : itree node A) (f : A -> itree node B) g (B1 : A -> Z)
    (B2 : B -> Z),
  tsp t g B1 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.tall P t -> (forall
    a, P a -> tsp (f a) (B1 a) B2) -> tsp (bind node t f) g B2.
Proof.
  intros A B P t f. induction t as [r|n k IH|k IH]; cbn; intros g B1 B2 H HP F.
  - eapply tsp_mono; [exact H| | exact (F r HP)]. intros r'; lia.
  - destruct H as [H1 H2]. split; [exact H1|]. intros rsp. exact (IH rsp _ B1 B2 (H2 rsp) (HP rsp) F).
  - intros bs. exact (IH bs _ B1 B2 (H bs) (HP bs) F).
Qed.

(** ** 2. The monad at a state *)
Context {St : Type}.

Definition lift {A} (B : A -> St -> Z) (e : exc (A * St)) : Z :=
  match e with Unr => 0 | Ok (a, s') => B a s' end.

Definition msp {A} (m : M St A) (s : St) (g : Z) (B : A -> St -> Z) : Prop := tsp (m s) g (lift B).

Lemma msp_mono : forall {A} (m : M St A) s g g' (B B' : A -> St -> Z), g <= g' -> (forall a s', B' a s' <= B a s') ->
  msp m s g B -> msp m s g' B'.
Proof.
  intros A m s g g' B B' Hg HB H. unfold msp in *. eapply tsp_mono; [exact Hg| | exact H].
  intros [|[a s']]; cbn; [lia| apply HB].
Qed.

Lemma msp_ret : forall {A} (a : A) s g (B : A -> St -> Z), B a s <= g -> msp (mret a) s g B.
Proof. intros A a s g B H. unfold msp, mret. cbn. exact H. Qed.

Lemma msp_unr : forall {A} s g (B : A -> St -> Z), 0 <= g -> msp munr s g B.
Proof. intros A s g B H. unfold msp, munr. cbn. exact H. Qed.

Lemma msp_bind : forall {A C} (m : M St A) (f : A -> M St C) s g (B1 : A -> St -> Z) (B2 : C -> St -> Z),
  msp m s g B1 -> (forall a s', msp (f a) s' (B1 a s') B2) -> msp (mbind m f) s g B2.
Proof.
  intros A C m f s g B1 B2 H F. unfold msp, mbind, ebind in *.
  eapply (tsp_bind (m s) _ g (lift B1) (lift B2) H).
  intros [|[a s']]; cbn [lift].
  - cbn. lia.
  - exact (F a s').
Qed.

(** bind with an invariant on the Ok leaves (Driver_rt's [okP]) *)
Lemma msp_bind_all : forall {A C} (P : A -> Prop) (m : M St A) (f : A -> M St C) s g (B1 : A -> St -> Z)
    (B2 : C -> St -> Z),
  msp m s g B1 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.tall
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.okP (St := St) P) (m s) ->
  (forall a s', P a -> msp (f a) s' (B1 a s') B2) -> msp (mbind m f) s g B2.
Proof.
  intros A C P m f s g B1 B2 H HA F. unfold msp, mbind, ebind in *.
  eapply (tsp_bind_all (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.okP P) (m
    s) _ g (lift B1) (lift B2) H HA).
  intros [|[a s']] HP; cbn [lift].
  - cbn. lia.
  - exact (F a s' HP).
Qed.

Lemma msp_sys : forall {A} n (dec : resp -> option A) s g (B : A -> St -> Z),
  c n <= g -> 0 <= g - c n -> (forall a, B a s <= g - c n) -> msp (msys n dec) s g B.
Proof.
  intros A n dec s g B H1 H2 H3. unfold msp, msys, enode. cbn. split; [exact H1|].
  intros rsp. destruct (dec rsp) as [a|]; cbn; [apply H3| exact H2].
Qed.

Lemma msp_pick : forall k s g (B : list Z -> St -> Z), (forall bs, B (fit k bs) s <= g) -> msp (mpick k) s g B.
Proof. intros k s g B H. unfold msp, mpick. cbn. intros bs. apply H. Qed.

Lemma msp_get : forall s g (B : St -> St -> Z), B s s <= g -> msp mget s g B.
Proof. intros s g B H. unfold msp, mget. cbn. exact H. Qed.

Lemma msp_upd : forall f s g (B : unit -> St -> Z), B tt (f s) <= g -> msp (mupd f) s g B.
Proof. intros f s g B H. unfold msp, mupd. cbn. exact H. Qed.

(** the loop, with an invariant [I] on its state, a budget [G] at each state, and the body's spend from G x down
    to G x' at each continuing leaf *)
Lemma msp_loop : forall {X R} (I : X -> Prop) (G : X -> Z) (body : X -> M St (X + R)) (B : R -> St -> Z),
  (forall x, I x -> 0 <= G x) -> (forall v s', 0 <= B v s') ->
  (forall x s, I x ->
     msp (body x) s (G x) (fun r s' => match r with inl x' => G x' | inr v => B v s' end)
     /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.tall
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.okP (St := St) (fun r =>
       match r with inl x' => I x' | inr _ => True end)) (body x s)) ->
  forall fuel x s, I x -> msp (mloop fuel body x) s (G x) B.
Proof.
  intros X R I G body B HG HB HS fuel. induction fuel as [|fuel IH]; intros x s Hx; cbn [mloop].
  - apply msp_unr. apply HG. exact Hx.
  - destruct (HS x s Hx) as [H1 H2].
    eapply (msp_bind_all (fun r => match r with inl x' => I x' | inr _ => True end)); [exact H1| exact H2|].
    intros [x'|v] s' Hp; cbn.
    + exact (IH x' s' Hp).
    + apply msp_ret. lia.
Qed.

(** a budget shifted by [k] leaves [k] more at every leaf *)
Lemma tsp_shift : forall {R} (t : itree node R) g (B : R -> Z) k, 0 <= k -> tsp t g B -> tsp t (g + k) (fun r => B r + k).
Proof.
  intros R t. induction t as [r|n kk IH|kk IH]; cbn; intros g B k Hk H.
  - lia.
  - destruct H as [H1 H2]. split; [lia|]. intros rsp. replace (g + k - c n) with (g - c n + k) by lia.
    exact (IH rsp _ B k Hk (H2 rsp)).
  - intros bs. exact (IH bs _ B k Hk (H bs)).
Qed.

(** a uniform bound: [m] spends at most [D] on every path, from every state *)
Definition costs {A} (m : M St A) (D : Z) : Prop :=
  forall s g (B : A -> St -> Z), D <= g -> (forall a s', B a s' <= g - D) -> msp m s g B.

Lemma costs_mono : forall {A} (m : M St A) D D', D <= D' -> costs m D -> costs m D'.
Proof.
  intros A m D D' HD H s g B H1 H2. apply H; [lia| intros a s'; specialize (H2 a s'); lia].
Qed.

(** a state-wise spend bound with nothing asked at the leaves is a uniform bound *)
Lemma costs_of_msp : forall {A} (m : M St A) D, (forall s, msp m s D (fun _ _ => 0)) -> costs m D.
Proof.
  intros A m D H s g B H1 H2. specialize (H s). unfold msp in *.
  pose proof (tsp_shift (m s) D (lift (fun _ _ => 0)) (g - D) ltac:(lia) H) as H'.
  eapply tsp_mono; [| | exact H']; [lia|]. intros [|[a s']]; cbn; [lia| specialize (H2 a s'); lia].
Qed.

Lemma costs_ret : forall {A} (a : A), costs (mret a) 0.
Proof. intros A a s g B H1 H2. apply msp_ret. specialize (H2 a s). lia. Qed.

Lemma costs_unr : forall {A}, costs (A := A) munr 0.
Proof. intros A s g B H1 H2. apply msp_unr. lia. Qed.

Lemma costs_bind : forall {A C} (m : M St A) (f : A -> M St C) D1 D2, 0 <= D1 -> 0 <= D2 ->
  costs m D1 -> (forall a, costs (f a) D2) -> costs (mbind m f) (D1 + D2).
Proof.
  intros A C m f D1 D2 N1 N2 H F s g B H1 H2.
  apply (msp_bind m f s g (fun _ _ => g - D1) B).
  - apply H; [lia| intros; lia].
  - intros a s'. apply F; [lia| intros a' s''; specialize (H2 a' s''); lia].
Qed.

(** bind with an invariant on the first part's Ok leaves *)
Lemma costs_bind_all : forall {A C'} (P : A -> Prop) (m : M St A) (f : A -> M St C') D1 D2, 0 <= D1 -> 0 <= D2 ->
  costs m D1 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.Mall P m -> (forall
    a, P a -> costs (f a) D2) -> costs (mbind m f) (D1 + D2).
Proof.
  intros A C' P m f D1 D2 N1 N2 H HA F s g B H1 H2.
  apply (msp_bind_all P m f s g (fun _ _ => g - D1) B).
  - apply H; [lia| intros; lia].
  - exact (HA s).
  - intros a s' Hp. apply F; [exact Hp| lia| intros a' s''; specialize (H2 a' s''); lia].
Qed.

Lemma costs_sys : forall {A} n (dec : resp -> option A), costs (msys n dec) (c n).
Proof.
  intros A n dec s g B H1 H2. apply msp_sys; [exact H1| lia| intros a; apply H2].
Qed.

Lemma costs_pick : forall k, costs (mpick k) 0.
Proof. intros k s g B H1 H2. apply msp_pick. intros bs. specialize (H2 (fit k bs) s). lia. Qed.

Lemma costs_get : costs mget 0.
Proof. intros s g B H1 H2. apply msp_get. specialize (H2 s s). lia. Qed.

Lemma costs_upd : forall f, costs (mupd f) 0.
Proof. intros f s g B H1 H2. apply msp_upd. specialize (H2 tt (f s)). lia. Qed.

Lemma costs_if : forall {A} (b : bool) (m1 m2 : M St A) D, costs m1 D -> costs m2 D -> costs (if b then m1 else m2) D.
Proof. intros A [] m1 m2 D H1 H2; assumption. Qed.

(** a loop whose body spends nothing spends nothing *)
Lemma costs_loop0 : forall {X R} (body : X -> M St (X + R)), (forall x, costs (body x) 0) ->
  forall fuel x, costs (mloop fuel body x) 0.
Proof.
  intros X R body H fuel. induction fuel as [|fuel IH]; intros x; cbn [mloop]; [apply costs_unr|].
  eapply (costs_mono _ (0 + 0)); [lia|]. apply costs_bind; [lia| lia| apply H|].
  intros [x'|v]; [apply IH| apply costs_ret].
Qed.
End Tree.

(** ** 2. The grant cost, and the ASan allocator's entry points
    r1 (NR-a): [gcost] also COUNTS grants ([KG] per grant, for the placement half) and puts a penalty [PEN], above
    any spend the program has, on every memory node that is NOT one of the allocator's five good shapes: a grant
    (an anonymous non-fixed rw map), a fixed rw map inside R or PAB, the unmap of a releasable range, and the
    DONTNEED madvise of a shadow range.  So a spend bound below PEN also says that every memory node met is good. *)
Notation KG := (2 ^ 30).
Definition PEN : Z := 2 ^ 62.
Definition A_LSH_LO : Z := 0x7fff7000.
Definition A_LSH_HI : Z := 0x8fff7000.
Definition A_HSH_LO : Z := 0x2008fff7000.
Definition A_HSH_HI : Z := 0x10007fff8000.

Section Gcost.
Context {AR__ : AsanRes}.
Definition in_rng (lo hi a l : Z) : bool := (lo <=? a) && (a + l <=? hi).
Definition good_fixed (a l : Z) : bool :=
  (a mod 4096 =? 0) && (0 <? l) && (in_rng a_rb (a_rb + A_RSZ) a l || in_rng a_pab (a_pab + A_PABSZ) a l).
Definition good_madv (a l : Z) : bool :=
  (a mod 4096 =? 0) && (0 <? l) && (in_rng A_LSH_LO A_LSH_HI a l || in_rng A_HSH_LO A_HSH_HI a l).
(* NR-a (      ): a good release starts at or above 0 (a word that does not wrap), a good grant asks for a positive
   length, and the only non-memory nodes priced 0 are the observable ones and the exit; every other node is PEN *)
Definition good_unmap (a l : Z) : bool := (0 <=? a) && a_rel_ok a l && (a mod 4096 =? 0) && (0 <? l).

Definition gcost (n : node) : Z :=
  match n with
  | NMmap a l p f =>
      if (a =? 0) && (f =? A_ANON) && (p =? A_PROT) && (0 <? l) then Z.max 0 l + KG
      else if (f =? A_FIXED) && (p =? A_PROT) && good_fixed a l then 0 else PEN
  | NMunmap a l => if good_unmap a l then 0 else PEN
  | NMadvise a l v => if (v =? A_DONTNEED) && good_madv a l then 0 else PEN
  | NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NExit _ => 0
  (*         (               (c)): the observable nodes of ZL2/RtPairA's obs_node that the v6 harness (fstat,
     getcwd) and the 7706 driver main (NOpenR) add are priced 0 like the others *)
  | NFstat _ _ | NGetcwd _ _ | NOpenR _ => 0
  | _ => PEN
  end.

Lemma gcost_nn : forall n, 0 <= gcost n.
Proof.
  intros []; cbn [gcost]; unfold PEN; try lia;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.
End Gcost.

Section AllocA.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.
Local Notation C := (costs gcost (St := St)).

(** the secondary size's grant cost: the bytes of the map plus one count, 0 for a primary size *)
Definition a_dcost (n : Z) : Z := if a_from_primary n then 0 else a_smsz n + KG.

Lemma smsz_nn : forall n, 0 <= a_smsz n.
Proof.
  intros n. unfold a_smsz, a_pg_up. pose proof (Z.div_pos (a_needed n + a_rz_size n + 4095) 4096).
  unfold a_needed, a_rounded, a_rz_size in *.
  assert (0 <= 8 * ((Z.max (Z.max n 1) 8 + 7) / 8)) by (apply Z.mul_nonneg_nonneg; [lia| apply Z.div_pos; lia]).
  assert (0 <= 16 * 2 ^ a_rz_log n) by (apply Z.mul_nonneg_nonneg; [lia| apply Z.pow_nonneg; lia]).
  nia.
Qed.

Lemma a_dcost_nn : forall n, 0 <= a_dcost n.
Proof. intros n. unfold a_dcost. destruct (a_from_primary n); [lia| pose proof (smsz_nn n); lia]. Qed.

Lemma C_fixed : forall a l, good_fixed a l = true -> C (a_fixed a l) 0.
Proof.
  intros a l HG. unfold a_fixed. eapply (costs_mono _ _ (0 + 0)); [lia|].
  apply costs_bind; [lia| lia| |].
  - eapply costs_mono; [| apply costs_sys]. unfold gcost, A_FIXED, A_ANON, A_PROT. rewrite HG.
    cbn [Z.eqb andb Pos.eqb]. destruct (a =? 0); cbn; lia.
  - intros x. destruct x; first [apply costs_ret| apply costs_unr].
Qed.

Lemma good_rmap : forall x y, good_fixed (a_fit_page x) (a_fit_len (a_fit_page x) y) = true.
Proof.
  intros x y. destruct (RtMSpecALaws.fit_page_b x) as (P1 & P2 & P3).
  destruct (RtMSpecALaws.fit_len_in (a_fit_page x) y P1 P2) as [L1 L2].
  unfold good_fixed, in_rng. rewrite P3. unfold A_UNIT in L1.
  replace (0 <? a_fit_len (a_fit_page x) y) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (a_rb <=? a_fit_page x) with true by (symmetry; apply Z.leb_le; lia).
  replace (a_fit_page x + a_fit_len (a_fit_page x) y <=? a_rb + A_RSZ) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma good_pab : forall x, good_fixed (a_fit_pab x) A_PAB_LEN = true.
Proof.
  intros x. unfold a_fit_pab.
  destruct (RtMSpecALaws.fit_in_b a_pab A_PABSZ A_PAB_LEN x ltac:(unfold A_PAB_LEN, A_PABSZ; lia) a_pab_al)
    as (P1 & P2 & P3).
  unfold good_fixed, in_rng. rewrite P3.
  replace (0 <? A_PAB_LEN) with true by reflexivity.
  replace (a_pab <=? a_fit_in a_pab A_PABSZ A_PAB_LEN x) with true by (symmetry; apply Z.leb_le; lia).
  replace (a_fit_in a_pab A_PABSZ A_PAB_LEN x + A_PAB_LEN <=? a_pab + A_PABSZ) with true
    by (symmetry; apply Z.leb_le; lia).
  rewrite Bool.orb_true_r. reflexivity.
Qed.

(** a bind of two zero-cost parts costs nothing *)
Lemma C_bind0 : forall {A B} (m : Monad.M St A) (f : A -> Monad.M St B), C m 0 -> (forall a, C (f a) 0) ->
  C (Monad.mbind m f) 0.
Proof.
  intros A B m f H F. eapply (costs_mono _ _ (0 + 0)); [lia|]. apply costs_bind; [lia| lia| exact H| exact F].
Qed.

Lemma C_rmap : forall x y, C (a_rmap x y) 0.
Proof. intros x y. unfold a_rmap. apply C_fixed. apply good_rmap. Qed.

Lemma C_refill : C a_refill 0.
Proof.
  unfold a_refill. apply C_bind0; [apply costs_pick|]. intros bs.
  apply C_bind0; [apply costs_if; [apply C_rmap| apply costs_ret]|]. intros _.
  apply costs_if; [apply C_rmap| apply costs_ret].
Qed.

Lemma C_chunk : C a_chunk_table 0.
Proof.
  unfold a_chunk_table. apply C_bind0; [apply costs_pick|]. intros bs.
  apply costs_if; [apply C_fixed; apply good_pab| apply costs_ret].
Qed.

Lemma smsz_pos : forall n, 4096 <= a_smsz n.
Proof.
  intros n. unfold a_smsz, a_pg_up. pose proof (Z.div_pos (a_needed n + a_rz_size n + 4095) 4096).
  unfold a_needed, a_rounded, a_rz_size in *.
  assert (0 <= 8 * ((Z.max (Z.max n 1) 8 + 7) / 8)) by (apply Z.mul_nonneg_nonneg; [lia| apply Z.div_pos; lia]).
  assert (0 <= 16 * 2 ^ a_rz_log n) by (apply Z.mul_nonneg_nonneg; [lia| apply Z.pow_nonneg; lia]).
  nia.
Qed.

Lemma C_grant : forall n, C (a_grant n) (a_smsz n + KG).
Proof.
  intros n. unfold a_grant. pose proof (smsz_nn n). pose proof (smsz_pos n).
  eapply (costs_mono _ _ (a_smsz n + KG + 0)); [lia|].
  apply costs_bind; [lia| lia| |].
  - eapply costs_mono; [| apply costs_sys]. unfold gcost. cbv beta iota. rewrite !Z.eqb_refl.
    replace (0 <? a_smsz n) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. lia.
  - intros x. destruct x; first [apply costs_ret| apply costs_unr].
Qed.

Lemma C_malloc_k : forall n, C (a_malloc_k n) (a_dcost n).
Proof.
  intros n. unfold a_malloc_k, a_dcost. destruct (a_from_primary n).
  - apply C_bind0; [apply C_refill|]. intros _. apply C_bind0; [apply costs_pick|]. intros bs. apply costs_ret.
  - pose proof (smsz_nn n). eapply (costs_mono _ _ (a_smsz n + KG + 0)); [lia|].
    apply costs_bind; [lia| lia| apply C_grant|].
    intros p. apply C_bind0; [apply C_chunk|]. intros _. apply costs_ret.
Qed.

(** the shadow of a releasable range is inside the low or the high shadow *)
Lemma good_flush : forall mb len, a_rel_ok mb len = true -> 0 <= mb -> 0 < len ->
  a_pg_up (a_shad mb) < a_pg_dn (a_shad (mb + len)) ->
  good_madv (a_pg_up (a_shad mb)) (a_pg_dn (a_shad (mb + len)) - a_pg_up (a_shad mb)) = true.
Proof.
  intros mb len HR H0 HL HP. unfold a_rel_ok in HR.
  repeat (apply andb_prop in HR; destruct HR as [HR ?]).
  repeat match goal with H : (_ || _) = true |- _ => apply Bool.orb_prop in H end.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  apply Z.leb_le in HR.
  unfold good_madv, in_rng, a_pg_up, a_pg_dn, a_shad, A_LSH_LO, A_LSH_HI, A_HSH_LO, A_HSH_HI, A_SHLO, A_SHHI in *.
  set (x := (mb / 8 + 0x7fff8000 + 4095) / 4096 * 4096) in *.
  set (y := (mb + len) / 8 + 0x7fff8000) in *.
  assert (Hx : x mod 4096 = 0) by (subst x; apply Z_mod_mult).
  rewrite Hx. cbn [Z.eqb]. replace (0 <? y / 4096 * 4096 - x) with true by (symmetry; apply Z.ltb_lt; lia).
  cbn [andb].
  pose proof (Z.div_mod (mb / 8 + 0x7fff8000 + 4095) 4096 ltac:(lia)).
  pose proof (Z.mod_pos_bound (mb / 8 + 0x7fff8000 + 4095) 4096 ltac:(lia)).
  pose proof (Z.div_mod y 4096 ltac:(lia)). pose proof (Z.mod_pos_bound y 4096 ltac:(lia)).
  pose proof (Z.div_mod mb 8 ltac:(lia)). pose proof (Z.mod_pos_bound mb 8 ltac:(lia)).
  pose proof (Z.div_mod (mb + len) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (mb + len) 8 ltac:(lia)).
  match goal with H : _ \/ _ |- _ => idtac end.
  repeat match goal with H : _ \/ _ |- _ => destruct H end.
  all: first [ apply Bool.orb_true_iff; left; apply andb_true_iff; split; apply Z.leb_le; subst x y; lia
             | apply Bool.orb_true_iff; right; apply andb_true_iff; split; apply Z.leb_le; subst x y; lia
             | lia ].
Qed.

Lemma C_flush : forall mb len, a_rel_ok mb len = true -> 0 <= mb -> 0 < len -> C (a_flush mb len) 0.
Proof.
  intros mb len HR H0 HL. unfold a_flush. cbv zeta.
  destruct (a_pg_up (a_shad mb) <? a_pg_dn (a_shad (mb + len))) eqn:EP; [| apply costs_ret].
  apply Z.ltb_lt in EP.
  apply C_bind0; [| intros _; apply costs_ret]. eapply costs_mono; [| apply costs_sys].
  unfold gcost. rewrite (good_flush mb len HR H0 HL EP). cbn. lia.
Qed.

Lemma C_unmap : forall mb len, good_unmap mb len = true -> C (a_unmap mb len) 0.
Proof.
  intros mb len HG. unfold a_unmap. apply C_bind0; [eapply costs_mono; [| apply costs_sys]; cbn [gcost]; rewrite HG; lia|].
  intros x. destruct x; first [apply costs_ret| apply costs_unr].
Qed.

Lemma C_item : C a_item 0.
Proof.
  unfold a_item. apply C_bind0; [apply costs_pick|]. intros bs.
  apply costs_if; [| apply C_rmap]. cbv zeta.
  destruct (a_rel_ok (a_fit_any (nth 1 bs 0)) (a_smsz (a_fit_secn (nth 2 bs 0)))) eqn:ER; [| apply costs_ret].
  destruct (RtMSpecALaws.fit_any_b (nth 1 bs 0)) as [Hp Hm].
  pose proof (RtMSpecALaws.smsz_b (a_fit_secn (nth 2 bs 0)) ltac:(pose proof (RtMSpecALaws.fit_secn_b (nth 2 bs 0)); lia))
    as Hz.
  unfold a_release. apply C_bind0; [apply C_flush; [exact ER| lia| lia]|]. intros _. apply C_unmap.
  unfold good_unmap. replace (0 <=? a_fit_any (nth 1 bs 0)) with true by (symmetry; apply Z.leb_le; lia).
  rewrite ER, Hm. cbn [Z.eqb andb]. apply Z.ltb_lt. lia.
Qed.

Lemma C_items : forall k, C (a_items k) 0.
Proof. induction k as [|k IH]; cbn [a_items]; [apply costs_ret|]. apply C_bind0; [apply C_item| intros _; exact IH]. Qed.

Lemma C_free_k : forall p, C (a_free_k p) 0.
Proof. intros p. unfold a_free_k. apply C_bind0; [apply costs_pick| intros bs; apply C_items]. Qed.

(** the four entry points of alA *)
Lemma C_dm : forall n, C (al_dm alA n) (a_dcost n).
Proof.
  intros n. change (al_dm alA n) with (raw_mallocA n). unfold raw_mallocA.
  eapply (costs_mono _ _ (a_dcost n + 0)); [lia|].
  apply costs_bind; [apply a_dcost_nn| lia| apply C_malloc_k| intros p; apply costs_ret].
Qed.

Lemma C_gm : forall n, C (al_gm alA n) (a_dcost n).
Proof.
  intros n. change (al_gm alA n) with (g_malloc_sA n). unfold g_malloc_sA.
  eapply (costs_mono _ _ (a_dcost n + 0)); [lia|].
  apply costs_bind; [apply a_dcost_nn| lia| apply C_malloc_k| intros p; apply costs_ret].
Qed.

Lemma C_df : forall b, C (al_df alA b) 0.
Proof. intros b. change (al_df alA b) with (raw_freeA b). unfold raw_freeA. apply C_free_k. Qed.

Lemma C_gf : forall p, C (al_gf alA p) 0.
Proof. intros p. change (al_gf alA p) with (g_free_sA p). unfold g_free_sA. apply C_free_k. Qed.
End AllocA.
