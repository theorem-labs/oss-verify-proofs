(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzEqStmt PDW PDNodes PDMalloc PDPaths.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The relation                                                              *)
(* ------------------------------------------------------------------------- *)

(** The three states hold one fd table and one file system, the name premises hold; the reference's word is the
    path's. *)
Definition SR (s : GSt) (mo : Model) (w : list bool) (rs : RSt) : Prop :=
  call_pre_g s mo /\ r_fds rs = m_fds mo /\ r_fs rs = m_fs mo /\ r_w rs = w.

(** A plain run along a [PnG] path ending in [Ok] is the reference's, with related results. *)
Definition RMi {A B} (R : A -> B -> Prop) (m1 : M GSt A) (m2 : M RSt B) : Prop :=
  forall s mo w rs tr a s' mo' w', SR s mo w rs ->
    wpathP PnG (m1 s) mo w tr (Ok (a, s')) mo' w' ->
    exists b rs', rpure m2 rs = Some (b, rs') /\ R a b /\ tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
      /\ SR s' mo' w' rs'.

(** What a plain action's run must give at its end, from where it started. *)
Definition PostR {A B} (R : A -> B -> Prop) (m2 : M RSt B) (s : GSt) (rs : RSt) : A -> assnW (St:=GSt) :=
  fun a s' mo' w' tr' => exists b rs', rpure m2 rs = Some (b, rs') /\ R a b /\ tr' = []
                                       /\ ps_so (gs_p s') = ps_so (gs_p s) /\ SR s' mo' w' rs'.


(* ------------------------------------------------------------------------- *)
(* The reference's runs and the plain paths                                  *)
(* ------------------------------------------------------------------------- *)

Lemma rpure_some : forall {A} (m : M RSt A) rs p, rpure m rs = Some p -> m rs = Ret (Ok p).
Proof.
  intros A m rs p. unfold rpure. destruct (m rs) as [[|q]|n k|k]; intros E; try discriminate E.
  injection E as ->. reflexivity.
Qed.


Lemma rpure_bind : forall {A B} (m : M RSt A) (f : A -> M RSt B) rs a rs1,
  rpure m rs = Some (a, rs1) -> rpure (mbind m f) rs = rpure (f a) rs1.
Proof.
  intros A B m f rs a rs1 E. unfold rpure at 1, mbind. rewrite (rpure_some m rs (a, rs1) E). reflexivity.
Qed.

(** bind is associative on the reference's side, run for run. *)
Lemma rpure_assoc : forall {A B C} (m : M RSt A) (f : A -> M RSt B) (k : B -> M RSt C) rs,
  rpure (mbind (mbind m f) k) rs = rpure (mbind m (fun x => mbind (f x) k)) rs.
Proof.
  intros A B C m f k rs. unfold rpure, mbind, ebind. destruct (m rs) as [[|[a rs1]]|n k0|k0]; cbn; reflexivity.
Qed.

(** Two plain paths compose through a bind. *)
Lemma wpathP_ebind : forall {A B} P (t : itree node (exc A)) (f : A -> itree node (exc B)) mo w tr1 a mo1 w1 tr2 b
    mo' w',
  wpathP P t mo w tr1 (Ok a) mo1 w1 -> wpathP P (f a) mo1 w1 tr2 (Ok b) mo' w' ->
  wpathP P (ebind t f) mo w (tr1 ++ tr2) (Ok b) mo' w'.
Proof.
  intros A B P t. induction t as [r0|n k IH|k IH]; intros f mo w tr1 a mo1 w1 tr2 b mo' w' H1 H2; cbn in H1.
  - destruct H1 as (-> & -> & -> & ->). exact H2.
  - destruct H1 as (HP & rsp & mo2 & evs & tr' & Hst & -> & Hk). cbn. split; [exact HP|].
    exists rsp, mo2, evs, (tr' ++ tr2). split; [exact Hst|]. split; [symmetry; apply app_assoc|].
    destruct (fs_refusable n mo); [destruct Hk as [Hb Hk]; split; [exact Hb|]|]; eapply IH; eassumption.
  - destruct H1 as [bs H1]. cbn. exists bs. eapply IH; eassumption.
Qed.

(** A plain path of a bind ending in [Ok]: the two halves (PDPaths' [wpathP_ebind_inv] at [mbind]). *)
Lemma wpathP_mbind_inv : forall {A B} (m : M GSt A) (f : A -> M GSt B) s mo w tr b s' mo' w',
  wpathP PnG (mbind m f s) mo w tr (Ok (b, s')) mo' w' ->
  exists a s1 mo1 w1 tr1 tr2, wpathP PnG (m s) mo w tr1 (Ok (a, s1)) mo1 w1
    /\ wpathP PnG (f a s1) mo1 w1 tr2 (Ok (b, s')) mo' w' /\ tr = tr1 ++ tr2.
Proof.
  intros A B m f s mo w tr b s' mo' w' H. unfold mbind in H.
  destruct (wpathP_ebind_inv PnG _ _ _ _ _ _ _ _ H) as ([a s1] & mo1 & w1 & tr1 & tr2 & H1 & H2 & E).
  exists a, s1, mo1, w1, tr1, tr2. split; [exact H1|]. split; [exact H2| exact E].
Qed.

(* ------------------------------------------------------------------------- *)
(* The monad laws (RelHyps' rh_ret .. rh_assoc2)                             *)
(* ------------------------------------------------------------------------- *)

Lemma RMi_ret : forall A B (R : A -> B -> Prop) a b, R a b -> RMi R (mret a) (mret b).
Proof.
  intros A B R a b Hr s mo w rs tr a' s' mo' w' HS Hp. cbn in Hp.
  destruct Hp as (E & -> & -> & ->). injection E as <- <-.
  exists b, rs. split; [reflexivity|]. split; [exact Hr|]. split; [reflexivity|]. split; [reflexivity| exact HS].
Qed.

Lemma RMi_bind : forall A B C D (Ra : A -> B -> Prop) (Rc : C -> D -> Prop) m1 m2 f1 f2,
  RMi Ra m1 m2 -> (forall a b, Ra a b -> RMi Rc (f1 a) (f2 b)) -> RMi Rc (mbind m1 f1) (mbind m2 f2).
Proof.
  intros A B C D Ra Rc m1 m2 f1 f2 H1 H2 s mo w rs tr c s' mo' w' HS Hp.
  destruct (wpathP_mbind_inv m1 f1 s mo w tr c s' mo' w' Hp) as (a & s1 & mo1 & w1 & tr1 & tr2 & Hp1 & Hp2 & ->).
  destruct (H1 s mo w rs tr1 a s1 mo1 w1 HS Hp1) as (b & rs1 & Er1 & Hab & -> & Eso1 & HS1).
  destruct (H2 a b Hab s1 mo1 w1 rs1 tr2 c s' mo' w' HS1 Hp2) as (d & rs' & Er2 & Hcd & -> & Eso2 & HS').
  exists d, rs'. split; [rewrite (rpure_bind m2 f2 rs b rs1 Er1); exact Er2|].
  split; [exact Hcd|]. split; [reflexivity|]. split; [congruence| exact HS'].
Qed.

Lemma RMi_unr : forall A B (R : A -> B -> Prop) (m2 : M RSt B), RMi R (munr (A := A)) m2.
Proof. intros A B R m2 s mo w rs tr a s' mo' w' _ Hp. cbn in Hp. destruct Hp as [E _]. discriminate E. Qed.

Lemma RMi_unr_bind : forall A B C (R : B -> C -> Prop) (k : A -> M GSt B) (m2 : M RSt C),
  RMi R (mbind munr k) m2.
Proof. intros A B C R k m2 s mo w rs tr a s' mo' w' _ Hp. cbn in Hp. destruct Hp as [E _]. discriminate E. Qed.

Lemma RMi_mono : forall A B (R R' : A -> B -> Prop) m1 m2, RMi R m1 m2 -> (forall a b, R a b -> R' a b) ->
  RMi R' m1 m2.
Proof.
  intros A B R R' m1 m2 H HR s mo w rs tr a s' mo' w' HS Hp.
  destruct (H s mo w rs tr a s' mo' w' HS Hp) as (b & rs' & Er & Hab & Rest). exists b, rs'. auto.
Qed.

Lemma RMi_assoc1 : forall A B C D (R : C -> D -> Prop) (m : M GSt A) (f : A -> M GSt B) (k : B -> M GSt C)
    (m2 : M RSt D),
  RMi R (mbind m (fun x => mbind (f x) k)) m2 -> RMi R (mbind (mbind m f) k) m2.
Proof.
  intros A B C D R m f k m2 H s mo w rs tr c s' mo' w' HS Hp.
  destruct (wpathP_mbind_inv (mbind m f) k s mo w tr c s' mo' w' Hp) as (b & s2 & mo2 & w2 & tr12 & tr3 & H12 & H3 & ->).
  destruct (wpathP_mbind_inv m f s mo w tr12 b s2 mo2 w2 H12) as (a & s1 & mo1 & w1 & tr1 & tr2 & H1 & H2 & ->).
  apply (H s mo w rs ((tr1 ++ tr2) ++ tr3) c s' mo' w' HS). rewrite <- app_assoc.
  refine (wpathP_ebind PnG (m s) (fun p => mbind (f (fst p)) k (snd p)) mo w tr1 (a, s1) mo1 w1 (tr2 ++ tr3) (c, s')
            mo' w' H1 _).
  exact (wpathP_ebind PnG (f a s1) (fun p => k (fst p) (snd p)) mo1 w1 tr2 (b, s2) mo2 w2 tr3 (c, s') mo' w' H2 H3).
Qed.

Lemma RMi_assoc2 : forall A B C D (R : C -> D -> Prop) (m1 : M GSt C) (m : M RSt A) (f : A -> M RSt B)
    (k : B -> M RSt D),
  RMi R m1 (mbind m (fun x => mbind (f x) k)) -> RMi R m1 (mbind (mbind m f) k).
Proof.
  intros A B C D R m1 m f k H s mo w rs tr c s' mo' w' HS Hp.
  destruct (H s mo w rs tr c s' mo' w' HS Hp) as (d & rs' & Er & Rest). exists d, rs'.
  split; [rewrite rpure_assoc; exact Er| exact Rest].
Qed.

(* ------------------------------------------------------------------------- *)
(* The allocator                                                             *)
(* ------------------------------------------------------------------------- *)

Section Alloc.
Context {CE__ : Ceiling}.

(** The allocator keeps any frame [fstable] / [fstableG] allows, whatever the size (GzEq/PDMalloc's rules, without
    their no-NULL fact). *)
Lemma raw_malloc_K : forall n (K : assnW (St:=PState)), fstable K ->
  mspecW no_enomemG (fun _ => True) K (raw_malloc n) (fun _ => K).
Proof.
  intros n K HK. unfold raw_malloc.
  eapply mspecW_bind with (Q1 := fun s0 s mo w tr => K s mo w tr /\ s = s0);
    [apply mspecW_get; intros s mo w tr H; exact (conj H (eq_refl s))|]. intros s0.
  eapply mspecW_bind.
  { eapply mspecW_pre; [apply membed_W; [exact HK| apply oktree_true]| intros s mo w tr [H _]; exact H]. }
  intros [st' p]. cbv beta iota. eapply mspecW_seq with (R := K).
  { apply mspecW_upd. intros s mo w tr [H _]. eapply HK; [exact H| reflexivity| reflexivity| reflexivity]. }
  intros _. apply mspecW_ret. intros s mo w tr H. exact H.
Qed.

Lemma g_malloc_K : forall n (K : assnW (St:=GSt)), fstableG K ->
  mspecW no_enomemG (fun _ => True) K (g_malloc n) (fun _ => K).
Proof.
  intros n K HK. unfold g_malloc.
  eapply mspecW_bind; [apply (lift_W (fun _ => True) (raw_malloc n) K (fun _ => True)); [exact HK|]|].
  { intros Kp HKp. eapply mspecW_post; [apply raw_malloc_K; exact HKp|]. intros r s mo w tr H. split; [exact H| exact I]. }
  intros [b|]; cbv beta iota.
  - eapply mspecW_bind with (Q1 := fun _ s mo w tr => K s mo w tr).
    { unfold pick_z. eapply mspecW_bind with (Q1 := fun _ s mo w tr => K s mo w tr).
      - apply mspecW_pick. intros s mo w tr bs [H _]. exact H.
      - intros bs. apply mspecW_ret. auto. }
    intros a. apply mspecW_ret. auto.
  - apply mspecW_ret. intros s mo w tr [H _]. exact H.
Qed.

(** The frame of a plain allocator action: everything [SR] and [RMi] read, as at the start. *)
Definition KA (s : GSt) (mo : Model) (w : list bool) : assnW (St:=GSt) :=
  fun s0 mo0 w0 tr0 => ps_so (gs_p s0) = ps_so (gs_p s) /\ gs_fds s0 = gs_fds s /\ gs_fs s0 = gs_fs s
                       /\ m_fds mo0 = m_fds mo /\ m_fs mo0 = m_fs mo /\ w0 = w /\ tr0 = [].

Lemma KA_stable : forall s mo w, fstableG (KA s mo w).
Proof.
  intros s mo w s0 mo0 w0 tr0 p' mo1 (Hso & Hfd & Hfs & Hm1 & Hm2 & Hw & Ht) Hso' Hm1' Hm2'.
  unfold KA. cbn [gs_p gs_fds gs_fs set_p]. repeat split; congruence.
Qed.

(** An allocator path ends in the frame. *)
Lemma KA_path : forall {A} (m : M GSt A) s mo w tr a s' mo' w',
  mspecW no_enomemG (fun _ => True) (KA s mo w) m (fun _ => KA s mo w) ->
  wpathP PnG (m s) mo w tr (Ok (a, s')) mo' w' -> KA s mo w s' mo' w' tr.
Proof.
  intros A m s mo w tr a s' mo' w' H Hp.
  assert (H0 : KA s mo w s mo w []) by (unfold KA; repeat split).
  exact (twfW_wpathP no_enomemG (fun _ => True) (m s) mo w [] _ tr (a, s') mo' w' (H s mo w [] H0) Hp).
Qed.

Lemma SR_KA : forall s mo w rs s' mo' w' tr rs', SR s mo w rs -> KA s mo w s' mo' w' tr ->
  r_fds rs' = r_fds rs -> r_fs rs' = r_fs rs -> r_w rs' = r_w rs -> SR s' mo' w' rs'.
Proof.
  intros s mo w rs s' mo' w' tr rs' ((H1 & H2 & H3 & H4) & H5 & H6 & H7) (_ & K2 & K3 & K4 & K5 & K6 & _) E1 E2 E3.
  unfold SR, call_pre_g. rewrite K5. repeat split; [congruence| congruence| exact H3| exact H4| congruence | congruence
    | congruence].
Qed.

Lemma RMi_malloc : forall n, RMi Rsome (g_malloc n) (r_malloc n).
Proof.
  intros n s mo w rs tr a s' mo' w' HS Hp.
  pose proof (KA_path (g_malloc n) s mo w tr a s' mo' w' (g_malloc_K n _ (KA_stable s mo w)) Hp) as HK.
  pose proof HK as (Hso & _ & _ & _ & _ & -> & ->).
  destruct (size_overflows n) eqn:Hn.
  - destruct (g_malloc_ovf n s Hn) as [s1 E]. rewrite E in Hp. cbn in Hp. destruct Hp as (E2 & _).
    injection E2 as <- <-. exists None, rs. unfold rpure, r_malloc. rewrite Hn.
    split; [reflexivity|]. split; [exact I|]. split; [reflexivity|]. split; [exact Hso|].
    exact (SR_KA s mo w rs _ mo' w [] rs HS HK eq_refl eq_refl eq_refl).
  - pose proof (g_malloc_pn n s mo w [] a s' mo' w Hn Hp) as Ha.
    exists (Some (r_next rs)), (rs_next (r_next rs + Z.max n 0 + 16) rs). unfold rpure, r_malloc. rewrite Hn.
    split; [reflexivity|]. split; [destruct a; [exact I| contradiction]|]. split; [reflexivity|]. split; [exact Hso|].
    exact (SR_KA s mo w rs s' mo' w [] _ HS HK eq_refl eq_refl eq_refl).
Qed.

Lemma RMi_free : forall o1 o2, RMi (fun _ _ => True) (g_free o1) (r_free o2).
Proof.
  intros o1 o2 s mo w rs tr a s' mo' w' HS Hp.
  pose proof (KA_path (g_free o1) s mo w tr a s' mo' w' (g_free_W (fun _ => True) o1 _ (KA_stable s mo w)) Hp) as HK.
  pose proof HK as (Hso & _ & _ & _ & _ & -> & ->).
  exists tt, rs. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|]. split; [exact Hso|].
  exact (SR_KA s mo w rs s' mo' w [] rs HS HK eq_refl eq_refl eq_refl).
Qed.

Lemma RMi_fresh : forall q1 q2 n,
  RMi (fun l1 l2 => length l1 = length l2 /\ length l1 = Z.to_nat n) (g_fresh q1 n) (r_fresh q2 n).
Proof.
  intros q1 q2 n s mo w rs tr a s' mo' w' HS Hp. unfold g_fresh in Hp. cbn in Hp.
  destruct Hp as [bs (E & -> & -> & ->)]. injection E as <- <-.
  exists (repeat 0 (Z.to_nat n)), rs. split; [reflexivity|].
  rewrite length_map, fit_length, repeat_length. split; [split; reflexivity|].
  split; [reflexivity|]. split; [reflexivity| exact HS].
Qed.

End Alloc.
