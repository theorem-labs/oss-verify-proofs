(** * MgEq.MgSound — S5's relation: what the generic GzM/MRel files are instantiated at, its monad laws and the
      allocator (       , 2026-11-03; S5 P2, gzio's GzEq/PDSound in minigzip's form)

    A plain run (submission 5's monad at [GSt]) along a [Pn ne] path of the word that ends in [Ok] is matched by the
    reference's run ([MgRef.mrpure]: the same monad at [MSt], which issues no node) from the related state, with
    related results, the path's events being the writes the reference appends to its log, and the states related
    again.
    - The node fact [ne] is a section variable, with the facts used of it as hypotheses: here [NE_NOMEM] (it implies
      gzio's [no_enomemG], so the plain malloc fails only at an overflowing size).  gzio's choice was
      [ne := no_enomemG] (       's                        (d); S1's statement shape is        's call).
    - [SR]: the plain ghost and lps's model hold one fd table and one file system, and the name premise holds
      (MgEqStmt's [call_pre] at [ainv := True],         21:07Z (a)); the reference's state holds them too, and
      reads the word the path reads.  [nameok] is a section variable (        21:07Z (b)).
    - [TrR rs rs' tr]: the reference's log grew by [outs] and the path's events are [evws outs].
    - [RMiE]: the relation; [RMiE_W]: a plain action's [MgPDW.mspecW] at the [ne] steps gives it
      ([MgPDPaths.twfW_wpathP]).
    - RelHyps' monad fields at [mret] / [mbind] / [munr]: rh_ret, rh_bind, rh_unr, rh_unr_bind, rh_mono,
      rh_assoc1, rh_assoc2.  Associativity goes through the paths, so no extensionality is used.
    - The allocator: rh_malloc ([Rsome]: the plain malloc answers [None] on a [Pn ne] path only at an overflowing
      size, as [r_malloc] does; [g_malloc_pn] / [g_malloc_ovf], gzio's PDPaths l.106-126), rh_free, rh_fresh. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgPDNodes MgPDMalloc MgRef MgSoundStmt.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The log and the events                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma evws_app : forall o1 o2, evws (o1 ++ o2) = evws o1 ++ evws o2.
Proof. intros o1 o2. unfold evws. rewrite map_app, concat_app. reflexivity. Qed.

(** The reference's log grew by the writes whose events are the path's. *)
Definition TrR (rs rs' : MSt) (tr : list event) : Prop :=
  exists outs, ms_log rs' = ms_log rs ++ outs /\ tr = evws outs.

Lemma TrR_nil : forall rs, TrR rs rs [].
Proof. intros rs. exists []. rewrite app_nil_r. split; reflexivity. Qed.

Lemma TrR_app : forall rs rs1 rs2 tr1 tr2, TrR rs rs1 tr1 -> TrR rs1 rs2 tr2 -> TrR rs rs2 (tr1 ++ tr2).
Proof.
  intros rs rs1 rs2 tr1 tr2 (o1 & E1 & ->) (o2 & E2 & ->). exists (o1 ++ o2).
  rewrite E2, E1, app_assoc, evws_app. split; reflexivity.
Qed.

Lemma TrR_log : forall rs rs' tr, ms_log rs' = ms_log rs -> tr = [] -> TrR rs rs' tr.
Proof. intros rs rs' tr E ->. exists []. rewrite app_nil_r. split; [exact E| reflexivity]. Qed.

(* ------------------------------------------------------------------------- *)
(* A stronger node fact keeps the word logic's specs                         *)
(* ------------------------------------------------------------------------- *)

(** MgSoundStmt's [twfW_ne_mono] (       ) at [mspecW]. *)
Lemma mspecW_ne_mono : forall (ne1 ne2 : node -> Model -> Prop) X {St A} (P : assnW (St:=St)) (m : M St A) Q,
  (forall n mo, ne2 n mo -> ne1 n mo) -> mspecW ne1 X P m Q -> mspecW ne2 X P m Q.
Proof. intros ne1 ne2 X St A P m Q Hne H s mo w tr HP. exact (twfW_ne_mono ne1 ne2 Hne X _ mo w tr _ (H s mo w tr HP)). Qed.

Section Sound.
(** minigzip's name premise (S1's [nameok]); its facts are taken where they are used. *)
Variable nameok : Fs.Fs -> Prop.
(** The node fact a step may assume. *)
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.

(* ------------------------------------------------------------------------- *)
(* The relation                                                              *)
(* ------------------------------------------------------------------------- *)

(** The three states hold one fd table and one file system, the name premise holds; the reference's word is the
    path's. *)
Definition SR (s : GSt) (mo : Model) (w : rword) (rs : MSt) : Prop :=
  (gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ nameok (m_fs mo))
  /\ ms_fds rs = m_fds mo /\ ms_fs rs = m_fs mo /\ ms_w rs = w.

(** A plain run along a [Pn ne] path ending in [Ok] is the reference's, with related results; and it keeps stdout's
    state ([ps_so],        's SIMW conjunct, TL 22:55Z item 3). *)
Definition RMiE {A B} (R : A -> B -> Prop) (m1 : M GSt A) (m2 : M MSt B) : Prop :=
  forall s mo w rs tr a s' mo' w', SR s mo w rs ->
    wpathP (Pn ne) (m1 s) mo w tr (Ok (a, s')) mo' w' ->
    exists b rs', mrpure m2 rs = Some (b, rs') /\ R a b /\ TrR rs rs' tr /\ SR s' mo' w' rs'
      /\ ps_so (gs_p s') = ps_so (gs_p s).

(** What a plain action's run must give at its end, from where it started. *)
Definition PostR {A B} (R : A -> B -> Prop) (m2 : M MSt B) (rs : MSt) (s : GSt) : A -> assnW (St:=GSt) :=
  fun a s' mo' w' tr' => exists b rs', mrpure m2 rs = Some (b, rs') /\ R a b /\ TrR rs rs' tr' /\ SR s' mo' w' rs'
    /\ ps_so (gs_p s') = ps_so (gs_p s).

Lemma RMiE_W : forall {A B} (R : A -> B -> Prop) (m1 : M GSt A) (m2 : M MSt B),
  (forall s mo w rs, SR s mo w rs ->
     mspecW ne (fun _ => True) (fun s0 mo0 w0 tr0 => s0 = s /\ mo0 = mo /\ w0 = w /\ tr0 = []) m1
       (PostR R m2 rs s)) ->
  RMiE R m1 m2.
Proof.
  intros A B R m1 m2 H s mo w rs tr a s' mo' w' HS Hp.
  pose proof (H s mo w rs HS s mo w [] (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))) as Htw.
  exact (twfW_wpathP ne (fun _ => True) (m1 s) mo w [] _ tr (a, s') mo' w' Htw Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* The reference's runs and the plain paths                                  *)
(* ------------------------------------------------------------------------- *)

Lemma mrpure_some : forall {A} (m : M MSt A) rs p, mrpure m rs = Some p -> m rs = Ret (Ok p).
Proof.
  intros A m rs p. unfold mrpure. destruct (m rs) as [[|q]|n k|k]; intros E; try discriminate E.
  injection E as ->. reflexivity.
Qed.

Lemma mrpure_ret : forall {A} (a : A) rs, mrpure (mret a) rs = Some (a, rs).
Proof. reflexivity. Qed.

Lemma mrpure_bind : forall {A B} (m : M MSt A) (f : A -> M MSt B) rs a rs1,
  mrpure m rs = Some (a, rs1) -> mrpure (mbind m f) rs = mrpure (f a) rs1.
Proof.
  intros A B m f rs a rs1 E. unfold mrpure at 1, mbind. rewrite (mrpure_some m rs (a, rs1) E). reflexivity.
Qed.

(** bind is associative on the reference's side, run for run. *)
Lemma mrpure_assoc : forall {A B C} (m : M MSt A) (f : A -> M MSt B) (k : B -> M MSt C) rs,
  mrpure (mbind (mbind m f) k) rs = mrpure (mbind m (fun x => mbind (f x) k)) rs.
Proof.
  intros A B C m f k rs. unfold mrpure, mbind, ebind. destruct (m rs) as [[|[a rs1]]|n k0|k0]; cbn; reflexivity.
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

(** A plain path of a bind ending in [Ok]: the two halves (MgPDPaths' [wpathP_ebind_inv] at [mbind]). *)
Lemma wpathP_mbind_inv : forall {A B} (m : M GSt A) (f : A -> M GSt B) s mo w tr b s' mo' w',
  wpathP (Pn ne) (mbind m f s) mo w tr (Ok (b, s')) mo' w' ->
  exists a s1 mo1 w1 tr1 tr2, wpathP (Pn ne) (m s) mo w tr1 (Ok (a, s1)) mo1 w1
    /\ wpathP (Pn ne) (f a s1) mo1 w1 tr2 (Ok (b, s')) mo' w' /\ tr = tr1 ++ tr2.
Proof.
  intros A B m f s mo w tr b s' mo' w' H. unfold mbind in H.
  destruct (wpathP_ebind_inv (Pn ne) _ _ _ _ _ _ _ _ H) as ([a s1] & mo1 & w1 & tr1 & tr2 & H1 & H2 & E).
  exists a, s1, mo1, w1, tr1, tr2. split; [exact H1|]. split; [exact H2| exact E].
Qed.

(* ------------------------------------------------------------------------- *)
(* The monad laws (RelHyps' rh_ret .. rh_assoc2)                             *)
(* ------------------------------------------------------------------------- *)

Lemma RMiE_ret : forall A B (R : A -> B -> Prop) a b, R a b -> RMiE R (mret a) (mret b).
Proof.
  intros A B R a b Hr s mo w rs tr a' s' mo' w' HS Hp. cbn in Hp.
  destruct Hp as (E & -> & -> & ->). injection E as <- <-.
  exists b, rs. split; [reflexivity|]. split; [exact Hr|]. split; [apply TrR_nil| split; [exact HS| reflexivity]].
Qed.

Lemma RMiE_bind : forall A B C D (Ra : A -> B -> Prop) (Rc : C -> D -> Prop) m1 m2 f1 f2,
  RMiE Ra m1 m2 -> (forall a b, Ra a b -> RMiE Rc (f1 a) (f2 b)) -> RMiE Rc (mbind m1 f1) (mbind m2 f2).
Proof.
  intros A B C D Ra Rc m1 m2 f1 f2 H1 H2 s mo w rs tr c s' mo' w' HS Hp.
  destruct (wpathP_mbind_inv m1 f1 s mo w tr c s' mo' w' Hp) as (a & s1 & mo1 & w1 & tr1 & tr2 & Hp1 & Hp2 & ->).
  destruct (H1 s mo w rs tr1 a s1 mo1 w1 HS Hp1) as (b & rs1 & Er1 & Hab & T1 & HS1 & O1).
  destruct (H2 a b Hab s1 mo1 w1 rs1 tr2 c s' mo' w' HS1 Hp2) as (d & rs' & Er2 & Hcd & T2 & HS' & O2).
  exists d, rs'. split; [rewrite (mrpure_bind m2 f2 rs b rs1 Er1); exact Er2|].
  split; [exact Hcd|]. split; [exact (TrR_app _ _ _ _ _ T1 T2)| split; [exact HS'| congruence]].
Qed.

Lemma RMiE_unr : forall A B (R : A -> B -> Prop) (m2 : M MSt B), RMiE R (munr (A := A)) m2.
Proof. intros A B R m2 s mo w rs tr a s' mo' w' _ Hp. cbn in Hp. destruct Hp as [E _]. discriminate E. Qed.

Lemma RMiE_unr_bind : forall A B C (R : B -> C -> Prop) (k : A -> M GSt B) (m2 : M MSt C),
  RMiE R (mbind munr k) m2.
Proof. intros A B C R k m2 s mo w rs tr a s' mo' w' _ Hp. cbn in Hp. destruct Hp as [E _]. discriminate E. Qed.

Lemma RMiE_mono : forall A B (R R' : A -> B -> Prop) m1 m2, RMiE R m1 m2 -> (forall a b, R a b -> R' a b) ->
  RMiE R' m1 m2.
Proof.
  intros A B R R' m1 m2 H HR s mo w rs tr a s' mo' w' HS Hp.
  destruct (H s mo w rs tr a s' mo' w' HS Hp) as (b & rs' & Er & Hab & Rest). exists b, rs'. auto.
Qed.

Lemma RMiE_assoc1 : forall A B C D (R : C -> D -> Prop) (m : M GSt A) (f : A -> M GSt B) (k : B -> M GSt C)
    (m2 : M MSt D),
  RMiE R (mbind m (fun x => mbind (f x) k)) m2 -> RMiE R (mbind (mbind m f) k) m2.
Proof.
  intros A B C D R m f k m2 H s mo w rs tr c s' mo' w' HS Hp.
  destruct (wpathP_mbind_inv (mbind m f) k s mo w tr c s' mo' w' Hp) as (b & s2 & mo2 & w2 & tr12 & tr3 & H12 & H3 & ->).
  destruct (wpathP_mbind_inv m f s mo w tr12 b s2 mo2 w2 H12) as (a & s1 & mo1 & w1 & tr1 & tr2 & H1 & H2 & ->).
  apply (H s mo w rs ((tr1 ++ tr2) ++ tr3) c s' mo' w' HS). rewrite <- app_assoc.
  refine (wpathP_ebind (Pn ne) (m s) (fun p => mbind (f (fst p)) k (snd p)) mo w tr1 (a, s1) mo1 w1 (tr2 ++ tr3)
            (c, s') mo' w' H1 _).
  exact (wpathP_ebind (Pn ne) (f a s1) (fun p => k (fst p) (snd p)) mo1 w1 tr2 (b, s2) mo2 w2 tr3 (c, s') mo' w' H2 H3).
Qed.

Lemma RMiE_assoc2 : forall A B C D (R : C -> D -> Prop) (m1 : M GSt C) (m : M MSt A) (f : A -> M MSt B)
    (k : B -> M MSt D),
  RMiE R m1 (mbind m (fun x => mbind (f x) k)) -> RMiE R m1 (mbind (mbind m f) k).
Proof.
  intros A B C D R m1 m f k H s mo w rs tr c s' mo' w' HS Hp.
  destruct (H s mo w rs tr c s' mo' w' HS Hp) as (d & rs' & Er & Rest). exists d, rs'.
  split; [rewrite mrpure_assoc; exact Er| exact Rest].
Qed.

(* ------------------------------------------------------------------------- *)
(* The allocator                                                             *)
(* ------------------------------------------------------------------------- *)

Section Alloc.
Context {CE__ : Ceiling}.

(** The plain malloc on [Pn ne] paths (gzio's PDPaths l.106-126): not [None] at a size that does not overflow, and
    at an overflowing size [None] with no node. *)
Lemma g_malloc_pn : forall n s mo w tr r s' mo' w', size_overflows n = false ->
  wpathP (Pn ne) (g_malloc n s) mo w tr (Ok (r, s')) mo' w' -> r <> None.
Proof.
  intros n s mo w tr r s' mo' w' Hn Hp.
  assert (HK : fstableG (fun _ _ _ _ => True)) by (unfold fstableG; intros; exact I).
  pose proof (g_malloc_W (fun _ => True) n (fun _ _ _ _ => True) HK Hn s mo w [] I) as Htw.
  apply (twfW_ne_mono no_enomemG ne NE_NOMEM) in Htw.
  exact (proj2 (twfW_wpathP ne (fun _ => True) _ mo w [] _ tr (r, s') mo' w' Htw Hp)).
Qed.

Lemma g_malloc_ovf : forall n s, size_overflows n = true ->
  exists s', g_malloc n s = Ret (Ok (None, s')).
Proof.
  intros n s Hn. unfold g_malloc, lift, raw_malloc, cmalloc, malloc_core. cbn. rewrite Hn. cbn.
  eexists. reflexivity.
Qed.

(** The allocator keeps any frame [fstable] / [fstableG] allows, whatever the size. *)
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

(** The frame of a plain allocator action: everything [SR] and [RMiE] read, as at the start. *)
Definition KA (s : GSt) (mo : Model) (w : rword) : assnW (St:=GSt) :=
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
  wpathP (Pn ne) (m s) mo w tr (Ok (a, s')) mo' w' -> KA s mo w s' mo' w' tr.
Proof.
  intros A m s mo w tr a s' mo' w' H Hp.
  assert (H0 : KA s mo w s mo w []) by (unfold KA; repeat split).
  pose proof (twfW_ne_mono no_enomemG ne NE_NOMEM _ _ _ _ _ _ (H s mo w [] H0)) as Htw.
  exact (twfW_wpathP ne (fun _ => True) (m s) mo w [] _ tr (a, s') mo' w' Htw Hp).
Qed.

Lemma SR_KA : forall s mo w rs s' mo' w' tr rs', SR s mo w rs -> KA s mo w s' mo' w' tr ->
  ms_fds rs' = ms_fds rs -> ms_fs rs' = ms_fs rs -> ms_w rs' = ms_w rs -> SR s' mo' w' rs'.
Proof.
  intros s mo w rs s' mo' w' tr rs' ((H1 & H2 & H3) & H5 & H6 & H7) (_ & K2 & K3 & K4 & K5 & K6 & _) E1 E2 E3.
  unfold SR. rewrite K5. repeat split; [congruence| congruence| exact H3| congruence| congruence| congruence].
Qed.

Lemma RMiE_malloc : forall n, RMiE Rsome (g_malloc n) (r_malloc n).
Proof.
  intros n s mo w rs tr a s' mo' w' HS Hp.
  pose proof (KA_path (g_malloc n) s mo w tr a s' mo' w' (g_malloc_K n _ (KA_stable s mo w)) Hp) as HK.
  pose proof HK as (Hso & _ & _ & _ & _ & -> & ->).
  destruct (size_overflows n) eqn:Hn.
  - destruct (g_malloc_ovf n s Hn) as [s1 E]. rewrite E in Hp. cbn in Hp. destruct Hp as (E2 & _).
    injection E2 as <- <-. exists None, rs. unfold mrpure, r_malloc. rewrite Hn.
    split; [reflexivity|]. split; [exact I|]. split; [apply TrR_nil|].
    split; [exact (SR_KA s mo w rs _ mo' w [] rs HS HK eq_refl eq_refl eq_refl)| exact Hso].
  - pose proof (g_malloc_pn n s mo w [] a s' mo' w Hn Hp) as Ha.
    exists (Some (ms_next rs)), (ms_set_next (ms_next rs + Z.max n 0 + 16) rs). unfold mrpure, r_malloc. rewrite Hn.
    split; [reflexivity|]. split; [destruct a; [exact I| contradiction]|]. split; [apply TrR_log; reflexivity|].
    split; [exact (SR_KA s mo w rs s' mo' w [] _ HS HK eq_refl eq_refl eq_refl)| exact Hso].
Qed.

Lemma RMiE_free : forall o1 o2, RMiE (fun _ _ => True) (g_free o1) (r_free o2).
Proof.
  intros o1 o2 s mo w rs tr a s' mo' w' HS Hp.
  pose proof (KA_path (g_free o1) s mo w tr a s' mo' w' (g_free_W (fun _ => True) o1 _ (KA_stable s mo w)) Hp) as HK.
  pose proof HK as (Hso & _ & _ & _ & _ & -> & ->).
  exists tt, rs. split; [reflexivity|]. split; [exact I|]. split; [apply TrR_nil|].
  split; [exact (SR_KA s mo w rs s' mo' w [] rs HS HK eq_refl eq_refl eq_refl)| exact Hso].
Qed.

Lemma RMiE_fresh : forall q1 q2 n,
  RMiE (fun l1 l2 => length l1 = length l2 /\ length l1 = Z.to_nat n) (g_fresh q1 n) (r_fresh q2 n).
Proof.
  intros q1 q2 n s mo w rs tr a s' mo' w' HS Hp. unfold g_fresh in Hp. cbn in Hp.
  destruct Hp as [bs (E & -> & -> & ->)]. injection E as <- <-.
  exists (repeat 0 (Z.to_nat n)), rs. split; [reflexivity|].
  rewrite length_map, fit_length, repeat_length. split; [split; reflexivity|].
  split; [apply TrR_nil| split; [exact HS| reflexivity]].
Qed.

End Alloc.
End Sound.
