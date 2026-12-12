(** * ZL2.RtHeapInst — W3 piece (a), pieces 1-2 and the entry (unit-d,           ;           s2). NEW.

    The instance [rt_heap : rt_heap_kit BUD_A] of ZL2/RtHeapKit, at BUD_A = 2^22 live bytes, assembled from three
    facts of live about the same program, joined path by path:
    - Spec/KStepC.raw_malloc_spec_c / raw_free_spec_c (MSafe's mspec: no Unr, every node safe; OWN kept);
    - Spec/LB_Alloc.raw_malloc_LQ / raw_free_LQ (LB's mspecL at LBUDGET = 2^30: at every mmap / mprotect node every
      answer is errno-free ([node_noerr]); QI kept) under the per-class quotas [PQ] and PHI PQ + 2 BUD_A <= LBUDGET;
    - GzEq/PDMalloc.cmalloc_ok (piece 1: cmalloc answers Some when every mmap / mprotect answer is errno-free),
      lifted here to raw_malloc's tree in [twN], the logic over errno-free answers ([raw_malloc_N]).
    [join3]: on every forced path the three posts hold together, so malloc's answer is Some.
    Also [raw_malloc_granted]: the no-budget law (Some on every errno-free path, None allowed elsewhere). *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.PropExec asan_agrees.Lib.MState asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Decode asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.Prelim asan_agrees.Spec.Monad asan_agrees.Spec.MSafe asan_agrees.Spec.STree asan_agrees.Spec.Malloc plain_halts.Spec.Prog plain_halts.Spec.KInv plain_halts.Spec.KStep plain_halts.Spec.KStepC plain_halts.Spec.Unforced
  plain_halts.Spec.MI_Cnt plain_halts.Spec.LB_Logic plain_halts.Spec.LB_Tables plain_halts.Spec.LB_Inv plain_halts.Spec.LB_Sum plain_halts.Spec.LB_Kernel plain_halts.Spec.LB_StmtA plain_halts.Spec.LB_Raw plain_halts.Spec.LB_Init plain_halts.Spec.LB_Alloc.
(*           (#2049): PDMalloc's allocator facts without its gzio imports (ZL2/RtPDM) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtPDM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2 Require Import RtHeapKit.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module PDM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtPDM.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.

(* ------------------------------------------------------------------------- *)
(** * 1. [twN]: every path whose mmap / mprotect answers are errno-free *)

Definition ans_ok (n : node) (rsp : resp) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0 -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => errno_of (eff_ret rsp) = None
  | _ => True
  end.

Fixpoint twN {R} (t : itree node (exc R)) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => match r with Unr => True | Ok a => P a mo end
  | Vis n k => forall rsp mo' evs, nstep n mo rsp mo' evs -> ans_ok n rsp -> twN (k rsp) mo' P
  | Pick k => forall bs, twN (k bs) mo P
  end.

Lemma twN_mono : forall {R} (t : itree node (exc R)) mo (P P' : R -> Model -> Prop),
  twN t mo P -> (forall a mo1, P a mo1 -> P' a mo1) -> twN t mo P'.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P P' H HP; cbn in *.
  - destruct r; [exact I| apply HP; exact H].
  - intros rsp mo' evs Hs Ha. eapply IH; [apply (H rsp mo' evs Hs Ha)| exact HP].
  - intros bs. eapply IH; [apply H| exact HP].
Qed.

Lemma twN_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo P,
  twN t mo (fun a mo1 => twN (f a) mo1 P) -> twN (ebind t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f mo P H; unfold ebind in *; cbn [bind] in *.
  - destruct r; cbn in *; [exact I| exact H].
  - cbn in *. intros rsp mo' evs Hs Ha. apply IH. exact (H rsp mo' evs Hs Ha).
  - cbn in *. intros bs. apply IH. exact (H bs).
Qed.

Section MN.
Context {St : Type}.

Definition mspecN {A} (P : @assn St) (m : SM.M St A) (Q : A -> @assn St) : Prop :=
  forall s mo, P s mo -> twN (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

Lemma mspecN_ret {A} (a : A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecN P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspecN_bind {A B} (m : SM.M St A) (f : A -> SM.M St B) (P : @assn St) (Q1 : A -> @assn St) (Q : B -> @assn St) :
  mspecN P m Q1 -> (forall a, mspecN (Q1 a) (f a) Q) -> mspecN P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind. apply twN_ebind.
  eapply twN_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspecN_pre {A} (m : SM.M St A) (P P' : @assn St) (Q : A -> @assn St) :
  mspecN P m Q -> (forall s mo, P' s mo -> P s mo) -> mspecN P' m Q.
Proof. intros Hm HP s mo H. exact (Hm s mo (HP s mo H)). Qed.

Lemma mspecN_post {A} (m : SM.M St A) (P : @assn St) (Q Q' : A -> @assn St) :
  mspecN P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspecN P m Q'.
Proof. intros Hm HQ s mo H. eapply twN_mono; [exact (Hm s mo H)|]. intros a mo1. apply HQ. Qed.

Lemma mspecN_unr {A} (P : @assn St) (Q : A -> @assn St) : mspecN P munr Q.
Proof. intros s mo _. exact I. Qed.

Lemma mspecN_get (P : @assn St) : mspecN P mget (fun s' s mo => s' = s /\ P s mo).
Proof. intros s mo HP. cbn. auto. Qed.

Lemma mspecN_upd (P : @assn St) (Q : unit -> @assn St) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspecN P (mupd f) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspecN_sys {A} (n : node) (dec : resp -> option A) (P : @assn St) (Q : A -> @assn St) :
  (forall s mo, P s mo -> forall rsp mo' evs a, nstep n mo rsp mo' evs -> ans_ok n rsp -> dec rsp = Some a ->
     Q a s mo') ->
  mspecN P (msys n dec) Q.
Proof.
  intros H s mo HP. unfold msys, enode. cbn. intros rsp mo' evs Hs Ha.
  destruct (dec rsp) as [a|] eqn:E; cbn; [exact (H s mo HP rsp mo' evs a Hs Ha E)| exact I].
Qed.

End MN.

(* ------------------------------------------------------------------------- *)
(** * 2. Piece 1 lifted: raw_malloc answers Some on every errno-free path *)

Section PS.
Context {CE__ : Ceiling}.

(** what an errno-free answer gives the allocator's event (PDMalloc's okans at MAP_FIXED_Z) *)
Definition okansN (e : ev) (z : Z) : Prop :=
  match e with
  | EMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0 -> is_err z = false
  | EMprotect _ _ _ => z = 0
  | _ => True
  end.

Lemma ev_step_N : forall e (P : @assn PState), mspecN P (ev_step e) (fun z s mo => okansN e z).
Proof.
  intros e P.
  destruct e as [req|addr len prot flags|addr len|addr len prot|p c h|w0]; cbn [ev_step].
  - destruct (req =? 0).
    + eapply mspecN_bind; [apply (mspecN_sys _ _ P (fun _ _ _ => True)); intros; exact I|]. intros r.
      eapply mspecN_bind; [apply (mspecN_upd _ (fun _ _ _ => True)); intros; exact I|]. intros ?u.
      apply mspecN_ret. intros; exact I.
    + eapply mspecN_bind; [apply mspecN_get|]. intros s0.
      eapply mspecN_bind; [apply (mspecN_sys _ _ _ (fun _ _ _ => True)); intros; exact I|]. intros [|].
      * eapply mspecN_bind; [apply (mspecN_upd _ (fun _ _ _ => True)); intros; exact I|]. intros ?u.
        apply mspecN_ret. intros; exact I.
      * apply mspecN_ret. intros; exact I.
  - destruct (negb (Z.land flags MAP_FIXED_Z =? 0)) eqn:Ef.
    + eapply mspecN_bind; [apply (mspecN_sys _ _ P (fun _ _ _ => True)); intros; exact I|]. intros a.
      apply mspecN_ret. intros s mo _. cbn [okansN]. intros E. rewrite E in Ef. discriminate Ef.
    + apply negb_false_iff in Ef. apply Z.eqb_eq in Ef. destruct (prot =? 0).
      * eapply mspecN_bind.
        { apply (mspecN_sys _ _ P (fun a _ _ => exists x, a = MmOk x /\ is_err x = false)).
          intros s mo _ rsp mo' evs a _ Ha Hd. cbn [ans_ok] in Ha. specialize (Ha Ef).
          destruct a as [e|x]; [exfalso; exact (PDM.dec_mmap_none_MmErr _ _ _ _ Hd Ha)|].
          exists x. split; [reflexivity|]. rewrite (PDM.dec_mmap_none_MmOk _ _ _ _ Hd).
          apply PDM.is_err_errno_none. exact Ha. }
        intros a. apply mspecN_ret. intros s mo (x & -> & Hx). cbn [okansN]. intros ?u. exact Hx.
      * eapply mspecN_bind.
        { apply (mspecN_sys _ _ P (fun a _ _ => exists x, a = MmOk x /\ is_err x = false)).
          intros s mo _ rsp mo' evs a _ Ha Hd. cbn [ans_ok] in Ha. specialize (Ha Ef).
          destruct a as [e|x]; [exfalso; exact (PDM.dec_mmap_MmErr _ _ _ _ Hd Ha)|].
          exists x. split; [reflexivity|]. rewrite (PDM.dec_mmap_MmOk _ _ _ _ Hd).
          apply PDM.is_err_errno_none. exact Ha. }
        intros a. apply mspecN_ret. intros s mo (x & -> & Hx). cbn [okansN]. intros ?u. exact Hx.
  - eapply mspecN_bind; [apply (mspecN_sys _ _ P (fun _ _ _ => True)); intros; exact I|]. intros a.
    apply mspecN_ret. intros; exact I.
  - eapply mspecN_bind.
    { apply (mspecN_sys _ _ P (fun a _ _ => exists b, a = RgDone b)).
      intros s mo _ rsp mo' evs a _ Ha Hd. cbn [ans_ok] in Ha.
      destruct a as [e|b]; [exfalso; exact (PDM.dec_mprotect_rw_RgErr _ _ _ _ Hd Ha)| eauto]. }
    intros a. apply mspecN_ret. intros s mo (b & ->). reflexivity.
  - apply mspecN_unr.
  - apply mspecN_unr.
Qed.

Lemma membed_N : forall {R} (t : stree ev Z R) (P : R -> Prop) (G : @assn PState), PDM.oktree t P ->
  mspecN G (membed t) (fun r _ _ => P r).
Proof.
  intros R t. induction t as [r|e k IH]; intros P G Ht; cbn [membed].
  - apply mspecN_ret. intros; exact Ht.
  - destruct (match e with EPeek _ _ _ | EUndef _ => true | _ => false end) eqn:Epk.
    { destruct e; try discriminate Epk; intros s mo _; exact I. }
    eapply mspecN_bind; [apply (ev_step_N e G)|]. intros z s mo Hz.
    cbn [PDM.oktree] in Ht.
    destruct e as [a|a len prot flags|a len|a len prot|p c h|w]; cbn [okansN] in Hz; try discriminate Epk.
    + exact (IH z P (fun _ _ => True) (Ht z) s mo I).
    + change MAP_FIXED with MAP_FIXED_Z in Ht.
      destruct (Z.land flags MAP_FIXED_Z =? 0) eqn:E.
      * apply Z.eqb_eq in E. exact (IH z P (fun _ _ => True) (Ht z (Hz E)) s mo I).
      * exact (IH z P (fun _ _ => True) (Ht z) s mo I).
    + exact (IH z P (fun _ _ => True) (Ht z) s mo I).
    + subst z. exact (IH 0 P (fun _ _ => True) Ht s mo I).
Qed.

Lemma raw_malloc_N : forall n (G : @assn PState), size_overflows n = false ->
  mspecN G (raw_malloc n) (fun r _ _ => r <> None).
Proof.
  intros n G Hn. unfold raw_malloc.
  eapply mspecN_bind; [apply mspecN_get|]. intros s0.
  eapply mspecN_bind.
  { eapply mspecN_pre;
      [exact (membed_N (cmalloc (ps_m s0) n) (fun r => snd r <> None) (fun _ _ => True) (PDM.cmalloc_ok _ _ Hn))|].
    intros; exact I. }
  intros [st' p]. cbv beta iota.
  apply (mspecN_bind _ _ _ (fun _ _ _ => snd (st', p) <> None)).
  - apply mspecN_upd. intros s mo H. exact H.
  - intros u. apply mspecN_ret. intros s mo Hp. cbn [snd] in Hp. destruct p; [discriminate| contradiction].
Qed.

(* ------------------------------------------------------------------------- *)
(** * 3. The join: three facts of one tree, path by path *)

Lemma join3 : forall {R} B (t : itree node (exc R)) mo (P1 P2 P3 : R -> Model -> Prop),
  twf t mo (fun r mo1 => match r with Unr => False | Ok a => P1 a mo1 end) ->
  twl B t mo (fun r mo1 => match r with Unr => True | Ok a => P2 a mo1 end) ->
  twN t mo P3 ->
  twf t mo (fun r mo1 => match r with Unr => False | Ok a => P1 a mo1 /\ P2 a mo1 /\ P3 a mo1 end).
Proof.
  intros R B t. induction t as [r|n k IH|k IH]; intros mo P1 P2 P3 H1 H2 H3; cbn in *.
  - destruct r; [exact H1| exact (conj H1 (conj H2 H3))].
  - destruct H1 as [Hs H1]. destruct H2 as [Hne H2]. split; [exact Hs|].
    intros rsp mo' evs Hst. apply IH.
    + exact (H1 rsp mo' evs Hst).
    + exact (proj2 (H2 rsp mo' evs Hst)).
    + apply (H3 rsp mo' evs Hst).
      destruct n; cbn [ans_ok node_noerr] in *;
        first [exact I | intros Hf; exact (Hne Hf rsp mo' evs Hst) | exact (Hne rsp mo' evs Hst)].
  - intros bs. apply IH; auto.
Qed.

Lemma join2 : forall {R} B (t : itree node (exc R)) mo (P1 P2 : R -> Model -> Prop),
  twf t mo (fun r mo1 => match r with Unr => False | Ok a => P1 a mo1 end) ->
  twl B t mo (fun r mo1 => match r with Unr => True | Ok a => P2 a mo1 end) ->
  twf t mo (fun r mo1 => match r with Unr => False | Ok a => P1 a mo1 /\ P2 a mo1 end).
Proof.
  intros R B t. induction t as [r|n k IH|k IH]; intros mo P1 P2 H1 H2; cbn in *.
  - destruct r; [exact H1| exact (conj H1 H2)].
  - destruct H1 as [Hs H1]. destruct H2 as [Hne H2]. split; [exact Hs|].
    intros rsp mo' evs Hst. apply IH; [exact (H1 rsp mo' evs Hst)| exact (proj2 (H2 rsp mo' evs Hst))].
  - intros bs. apply IH; auto.
Qed.

Lemma join_fN : forall {R} (t : itree node (exc R)) mo (P1 P3 : R -> Model -> Prop),
  twf t mo (fun r mo1 => match r with Unr => False | Ok a => P1 a mo1 end) ->
  twN t mo P3 ->
  twN t mo (fun a mo1 => P1 a mo1 /\ P3 a mo1).
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P1 P3 H1 H3; cbn in *.
  - destruct r; [exact I| exact (conj H1 H3)].
  - destruct H1 as [Hs H1]. intros rsp mo' evs Hst Ha. apply IH; [exact (H1 rsp mo' evs Hst)| exact (H3 rsp mo' evs Hst Ha)].
  - intros bs. apply IH; auto.
Qed.

Lemma mspec_join3 {A} B (m : SM.M PState A) (P1 P2 P3 : @assn PState) (Q1 Q2 Q3 : A -> @assn PState) :
  mspec P1 m Q1 -> mspecL B P2 m Q2 -> mspecN P3 m Q3 ->
  mspec (fun s mo => P1 s mo /\ P2 s mo /\ P3 s mo) m (fun a s mo => Q1 a s mo /\ Q2 a s mo /\ Q3 a s mo).
Proof.
  intros H1 H2 H3 s mo (HP1 & HP2 & HP3). unfold mspec, etwf.
  exact (join3 B (m s) mo _ _ _ (H1 s mo HP1) (H2 s mo HP2) (H3 s mo HP3)).
Qed.

Lemma mspec_join2 {A} B (m : SM.M PState A) (P1 P2 : @assn PState) (Q1 Q2 : A -> @assn PState) :
  mspec P1 m Q1 -> mspecL B P2 m Q2 ->
  mspec (fun s mo => P1 s mo /\ P2 s mo) m (fun a s mo => Q1 a s mo /\ Q2 a s mo).
Proof.
  intros H1 H2 s mo (HP1 & HP2). unfold mspec, etwf.
  exact (join2 B (m s) mo _ _ (H1 s mo HP1) (H2 s mo HP2)).
Qed.

(** the no-budget law: safe at every n below the overflow bound; Some on every errno-free path *)
Lemma raw_malloc_granted : forall X G n, frame_ok G -> 0 <= n -> size_overflows n = false ->
  mspec (OWN X G) (raw_malloc n)
    (fun r s mo => match r with Some p => OWN (p :: X) G s mo /\ n < 2 ^ 63 | None => OWN X G s mo end)
  /\ mspecN (OWN X G) (raw_malloc n) (fun r s mo => exists p, r = Some p /\ OWN (p :: X) G s mo).
Proof.
  intros X G n HG Hn Ho. split; [exact (raw_malloc_spec_c X G n HG Hn)|].
  intros s mo HO. eapply twN_mono.
  - exact (join_fN (raw_malloc n s) mo _ _ (raw_malloc_spec_c X G n HG Hn s mo HO) (raw_malloc_N n (fun _ _ => True) Ho s mo I)).
  - intros [r s'] mo1 [H1 H3]. cbn in *. destruct r as [p|]; [exists p; split; [reflexivity| exact (proj1 H1)]| contradiction].
Qed.

End PS.

Section Inst.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(** * 4. The budget: per-class quotas of BUD_A live bytes *)

(** the least request of a small class (class 0: one byte; class c: one more than class c - 1 holds) *)
Definition loc (c : Z) : Z := if c =? 0 then 1 else UNIT * size_class (c - 1) - IB + 1.

Definition BUD_A : Z := 2 ^ 22.

(** the quotas: every small class may hold BUD_A / loc c blocks, the big class BUD_A / MMAP_THRESHOLD *)
Definition PQ (c : Z) : Z :=
  if c =? 63 then BUD_A / MMAP_THRESHOLD + 1
  else if (0 <=? c) && (c <? 48) then BUD_A / loc c + 1 else 0.

Definition loc_f (k : Z) : bool := let c := stc_k k in (c =? 0) || (size_class (c - 1) <=? k).
Lemma loc_b_true : forallb loc_f (zrange 0 8191) = true. Proof. vm_compute. reflexivity. Qed.

Lemma loc_pos : forall c, 0 <= c < 48 -> 1 <= loc c.
Proof.
  intros c Hc. unfold loc. destruct (Z.eqb_spec c 0) as [->|NZ]; [lia|].
  pose proof (size_class_pos (c - 1) ltac:(lia)). unfold UNIT, IB. lia.
Qed.

Lemma loc_le : forall m, 1 <= m < MMAP_THRESHOLD -> loc (size_to_class m) <= m /\ 0 <= size_to_class m < 48.
Proof.
  intros m Hm. pose proof (size_to_class_ok m ltac:(lia)) as [Hc _]. split; [|exact Hc].
  rewrite size_to_class_k. rewrite Z.shiftr_div_pow2 by (unfold IB; lia). unfold IB, MMAP_THRESHOLD in *.
  set (k := (m + 4 - 1) / 2 ^ 4).
  assert (Hk : 0 <= k < 8191)
    by (subst k; change (2 ^ 4) with 16; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hk2 : 16 * k <= m + 3 < 16 * k + 16)
    by (subst k; change (2 ^ 4) with 16; pose proof (Z.div_mod (m + 4 - 1) 16 ltac:(lia));
        pose proof (Z.mod_pos_bound (m + 4 - 1) 16 ltac:(lia)); lia).
  pose proof (forallb_zrange loc_f 0 8191 k loc_b_true ltac:(lia) ltac:(lia)) as H. unfold loc_f in H. cbn zeta in H.
  unfold loc. destruct (stc_k k =? 0) eqn:E0; [lia|]. cbn [orb] in H. apply Z.leb_le in H.
  unfold UNIT, IB. lia.
Qed.

Lemma hsumB_cons : forall p m X, hsumB ((p, m) :: X) = m + hsumB X.
Proof. reflexivity. Qed.

Lemma hsumB_nonneg : forall X, Forall (fun xb : bptr * Z => 1 <= snd xb) X -> 0 <= hsumB X.
Proof.
  induction X as [|[p m] X IH]; intros HF; [cbn; lia|]. apply Forall_cons_iff in HF as [Hm HF]. cbn [snd] in Hm.
  rewrite hsumB_cons. specialize (IH HF). lia.
Qed.

Lemma LRX_bound : forall X c, Forall (fun xb : bptr * Z => 1 <= snd xb) X -> 0 <= c < 48 -> LRX X c * loc c <= hsumB X.
Proof.
  induction X as [|[p m] X IH]; intros c HF Hc; [unfold LRX, zcount, zlen; cbn; lia|].
  apply Forall_cons_iff in HF as [Hm HF]. cbn [snd] in Hm. specialize (IH c HF Hc).
  pose proof (loc_pos c Hc) as Lp. unfold LRX in *. rewrite zcount_cons, hsumB_cons. cbn [snd].
  destruct (negb (MMAP_THRESHOLD <=? m) && (size_to_class m =? c)) eqn:E.
  - apply andb_true_iff in E as [E1 E2]. apply negb_true_iff, Z.leb_gt in E1. apply Z.eqb_eq in E2.
    pose proof (loc_le m ltac:(lia)) as [L _]. rewrite E2 in L.
    replace ((1 + zcount (fun xb : bptr * Z => negb (MMAP_THRESHOLD <=? snd xb) && (size_to_class (snd xb) =? c)) X) * loc c)
      with (loc c + zcount (fun xb : bptr * Z => negb (MMAP_THRESHOLD <=? snd xb) && (size_to_class (snd xb) =? c)) X * loc c)
      by ring.
    lia.
  - lia.
Qed.

Lemma n63_bound : forall X, Forall (fun xb : bptr * Z => 1 <= snd xb) X -> n63X X * MMAP_THRESHOLD <= hsumB X.
Proof.
  induction X as [|[p m] X IH]; intros HF; [unfold n63X, zcount, zlen; cbn; lia|].
  apply Forall_cons_iff in HF as [Hm HF]. cbn [snd] in Hm. specialize (IH HF).
  unfold n63X in *. rewrite zcount_cons, hsumB_cons. cbn [snd].
  destruct (MMAP_THRESHOLD <=? m) eqn:E.
  - apply Z.leb_le in E. unfold MMAP_THRESHOLD in *. lia.
  - lia.
Qed.

Lemma round_up_pg_le : forall x, round_up_pg x <= x + 4095.
Proof.
  intros x. unfold round_up_pg. rewrite PGSZ_eq. change (4096 - 1) with 4095. rewrite land_4095.
  pose proof (Z.mod_pos_bound (- x) 4096 ltac:(lia)). lia.
Qed.

Lemma R63_bound : forall X, Forall (fun xb : bptr * Z => 1 <= snd xb) X -> R63X X <= 2 * hsumB X.
Proof.
  induction X as [|[p m] X IH]; intros HF; [unfold R63X; cbn; lia|].
  apply Forall_cons_iff in HF as [Hm HF]. cbn [snd] in Hm. specialize (IH HF).
  unfold R63X in *. cbn [map]. rewrite zsum_cons, hsumB_cons. cbn [snd].
  destruct (MMAP_THRESHOLD <=? m) eqn:E.
  - apply Z.leb_le in E. pose proof (round_up_pg_le (m + IB + UNIT)). unfold MMAP_THRESHOLD, IB, UNIT in *. lia.
  - lia.
Qed.

Lemma bigb_bound : forall n, 1 <= n -> bigb n <= 2 * n.
Proof.
  intros n Hn. unfold bigb. destruct (MMAP_THRESHOLD <=? n) eqn:E; [|lia].
  apply Z.leb_le in E. pose proof (round_up_pg_le (n + IB + UNIT)). unfold MMAP_THRESHOLD, IB, UNIT in *. lia.
Qed.

Lemma PHI_PQ : PHI PQ + 2 * BUD_A <= LBUDGET.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma PQ_nonneg : forall c, 0 <= PQ c.
Proof.
  intros c. unfold PQ. destruct (c =? 63); [unfold BUD_A, MMAP_THRESHOLD; cbn; lia|].
  destruct ((0 <=? c) && (c <? 48)) eqn:E; [|lia].
  apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  pose proof (loc_pos c (conj E1 E2)). pose proof (Z.div_pos BUD_A (loc c) ltac:(unfold BUD_A; lia) ltac:(lia)). lia.
Qed.

Lemma ROOMX_PQ : forall X n, Forall (fun xb : bptr * Z => 1 <= snd xb) X -> 1 <= n -> hsumB X + n <= BUD_A ->
  ROOMX X PQ n.
Proof.
  intros X n HF Hn Hb. split.
  - intros Hs. pose proof (loc_le n ltac:(lia)) as [L Hc].
    set (c := size_to_class n) in *. pose proof (LRX_bound X c HF Hc) as HL. pose proof (loc_pos c Hc) as Lp.
    unfold PQ. replace (c =? 63) with false by (symmetry; apply Z.eqb_neq; lia).
    replace ((0 <=? c) && (c <? 48)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    assert (Hq : LRX X c + 1 <= BUD_A / loc c).
    { apply Z.div_le_lower_bound; [lia|]. nia. }
    lia.
  - intros Hs. pose proof (n63_bound X HF) as HN. unfold PQ. rewrite Z.eqb_refl.
    assert (Hq : n63X X + 1 <= BUD_A / MMAP_THRESHOLD).
    { apply Z.div_le_lower_bound; [unfold MMAP_THRESHOLD; lia|]. nia. }
    lia.
Qed.

Lemma PHIX_PQ : forall X n, Forall (fun xb : bptr * Z => 1 <= snd xb) X -> 1 <= n -> hsumB X + n <= BUD_A ->
  PHI PQ + R63X X + bigb n <= LBUDGET.
Proof.
  intros X n HF Hn Hb. pose proof PHI_PQ. pose proof (R63_bound X HF). pose proof (bigb_bound n Hn).
  pose proof (hsumB_nonneg X HF). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(** * 5. The instance *)

Definition hH (X : list (bptr * Z)) (G : PState -> Model -> Prop) : @assn PState := fun s mo =>
  OWN (map fst X) G s mo /\ QI X PQ s mo /\ Forall (fun xb : bptr * Z => 1 <= snd xb) X.

Lemma hH_malloc : forall X G n, frame_ok G -> 1 <= n -> hsumB X + n <= BUD_A ->
  mspec (hH X G) (raw_malloc n) (fun r s mo => exists p, r = Some p /\ hH ((p, n) :: X) G s mo).
Proof.
  intros X G n HG Hn Hb s mo (HO & HQ & HF).
  assert (Ho : size_overflows n = false).
  { unfold size_overflows. apply Z.leb_gt. pose proof (hsumB_nonneg X HF). unfold BUD_A in Hb. lia. }
  pose proof (ROOMX_PQ X n HF Hn Hb) as HR. pose proof (PHIX_PQ X n HF Hn Hb) as HPh.
  eapply etwf_mono.
  - exact (mspec_join3 LBUDGET (raw_malloc n) _ _ (fun _ _ => True) _ _ _
             (raw_malloc_spec_c (map fst X) G n HG ltac:(lia)) (raw_malloc_LQ X PQ n ltac:(lia))
             (raw_malloc_N n _ Ho) s mo (conj HO (conj (conj HQ (conj HR HPh)) I))).
  - intros [r s'] mo' (H1 & H2 & H3). cbn [fst snd] in *. destruct r as [p|]; [| contradiction]. exists p.
    split; [reflexivity|].
    split; [exact (proj1 H1)|]. split; [exact (proj1 H2)|]. constructor; [cbn [snd]; lia| exact HF].
Qed.

Lemma hH_free : forall X G p n, frame_ok G -> mspec (hH ((p, n) :: X) G) (raw_free p) (fun _ => hH X G).
Proof.
  intros X G p n HG s mo (HO & HQ & HF). apply Forall_cons_iff in HF as [_ HF].
  eapply etwf_mono.
  - exact (mspec_join2 LBUDGET (raw_free p) _ _ _ _ (raw_free_spec_c (map fst X) G p HG) (raw_free_LQ X PQ p n)
             s mo (conj HO HQ)).
  - intros [u s'] mo' (H1 & H2). split; [exact H1|]. split; [exact H2| exact HF].
Qed.

Lemma hH_perm : forall X Y G s mo, Permutation X Y -> hH X G s mo -> hH Y G s mo.
Proof.
  intros X Y G s mo HP (HO & HQ & HF). split; [exact (OWN_perm _ _ G s mo (Permutation_map fst HP) HO)|].
  split; [exact (QI_perm X Y PQ s mo HP HQ)|].
  apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall _ _) HF).
  eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx].
Qed.

Lemma hH_G : forall X G s mo, hH X G s mo -> G s mo.
Proof. intros X G s mo (HO & _ & _). exact (OWN_G _ _ s mo HO). Qed.

Lemma hH_reG : forall X G G' s mo, hH X G s mo -> G' s mo -> hH X G' s mo.
Proof. intros X G G' s mo ((HL & Hnd & _) & HQ & HF) HG'. split; [|split; [exact HQ| exact HF]]. exact (conj HL (conj Hnd HG')). Qed.

Lemma QI_tid : forall X P s mo t, QI X P s mo -> 0 < bv_unsigned t < PID_MAX_ENVELOPE -> QI X P s (with_tid t mo).
Proof.
  intros X P s mo t [(st & L & BL & LS & E & INV & SI & HAQ & HK & HL & HP) HB] Ht. split; [|exact HB].
  exists st, L, BL, LS. refine (conj E (conj INV (conj SI (conj HAQ (conj _ (conj _ HP)))))).
  - apply (KL_vm_eq L _ mo); [exact HK| apply minv_with_tid; [exact (kl_minv _ _ _ HK)| exact Ht]| | | | | | | |];
      rewrite ?m_halted_with_tid, ?m_vmmaps_with_tid; [exact (kl_halt _ _ _ HK)| reflexivity ..].
  - unfold LI in *. rewrite m_vmmaps_with_tid. exact HL.
Qed.

Lemma hH_init : forall segs mo G, heap_entry segs mo -> G (ps_init (reservedZ segs)) mo ->
  hH [] G (ps_init (reservedZ segs)) mo.
Proof.
  intros segs mo G (brk0 & mbase & sp & lim & inp & t & -> & Ht & Hbrk & Hpos & Hceil & Hsp & Htop & Hlim & Hmb & Hrdr & Hvim) HG.
  pose proof Hbrk as (Hlo & Hhi & Hal).
  split; [|split; [| constructor]].
  - split; [|split; [apply List.NoDup_nil| exact HG]].
    exists (led_init (reservedZ segs)). split; [apply creach_init|]. split; [|intros c []].
    assert (K0 : KL (led_init (reservedZ segs)) (ps_brk (ps_init (reservedZ segs)))
                    (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
    { exact (KL_init segs brk0 mbase sp lim inp _ Hbrk Hpos Hceil Hsp Htop Hmb Hrdr Hvim). }
    apply (KL_vm_eq _ _ _ _ K0); [apply minv_with_tid; [exact (minv_init _ _ _ _ _ _ Hrdr Hvim)| exact Ht]| | | | | | | |];
      rewrite ?m_halted_with_tid, ?m_vmmaps_with_tid; [apply m_halted_init_model| reflexivity ..].
  - apply QI_tid; [| exact Ht].
    apply QI_init; [exact Hbrk| exact Hpos| exact Hceil| exact Hsp| exact PQ_nonneg| | exact Htop| exact Hlim| exact Hmb| exact Hrdr| exact Hvim].
    pose proof PHI_PQ. unfold BUD_A in *. lia.
Qed.

(** the heap rides any model change that keeps lps's invariant and the address space (an open / read / close) *)
Lemma hH_model : forall X G s mo mo', hH X G s mo -> minv mo' -> m_halted mo' = None ->
  m_vmmaps mo' = m_vmmaps mo -> m_kernel mo' = m_kernel mo -> G s mo' -> hH X G s mo'.
Proof.
  intros X G s mo mo' (((L & Hc & HK & Hi) & Hnd & _) & [(st & L2 & BL & LS & E & INV & SI & HAQ & HK2 & HL & HP) HB] & HF)
    Hmi Hh Hvm Hk HG.
  split; [|split; [split; [exists st, L2, BL, LS|exact HB]| exact HF]].
  - split; [|split; [exact Hnd| exact HG]]. exists L. split; [exact Hc|]. split; [|exact Hi].
    apply (KL_vm_eq L _ mo); [exact HK| exact Hmi| exact Hh| rewrite ?Hvm, ?Hk; reflexivity ..].
  - refine (conj E (conj INV (conj SI (conj HAQ (conj _ (conj _ HP)))))).
    + apply (KL_vm_eq L2 _ mo); [exact HK2| exact Hmi| exact Hh| rewrite ?Hvm, ?Hk; reflexivity ..].
    + unfold LI in *. rewrite Hvm. exact HL.
Qed.

(** lps's invariant holds wherever the heap does *)
Lemma hH_minv : forall X G s mo, hH X G s mo -> minv mo /\ m_halted mo = None.
Proof. intros X G s mo (((L & _ & HK & _) & _ & _) & _ & _). exact (conj (kl_minv _ _ _ HK) (kl_halt _ _ _ HK)). Qed.

(** the heap reads only the allocator's state and the break of [PState] *)
Lemma hH_other : forall X G s s' mo, hH X G s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> G s' mo ->
  hH X G s' mo.
Proof.
  intros X G s s' mo (HO & [(st & L2 & BL & LS & E & INV & SI & HAQ & HK2 & HL & HP) HB] & HF) Hm Hb HG.
  split; [exact (OWN_other _ _ s s' mo HO Hm Hb HG)|]. split; [|exact HF]. split; [|exact HB].
  exists st, L2, BL, LS. rewrite Hm, Hb. exact (conj E (conj INV (conj SI (conj HAQ (conj HK2 (conj HL HP)))))).
Qed.

Definition rt_heap : rt_heap_kit BUD_A :=
  mkHeapKit BUD_A hH hH_malloc hH_free hH_perm hH_G hH_reG hH_init.

End Inst.
