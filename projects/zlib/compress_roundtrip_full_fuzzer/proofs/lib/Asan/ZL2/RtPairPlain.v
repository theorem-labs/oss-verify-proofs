(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtPairPlain — A4's plain-allocator bridge (         ,           ;           s2). NEW.
    r1 (with A4 r4,           s2 D2): madvise is a memory request; its arm of [mem_nstep_obs] is in ZL2.RtPairMem,
    the heap-free half split out at r1 (                 offer) so A1's laws import it. Needs Lib/Nodes r2.

    [plain_laws : alloc_laws PhiPl HPl alP] (ZL2.RtPairA r3) for the plain allocator alP = (Prog.raw_malloc,
    Prog.raw_free, RtMSpec.g_malloc_s, RtMSpec.g_free_s), from unit-d's heap facts (ZL2.RtHeapInst.raw_malloc_granted:
    no Unr on any path, Some on every errno-free path) and Spec/KStepC.raw_free_spec_c. No budget.
    - [PhiPl] = True: no node condition ([tglob_PhiPl] discharges A4's premise on the plain side);
    - [HPl X] = KStep's [OWN] of the live blocks [map fst X], no frame.

    The heap-free half (Parts 1-3 below and obs_rt_kl) is in ZL2.RtPairMem (r1 split it out).
    Here: unit-d's granted-path post ([twN_path_ok]), the silent step from the heap facts ([stot_of_heap]),
    and Part 4, the laws; law_obs by RtPairMem.obs_rt_kl, so [OWN] rides an observable node. *)

From Stdlib Require Import ZArith List Lia Bool Permutation Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Mmap Mprotect Madvise.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.KInv
  Core.Spec.KStep Core.Spec.KStepC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtHeapKit Core.ZL2.RtHeapInst.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

(** ** 2b. unit-d's answers cover every granted one *)

Section Node.
Context {CE__ : Ceiling}.

(** a granted answer is one unit-d's twN covers, and a granted step is an nstep *)
Lemma mem_granted_ans_ok : forall n rsp, mem_node n -> mem_granted n rsp -> RtHeapInst.ans_ok n rsp.
Proof.
  intros n rsp Hn Hg. destruct n; try contradiction; cbn [mem_granted RtHeapInst.ans_ok] in *; auto.
Qed.
End Node.

(** ** 3b. The silent step of A4's form from the heap facts *)

Section Tree3.
Context {CE__ : Ceiling}.

(** unit-d's granted-path post along an nstep_ok path *)
Lemma twN_path_ok : forall {R} (t : itree node (exc R)) mo (P : R -> Model -> Prop) tr r mo',
  memtree t -> RtHeapInst.twN t mo P -> tpath nstep_ok t mo tr r mo' ->
  match r with Unr => True | Ok a => P a mo' end.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo P tr r mo' Ht HN Hp; cbn [memtree tpath RtHeapInst.twN] in *.
  - destruct Hp as (<- & -> & ->). exact HN.
  - destruct Ht as [Hn Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & _).
    eapply IH; [exact (Hk rsp)| | exact Hp].
    apply (HN rsp mo1 evs (mem_nstep_of_ok n mo rsp mo1 evs Hn Hst)).
    apply mem_granted_ans_ok; [exact Hn| exact (nstep_ok_granted _ _ _ _ _ Hst)].
  - destruct Hp as [bs Hp]. eapply IH; [exact (Ht bs)| exact (HN bs)| exact Hp].
Qed.

(** the silent step of A4's form, from the heap's safety (no Unr leaf on any nstep path) and its granted post *)
Lemma stot_of_heap : forall {St A} (t : itree node (exc (A * St))) mo (P : A -> St -> Model -> Prop),
  memtree t ->
  twf t mo (fun r _ => match r with Unr => False | Ok _ => True end) ->
  RtHeapInst.twN t mo (fun p mo1 => P (fst p) (snd p) mo1) ->
  STOT nstep_ok nexit t mo (fun a s' mo' => P a s' mo' /\ obs_eq mo mo').
Proof.
  intros St A t mo P Ht HS HN. split; [| split].
  - intros tr r mo' Hp. destruct (memtree_path t mo tr r mo' Ht Hp) as (-> & O & Hp').
    pose proof (twf_tpath t mo _ [] r mo' HS Hp') as HU.
    pose proof (twN_path_ok t mo _ [] r mo' Ht HN Hp) as HP.
    split; [reflexivity|]. destruct r as [|[a s']]; [destruct HU|]. exists a, s'. split; [reflexivity|].
    split; [exact HP| exact O].
  - intros tr Hx. exact (memtree_noexit t mo tr Ht Hx).
  - destruct (memtree_exists t mo _ Ht HS) as [(r & mo' & Hp)|Hs]; [left; exists r, mo'; exact Hp| right; exact Hs].
Qed.
End Tree3.

(** ** 4. The plain allocator's laws: [alloc_laws PhiPl HPl alP] *)

Section Laws.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.

(** no restriction on the nodes; the heap is KStep's [OWN] of the live blocks, with no frame *)
Definition PhiPl : node -> Model -> Prop := fun _ _ => True.
Definition HPl (X : list (Prog.bptr * Z)) : St -> Model -> Prop := OWN (map fst X) (fun _ _ => True).

(** the frame that carries the stdout buffer through an allocator call *)
Definition Gso (s0 : St) : St -> Model -> Prop := fun s _ => Prog.ps_so s = Prog.ps_so s0.

Lemma frame_ok_Gso : forall s0, frame_ok (Gso s0).
Proof. intros s0 s s' mo mo' _ Hso _ Hg. unfold Gso in *. rewrite Hso. exact Hg. Qed.

Lemma OWN_reG : forall X G G' s mo, OWN X G s mo -> G' s mo -> OWN X G' s mo.
Proof. intros X G G' s mo (HL & Hnd & _) HG'. exact (conj HL (conj Hnd HG')). Qed.

Lemma twN_of_twf : forall {R} (t : itree node (exc R)) mo (P : R -> Model -> Prop),
  twf t mo (fun r mo1 => match r with Unr => False | Ok a => P a mo1 end) -> RtHeapInst.twN t mo P.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo P H; cbn [twf RtHeapInst.twN] in *.
  - destruct r; [destruct H| exact H].
  - destruct H as [_ H]. intros rsp mo' evs Hs _. exact (IH rsp mo' P (H rsp mo' evs Hs)).
  - intros bs. exact (IH bs mo P (H bs)).
Qed.

Lemma size_ok : forall n, 1 <= n <= PAIR_NMAX -> 0 <= n /\ size_overflows n = false.
Proof. intros n Hn. unfold PAIR_NMAX in Hn. split; [lia|]. unfold size_overflows. apply Z.leb_gt. lia. Qed.

(** an allocator call is silent in A4's sense when its tree issues only memory requests, no nstep path ends Unr, and
    every errno-free path ends in the post with the stdout buffer kept *)
Lemma sspec_of_heap : forall {A} (Phi : node -> Model -> Prop) (P : St -> Model -> Prop) (m : Monad.M St A)
    (Q : A -> St -> Model -> Prop),
  mtree m ->
  (forall s mo, P s mo -> twf (m s) mo (fun r _ => match r with Unr => False | Ok _ => True end)) ->
  (forall s mo, P s mo ->
     RtHeapInst.twN (m s) mo (fun p mo1 => Q (fst p) (snd p) mo1 /\ Prog.ps_so (snd p) = Prog.ps_so s)) ->
  sspec Phi P m Q.
Proof.
  intros A Phi P m Q Hm H1 H2. unfold sspec. intros s mo HP _.
  eapply STOT_mono;
    [exact (stot_of_heap (m s) mo (fun a s' mo' => Q a s' mo' /\ Prog.ps_so s' = Prog.ps_so s)
              (Hm s) (H1 s mo HP) (H2 s mo HP))|].
  intros a s' mo1 [[HQ Hso] HO]. exact (conj HQ (conj Hso HO)).
Qed.

Lemma mspec_pick1 : forall (P : St -> Model -> Prop), mspec P (Monad.mpick 1) (fun _ => P).
Proof. intros P s mo HP. cbn. intros bs. exact HP. Qed.

Lemma mspecN_pick1 : forall (P : St -> Model -> Prop), RtHeapInst.mspecN P (Monad.mpick 1) (fun _ => P).
Proof. intros P s mo HP. cbn. intros bs. exact HP. Qed.

(** the harness's malloc: Prog's block, then a picked address *)
Lemma g_malloc_heap : forall X G n, frame_ok G -> 0 <= n -> size_overflows n = false ->
  mspec (OWN X G) (g_malloc_s n)
    (fun r s mo => match r with Some p => OWN (fst p :: X) G s mo | None => OWN X G s mo end)
  /\ RtHeapInst.mspecN (OWN X G) (g_malloc_s n) (fun r s mo => exists p, r = Some p /\ OWN (fst p :: X) G s mo).
Proof.
  intros X G n HG H0 Ho. destruct (RtHeapInst.raw_malloc_granted X G n HG H0 Ho) as [H1 H2].
  unfold g_malloc_s. split.
  - eapply mspec_bind; [exact H1|]. intros [b|]; cbv beta iota.
    + eapply mspec_bind; [apply (mspec_pick1 (fun s mo => OWN (b :: X) G s mo /\ n < 2 ^ 63))|].
      intros bs. apply mspec_ret. intros s mo [HO _]. exact HO.
    + apply mspec_ret. intros s mo HO. exact HO.
  - eapply RtHeapInst.mspecN_bind; [exact H2|]. intros [b|]; cbv beta iota.
    + eapply RtHeapInst.mspecN_bind;
        [apply (mspecN_pick1 (fun s mo => exists p, Some b = Some p /\ OWN (p :: X) G s mo))|].
      intros bs. apply RtHeapInst.mspecN_ret. intros s mo (p & E & HO). injection E as <-.
      exists (b, hd 0 bs). split; [reflexivity| exact HO].
    + apply RtHeapInst.mspecN_ret. intros s mo (p & E & _). discriminate E.
Qed.

Lemma plain_dm : forall X n, 1 <= n <= PAIR_NMAX ->
  sspec PhiPl (HPl X) (al_dm alP n) (fun r s mo => exists b, r = Some b /\ HPl ((b, n) :: X) s mo).
Proof.
  intros X n Hn. destruct (size_ok n Hn) as [H0 Ho]. change (al_dm alP n) with (Prog.raw_malloc n).
  apply sspec_of_heap; [apply mtree_raw_malloc| |].
  - intros s mo HO.
    pose proof (proj1 (RtHeapInst.raw_malloc_granted (map fst X) (Gso s) n (frame_ok_Gso s) H0 Ho) s mo
                  (OWN_reG _ _ (Gso s) s mo HO eq_refl)) as H.
    unfold etwf in H. eapply twf_mono; [exact H|]. intros [|[a s']] mo1 Hr; cbn [fst snd] in Hr |- *; [exact Hr| exact I].
  - intros s mo HO.
    pose proof (proj2 (RtHeapInst.raw_malloc_granted (map fst X) (Gso s) n (frame_ok_Gso s) H0 Ho) s mo
                  (OWN_reG _ _ (Gso s) s mo HO eq_refl)) as H.
    eapply RtHeapInst.twN_mono; [exact H|]. intros [r s'] mo1 Hr. cbn [fst snd] in Hr |- *.
    destruct Hr as (p & -> & HO1).
    split; [exists p; split; [reflexivity| exact (OWN_reG _ _ (fun _ _ => True) s' mo1 HO1 I)]| exact (OWN_G _ _ _ _ HO1)].
Qed.

Lemma plain_gm : forall X n, 1 <= n <= PAIR_NMAX ->
  sspec PhiPl (HPl X) (al_gm alP n) (fun r s mo => exists p, r = Some p /\ HPl ((fst p, n) :: X) s mo).
Proof.
  intros X n Hn. destruct (size_ok n Hn) as [H0 Ho]. change (al_gm alP n) with (g_malloc_s n).
  apply sspec_of_heap; [apply mtree_g_malloc_s| |].
  - intros s mo HO.
    pose proof (proj1 (g_malloc_heap (map fst X) (Gso s) n (frame_ok_Gso s) H0 Ho) s mo
                  (OWN_reG _ _ (Gso s) s mo HO eq_refl)) as H.
    unfold etwf in H. eapply twf_mono; [exact H|]. intros [|[a s']] mo1 Hr; cbn [fst snd] in Hr |- *; [exact Hr| exact I].
  - intros s mo HO.
    pose proof (proj2 (g_malloc_heap (map fst X) (Gso s) n (frame_ok_Gso s) H0 Ho) s mo
                  (OWN_reG _ _ (Gso s) s mo HO eq_refl)) as H.
    eapply RtHeapInst.twN_mono; [exact H|]. intros [r s'] mo1 Hr. cbn [fst snd] in Hr |- *.
    destruct Hr as (p & -> & HO1).
    split; [exists p; split; [reflexivity| exact (OWN_reG _ _ (fun _ _ => True) s' mo1 HO1 I)]| exact (OWN_G _ _ _ _ HO1)].
Qed.

Lemma plain_free : forall X b, sspec PhiPl (OWN (b :: map fst X) (fun _ _ => True)) (Prog.raw_free b) (fun _ => HPl X).
Proof.
  intros X b. apply sspec_of_heap; [apply mtree_raw_free| |].
  - intros s mo HO.
    pose proof (raw_free_spec_c (map fst X) (Gso s) b (frame_ok_Gso s) s mo (OWN_reG _ _ (Gso s) s mo HO eq_refl)) as H.
    unfold etwf in H. eapply twf_mono; [exact H|]. intros [|[a s']] mo1 Hr; cbn [fst snd] in Hr |- *; [exact Hr| exact I].
  - intros s mo HO.
    pose proof (raw_free_spec_c (map fst X) (Gso s) b (frame_ok_Gso s) s mo (OWN_reG _ _ (Gso s) s mo HO eq_refl)) as H.
    unfold etwf in H. apply twN_of_twf. eapply twf_mono; [exact H|].
    intros [|[u s']] mo1 Hr; cbn [fst snd] in Hr |- *; [exact Hr|].
    split; [exact (OWN_reG _ _ (fun _ _ => True) s' mo1 Hr I)| exact (OWN_G _ _ _ _ Hr)].
Qed.

Lemma plain_df : forall X b n, sspec PhiPl (HPl ((b, n) :: X)) (al_df alP b) (fun _ => HPl X).
Proof. intros X b n. change (al_df alP b) with (Prog.raw_free b). exact (plain_free X b). Qed.

Lemma plain_gf : forall X p n, sspec PhiPl (HPl ((fst p, n) :: X)) (al_gf alP p) (fun _ => HPl X).
Proof. intros X p n. change (al_gf alP p) with (Prog.raw_free (fst p)). exact (plain_free X (fst p)). Qed.

Lemma plain_perm : forall X Y s mo, Permutation X Y -> HPl X s mo -> HPl Y s mo.
Proof. intros X Y s mo HP HO. exact (OWN_perm _ _ _ s mo (Permutation_map fst HP) HO). Qed.

Lemma plain_so : forall X s mo so, HPl X s mo -> HPl X (Prog.set_so_ps so s) mo.
Proof. intros X s mo so HO. exact (OWN_other _ _ s (Prog.set_so_ps so s) mo HO eq_refl eq_refl I). Qed.

Lemma plain_obs : forall X s mo n rsp mo' evs, HPl X s mo -> obs_node n -> PhiPl n mo -> nstep_ok n mo rsp mo' evs ->
  HPl X s mo'.
Proof.
  intros X s mo n rsp mo' evs ((L & Hc & HK & Hi) & Hnd & _) Hn _ [Hst _].
  destruct (obs_rt_kl n mo rsp mo' evs Hn (kl_minv _ _ _ HK) (kl_halt _ _ _ HK) Hst) as ([Hh Hmi] & Hvm).
  split; [|split; [exact Hnd| exact I]]. exists L. split; [exact Hc|]. split; [|exact Hi].
  apply (KL_vm_eq L _ mo); [exact HK| exact Hmi| exact Hh| rewrite Hvm; reflexivity ..].
Qed.

(** THE BRIDGE: the plain allocator satisfies A4's laws *)
Theorem plain_laws : alloc_laws PhiPl HPl alP.
Proof.
  constructor;
    [exact plain_dm| exact plain_df| exact plain_gm| exact plain_gf| exact plain_perm| exact plain_so| exact plain_obs].
Qed.

(** [PhiPl] restricts nothing, so A4's node-condition premise on the plain side holds of every tree *)
Lemma tglob_PhiPl : forall {R} (t : itree node R) mo, tglob nstep_ok PhiPl t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo; cbn [tglob].
  - exact I.
  - split; [exact I|]. intros rsp mo' evs _. apply IH.
  - intros bs. apply IH.
Qed.

(** the heap at the program's start (unit-d's entry condition, ZL2.RtHeapKit.heap_entry) *)
Lemma HPl_init : forall segs mo, RtHeapKit.heap_entry segs mo -> HPl [] (Prog.ps_init (Prog.reservedZ segs)) mo.
Proof. intros segs mo H. exact (proj1 (RtHeapInst.hH_init segs mo (fun _ _ => True) H I)). Qed.

End Laws.
