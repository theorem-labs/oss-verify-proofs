(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtPairMem — the heap-free half of A4's allocator facts (         ,           ). NEW, with A4 r4.

    Split out of ZL2.RtPairPlain (r0         ) so that ZL2.RtMSpecALaws (A1's laws,               ) can Require
    these facts instead of carrying a copy; it imports no unit-d file. Needs Lib/Nodes r2 (NMadvise).
    Part 1: trees that issue only memory requests (brk / mmap / munmap / mprotect / madvise): [memtree], [mtree].
    Part 2: such a node emits nothing and keeps every observable part ([mem_nstep_obs], [mem_nstep_ok_obs]); no
      exit ([mem_nexit]).
    Part 3: such a tree under [nstep_ok]: paths silent ([memtree_path]), no exit ([memtree_noexit]), a granted
      path or a refusal stop at once ([memtree_exists], by classic; F1: under [twf], an nsafe memory node has an lps
      answer, [mem_nstep_exists], so a node with no granted answer is a refusal).
    Part 4: an open / read / writev / close / ioctl keeps lps's invariant and the address space ([obs_rt_kl]). *)

From Stdlib Require Import ZArith List Lia Bool Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Mmap Mprotect Madvise.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  UbsanAgrees.ZL2.RtPairA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

(** ** 1. Trees of memory requests only *)

Fixpoint memtree {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => mem_node n /\ forall rsp, memtree (k rsp)
  | Pick k => forall bs, memtree (k bs)
  end.

Lemma memtree_bind : forall {A B} (t : itree node A) (f : A -> itree node B),
  memtree t -> (forall a, memtree (f a)) -> memtree (ITree.bind node t f).
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f Ht Hf; cbn [ITree.bind memtree] in *.
  - apply Hf.
  - destruct Ht as [Hn Hk]. split; [exact Hn|]. intros rsp. apply IH; [apply Hk| exact Hf].
  - intros bs. apply IH; [apply Ht| exact Hf].
Qed.

Lemma memtree_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)),
  memtree t -> (forall a, memtree (f a)) -> memtree (ebind t f).
Proof.
  intros A B t f Ht Hf. unfold ebind. apply memtree_bind; [exact Ht|]. intros [|a]; [exact I| apply Hf].
Qed.

Section MT.
Context {St : Type}.
Local Notation MS := (Monad.M St).

Definition mtree {A} (m : MS A) : Prop := forall s, memtree (m s).

Lemma mtree_ret {A} (a : A) : mtree (Monad.mret a).
Proof. intros s. exact I. Qed.

Lemma mtree_unr {A} : mtree (Monad.munr (A:=A)).
Proof. intros s. exact I. Qed.

Lemma mtree_get : mtree Monad.mget.
Proof. intros s. exact I. Qed.

Lemma mtree_upd (f : St -> St) : mtree (Monad.mupd f).
Proof. intros s. exact I. Qed.

Lemma mtree_pick (n : Z) : mtree (Monad.mpick n).
Proof. intros s. cbn. intros bs. exact I. Qed.

Lemma mtree_bind {A B} (m : MS A) (k : A -> MS B) : mtree m -> (forall a, mtree (k a)) -> mtree (Monad.mbind m k).
Proof.
  intros Hm Hk s. unfold Monad.mbind. apply memtree_ebind; [apply Hm|]. intros [a s']. apply Hk.
Qed.

Lemma mtree_sys {A} (n : node) (dec : resp -> option A) : mem_node n -> mtree (Monad.msys n dec).
Proof.
  intros Hn s. unfold Monad.msys, enode. cbn [memtree]. split; [exact Hn|].
  intros rsp. destruct (dec rsp); exact I.
Qed.
End MT.

Ltac mt :=
  repeat first
    [ apply mtree_ret | apply mtree_unr | apply mtree_get | apply mtree_upd | apply mtree_pick
    | (apply mtree_sys; exact I)
    | (apply mtree_bind; [| let a := fresh "a" in intros a; try destruct a])
    | match goal with |- mtree (if ?b then _ else _) => destruct b end ].

Section ProgT.
Context {CE__ : Ceiling}.

Lemma mtree_ev_step : forall e, mtree (Prog.ev_step e).
Proof. intros e. destruct e; cbn [Prog.ev_step]; mt. Qed.

Lemma mtree_membed : forall {R} (t : stree ev Z R), mtree (Prog.membed t).
Proof.
  intros R t. induction t as [r|e k IH]; cbn [Prog.membed].
  - apply mtree_ret.
  - apply mtree_bind; [apply mtree_ev_step| exact IH].
Qed.

Lemma mtree_raw_malloc : forall n, mtree (Prog.raw_malloc n).
Proof. intros n. unfold Prog.raw_malloc. mt. apply mtree_membed. Qed.

Lemma mtree_raw_free : forall p, mtree (Prog.raw_free p).
Proof. intros p. unfold Prog.raw_free. mt. apply mtree_membed. Qed.

Lemma mtree_g_malloc_s : forall n, mtree (g_malloc_s n).
Proof. intros n. unfold g_malloc_s. apply mtree_bind; [apply mtree_raw_malloc|]. intros [b|]; mt. Qed.

Lemma mtree_g_free_s : forall p, mtree (g_free_s p).
Proof. intros p. unfold g_free_s. apply mtree_raw_free. Qed.
End ProgT.

(** ** 2. A memory request emits no event and moves only the address space *)

Section Node.
Context {CE__ : Ceiling}.

Lemma nstep_mmap_check : forall addr len prot flags mo eff mo' evs,
  nstep (NMmap addr len prot flags) mo eff mo' evs ->
  check_mmap (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags)
             (Z_to_bv 64 (-1)) (Z_to_bv 64 0) eff mo = CheckOk mo' evs.
Proof.
  intros addr len prot flags mo eff mo' evs H. cbn [nstep node_input] in H. destruct H as [_ [H _]].
  rewrite <- check_syscall_ok_iff in H. rewrite check_syscall_mmap in H by reflexivity.
  cbn [in_arg in_args nth pure_input] in H. exact H.
Qed.

(** the observable fields, as one tuple; every memory update of lps keeps it *)
Definition obsf (m : Model) := (m_fd m, m_io m, m_fsys m, m_proc m, m_lim m, m_time m).

Lemma obs_eq_of_obsf : forall m1 m2, obsf m1 = obsf m2 -> obs_eq m1 m2.
Proof.
  intros m1 m2 E. unfold obsf in E. injection E as E1 E2 E3 E4 E5 E6. unfold obs_eq. repeat split; assumption.
Qed.

Lemma obsf_with_vmmaps : forall h m, obsf (with_vmmaps h m) = obsf m.
Proof. reflexivity. Qed.
Lemma obsf_with_vm_backing : forall lz mt m, obsf (with_vm_backing lz mt m) = obsf m.
Proof. reflexivity. Qed.
Lemma obsf_vm_forget_range : forall lo hi m, obsf (vm_forget_range lo hi m) = obsf m.
Proof. reflexivity. Qed.
Lemma obsf_vm_add_lazy : forall a n m, obsf (vm_add_lazy a n m) = obsf m.
Proof. reflexivity. Qed.
Lemma obsf_forget_vm_ranges : forall l m, obsf (Mmap.forget_vm_ranges l m) = obsf m.
Proof.
  induction l as [|[a n] l IH]; intros m; cbn [Mmap.forget_vm_ranges]; [reflexivity|].
  rewrite IH. apply obsf_vm_forget_range.
Qed.
Lemma obsf_with_brk_next : forall m req r, obsf (Mmap.with_brk_next m req r) = obsf m.
Proof. intros. unfold Mmap.with_brk_next. cbv zeta. rewrite obsf_forget_vm_ranges. apply obsf_with_vmmaps. Qed.
Lemma obsf_with_mmap_backing : forall flags a n m, obsf (Mmap.with_mmap_backing flags a n m) = obsf m.
Proof.
  intros. unfold Mmap.with_mmap_backing.
  match goal with |- obsf (if ?b then _ else _) = _ => destruct b end; [apply obsf_vm_add_lazy| reflexivity].
Qed.
Lemma obsf_with_mmap_replacement : forall flags a n m, obsf (Mmap.with_mmap_replacement flags a n m) = obsf m.
Proof. intros. unfold Mmap.with_mmap_replacement. rewrite obsf_with_mmap_backing. apply obsf_vm_forget_range. Qed.
Lemma obsf_with_mmap_destroyed : forall a n h m, obsf (Mmap.with_mmap_destroyed a n h m) = obsf m.
Proof. intros. unfold Mmap.with_mmap_destroyed. rewrite obsf_vm_forget_range. apply obsf_with_vmmaps. Qed.
Lemma obsf_mprotect_model_next : forall m a n, obsf (Mprotect.mprotect_model_next m a n) = obsf m.
Proof. intros. unfold Mprotect.mprotect_model_next. cbv zeta. apply obsf_with_vmmaps. Qed.

Lemma obsf_madvise_next : forall m a n,
  obsf (LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Madvise.madvise_dontneed_next m a n) = obsf m.
Proof. reflexivity. Qed.

Ltac obs_close :=
  apply obs_eq_of_obsf;
  rewrite ?obsf_with_brk_next, ?obsf_with_mmap_replacement, ?obsf_with_mmap_backing, ?obsf_with_mmap_destroyed,
          ?obsf_mprotect_model_next, ?obsf_forget_vm_ranges, ?obsf_vm_forget_range, ?obsf_with_vmmaps,
          ?obsf_with_vm_backing, ?obsf_vm_add_lazy, ?obsf_madvise_next;
  reflexivity.

(** Lib/Nodes' crush_check (section-local there), copied *)
Ltac crush_check2 H :=
  repeat (cbv zeta beta iota in H;
          lazymatch type of H with
          | CheckReject = _ => discriminate H
          | CheckUnmodeled = _ => discriminate H
          | CheckOk _ _ = CheckOk _ _ => fail
          | check_ret_only _ _ _ _ = CheckOk _ _ => apply check_ret_only_ok_iff in H as (? & ? & ?); subst
          | (match ?x with _ => _ end) = _ => destruct x eqn:?
          end);
  try (lazymatch goal with G : CheckOk _ _ = CheckOk _ _ |- _ => injection G as <- <- end).

(**         (7706 move): an accepted madvise answer emits no event (the moved Lib/Nodes has no madvise shape). *)
Lemma check_madvise_evs_nil : forall a l adv eff m m' evs, check_madvise a l adv eff m = CheckOk m' evs -> evs = [].
Proof. intros a l adv eff m m' evs H. unfold check_madvise in H. crush_check2 H; reflexivity. Qed.

(**         (7706 move): madvise's node relation in the form of Lib/Nodes' [nstep_mprotect_iff] (the moved
              has no madvise twin). *)
Lemma nstep_madvise_iff : forall addr len advice mo eff mo' evs,
  nstep (NMadvise addr len advice) mo eff mo' evs <->
  (check_madvise (Z_to_bv 64 addr) (Z_to_bv 64 len) (int32 (Z_to_bv 64 advice)) eff mo = CheckOk mo' evs
   /\ ~ spurious_refusal_cfg alloc_forced_cfg
          (pure_input 233 [Z_to_bv 64 addr; Z_to_bv 64 len; Z_to_bv 64 advice]) mo eff).
Proof.
  intros. cbn [nstep node_input]. rewrite <- check_syscall_ok_iff. dispatch_pure check_syscall_madvise.
  split; [tauto|]. intros [H Hns]. split; [exact (check_madvise_evs_nil _ _ _ _ _ _ _ H)| auto].
Qed.

Lemma mem_nstep_obs : forall n mo eff mo' evs, mem_node n -> nstep n mo eff mo' evs -> evs = [] /\ obs_eq mo mo'.
Proof.
  intros n mo eff mo' evs Hn H. destruct n; try contradiction.
  - apply nstep_brk_iff in H. destruct H as [H _].
    split; [exact (proj1 (proj2 (check_brk_shape _ _ _ _ _ H)))|].
    unfold check_brk in H. crush_check2 H; obs_close.
  - pose proof H as H0. cbn [nstep] in H0. destruct H0 as [Ev _]. split; [exact Ev|].
    apply nstep_mmap_check in H. unfold check_mmap in H. crush_check2 H;
      (*         (7706 move): the #2049 MAP_FIXED overflow arm answers without a model change *)
      try (unfold check_mmap_fixed_overflow in H; crush_check2 H); obs_close.
  - apply nstep_munmap_iff in H. destruct H as [H _]. (*          #2049 munmap is an injected family *)
    split; [exact (proj1 (proj2 (check_munmap_shape _ _ _ _ _ _ H)))|].
    unfold check_munmap in H. crush_check2 H; obs_close.
  - apply nstep_mprotect_iff in H. destruct H as [H _].
    split; [exact (proj1 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H)))|].
    unfold check_mprotect in H. crush_check2 H; obs_close.
  - (* r1: madvise (A4 r4) *) apply nstep_madvise_iff in H. destruct H as [H _].
    split; [exact (check_madvise_evs_nil _ _ _ _ _ _ _ H)|].
    unfold check_madvise in H. crush_check2 H; obs_close.
Qed.

(** the same under A4's node relation, and no memory request exits *)
Lemma mem_nstep_ok_obs : forall n mo eff mo' evs, mem_node n -> nstep_ok n mo eff mo' evs ->
  evs = [] /\ obs_eq mo mo'.
Proof.
  intros n mo eff mo' evs Hn [H _]. apply (mem_nstep_obs n mo eff mo' evs Hn).
  destruct n; try contradiction; exact H.
Qed.

Lemma mem_nexit : forall n mo code mo', mem_node n -> nexit n mo code mo' -> False.
Proof. intros n mo code mo' Hn Hx. destruct n; try contradiction; exact Hx. Qed.

Lemma mem_nstep_of_ok : forall n mo rsp mo' evs, mem_node n -> nstep_ok n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs Hn [H _]. destruct n; try contradiction; exact H. Qed.

(** F1: lps is receptive (Checks/Progress), an nsafe memory node is never Unmodeled, and a spurious refusal has a
    grant beside it, which is a node step; so an nsafe memory node has a node step *)
Lemma exists_of_facts : forall n i mo, node_input n = Some i ->
  (forall eff mo' evs, nstep n mo eff mo' evs <->
     evs = [] /\ syscall_spec i mo (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok eff mo' evs)
     /\ ~ spurious_refusal_cfg alloc_forced_cfg i mo eff) ->
  ~ syscall_spec i mo LinuxProcessSemantics.LinuxProcessSem.Monad.Unmodeled ->
  (forall eff mo' evs, syscall_spec i mo (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok eff mo' evs) -> evs = []) ->
  exists eff mo' evs, nstep n mo eff mo' evs.
Proof.
  intros n i mo Hi Hn Hnu Hev.
  pose proof (receptive i mo) as W.
  destruct (syscall_spec_witness i mo) as [eff m1 evs|]; [|contradiction].
  destruct (classic (spurious_refusal_cfg alloc_forced_cfg i mo eff)) as [Hsp|Hnsp].
  - destruct Hsp as (_ & _ & eff' & m' & evs' & Hs' & Hr').
    exists eff', m', evs'. apply Hn. split; [exact (Hev _ _ _ Hs')|]. split; [exact Hs'|].
    intros (_ & Hr & _). congruence.
  - exists eff, m1, evs. apply Hn. split; [exact (Hev _ _ _ W)|]. split; [exact W| exact Hnsp].
Qed.

Lemma check_brk_no_unmodeled : forall req eff m, check_brk req eff m <> CheckUnmodeled.
Proof.
  intros req [r ws zs us cs ci] m. unfold check_brk. destruct ws; [|discriminate]. destruct cs; [|discriminate].
  destruct ci; [|discriminate]. destruct (_ && _); discriminate.
Qed.

Lemma mem_nstep_exists : forall n mo, mem_node n -> nsafe n mo -> exists eff mo' evs, nstep n mo eff mo' evs.
Proof.
  intros n mo Hn Hs. destruct n; try contradiction; cbn [nsafe] in Hs.
  - eapply (exists_of_facts (NBrk req) _ mo eq_refl); [intros; cbn [nstep node_input]; tauto| |].
    + intros H. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in H.
      rewrite check_syscall_brk in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (check_brk_no_unmodeled _ _ _ H).
    + intros eff mo' evs H. apply check_syscall_ok_iff in H.
      rewrite check_syscall_brk in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (proj1 (proj2 (check_brk_shape _ _ _ _ _ H))).
  - eapply (exists_of_facts (NMmap addr len prot flags) _ mo eq_refl); [intros; cbn [nstep node_input]; tauto| |].
    + intros H. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in H.
      rewrite check_syscall_mmap in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (mmap_safe_no_unmodeled _ _ _ _ _ _ _ _ (proj2 Hs) (proj1 Hs) H).
    + intros eff mo' evs H. apply check_syscall_ok_iff in H.
      rewrite check_syscall_mmap in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (proj1 (proj2 (check_mmap_shape _ _ _ _ _ _ _ _ _ _ (mmap_safe_noreserve _ _ _ _ _ _ _ (proj1 Hs)) H))).
  - eapply (exists_of_facts (NMunmap addr len) _ mo eq_refl); [intros; cbn [nstep node_input]; tauto| |].
    + intros H. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in H.
      rewrite check_syscall_munmap in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (munmap_safe_no_unmodeled _ _ _ _ Hs H).
    + intros eff mo' evs H. apply check_syscall_ok_iff in H.
      rewrite check_syscall_munmap in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (proj1 (proj2 (check_munmap_shape _ _ _ _ _ _ H))).
  - eapply (exists_of_facts (NMprotect addr len prot) _ mo eq_refl); [intros; cbn [nstep node_input]; tauto| |].
    + intros H. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in H.
      rewrite check_syscall_mprotect in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (mprotect_safe_no_unmodeled _ _ _ _ _ (proj1 Hs) (proj2 Hs) H).
    + intros eff mo' evs H. apply check_syscall_ok_iff in H.
      rewrite check_syscall_mprotect in H by reflexivity. cbn [in_arg in_args nth pure_input] in H.
      exact (proj1 (proj2 (check_mprotect_shape _ _ _ _ _ _ _ H))).
  (*         (7706 move): the madvise case is closed by [try contradiction] above (the moved Lib/Nodes' nsafe of a
     madvise node is False; the round trip issues none) *)
Qed.
End Node.

Lemma obs_eq_refl0 : forall mo, obs_eq mo mo.
Proof. intros mo. unfold obs_eq. repeat split. Qed.

Lemma obs_eq_trans0 : forall a b c, obs_eq a b -> obs_eq b c -> obs_eq a c.
Proof.
  intros a b c (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6). unfold obs_eq.
  repeat split; etransitivity; eassumption.
Qed.

(** ** 3. A memory-only tree under the granted relation: silent, no exit, a path or a stop *)

Section Tree3.
Context {CE__ : Ceiling}.

Lemma memtree_path : forall {R} (t : itree node R) mo tr r mo',
  memtree t -> tpath nstep_ok t mo tr r mo' -> tr = [] /\ obs_eq mo mo' /\ tpath nstep t mo tr r mo'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo tr r mo' Ht Hp; cbn [memtree tpath] in Ht, Hp |- *.
  - destruct Hp as (<- & -> & ->). split; [reflexivity|]. split; [apply obs_eq_refl0| auto].
  - destruct Ht as [Hn Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
    destruct (mem_nstep_ok_obs n mo rsp mo1 evs Hn Hst) as [-> O1].
    destruct (IH rsp mo1 tr' r mo' (Hk rsp) Hp) as (-> & O2 & Hp').
    split; [reflexivity|]. split; [exact (obs_eq_trans0 _ _ _ O1 O2)|].
    exists rsp, mo1, [], []. split; [exact (mem_nstep_of_ok n mo rsp mo1 [] Hn Hst)|]. split; [exact Hp'| reflexivity].
  - destruct Hp as [bs Hp]. destruct (IH bs mo tr r mo' (Ht bs) Hp) as (-> & O & Hp').
    split; [reflexivity|]. split; [exact O|]. exists bs. exact Hp'.
Qed.

Lemma memtree_noexit : forall {R} (t : itree node R) mo tr, memtree t -> ~ texit nstep_ok nexit t mo tr.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo tr Ht Hx; cbn [memtree texit] in Ht, Hx.
  - exact Hx.
  - destruct Ht as [Hn Hk]. destruct Hx as [(code & mo' & Hx & _)|(rsp & mo' & evs & tr' & _ & Hx & _)].
    + exact (mem_nexit n mo code mo' Hn Hx).
    + exact (IH rsp mo' tr' (Hk rsp) Hx).
  - destruct Hx as [bs Hx]. exact (IH bs mo tr (Ht bs) Hx).
Qed.

(** F1 (A4 r4): at a memory node where no node is unsafe, lps answers, so a node with no granted answer is a REFUSAL
    stop ([sdead]). [twf] (Spec/MSafe: every node on every path nsafe) is unit-d's safety of the plain allocator. *)
Lemma memtree_exists : forall {R} (t : itree node R) mo (P : R -> Model -> Prop), memtree t -> twf t mo P ->
  (exists r mo', tpath nstep_ok t mo [] r mo') \/ tstuck nstep_ok t mo [].
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo P Ht HS; cbn [memtree twf] in Ht, HS.
  - left. exists r0, mo. cbn [tpath]. auto.
  - destruct Ht as [Hn Hk]. destruct HS as [Hsafe HSk].
    destruct (classic (exists rsp mo1 evs, nstep_ok n mo rsp mo1 evs)) as [(rsp & mo1 & evs & Hst)|Hno].
    + destruct (mem_nstep_ok_obs n mo rsp mo1 evs Hn Hst) as [-> _].
      destruct (IH rsp mo1 P (Hk rsp) (HSk rsp mo1 [] (mem_nstep_of_ok n mo rsp mo1 [] Hn Hst)))
        as [(r & mo2 & Hp)|Hs].
      * left. exists r, mo2. cbn [tpath]. exists rsp, mo1, [], []. auto.
      * right. cbn [tstuck]. right. exists rsp, mo1, [], []. auto.
    + right. cbn [tstuck]. left. split; [reflexivity|]. split; [exact Hn|].
      split; [exact (mem_nstep_exists n mo Hn Hsafe)|].
      intros rsp mo1 evs Hst. apply Hno. exists rsp, mo1, evs. exact Hst.
  - destruct (IH [] mo P (Ht []) (HS [])) as [(r & mo2 & Hp)|Hs].
    + left. exists r, mo2. cbn [tpath]. exists []. exact Hp.
    + right. cbn [tstuck]. exists []. exact Hs.
Qed.

End Tree3.

(** ** 4. An observable node keeps the invariant *)

Ltac dif H := match type of H with context [if ?b then _ else _] => destruct b end.

Section ObsRt.
Context {CE__ : Ceiling}.

(**         (          ,                (c)): the 7706 driver main's open ([NOpenR], [orel0x] at the read word)
    keeps lps's invariant and the address space, for every resolved entry (as Lib/Nodes' [open_rel_minv] for NOpen;
    Lib/Nodes' [orel0_minv] asks a modeled entry, which no node condition gives on the plain side) *)
Lemma orel0x_kl : forall p mo rsp mo', minv mo -> m_halted mo = None -> orel0x p mo rsp mo' ->
  (m_halted mo' = None /\ minv mo') /\ m_vmmaps mo' = m_vmmaps mo.
Proof.
  intros p mo rsp mo' Hmi Hh H. destruct (orel0x_cases p) as [(Hne & Hl) | Hs].
  2: { destruct (orel0x_short _ _ _ _ Hs H) as [-> _]. auto. }
  apply (orel0x_plain _ _ _ _ Hne Hl) in H.
  destruct H as [(e & _ & _ & ->) | Hr]; [auto|].
  unfold oarm_rel in Hr. rewrite Z.eqb_refl in Hr.
  revert Hr. generalize (ores_of 0 mo p) as r. intros r Hr.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel] in Hr; try contradiction; try (destruct Hr as [_ ->]; auto; fail).
  all: unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (Hf & _ & ->)]; [auto|].
  all: split; [split; [exact Hh|]; cbv iota| reflexivity].
  all: first [ apply minv_open_insert; [exact Hmi|exact Hf|exact I]
             | apply (minv_open_insert (with_fd_unpinned (alloc_fd (m_fds mo)) mo)); [exact Hmi|exact Hf|reflexivity] ].
Qed.

(** an observable node keeps lps's invariant and the address space *)
Lemma obs_rt_kl : forall n mo eff mo' evs, obs_node n -> minv mo -> m_halted mo = None ->
  nstep_rt n mo eff mo' evs -> (m_halted mo' = None /\ minv mo') /\ m_vmmaps mo' = m_vmmaps mo.
Proof.
  intros n mo eff mo' evs Hn Hmi Hh H.
  assert (Hmp : nstep n mo eff mo' evs -> match n with NOpen _ | NOpenR _ => False | _ => True end ->
                m_halted mo' = None /\ minv mo').
  { intros Hs Hg. refine (minv_preserved_gen n mo eff mo' evs Hmi Hh _ _ Hs).
    - destruct n; try contradiction; exact I.
    - intros p ->. exact (False_ind _ Hg). }
  destruct n; try contradiction; cbn [nstep_rt] in H.
  - split; [exact (Hmp H I)|]. cbn [nstep] in H. destruct H as [-> _]. reflexivity.
  - (* NOpen,         (7706 move): the #2049 open relation [open_rel] *)
    dif H; [destruct H as (_ & -> & _); auto|].
    cbn [nstep] in H. destruct H as [_ H]. split; [exact (open_rel_minv mo path eff mo' Hmi Hh H)|].
    destruct H as [(e & _ & _ & ->) | Hr]; [reflexivity|]. unfold resolved_rel in Hr.
    destruct (open_res_of mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      try contradiction; try (destruct Hr as [_ ->]; reflexivity).
    all: unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (_ & _ & ->)]; reflexivity.
  - (* NRead,         (7706 move): the inode file node *)
    split; [exact (Hmp H I)|]. cbn [nstep] in H. destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|]; [|destruct H as [_ ->]; reflexivity].
    destruct ent; try contradiction; try (destruct H as [_ ->]; reflexivity).
    dif H; [destruct H as [_ ->]; reflexivity|]. cbv zeta in H. destruct H as [_ ->]. reflexivity.
  - split; [exact (Hmp H I)|]. cbn [nstep] in H. destruct H as (_ & _ & H).
    destruct (fd_lookup _ _); destruct H as [_ ->]; reflexivity.
  - split; [exact (Hmp H I)|]. cbn [nstep] in H. destruct H as (_ & _ & ->). reflexivity.
  - (* NFstat,         (               (c)): at most one stat pin, outside the address space *)
    split; [exact (Hmp H I)|]. cbn [nstep] in H. destruct H as (e & _ & H).
    destruct (check_fstat_shape _ _ _ _ _ _ _ H) as [-> | (id & sp & ->)]; reflexivity.
  - (* NGetcwd,          the model is unchanged *)
    split; [exact (Hmp H I)|]. cbn [nstep] in H. destruct H as (_ & -> & _). reflexivity.
  - (* NOpenR,          the 7706 driver main's open *)
    cbn [nstep] in H. destruct H as [_ H]. exact (orel0x_kl path mo eff mo' Hmi Hh H).
Qed.

(**         (          ,                (c)): an observable node leaves the whole address space ([m_vm]: the maps, the
    lazy and materialized pages, the kernel build) as it was, with no invariant.  The users that need only the
    address space (ZL2/RtMSpecALaws' [obs_vmmaps], ZL2/RtMSpecANRa's [obs_vm3]) read it here, so a change of a node's
    relation is ported once. *)
Lemma orel0x_vm_eq : forall p mo rsp mo', orel0x p mo rsp mo' -> m_vm mo' = m_vm mo.
Proof.
  intros p mo rsp mo' H. destruct (orel0x_cases p) as [(Hne & Hl) | Hs].
  2: { destruct (orel0x_short _ _ _ _ Hs H) as [-> _]. reflexivity. }
  apply (orel0x_plain _ _ _ _ Hne Hl) in H.
  destruct H as [(e & _ & _ & ->) | Hr]; [reflexivity|].
  unfold oarm_rel in Hr. rewrite Z.eqb_refl in Hr.
  revert Hr. generalize (ores_of 0 mo p) as r. intros r Hr.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel] in Hr; try contradiction; try (destruct Hr as [_ ->]; reflexivity).
  all: unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (_ & _ & ->)]; reflexivity.
Qed.

Lemma obs_vm_eq : forall n mo eff mo' evs, obs_node n -> nstep_rt n mo eff mo' evs -> m_vm mo' = m_vm mo.
Proof.
  intros n mo eff mo' evs Hn H. destruct n; try contradiction; cbn [nstep_rt] in H.
  - cbn [nstep] in H. destruct H as [-> _]. reflexivity.
  - dif H; [destruct H as (_ & -> & _); reflexivity|].
    cbn [nstep] in H. destruct H as [_ H].
    destruct H as [(e & _ & _ & ->) | Hr]; [reflexivity|]. unfold resolved_rel in Hr.
    destruct (open_res_of mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      try contradiction; try (destruct Hr as [_ ->]; reflexivity).
    all: unfold open_ok_rel in Hr; destruct Hr as [(e & _ & _ & ->) | (_ & _ & ->)]; reflexivity.
  - cbn [nstep] in H. destruct H as [_ H].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [ent|]; [|destruct H as [_ ->]; reflexivity].
    destruct ent; try contradiction; try (destruct H as [_ ->]; reflexivity).
    dif H; [destruct H as [_ ->]; reflexivity|]. cbv zeta in H. destruct H as [_ ->]. reflexivity.
  - cbn [nstep] in H. destruct H as (_ & _ & H). destruct (fd_lookup _ _); destruct H as [_ ->]; reflexivity.
  - cbn [nstep] in H. destruct H as (_ & _ & ->). reflexivity.
  - cbn [nstep] in H. destruct H as (e & _ & H).
    destruct (check_fstat_shape _ _ _ _ _ _ _ H) as [-> | (id & sp & ->)]; reflexivity.
  - cbn [nstep] in H. destruct H as (_ & -> & _). reflexivity.
  - cbn [nstep] in H. destruct H as [_ H]. exact (orel0x_vm_eq path mo eff mo' H).
Qed.

End ObsRt.
