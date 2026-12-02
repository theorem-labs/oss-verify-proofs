(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3. *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
From OSSVerify.Proofs.boost_beast.http_request.lib.Common Require KReplay.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.boost_beast.http_request.lib Require Ref0Gc. (* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.boost_beast.http_request.lib Require Import HeapCeil HeapSecret.
From OSSVerify.Proofs.boost_beast.http_request.lib.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.boost_beast.http_request.lib.Ub Require Import USegs. (* [comment removed for export] *)
From OSSVerify.Proofs.boost_beast.http_request.lib.Agent Require Export MallocTree.
From OSSVerify.Proofs.boost_beast.http_request.lib.Ub Require Export RMallocRep.
From OSSVerify.Proofs.boost_beast.http_request.lib.Spec Require Import STree Malloc MallocCtrl Monad Prog.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* [comment removed for export] *)


Section HCW.
  Context {HCEIL : HeapCeil} {HSEC : HeapSecret}.

Definition rimplT {R} (o : mem) (t : Malloc.M R) (s : PState)
           (Q : R -> PState -> machine_state -> Prop) (ms : machine_state) : Prop :=
  implM usegs (membed (mrun o t)) s (fun r s' ms' => Q (snd r) s' ms') ms.

Lemma rimplT_ret {R} o (r : R) s Q ms : evt usegs (Q r s) ms -> rimplT o (SRet r) s Q ms.
Proof. try hcb. try hsb. intros H. unfold rimplT. rewrite mrun_ret. cbn [membed]. apply implM_ret. exact H. Qed.

Lemma rimplT_peek {R} o p c h (k : Z -> Malloc.M R) s Q ms :
  rimplT o (k (pans_mem o p c h)) s Q ms -> rimplT o (SVis (EPeek p c h) k) s Q ms.
Proof. try hcb. try hsb. intros H. unfold rimplT. rewrite mrun_peek. exact H. Qed.

Lemma rimplT_undef {R} o w (k : Z -> Malloc.M R) s Q ms : rimplT o (SVis (EUndef w) k) s Q ms.
Proof. try hcb. try hsb.
  unfold rimplT. rewrite mrun_vis by exact I. cbn [membed ev_step].
  eapply (implM_bind usegs _ _ _ (fun _ _ _ => False)); [apply implM_unr|]. intros ? ? ? [].
Qed.

(* [comment removed for export] *)
Lemma rimplT_vis {R} o e (k : Z -> Malloc.M R) s Q1 Q ms :
  match e with EPeek _ _ _ => False | EUndef _ => False | _ => True end ->
  implM usegs (ev_step e) s Q1 ms ->
  (forall z s' ms', Q1 z s' ms' -> rimplT o (k z) s' Q ms') ->
  rimplT o (SVis e k) s Q ms.
Proof. try hcb. try hsb.
  intros He H K. unfold rimplT. rewrite mrun_vis by (destruct e; auto). cbn [membed].
  eapply implM_bind; [exact H|]. intros z s' ms' H1. apply (K z s' ms' H1).
Qed.

Lemma rimplT_mono {R} o (t : Malloc.M R) s Q Q' ms :
  rimplT o t s Q ms -> (forall r s' ms', Q r s' ms' -> Q' r s' ms') -> rimplT o t s Q' ms.
Proof. try hcb. try hsb. intros H HQ. unfold rimplT in *. eapply implM_mono; [exact H|]. intros [o' r] s' ms'; cbn; auto. Qed.

Lemma rimplT_evt {R} o (t : Malloc.M R) s Q P ms :
  evt usegs P ms -> (forall ms', P ms' -> rimplT o t s Q ms') -> rimplT o t s Q ms.
Proof. try hcb. try hsb. intros H K. unfold rimplT in *. eapply implM_evt; eauto. Qed.

(* [comment removed for export] *)
Lemma rimpl_vis_unfold {R} n (k : resp -> itree node R) Q ms :
  impl usegs (at_node usegs) (Vis n k) Q ms = evt usegs (fun ms1 => at_node usegs n ms1 /\ forall rsp, impl usegs (at_node usegs) (k rsp) Q (nret ms1 rsp)) ms.
Proof. try hcb. try hsb. reflexivity. Qed.

Lemma rimpl_bind_mono {A B C} (t : itree node A) (f1 : A -> itree node B) (f2 : A -> itree node C) Q1 Q2 ms :
  impl usegs (at_node usegs) (ITree.bind _ t f1) Q1 ms ->
  (forall r ms', impl usegs (at_node usegs) (f1 r) Q1 ms' -> impl usegs (at_node usegs) (f2 r) Q2 ms') ->
  impl usegs (at_node usegs) (ITree.bind _ t f2) Q2 ms.
Proof. try hcb. try hsb.
  revert ms. induction t as [r|n k IH]; intros ms H K; cbn [ITree.bind] in *.
  - apply K. exact H.
  - rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold. eapply evt_mono; [exact H|].
    intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; eauto.
Qed.

(* [comment removed for export] *)
Lemma rmembed_strel {R1 R2} (RR : R1 -> R2 -> Prop) (t1 : Malloc.M R1) (t2 : Malloc.M R2) :
  strel RR t1 t2 ->
  forall s (Q1 : R1 -> PState -> machine_state -> Prop) (Q2 : R2 -> PState -> machine_state -> Prop) ms,
  implM usegs (membed t1) s Q1 ms ->
  (forall r1 r2 s' ms', RR r1 r2 -> Q1 r1 s' ms' -> Q2 r2 s' ms') ->
  implM usegs (membed t2) s Q2 ms.
Proof. try hcb. try hsb.
  induction 1 as [r1 r2 Hr | e k1 k2 Hk IH]; intros s Q1 Q2 ms H HQ.
  - cbn [membed] in *. unfold implM, mret in *. cbn in *. eapply evt_mono; [exact H|]. intros ms' H1. eapply HQ; eauto.
  - cbn [membed] in *. unfold implM, mbind in *. unfold ebind in *.
    eapply rimpl_bind_mono; [exact H|]. intros [|[z s']] ms' H1; cbn in *.
    + exact H1.
    + eapply IH; [exact H1| exact HQ].
Qed.

Lemma rimplT_strel {R1 R2} (RR : mem * R1 -> R2 -> Prop) o (t1 : Malloc.M R1) (t2 : Malloc.M R2) s Q1 Q2 ms :
  strel RR (mrun o t1) t2 ->
  rimplT o t1 s Q1 ms ->
  (forall o1 r1 r2 s' ms', RR (o1, r1) r2 -> Q1 r1 s' ms' -> Q2 r2 s' ms') ->
  implM usegs (membed t2) s Q2 ms.
Proof. try hcb. try hsb.
  intros Hs H HQ. unfold rimplT in H. eapply (rmembed_strel _ _ _ Hs); [exact H|]. intros [o1 r1] r2 s' ms'; cbn; eauto.
Qed.

(* [comment removed for export] *)
Lemma rimplM_membed_steq {R} (t1 t2 : Malloc.M R) s Q ms :
  steq t1 t2 -> implM usegs (membed t1) s Q ms -> implM usegs (membed t2) s Q ms.
Proof. try hcb. try hsb.
  intros Hs H. apply strel_eq_steq in Hs. eapply (rmembed_strel eq t1 t2 Hs); [exact H|]. intros; subst; auto.
Qed.


Lemma rimplM_membed_sbind {R S} (T : Malloc.M R) (F : R -> Malloc.M S) s Q1 Q ms :
  implM usegs (membed T) s Q1 ms ->
  (forall x s' ms', Q1 x s' ms' -> implM usegs (membed (F x)) s' Q ms') ->
  implM usegs (membed (sbind T F)) s Q ms.
Proof. try hcb. try hsb.
  revert s ms. induction T as [x|e k IH]; intros s ms H K.
  - cbn [sbind membed] in *. unfold implM, mret in H. cbn in H. eapply implM_evt; [exact H|]. intros ms' H1. exact (K x s ms' H1).
  - cbn [sbind membed] in *. unfold implM, mbind, ebind in *.
    eapply rimpl_bind_mono; [exact H|]. intros [|[z s']] ms' H1; cbn in *.
    + exact H1.
    + eapply IH; [exact H1|exact K].
Qed.

(* [comment removed for export] *)
Lemma rimplT_bind {R S} o (t : Malloc.M R) (f : R -> Malloc.M S) s Q1 Q ms :
  rimplT o t s Q1 ms ->
  (forall r s' ms', Q1 r s' ms' -> rimplT o (f r) s' Q ms') ->
  rimplT o (sbind t f) s Q ms.
Proof. try hcb. try hsb.
  unfold rimplT, mrun, prun. revert s ms. induction t as [r|e k IH]; intros s ms H K.
  - cbn [sbind]. cbn [eruns membed] in H. unfold implM, mret in H. cbn in H.
    eapply implM_evt; [exact H|]. intros ms' H1. exact (K r s ms' H1).
  - cbn [sbind eruns]. cbn [eruns] in H. unfold pupd_mem in *. destruct (psel pans_mem o e) as [a|].
    + eapply IH; [exact H|exact K].
    + cbn [membed]. cbn [membed] in H. unfold implM, mbind, ebind in H |- *.
      eapply rimpl_bind_mono; [exact H|]. intros [|[z s']] ms' H1; cbn in *.
      * exact H1.
      * eapply IH; [exact H1|exact K].
Qed.

(* [comment removed for export] *)
Lemma rimplT_from_evt {R} o (t : Malloc.M R) s Q ms :
  evt usegs (fun ms' => rimplT o t s Q ms') ms -> rimplT o t s Q ms.
Proof. try hcb. try hsb. intros H. eapply rimplT_evt; [exact H|]. intros ms' H'; exact H'. Qed.

End HCW.

Ltac riprefixT := apply rimplT_from_evt.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section HCW2.
  Context {HCEIL : HeapCeil} {HSEC : HeapSecret}.

Lemma rimplM_msys_ret {A B} n (dec : resp -> option A) (f : A -> B) (P : A -> machine_state -> Prop)
      (s : PState) (Q : B -> PState -> machine_state -> Prop) ms :
  impl usegs (at_node usegs) (enode n dec) (epost P) ms ->
  (forall a ms', P a ms' -> evt usegs (Q (f a) s) ms') ->
  implM usegs (mbind (msys n dec) (fun a => mret (f a))) s Q ms.
Proof. try hcb. try hsb.
  intros H K. unfold implM, mbind, msys, mret, ebind, enode in *.
  cbn [ITree.bind]. rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. specialize (Hk rsp).
  destruct (dec rsp) as [a|]; cbn in *.
  - eapply evt_cut; [exact Hk|]. intros ms' HP. cbn in HP. apply K. exact HP.
  - exact Hk.
Qed.


Lemma rimplT_mmap_rw {R} o len (k : Z -> Malloc.M R) s (P : mmap_ans -> machine_state -> Prop) Q ms :
  impl usegs (at_node usegs) (enode (NMmap 0 len 3 34) (dec_mmap len [])) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (mmap_val a)) s Q ms') ->
  rimplT o (SVis (EMmap 0 len PROT_RW (MAP_PRIVATE + MAP_ANON)) k) s Q ms.
Proof. try hcb. try hsb.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = mmap_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step PROT_RW MAP_PRIVATE MAP_ANON Z.add negb Z.eqb Z.land MAP_FIXED_Z Pos.land].
    eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

Lemma rimplT_mmap_none {R} o len (k : Z -> Malloc.M R) s (P : mmap_ans -> machine_state -> Prop) Q ms :
  impl usegs (at_node usegs) (enode (NMmap 0 len 0 34) (dec_mmap_none len [])) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (mmap_val a)) s Q ms') ->
  rimplT o (SVis (EMmap 0 len PROT_NONE (MAP_PRIVATE + MAP_ANON)) k) s Q ms.
Proof. try hcb. try hsb.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = mmap_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step PROT_NONE MAP_PRIVATE MAP_ANON Z.add negb Z.eqb Z.land MAP_FIXED_Z Pos.land].
    eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

Lemma rimplT_mmap_fixed {R} o addr len (k : Z -> Malloc.M R) s (P : fixed_ans -> machine_state -> Prop) Q ms :
  impl usegs (at_node usegs) (enode (NMmap addr len 0 50) (dec_mmap_fixed addr len)) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (fixed_val addr a)) s Q ms') ->
  rimplT o (SVis (EMmap addr len PROT_NONE (MAP_PRIVATE + MAP_ANON + MAP_FIXED)) k) s Q ms.
Proof. try hcb. try hsb.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = fixed_val addr a /\ P a ms')); [exact I| |].
  - cbn [ev_step PROT_NONE MAP_PRIVATE MAP_ANON MAP_FIXED Z.add negb Z.eqb Z.land MAP_FIXED_Z Pos.land].
    eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

Lemma rimplT_munmap {R} o addr len (k : Z -> Malloc.M R) s (P : range_ans -> machine_state -> Prop) Q ms :
  impl usegs (at_node usegs) (enode (NMunmap addr len) (dec_munmap addr len)) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (range_val a)) s Q ms') ->
  rimplT o (SVis (EMunmap addr len) k) s Q ms.
Proof. try hcb. try hsb.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = range_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step]. eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

(* [comment removed for export] *)
Lemma rimplT_mprotect {R} o addr len prot (k : Z -> Malloc.M R) s (P : range_ans -> machine_state -> Prop) Q ms :
  impl usegs (at_node usegs) (enode (NMprotect addr len prot) (dec_mprotect_rw addr len)) (epost P) ms ->
  (forall a ms', P a ms' -> rimplT o (k (range_val a)) s Q ms') ->
  rimplT o (SVis (EMprotect addr len prot) k) s Q ms.
Proof. try hcb. try hsb.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = s /\ exists a, z = range_val a /\ P a ms')); [exact I| |].
  - cbn [ev_step]. eapply rimplM_msys_ret; [exact H|]. intros a ms' HP. apply evt_done. split; [reflexivity|]. exists a; auto.
  - intros z s' ms' (-> & a & -> & HP). exact (K a ms' HP).
Qed.

(* [comment removed for export] *)
Lemma rimplT_brk0 {R} o (k : Z -> Malloc.M R) s (P : Z -> machine_state -> Prop) Q ms :
  impl usegs (at_node usegs) (enode (NBrk 0) dec_brk0) (epost P) ms ->
  (forall r ms', P r ms' -> rimplT o (k r) (set_brk_ps r s) Q ms') ->
  rimplT o (SVis (EBrk 0) k) s Q ms.
Proof. try hcb. try hsb.
  intros H K. eapply (rimplT_vis o _ k s (fun z s' ms' => s' = set_brk_ps z s /\ P z ms')); [exact I| |].
  - cbn [ev_step Z.eqb]. unfold implM, mbind, msys, mupd, mret, ebind, enode in *.
    cbn [ITree.bind]. rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold.
    eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. specialize (Hk rsp).
    destruct (dec_brk0 rsp) as [a|]; cbn in *; [|exact Hk].
    eapply evt_mono; [exact Hk|]. intros ms' HP. cbn in HP |- *. auto.
  - intros z s' ms' (-> & HP). exact (K z ms' HP).
Qed.

(* [comment removed for export] *)
Lemma rimplT_brk {R} o req (k : Z -> Malloc.M R) s (P : brk_ans -> machine_state -> Prop) Q ms :
  req <> 0 ->
  impl usegs (at_node usegs) (enode (NBrk req) (dec_brk (ps_brk s) req)) (epost P) ms ->
  (forall a ms', P a ms' ->
     rimplT o (k (match a with BrkGrown => req | BrkSame => ps_brk s end))
             (match a with BrkGrown => set_brk_ps req s | BrkSame => s end) Q ms') ->
  rimplT o (SVis (EBrk req) k) s Q ms.
Proof. try hcb. try hsb.
  intros Hr H K.
  eapply (rimplT_vis o _ k s (fun z s' ms' => exists a, P a ms' /\
            z = match a with BrkGrown => req | BrkSame => ps_brk s end /\
            s' = match a with BrkGrown => set_brk_ps req s | BrkSame => s end)); [exact I| |].
  - cbn [ev_step]. replace (req =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hr).
    unfold implM, mbind, msys, mget, mupd, mret, ebind, enode in *.
    cbn [ITree.bind fst snd]. rewrite rimpl_vis_unfold in H. rewrite rimpl_vis_unfold.
    eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. specialize (Hk rsp).
    destruct (dec_brk (ps_brk s) req rsp) as [a|]; cbn in *; [|exact Hk].
    destruct a; cbn in *; (eapply evt_mono; [exact Hk|]); intros ms' HP; cbn in HP |- *; eexists; eauto.
  - intros z s' ms' (a & HP & -> & ->). exact (K a ms' HP).
Qed.


Lemma rimplT_reach {R} o (t : Malloc.M R) : forall s Q ms,
  rimplT o t s Q ms -> rimplT o t s (fun r s' ms' => Q r s' ms' /\ leaf_of o t r) ms.
Proof. try hcb. try hsb.
  induction t as [r|e k IH]; intros s Q ms H.
  - unfold rimplT, implM in *. rewrite mrun_ret in *. cbn [membed] in *. unfold mret in *. cbn in *.
    eapply evt_mono; [exact H|]. intros ms' HQ. split; [exact HQ| apply leaf_of_ret].
  - destruct e as [addr|addr len prot flags|addr len|addr len prot|p c h|w].
    5:{ apply rimplT_peek. eapply rimplT_mono; [apply IH; unfold rimplT in H |- *; rewrite mrun_peek in H; exact H|].
        cbn. intros r s' ms' [HQ HL]. split; [exact HQ|]. apply leaf_of_peek. exact HL. }
    5:{ apply rimplT_undef. }
    all: unfold rimplT in H |- *; rewrite mrun_vis in H |- * by exact I; cbn [membed] in H |- *;
         unfold implM, mbind, ebind in H |- *;
         eapply rimpl_bind_mono; [exact H|]; intros [|[z s']] ms' H1; cbn in H1 |- *; [exact H1|];
         pose proof (IH z s' Q ms') as IH1; unfold rimplT, implM in IH1;
         eapply impl_epost_mono; [apply IH1; exact H1|];
         intros [[o1 r] s2] ms2; cbn; intros [HQ HL]; split; [exact HQ| apply (leaf_of_vis o _ k z); [exact I| exact HL]].
Qed.

Lemma rraw_malloc_bridge : forall st s n (o : mem) Q1 Q ms,
  strip st = ps_m s ->
  rimplT o (malloc st n) s Q1 ms ->
  (forall st' (p : optr) s' ms' (r : option bptr),
     Q1 (st', p) s' ms' -> ptr_rel p r ->
     (forall b, r = Some b -> snd b = fresh_off (strip st') (fst b) n) ->
     Q r (set_m (strip st') s') ms') ->
  implM usegs (raw_malloc n) s Q ms.
Proof. try hcb. try hsb.
  intros st s n o Q1 Q ms Hst H HQ. unfold raw_malloc.
  eapply (implM_bind usegs _ _ _ (fun a s1 ms1 => a = s /\ s1 = s /\ ms1 = ms)).
  { apply implM_get. apply evt_done. repeat split; reflexivity. }
  intros s0 s1 ms1 (-> & -> & ->). cbv beta.
  eapply (implM_bind usegs _ _ _ (fun r s' ms' => exists st' p, Q1 (st', p) s' ms' /\ MREL (o, (st', p)) r)).
  { rewrite <- Hst. eapply (rimplT_strel MREL o (malloc st n) (cmalloc (strip st) n) s Q1).
    - unfold mrun. apply malloc_control. apply pans_mem_range.
    - exact H.
    - intros o1 [st' p] [cs c] s' ms' HR H1. exists st', p. split; [exact H1|].
      unfold MREL in *. cbn in *. exact HR. }
  intros [cs c] s' ms' (st' & p & H1 & HR). cbv beta iota.
  eapply (implM_bind usegs _ _ _ (fun _ s2 ms2 => s2 = set_m cs s' /\ ms2 = ms')).
  { apply implM_upd. apply evt_done. split; reflexivity. }
  intros [] s2 ms2 [-> ->]. apply implM_ret. apply evt_done.
  unfold MREL in HR. cbn in HR. destruct HR as [Hs Hp]. subst cs.
  eapply HQ; [exact H1| |].
  - destruct p as [pf|], c as [c|]; cbn in Hp |- *; try exact Hp.
  - intros b Hb. destruct c as [c|]; [|discriminate]. inversion Hb; subst. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)


(* Rule 26i/12k retable.  The old [rauxv_list] named TEN pairs starting at
   AT_PHDR with a literal [0;0] terminator, i.e. the pre-#38 auxv vector, and
   [rauxv_ok] bounded it with [av + 160].  Both compiled on the #38 image
   (Ref/RMallocTree.v is kernel-OK in a build-cluster round) because
   nothing reached had yet to INSTANTIATE the existential - 26i's class is
   unsatisfiable, not ill-typed.  The instantiation site is RefTop.v:230-248,
   which has never been reached.
   Ported from the in-tree plain-text donor
   projects/bzip2/bzip2_compress_target/proofs/lib/RS0/RMallocTree.v:319-341,
   which also supplies PLAIN proofs of the two lemmas this file had under
   [KReplay.run] - so no blob is decoded, re-encoded, or hand-patched, and the
   missing-producer blocker does not arise.  [cps_intros] and [tauto_fast] do
   not exist in this unit (0 files), so the donor's proofs use plain
   [intros]/[destruct] and [tauto] here.
   KEYS ONLY, VALUES UNCLAIMED except AT_RANDOM's at [av+392]: the table claims
   what the vector's shape fixes and nothing about the run's data.
   THE TERMINATOR IS PARAMETRIC, as a DISJUNCTION rather than an index
   expression: with rseq the pair sits at 416/432 and AT_NULL at 448, without it
   AT_NULL is at 416.  That covers both [la_rseq] branches without pinning the
   flag AND without making the table open - which an index like [26 + 2*r]
   would. *)
Definition auxv_keys (m : mem) (av rnd : Z) : Prop :=
  bytes_at usegs m av (le8 (wz 33)) /\ bytes_at usegs m (av + 16) (le8 (wz 40)) /\ bytes_at usegs m (av + 32) (le8 (wz 41))
  /\ bytes_at usegs m (av + 48) (le8 (wz 42)) /\ bytes_at usegs m (av + 64) (le8 (wz 43)) /\ bytes_at usegs m (av + 80) (le8 (wz 44))
  /\ bytes_at usegs m (av + 96) (le8 (wz 45)) /\ bytes_at usegs m (av + 112) (le8 (wz 46)) /\ bytes_at usegs m (av + 128) (le8 (wz 47))
  /\ bytes_at usegs m (av + 144) (le8 (wz 51)) /\ bytes_at usegs m (av + 160) (le8 (wz 16)) /\ bytes_at usegs m (av + 176) (le8 (wz 6))
  /\ bytes_at usegs m (av + 192) (le8 (wz 17)) /\ bytes_at usegs m (av + 208) (le8 (wz 3)) /\ bytes_at usegs m (av + 224) (le8 (wz 4))
  /\ bytes_at usegs m (av + 240) (le8 (wz 5)) /\ bytes_at usegs m (av + 256) (le8 (wz 7)) /\ bytes_at usegs m (av + 272) (le8 (wz 8))
  /\ bytes_at usegs m (av + 288) (le8 (wz 9)) /\ bytes_at usegs m (av + 304) (le8 (wz 11)) /\ bytes_at usegs m (av + 320) (le8 (wz 12))
  /\ bytes_at usegs m (av + 336) (le8 (wz 13)) /\ bytes_at usegs m (av + 352) (le8 (wz 14)) /\ bytes_at usegs m (av + 368) (le8 (wz 23))
  /\ bytes_at usegs m (av + 384) (le8 (wz 25)) /\ bytes_at usegs m (av + 392) (le8 (wz rnd))
  /\ bytes_at usegs m (av + 400) (le8 (wz 31))
  /\ ((bytes_at usegs m (av + 416) (le8 (wz 27)) /\ bytes_at usegs m (av + 432) (le8 (wz 28))
       /\ bytes_at usegs m (av + 448) (le8 (wz 0)))
      \/ bytes_at usegs m (av + 416) (le8 (wz 0))).

Lemma auxv_keys_map : forall m m' av rnd,
  (forall A w, av <= A -> A + 8 <= av + 464 -> bytes_at usegs m A (le8 w) -> bytes_at usegs m' A (le8 w)) ->
  auxv_keys m av rnd -> auxv_keys m' av rnd.
Proof.
  intros m m' av rnd HT H. unfold auxv_keys in *.
  repeat match goal with H : bytes_at _ _ _ _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    try (eapply HT; [| |eassumption]; lia).
  match goal with H : _ \/ _ |- _ => destruct H as [(T1 & T2 & T3) | T1] end;
    [left; repeat split | right]; (eapply HT; [| |eassumption]; lia).
Qed.

Definition rauxv_ok (m : mem) (B : Z) : Prop :=
  exists av x3 x4 x5 x6 x11 x12 x23 rnd : Z,
    rw_cells usegs m RAUXV_CELL [C8 (wz av)]
    /\ auxv_keys m av rnd
    /\ bytes_at usegs m (rnd + 8) (le8 (wz hsecret))
    /\ hceil <= B /\ B <= av /\ av + 464 <= 2^64 /\ B <= rnd + 8 /\ rnd + 16 <= 2^64
    /\ 0 <= x3 < 2^64 /\ 0 <= x4 < 2^64 /\ 0 <= x5 < 2^64 /\ 0 <= x6 < 2^64
    /\ 0 <= x11 < 2^64 /\ 0 <= x12 < 2^64 /\ 0 <= x23 < 2^64 /\ 0 <= rnd < 2^64.
Scheme kc__1 := Elimination for Corelib.Init.Logic.ex Sort Prop.

Lemma rauxv_ok_weaken : forall m B B', rauxv_ok m B -> hceil <= B' <= B -> rauxv_ok m B'.
Proof.
  intros m B B' H HB.
  destruct H as (av & x3 & x4 & x5 & x6 & x11 & x12 & x23 & rnd & H).
  exists av, x3, x4, x5, x6, x11, x12, x23, rnd.
  repeat (split; [tauto|]). lia.
Qed.
Scheme kc__2 := Elimination for Corelib.Init.Logic.and Sort Prop.

Lemma rauxv_ok_frame : forall m m' B W,
  rauxv_ok m B -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= RAUXV_CELL \/ RAUXV_CELL + 8 <= fst iv)) W ->
  rauxv_ok m' B.
Proof.
  intros m m' B W H MU WM FW.
  destruct H as (av & x3 & x4 & x5 & x6 & x11 & x12 & x23 & rnd & C & A1 & A2 & H).
  exists av, x3, x4, x5, x6, x11, x12, x23, rnd. split; [|split; [|split; [|exact H]]].
  - eapply rw_cells_transport; eauto. eapply Forall_disjoint_from; [exact FW|]. cbn. intros lo hi [_ ?]. lia.
  - eapply auxv_keys_map; [|exact A1]. intros A w HA HB Hb.
    pose proof (length_le8 w) as LL.
    eapply bytes_at_transport; eauto. eapply Forall_disjoint_from; [exact FW|]. cbn -[le8]. intros lo hi [? _]. rewrite LL. lia.
  - eapply bytes_at_transport; eauto. eapply Forall_disjoint_from; [exact FW|]. cbn -[le8]. rewrite length_le8. intros lo hi [? _]. lia.
Qed.

(* [comment removed for export] *)
Lemma rraw_free_bridge : forall st s (p : bptr) (pf : aptr) (o : mem) Q1 Q ms,
  strip st = ps_m s ->
  hdr_ok pans_mem pupd_mem st pf (fst p) ->
  rimplT o (free st (Some pf)) s Q1 ms ->
  (forall st' s' ms', Q1 st' s' ms' -> Q tt (set_m (strip st') s') ms') ->
  implM usegs (raw_free p) s Q ms.
Proof. try hcb. try hsb.
  intros st s p pf o Q1 Q ms Hst Hh H HQ. unfold raw_free.
  eapply (implM_bind usegs _ _ _ (fun a s1 ms1 => a = s /\ s1 = s /\ ms1 = ms)).
  { apply implM_get. apply evt_done. repeat split; reflexivity. }
  intros s0 s1 ms1 (-> & -> & ->). cbv beta.
  eapply (implM_bind usegs _ _ _ (fun cs s' ms' => exists st', Q1 st' s' ms' /\ strip st' = cs)).
  { rewrite <- Hst. eapply (rimplT_strel FREL o (free st (Some pf)) (cfree (strip st) (Some (fst p))) s Q1).
    - unfold mrun. apply free_control. exact Hh.
    - exact H.
    - intros o1 st' cs s' ms' HR H1. exists st'. split; [exact H1|]. unfold FREL in HR. exact HR. }
  intros cs s' ms' (st' & H1 & <-). cbv beta.
  apply implM_upd. apply evt_done. eapply HQ. exact H1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition rpres_except (C : Z -> Prop) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> ~ C a ->
    m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None).

Lemma rpres_except_refl C m : rpres_except C m m.
Proof. try hcb. try hsb. intros a _ _; auto. Qed.
Lemma rpres_except_trans C m1 m2 m3 : rpres_except C m1 m2 -> rpres_except C m2 m3 -> rpres_except C m1 m3.
Proof. try hcb. try hsb. intros H1 H2 a Ha Hc. destruct (H1 a Ha Hc) as [E1 W1]. destruct (H2 a Ha Hc) as [E2 W2]. split; [congruence|auto]. Qed.
Lemma rpres_except_mono (C C' : Z -> Prop) m m' : rpres_except C m m' -> (forall a, C a -> C' a) -> rpres_except C' m m'.
Proof. try hcb. try hsb. intros H HC a Ha Hc. apply H; [exact Ha|]. intros Hc'. apply Hc, HC, Hc'. Qed.

(* [comment removed for export] *)
Lemma rpres_except_of_munch C W m m' :
  munch W m m' -> wmono usegs m m' -> (forall a, 0 <= a < 2^64 -> ~ C a -> outside W a) -> rpres_except C m m'.
Proof. try hcb. try hsb.
  intros MU WM HW a Ha Hc. split.
  - apply MU. rewrite wa_unsigned by lia. apply HW; assumption.
  - apply WM.
Qed.

Lemma rpres_except_bytes_at C m m' A bs :
  rpres_except C m m' -> bytes_at usegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> ~ C a) ->
  bytes_at usegs m' A bs.
Proof. try hcb. try hsb.
  intros HP (H0 & H1 & HB) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  destruct (HP (A + Z.of_nat i) ltac:(lia) ltac:(apply HR; lia)) as [E _]. rewrite E. reflexivity.
Qed.

Lemma rpres_except_wr_at C m m' A n :
  rpres_except C m m' -> wr_at usegs m A n -> (forall a, A <= a < A + n -> ~ C a) -> wr_at usegs m' A n.
Proof. try hcb. try hsb.
  intros HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP (A + i) ltac:(lia) ltac:(apply HR; lia)) as [_ W]. apply W, HW, Hi.
Qed.

Lemma rpres_except_rw_cells C m m' A cs :
  rpres_except C m m' -> rw_cells usegs m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ C a) ->
  rw_cells usegs m' A cs.
Proof. try hcb. try hsb.
  intros HP [[Hwf HB] HW] HR. split; [split; [exact Hwf|]|].
  - eapply rpres_except_bytes_at; eauto. rewrite cells_bytes_length by assumption. exact HR.
  - eapply rpres_except_wr_at; eauto.
Qed.

Lemma rpres_except_stk C m m' lo hi :
  rpres_except C m m' -> stk usegs m lo hi -> (forall a, lo <= a < hi -> ~ C a) -> stk usegs m' lo hi.
Proof. try hcb. try hsb.
  intros HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP i ltac:(lia) ltac:(apply HR; lia)) as [E W]. destruct (HW i Hi) as [W0 [b Hb]].
  split; [apply W, W0|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

(* [comment removed for export] *)
Definition ralloc_fp (K : rkind -> Prop) (st1 : mstate) (lo sp : Z) (a : Z) : Prop :=
  lo <= a < sp
  \/ errno_addr (Z_to_bv 64 0x96970) <= a < errno_addr (Z_to_bv 64 0x96970) + 4
  \/ RCTX <= a < RCTX + 928
  \/ exists rid r, (s_regions st1) !! rid = Some r /\ K (r_kind r) /\ lr_lo r <= a < r_base r + round_up_pg (r_len r).
  (* [comment removed for export] *)

Definition RAM_STACK : Z := 160.   (* [comment removed for export] *)

(* [comment removed for export] *)
Lemma rfresh_image st a : fresh_addr st a -> s_reserved st = ref_reserved -> a < 0x10000 \/ 0xb8000 <= a.
Proof. try hcb. try hsb.
  intros [_ FR] RS. unfold live_ranges in FR. rewrite RS in FR.
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; right; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; right; right; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; right; right; right; left; reflexivity)).
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; right; right; right; right; left; reflexivity)). lia.
Qed.

(* [comment removed for export] *)
Lemma rfresh_below st a : fresh_addr st a -> s_reserved st = ref_reserved -> a < hceil.
Proof. try hcb. try hsb.
  intros [C FR] RS. unfold live_ranges in FR. rewrite RS in FR.
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; left; reflexivity)) as X.
  cbv delta [Decode.CEIL_BAND Malloc.alloc_ceiling Decode.alloc_ceiling] in X, C. hcb. lia.
Qed.

(* [comment removed for export] *)
Lemma rlive_below st b n : s_reserved st = ref_reserved -> ranges_free (live_ranges st) b n = true ->
  0 <= n -> b + n <= Malloc.alloc_ceiling -> b + n <= hceil.
Proof. try hcb. try hsb.
  intros RS FR Hn Hc. unfold live_ranges in FR. rewrite RS in FR.
  pose proof (ranges_free_In _ _ _ _ _ FR ltac:(apply in_or_app; left; left; reflexivity)) as X.
  cbv delta [Malloc.alloc_ceiling CEIL_BAND] in X, Hc. hcb. lia.
Qed.

Definition ram_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : mstate) (s : PState) (lo : Z) (m : mem)
    (st1 : mstate) (mo : optr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (pw st1 mo) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 errv']
    /\ rauxv_ok m' (bv_unsigned sp)
    /\ rpres_except (fun a => ralloc_fp (fun k => k <> RKGroup) st1 lo (bv_unsigned sp) a \/ fresh_addr st a) m m'
    /\ rmrep st1 m' /\ ticks_ok st1
    /\ ps_m s' = ps_m s /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ am_rel st st1 mo.

(* [comment removed for export] *)
Definition ralloc_meta_stmt (am_pre : mstate -> Prop) : Prop :=
  forall (R : Type) (k : mstate -> optr -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : mstate) (lo : Z) (errv : word),
  am_pre st -> rmrep st m -> ticks_ok st -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk usegs m lo (bv_unsigned sp) -> hceil <= lo -> lo <= bv_unsigned sp - RAM_STACK ->
  rw_cells usegs m (errno_addr tp) [C4 errv] -> mem_inv usegs m ->
  tp = Z_to_bv 64 0x96970 ->
  (forall st1 mo s' ms',
     ram_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m st1 mo s' ms' ->
     brk_link_ps st1 s' ->
     rimplT o (k st1 mo) s' Q ms') ->
  rimplT o (alloc_meta st k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ralloc_meta_entry) fc None m (seg_rom usegs)).

End HCW2.

