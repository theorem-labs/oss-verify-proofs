(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ReadFrame to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/PTotal.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes NodesEvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Sim MPaths STree Malloc Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PTotal.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ExitIn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma no_texit_exit_in : forall {R} S (t : itree node R) mo,
  (forall tr, ~ texit nstep nexit t mo tr) -> tsafe nstep (exit_in S) t mo.
Proof.
  intros R S t. induction t as [r|n k IH]; intros mo H; cbn; [exact I|]. split.
  - destruct n; try exact I. exfalso.
    apply (H [ExitEv (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255))
                     (Fs.fs_observe (m_fs (with_halted (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) mo)))]).
    cbn [texit]. left. eexists _, _. split; [cbn [nexit]; split; reflexivity| reflexivity].
  - intros rsp mo' evs Hst. apply IH. intros tr Hx. apply (H (evs ++ tr)). cbn [texit]. right.
    exists rsp, mo', evs, tr. auto.
Qed.

Section Frame.
Context {rc : runConstT}.

 
Lemma tpath_sys_then' {A B} (n : node) (dec : resp -> option A) (k : A -> Monad.M PState B) (s : PState) mo tr x mo' :
  tpath nstep (mbind (msys n dec) k s) mo tr x mo' ->
  exists rsp mo1 evs, nstep n mo rsp mo1 evs /\
    ((x = Unr /\ tr = evs /\ mo' = mo1 /\ dec rsp = None)
     \/ (exists a tr2, dec rsp = Some a /\ tpath nstep (k a s) mo1 tr2 x mo' /\ tr = evs ++ tr2)).
Proof.
  intros Hp. apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & a & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
  - apply tpath_msys_any in Hp as (rsp & Hst & E). exists rsp, mo', tr. split; [exact Hst|]. left.
    destruct (dec rsp); [discriminate|]. auto.
  - apply tpath_msys_ok in Hp1 as (rsp & Hst & Hd & ->). exists rsp, mo1, tr1. split; [exact Hst|]. right.
    exists a, tr2. auto.
Qed.

 
Lemma tsafe_sys_head : forall {A B} n (dec : resp -> option A) (k : A -> Monad.M PState B) s mo,
  tsafe nstep nsafe (mbind (msys n dec) k s) mo -> nsafe n mo.
Proof. intros A B n dec k s mo H. unfold mbind, msys, enode in H. cbn in H. exact (proj1 H). Qed.

Ltac pure_tail' H :=
  repeat first
    [ apply tpath_mret in H as (? & ? & ?)
    | apply tpath_mupd in H as (? & ? & ?)
    | apply tpath_munr in H as (? & ? & ?)
    | apply tpath_mbind_any in H as [[H ?]|(? & ? & ? & ? & ? & ? & H & ?)]
    | match type of H with tpath _ (match ?a with _ => _ end _) _ _ _ _ => destruct a end ];
  subst.

Lemma ev_step_frame : forall atop e s mo tr x mo',
  tsafe nstep nsafe (ev_step atop e s) mo -> tpath nstep (ev_step atop e s) mo tr x mo' -> vm_only mo mo'.
Proof.
  intros atop e s mo tr x mo' HS Hp.
  destruct e as [req|addr len prot flags|addr len|addr len prot|p ca hint|why]; cbn [ev_step] in HS, Hp.
  - destruct (req =? 0).
    + pose proof (tsafe_sys_head _ _ _ _ _ HS) as HN.
      apply tpath_sys_then' in Hp as (rsp & mo1 & evs & Hst & HC).
      pose proof (nstep_mm_vm_only (NBrk 0) _ _ _ _ I Hst) as (HV & _ & _).
      destruct HC as [(-> & -> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [exact HV|]. pure_tail' Hp; exact HV.
    + unfold mbind at 1 in HS. unfold mbind at 1 in Hp. unfold mget in HS, Hp. cbn [ebind ITree.bind fst snd] in HS, Hp.
      apply tpath_sys_then' in Hp as (rsp & mo1 & evs & Hst & HC).
      pose proof (nstep_mm_vm_only (NBrk req) _ _ _ _ I Hst) as (HV & _ & _).
      destruct HC as [(-> & -> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [exact HV|]. pure_tail' Hp; exact HV.
  - assert (HNR : mmap_noreserve_b (Z_to_bv 64 flags) = false).
    { destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)];
        (pose proof (tsafe_sys_head _ _ _ _ _ HS) as HN; cbn [nsafe] in HN; destruct HN as [HM _];
         unfold mmap_safe_b in HM; apply andb_prop in HM as [HM _]; apply negb_true_iff in HM; exact HM). }
    destruct (negb (Z.land flags MAP_FIXED_Z =? 0)); [|destruct (prot =? 0)];
      (apply tpath_sys_then' in Hp as (rsp & mo1 & evs & Hst & HC);
       pose proof (nstep_mm_vm_only (NMmap addr len prot flags) _ _ _ _ HNR Hst) as (HV & _ & _);
       destruct HC as [(-> & -> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [exact HV|]; pure_tail' Hp; exact HV).
  - apply tpath_sys_then' in Hp as (rsp & mo1 & evs & Hst & HC).
    pose proof (nstep_mm_vm_only (NMunmap addr len) _ _ _ _ I Hst) as (HV & _ & _).
    destruct HC as [(-> & -> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [exact HV|]. pure_tail' Hp; exact HV.
  - apply tpath_sys_then' in Hp as (rsp & mo1 & evs & Hst & HC).
    pose proof (nstep_mm_vm_only (NMprotect addr len prot) _ _ _ _ I Hst) as (HV & _ & _).
    destruct HC as [(-> & -> & -> & _)|(a & tr2 & Hd & Hp & ->)]; [exact HV|]. pure_tail' Hp; exact HV.
  - cbn in Hp. destruct Hp as (_ & -> & _). apply vm_only_refl.
  - cbn in Hp. destruct Hp as (_ & -> & _). apply vm_only_refl.
Qed.

Lemma membed_frame {R} atop (t : stree ev Z R) : forall s mo tr x mo',
  tsafe nstep nsafe (membed atop t s) mo -> tpath nstep (membed atop t s) mo tr x mo' -> vm_only mo mo'.
Proof.
  induction t as [r|e k IH]; intros s mo tr x mo' HS Hp; cbn [membed] in HS, Hp.
  - apply tpath_mret in Hp as (_ & -> & _). apply vm_only_refl.
  - unfold mbind in HS. apply tsafe_ebind in HS as [HS1 HS2].
    apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & z & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + exact (ev_step_frame _ _ _ _ _ _ _ HS1 Hp).
    + eapply vm_only_trans; [exact (ev_step_frame _ _ _ _ _ _ _ HS1 Hp1)|].
      exact (IH z s1 mo1 tr2 x mo' (HS2 _ _ _ Hp1) Hp2).
Qed.

Lemma raw_malloc_frame : forall n s mo tr x mo',
  tsafe nstep nsafe (raw_malloc n s) mo -> tpath nstep (raw_malloc n s) mo tr x mo' -> vm_only mo mo'.
Proof.
  intros n s mo tr x mo' HS Hp. unfold raw_malloc in HS, Hp.
  unfold mbind at 1 in HS. unfold mbind at 1 in Hp. unfold mget in HS, Hp. cbn [ebind ITree.bind fst snd] in HS, Hp.
  unfold mbind in HS. apply tsafe_ebind in HS as [HS1 _].
  apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & [st' p] & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
  - exact (membed_frame _ _ _ _ _ _ _ HS1 Hp).
  - pose proof (membed_frame _ _ _ _ _ _ _ HS1 Hp1) as HV. pure_tail' Hp2; exact HV.
Qed.

Lemma raw_free_frame : forall p s mo tr x mo',
  tsafe nstep nsafe (raw_free p s) mo -> tpath nstep (raw_free p s) mo tr x mo' -> vm_only mo mo'.
Proof.
  intros p s mo tr x mo' HS Hp. unfold raw_free in HS, Hp.
  unfold mbind at 1 in HS. unfold mbind at 1 in Hp. unfold mget in HS, Hp. cbn [ebind ITree.bind fst snd] in HS, Hp.
  unfold mbind in HS. apply tsafe_ebind in HS as [HS1 _].
  apply tpath_mbind_any in Hp as [[Hp ->]|(tr1 & st' & s1 & mo1 & tr2 & Hp1 & Hp2 & ->)].
  - exact (membed_frame _ _ _ _ _ _ _ HS1 Hp).
  - pose proof (membed_frame _ _ _ _ _ _ _ HS1 Hp1) as HV. pure_tail' Hp2; exact HV.
Qed.
End Frame.
