(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import StepB RSimProg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ModelX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require DecodeR2 NodesEvs.                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Iface Require NodesIO.                      
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require ReadWrite.    
Import ListNotations.

 


Definition PhiPA (n : node) (mo : Model) : Prop :=
  minv (strip mo) /\ m_halted mo = None
  

  /\ match n with NMadvise _ _ _ | NMmap _ _ _ _ => NodesA.nsafeA0 n mo | _ => nsafe n mo end
  /\ NF n mo.

 
Lemma MI2_pres : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> io_node n ->
  minv (strip mo) -> m_halted mo = None -> minv (strip mo') /\ m_halted mo' = None.
Proof.
  

  intros n mo rsp mo' evs Hst Hio Hm Hh.
  assert (Hh0 : m_halted (strip mo) = None) by (rewrite m_halted_strip; exact Hh).
  assert (VIA : nstep n (strip mo) rsp (strip mo') evs -> minv (strip mo') /\ m_halted mo' = None).
  { intros Hs.
    assert (G : m_halted (strip mo') = None /\ minv (strip mo')).
    { destruct n; cbn [io_node] in Hio; try contradiction.
      all: first [ exact (DecodeR2.minv_preserved_openr _ _ _ _ _ Hm Hh0 Hs)
                 | exact (NodesEvs.minv_preserved_plain2 _ _ _ _ _ Hm Hh0 Hs I) ]. }
    destruct G as [Hh' Hm']. rewrite m_halted_strip in Hh'. auto. }
  destruct n; cbn [io_node] in Hio; try contradiction.
  all: first
    [   solve [destruct Hst as (k & _ & _ & -> & _); auto]
    |   solve [destruct Hst as [-> _]; auto]
    |   solve [destruct Hst as (_ & _ & ->); auto]
    |   solve [destruct Hst as (_ & t & _ & H); destruct (m_tid mo); destruct H as [_ ->]; [auto|];
                           rewrite strip_with_tid; split; [exact Hm| exact Hh]]
    |   solve [cbn [nstep] in Hst; destruct Hst]
    |   solve [apply VIA; cbn [nstep] in Hst |- *; destruct Hst as [Hevs H]; split; [exact Hevs|];
                          apply (NodesIO.orel0x_frame strip (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                                   (fun _ _ => eq_refl) (fun _ _ => eq_refl));
                          exists mo'; split; [exact H| reflexivity]]
    |   solve [apply VIA; cbn [nstep] in Hst |- *; rewrite m_fds_strip; destruct Hst as (Hevs & Hfd & H);
                          split; [exact Hevs|]; split; [exact Hfd|];
                          destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); destruct H as [He ->]; split; try exact He;
                          first [apply strip_with_fds | reflexivity]]
    |   solve [apply VIA; cbn [nstep] in Hst |- *;
                         try change (m_fds (strip mo)) with (m_fds mo); try change (m_fs (strip mo)) with (m_fs mo);
                         destruct Hst as [Hevs H]; split; [exact Hevs|];
                         destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|]; [destruct e|]; try contradiction;
                         try (destruct H as [He ->]; split; [exact He| reflexivity]);
                         match goal with H : context [ReadWrite.rw_pos_einvalb ?o ?c] |- _ => destruct (ReadWrite.rw_pos_einvalb o c) end;
                         [ destruct H as [He ->]; split; [exact He| reflexivity]
                         | cbv zeta in H |- *; destruct H as [He ->]; split; [exact He| reflexivity] ]] ].
Qed.

 
Lemma vm_only_strip : forall m m', vm_only m m' -> vm_only (strip m) (strip m').
Proof.
  intros m m' Hv. unfold vm_only in Hv |- *. unfold strip. cbn.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; first [ assumption | reflexivity | (intros; reflexivity) | idtac ].
Qed.



Lemma minv_strip_vm_only : forall mo mo', minv (strip mo) -> vm_only mo mo' ->
  minv (strip mo') /\ m_halted mo' = m_halted mo.
Proof.
  

  intros mo mo' Hm Hv. split.
  - exact (minv_vm_only _ _ (vm_only_strip _ _ Hv) Hm).
  - exact (proj1 (proj2 (proj2 Hv))).
Qed.
