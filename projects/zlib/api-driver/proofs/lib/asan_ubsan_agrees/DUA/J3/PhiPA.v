(* g-residue            (C2 / J3-A, DEV): J3's side-2 Phi. Side 2 starts at AsanTopDefs.demat mo, which keeps the ASan
   start-up's lazy (NORESERVE shadow) maps, and Lib/Nodes.minv asks m_vm_lazy = []; so side 2's invariant is minv after
   LibA/ModelX.strip (as NodesA.minvA's first conjunct is). PhiPA is Spec/PTotal.PhiP with that swap (owner YES:
                    item 1). MI2_pres is EquivD.MI1_pres's twin: an     node keeps it, so the     sims (open / close /
   read, EquivD.v:351-358) take [fun mo => minv (strip mo)] as side 2's invariant. NEW. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import StepB RSimProg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ModelX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require DecodeR2 NodesEvs.                      
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Iface Require NodesIO.                      
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require ReadWrite.   (*            u1: the read node's position test *)
Import ListNotations.

(** side 2's Phi: PTotal.PhiP with minv taken after strip *)
(*                       (         's madvise        for tree A1, inbox       ): at an NMadvise node the safety is the
   ASan runtime's madvise check NodesA.nsafeA0 (Iface/NodesMem.madvise_safe_bA); Lib/Nodes.nsafe is False there
   (           the round trip never issues madvise) and the ASan release path does. Every other node: Lib/Nodes.nsafe. *)
Definition PhiPA (n : node) (mo : Model) : Prop :=
  minv (strip mo) /\ m_halted mo = None
  (*                 item 2 (          ): at an NMmap node too the safety is the ASan runtime's check NodesA.nsafeA0
     (Iface/NodesMem.mmap_safeA_b, with the MAP_FIXED rw arms), as at NMadvise; Lib/Nodes.nsafe has no fixed arm *)
  /\ match n with NMadvise _ _ _ | NMmap _ _ _ _ => NodesA.nsafeA0 n mo | _ => nsafe n mo end
  /\ NF n mo.

(** an     node keeps side 2's invariant (EquivD.MI1_pres's twin) *)
Lemma MI2_pres : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> io_node n ->
  minv (strip mo) -> m_halted mo = None -> minv (strip mo') /\ m_halted mo' = None.
Proof.
  (*            u1 (lps         , #2049): Lib/Nodes.minv_preserved now asks nsafe; an io node keeps minv without it,
     by DecodeR2.minv_preserved_openr (NOpenR) and NodesEvs.minv_preserved_plain2 (the plain io nodes), as       's
     EquivD.MI1_pres. The open is NOpenR (RSimProg.io_node); NodesA na5 removed nstep_open_strip / nstep_read_strip,
     so the strip moves are done here (the open by Iface/NodesIO.orel0x_frame at the strip). *)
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
    [ (* NWrite *) solve [destruct Hst as (k & _ & _ & -> & _); auto]
    | (* NWritev *) solve [destruct Hst as [-> _]; auto]
    | (* NIoctl *) solve [destruct Hst as (_ & _ & ->); auto]
    | (* NSetTid *) solve [destruct Hst as (_ & t & _ & H); destruct (m_tid mo); destruct H as [_ ->]; [auto|];
                           rewrite strip_with_tid; split; [exact Hm| exact Hh]]
    | (* NExit: its nstep is False *) solve [cbn [nstep] in Hst; destruct Hst]
    | (* NOpenR *) solve [apply VIA; cbn [nstep] in Hst |- *; destruct Hst as [Hevs H]; split; [exact Hevs|];
                          apply (NodesIO.orel0x_frame strip (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                                   (fun _ _ => eq_refl) (fun _ _ => eq_refl));
                          exists mo'; split; [exact H| reflexivity]]
    | (* NClose *) solve [apply VIA; cbn [nstep] in Hst |- *; rewrite m_fds_strip; destruct Hst as (Hevs & Hfd & H);
                          split; [exact Hevs|]; split; [exact Hfd|];
                          destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); destruct H as [He ->]; split; try exact He;
                          first [apply strip_with_fds | reflexivity]]
    | (* NRead *) solve [apply VIA; cbn [nstep] in Hst |- *;
                         try change (m_fds (strip mo)) with (m_fds mo); try change (m_fs (strip mo)) with (m_fs mo);
                         destruct Hst as [Hevs H]; split; [exact Hevs|];
                         destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|]; [destruct e|]; try contradiction;
                         try (destruct H as [He ->]; split; [exact He| reflexivity]);
                         match goal with H : context [ReadWrite.rw_pos_einvalb ?o ?c] |- _ => destruct (ReadWrite.rw_pos_einvalb o c) end;
                         [ destruct H as [He ->]; split; [exact He| reflexivity]
                         | cbv zeta in H |- *; destruct H as [He ->]; split; [exact He| reflexivity] ]] ].
Qed.

(**            u1 (NEW): the strip keeps a VM-only step VM-only (it resets only the tid and the backing lists) *)
Lemma vm_only_strip : forall m m', vm_only m m' -> vm_only (strip m) (strip m').
Proof.
  intros m m' Hv. unfold vm_only in Hv |- *. unfold strip. cbn.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; first [ assumption | reflexivity | (intros; reflexivity) | idtac ].
Qed.

(** minv after strip reads only the fd table, the file system and the initial sp, so a VM-only step keeps it (for the
    pair proofs' memory nodes, where they used Lib/Nodes.minv_preserved: AFreeOwn.v:195, AMallocOwn.v:150) *)
Lemma minv_strip_vm_only : forall mo mo', minv (strip mo) -> vm_only mo mo' ->
  minv (strip mo') /\ m_halted mo' = m_halted mo.
Proof.
  (*            u1 (lps         ): minv and vm_only grew (no stack top in vm_only, many appended conjuncts), so the
     invariant moves through Lib/Nodes.minv_vm_only at the stripped models (vm_only_strip below) *)
  intros mo mo' Hm Hv. split.
  - exact (minv_vm_only _ _ (vm_only_strip _ _ Hv) Hm).
  - exact (proj1 (proj2 (proj2 Hv))).
Qed.
