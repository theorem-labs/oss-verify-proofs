(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The move of the placement rule's answer from the grant-time machine ledger to the model ledger needs no
   position clause when the machine ledger has no zero-size entry: lps's ledger well-formedness gives that
   (Checks.VmMapsDisjoint.syscall_spec_preserves_vm_wf, init_model_vm_wf).  Model facts only. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement VmMapsDisjoint.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5D.PlaceCongr.
Import ListNotations.
Open Scope Z_scope.

(** a nonzero ledger has no zero-size entry *)
Lemma nz_no_zero : forall l, entries_nonzero l -> forall e, In e l -> bv_unsigned (snd e) = 0 -> False.
Proof.
  intros l H [a n] Hin Hz. pose proof (H a n Hin) as Hp. cbn [snd] in Hz. lia.
Qed.

(** lps's own well-formedness of the ledger (sizes_nonzero /\ page_owner_unique) gives entries_nonzero *)
Lemma vm_wf_entries_nonzero : forall h, vm_wf h -> entries_nonzero (vm_maps h).
Proof.
  intros h [Hnz _] a n Hin. unfold sizes_nonzero in Hnz. rewrite Forall_forall in Hnz.
  pose proof (Hnz (a, n) Hin) as Hn. cbn [snd] in Hn. pose proof (bv_unsigned_in_range 64 n) as R. lia.
Qed.

(** STEP 4's model fact with clause (iii) replaced by "the machine ledger is nonzero" *)
Lemma place_mo_to_mm_nz : forall (hm ho : VmMaps) (thp : bool) (hint : word) (nZ : Z) (r : word),
  vm_reserved hm = vm_reserved ho ->
  vm_mmap_base hm = vm_mmap_base ho ->
  vm_init_sp hm = vm_init_sp ho ->
  incl (vm_maps hm) (vm_maps ho) ->
  entries_nonzero (vm_maps hm) ->
  (forall e, In e (vm_maps ho) -> 0 < bv_unsigned (snd e) -> In e (vm_maps hm)) ->
  entries_nonzero (vm_maps ho) ->
  0 < nZ -> nZ mod page_size = 0 ->
  linux_place_is ho thp hint nZ r = linux_place_is hm thp hint nZ r.
Proof.
  intros hm ho thp hint nZ r ER EB ES INC NZ SUP NZo Hn Ha.
  apply place_mo_to_mm; try assumption.
  intros e He Hz. exfalso. exact (nz_no_zero _ NZo e He Hz).
Qed.
