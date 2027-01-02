(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 4 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FO/P04/Mmap.v, SHA-256
   ca054cdfcbab56cc95f0a8ad1bec0a324acb3fc0087465f42797bda4ce416c0a and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FO/P04/Mprotect.v, SHA-256
   cb8b37c5a77729ae8cf7540169faecbe687470df37f511c9f7cc01be5c447522; 2 files joined in one, each a module with its old
   name; the target's name and the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FO/P04/MmapAndMprotect.v, SHA-256
   f6b10321ce7f079997df5e38e5a6358765b0019f7f4ee7e962695e42259608cc; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them MmapAndMprotect.<module>: Mmap, Mprotect. *)
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool micromega.Lia.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.State LinuxProcessSem.Sys.Mm.Mmap
  LinuxProcessSem.Sys.Mm.Mprotect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module Mmap.
(** * Mmap — a decision for "is there a free gap?", and when an mmap arm has to refuse

    A first-fit search over finitely many candidate bases ([vm_find_base]), its decision
    ([vm_gap_available]), and for each allocation arm of [mmap] the condition under which the
    model's own state leaves it no grant ([mmap_*_refusable]).  None of them is part of the
    specification [Sys/Mm/Mmap.v] of linux-process-semantics; the node lemmas of Lib/NodesMm04.v
    name them [Mmap.vm_find_base] etc.

    [vm_find_base_sound] says that a found base passes the tests of [vm_base_ok]: page-aligned, not
    zero, below [alloc_top], free of the ledger.  Where the other premises of NodesMm04's
    [mmap_anon_rw_grant] or [mmap_anon_none_grant] hold too, a grant exists, and a refusal there is
    avoidable. *)

Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

(** The fresh-grant guard's own booleans (without the budget, which is not about the base). *)
Definition vm_base_ok (h : VmMaps) (nZ : Z) (a : word) : bool :=
  (bv_unsigned a mod page_size =? 0)%Z
  && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + nZ <=? alloc_top h)%Z
  && region_free (vm_reserved h ++ vm_maps h) a (Z_to_bv 64 nZ).

(** The finitely many bases worth testing: the lowest nonzero page and the page-rounded end of every
    ledger entry. *)
Definition vm_base_candidates (h : VmMaps) : list word :=
  Z_to_bv 64 page_size
  :: map (fun iv => Z_to_bv 64 (page_round_up_Z
                      (bv_unsigned (fst iv) + bv_unsigned (snd iv))))
         (vm_reserved h ++ vm_maps h).

(** First-fit over the candidates, and its decision. *)
Definition vm_find_base (h : VmMaps) (nZ : Z) : option word :=
  List.find (vm_base_ok h nZ) (vm_base_candidates h).

Definition vm_gap_available (h : VmMaps) (nZ : Z) : bool :=
  match vm_find_base h nZ with Some _ => true | None => false end.

Lemma vm_base_ok_sound : forall h nZ a,
  vm_base_ok h nZ a = true ->
  (bv_unsigned a mod page_size = 0)%Z
  /\ (0 < bv_unsigned a)%Z
  /\ (bv_unsigned a + nZ <= alloc_top h)%Z
  /\ region_free (vm_reserved h ++ vm_maps h) a (Z_to_bv 64 nZ) = true.
Proof.
  intros h nZ a H. unfold vm_base_ok in H.
  apply andb_true_iff in H as [H Hfree].
  apply andb_true_iff in H as [H Htop].
  apply andb_true_iff in H as [Halign Hpos].
  apply Z.eqb_eq in Halign. apply Z.ltb_lt in Hpos. apply Z.leb_le in Htop.
  repeat split; assumption.
Qed.

(** SOUND: a found base satisfies the fresh-grant [choose] guard, conjunct for conjunct. *)
Lemma vm_find_base_sound : forall h nZ a,
  vm_find_base h nZ = Some a ->
  (bv_unsigned a mod page_size = 0)%Z
  /\ (0 < bv_unsigned a)%Z
  /\ (bv_unsigned a + nZ <= alloc_top h)%Z
  /\ region_free (vm_reserved h ++ vm_maps h) a (Z_to_bv 64 nZ) = true.
Proof.
  intros h nZ a H. unfold vm_find_base in H.
  apply List.find_some in H as [_ H]. exact (vm_base_ok_sound h nZ a H).
Qed.

Lemma vm_gap_available_find : forall h nZ,
  vm_gap_available h nZ = true -> exists a, vm_find_base h nZ = Some a.
Proof.
  intros h nZ H. unfold vm_gap_available in H.
  destruct (vm_find_base h nZ) as [a|]; [now exists a | discriminate].
Qed.

(** When each arm is forced to fail: the negation of what that arm's success needs from the model's
    own state. *)
Definition mmap_grant_refusable (flags : word) (m : Model) (nZ : Z) : bool :=
  negb (mmap_noreserve_backed_ok flags m nZ)
  || negb (vm_gap_available (m_vmmaps m) nZ).

Definition mmap_reserve_refusable (m : Model) (nZ : Z) : bool :=
  negb (vm_gap_available (m_vmmaps m) nZ).

Definition mmap_fixed_fresh_refusable (flags : word) (m : Model) (nZ : Z) : bool :=
  negb (mmap_noreserve_backed_ok flags m nZ).

Definition mmap_fixed_commit_refusable (flags : word) (m : Model) (addr n : word) : bool :=
  negb (mmap_fixed_rw_budget_ok flags m addr n).

Definition mmap_fixed_span_refusable (flags : word) (m : Model) (addr n : word) : bool :=
  negb (mmap_fixed_rw_span_budget_ok flags m addr n).
End Mmap.

Module Mprotect.
(** * Mprotect — when mprotect has to refuse

    As [Mmap] for mmap: [mprotect_refusable] says that the commit charge does not fit ([mprotect_budget_ok]),
    which is when the one fallible [mprotect] arm is forced to fail. *)

Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mprotect.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Definition mprotect_refusable (m : Model) (addr n : word) : bool :=
  negb (mprotect_budget_ok m addr n).
End Mprotect.
