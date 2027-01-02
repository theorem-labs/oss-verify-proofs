(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtHeapKit — W3 piece (a), its INTERFACE (unit-d,           ;           s2). NEW, statements only.

    The real Spec heap: Spec/Prog's [raw_malloc] / [raw_free] at [PState] (mallocng through [membed cmalloc]),
    answered by lps under Lib/Nodes' [nstep] / [nsafe] (MSafe's [mspec]: no [Unr] leaf, every node safe).
    [rt_heap_kit BUD] is a heap assertion [hk_H X G] over the live blocks [X] (Prog's block, size) and a frame [G],
    with:
    - [hk_malloc]: malloc n SUCCEEDS (an [Some] block, now live) whenever [1 <= n] and the live total plus n is
      within [BUD];
    - [hk_free]: free of a live block;
    - [hk_perm]: order-blind; [hk_G] / [hk_reG]: the frame [G] rides along and may be swapped for any [G'] that
      holds (so a caller frames the descriptors, the file system and stdout through [G], [frame_ok G]);
    - [hk_init]: it holds, empty, at lps's initial model of a segment list after set_tid_address
      ([heap_entry]: QI_init's premises, Spec/LB_Init).
    unit-d proves an instance (pieces 1-2: Spec/KStepC's safety, Spec/LB_Alloc's live budget and mmap success,
    GzEq/PDMalloc's [cmalloc_ok]);         builds pieces 3-5 (the MSafeFORt bridge, the gptr picks, RtMFoS's four
    laws, the outer blocks) against [Variable K : rt_heap_kit BUD]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.MSafe ubsan_halts.Spec.Malloc ubsan_halts.Spec.KInv ubsan_halts.Spec.Prog Core.Spec.Unforced.
Import ListNotations.
Local Open Scope Z_scope.

Section Kit.
Context {CE__ : Ceiling}.

(** the live total of a block list *)
Definition hsumB (X : list (bptr * Z)) : Z := fold_right (fun pn acc => snd pn + acc) 0 X.

(** the entry: lps's initial model at the segment list [segs] (Spec/LB_Init.QI_init's premises), after
    set_tid_address answered [t] *)
Definition heap_entry (segs : list Segment) (mo : Model) : Prop :=
  exists brk0 mbase sp lim inp t,
    mo = with_tid t (init_model (segments_reserved segs) brk0 mbase sp lim inp)
    /\ 0 < bv_unsigned t < PID_MAX_ENVELOPE
    /\ valid_brk segs brk0 /\ 0 < reserved_top (segments_reserved segs)
    /\ reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling
    /\ bv_unsigned sp - stack_max_size = alloc_ceiling
    /\ reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33
    /\ KLIM + SMALLREQ <= lim
    /\ mmap_base_min <= bv_unsigned mbase
    /\ in_channel_reader inp = true /\ valid_image inp.

Record rt_heap_kit (BUD : Z) : Type := mkHeapKit {
  hk_H : list (bptr * Z) -> (PState -> Model -> Prop) -> assn PState;
  hk_malloc : forall X G n, frame_ok G -> 1 <= n -> hsumB X + n <= BUD ->
    mspec (hk_H X G) (raw_malloc n) (fun r s mo => exists p, r = Some p /\ hk_H ((p, n) :: X) G s mo);
  hk_free : forall X G p n, frame_ok G ->
    mspec (hk_H ((p, n) :: X) G) (raw_free p) (fun _ => hk_H X G);
  hk_perm : forall X Y G s mo, Permutation X Y -> hk_H X G s mo -> hk_H Y G s mo;
  hk_G : forall X G s mo, hk_H X G s mo -> G s mo;
  hk_reG : forall X G G' s mo, hk_H X G s mo -> G' s mo -> hk_H X G' s mo;
  hk_init : forall segs mo G, heap_entry segs mo -> G (ps_init (reservedZ segs)) mo ->
    hk_H [] G (ps_init (reservedZ segs)) mo
}.

End Kit.
