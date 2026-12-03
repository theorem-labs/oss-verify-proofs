(** * ZL2W.RtPlainP1 (unit-d,           ;           s2: PLAIN, the plain partner fact for A4E). NEW.
    PLAIN's part P1 (unit-d's        /        notes): a plain main-entry state and model on ANY input with ANY tid
    in lps's range, at which
    - the program state's stdout buffer is that of every [Prog.ps_init] (so it equals the ASan side's start, s0);
    - the plain bridge's heap invariant holds of no block ([RtPairPlain.HPl []], A4's plain side, via HPl_init);
    - both heap entries hold: RtHeapKit's [heap_entry] (r1's KLIM + SMALLREQ <= lim) and RtHeapInst2's
      [heap_entry2] (LIM2 <= lim), so the 1.3.1 wiring's heap kit also starts there.
    The model is lps's [init_model] over the plain image's reserved segments, after set_tid ([with_tid t]), at the
    shipped budget ([ShippedBudgets.lim_source]), with the break at the first page above the image and the stack top
    at the Ceiling's [alloc_ceiling + stack_max_size]. [tglob PhiPl] holds of every tree (RtPairPlain.tglob_PhiPl). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Malloc Unforced.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.LBC Require Import LB_Alloc2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireTop.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireTop expanded *)
(* kitfix4 alias stage: Module PP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain expanded *)

Local Notation psegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.rt_psegs.

(** the plain image's reserved top, and the first page boundary at or above it (the chosen break) *)
Definition RT_TOP : Z := reserved_top (segments_reserved psegs).
Definition BRKP : Z := (RT_TOP + page_size - 1) / page_size * page_size.

Lemma BRKP_facts : RT_TOP <= BRKP /\ BRKP <= RT_TOP + brk_aslr_max /\ BRKP mod page_size = 0 /\ 0 <= BRKP < 2 ^ 64.
Proof.
  split; [apply Z.leb_le; vm_compute; reflexivity|].
  split; [apply Z.leb_le; vm_compute; reflexivity|].
  split; [apply Z.eqb_eq; vm_compute; reflexivity|].
  split; [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity].
Qed.

Lemma bv_unsigned_Z_to_bv64 : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 64) with (2 ^ 64). exact Hz. Qed.

Section P1.
Context {CE__ : Ceiling}.

Definition spP : word := Z_to_bv 64 (alloc_ceiling + stack_max_size).
Definition brkP : word := Z_to_bv 64 BRKP.
(*            (7706): heap_entry asks mmap_base_min <= bv_unsigned mbase (0 is below it).
            (          R6,           ): the plain partner's mmap base is the Ceiling's alloc_ceiling, the stack
   area's floor (spP - stack_max_size), so lps's top-down search starts at the allocation top
   (State.mmap_top = page_round_down_Z alloc_top) and the vDSO pair sits just below it, far above the break area *)
Definition mbP : word := Z_to_bv 64 alloc_ceiling.

Lemma mbP_val : bv_unsigned mbP = alloc_ceiling.
Proof.
  unfold mbP. pose proof alloc_ceiling_ge as G. pose proof alloc_ceiling_le as L.
  rewrite bv_unsigned_Z_to_bv64; lia.
Qed.

Lemma mbP_min : mmap_base_min <= bv_unsigned mbP.
Proof.
  rewrite mbP_val. pose proof alloc_ceiling_ge as G. unfold mmap_base_min. lia.
Qed.

(** the plain partner's main-entry model on input [inp] with tid [t] *)
Definition moP (inp : ProcInput) (t : word) : Model :=
  with_tid t (init_model (segments_reserved psegs) brkP mbP spP Equivalence.ShippedBudgets.lim_source inp).

Lemma spP_val : bv_unsigned spP - stack_max_size = alloc_ceiling.
Proof.
  unfold spP. rewrite bv_unsigned_Z_to_bv64; [lia|].
  pose proof alloc_ceiling_ge as G. pose proof alloc_ceiling_le as L. unfold stack_max_size. lia.
Qed.

Lemma brkP_valid : valid_brk psegs brkP.
Proof.
  destruct BRKP_facts as (H1 & H2 & H3 & H4). unfold valid_brk, brkP. rewrite bv_unsigned_Z_to_bv64 by exact H4.
  fold RT_TOP. split; [exact H1| split; [exact H2| exact H3]].
Qed.

(** the facts both heap entries share *)
Lemma entry_common : 0 < reserved_top (segments_reserved psegs)
  /\ reserved_top (segments_reserved psegs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling
  /\ reserved_top (segments_reserved psegs) + brk_aslr_max <= 2 ^ 33.
Proof.
  destruct OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireTop.resv_facts as (R1 & R2 & R3). pose proof alloc_ceiling_ge as G.
  split; [exact R1| split; [lia| exact R3]].
Qed.

Lemma heap_entry_P : forall inp t, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp -> heap_entry psegs (moP inp t).
Proof.
  intros inp t Ht Hcr Hvi. destruct entry_common as (E1 & E2 & E3).
  exists brkP, mbP, spP, Equivalence.ShippedBudgets.lim_source, inp, t.
  split; [reflexivity|]. split; [exact Ht|]. split; [exact brkP_valid|]. split; [exact E1|].
  split; [exact E2|]. split; [exact spP_val|]. split; [exact E3|].
  split; [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireTop.lim_source_ok|].
  split; [exact mbP_min| split; [exact Hcr| exact Hvi]].
Qed.

(*            (7706): installing a model's own vDSO state changes nothing *)
Lemma with_vdso_self : forall m, with_vdso (m_vdso m) m = m.
Proof. intros [fd vm io fs pr li ti]. destruct vm. reflexivity. Qed.

Lemma heap_entry2_P : forall inp t, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp -> heap_entry2 psegs (moP inp t).
Proof.
  intros inp t Ht Hcr Hvi. destruct entry_common as (E1 & E2 & E3).
  exists brkP, mbP, spP, Equivalence.ShippedBudgets.lim_source, inp, t,
    (m_vdso (init_model (segments_reserved psegs) brkP mbP spP Equivalence.ShippedBudgets.lim_source inp)).
  split; [unfold moP; rewrite with_vdso_self; reflexivity|].
  split; [exact Ht|]. split; [exact brkP_valid|]. split; [exact E1|].
  split; [exact E2|]. split; [exact spP_val|]. split; [exact E3|].
  split; [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtWireTop.lim2_source_ok|].
  split; [exact mbP_min| split; [exact Hcr| exact Hvi]].
Qed.

(** P1: PLAIN's state and heap conjuncts, at [sP := ps_init (reservedZ psegs)] and [moP inp t] *)
Theorem plain_p1 : forall (inp : ProcInput) (t : word) (r : list (Z * Z)), 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp ->
  Prog.ps_so (Prog.ps_init (Prog.reservedZ psegs)) = Prog.ps_so (Prog.ps_init r)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain.HPl [] (Prog.ps_init (Prog.reservedZ psegs)) (moP inp t)
  /\ heap_entry psegs (moP inp t) /\ heap_entry2 psegs (moP inp t).
Proof.
  intros inp t r Ht Hcr Hvi. split; [reflexivity|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtPairPlain.HPl_init psegs (moP inp t) (heap_entry_P inp t Ht Hcr Hvi))|].
  split; [exact (heap_entry_P inp t Ht Hcr Hvi)| exact (heap_entry2_P inp t Ht Hcr Hvi)].
Qed.

End P1.
