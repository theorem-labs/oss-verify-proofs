(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtUEntry (unit-d,           ;           s4: the 1.3.1 UBSan round-trip row, text U1a).  NEW.
    The UBSan run's entry model and its heap facts: the U twins of ZL2W/RtPlainPair's [moE] / [heaps_entry] and of
    ZL2W/RtPlainLawsRt's [HRt_entry], at the UBSan image (RtImageU.rtu_psegs) and the row's TARGET budget
    ShippedBudgets.lim_target (512 GiB):
    - [moEU]: lps's initial model of the UBSan image at lim_target, after set_tid t, at ANY break, ANY mmap base and
      ANY stack top; [sU0]: the UBSan tree's start state ps_init (reservedZ rtu_psegs);
    - [obs_eq_moEU_moP]: A4's obs_eq between moEU and the plain partner
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP at any ceiling (lps's init_model
      puts
      the break, the mmap base, the stack top, the reserved segments AND the memory limit in the vm record only, which
      obs_eq leaves out; W5D/A5PartnerA.init_strip's fact); [so_sU0]: the two start states' stdout buffers agree;
    - [heaps_entryU]: the demonic and the angelic plain heap of no block at the U entry (RtPairPlain.HPl and
      RtPlainAngR.HPa take any segment list; the budget facts at lim_target follow from lim_source's);
    - [HRt_entryU]: the demonic heap at nstep_rt (RtPlainLawsRt.HRt) of no block at the U entry. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc Core.Spec.Unforced.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim
  UbsanAgrees.ZL2.RtPairA Core.ZL2.RtHeapKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.LB_Alloc2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2.RtPairPlain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2W.RtWireTopU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainP1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainAngV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainAngR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainLawsRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtPlainPair.
Import ListNotations.
Local Open Scope Z_scope.


Local Notation usegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2W.RtImageU.rtu_psegs.
Local Notation L512 := Equivalence.ShippedBudgets.lim_target.

(** the UBSan tree's start state *)
Definition sU0 : Prog.PState := Prog.ps_init (Prog.reservedZ usegs).

(** the UBSan entry model: lps's initial model of the UBSan image at lim_target, after set_tid t *)
Definition moEU (b mb sp : word) (inp : ProcInput) (t : word) : Model :=
  with_tid t (init_model (segments_reserved usegs) b mb sp L512 inp).

(**         (lps 7706): the REAL U entry, as the run builds it (TopLevel.mo0: the entry's vDSO draw), after set_tid *)
Definition moEUv v (b mb sp : word) (inp : ProcInput) (t : word) : Model :=
  with_tid t (with_vdso v (init_model (segments_reserved usegs) b mb sp L512 inp)).

(** the two shipped budgets are ordered *)
Lemma L16_le_L512 : Equivalence.ShippedBudgets.lim_source <= L512.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

(** the two start states have the same stdout buffer (every ps_init's) *)
Lemma so_sU0 : Prog.ps_so sU0 = Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0.
Proof. reflexivity. Qed.

(** the U entry and the plain partner differ in the vm record only *)
Lemma obs_eq_moEU_moP : forall (CE : Ceiling) b mb sp inp t, obs_eq (moEU b mb sp inp t)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP CE inp t).
Proof. intros. unfold obs_eq, moEU, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP.
  repeat split; reflexivity. Qed.

Lemma OBS_moEU_moP : forall (CE : Ceiling) b mb sp inp t, OBS sU0 (moEU b mb sp inp t)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP CE inp t).
Proof. intros. split; [exact so_sU0| apply obs_eq_moEU_moP]. Qed.

Lemma obs_eq_moEUv_moP : forall (CE : Ceiling) v b mb sp inp t, obs_eq (moEUv v b mb sp inp t)
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP CE inp t).
Proof. intros. unfold obs_eq, moEUv, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP.
  repeat split; reflexivity. Qed.

Lemma OBS_moEUv_moP : forall (CE : Ceiling) v b mb sp inp t, OBS sU0 (moEUv v b mb sp inp t)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainTop.sP0
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainP1.moP CE inp t).
Proof. intros. split; [exact so_sU0| apply obs_eq_moEUv_moP]. Qed.

Section Entry.
Context {CE__ : Ceiling}.

(** the facts both heap entries share, at the UBSan image (RtPlainP1.entry_common's twin) *)
Lemma entry_commonU : 0 < reserved_top (segments_reserved usegs)
  /\ reserved_top (segments_reserved usegs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling
  /\ reserved_top (segments_reserved usegs) + brk_aslr_max <= 2 ^ 33.
Proof.
  destruct OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireTopU.resv_facts as (R1 & R2 &
    R3). pose proof alloc_ceiling_ge as G.
  split; [exact R1| split; [lia| exact R3]].
Qed.

Lemma heap_entryU : forall inp t b mb sp, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  valid_brk usegs b -> bv_unsigned sp - stack_max_size = alloc_ceiling ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  heap_entry usegs (moEU b mb sp inp t).
Proof.
  intros inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi. destruct entry_commonU as (E1 & E2 & E3).
  exists b, mb, sp, L512, inp, t.
  split; [reflexivity|]. split; [exact Ht|]. split; [exact Hb|]. split; [exact E1|].
  split; [exact E2|]. split; [exact Hsp|]. split; [exact E3|].
  split; [exact (Z.le_trans _ _ _
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireTopU.lim_source_ok L16_le_L512)|].
  split; [exact Hmb| split; [exact Hcr| exact Hvi]].
Qed.

(**         (lps 7706): kit2's entry at the REAL U entry, with its vDSO draw *)
Lemma heap_entry2U : forall v inp t b mb sp, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  valid_brk usegs b -> bv_unsigned sp - stack_max_size = alloc_ceiling ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  heap_entry2 usegs (moEUv v b mb sp inp t).
Proof.
  intros v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi. destruct entry_commonU as (E1 & E2 & E3).
  exists b, mb, sp, L512, inp, t, v.
  split; [reflexivity|]. split; [exact Ht|]. split; [exact Hb|]. split; [exact E1|].
  split; [exact E2|]. split; [exact Hsp|]. split; [exact E3|].
  split; [exact (Z.le_trans _ _ _
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2W.RtWireTopU.lim2_source_ok L16_le_L512)|].
  split; [exact Hmb| split; [exact Hcr| exact Hvi]].
Qed.

(** RtPlainPair.heaps_entry's twin at the REAL U entry: the demonic heap (kit2's OWN, RtPairPlain.HPl) and the
    angelic one; PLA's third conjunct (mmap_base_min <= vm_mmap_base;         , R6') from the premise on mb *)
Lemma heaps_entryU : forall v inp t b mb sp, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  valid_brk usegs b -> bv_unsigned sp - stack_max_size = alloc_ceiling ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2.RtPairPlain.HPl [] sU0 (moEUv v b mb sp inp t) /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngR.HPa [] sU0 (moEUv v b mb sp inp t).
Proof.
  intros v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi. destruct entry_commonU as (E1 & E2 & E3).
  pose proof (hH2_init usegs _ (fun _ _ => True) (heap_entry2U v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi) I) as HH.
  split; [exact (proj1 HH)|]. split; [exact HH|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainAngV.PLA, moEUv. rewrite
    m_vmmaps_with_tid, m_vmmaps_with_vdso, m_vmmaps_init_model.
  cbn [vm_maps vm_start_brk vm_init_sp vm_mmap_base].
  split; [intros a sz []|]. split.
  - unfold valid_brk in Hb. destruct Hb as (B1 & B2 & B3). lia.
  - cbn [vm_mmap_base]. exact Hmb.
Qed.

(** RtPlainLawsRt.HRt_entry's twin at the REAL U entry *)
Lemma HRt_entryU : forall v inp t b mb sp, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  valid_brk usegs b -> bv_unsigned sp - stack_max_size = alloc_ceiling ->
  mmap_base_min <= bv_unsigned mb -> in_channel_reader inp = true -> valid_image inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtPlainLawsRt.HRt [] sU0 (moEUv v b mb sp inp t).
Proof.
  intros v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi.
  exact (hH2_init usegs _ (fun _ _ => True) (heap_entry2U v inp t b mb sp Ht Hb Hsp Hmb Hcr Hvi) I).
Qed.

End Entry.
