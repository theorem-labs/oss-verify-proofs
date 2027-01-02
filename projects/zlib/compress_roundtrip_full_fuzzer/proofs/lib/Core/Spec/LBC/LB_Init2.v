(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_Init2 — QI2 at process start (pc-inflate,           ;           s1; unit-d        shape 5). NEW.

    Live's QI_init with PHI P <= LBUDGET2, the quota premise NG P + 200 <= NMAX2, and LIM2 <= lim in place of
    KLIM + SMALLREQ <= lim. It holds at lim = 2^34 (ShippedBudgets.lim_source): LIM2 = 2^33 + 2^24. LN2 holds at
    start because the initial model has no maps and the ledger is empty. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.STree
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.MallocCtrl ubsan_halts.Spec.KInv Core.Spec.KStep ubsan_halts.Spec.Prog
  ubsan_halts.Spec.MI_Tree ubsan_halts.Spec.MI_Inv ubsan_halts.Spec.MI_Contracts Core.Spec.LB_Tables Core.Spec.LB_Inv
  Core.Spec.LB_Sum Core.Spec.LB_Kernel Core.Spec.LB_QM Core.Spec.LB_StmtA Core.Spec.LB_Raw Core.Spec.LB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Raw2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling. Context {CE__ : Ceiling}.

Theorem QI2_init : forall P segs brk0 mbase sp lim inp,
  valid_brk segs brk0 -> 0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling ->
  bv_unsigned sp - stack_max_size = alloc_ceiling ->
  (forall c, 0 <= P c) -> PHI P <= LBUDGET2 -> NG P + 200 <= NMAX2 ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 -> LIM2 <= lim ->
  mmap_base_min <= bv_unsigned mbase -> in_channel_reader inp = true -> valid_image inp ->
  QI2 [] P (ps_init (reservedZ segs)) (init_model (segments_reserved segs) brk0 mbase sp lim inp).
Proof.
  intros P segs brk0 mbase sp lim inp (Hlo & Hhi & Hal) Hpos Hceil Htop HP HPHI HNG Hlow Hlim2 Hmb Hrdr Hvim.
  assert (Hroom : KLIM + SMALLREQ <= lim) by (unfold LIM2, KLIM2, KLIM, SMALLREQ in *; lia).
  split; [| split; [unfold R63X, zsum; cbn; lia| exact HNG]].
  exists (minit 0 (reservedZ segs)), (led_init (reservedZ segs)), [], (fun _ => []).
  split; [reflexivity|]. split; [apply INVL_init; lia|]. split; [apply SINV_minit|]. split; [apply AQ_minit; exact HP|].
  split; [| split; [| split; [| apply Permutation_refl]]].
  - exact (KL_init segs brk0 mbase sp lim inp _ (conj Hlo (conj Hhi Hal)) Hpos Hceil Htop Hlow Hmb Hrdr Hvim).
  - split.
    + unfold gm, BB. rewrite m_vmmaps_init_model. cbn. lia.
    + rewrite m_vmmaps_init_model. split; [intros e []|]. cbn [vm_limit vm_start_brk]. split; [exact Hroom| lia].
  - unfold LN2. rewrite m_vmmaps_init_model. split; [|split].
    + unfold kcnt, lcnt. cbn. lia.
    + cbn [vm_limit]. exact Hlim2.
    + intros b l H. cbn in H. discriminate.
Qed.

End WithCeiling.
