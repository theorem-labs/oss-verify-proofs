(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.Row1EndA —                   (          s2: row 1's back half, step 3, the composition).  NEW.
    Row 1 (render-98kb-rw Proof.v l.203-210: [strong_universal_error_free_T_scfg_budgets SpuriousCfgM.cfg
    SanitizerBudgets.lim_source SanitizerBudgets.lim_target <plain Src image> <ASan Tgt image>], where SpuriousCfgM.cfg
    is FO/FOCore's [alloc_forced_cfg] by conversion), composed from:
    - the TARGET: W5D/A5EndA.a5_end_srz (its one premise FUZZ, A5InstA's FUZZJ at RtStkA's stacks) through
      W5D/JBehaviorA.srealizes_run_bridge: the ASan run's traces are the union over tid_ok t of Tdef at the ASan stack
      top's ceiling, with no error;
    - the SOURCE: [PLAIN] := [plain_row_source_stmt], step 1 (unit-d,               handoff): the plain run at the
      row's own configuration and budget, under the row's premise, has no error and the same union at the plain stack
      top's ceiling.  A Section hypothesis here until step 1 lands;
    - unit-d's ZL2W/RtPlainPair.Tdef_ceiling (step 2's file) between the two stack tops' ceilings, which the row
      quantifies independently.
    [row1_end] is the row at alloc_forced_cfg, generic in FUZZJ's address map [addr]. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.A5EndA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.JBehaviorA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtPlainTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtPlainPair.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.
Open Scope Z_scope.

(** the row's two images, as Proof.v writes them *)
Definition src_img : Image := mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.
Definition tgt_img : Image := mkImage
OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs.

(** STEP 1's statement (unit-d;              ): the plain run at the row's configuration and budget, under the row's
    premise ([source_within_budget_scfg] unfolded), has no error, and its traces are the union over the tids of
    Tdef at its own stack top's ceiling *)
Definition plain_row_source_stmt : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry src_img en inp -> valid_input inp ->
    ~ run_scfg_budget_refused alloc_forced_cfg src_img SanitizerBudgets.lim_source en inp ->
    ~ bh_errors (run_scfg alloc_forced_cfg src_img SanitizerBudgets.lim_source en inp)
    /\ forall tr, bh_traces (run_scfg alloc_forced_cfg src_img SanitizerBudgets.lim_source en inp) tr <->
         exists t : word, (0 < bv_unsigned t < 2 ^ 22)
                          /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainTop.Tdef
                            (ceiling_of_sp (bv_unsigned (en_sp en)))
                            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
                            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec inp t
                            tr.

Section Row1.
Variable addr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr -> Z.
Hypothesis FUZZ : forall (CE : Ceiling) (AR :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes) (LAY :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_state.layoutA),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.A5EndA.fuzz_slot CE AR LAY addr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.hstkA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fcstkA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fsstkA.
Hypothesis PLAIN : plain_row_source_stmt.

(** the target's behaviour at the row's budget: a5_end_srz through the bridge *)
Lemma tgt_behavior : forall (en : ExecEntry) (inp : ProcInput),
  valid_entry tgt_img en inp -> valid_input inp ->
  ~ bh_errors (run_scfg alloc_forced_cfg tgt_img SanitizerBudgets.lim_target en inp)
  /\ forall tr, bh_traces (run_scfg alloc_forced_cfg tgt_img SanitizerBudgets.lim_target en inp) tr <->
       exists t : word, (0 < bv_unsigned t < 2 ^ 22)
                        /\ @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainTop.Tdef
                          (ceiling_of_sp (bv_unsigned (en_sp en)))
                          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
                          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec inp t
                          tr.
Proof.
  intros en inp Hve Hvi.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.A5EndA.a5_end_srz (run_rnd_of inp
    (en_sp en) (en_mmap_base en) (en_draw en)) addr FUZZ en inp Hve Hvi) as Hsrz.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.JBehaviorA.srealizes_run_bridge
    RtImageA.rta_psegs
   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.World.Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs
    SanitizerBudgets.lim_target en inp _ Hsrz)
    as (Htr & Her & _).
  split; [exact Her|].
  intros tr. split.
  - intros H. destruct (proj1 (Htr tr) H) as (t & Ht & HT). exists t. split; [exact Ht| exact HT].
  - intros (t & Ht & HT). apply (proj2 (Htr tr)). exists t. split; [exact Ht| exact HT].
Qed.

(** ROW 1 at alloc_forced_cfg (= Proof.v's SpuriousCfgM.cfg) *)
Theorem row1_end : strong_universal_error_free_T_scfg_budgets alloc_forced_cfg
  SanitizerBudgets.lim_source SanitizerBudgets.lim_target src_img tgt_img.
Proof using addr FUZZ PLAIN.
  intros en_s en_t inp Hs Ht Hv Hb.
  unfold strong_equiv_error_free_budgets_scfg, error_free, trace_equiv.
  destruct (PLAIN en_s inp Hs Hv Hb) as (Hse & Hstr).
  destruct (tgt_behavior en_t inp Ht Hv) as (Hte & Httr).
  split; [exact Hse|]. split; [exact Hte|].
  intros tr. split.
  - intros H. apply (proj2 (Httr tr)). destruct (proj1 (Hstr tr) H) as (t & Hb' & HT).
    exists t. split; [exact Hb'|].
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainPair.Tdef_ceiling
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec _ _ inp t Hb'
      (valid_input_channel_reader inp Hv) (valid_input_image inp Hv) tr) HT).
  - intros H. apply (proj2 (Hstr tr)). destruct (proj1 (Httr tr) H) as (t & Hb' & HT).
    exists t. split; [exact Hb'|].
    exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtPlainPair.Tdef_ceiling
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec _ _ inp t Hb'
      (valid_input_channel_reader inp Hv) (valid_input_image inp Hv) tr) HT).
Qed.
End Row1.
