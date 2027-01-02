(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: removed the Require of RF_free_K and RMallocKit_B2, which it does not use; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines
   that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_spec.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_fwrite.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_fwritex_stdout.v,
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: each file's text after its Require lines in a module of the file's name,
   its Requires at the top of this file (only those whose names the kept texts use) and its imports inside its module;
   in modules F_fwrite and F_fwritex_stdout:
   the lemmas no other file uses removed; fwrite_diag_proof, fwritex_stdout_proof and CB_prefix_bytes_at proved from
   the shared walks of fwrite and __fwritex (zshared/P2.v) over the footprint that holds every access
   (zshared/SymPlain.v), with memcpy's call from memcpy_callw; addresses written as names of Symbols.Plain (in module
   RF_free_spec too, where Symbols.v has the name, except the ends of ranges); in module RF_main: main_from_P1, which no
   other file uses, removed, and plain_main_proof proved from the shared walk of main (zshared/P12w.v and
   zshared/P12tM.v), its addresses written as names of Symbols.Plain where Symbols.v has the name. *)
(* Modified by Theorem Labs, 2026-12: 25 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_spec.v (lines 1-171), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; removed the Require of RF_free_K and RMallocKit_B2, which it does not
   use; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof
   using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and Lib/ZBridge.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_1a.v, sha256
   afb8ba2bed01ac5ea977777df9db53de44b423e0023cd06c685e3c07b8519c7d,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image, but Plain/RunDraw.v stays; the record Rec_Plain is Rec_Ubsan); its
   first comment is new, and the comments that say reloc14 are left out; its tactics fwx_side and fwx_bounds, with their
   comment, are now in zshared/P2.v; the lemma rfp_not_img and the section Let FPT are, with 2 numbers written in
   hexadecimal, those of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_free_spec.v, sha256
   b439e48bb2d3e1814c6a8dfc2b1418fd9c3082958e46f654e09913de120f4a12;
   it takes the place of the removed files PlainUT/F_fwrite.v, F_fwritex_stdout.v, RF_free_spec.v, RF_main.v,
   RF_main_A.v, RF_main_B1.v, RF_main_B2.v, RF_main_B3.v, RF_main_B4.v, RF_main_C.v and RF_main_D.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Ubsan_1a.v, SHA-256
   14560039c22b9ee6650e661cfcf2baac645371f96c17d6c565c200f261484785; addresses, sizes and names are this target's;
   without its lists of instruction words, which have a file of their own; the pages of the program's code and data have
   names; one more premise of the shared walk: where the harness's buffer lies; addresses by their names in Symbols.v;
   without the Import of a module that nothing uses; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; tactics called by another name.
   *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/W_Ubsan_1a.v,
   SHA-256 b2344910f0ee9478ecf0f1f0cf30b4c64adcd0e6c104c763fd4b4a398d584881; with the module paths of this target. *)
(** The UBSan build's free (module RF_free_spec), fwrite (F_fwrite), the write to standard output (F_fwritex_stdout) and
    main (RF_main): their contracts at this build's addresses, for fwrite, __fwritex and main from the walks of
    zshared/P2.v and zshared/P12tM.v.
    Link/W_Plain_1a.v holds the same for the plain build. *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From Stdlib Require Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  MallocFacts_inv2And7More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require
  RF_ntf_EAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require UbsanFree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require
  F_printf_ifaceAnd5More.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More P2 SymPlainAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From Stdlib Require Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require StackLayout.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P12tM.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_Ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require
  RMallocKit_A2And2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require UbsanDriver.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general C8_2_general3
  StwPShared_generalAndF_printf_iface_general AD_main_C_generalAnd6More driver_c_generalAnd3More
  SFModel_generalAndF_memset_general W_OrigUbsan_1a_generalAndF_printf_core_common_general2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require
  PrintfEntryAndCore_factsAndRMallocTree_facts RMalloc_ifaceP_facts4.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  MallocFacts_BpresAnd13More.F_malloc_fast.mem_after_store_of_f_malloc_fast.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module RF_free_spec.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image
  MachineStepsAndNumberGoals.ZBridge
  SysStepAndMonadX.SysStep
  WalkAndLiaTier0U.Walk
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Arr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  Malloc_ifaceAnd2More.MallocBlocks
  Malloc_ifaceAnd2More.MallocHINV
  MallocFacts_BpresAnd13More.MallocFacts_B
  HeapFreeAndInvariant.MallocFacts_B_reach
  Malloc_ifaceAnd2More.Malloc_iface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.STree
  MallocAnd3More.Malloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocCtrl
  StdioAnd5More.Monad.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.ProgDeps.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.MallocKit_B
  MallocFacts_BpresAnd13More.MallocKit_B2
  MallocFacts_BpresAnd13More.MallocFacts_Bpres
  HeapNontrivialFree.F_ntf
  MallocFacts_BpresAnd13More.F_free_K
  HeapFreeAndInvariant.F_free
  MallocFacts_inv2And7More.F_free_spec.
Import RMallocRepAnd2More.RMallocRep
  PrintfEntryAndCore_factsAndRMallocTree_facts.RMallocTree_facts4.RMallocTree
  RMallocRepAnd2More.RMallocTree
  RMallocRepAnd2More.RMallocKit_B
  driver_c_generalAnd3More.RMalloc_iface_general.RMalloc_iface
  RF_ntf_EAnd4More.RMalloc_iface
  UbsanNontrivialFreeAndFree.RF_ntf
  UbsanFree.RF_free.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Lemma rauxv_ok_pres_B : forall C m m' B,
  rauxv_ok m B -> rpres_except C m m' ->
  (forall a, B <= a -> ~ C a) -> (forall a, RAUXV_CELL <= a < RAUXV_CELL + 8 -> ~ C a) ->
  rauxv_ok m' B.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @C; @m; @m']).
  intros C m m' B (av & vs & r & rnd & C1 & A1 & A2 & H) HP HB HC.
  exists av, vs, r, rnd. split; [|split; [|split; [|exact H]]].
  - eapply rpres_except_rw_cells; [exact HP| exact C1|]. cbn. intros a Ha. apply HC. lia.
  - eapply rpres_except_bytes_at; [exact HP| exact A1|]. intros a Ha. apply HB. lia.
  - eapply rpres_except_bytes_at; [exact HP| exact A2|]. intros a Ha. apply HB. lia.
Qed.

Section FP.
Variables (st st' : mstate) (LB0 : list block) (blk : block) (lo sp : Z) (m m' : mem).
Hypothesis C : CINV st LB0.
Hypothesis MR : rmrep st m.
Hypothesis LO : ATOP <= lo.
Hypothesis LS : lo <= sp.
Hypothesis BLKR : forall blk', In blk' (lbrm LB0 blk) -> exists r', (s_regions st') !! fst (blk_slot blk') = Some r'.
Hypothesis SHR : forall rid r', (s_regions st') !! rid = Some r' -> (s_regions st) !! rid = Some r'.
Hypothesis PE : rpres_except (fun a => rfree_fp st lo sp a \/ DROPPED st st' a
  \/ (Symbols.Ubsan.s____environ + 44) <= a < (Symbols.Ubsan.s____environ + 48)) m m'.

Let FPT := fun a => rfree_fp st lo sp a \/ DROPPED st st' a \/ (Symbols.Ubsan.s____environ + 44) <= a <
  (Symbols.Ubsan.s____environ + 48).

Lemma rfp_not_high a : sp <= a -> ~ FPT a.
Proof using rc st st' lo sp m MR LO LS. ltac2:(PinC.pin_clear [@rc; @st; @st'; @lo; @sp; @m; @MR; @LO; @LS]).
  intros Ha. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG). atop_facts.
  intros [FP|[DR|ER]].
  - pose proof (rfree_fp_lt st m lo sp a MR ltac:(atop_facts; lia) LS FP). lia.
  - destruct DR as (rid & r & Hr & _ & _ & Hin). destruct (WR _ _ Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - lia.
Qed.

Lemma rfp_not_img a : Symbols.Ubsan.Seg.rw <= a < Symbols.Ubsan.Seg.top -> ~ (RCTX <= a < RCTX + 928) ->
  ~ ((Symbols.Ubsan.s____environ + 44) <= a < (Symbols.Ubsan.s____environ + 48)) -> ~ FPT a.
Proof using rc st st' lo sp m MR LO. ltac2:(PinC.pin_clear [@rc; @st; @st'; @lo; @sp; @m; @MR; @LO]).
  intros Ha N1 N2. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG). atop_facts.
  intros [FP|[DR|ER]].
  - destruct FP as [[X|[X|X]]|[X|X]].
    + lia.
    + exact (N1 X).
    + destruct X as (rid & r & Hr & _ & Hin). destruct (WR _ _ Hr) as (_ & _ & _ & _ & RF). pose proof
      (rreserved_disjoint _ _ RF) as (?&?&?&?). pose proof (lr_lo_ge r). lia.
    + destruct X as (b & gh & Hb & Hin). destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & _ & Sb0 & Sb1 & _).
      destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (?&?&?&?). lia.
    + destruct X as (rid & r & v & Hr & _ & Hin & _). destruct (WR _ _ Hr) as (_ & _ & _ & _ & RF). pose proof
      (rreserved_disjoint _ _ RF) as (?&?&?&?). lia.
  - destruct DR as (rid & r & Hr & _ & _ & Hin). destruct (WR _ _ Hr) as (_ & _ & _ & _ & RF). pose proof
    (rreserved_disjoint _ _ RF) as (?&?&?&?). lia.
  - exact (N2 ER).
Qed.

Lemma rfp_not_image a : Symbols.Ubsan.Seg.rw <= a < Symbols.Ubsan.Seg.top -> ~ ralloc_static a -> ~ FPT a.
Proof using rc st st' lo sp m MR LO. ltac2:(PinC.pin_clear [@rc; @st; @st'; @lo; @sp; @m; @MR; @LO]).
  intros Ha NS. apply rfp_not_img; [exact Ha| |]; intros X; apply NS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RATP,
    RSSP_GUARD, RGOT_SSP in *; lia.
Qed.

Lemma rfp_not_block blk' a : In blk' (lbrm LB0 blk) -> blk_addr blk' <= a < blk_addr blk' + blk_size blk' -> ~ FPT a.
Proof using rc st st' LB0 blk lo sp m C MR LO BLKR SHR. ltac2:(PinC.pin_clear [@rc; @st; @st'; @LB0; @blk; @lo; @sp; @m;
  @C; @MR; @LO; @BLKR; @SHR]).
  intros Hb' Hab. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG). atop_facts.
  pose proof Hb' as Hb0. unfold lbrm in Hb0. apply In_filter_iff in Hb0. destruct Hb0 as [HinL _].
  destruct (proj1 (List.Forall_forall _ _) (ci_bclr _ _ C) blk' HinL) as [(rg & Hrg & Krg & A16 & AEND & AL & UNK) HD
    _].
  destruct (UNK a Hab) as [h UNKa].
  destruct (WR _ _ Hrg) as (_ & _ & _ & RGC & RGF). pose proof (rreserved_disjoint _ _ RGF) as (?&?&?&?). atop_facts.
  pose proof (lr_lo_group rg Krg) as LRG.
  intros [FP|[DR|ER]].
  - destruct FP as [[X|[X|X]]|[X|X]].
    + lia.
    + unfold RCTX in X. lia.
    + destruct X as (rid & r & Hr & NK & Hin).
      assert (NE : rid <> fst (blk_slot blk')) by (intros ->; rewrite Hrg in Hr; assert (r = rg) by congruence; subst;
        exact (NK Krg)).
      destruct (DJ _ _ _ _ Hr Hrg NE); lia.
    + destruct X as (b & gh & Hb & Hin). destruct (N.eq_dec (fst b) (fst (blk_slot blk'))) as [E|NE].
      * specialize (HD b gh Hb E). unfold IB in HD. lia.
      * destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & _).
        pose proof (lr_lo_group rb Krb). destruct (DJ _ _ _ _ Hrb Hrg NE); lia.
    + destruct X as (rid & r & v & Hr & Kr & Hin & HC). destruct (N.eq_dec rid (fst (blk_slot blk'))) as [->|NE].
      * rewrite Hrg in Hr. assert (r = rg) by congruence. subst r. rewrite UNKa in HC. discriminate.
      * pose proof (lr_lo_group r Kr). destruct (DJ _ _ _ _ Hr Hrg NE); lia.
  - destruct DR as (rid & r & Hr & Hr' & Kr & Hin).
    destruct (BLKR blk' Hb') as [r' Hr'']. pose proof (SHR _ _ Hr'') as HrgS. rewrite Hrg in HrgS. assert (r' = rg) by
      congruence. subst r'.
    assert (NE : rid <> fst (blk_slot blk')) by (intros ->; rewrite Hr'' in Hr'; discriminate).
    pose proof (lr_lo_group r Kr). destruct (DJ _ _ _ _ Hr Hrg NE); lia.
  - lia.
Qed.

Lemma rheap_pres_free LB' : (forall b, In b LB' -> In b (lbrm LB0 blk)) -> rheap_pres LB' sp m m'.
Proof using rc st st' LB0 blk lo sp m m' C MR LO LS BLKR SHR PE. ltac2:(PinC.pin_clear [@rc; @st; @st'; @LB0; @blk; @lo;
  @sp; @m; @m'; @C; @MR; @LO; @LS; @BLKR; @SHR; @PE]).
  intros HLB a Ha CA. apply PE; [exact Ha|].
  destruct CA as [CA|[[CA NS]|(blk' & Hb' & Hab)]].
  - apply rfp_not_high. exact CA.
  - apply rfp_not_image; assumption.
  - apply (rfp_not_block blk' a); [apply HLB; exact Hb'| exact Hab].
Qed.

Lemma rauxv_ok_free B : rauxv_ok m B -> sp <= B -> rauxv_ok m' B.
Proof using rc st st' lo sp m m' MR LO LS PE. ltac2:(PinC.pin_clear [@rc; @st; @st'; @lo; @sp; @m; @m'; @MR; @LO; @LS;
  @PE]).
  intros AV HB. eapply rauxv_ok_pres_B; [exact AV | exact PE | |].
  - intros a Ha. apply rfp_not_high. lia.
  - intros a Ha. apply rfp_not_img; unfold RAUXV_CELL, RLIBC, RCTX in *; lia.
Qed.
End FP.


Theorem rfree_spec_proof : rfree_stmt.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @sp; @m; @lo; @LO; @st; @LB0; @MR; @C; @st'; @m'; @PE; @SHR; @BLKR]).
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s LB p A
    n lo B errv
         HP Hin AV HB ST LO SLO ERR MI TP A0.
  destruct HP as (st & LB0 & PERM & Hst & MR & [BL AR]).
  assert (Hin0 : In (p, A, n) LB0) by (eapply Permutation_in; [apply Permutation_sym; exact PERM| exact Hin]).
  pose proof (MallocFacts_inv2And7More.MallocFacts_inv3.areach_cinv_proof _ _ AR) as C.
  pose proof (proj1 (List.Forall_forall _ _) (ci_blks _ _ C) (p, A, n) Hin0) as BK.
  destruct BK as [(g & i & b & SL & HBg & FB & Ii & NFR & (off & O0 & OA & OS & OK & HK)) NG SZ].
  cbn [blk_addr blk_slot fst snd] in OA.
  pose proof (MallocFacts_inv2And7More.MallocFacts_inv.areach_hdr_ok_proof st LB0 (p, A, n) off AR Hin0 O0 OA) as HOK.
  eapply (implM_evt psegs _ _ _ (fun ms1 => ms1 = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                  F (Z_to_bv 64 rfree_entry) fc None m (seg_rom psegs))).
  { unfold RFREE_SYM. step. apply evt_done. reflexivity. }
  cbv beta. intros ms' ->.
  eapply (rraw_free_bridge st s p (aadd (blk_slot (p, A, n)) (UNIT * off)) m
            (fun st' s' ms' => rfree_end ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st (lbrm LB0 (p, A,
              n)) m errv s st' s' ms'
                               /\ leaf_of m (free st (Some (aadd (blk_slot (p, A, n)) (UNIT * off)))) st')).
  - exact Hst.
  - rewrite <- Hst. exact (rregions_wf_atop _ (proj1 MR)).
  - exact HOK.
  - apply rimplT_reach.
    apply (rlibc_free_implT gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB0 lo LO TP ra sp t0 t1 t2 a0 a1 a2 a3 a4
      a5 a6 a7 t3 t4 t5 t6 m s st (p, A, n) off errv C Hin0 O0 OA MR MI ST);
      [unfold RFREE_STACK in SLO; lia | exact ERR | exact A0].
  - intros st' s' ms'' [[-> FE] LEAF]. cbv beta.
    destruct FE as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & m' & -> & MI' & ST'
      & ERR' & MR' & PE & SHR & BLKR & EB & BRKR).
    pose proof (lb_remove_lbrm LB p A n (NoDup_map_perm blk_slot LB0 LB PERM (ci_nodup _ _ C)) Hin) as ELB.
    assert (SLO' : lo <= bv_unsigned sp) by (unfold RFREE_STACK in SLO; lia).
    unfold rfree_post. do 16 eexists. split; [reflexivity|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|].
    split; [exact (rauxv_ok_free st st' lo (bv_unsigned sp) m m' MR LO SLO' PE B AV HB)|].
    split. { apply (rheap_pres_free st st' LB0 (p, A, n) lo (bv_unsigned sp) m m' C MR LO SLO' BLKR SHR PE).
             intros b' Hb'. rewrite ELB in Hb'. eapply In_lbrm_perm; [apply Permutation_sym; exact PERM| exact Hb']. }
    split; [reflexivity|]. split; [reflexivity|].
    exists st', (lbrm LB0 (p, A, n)). split; [rewrite ELB; apply lbrm_perm; exact PERM|].
    split; [reflexivity|]. split; [exact MR'|]. split.
    + unfold brk_link. cbn [ps_brk set_m]. rewrite EB. unfold brk_link in BL.
      destruct (c_brk (ctx st)) as [| |brid boff] eqn:HB0; [exact Logic.I| exact Logic.I|].
      rewrite ?HB0 in BL. unfold conc, get_region. rewrite (BRKR brid boff ltac:(first [exact HB0 | reflexivity])).
        exact BL.
    + destruct LEAF as (ans & o' & FO).
      eapply (areach_free st LB0 (p, A, n) (aadd (blk_slot (p, A, n)) (UNIT * off)) m o' ans st' AR Hin0); [reflexivity|
        | exact FO].
      cbn [blk_addr blk_slot fst snd]. rewrite OA, conc_aadd; [reflexivity|].
      cbn [fst]. rewrite <- FB. destruct (go_region _ _ _ (ci_gmetas _ _ C b g HBg)) as (r & Hr & _). rewrite Hr.
        eexists; reflexivity.
Qed.
End CANSEC1.
End RF_free_spec.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Module P11_facts_1a.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.PImg.
(** The code of __fwritex and its memcpy call, as the shared walks take them. *)
Lemma fwritex_code_P : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s___fwritex
  (P9CodeAnd13More.P2Code.__fwritex_items Symbols.Ubsan.s___towrite Symbols.Ubsan.s_memcpy).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End P11_facts_1a.

Module F_fwrite.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep
  SysStepAndMonadX.MonadX.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prelim
  StdioAnd5More.Monad
  StdioAnd5More.Stdio.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.F_fmt_fp_lib.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.F_syscalls
  F_printf_ifaceAnd5More.F_printf_iface
  F_printf_ifaceAnd5More.F_stdio_write.
Import F_printf_ifaceAnd5More.Stdio_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.StdioFiles
  F_printf_ifaceAnd5More.Stdio_kit.
Import F_printf_ifaceAnd5More.Stdio_kit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.PImg.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma impl_post_evt'' : forall {R} (t : itree node R) (Q Q' : R -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) t Q ms -> (forall r ms', Q r ms' -> evt psegs (Q' r) ms') ->
  impl psegs (at_node psegs) t Q' ms.
Proof.
  induction t as [r|n k IH]; intros Q Q' ms H HQ; cbn in *.
  - eapply evt_cut; [exact H|]. intros ms' H'. apply HQ. exact H'.
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; eauto.
Qed.
Lemma implM_post_evt'' : forall {St A} (c : M St A) s Q Q' ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') ->
  implM psegs c s Q' ms.
Proof.
  intros St A c s Q Q' ms H HQ. unfold implM in *. eapply impl_post_evt''; [exact H|].
  intros [|[a s']] ms' H'; cbn in *; [apply evt_done; exact I| apply HQ; exact H'].
Qed.

(** The code of fwrite, and fwrite's call of __towrite at the footprint [allF]: the build's [towrite_stmt]. *)
Lemma fwrite_code_P : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.Ubsan.s_fwrite_unlocked
  (P9CodeAnd13More.P2Code.fwrite_items Symbols.Ubsan.s___lockfile Symbols.Ubsan.s___fwritex
    Symbols.Ubsan.s___unlockfile).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Lemma towrite_zh_of : towrite_stmt ->
  P2.towrite_zh_g psegs Symbols.Ubsan.s___towrite Symbols.Ubsan.s___stdio_close Symbols.Ubsan.s___stdio_seek
    SymPlainAnd3More.SymPlain.allF.
Proof. intros TW. intros until tail. intros. apply SymPlainAnd3More.SymPlain.evt_evtF_allF. eapply TW; eassumption. Qed.

Import W_OrigUbsan_1a_generalAndF_printf_core_common_general2.W_OrigUbsan_1a_general.F_fwrite.
Theorem fwrite_diag_proof {St : Type} : @fwrite_diag_stmt St.
Proof.
  unfold fwrite_diag_stmt. intros until s. intros TW W0 SRC BYT LS -> -> -> ST LO GLO SP47 S47 SEPS1 SEPS2 SSP MI.
  destruct W0 as (flags & mode & e & wend & tail & FC & FL40 & WEND & HE).
  pose proof (land8_of_land40 _ FL40) as FL8.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite F_fmt_fp_lib.zb_length in BS.
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  unfold FWRITE_DEPTH, GLOBALS_TOP in *. unfold zlength in *.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  unfold stderr_fwrite. unfold zlength.
  replace (0 <? Z.of_nat (length s)) with true by (symmetry; apply Z.ltb_lt; lia).
  P2.fwx_bounds file_cells sp FC.
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
  eapply evt_cut.
  { apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
    eapply (P2.fwrite_head_g psegs Symbols.Ubsan.s_fwrite_unlocked Symbols.Ubsan.s___lockfile
      Symbols.Ubsan.s___unlockfile
      Symbols.Ubsan.s___fwritex Symbols.Ubsan.s___towrite Symbols.Ubsan.s_memcpy Symbols.Ubsan.s___stdio_close
      Symbols.Ubsan.s___stdio_seek (proj1 fwrite_code_P) (proj2 fwrite_code_P) (proj1 P11_facts_1a.fwritex_code_P)
      (proj2 P11_facts_1a.fwritex_code_P) SymPlainAnd3More.SymPlain.allF (towrite_zh_of TW)) with (lo := lo) (l :=
        Z.of_nat (length s));
      first [ P2.fwx_side | reflexivity | cbn; lia ]. }
  cbv beta. intros ms1 (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode1 & j8 & m1 &
    -> & FR1 & MU1
    & WM1 & MI1 & ST1 & FC1).
  assert (SRC1 : bytes_at psegs m1 S (to_bytes s)).
  { eapply (bytes_at_transport psegs _ m m1); [exact SRC | exact MU1
    | cbn; unfold to_bytes; rewrite ?length_map; lia]. }
  pose proof (rw_cells_transport psegs _ m m1 _ _ GOT MU1 WM1 ltac:(cbn; lia)) as GOT1.
  pose proof (rw_cells_transport psegs _ m m1 _ _ GUARD MU1 WM1 ltac:(cbn; lia)) as GUARD1.
  assert (FC1' : rw_cells psegs m1 RSTDERR (file_cells flags RSTDERR_BUF (RSTDERR_BUF + zlength (@nil Z)) RSTDERR_BUF
    F_STDIO_WRITE RSTDERR_BUF 0 2 mode1 0xffffffff tail)).
  { unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r. exact FC1. }
  clear FC1 GOT GUARD SRC.
  apply evt_done.
  eapply implM_post_evt''.
  { eapply (stdio_write_spec (St:=St)) with (lo := lo) (S := S) (canary := canary) (buf := []) (fd := 2);
      [ exact FC1'
      | apply bytes_at_nil; clear; lia
      | exact SRC1
      | reflexivity | reflexivity | reflexivity
      | right; reflexivity
      | rewrite ESP; exact ST1 | rewrite ESP; unfold STDIO_WRITE_DEPTH; clear - LO; lia | exact GLO
      | split; [exact GOT1 | exact GUARD1] | exact MI1
      | try (rewrite ?ESP; unfold got_ssp, ssp_guard, zlength; cbn [length Z.of_nat]; lia) .. ]. }
  cbv beta. intros [] st2 ms2 PO2.
  destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2
    & ->
    & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
  rewrite ESP in MU2, ST2. unfold STDIO_WRITE_DEPTH in MU2.
  pose proof (rw_cells_transport psegs _ m1 m2 _ _ FR1 MU2 WM2 ltac:(cbn; lia)) as FR2.
  unfold zlength in *. eapply evt_mono.
  { apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF). eapply
    (P2.fwrite_tail_g psegs Symbols.Ubsan.s_fwrite_unlocked Symbols.Ubsan.s___lockfile Symbols.Ubsan.s___unlockfile
      Symbols.Ubsan.s___fwritex (proj1 fwrite_code_P) (proj2 fwrite_code_P) SymPlainAnd3More.SymPlain.allF) with (lo :=
        lo);
      first [ P2.fwx_side | lia ]. }
  intros ms' (t0''' & t1''' & t2''' & a1''' & a2''' & a3''' & a4''' & a5''' & a6''' & a7''' & t3''' & t4''' & t5''' &
    t6'''
    & -> & ST3).
  unfold fwrite_diag_post. do 15 eexists. exists m2.
  split; [cbv delta [mkR]; reflexivity|].
  split. { apply (munch_trans _ m m1 m2); [exact MU1|].
           eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
  split. { eapply wmono_trans; [exact WM1 | exact WM2]. }
  split; [exact MI2|]. split; [exact ST3|].
  split.
  { exists flags, mode1, RSTDERR_BUF, RSTDERR_BUF, tail.
    split; [| split; [exact FL40 | split; [right; split; reflexivity | clear; lia]]].
    unfold file_cells. rewrite ?Z.add_0_r in FC2. exact FC2. }
  split; [exact SSP2 | reflexivity].
Qed.
End F_fwrite.

Module F_fwritex_stdout.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prelim
  StdioAnd5More.Stdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ZArithSel.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep
  SysStepAndMonadX.MonadX.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import StdioAnd5More.Monad.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.F_fmt_fp_lib.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.F_syscalls
  StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  F_printf_ifaceAnd5More.F_printf_iface
  F_printf_ifaceAnd5More.F_stdio_write
  C8_2_general3.F_stdout_write
  F_printf_ifaceAnd5More.F_stdout_write
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.StdioFiles
  F_printf_ifaceAnd5More.Stdio_kit.
Import F_printf_ifaceAnd5More.Stdio_kit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.PImg.
Import ITree.Exc.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma memcpy_callw : forall ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (Dst Src N : Z) (src junk : list byte),
  bytes_at psegs m Src src -> length src = Z.to_nat N -> rw_cells psegs m Dst [CB (Z.to_nat N) junk] ->
  (Src + N <= Dst \/ Dst + N <= Src)%Z -> (0 <= N < 2^64)%Z -> (0 <= Src < 2^64)%Z -> (0 <= Dst < 2^64)%Z
    -> mem_inv psegs m ->
  evt psegs (memcpy_postv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Dst Src N src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) (Z_to_bv 64 Src)
      (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Ubsan.s_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros BA LEN DC SEP HN HS HD MI.
  assert (ED : bv_unsigned (Z_to_bv 64 Dst) = Dst) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 Src) = Src) by (apply unsigned_lit; lia).
  assert (EN : bv_unsigned (Z_to_bv 64 N) = N) by (apply unsigned_lit; lia).
  eapply evt_mono. { eapply PlainUT.F_memcpy.memcpy_spec with (src := src)
    (junk := junk); rewrite ?ED, ?ES, ?EN; [exact BA | exact LEN | exact DC | exact SEP | exact MI]. }
  intros ms' P. unfold PlainUT.F_memcpy.memcpy_post, memcpy_postv in *. rewrite ED, ES, EN in P. exact P.
Qed.

Lemma memcpy_zh_P : P2.memcpy_zh_g psegs Symbols.Ubsan.s_memcpy (fun _ _ _ _ _ _ => True)
  SymPlainAnd3More.SymPlain.allF.
Proof.
  intros lo ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m q Dst Src N src
    junk
    BA LEN DC SEP HN HS HD MI HQ ST LQ SEPD _ _ _ _.
  apply SymPlainAnd3More.SymPlain.evt_evtF_allF. eapply evt_mono.
  { exact (memcpy_callw ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6
      F fc m Dst Src N src junk BA LEN DC SEP HN HS HD MI). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI'
    & DC' & BA').
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
  split; [exact WM|]. split; [exact MI'|].
  split; [eapply stk_transport_disjoint; [exact ST | exact MU | exact WM | cbn; split; [lia | exact I]]|].
  split; [exact DC' | exact BA'].
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells psegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at psegs m A p.
Proof. exact (P2.CB_prefix_bytes_at_g psegs). Qed.

Theorem fwritex_stdout_proof : fwritex_stdout_stmt.
Proof.
  unfold fwritex_stdout_stmt, out_stmt. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3 S47.
  destruct SINK as (ACT & flags & mode & tail & bufbytes & FC & FL104 & BUF & BUFP & BUFL).
  unfold OUT_DEPTH, GLOBALS_TOP, STDOUT_BUFSIZ in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite F_fmt_fp_lib.zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply F_fmt_fp_lib.zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  remember (get_so st) as so eqn:ESO.
  set (buf := so_buf so) in *.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LBB : length bufbytes = 1024%nat) by (destruct BUF as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  assert (LTB : length (to_bytes buf) = length buf) by (unfold to_bytes; apply length_map).
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec i 6) as [->|NE].
    - pose proof (f_equal (fun z => Z.testbit z 6) FL104) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
      change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 104 6) with true in T. exact T.
    - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
      destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
  assert (BUFB : bytes_at psegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.
  unfold stdout_fwritex, stdout_towrite.
  apply (implM_updso psegs get_so set_so). rewrite <- ESO, ACT.
  apply (implM_rdso psegs get_so). rewrite GS.
  set (st1 := set_so so st).
  assert (ESO1 : get_so st1 = so) by (unfold st1; apply GS).
  change (so_buf so) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
  destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  -
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply implM_evt.
    { apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
      eapply (P2.fwx_nofit_g psegs Symbols.Ubsan.s___fwritex Symbols.Ubsan.s___towrite Symbols.Ubsan.s_memcpy
        Symbols.Ubsan.s___stdio_close Symbols.Ubsan.s___stdio_seek (proj1 P11_facts_1a.fwritex_code_P)
        (proj2 P11_facts_1a.fwritex_code_P)) with (lo := lo);
        [exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia
        | destruct (so_first so); lia | destruct (so_first so); reflexivity | exact ST | lia | lia | exact MI | lia
        | P2.fwx_side | P2.fwx_side]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call psegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE) : word)
      with (Z_to_bv 64 (wfn_of (get_so st1)) : word) by (rewrite ESO1; reflexivity).
    eapply implM_mono.
    { eapply (stdout_writefn_spec get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail :=
      tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | rewrite <- AD_main_C_generalAnd6More.P2_general.P2.zb_to_bytes; exact SRC
        | reflexivity | reflexivity | reflexivity
        | exact ST1 | unfold STDOUT_WRITE_DEPTH; lia | unfold GLOBALS_TOP in *; lia
        | split; [exact GOT | exact GUARD] | exact MI1
        | lia | unfold zlength; lia
        | lia | unfold zlength in *; lia
        | right; unfold zlength; split; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2
      & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESO1 in FC2 |- *.
    pose proof (rw_cells_transport psegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport psegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [cbv delta [mkR]; reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    {
      unfold SINK_stdout. rewrite GS. split; [reflexivity|].
      exists flags, mode, tail, bufbytes.
      split; [unfold stdout_cells, wfn_of, lbf_of in FC2; cbn [so_after so_buf so_first so_lbf_nl] in FC2; exact FC2|].
      split; [exact FL104|]. split; [exact BUF2|]. split; [reflexivity|]. unfold zlength; cbn; lia. }
    split; [exact SSP2 | exact SRC2].
  - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.
    pose proof BUF as BUF0.
    apply (rw_cells_split_CB psegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite
      length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: {
      apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evt_mono.
      { apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
        eapply (P2.fwx_fit_plain_g psegs Symbols.Ubsan.s___fwritex Symbols.Ubsan.s___towrite Symbols.Ubsan.s_memcpy
          Symbols.Ubsan.s___stdio_close Symbols.Ubsan.s___stdio_seek (proj1 P11_facts_1a.fwritex_code_P)
          (proj2 P11_facts_1a.fwritex_code_P) SymPlainAnd3More.SymPlain.allF _ memcpy_zh_P ra sp gp tp t0 t1 t2 s0 s1
            a0)
          with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn
            (length buf) bufbytes);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity |
            try lia .. ];
          [exact ST | exact MI | P2.fwx_side ..]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
        & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { cbv delta [mkR]; reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      pose proof (rw_cells_transport psegs _ m m2 _ _ GOT MU2 WM2 ltac:(cbn; lia)) as GOT2.
      pose proof (rw_cells_transport psegs _ m m2 _ _ GUARD MU2 WM2 ltac:(cbn; lia)) as GUARD2.
      pose proof (rw_cells_transport psegs _ m m2 _ _ BUFa MU2 WM2 ltac:(cbn; lia)) as BUFa2.
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add,
          Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs);
          CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact
            J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag,
          firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity.
            }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
    rewrite ?LBF in FC.
    pose proof (AD_main_C_generalAnd6More.P2_general.P2.after_last_nl_range bs) as IR. unfold zlength in IR.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      assert (NL0 : after_last_nl bs = 0) by lia.
      apply implM_retb. apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      rewrite NL0. change (skipn (Z.to_nat 0) bs) with bs.
      eapply evt_mono.
      { apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
        eapply (P2.fwx_lbf_nonl_g psegs Symbols.Ubsan.s___fwritex Symbols.Ubsan.s___towrite Symbols.Ubsan.s_memcpy
          Symbols.Ubsan.s___stdio_close Symbols.Ubsan.s___stdio_seek (proj1 P11_facts_1a.fwritex_code_P)
        (proj2 P11_facts_1a.fwritex_code_P)
          SymPlainAnd3More.SymPlain.allF _ memcpy_zh_P) with (lo := lo) (cap := (1024 - length buf)%nat) (bs := bs) (S
            := S)
          (l := Z.of_nat (length bs)) (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024)
          (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes);
          first [ P2.fwx_side | reflexivity | lia ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
        & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { cbv delta [mkR]; reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      pose proof (rw_cells_transport psegs _ m m2 _ _ GOT MU2 WM2 ltac:(cbn; lia)) as GOT2.
      pose proof (rw_cells_transport psegs _ m m2 _ _ GUARD MU2 WM2 ltac:(cbn; lia)) as GUARD2.
      pose proof (rw_cells_transport psegs _ m m2 _ _ BUFa MU2 WM2 ltac:(cbn; lia)) as BUFa2.
      split.
      {
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add,
          Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs);
          CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact
            J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag,
          firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity.
            }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
    pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
    set (i := after_last_nl bs) in *.
    eapply (implM_evt psegs).
    { apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
      eapply (P2.fwx_lbf_nl_g psegs Symbols.Ubsan.s___fwritex Symbols.Ubsan.s___towrite Symbols.Ubsan.s_memcpy
        Symbols.Ubsan.s___stdio_close Symbols.Ubsan.s___stdio_seek (proj1 P11_facts_1a.fwritex_code_P)
        (proj2 P11_facts_1a.fwritex_code_P)
        SymPlainAnd3More.SymPlain.allF) with (lo := lo) (bs := bs) (S := S) (l := Z.of_nat (length bs)) (i := i) (Fp :=
          RSTDOUT)
        (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf));
        first [ P2.fwx_side | reflexivity | lia | destruct (so_first so); cbn; lia ]. }
    cbv beta. intros ms1 (j8 & m1 & -> & FR1 & MU1 & WM1 & MI1 & ST1).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear
      - RSP LO GLO; lia).
    transport_after_call psegs m m1 MU1 WM1.
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = i).
    { unfold zlength. rewrite length_firstn. lia. }
    replace (Z_to_bv 64 (if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE) : word)
      with (Z_to_bv 64 (wfn_of (get_so st1)) : word) by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at psegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
    { rewrite <- (firstn_skipn (Z.to_nat i) bs), AD_main_C_generalAnd6More.P2_general.P2.zb_app in SRC. exact (proj1
      (proj1 (bytes_at_app _ _ _ _
      _) SRC)). }
    eapply implM_bind.
    { eapply (stdout_writefn_spec get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail :=
      tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1, LBF; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | exact SRCa
        | reflexivity | reflexivity | rewrite LFI; reflexivity
        | rewrite ESP; exact ST1 | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | unfold GLOBALS_TOP in *;
          exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | cbn in RA0; clear - RA0; lia | clear - LFI BS IR; lia
        | rewrite ESP; clear - SPHI RSP; lia | clear - LFI BS IR S47; unfold zlength in *; lia
        | right; rewrite ESP; clear - LFI SEPS1 SEPS2 IR; split; lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 &
      WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
    apply implM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS. cbn [so_active so_buf so_lbf_nl so_first so_after].
    rewrite ?LFI.
    pose proof (rw_cells_transport psegs _ m1 m2 _ _ FR1 MU2 WM2 ltac:(cbn; clear - LO GLO RSP; lia)) as FR2.
    pose proof (rw_cells_transport psegs _ m1 m2 _ _ BUF0 MU2 WM2 ltac:(cbn; clear - GLO LO; lia)) as BUF2.
    assert (SRC2 : bytes_at psegs m2 S (zb bs)).
    { eapply (bytes_at_transport psegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO;
      lia]. }
    assert (SRCk : bytes_at psegs m2 (S + i) (zb (skipn (Z.to_nat i) bs))).
    { pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), AD_main_C_generalAnd6More.P2_general.P2.zb_app in
      X.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite F_fmt_fp_lib.zb_length, length_firstn in
        X.
      replace (S + i) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by lia. exact X. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength
      length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    eapply evt_mono.
    { apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
      eapply (P2.fwx_lbf_flushed_g psegs Symbols.Ubsan.s___fwritex Symbols.Ubsan.s___towrite Symbols.Ubsan.s_memcpy
        Symbols.Ubsan.s___stdio_close Symbols.Ubsan.s___stdio_seek (proj1 P11_facts_1a.fwritex_code_P)
        (proj2 P11_facts_1a.fwritex_code_P)
        SymPlainAnd3More.SymPlain.allF _ memcpy_zh_P) with (lo := lo) (cap := 1024%nat) (bs := bs) (S := S) (l :=
          Z.of_nat (length bs))
        (i := i) (m := m2) (Fp := RSTDOUT) (wpos := RSTDOUT_BUF) (junk := bufbytes);
        first [ P2.fwx_side | reflexivity | lia ]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3
      & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
    unfold out_post, SR. do 16 eexists.
    split. { cbv delta [mkR]; reflexivity. }
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - apply (munch_trans _ m1 m2 m3).
               + eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia.
               + eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    assert (SRC3f : bytes_at psegs m3 S (zb bs)).
    { eapply (bytes_at_transport psegs _ m2 m3); [exact SRC2 | exact MU3
      | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO IR CI' CMP' LZ; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    pose proof (rw_cells_transport psegs _ m2 m3 _ _ GOT2 MU3 WM3 ltac:(cbn; clear - GLO LO; lia)) as GOT3.
    pose proof (rw_cells_transport psegs _ m2 m3 _ _ GUARD2 MU3 WM3 ltac:(cbn; clear - GLO LO; lia)) as GUARD3.
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (RSTDOUT_BUF + Z.of_nat (length bs - Z.to_nat i)) with (RSTDOUT_BUF + (Z.of_nat (length bs) - i))
                 by (clear - IR CI'; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells psegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat
        i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs)))
        bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with
          1024%nat in J
          by (rewrite F_fmt_fp_lib.zb_length, length_skipn; clear - IR CI' CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (F_fmt_fp_lib.zb_length (skipn
        (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ IR CI'; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
End F_fwritex_stdout.

Module RF_main.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image
  MachineStepsAndNumberGoals.ZBridge
  SysStepAndMonadX.SysStep
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Arr
  MemAnd3More.FP
  SysStepAndMonadX.MonadX.
Import SFW1_lemmasAnd2More.DrvAgree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.Startup_kit
  SharedWalkLemmas.STRW_tac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.F_fmt_fp_lib
  Printf_piecesAnd4More.Printf_fmts.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.PImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.F_syscalls
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.StdioFiles
  StartupAndRF_mm_syscalls.Startup
  ExitAnd2More.Exit
  F_printf_ifaceAnd5More.F_printf_iface
  F_printf_ifaceAnd5More.Stdio_iface
  F_printf_ifaceAnd5More.Stdio_kit.
Import Malloc_ifaceAnd2More.MallocBlocks
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.MallocTree
  Malloc_ifaceAnd2More.MallocHINV
  Malloc_ifaceAnd2More.Malloc_iface.
Import RMallocRepAnd2More.RMallocRep
  RMallocRepAnd2More.RMallocTree
  RF_ntf_EAnd4More.RMalloc_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.Harness_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT.RDriver_iface
  RMallocKit_A3And2More.RDriver_facts
  RDriver_kitAnd2More.RDriver_kit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prelim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.STree
  MallocAnd3More.Malloc
  StdioAnd5More.Monad
  StdioAnd5More.Stdio
  StdioAnd5More.Driver
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Section Main.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Hypothesis TOW : towrite_stmt.
  Hypothesis TRUN : ptarget_run_stmt.
  Theorem plain_main_proof : pmain_stmt.
  Proof using rc rl MALLOC FREE FPR FWX SWF FWR TOW TRUN.
    refine (P12tM.mp_cw psegs Rec_Ubsan.rec Symbols.Ubsan.Seg.text
             Symbols.Ubsan.Seg.rw (Symbols.Ubsan.Seg.data)
             (Symbols.Ubsan.Seg.top - (Symbols.Ubsan.Seg.data)) Symbols.Ubsan.Seg.top 6144513 p_init_pc
             p_phdrs A_FMT_usage (Symbols.Ubsan.Sec.s_rodata + 0x26a) (Symbols.Ubsan.Sec.s_rodata + 0xd0)
             A_FMT_read_error A_FMT_too_big (Symbols.Ubsan.Sec.s_rodata + 0x88) A_FMT_cannot_open MALLOC FREE
             fwritex_stderr_stmt stdio_write_flush_stmt towrite_stmt FWX SWF TOW _ _ diag_args _ _ _ _ TRUN
             UbsanDriver.RF_target_run.L_target_run.mc eq_refl eq_refl eq_refl eq_refl eq_refl stderr_wfile_file
             stderr_wfile0_file read_ret read_post eq_refl eq_refl read_spec close_ret close_errno close_post eq_refl
             close_spec open_ret open_errno _ eq_refl eq_refl open_spec (@implM_of_enode) ptarget_alloc_init_spec
             ptarget_alloc_count_spec _ eq_refl heap_init rauxv_ok_init stage_init trun_cells0_init dso_cell_init
             stderr_file0_init rclient_write_ok
             UbsanDriver.RF_target_run.L_target_run.kwa UbsanDriver.RF_target_run.L_target_run.kws
               UbsanDriver.RF_target_run.L_target_run.kwb
             RMallocKit_A2And2More.RMalloc_ifaceP.RHEAP_frame_proof
               RMallocKit_A2And2More.RMalloc_ifaceP.RHEAP_block_range_proof
             RMallocKit_A2And2More.RMalloc_ifaceP.RHEAP_blocks_nodup_proof
               RMalloc_ifaceP_facts4.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof
               RHEAP_ssp
             RHEAP_libc_head rauxv_ok_frame lb_remove_head lb_remove_second
             ltac:(apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity)
             ltac:(apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity)
             ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) UbsanDriver.RF_target_run.L_target_run.aln
             UbsanDriver.RF_target_run.L_target_run.ordh).
    - exact FPR.
    - exact FWR.
  Qed.
End Main.
End CANSEC1.
End RF_main.
