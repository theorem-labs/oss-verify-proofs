(* SPDX-License-Identifier: MIT *)
(** * asan_halts.PlainOkrTraces: every exit of the plain build's run has status 0 or 2

    On a valid entry and input, every trace of the plain build's run (the unfiltered run at [source_alloc_limit])
    that ends in an exit carries status 0 or 2.  The halting walk of [plain_halts_any_exit]
    ([MrP7.S7MainHs.s7_realizes_spec_hs], at the library contract [I7S.S_TopI.zlib_contract_S7]) realizes [Spec.spec]
    from the run's first configuration, so every trace of the run is a trace of [Spec.spec]
    ([ShapeAlg.realizes_obs_iff]), and [plain_halts.OkrEnds.okr_spec_ends_in] says every exit of [Spec.spec] has
    status 0 or 2.  The ASan and ASan+UBSan halting proofs use this through their trace equivalence with the plain
    run. *)
From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_zlib_uncompress2_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit Require Import ShapeAlg Spec ShapeHalts SpecHalts S7LibStmt.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.MrP7 Require S7MainHs.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit Require Import RunCtx.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit Require I7S.S_TopI.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts Require Import OkrEnds.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Theorem plain_traces_okr : forall en inp,
  valid_entry (mkImage Src_zlib_zlib_uncompress2_fuzzer_repro.M.loaded_segments Src_zlib_zlib_uncompress2_fuzzer_repro.M.init_pc Src_zlib_zlib_uncompress2_fuzzer_repro.M.phdrs) en inp ->
  valid_input inp ->
  forall tr code fs,
    bh_traces (run (mkImage Src_zlib_zlib_uncompress2_fuzzer_repro.M.loaded_segments Src_zlib_zlib_uncompress2_fuzzer_repro.M.init_pc Src_zlib_zlib_uncompress2_fuzzer_repro.M.phdrs)
                   source_alloc_limit en inp) (tr ++ [ExitEv code fs]) ->
    In code OSSVerify.Core.Shapes.Exits.ok_or_refused.
Proof.
  intros [sp brk mb draw] inp Hen Hvalid tr code fs Htr.
  pose proof (valid_input_va_size _ Hvalid) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb Hfits]]]. destruct Hvalid as [Hargv [Henvp [Hfs Hrest]]].
  assert (Hvl : valid_launch inp) by (decompose [and] Hrest; assumption).
  assert (Hcr : in_channel_reader inp = true) by (decompose [and] Hrest; assumption).
  pose proof (S7MainHs.s7_realizes_spec_hs
                (@OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.I7S.S_TopI.zlib_contract_S7)
                sp brk mb draw inp Hsp Hbrk Hargv Henvp Hfs Hvl (proj2 Hfits) Hcr) as Hrz.
  destruct (okr_spec_ends_in (in_argv inp) (in_fs inp)) as [HE _].
  apply (HE tr code fs).
  apply (proj1 (realizes_obs_iff _ _ _ Hrz (tr ++ [ExitEv code fs]))).
  exact Htr.
Qed.
