(* SPDX-License-Identifier: MIT *)
(** * asan_halts.PlainOkrObs: every exit the plain build can be observed to make has status 0 or 2

    From a valid entry and a valid input, every trace of the plain build that ends in an exit event, at the
    shipped budget [source_alloc_limit] and with nothing filtered ([Run.obs_trace], the may-fail run), exits with
    a status in [Exits.ok_or_refused].  The walk of [plain_halts_any_exit] ([S8MainHs.s8_realizes_spec_hs])
    realizes [Spec.spec] from the run's initial configuration, so the observable traces ARE the traces of
    [Spec.spec] ([ShapeAlg.realizes_obs_iff]), and [plain_halts.OkrEnds.okr_spec_ends_in] shows that every end
    of [Spec.spec] exits with status 0 or 2.  The launch premises are read off [valid_entry] / [valid_input]
    as in [plain_halts_any_exit.Thm_uncompress3_halts.halts_plain]. *)
From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_zlib_uncompress3_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit Require Import ShapeAlg Spec ShapeHalts SpecHalts S8LibStmt.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit.MrP8 Require S8MainHs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit Require I8S.S_TopI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts Require Import OkrEnds.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Theorem plain_obs_exit_okr : forall (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage Src_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments
                       Src_zlib_zlib_uncompress3_fuzzer_repro.M.init_pc
                       Src_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs) en inp ->
  valid_input inp ->
  forall tr code fs,
    obs_trace (run_segments Src_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments Src_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments inp (en_sp en) (en_mmap_base en))
         Src_zlib_zlib_uncompress3_fuzzer_repro.M.init_pc Src_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) source_alloc_limit inp)
      (tr ++ [ExitEv code fs]) ->
    In code OSSVerify.Core.Shapes.Exits.ok_or_refused.
Proof.
  intros [sp brk mb draw] inp Hen Hvalid tr code fs Hobs.
  cbn [en_sp en_brk en_mmap_base en_draw] in Hobs.
  pose proof (valid_input_va_size _ Hvalid) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb Hfits]]]. destruct Hvalid as [Hargv [Henvp [Hfs Hrest]]].
  assert (Hvl : valid_launch inp) by (decompose [and] Hrest; assumption).
  assert (Hcr : in_channel_reader inp = true) by (decompose [and] Hrest; assumption).
  pose proof (S8MainHs.s8_realizes_spec_hs
                (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.plain_halts_any_exit.I8S.S_TopI.zlib_contract_S8)
                sp brk mb draw inp Hsp Hbrk Hargv Henvp Hfs Hvl (proj2 Hfits) Hcr) as HR.
  pose proof (proj1 (realizes_obs_iff _ _ _ HR (tr ++ [ExitEv code fs])) Hobs) as Hspec.
  exact (proj1 (okr_spec_ends_in (in_argv inp) (in_fs inp)) tr code fs Hspec).
Qed.
