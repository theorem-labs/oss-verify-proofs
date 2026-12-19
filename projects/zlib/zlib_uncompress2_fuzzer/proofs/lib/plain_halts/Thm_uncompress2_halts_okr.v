(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: theorem halts_plain of projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/plain_halts_any_exit/Thm_uncompress2_halts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, as halts_plain_okr: the exit set Exits.ok_or_refused in place of AnyExit.codes, the library contract I7S.S_TopI.zlib_contract_S7 in place of the section variable CS, and OkrEnds.okr_spec_ends_in in place of spec_ends_in. *)
(** * plain_halts.Thm_uncompress2_halts_okr: the plain build halts with status 0 or 2 (may-fail configuration)

    The proof of [plain_halts_any_exit.Thm_uncompress2_halts.halts_plain] with the exit set [Exits.ok_or_refused]
    in place of [AnyExit.codes], at the library contract for every run [I7S.S_TopI.zlib_contract_S7]: the same walk
    ([S7MainHs.s7_realizes_spec_hs]) realizes the same specification, and [OkrEnds.okr_spec_ends_in] shows that
    every end of it exits with status 0 or 2. *)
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

Theorem halts_plain_okr :
  halts_allowed_T_scfg may_fail_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Src_zlib_zlib_uncompress2_fuzzer_repro.M.loaded_segments Src_zlib_zlib_uncompress2_fuzzer_repro.M.init_pc Src_zlib_zlib_uncompress2_fuzzer_repro.M.phdrs).
Proof.
  intros [sp brk mb draw] inp Hen Hvalid.
  apply (proj2 (must_exit_in_scfg_may_fail _ _ _ _ _)). cbn [must_exit_in].
  pose proof (valid_input_va_size _ Hvalid) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb Hfits]]]. destruct Hvalid as [Hargv [Henvp [Hfs Hrest]]].
  apply (realizes_must_exit_init _ OSSVerify.Core.Shapes.Exits.ok_or_refused _ (spec (in_argv inp) (in_fs inp))).
  - (* the launch premises, as in [plain_halts_any_exit.Thm_uncompress2_halts.halts_plain] *)
    assert (Hvl : valid_launch inp) by (decompose [and] Hrest; assumption).
    assert (Hcr : in_channel_reader inp = true) by (decompose [and] Hrest; assumption).
    exact (S7MainHs.s7_realizes_spec_hs
             (@OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.plain_halts_any_exit.I7S.S_TopI.zlib_contract_S7)
             sp brk mb draw inp Hsp Hbrk Hargv Henvp Hfs Hvl (proj2 Hfits) Hcr).
  - apply okr_spec_ends_in.
  - reflexivity.
Qed.
