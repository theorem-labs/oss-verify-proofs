(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/ubsan_halts_any_exit/Thm_uncompress_halts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; only its section variable CU and its theorem halts_ubsan, as halts_ubsan_okr, with the exit set Exits.ok_or_refused in place of AnyExit.codes and the end lemma of OkrEnds.v. *)
(** * ubsan_halts.Thm_uncompress_halts_okr: the UBSan build halts with status 0 or 2 (may-fail configuration)

    The proof of [ubsan_halts_any_exit.Thm_uncompress_halts.halts_ubsan] with the exit set [Exits.ok_or_refused]
    in place of [AnyExit.codes]: the same walk ([U9LMainHs.u9_realizes_spec_hs]) realizes the same specification,
    and [OkrEnds.okr_spec_ends_in] shows that every end of it exits with status 0 or 2.  As there, the library
    contract is a section variable, discharged in [Thm_halts_ubsan_fo_okr]. *)
From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_halts_any_exit Require Import ShapeAlg Spec ShapeHalts SpecHalts S9LibStmt U9LibStmt.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_halts_any_exit.MrP9 Require U9LMainHs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_halts_any_exit Require Import RunCtx.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_halts Require Import OkrEnds.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ZC.
Variable CU : forall RCx : RunCtx, @zlib_u2_contract_U9 RCx.  (* the library contract for every run *)

Theorem halts_ubsan_okr :
  halts_allowed_T_scfg may_fail_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_zlib_uncompress_fuzzer_ubsan.M.loaded_segments Tgt_zlib_uncompress_fuzzer_ubsan.M.init_pc Tgt_zlib_uncompress_fuzzer_ubsan.M.phdrs).
Proof.
  intros [sp brk mb draw] inp Hen Hvalid.
  apply (proj2 (must_exit_in_scfg_may_fail _ _ _ _ _)). cbn [must_exit_in].
  pose proof (valid_input_va_size _ Hvalid) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb Hfits]]]. destruct Hvalid as [Hargv [Henvp [Hfs Hrest]]].
  apply (realizes_must_exit_init _ OSSVerify.Core.Shapes.Exits.ok_or_refused _ (spec (in_argv inp) (in_fs inp))).
  - (* the launch premises, as in [ubsan_halts_any_exit.Thm_uncompress_halts.halts_ubsan] *)
    assert (Hvl : valid_launch inp) by (decompose [and] Hrest; assumption).
    assert (Hcr : in_channel_reader inp = true) by (decompose [and] Hrest; assumption).
    exact (U9LMainHs.u9_realizes_spec_hs CU sp brk mb draw inp Hsp Hbrk Hargv Henvp Hfs Hvl (proj2 Hfits) Hcr).
  - apply okr_spec_ends_in.
  - reflexivity.
Qed.

End ZC.
