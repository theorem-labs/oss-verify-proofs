(* SPDX-License-Identifier: MIT *)
(** * ubsan_halts_any_exit.Thm_uncompress3_halts_ubsan: the UBSan build halts under [alloc_forced_cfg]

    The UBSan walk of ubsan_agrees_alloc_forced_only at the single-binary budget ([MrP8/U8LMainHs], the walk of
    [MrP8/U8MainHs] with its [LIM] at [source_alloc_limit], as zlib_uncompress2_fuzzer's U7L files are of its U7
    files) realizes that library's specification under [alloc_forced_cfg]; [ShapeHaltsU.realizes_must_exit_init]
    turns that into [must_exit_in_at_cfg alloc_forced_cfg], and [SpecHaltsU.u_spec_ends_in] gives the exit set: any
    set holding 0 and 2.  No budget premise. *)
From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_zlib_uncompress3_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ShapeAlg Spec U8LibStmt.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.MrP8 Require U8LMainHs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_halts_any_exit Require Import ShapeHaltsU SpecHaltsU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition img_ubsan : Image :=
  mkImage Tgt_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments Tgt_zlib_uncompress3_fuzzer_ubsan.M.init_pc
          Tgt_zlib_uncompress3_fuzzer_ubsan.M.phdrs.

Section ZC.
Variable CU : forall RCx : RunCtx, @zlib_u2_contract_U8 RCx.  (* the library contract for every run *)

Theorem halts_ubsan_core_in : forall S, In (exit_code 0) S -> In (exit_code 2) S ->
  halts_core alloc_forced_cfg source_alloc_limit S img_ubsan.
Proof.
  intros S H0 H2 [sp brk mb draw] inp Hen Hvalid.
  cbn [must_exit_in_scfg].
  pose proof (valid_input_va_size _ Hvalid) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb Hfits]]]. destruct Hvalid as [Hargv [Henvp [Hfs Hrest]]].
  apply (realizes_must_exit_init _ S _ (spec (in_argv inp) (in_fs inp))).
  - (* the launch premises, as in Thm_uncompress3_ubsan_mr.thm_of_lib *)
    assert (Hvl : valid_launch inp) by (decompose [and] Hrest; assumption).
    assert (Hcr : in_channel_reader inp = true) by (decompose [and] Hrest; assumption).
    exact (U8LMainHs.u8_realizes_spec_hs CU sp brk mb draw inp Hsp Hbrk Hargv Henvp Hfs Hvl (proj2 Hfits) Hcr).
  - exact (u_spec_ends_in S H0 H2 (in_argv inp) (in_fs inp)).
  - reflexivity.
Qed.

End ZC.
