(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.sysfail_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require CountImages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require PlainModel FrozenImages.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top.UbsanImplementation
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top.HaltsNcU
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top.ClosedArmsU44.

Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHeadU
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteBufU
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteDirectU.

Section Ubsan.
  Let write : forall rc, @ClosedArmsU44.write_U_stmt rc :=
    fun rc => @WriteHeadU.gz_write_headU rc (@WriteBufU.gz_write_bufU rc) (@WriteDirectU.gz_write_dirU rc).
  Let machine := UbsanImplementation.ubsan_impl_from_gzwrite write.

  Theorem ubsan_halts : Statements.ubsan_halts.
  Proof.
    intros en inp valid input noncount _.
    eapply (HaltsNcU.ubsan_halts_nc_of_impl machine); [apply Z.leb_le; reflexivity|exact valid|exact input|exact noncount].
  Qed.

  Definition both_exit_sets := CountImages.ubsan_counting_and_any_exit machine.
  Definition ubsan_halts_counting : Statements.ubsan_halts_counting := proj1 both_exit_sets.
  Definition ubsan_halts_any_exit : Statements.ubsan_halts_any_exit := proj2 both_exit_sets.

  Theorem ubsan_agrees : Statements.ubsan_agrees.
  Proof.
    unfold Statements.ubsan_agrees. rewrite Shapes.agrees_in_is_lps, FrozenImages.image_plain, FrozenImages.image_ubsan.
    exact (PlainModel.ubsan_agreement_from_impl machine).
  Qed.
End Ubsan.
