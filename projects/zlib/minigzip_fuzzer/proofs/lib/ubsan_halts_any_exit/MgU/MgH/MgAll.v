(** * MgU.MgH.MgAll — minigzip H-ubsan U6 (       , 2026-11-04): MgH/MgAll at the UBSan image MU.  MgU's [top_ok]
    with every stdio callee hypothesis discharged by its bridge (the MU copies of MgBridges 1-4, which build unchanged
    at MU), and its group (B) callee hypotheses taken from ONE record, MgU/MgH/MgUPrem's [u6_prem].  What stays a
    hypothesis, as in the plain file:        's msg_short for the write and the read handle ([HMSw], [HMSr]), and the gz
    model's [vsnprintf] / [gfuel] parameters.  NEW (hand-written: the plain file's term with the record's fields in
    front). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgTop MgBridges MgBridges2 MgBridges3 MgBridges4 MgUPrem.

Section All.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable UP : u6_prem CE__ RN__.

Definition top_all vsnprintf gfuel HMSw HMSr :=
  @top_ok _ _ (@up_strlen _ _ UP) (@up_gzopen _ _ UP) (@up_gzopen_ro _ _ UP) (@up_zrd_keep _ _ UP)
    (@up_zri_keep _ _ UP) (@up_zrdE_keep _ _ UP) (up_gzwrite_of UP) (@up_gzclose_wr _ _ UP) (@up_gzerror_w _ _ UP)
    (@up_gzerror_wfin _ _ UP) (@up_gzclose_rd _ _ UP) (@up_gzread _ _ UP) (@up_gzerror_r _ _ UP)
    vsnprintf gfuel _ _ _ _ _ _ _ _ _ _ _ _ _
    mgc_errorS_ok mgc_fwriteL_ok mgc_fclose_wL_ok mgc_fread_ok mgc_ferror_ok mgc_fclose_r_ok rf_agree_C
    mgc_snprintf_ss_ok mgc_snprintf_s_ok mgc_strcmp_ok mgc_fopen_r_ok mgc_fopen_w_ok mgc_fopen_w_ro_ok mgc_perror_ok
    mgc_cant_gzopen_ok mgc_unlink_ok mgc_bcmp_ok HMSw HMSr.

End All.
