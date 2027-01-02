(** * MgH.MgAll — minigzip S2 (       , 2026-11-03): MgTop's [top_ok] with every callee hypothesis discharged by its
    bridge (MgBridges2, MgBridges3, MgBridges4).  The stacks, the read FILE ([rfC]), errno ([errno_isC]) and strerror
    ([gm_strerrorW]) are the ones the bridges fix.  What stays a hypothesis:        's msg_short for the write and the
    read handle ([HMSw], [HMSr]; route (a'), TL 17:19Z), and the gz model's [vsnprintf] / [gfuel] parameters. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgTop MgBridges MgBridges2 MgBridges3 MgBridges4.

Section All.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition top_all vsnprintf gfuel HMSw HMSr :=
  @top_ok _ _ vsnprintf gfuel _ _ _ _ _ _ _ _ _ _ _ _ _
    mgc_errorS_ok mgc_fwriteL_ok mgc_fclose_wL_ok mgc_fread_ok mgc_ferror_ok mgc_fclose_r_ok rf_agree_C
    mgc_snprintf_ss_ok mgc_snprintf_s_ok mgc_strcmp_ok mgc_fopen_r_ok mgc_fopen_w_ok mgc_fopen_w_ro_ok mgc_perror_ok
    mgc_cant_gzopen_ok mgc_unlink_ok mgc_bcmp_ok HMSw HMSr.

End All.
