(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADslRanges AciCellsSA.
Import ListNotations.
Open Scope Z_scope.

#[local] Ltac try_row L :=
  lazymatch L with
  | ?x :: ?T =>
      first [ solve [ exists x; split;
                      [ unfold drv_img_ranges; repeat first [ left; reflexivity | right ]
                      | vm_compute; split; discriminate ] ]
            | try_row T ]
  end.
#[local] Ltac cell_tac :=
  unfold cell_in; let L := eval unfold drv_img_ranges in drv_img_ranges in try_row L.

 
Lemma cell_sc_ioSA : cell_in drv_img_ranges AddrAS.d_sc_io AddrAS.dz_sc_io.
Proof. cell_tac. Qed.
Lemma cell_sc_fileSA : cell_in drv_img_ranges AddrAS.d_sc_file AddrAS.dz_sc_file.
Proof. cell_tac. Qed.
Lemma cell_sc_astrSA : cell_in drv_img_ranges AddrAS.d_sc_astr AddrAS.dz_sc_astr.
Proof. cell_tac. Qed.
Lemma cell_ser_winSA : cell_in drv_img_ranges AddrAS.d_ser_win AddrAS.dz_ser_win.
Proof. cell_tac. Qed.

 
Lemma cell_stdout_regionSA :
  cell_in drv_img_ranges AddrAS.d_ofl_lock (addr! (AddrAS.d_stdout__buf + 0x428) - AddrAS.d_ofl_lock).
Proof. cell_tac. Qed.

 
Lemma cell_stack_guardSA : cell_in drv_img_ranges AddrAS.d___stack_chk_guard 8.
Proof. cell_tac. Qed.

 
Lemma cell_img_headSA :
  cell_in drv_img_ranges AddrAS.img_lo (addr! (AddrAS.seg1_lo + 0x1000) - AddrAS.img_lo).
Proof. cell_tac. Qed.

 
Lemma cell_dslcSA :
  cell_in drv_img_ranges ArmStmtSA.A_DSLC_LO (ArmStmtSA.A_DSLC_HI - ArmStmtSA.A_DSLC_LO).
Proof. cell_tac. Qed.

 
Lemma cell_stdout_fileSA : cell_in drv_img_ranges StdioFilesA.RSTDOUT 232.
Proof. cell_tac. Qed.
Lemma cell_stdout_bufSA : cell_in drv_img_ranges StdioFilesA.RSTDOUT_BUF 1024.
Proof. cell_tac. Qed.
