(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ADslRanges AciCellsSAU.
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

 
Lemma cell_sc_ioSAU : cell_in drv_img_ranges AddrAUS.d_sc_io AddrAUS.dz_sc_io.
Proof. cell_tac. Qed.
Lemma cell_sc_fileSAU : cell_in drv_img_ranges AddrAUS.d_sc_file AddrAUS.dz_sc_file.
Proof. cell_tac. Qed.
Lemma cell_sc_astrSAU : cell_in drv_img_ranges AddrAUS.d_sc_astr AddrAUS.dz_sc_astr.
Proof. cell_tac. Qed.
Lemma cell_ser_winSAU : cell_in drv_img_ranges AddrAUS.d_ser_win AddrAUS.dz_ser_win.
Proof. cell_tac. Qed.

 
Lemma cell_stdout_regionSAU :
  cell_in drv_img_ranges AddrAUS.d_ofl_lock (addr! (AddrAUS.d_stdout__buf + 0x428) - AddrAUS.d_ofl_lock).
Proof. cell_tac. Qed.

 
Lemma cell_stack_guardSAU : cell_in drv_img_ranges AddrAUS.d___stack_chk_guard 8.
Proof. cell_tac. Qed.

 
Lemma cell_img_headSAU :
  cell_in drv_img_ranges AddrAUS.img_lo (addr! (AddrAUS.seg1_lo + 0x1000) - AddrAUS.img_lo).
Proof. cell_tac. Qed.

 
Lemma cell_dslcSAU :
  cell_in drv_img_ranges ArmStmtSAU.A_DSLC_LO (ArmStmtSAU.A_DSLC_HI - ArmStmtSAU.A_DSLC_LO).
Proof. cell_tac. Qed.

 
Lemma cell_stdout_fileSAU : cell_in drv_img_ranges StdioFilesA.RSTDOUT 232.
Proof. cell_tac. Qed.
Lemma cell_stdout_bufSAU : cell_in drv_img_ranges StdioFilesA.RSTDOUT_BUF 1024.
Proof. cell_tac. Qed.
