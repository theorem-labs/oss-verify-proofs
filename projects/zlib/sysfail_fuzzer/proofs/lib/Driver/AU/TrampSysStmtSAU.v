(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.

Definition sys_cells := TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent.

Definition tramp_sys_lseekSAU_stmt :=
  TrampSysStmtF.tramp_sys_lseek_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi AddrAUS.f_tramp_sys_lseek.
Definition tramp_sys_closeSAU_stmt :=
  TrampSysStmtF.tramp_sys_close_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi AddrAUS.f_tramp_sys_close.
Definition tramp_sys_fcntlSAU_stmt :=
  TrampSysStmtF.tramp_sys_fcntl_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi AddrAUS.f_tramp_sys_fcntl.
Definition tramp_sysm_callsSAU_stmt :=
  TrampSysStmtF.tramp_sysm_calls_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi AddrAUS.f_tramp_sysm_calls.
Definition tramp_sysm_file_sizeSAU_stmt :=
  TrampSysStmtF.tramp_sysm_file_size_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi
    AddrAUS.f_tramp_sysm_file_size.
Definition tramp_sysm_file_presentSAU_stmt :=
  TrampSysStmtF.tramp_sysm_file_present_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi
    AddrAUS.f_tramp_sysm_file_present.
Definition tramp_sysm_file_digestSAU_stmt :=
  TrampSysStmtF.tramp_sysm_file_digest_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi
    AddrAUS.f_tramp_sysm_file_digest.
Definition tramp_sysm_closeSAU_stmt :=
  TrampSysStmtF.tramp_sysm_close_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi AddrAUS.f_tramp_sysm_close.
Definition tramp_sysm_nfdsSAU_stmt :=
  TrampSysStmtF.tramp_sysm_nfds_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi AddrAUS.f_tramp_sysm_nfds.
Definition tramp_sysm_fd_infoSAU_stmt :=
  TrampSysStmtF.tramp_sysm_fd_info_stmtF psegsAUS AddrAUS.d_fabsent AddrAUS.img_lo AddrAUS.img_hi AddrAUS.f_tramp_sysm_fd_info.
