(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.

Definition sys_cells := TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent.

Definition tramp_sys_lseekSA_stmt :=
  TrampSysStmtF.tramp_sys_lseek_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sys_lseek.
Definition tramp_sys_closeSA_stmt :=
  TrampSysStmtF.tramp_sys_close_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sys_close.
Definition tramp_sys_fcntlSA_stmt :=
  TrampSysStmtF.tramp_sys_fcntl_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sys_fcntl.
Definition tramp_sysm_callsSA_stmt :=
  TrampSysStmtF.tramp_sysm_calls_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sysm_calls.
Definition tramp_sysm_file_sizeSA_stmt :=
  TrampSysStmtF.tramp_sysm_file_size_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sysm_file_size.
Definition tramp_sysm_file_presentSA_stmt :=
  TrampSysStmtF.tramp_sysm_file_present_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi
    AddrAS.f_tramp_sysm_file_present.
Definition tramp_sysm_file_digestSA_stmt :=
  TrampSysStmtF.tramp_sysm_file_digest_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi
    AddrAS.f_tramp_sysm_file_digest.
Definition tramp_sysm_closeSA_stmt :=
  TrampSysStmtF.tramp_sysm_close_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sysm_close.
Definition tramp_sysm_nfdsSA_stmt :=
  TrampSysStmtF.tramp_sysm_nfds_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sysm_nfds.
Definition tramp_sysm_fd_infoSA_stmt :=
  TrampSysStmtF.tramp_sysm_fd_info_stmtF psegsAS AddrAS.d_fabsent AddrAS.img_lo AddrAS.img_hi AddrAS.f_tramp_sysm_fd_info.
