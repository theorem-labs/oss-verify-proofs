(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.

Definition sys_cells := TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent.

Definition tramp_sys_writeSU_stmt := TrampSysStmt.tramp_sys_write_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_write.
Definition tramp_sys_readSU_stmt := TrampSysStmt.tramp_sys_read_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_read.
Definition tramp_sys_lseekSU_stmt := TrampSysStmt.tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek.
Definition tramp_sys_openSU_stmt := TrampSysStmt.tramp_sys_open_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_open.
Definition tramp_sys_closeSU_stmt := TrampSysStmt.tramp_sys_close_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_close.
Definition tramp_sys_fcntlSU_stmt := TrampSysStmt.tramp_sys_fcntl_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_fcntl.
Definition tramp_sysm_resetSU_stmt := TrampSysStmt.tramp_sysm_reset_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_reset.
Definition tramp_sysm_planSU_stmt := TrampSysStmt.tramp_sysm_plan_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_plan.
Definition tramp_sysm_callsSU_stmt := TrampSysStmt.tramp_sysm_calls_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_calls.
Definition tramp_sysm_file_setSU_stmt :=
  TrampSysStmt.tramp_sysm_file_set_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_file_set.
Definition tramp_sysm_file_getSU_stmt :=
  TrampSysStmt.tramp_sysm_file_get_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_file_get.
Definition tramp_sysm_file_sizeSU_stmt :=
  TrampSysStmt.tramp_sysm_file_size_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_file_size.
Definition tramp_sysm_file_presentSU_stmt :=
  TrampSysStmt.tramp_sysm_file_present_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_file_present.
Definition tramp_sysm_file_digestSU_stmt :=
  TrampSysStmt.tramp_sysm_file_digest_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_file_digest.
Definition tramp_sysm_unlinkSU_stmt := TrampSysStmt.tramp_sysm_unlink_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_unlink.
Definition tramp_sysm_openSU_stmt := TrampSysStmt.tramp_sysm_open_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_open.
Definition tramp_sysm_closeSU_stmt := TrampSysStmt.tramp_sysm_close_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_close.
Definition tramp_sysm_nfdsSU_stmt := TrampSysStmt.tramp_sysm_nfds_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_nfds.
Definition tramp_sysm_fd_infoSU_stmt := TrampSysStmt.tramp_sysm_fd_info_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sysm_fd_info.
