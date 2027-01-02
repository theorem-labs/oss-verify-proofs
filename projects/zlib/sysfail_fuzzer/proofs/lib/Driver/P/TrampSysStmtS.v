(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.

Definition sys_cells := TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent.

Definition tramp_sys_write_stmtS := TrampSysStmt.tramp_sys_write_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_write.
Definition tramp_sys_read_stmtS := TrampSysStmt.tramp_sys_read_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_read.
Definition tramp_sys_lseek_stmtS := TrampSysStmt.tramp_sys_lseek_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_lseek.
Definition tramp_sys_open_stmtS := TrampSysStmt.tramp_sys_open_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_open.
Definition tramp_sys_close_stmtS := TrampSysStmt.tramp_sys_close_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_close.
Definition tramp_sys_fcntl_stmtS := TrampSysStmt.tramp_sys_fcntl_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sys_fcntl.
Definition tramp_sysm_reset_stmtS := TrampSysStmt.tramp_sysm_reset_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_reset.
Definition tramp_sysm_plan_stmtS := TrampSysStmt.tramp_sysm_plan_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_plan.
Definition tramp_sysm_calls_stmtS := TrampSysStmt.tramp_sysm_calls_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_calls.
Definition tramp_sysm_file_set_stmtS := TrampSysStmt.tramp_sysm_file_set_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_file_set.
Definition tramp_sysm_file_get_stmtS := TrampSysStmt.tramp_sysm_file_get_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_file_get.
Definition tramp_sysm_file_size_stmtS := TrampSysStmt.tramp_sysm_file_size_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_file_size.
Definition tramp_sysm_file_present_stmtS :=
  TrampSysStmt.tramp_sysm_file_present_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_file_present.
Definition tramp_sysm_file_digest_stmtS :=
  TrampSysStmt.tramp_sysm_file_digest_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_file_digest.
Definition tramp_sysm_unlink_stmtS := TrampSysStmt.tramp_sysm_unlink_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_unlink.
Definition tramp_sysm_open_stmtS := TrampSysStmt.tramp_sysm_open_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_open.
Definition tramp_sysm_close_stmtS := TrampSysStmt.tramp_sysm_close_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_close.
Definition tramp_sysm_nfds_stmtS := TrampSysStmt.tramp_sysm_nfds_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_nfds.
Definition tramp_sysm_fd_info_stmtS := TrampSysStmt.tramp_sysm_fd_info_stmt psegsS AddrPS.d_fabsent AddrPS.f_tramp_sysm_fd_info.
