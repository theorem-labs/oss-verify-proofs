(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import TrampSysStmt2SA.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation PLAN_TAB := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation SYS_END := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation sys_cells := (TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent).
Local Notation sys_pre := (TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent).
Local Notation errno_pre := (TrampSysStmt.errno_pre psegsAS AddrAS.d_fabsent).
Local Notation errno_ivl := TrampSysStmt.errno_ivl.
Local Notation buf_apart := (TrampSysStmt.buf_apart AddrAS.d_fabsent).
Local Notation entry_ms := (TrampSysStmt.entry_ms psegsAS).

 
Definition tramp_sysm_openSA_stmt4 : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (flags lo : Z),
  sys_pre SYSM_OPEN_DEPTH_A m s sp tp lo -> errno_pre SYSM_OPEN_DEPTH_A m sp tp errv ->
  a0 = Z_to_bv 64 flags -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  sys_icpt_preA SYSM_OPEN_DEPTH_A m RNG sp lo ->
  LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sysm_open s (bv_unsigned errv) flags in
  evtF psegsAS RNG (sys_postA SYSM_OPEN_DEPTH_A [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells psegsAS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAS.f_tramp_sysm_open ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).

 
Definition tramp_sys_openSA_stmt4 : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (flags lo : Z),
  sys_pre OPEN_DEPTH_A m s sp tp lo -> errno_pre OPEN_DEPTH_A m sp tp errv ->
  a1 = Z_to_bv 64 flags -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sys_open s (bv_unsigned errv) flags in
  evtF psegsAS RNG (sys_postA OPEN_DEPTH_A [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells psegsAS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAS.f_tramp_sys_open ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).
