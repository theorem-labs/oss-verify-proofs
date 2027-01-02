(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation PLAN_TAB := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Local Notation SYS_END := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).
Local Notation sys_cells := (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent).
Local Notation sys_pre := (TrampSysStmt.sys_pre psegsAUS AddrAUS.d_fabsent).
Local Notation errno_pre := (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent).
Local Notation errno_ivl := TrampSysStmt.errno_ivl.
Local Notation buf_apart := (TrampSysStmt.buf_apart AddrAUS.d_fabsent).
Local Notation entry_ms := (TrampSysStmt.entry_ms psegsAUS).

 
Definition rt_pagesA (x : Z) : Prop :=
  (AddrAUS.sec_got_lo <= x < AddrAUS.sec_got_hi)
  \/ (AddrAUS.d__ZN14__interception11real_memcpyE <= x < AddrAUS.d__ZN14__interception11real_memsetE + 8)
  \/ (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE <= x < AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + AddrAUS.dz__ZN6__asan28asan_flags_dont_use_directlyE)
  \/ (AddrAUS.d___asan_shadow_memory_dynamic_address <= x < AddrAUS.d___asan_option_detect_stack_use_after_return + AddrAUS.dz___asan_option_detect_stack_use_after_return)
  \/ (AddrAUS.d__ZN6__asan21replace_intrin_cachedE <= x < AddrAUS.d__ZN6__asan10kMidMemEndE + 8)
  \/ (AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE <= x < AddrAUS.d__ZN11__sanitizer21common_flags_dont_useE + AddrAUS.dz__ZN11__sanitizer21common_flags_dont_useE).



Definition buf_rt_apartA (B L : Z) : Prop :=
  L = 0 \/ ((forall x, rt_pagesA x -> x < B \/ B + L <= x)
            /\ (AddrAUS.a___asan_memcpy_1 + 8 <= B \/ B + L <= AddrAUS.a___asan_memcpy_1)
            /\ (AddrAUS.d__ZN6__asanL11asan_initedE + 2 <= B \/ B + L <= AddrAUS.d__ZN6__asanL11asan_initedE)
            /\ (AddrAUS.d__ZN14__interception11real_memcpyE + 16 <= B \/ B + L <= AddrAUS.d__ZN14__interception11real_memcpyE)).

 
Definition tramp_sysm_file_getSAU_stmt3 : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (cap lo : Z) (junk : list byte),
  sys_pre FGET_DEPTH_A m s sp tp lo ->
  a1 = Z_to_bv 64 cap -> 0 <= cap < 2 ^ 64 ->
  let L := SysState.zmin (SysState.sysm_file_size s) cap in
  (bv_unsigned a0 <> 0 -> rw_cells psegsAUS m (bv_unsigned a0) [CB (Z.to_nat L) junk] /\
                          buf_apart FGET_DEPTH_A (bv_unsigned a0) L sp tp) ->
  sys_icpt_preA FGET_DEPTH_A m RNG sp lo ->
  (bv_unsigned a0 <> 0 -> buf_asanA m RNG (bv_unsigned a0) L) ->
  (bv_unsigned a0 <> 0 -> buf_rt_apartA (bv_unsigned a0) L) ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  let '(r, bs) := SysState.sysm_file_get s cap (bv_unsigned a0 =? 0) in
  evtF psegsAUS RNG (sys_postA FGET_DEPTH_A [(bv_unsigned a0, bv_unsigned a0 + L)]
              (fun m' => sys_cells m' s /\
                         (bv_unsigned a0 <> 0 -> rw_cells psegsAUS m' (bv_unsigned a0) [CB (Z.to_nat L) (map (Z_to_bv 8) bs)]))
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAUS.f_tramp_sysm_file_get ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).

 
Definition tramp_sys_readSA_stmt3 : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (s : SysState.sysS) (errv : word) (fd n : Z) (junk : list byte) (lo : Z),
  sys_cells m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp) ->
  lo <= bv_unsigned sp - READ_DEPTH_A ->
  a0 = Z_to_bv 64 fd -> - 2 ^ 31 <= fd < 2 ^ 31 ->
  a2 = Z_to_bv 64 n -> 0 <= n < 2 ^ 64 ->
  (bv_unsigned a1 <> 0 -> rw_cells psegsAUS m (bv_unsigned a1) [CB (Z.to_nat (TrampSysStmt.read_dst_len n)) junk]) ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - READ_DEPTH_A \/ bv_unsigned sp <= errno_addr tp) ->
  (SYS_END <= bv_unsigned sp - READ_DEPTH_A \/ bv_unsigned sp <= PLAN_TAB) ->
  (SYS_END <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB) ->
  (bv_unsigned a1 <> 0 ->
     (bv_unsigned a1 + TrampSysStmt.read_dst_len n <= PLAN_TAB \/ SYS_END <= bv_unsigned a1) /\
     (bv_unsigned a1 + TrampSysStmt.read_dst_len n <= bv_unsigned sp - READ_DEPTH_A \/ bv_unsigned sp <= bv_unsigned a1) /\
     (bv_unsigned a1 + TrampSysStmt.read_dst_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)) ->
  164 <= bv_unsigned tp ->
  sys_icpt_preA READ_DEPTH_A m RNG sp lo ->
  LayoutA.amem_rng (errno_addr tp) 4 ->
  (bv_unsigned a1 <> 0 -> buf_asanA m RNG (bv_unsigned a1) (TrampSysStmt.read_dst_len n)) ->
  (bv_unsigned a1 <> 0 -> buf_rt_apartA (bv_unsigned a1) (TrampSysStmt.read_dst_len n)) ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', bs, s') := SysState.sys_read s (bv_unsigned errv) fd n (bv_unsigned a1 =? 0) in
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (bv_unsigned a1)
                                 (TrampSysStmt.read_dst_len n) junk m r e' bs s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_tramp_sys_read) fc None m (seg_rom psegsAUS)).
