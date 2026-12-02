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

 
Definition SYS_ICPT_STK : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.



Definition sys_asanA (m : mem) (RNG : footprint) : Prop :=
  ShadowA.shz0 psegsAUS m PLAN_TAB (SYS_END - PLAN_TAB)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m PLAN_TAB (SYS_END - PLAN_TAB)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG PLAN_TAB (SYS_END - PLAN_TAB).

 
Definition sys_icpt_preA (D : Z) (m : mem) (RNG : footprint) (sp : word) (lo : Z) : Prop :=
  AddrAUS.img_hi <= lo /\ LayoutA.HIGHMEM_LO <= bv_unsigned sp - D /\ bv_unsigned sp <= 2 ^ 47
  /\ bv_unsigned sp mod 16 = 0
  /\ StackA.stk_shz0 psegsAUS m (bv_unsigned sp) D
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m
  /\ sys_asanA m RNG.

 
Definition buf_asanA (m : mem) (RNG : footprint) (B L : Z) : Prop :=
  L = 0 \/ (ShadowA.shz psegsAUS m B L
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m B L
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG B L
            /\ rng RNG B L).

 
Definition stk_shadow_ivlA (sp : word) (D : Z) : Z * Z :=
  (ShadowA.shadow_of (bv_unsigned sp - D),
   ShadowA.shadow_of (bv_unsigned sp - D) + Z.of_nat (ShadowA.nshz (bv_unsigned sp - D) D)).

 
Definition sys_postA (D : Z) (W : list (Z * Z)) (Q : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (m : mem) (r : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch ([(bv_unsigned sp - D, bv_unsigned sp); (PLAN_TAB, SYS_END); stk_shadow_ivlA sp D] ++ W) m m'
    /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp)
    /\ StackA.stk_shz0 psegsAUS m' (bv_unsigned sp) D /\ Q m'.

 
Definition PLAN_DEPTH_A : Z := 32 + SYS_ICPT_STK.

Definition tramp_sysm_planSAU_stmt : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (kind n lo : Z) (ents : list byte),
  sys_pre PLAN_DEPTH_A m s sp tp lo ->
  a0 = Z_to_bv 64 kind -> 0 <= kind < 2 ^ 31 ->
  a2 = Z_to_bv 64 n -> 0 <= n < 2 ^ 64 ->
  (bv_unsigned a1 <> 0 -> bytes_at psegsAUS m (bv_unsigned a1) ents /\
                          length ents = Z.to_nat (SysState.zmin n SysState.PLAN_MAX) /\
                          buf_apart PLAN_DEPTH_A (bv_unsigned a1) (SysState.zmin n SysState.PLAN_MAX) sp tp) ->
  sys_icpt_preA PLAN_DEPTH_A m RNG sp lo ->
  (bv_unsigned a1 <> 0 -> buf_asanA m RNG (bv_unsigned a1) (SysState.zmin n SysState.PLAN_MAX)) ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF psegsAUS RNG (fun ms' => exists r, sys_postA PLAN_DEPTH_A []
              (fun m' => sys_cells m' (SysState.sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0)))
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
      (entry_ms AddrAUS.f_tramp_sysm_plan ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).

 
Definition READ_DEPTH_A : Z := TrampSysStmt.READ_DEPTH + SYS_ICPT_STK.

Definition tramp_sys_read_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo B L : Z) (junk : list byte) (m : mem) (r e' : Z) (bs : list Z)
    (s' : SysState.sysS) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (PLAN_TAB, SYS_END); (B, B + L);
              (errno_addr tp, errno_addr tp + 4); stk_shadow_ivlA sp READ_DEPTH_A] m m'
    /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ stk psegsAUS m' lo (bv_unsigned sp)
    /\ sys_cells m' s'
    /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')]
    /\ (B <> 0 -> rw_cells psegsAUS m' B [CB (length bs) (map (Z_to_bv 8) bs);
                                        CB (Z.to_nat L - length bs) (skipn (length bs) junk)])
    /\ StackA.stk_shz0 psegsAUS m' (bv_unsigned sp) READ_DEPTH_A.

Definition tramp_sys_readSAU_stmt : Prop :=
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
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', bs, s') := SysState.sys_read s (bv_unsigned errv) fd n (bv_unsigned a1 =? 0) in
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (bv_unsigned a1)
                                 (TrampSysStmt.read_dst_len n) junk m r e' bs s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_tramp_sys_read) fc None m (seg_rom psegsAUS)).

 
Definition WRITE_DEPTH_A : Z := TrampSysStmt.WRITE_DEPTH + SYS_ICPT_STK.

Definition tramp_sys_write_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (m : mem) (r e' : Z) (s' : SysState.sysS) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ munch [(bv_unsigned sp - WRITE_DEPTH_A, bv_unsigned sp); (PLAN_TAB, SYS_END);
              (errno_addr tp, errno_addr tp + 4); stk_shadow_ivlA sp WRITE_DEPTH_A] m m'
    /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ stk psegsAUS m' lo (bv_unsigned sp)
    /\ sys_cells m' s'
    /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')]
    /\ StackA.stk_shz0 psegsAUS m' (bv_unsigned sp) WRITE_DEPTH_A.

Definition tramp_sys_writeSAU_stmt : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (s : SysState.sysS) (errv : word) (fd n : Z) (src : list byte) (lo : Z),
  sys_cells m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp) ->
  lo <= bv_unsigned sp - WRITE_DEPTH_A ->
  a0 = Z_to_bv 64 fd -> - 2 ^ 31 <= fd < 2 ^ 31 ->
  a2 = Z_to_bv 64 n -> 0 <= n < 2 ^ 64 ->
  (bv_unsigned a1 <> 0 -> bytes_at psegsAUS m (bv_unsigned a1) src /\
                          length src = Z.to_nat (TrampSysStmt.write_src_len n)) ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - WRITE_DEPTH_A \/ bv_unsigned sp <= errno_addr tp) ->
  (SYS_END <= bv_unsigned sp - WRITE_DEPTH_A \/ bv_unsigned sp <= PLAN_TAB) ->
  (SYS_END <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB) ->
  (bv_unsigned a1 <> 0 ->
     (bv_unsigned a1 + TrampSysStmt.write_src_len n <= PLAN_TAB \/ SYS_END <= bv_unsigned a1) /\
     (bv_unsigned a1 + TrampSysStmt.write_src_len n <= bv_unsigned sp - WRITE_DEPTH_A \/ bv_unsigned sp <= bv_unsigned a1) /\
     (bv_unsigned a1 + TrampSysStmt.write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)) ->
  164 <= bv_unsigned tp ->
  sys_icpt_preA WRITE_DEPTH_A m RNG sp lo ->
  LayoutA.amem_rng (errno_addr tp) 4 ->
  (bv_unsigned a1 <> 0 -> buf_asanA m RNG (bv_unsigned a1) (TrampSysStmt.write_src_len n)) ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0) in
  evtF psegsAUS RNG (tramp_sys_write_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_tramp_sys_write) fc None m (seg_rom psegsAUS)).



Definition OPEN_DEPTH_A : Z := 96 + SYS_ICPT_STK.

Definition tramp_sys_openSAU_stmt : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (flags lo : Z),
  sys_pre OPEN_DEPTH_A m s sp tp lo -> errno_pre OPEN_DEPTH_A m sp tp errv ->
  a1 = Z_to_bv 64 flags -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sys_open s (bv_unsigned errv) flags in
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAUS.f_tramp_sys_open ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).

 
Definition RESET_DEPTH_A : Z := 16 + SYS_ICPT_STK.

Definition tramp_sysm_resetSAU_stmt : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (lo : Z),
  sys_pre RESET_DEPTH_A m s sp tp lo ->
  sys_icpt_preA RESET_DEPTH_A m RNG sp lo ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF psegsAUS RNG (fun ms' => exists r, sys_postA RESET_DEPTH_A [] (fun m' => sys_cells m' (SysState.sysm_reset s))
                                   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
      (entry_ms AddrAUS.f_tramp_sysm_reset ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).



Definition FSET_DEPTH_A : Z := 32 + SYS_ICPT_STK.

Definition tramp_sysm_file_setSAU_stmt : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (n lo : Z) (src : list byte),
  sys_pre FSET_DEPTH_A m s sp tp lo ->
  a1 = Z_to_bv 64 n -> 0 <= n < 2 ^ 64 ->
  (bv_unsigned a0 <> 0 -> n <= SysState.FILE_MAX ->
     bytes_at psegsAUS m (bv_unsigned a0) src /\ length src = Z.to_nat n /\
     buf_apart FSET_DEPTH_A (bv_unsigned a0) n sp tp) ->
  sys_icpt_preA FSET_DEPTH_A m RNG sp lo ->
  (bv_unsigned a0 <> 0 -> n <= SysState.FILE_MAX -> buf_asanA m RNG (bv_unsigned a0) n) ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  let '(r, s') := SysState.sysm_file_set s (map bv_unsigned src) n (bv_unsigned a0 =? 0) in
  evtF psegsAUS RNG (sys_postA FSET_DEPTH_A [] (fun m' => sys_cells m' s')
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAUS.f_tramp_sysm_file_set ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).



Definition FGET_DEPTH_A : Z := 48 + SYS_ICPT_STK.

Definition tramp_sysm_file_getSAU_stmt : Prop :=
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
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  let '(r, bs) := SysState.sysm_file_get s cap (bv_unsigned a0 =? 0) in
  evtF psegsAUS RNG (sys_postA FGET_DEPTH_A [(bv_unsigned a0, bv_unsigned a0 + L)]
              (fun m' => sys_cells m' s /\
                         (bv_unsigned a0 <> 0 -> rw_cells psegsAUS m' (bv_unsigned a0) [CB (Z.to_nat L) (map (Z_to_bv 8) bs)]))
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAUS.f_tramp_sysm_file_get ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).

 
Definition UNLINK_DEPTH_A : Z := 16 + SYS_ICPT_STK.

Definition tramp_sysm_unlinkSAU_stmt : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (lo : Z),
  sys_pre UNLINK_DEPTH_A m s sp tp lo ->
  sys_icpt_preA UNLINK_DEPTH_A m RNG sp lo ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  let '(r, s') := SysState.sysm_unlink s in
  evtF psegsAUS RNG (sys_postA UNLINK_DEPTH_A [] (fun m' => sys_cells m' s')
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAUS.f_tramp_sysm_unlink ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).

 
Definition SYSM_OPEN_DEPTH_A : Z := 32 + SYS_ICPT_STK.

Definition tramp_sysm_openSAU_stmt : Prop :=
  forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (s : SysState.sysS) (errv : word) (flags lo : Z),
  sys_pre SYSM_OPEN_DEPTH_A m s sp tp lo -> errno_pre SYSM_OPEN_DEPTH_A m sp tp errv ->
  a0 = Z_to_bv 64 flags -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  sys_icpt_preA SYSM_OPEN_DEPTH_A m RNG sp lo ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := SysState.sysm_open s (bv_unsigned errv) flags in
  evtF psegsAUS RNG (sys_postA SYSM_OPEN_DEPTH_A [errno_ivl tp]
              (fun m' => sys_cells m' s' /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r)
      (entry_ms AddrAUS.f_tramp_sysm_open ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F fc m).
