(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes ITree Nodes SysStep RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzCallP GzReadP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation psegsS := DPSImg.psegsS.

 
 
 

 
Definition gzeof_stmtPS : Prop :=
  forall (Q : machine_state -> Prop) (p mode past : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv psegsS m ->
  (p = 0 \/ gzeof_cells psegsS m p mode past) ->
  (forall y11 y12 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gzeof_val p mode past)) y11 y12
                          x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AddrPS.f_gzeof) fc None m (seg_rom psegsS)).



Definition gzerror_stmtPS : Prop :=
  forall (Q : machine_state -> Prop) (p q mode err msg : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv psegsS m ->
  (p = 0 \/ gzerror_cells psegsS m p mode err msg) ->
  (q = 0 \/ (0 < q /\ q + 4 <= 2 ^ 64 /\ (exists w, rw_cells psegsS m q [C4 w]) /\ (q + 4 <= p \/ p + 248 <= q))) ->
   
  (forall y11 y12 y13 : word, gzerror_stores p mode q = false ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                          (Z_to_bv 64 (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg)) y11 y12 y13
                          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y11 y12 y13 : word), gzerror_stores p mode q = true ->
     rw_cells psegsS m' q [C4 (Z_to_bv 64 err)] -> munch [(q, q + 4)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                          (Z_to_bv 64 (gzerror_ret AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 p mode err msg)) y11 y12 y13
                          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 q) x12
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AddrPS.f_gzerror) fc None m (seg_rom psegsS)).



Definition gztell_stmtPS : Prop :=
  forall (Q : machine_state -> Prop) (p mode past pos skip : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv psegsS m ->
  (p = 0 \/ gztell_cells psegsS m p mode past pos skip) ->
  (forall y11 y12 y13 : word,
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gztell_val p mode past pos skip)) y11 y12 y13
                          x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AddrPS.f_gztell) fc None m (seg_rom psegsS)).



Definition gzoffset_stmtPS : Prop :=
  forall (Q : machine_state -> Prop) (p mode fd avail : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (s : SysState.sysS) (errv : word) (lo : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv psegsS m ->
  (p = 0 \/ gzoffset_cells psegsS m p mode fd avail) ->
  TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m s ->
  rw_cells psegsS m (errno_addr x4) [C4 errv] ->
  stk psegsS m lo (bv_unsigned x2) -> lo <= bv_unsigned x2 - GZOFF_DEPTH ->
  164 <= bv_unsigned x4 ->
   
  (errno_addr x4 + 4 <= bv_unsigned x2 - GZOFF_DEPTH \/ bv_unsigned x2 <= errno_addr x4) ->
  (TrampSysStmt.SYS_END AddrPS.d_fabsent <= bv_unsigned x2 - GZOFF_DEPTH
   \/ bv_unsigned x2 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) ->
  (TrampSysStmt.SYS_END AddrPS.d_fabsent <= errno_addr x4 \/ errno_addr x4 + 4 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) ->
   
  (p = 0 \/ ((p + 248 <= bv_unsigned x2 - GZOFF_DEPTH \/ bv_unsigned x2 <= p) /\
             (p + 248 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent \/ TrampSysStmt.SYS_END AddrPS.d_fabsent <= p) /\
             (p + 248 <= errno_addr x4 \/ errno_addr x4 + 4 <= p))) ->
  

  (forall (m' : word -> option byte) (y11 y12 : word), gzoffset_calls p mode = false ->
     munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     stk psegsS m' lo (bv_unsigned x2) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-1)) y11 y12
                          x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     gzoffset_calls p mode = true ->
     let '(r, e', s') := SysState.sys_lseek s (bv_unsigned errv) fd 0 1 in
     munch [(bv_unsigned x2 - GZOFF_DEPTH, bv_unsigned x2);
            (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent);
            (errno_addr x4, errno_addr x4 + 4)] m m' ->
     wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned x2) ->
     TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m' s' -> rw_cells psegsS m' (errno_addr x4) [C4 (Z_to_bv 64 e')] ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (gzoffset_val p mode avail r)) y11 y12
                          y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                     F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 AddrPS.f_gzoffset) fc None m (seg_rom psegsS)).

 
 
 
Section GzqCall.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
   
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable GZLOOK_DEPTH_S : Z.    

  Definition GZCLEARERR_STACK_S : Z := 8208.    
  Definition GZCLEARERR_TICKS_S : Z := 0.       
  Definition GZDIRECT_STACK_S : Z := 16 + GZLOOK_DEPTH_S.    

  

  Definition gzclearerr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (d : DS) (LB LBL : list block) (lo p B : Z) (g : gzst) (m : mem) : (gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '(g', d') := res in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st' d' m' LBL' fc B
      /\ gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'
      

      /\ GzCallP.gz_lkeep bmapS d d' LBL LBL'
      /\ (forall a, p <= a < p + 248 -> ~ (p + 88 <= a < p + 96 \/ p + 120 <= a < p + 136) -> m' (wa a) = m (wa a))
      /\ (forall b k a, In b (gz_owned g) -> In b (gz_blks g') -> bmapS (DState.d_blocks d) LBL b = Some k ->
            blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a))
      /\ (forall b, In b (gz_blks g) -> In b (gz_blks g') ->
            bmapS (DState.d_blocks d') LBL' b = bmapS (DState.d_blocks d) LBL b).

   
  Definition gzclearerr_stmtPS : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p ->
      0 < p ->                             
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZCLEARERR_STACK_S GZCLEARERR_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzclearerr_z g d) st
        (gzclearerr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzclearerr) fc None m (seg_rom psegsS)).

  

  Definition gzdirect_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (d : DS) (LB LBL : list block)
      (lo p B : Z) (g : gzst) (m : mem) : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st' d' m' LBL' fc' B
      /\ gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'
      /\ (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g').

   
  Definition gzdirect_stmtPS : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p ->
      0 < p ->                             
      gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
      @GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        GZDIRECT_STACK_S GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzdirect_z g d) st
        (gzdirect_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzdirect) fc None m (seg_rom psegsS)).
End GzqCall.
