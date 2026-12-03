(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes ITree Nodes SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.

 
Definition GZOFF_DEPTH_A : Z := 64.

Section GzqStmtSAU.
  Context {rc : runConstT}.

   
  Definition gzeof_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (p mode past lo : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo + 16 <= bv_unsigned x2 -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p = 0 \/ (gzeof_cells psegsAUS m p mode past /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= p))) ->
    (forall (m' : mem) (y11 y12 y13 : word),
       munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gzeof_val p mode past)) y11 y12
                                   y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (Z_to_bv 64 AddrAUS.f_gzeof) fc None m (seg_rom psegsAUS)).

   
  Definition gzerror_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (p q mode err msg lo : Z) (m : mem) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo + 16 <= bv_unsigned x2 -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p = 0 \/ (gzerror_cells psegsAUS m p mode err msg /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= p))) ->
    (q = 0 \/ (0 < q /\ q + 4 <= 2 ^ 64 /\ (exists w, rw_cells psegsAUS m q [C4 w])
               /\ q mod 4 = 0 /\ shz psegsAUS m q 4 /\ amem_rng q 4
               /\ rng RNG q 4 /\ rng RNG (shadow_of q) (Z.of_nat (nshz q 4))
               /\ (q + 4 <= p \/ p + 248 <= q)
               /\ (q + 4 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= q))) ->
     
    (forall (m' : mem) (y11 y12 y13 y14 y15 y16 : word), gzerror_stores p mode q = false ->
       munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                  (Z_to_bv 64 (gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 p mode err msg))
                  y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
     
    (forall (m' : mem) (y11 y12 y13 y14 y15 y16 : word), gzerror_stores p mode q = true ->
       rw_cells psegsAUS m' q [C4 (Z_to_bv 64 err)] ->
       munch [(q, q + 4); (bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                  (Z_to_bv 64 (gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 p mode err msg))
                  y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 q) x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (Z_to_bv 64 AddrAUS.f_gzerror) fc None m (seg_rom psegsAUS)).

   
  Definition gztell_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (p mode past pos skip lo : Z) (m : mem) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo + 16 <= bv_unsigned x2 -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p = 0 \/ (gztell_cells psegsAUS m p mode past pos skip /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= p)
               /\ pos + skip <= GzBoundS.GZ_OFF_MAX /\ - 2 ^ 63 < pos + skip)) ->
    (forall (m' : mem) (y11 y12 y13 y14 : word),
       munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gztell_val p mode past pos skip)) y11 y12
                                   y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (Z_to_bv 64 AddrAUS.f_gztell) fc None m (seg_rom psegsAUS)).

  

  Definition gzoffset_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (p mode fd avail : Z) (m : mem) (F : bvmap 5 word)
      (fc : bv 32) (s : SysState.sysS) (errv : word) (lo : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m ->
    (p = 0 \/ (gzoffset_cells psegsAUS m p mode fd avail /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p)) ->
    TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m s ->
    rw_cells psegsAUS m (errno_addr x4) [C4 errv] ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo <= bv_unsigned x2 - GZOFF_DEPTH_A -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG (errno_addr x4) 4 -> amem_rng (errno_addr x4) 4 ->
    164 <= bv_unsigned x4 ->
     
    (errno_addr x4 + 4 <= bv_unsigned x2 - GZOFF_DEPTH_A \/ bv_unsigned x2 <= errno_addr x4) ->
    (TrampSysStmt.SYS_END AddrAUS.d_fabsent <= bv_unsigned x2 - GZOFF_DEPTH_A
     \/ bv_unsigned x2 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) ->
    (TrampSysStmt.SYS_END AddrAUS.d_fabsent <= errno_addr x4
     \/ errno_addr x4 + 4 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) ->
     
    (p = 0 \/ ((p + 248 <= bv_unsigned x2 - GZOFF_DEPTH_A \/ bv_unsigned x2 <= p) /\
               (p + 248 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent <= p) /\
               (p + 248 <= errno_addr x4 \/ errno_addr x4 + 4 <= p))) ->
     
    (forall (m' : mem) (y11 y12 : word), gzoffset_calls p mode = false ->
       munch [(bv_unsigned x2 - 48, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-1)) y11 y12
                                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
     
    (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       gzoffset_calls p mode = true ->
       let '(r, e', s') := SysState.sys_lseek s (bv_unsigned errv) fd 0 1 in
       munch [(bv_unsigned x2 - GZOFF_DEPTH_A, bv_unsigned x2);
              (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
              (errno_addr x4, errno_addr x4 + 4)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned x2) ->
       TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m' s' ->
       rw_cells psegsAUS m' (errno_addr x4) [C4 (Z_to_bv 64 e')] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (gzoffset_val p mode avail r)) y11 y12
                                   y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                              F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (Z_to_bv 64 AddrAUS.f_gzoffset) fc None m (seg_rom psegsAUS)).
End GzqStmtSAU.
