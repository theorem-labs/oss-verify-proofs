(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzHandleSU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
Import ListNotations.
Open Scope Z_scope.

 
Definition gzeof_stmtSU : Prop :=
  forall (Q : machine_state -> Prop) (p mode past : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv DUSImg.psegsUS m ->
  (p = 0 \/ (gzeof_cells DUSImg.psegsUS m p mode past /\ GzHandleSU.gz_ptrU p)) ->
  (forall y11 y12 : word,
     evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gzeof_val p mode past)) y11 y12
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m (seg_rom DUSImg.psegsUS))) ->
  evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 AddrUS.f_gzeof) fc None m (seg_rom DUSImg.psegsUS)).

 
Definition gzerror_stmtSU : Prop :=
  forall (Q : machine_state -> Prop) (p q mode err msg : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv DUSImg.psegsUS m ->
  (p = 0 \/ (gzerror_cells DUSImg.psegsUS m p mode err msg /\ GzHandleSU.gz_ptrU p)) ->
  (q = 0 \/ (0 < q /\ q + 4 <= 2 ^ 64 /\ q mod 4 = 0 /\ (exists w, rw_cells DUSImg.psegsUS m q [C4 w])
             /\ (q + 4 <= p \/ p + 248 <= q))) ->
   
  (forall y11 y12 y13 : word, gzerror_stores p mode q = false ->
     evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                                 (Z_to_bv 64 (gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg)) y11 y12 y13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m (seg_rom DUSImg.psegsUS))) ->
   
  (forall (m' : word -> option byte) (y11 y12 y13 : word), gzerror_stores p mode q = true ->
     rw_cells DUSImg.psegsUS m' q [C4 (Z_to_bv 64 err)] -> munch [(q, q + 4)] m m' -> wmono DUSImg.psegsUS m m' ->
     mem_inv DUSImg.psegsUS m' ->
     evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                                 (Z_to_bv 64 (gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p mode err msg)) y11 y12 y13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m' (seg_rom DUSImg.psegsUS))) ->
  evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 q) x12
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 AddrUS.f_gzerror) fc None m (seg_rom DUSImg.psegsUS)).

 
Definition gztell_stmtSU : Prop :=
  forall (Q : machine_state -> Prop) (p mode past pos skip : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv DUSImg.psegsUS m ->
  (p = 0 \/ (gztell_cells DUSImg.psegsUS m p mode past pos skip /\ GzHandleSU.gz_ptrU p
             /\ pos + skip <= GzBoundS.GZ_OFF_MAX /\ - 2 ^ 63 < pos + skip)) ->
  (forall y11 y12 y13 : word,
     evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gztell_val p mode past pos skip)) y11 y12 y13
                                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m (seg_rom DUSImg.psegsUS))) ->
  evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 AddrUS.f_gztell) fc None m (seg_rom DUSImg.psegsUS)).

 
Definition gzoffset_stmtSU : Prop :=
  forall (Q : machine_state -> Prop) (p mode fd avail : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (s : SysState.sysS) (errv : word) (lo : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  mem_inv DUSImg.psegsUS m ->
  (p = 0 \/ (gzoffset_cells DUSImg.psegsUS m p mode fd avail /\ GzHandleSU.gz_ptrU p)) ->
  TrampSysStmt.sys_cells DUSImg.psegsUS AddrUS.d_fabsent m s ->
  rw_cells DUSImg.psegsUS m (errno_addr x4) [C4 errv] ->
  stk DUSImg.psegsUS m lo (bv_unsigned x2) -> lo <= bv_unsigned x2 - GZOFF_DEPTH ->
  164 <= bv_unsigned x4 ->
   
  (errno_addr x4 + 4 <= bv_unsigned x2 - GZOFF_DEPTH \/ bv_unsigned x2 <= errno_addr x4) ->
  (TrampSysStmt.SYS_END AddrUS.d_fabsent <= bv_unsigned x2 - GZOFF_DEPTH \/ bv_unsigned x2 <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) ->
  (TrampSysStmt.SYS_END AddrUS.d_fabsent <= errno_addr x4 \/ errno_addr x4 + 4 <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) ->
   
  (p = 0 \/ ((p + 248 <= bv_unsigned x2 - GZOFF_DEPTH \/ bv_unsigned x2 <= p) /\
             (p + 248 <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent \/ TrampSysStmt.SYS_END AddrUS.d_fabsent <= p) /\
             (p + 248 <= errno_addr x4 \/ errno_addr x4 + 4 <= p))) ->
   
  (forall (m' : word -> option byte) (y11 y12 : word), gzoffset_calls p mode = false ->
     munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono DUSImg.psegsUS m m' -> mem_inv DUSImg.psegsUS m' ->
     stk DUSImg.psegsUS m' lo (bv_unsigned x2) ->
     evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-1)) y11 y12
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (ret_pc x1) fc None m' (seg_rom DUSImg.psegsUS))) ->
   
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     gzoffset_calls p mode = true ->
     let '(r, e', s') := SysState.sys_lseek s (bv_unsigned errv) fd 0 1 in
     munch [(bv_unsigned x2 - GZOFF_DEPTH, bv_unsigned x2);
            (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (errno_addr x4, errno_addr x4 + 4)] m m' ->
     wmono DUSImg.psegsUS m m' -> mem_inv DUSImg.psegsUS m' -> stk DUSImg.psegsUS m' lo (bv_unsigned x2) ->
     TrampSysStmt.sys_cells DUSImg.psegsUS AddrUS.d_fabsent m' s' -> rw_cells DUSImg.psegsUS m' (errno_addr x4) [C4 (Z_to_bv 64 e')] ->
     evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (gzoffset_val p mode avail r)) y11 y12
                                 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (ret_pc x1) fc None m' (seg_rom DUSImg.psegsUS))) ->
  evt DUSImg.psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 AddrUS.f_gzoffset) fc None m (seg_rom DUSImg.psegsUS)).
