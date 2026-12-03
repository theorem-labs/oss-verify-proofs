(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Record svregsS : Type := SVRS { sv27 : word; sv26 : word; sv25 : word; sv24 : word; sv23 : word; sv22 : word; sv21 : word;
                                sv20 : word; sv19 : word; sv18 : word; sv9 : word; sv8 : word; sv1 : word }.
Definition sv_cellsS (r : svregsS) : list cell :=
  saves_cells (sv27 r) (sv26 r) (sv25 r) (sv24 r) (sv23 r) (sv22 r) (sv21 r) (sv20 r) (sv19 r) (sv18 r) (sv9 r) (sv8 r) (sv1 r).
 
Record pslotsS : Type := PSLS { ps_af : Z; ps_rep : Z }.
 
Record spconstS : Type := SPCS { k_prog : list Z; k_cfg : list Z; k_repeats : Z; k_terse : bool; k_step_max : Z }.
Definition dconstS (K : spconstS) (d : DS) : Prop :=
  d_prog d = k_prog K /\ d_cfg d = k_cfg K /\ d_repeats d = k_repeats K /\ d_terse d = k_terse K /\ d_step_max d = k_step_max K.
 
Definition seed_ofS (c1 : Z) : Z := Z.lxor S_RNG_XOR c1.
Definition slots_invS (F : actxS) (K : spconstS) (s : pslotsS) : Prop :=
  0 <= pk_c0 (ac_k F) < 256
  /\ pk_cfg (ac_k F) = ac_cfg F /\ pk_pay (ac_k F) = ac_pay F
  /\ pk_pay_len (ac_k F) = zlength (k_prog K) /\ pk_cfg_len (ac_k F) = zlength (k_cfg K)
  /\ cfg_repeats (pk_c0 (ac_k F)) = k_repeats K /\ cfg_terse (pk_c0 (ac_k F)) = zb (k_terse K) /\ cfg_step_max (pk_c0 (ac_k F)) = k_step_max K
  /\ pk_seed (ac_k F) = seed_ofS (nth 1 (k_cfg K) 0).
Definition flags_slotsS (s : pslotsS) (any_failed : bool) : Prop := ps_af s = zb any_failed.

 
Definition sprivS (F : actxS) (s : pslotsS) (sv : svregsS) (m : mem) : Prop :=
  (exists scr : list byte, rw_cells psegsS m (ac_sp F) [CB 72 scr])
  /\ SCONSTS m (ac_sp F) (ac_k F) (ps_af s) (ps_rep s)
  /\ (exists line : list byte, rw_cells psegsS m (ac_sp F + S_S_OFF) [CB 240 line])
  /\ rw_cells psegsS m (ac_sp F + S_SAVES_OFF) (sv_cellsS sv).

 
 
 
 
Definition lregsS (F : actxS) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  slregs (ac_sp F) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31.


Definition hregsS (F : actxS) (rep : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  slregs (ac_sp F) x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz 0x4010) (wz rep) x11 x12 x13 x14 x15 x16 x17
         (wz (pk_cfg_len (ac_k F))) (wz (ac_cfg F)) x26 x28 x29 x30 x31.

 
 
 
 
Definition winFS (F : actxS) (a : Z) : Prop := ac_sp F <= a < ac_sp F + S_TR_FRAME.
 
Definition winSpS (F : actxS) (a : Z) : Prop := winFS F a \/ winTRS F a.

 
 
 
Definition spctx_okS {rc : runConstT} (F : actxS) (K : spconstS) : Prop :=
  sactx_ok F
  /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F + zlength (k_cfg K) <= ac_pay F
  /\ ac_pay F + zlength (k_prog K) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
  /\ blk_size (ac_buf F) <= 2^26
  /\ Forall (fun b => 0 <= b < 256) (k_prog K) /\ Forall (fun b => 0 <= b < 256) (k_cfg K)
  /\ 1 <= k_repeats K <= 4
  /\ (k_step_max K = 1024 \/ k_step_max K = 4096 \/ k_step_max K = 16384 \/ k_step_max K = 65536).

 
 
 
Section Inv.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition BasePS (F : actxS) (d : DS) (st : PState) (m : mem) : Prop :=
    aef_cells psegsS PAEF_BLOCK PAEF_EXT m d /\ stdout_file m (ps_so st)
    /\ bytes_at psegsS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d))
    /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]
    /\ stdout_ptr_cells m /\ prelro_cells0 m
    /\ TrampSysStmtS.sys_cells m (DslZlibS.zt_sys (d_t d)) /\ sbufs_cellsS m
    /\ Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried
    /\ mem_inv psegsS m /\ stk psegsS m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).

   
  Definition statics0S (m : mem) : Prop :=
    exists (armed far : Z) (pad1 pad2 : list byte),
      0 <= armed < 256 /\ far = 1 /\ length pad1 = 3%nat /\ length pad2 = 3%nat
      /\ rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)).

   
  Definition RepHeadPS (F : actxS) (d : DS) (st : PState) (m : mem) : Prop :=
    (exists vjunk : list cell, rw_cells psegsS m (ac_sp F + S_V_OFF) vjunk /\ cells_size vjunk = 648%nat)
    /\ statics0S m /\ RHEAP st (ac_lb F) m /\ BasePS F d st m.

  

  Definition BegunPS (F : actxS) (d : DS) (st : PState) (m : mem) : Prop :=
    exists (c : vmc) (LA : list block) (armed far : Z) (pad1 pad2 : list byte) (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      VAT psegsS m (ac_sp F + S_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsS m (mv_arena c) (d_arena d) LA
      /\ d_arena d = [(p4, 32784); (p3, 32784); (p2, 16400); (p1, 8208)] /\ LA = [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
      /\ RHEAP st (ac_lb F ++ LA) m
      /\ rw_cells psegsS m (A1 + 16) [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))]
      /\ rw_cells psegsS m (A2 + 16) [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))]
      /\ rw_cells psegsS m (A3 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ rw_cells psegsS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ 0 <= armed < 256 /\ far = 1 /\ length pad1 = 3%nat /\ length pad2 = 3%nat
      /\ rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ BasePS F d st m.

   
  Definition EndedPS (F : actxS) (d : DS) (st : PState) (m : mem) : Prop :=
    exists (c : vmc) (LA : list block),
      VAT psegsS m (ac_sp F + S_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsS m (mv_arena c) (d_arena d) LA /\ RHEAP st (ac_lb F ++ LA) m
      /\ statics0S m /\ BasePS F d st m.

   
  Definition FreedPS (F : actxS) (d : DS) (st : PState) (m : mem) : Prop :=
    exists (c : vmc),
      VAT psegsS m (ac_sp F + S_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ 0 <= mv_arena c < 2^64
      /\ RHEAP st (ac_lb F) m /\ statics0S m /\ BasePS F d st m.

   
  Definition SummedPS (F : actxS) (d : DS) (st : PState) (m : mem) : Prop :=
    FreedPS F d st m /\ d_arena d = [] /\ d_live d = 0.
End Inv.
