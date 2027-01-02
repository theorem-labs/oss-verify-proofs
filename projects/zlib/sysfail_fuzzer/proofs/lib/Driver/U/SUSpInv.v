(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Export SegBase.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Record svregsSU : Type := SVRSU { sv27 : word; sv26 : word; sv25 : word; sv24 : word; sv23 : word; sv22 : word; sv21 : word;
                                  sv20 : word; sv19 : word; sv18 : word; sv9 : word; sv8 : word; sv1 : word }.
Definition sv_cellsSU (r : svregsSU) : list cell :=
  saves_cells (sv27 r) (sv26 r) (sv25 r) (sv24 r) (sv23 r) (sv22 r) (sv21 r) (sv20 r) (sv19 r) (sv18 r) (sv9 r) (sv8 r) (sv1 r).
Record pslotsSU : Type := PSLSU { ps_af : Z }.           
Record spconstSU : Type := SPCSU { k_prog : list Z; k_cfg : list Z; k_repeats : Z; k_terse : bool; k_step_max : Z }.
Definition dconstSU (K : spconstSU) (d : DS) : Prop :=
  d_prog d = k_prog K /\ d_cfg d = k_cfg K /\ d_repeats d = k_repeats K /\ d_terse d = k_terse K /\ d_step_max d = k_step_max K.
Definition seed_ofSU (c1 : Z) : Z := Z.lxor SU_RNG_XOR c1.           
Definition slots_invSU (F : actxSU) (K : spconstSU) (s : pslotsSU) : Prop :=
  0 <= pk_c0 (ac_k F) < 256
  /\ pk_cfg (ac_k F) = ac_cfg F /\ pk_pay (ac_k F) = ac_pay F
  /\ pk_pay_len (ac_k F) = zlength (k_prog K) /\ pk_cfg_len (ac_k F) = zlength (k_cfg K)
  /\ cfg_repeats (pk_c0 (ac_k F)) = k_repeats K /\ cfg_terse (pk_c0 (ac_k F)) = zb (k_terse K) /\ cfg_step_max (pk_c0 (ac_k F)) = k_step_max K
  /\ pk_seed (ac_k F) = seed_ofSU (nth 1 (k_cfg K) 0).
Definition flags_slotsSU (s : pslotsSU) (any_failed : bool) : Prop := ps_af s = zb any_failed.

 
Definition sprivSU (F : actxSU) (s : pslotsSU) (sv : svregsSU) (m : word -> option byte) : Prop :=
  (exists scr : list byte, rw_cells psegsUS m (ac_sp F) [CB 64 scr])
  /\ SUCONSTS m (ac_sp F) (ac_k F) (ps_af s)
  /\ (exists line : list byte, rw_cells psegsUS m (ac_sp F + SU_S_OFF) [CB 240 line])
  /\ rw_cells psegsUS m (ac_sp F + SU_SAVES_OFF) (sv_cellsSU sv).

 
 
 
 
Definition lregsSU (F : actxSU) (rep : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  slregsSU (ac_sp F) rep x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31.


Definition hregsSU (F : actxSU) (rep s10v : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  slregsSU (ac_sp F) s10v x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17
           (wz (ac_cfg F)) x25 x27 x28 x29 x30 x31.

 
 
 
Definition winFSU (F : actxSU) (a : Z) : Prop := ac_sp F <= a < ac_sp F + SU_TR_FRAME.
 
Definition winSpSU (F : actxSU) (a : Z) : Prop := winFSU F a \/ winTRSU F a.

 
 
 
Section Inv.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition BasePSU (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d
    /\ stdout_file m (ps_so st)
    /\ bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d))
    /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]
    /\ stdout_ptr_cells m /\ prelro_cells0 m
    /\ TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) /\ sbufs_cellsSU m
    /\ Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried
    /\ mem_inv psegsUS m /\ stk psegsUS m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).

   
  Definition statics0SU (m : word -> option byte) : Prop :=
    exists (armed far : Z) (pad1 pad2 : list byte),
      0 <= armed < 256 /\ far = 1 /\ length pad1 = 3%nat /\ length pad2 = 3%nat
      /\ rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)).

   
  Definition RepHeadPSU (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    (exists vjunk : list cell, rw_cells psegsUS m (ac_sp F + SU_V_OFF) vjunk /\ cells_size vjunk = 648%nat)
    /\ statics0SU m /\ RHEAP st (ac_lb F) m /\ BasePSU F d st m.

  

  Definition BegunPSU (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    exists (c : vmc) (LA : list block) (armed far : Z) (pad1 pad2 : list byte) (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      VAT psegsUS m (ac_sp F + SU_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsUS m (mv_arena c) (d_arena d) LA
      /\ d_arena d = [(p4, 32784); (p3, 32784); (p2, 16400); (p1, 8208)] /\ LA = [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
      /\ RHEAP st (ac_lb F ++ LA) m
      /\ rw_cells psegsUS m (A1 + 16) [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))]
      /\ rw_cells psegsUS m (A2 + 16) [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))]
      /\ rw_cells psegsUS m (A3 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ rw_cells psegsUS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ 0 <= armed < 256 /\ far = 1 /\ length pad1 = 3%nat /\ length pad2 = 3%nat
      /\ rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))
      /\ BasePSU F d st m.

   
  Definition EndedPSU (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    exists (c : vmc) (LA : list block),
      VAT psegsUS m (ac_sp F + SU_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsUS m (mv_arena c) (d_arena d) LA /\ RHEAP st (ac_lb F ++ LA) m
      /\ statics0SU m /\ BasePSU F d st m.

   
  Definition FreedPSU (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    exists (c : vmc),
      VAT psegsUS m (ac_sp F + SU_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ 0 <= mv_arena c < 2^64
      /\ RHEAP st (ac_lb F) m /\ statics0SU m /\ BasePSU F d st m.

   
  Definition SummedPSU (F : actxSU) (d : DS) (st : PState) (m : word -> option byte) : Prop :=
    FreedPSU F d st m /\ d_arena d = [] /\ d_live d = 0.
End Inv.

 
 
 
 
Definition spctx_okSU {rc : runConstT} (F : actxSU) (K : spconstSU) : Prop :=
  suactx_ok F
  /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F + zlength (k_cfg K) <= ac_pay F
  /\ ac_pay F + zlength (k_prog K) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
  /\ blk_size (ac_buf F) <= 2^26
  /\ Forall (fun b => 0 <= b < 256) (k_prog K) /\ Forall (fun b => 0 <= b < 256) (k_cfg K)
  /\ 1 <= k_repeats K <= 4
  /\ (k_step_max K = 1024 \/ k_step_max K = 4096 \/ k_step_max K = 16384 \/ k_step_max K = 65536).
