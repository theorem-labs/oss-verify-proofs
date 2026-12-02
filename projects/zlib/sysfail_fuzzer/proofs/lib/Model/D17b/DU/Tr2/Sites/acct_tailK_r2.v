(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import ArmStmtP.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Definition P_TAIL_GENERIC : Z := (addr! (AddrU.f_target_run + 0x2944)).    
Definition P_CNT_OK : Z := (addr! (AddrU.f_target_run + 0x2970)).
Definition P_CNT_LIBERR : Z := (addr! (AddrU.f_target_run + 0x2980)).
Definition P_CNT_SKIP : Z := (addr! (AddrU.f_target_run + 0x2994)).
Definition P_T3788 : Z := (addr! (AddrU.f_target_run + 0x2928)).     
Definition P_T292C : Z := (addr! (AddrU.f_target_run + 0x292c)).     
Definition P_T2930 : Z := (addr! (AddrU.f_target_run + 0x2930)).     
Definition P_T2934 : Z := (addr! (AddrU.f_target_run + 0x2934)).     
 
Definition P_OP_SPILL : Z := 144.
Definition P_PRIME_OFF : Z := P_BANDB_OFF + 104.

 
Definition tail_fp (SPF : Z) : list (Z * Z) :=
  [(SPF + P_V_OFF + 88, SPF + P_V_OFF + 120); (SPF + P_V_OFF + 160, SPF + P_V_OFF + 168)].

 
Definition tailK (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte) (op rc : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) : Prop :=
  forall (m' : word -> option byte) (y10 y11 y12 : word),
    VAT psegs m' (SPF + P_V_OFF) (acct_vmc v op rc) -> munch (tail_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs)).

 
Definition prime_cell (m : word -> option byte) (SPF : Z) : Prop :=
  rw_cells psegs m (SPF + P_PRIME_OFF) [C8 (Z_to_bv 64 P_FNV_PRIME)].

 
Definition cnt_ok_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 0) 0) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 0 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_OK) fc None m (seg_rom psegs)).

 
Definition cnt_liberr_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 1) 1) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 1 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_LIBERR) fc None m (seg_rom psegs)).

Definition cnt_skip_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (m0 : word -> option byte),
    VAT psegs m (SPF + P_V_OFF) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
    munch (tail_fp SPF) m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m0 op 2 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_CNT_SKIP) fc None m (seg_rom psegs)).

 
Definition tail_generic_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (F : bvmap 5 word) (fc : bv 32),
  vmc_wf v ->
  forall (m : word -> option byte) (op rc : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    0 <= op < 256 -> 0 <= rc <= 2 -> VAT psegs m (SPF + P_V_OFF) v -> prime_cell m SPF -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m op rc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op) (Z_to_bv 64 rc)
          x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 op) (Z_to_bv 64 rc)
                            x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)).



Definition og_t3788_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255)
                   (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3788) fc None m (seg_rom psegs)).

 
Definition og_t292c_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255)
                   x24 x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T292C) fc None m (seg_rom psegs)).

 
Definition og_t2930_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255)
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T2930) fc None m (seg_rom psegs)).

 
Definition og_t2934_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + P_TR_FRAME <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + P_OP_SPILL) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) x22 (Z_to_bv 64 255)
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T2934) fc None m (seg_rom psegs)).

 
Definition acct_from_tailK_r2_stmt {rc : runConstT} (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option zobj -> Z -> Prop) : Prop :=
  (forall m m' d ps LA LBL, librep m d ps LA LBL ->
     (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
     arena_blocks_of d LA -> librep m' d ps LA LBL) ->
  (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
     d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
  forall F (k : N) (d d4 : DS) (m0 m4 : word -> option byte) (st : PState) (c : vmc) (rcv : Z),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F d4 st m4 c -> pscratch F m4 -> presP F (winArmP F) m0 m4 -> dinv d4 -> arm_frame d d4 ->
    vmc_wf c /\ VAT psegs m4 (ac_sp F + P_V_OFF) c /\ mem_inv psegs m4 /\ AddrU.img_hi <= ac_sp F /\ ac_sp F + P_TR_FRAME <= 2^64
    /\ prime_cell m4 (ac_sp F)
    /\ forall (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
         frm0 fc ->
         tailK (arm_postP librep hp F k d m0 (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N k) rcv d4) st)
               (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc m4 (Z.of_N k) rcv
               x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31.
