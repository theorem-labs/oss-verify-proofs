(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require AddrP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZArmsD.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation KILLDP := (z_killD zkillD_defP zkillD_infP : Z -> option DslZlib.zobj -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit).

 
Definition P_DSL_HPUT_r2 : Z := AddrP.f_dsl_hput.
 
Definition u8D_r2 (d : DS) : Z * DS := if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).
 
Definition hput_e_r2 (kind : Z) (o : DslZlib.zobj) (n : Z) : handle DslZlib.zobj := {| h_kind := kind; h_p := Some o; h_n := n |}.

Section PendRepR2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  

  Record pend_laws (P : mem -> DS -> list Z -> list block -> list block -> Prop)
      (kind : Z) (o : DslZlib.zobj) (pv n : Z) (nb : list (N * (bptr * Z))) : Prop := mkPendLaws {
     
    pl_pv : 0 < pv < 2^64;
     
    pl_frame : forall m m' d ps LA LBL, P m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> P m' d ps LA LBL;
     
    pl_vm : forall m d d' ps LA LBL, P m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
        d_arena d' = d_arena d -> P m d' ps LA LBL;
     
    pl_kinds : forall m d ps LA LBL e, P m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv0, hp (h_p e) pv0 /\ 0 <= pv0 < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs));
     
    pl_clear : forall m d ps LA LBL i, P m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        P m (hclr i d) (set_nthN i ps 0) LA LBL;
    

    pl_kill_def : forall F d i z ds pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        kill_stmtP P hp P_DEFLATE_END (zkillD_defP z ds) pv' F i d;
    pl_kill_inf : forall F d i z st pv', h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        kill_stmtP P hp P_INFLATE_END (zkillD_infP z st) pv' F i d;
     
    pl_file : forall m d ps LA LBL i, P m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
        librep m (sd_h d (set_nthN i (d_h d) (hput_e_r2 kind o n))) (set_nthN i ps pv) LA LBL
  }.

  

  Definition hputL_post_r2 (F : actxP) (d : DS) (m : mem) (sp : Z) (frame : list cell) (kind : Z) (o : DslZlib.zobj) (pv n : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : N * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvPc librep hp F d' st' m' c' /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m'
        /\ slot = Z.to_N (fst (u8D_r2 d) mod 16)
        /\ kill_frame (hclr slot (snd (u8D_r2 d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (hput_e_r2 kind o n)) /\ dinv d'
        /\ (slot < 16)%N /\ nthN slot (pws c') 0 = pv.

  

  Definition hput_siteL_stmt_r2 : Prop :=
    forall (P : mem -> DS -> list Z -> list block -> list block -> Prop) F (d : DS) st m c (kind : Z) (o : DslZlib.zobj) (pv n : Z)
      (nb : list (N * (bptr * Z))) (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pend_laws P kind o pv n nb ->
    pactx_ok F -> MemInvPc P hp F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 ->
    ac_sp F - ARM_STACK_P + KILL_STACK_P + 48 <= sp ->
    ((kind = K_DEF /\ exists z ds, o = ZO_def z ds) \/ (kind = K_INF /\ exists z st0, o = ZO_inf z st0)) ->
    0 <= n < 2^64 -> bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_hput DslZlib.Lz KILLDP kind (Some o) n d) st
      (hputL_post_r2 F d m sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz kind) (wz pv) (wz n) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_HPUT_r2) fc None m (seg_rom psegs)).
End PendRepR2.
