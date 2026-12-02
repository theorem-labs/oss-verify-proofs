(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_take.                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zalloc_siteA_r2 dsl_zalloc_spec_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import cstr_siteG_SU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section CstrSO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition cstrSO_post (F : actxSU) (cap : N) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp : Z)
      (frame : list cell) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : option (list Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      let dt := snd (takeD cap d) in
      let ct := H_take.take_vmc c (to_bytes (d_prog d)) (Z.of_N cap) in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
        ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR (ret_pc x1) fc None m' (seg_rom psegsUS)
        /\ ps_so st' = ps_so st
        /\ rw_cells psegsUS m' sp frame
        /\ presSU F (winVSU F) m m'
        /\ rpres (ac_lb F ++ LA ++ LBL) sp (winVSU F) m m'
        /\ dkeep d dt /\ mf 0 d dt /\ dinv dt
        /\ match r with
           | (None, d') => d' = dt /\ a0 = wz 0
                           /\ MemInvSUcNL hp F dt st' m' ct LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t dt)))
                           /\ librep m' dt (pws ct) LA LBL
           | (Some bs, d') => exists (p : bptr) (A : Z),
               d' = zgrant dt p (16 + zlength bs) /\ a0 = wz (A + 16) /\ rblock_range A (16 + zlength bs)
               /\ d_live dt + (16 + zlength bs) <= 4194304
               /\ MemInvSUcNL hp F d' st' m' (zgrow_c ct A (16 + zlength bs)) ((p, A, 16 + zlength bs) :: LA) LBL
                    (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
               /\ librep m' dt (pws ct) LA LBL
               /\ rw_cells psegsUS m' (A + 16) [CB (length bs) (map (fun v => Z_to_bv 8 v) bs)]
               /\ 1 <= zlength bs <= Z.of_N cap + 1 /\ Forall (fun v => 0 <= v < 256) bs /\ In 0 bs
           end.

   
  Definition cstr_siteO_SU_stmt : Prop :=
    zalloc_siteA_r2_stmt librep hp ->
    forall (F : actxSU) (cap : N) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (sp : Z) (frame : list cell)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (1 <= cap <= 4096)%N ->
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL -> dinv d ->
    rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - SU_DS_FRAME -> ac_lo F + CSTR_DEPTH_SU <= sp ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    implM psegsUS (DslPrimD.dsl_cstr raw_malloc DslZlib.Lz cap d) st
      (cstrSO_post F cap d st c LA LBL m sp frame x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
      (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz (Z.of_N cap)) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SU_DSL_CSTR) fc None m (seg_rom psegsUS)).
End CstrSO.
