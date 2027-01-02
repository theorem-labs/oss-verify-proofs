(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition S_INFLATESYNC : Z := AddrPS.f_inflateSync.


Definition ZIS_TICKS_S : Z := 2.

Section ISyncSiteS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Definition inflateSync_siteS_stmt : Prop :=
    forall (F : actxS) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state)
           (inp : Z) (inb : list Z)
           (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      sactx_ok F -> MemInvSc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegsS m AddrPS.d_sc_in [C8 (wz inp)] ->
      bytes_at psegsS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      rw_cells psegsS m (nthN slot (pws c) 0 + AddrPS.o_z_stream__next_in) [C8 (wz inp)] ->
      rw_cells psegsS m (nthN slot (pws c) 0 + AddrPS.o_z_stream__avail_in) [C4 (wz (zlength inb))] ->
      d_alloc_n d + ZIS_TICKS_S < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte)
                  (fr : list N),
             ms' = MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ d' = sd_alloc_n (sd_blocks d (fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZIS_TICKS_S
             /\ (length fr <= 1)%nat
             /\ MemInvSc librep hp F
                  (sd_h d' (set_nthN slot (d_h d') {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) st' m' c
             /\ presS F (winVS F) m m'
             /\ 0 <= zr_consumed zr <= zlength inb
             /\ rw_cells psegsS m' (nthN slot (pws c) 0 + AddrPS.o_z_stream__avail_in) [C4 (wz (zlength inb - zr_consumed zr))]
             /\ rw_cells psegsS m' (nthN slot (pws c) 0 + AddrPS.o_z_stream__total_in) [C8 (wz (zs_total_in (zr_strm zr)))]
             /\ 0 <= zs_total_in (zr_strm zr) < 2^64)
        (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) x11 x12
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz S_INFLATESYNC) fc None m (seg_rom psegsS)).
End ISyncSiteS.
