(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.

Section GzBufferSAU.
  Context {rc : runConstT}.

  

  Definition gzbuffer_stmtSAU : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (p mode size sz lo : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo + 16 <= bv_unsigned x2 -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 <= sz < 2 ^ 32 ->
    (p = 0 \/ (GzBufferStmtP.gzbuffer_cells psegsAUS m p mode size /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= p))) ->
     
    (forall (m' : mem) (y11 y12 y13 y14 y15 : word), GzBufferStmtP.gzbuffer_stores p mode size sz = false ->
       munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (GzBufferStmtP.gzbuffer_ret p mode size sz)) y11 y12 y13 y14
                  y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
     
    (forall (m' : mem) (y11 y12 y13 y14 y15 : word), GzBufferStmtP.gzbuffer_stores p mode size sz = true ->
       rw_cells psegsAUS m' (p + 44) [C4 (Z_to_bv 64 (GzBufferS.gzbuffer_want sz))] ->
       munch [(p + 44, p + 48); (bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' ->
       mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned x2) ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14
                  y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (sx32 (Z_to_bv 64 sz)) x12
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrAUS.f_gzbuffer) fc None m (seg_rom psegsAUS)).
End GzBufferSAU.
