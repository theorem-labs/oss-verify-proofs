(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S10_SRE.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FragsSREKS.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvS librep hp).

  Definition frag_S0_keep_stmtS : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS) (rep : Z)
           (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> FreedPS hp F d st m -> sprivS F s sv m -> slots_invS F K s -> ps_rep s = rep -> dconstS K d -> dinv d ->
      0 <= rep < k_repeats K -> frm0 fc ->
      implM psegsS (summaryD ps_so set_so_ps TGT rep d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
                                 (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsS F y1 y5 y6 y7 (wz 0x4010) y10 y11 y12 y13 y14 y15 y16 y17 (wz (pk_cfg_len (ac_k F))) (wz (ac_cfg F)) x26
                              y28 y29 y30 y31)
                      FR' (wz S_RE) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ SummedPS hp F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m'
             /\ (astr_okS m -> astr_okS m'))
        (MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 (wz (ac_cfg F)) x26 x28 x29 x30 x31) FR (wz S_S0) fc None m
            (seg_rom psegsS)).

  Definition frag_RE_keep_stmtS : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS) (rep : Z) (any_failed : bool)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> SummedPS hp F d st m -> sprivS F s sv m -> slots_invS F K s -> flags_slotsS s any_failed -> ps_rep s = rep ->
      dconstS K d -> 0 <= rep < k_repeats K ->
      evt psegsS
        (fun ms' => exists (m' : mem) (s' : pslotsS),
             ms' = MS (hregsS F (rep + 1) x1 x5 x6 x7 (wz (k_repeats K - 1)) (wz rep) x13 x14 x15 x16 x17 x26 x28 x29 x30 x31)
                      FR (wz (if rep + 1 =? k_repeats K then S_X else S_REPEAT_HEAD)) fc None m' (seg_rom psegsS)
             /\ RepHeadPS F d st m' /\ sprivS F s' sv m' /\ slots_invS F K s' /\ ps_rep s' = rep
             /\ flags_slotsS s' (any_failed || d_failed d)
             /\ presS F (winSpS F) m m'
             /\ (astr_okS m -> astr_okS m'))
        (MS (lregsS F x1 x5 x6 x7 (wz 0x4010) x10 x11 x12 x13 x14 x15 x16 x17 (wz (pk_cfg_len (ac_k F))) (wz (ac_cfg F)) x26
                    x28 x29 x30 x31)
            FR (wz S_RE) fc None m (seg_rom psegsS)).
End FragsSREKS.
