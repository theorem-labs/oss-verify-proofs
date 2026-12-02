(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S10_SRE.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FragsSREKSU.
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

  

  Definition frag_S0_keep_stmtSU : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> FreedPSU hp F d st m -> sprivSU F s sv m -> slots_invSU F K s -> dconstSU K d -> dinv d ->
      0 <= rep < k_repeats K -> frm0 fc ->
      implM psegsUS (summaryD ps_so set_so_ps TGT rep d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
                                 (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (lregsSU F rep y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz (ac_cfg F)) x25 x27 y28 y29 y30 y31)
                      FR' (wz SU_RE) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ SummedPSU hp F (snd r) st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m'
             /\ (astr_okSU m -> astr_okSU m'))
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) FR (wz SU_S0) fc None m
            (seg_rom psegsUS)).

  

  Definition frag_RE_keep_stmtSU : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep : Z)
           (any_failed : bool)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> SummedPSU hp F d st m -> sprivSU F s sv m -> slots_invSU F K s -> flags_slotsSU s any_failed ->
      dconstSU K d -> 0 <= rep < k_repeats K ->
      evt psegsUS
        (fun ms' => exists (m' : mem) (s' : pslotsSU),
             ms' = MS (hregsSU F (rep + 1) rep x1 x5 x6 x7 (wz (k_repeats K - 1)) x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31)
                      FR (wz (if rep + 1 =? k_repeats K then SU_X else SU_REPEAT_HEAD)) fc None m' (seg_rom psegsUS)
             /\ RepHeadPSU F d st m' /\ sprivSU F s' sv m' /\ slots_invSU F K s'
             /\ flags_slotsSU s' (any_failed || d_failed d)
             /\ presSU F (winSpSU F) m m'
             /\ (astr_okSU m -> astr_okSU m'))
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz (ac_cfg F)) x25 x27 x28 x29 x30 x31) FR (wz SU_RE) fc None
            m (seg_rom psegsUS)).
End FragsSREKSU.
