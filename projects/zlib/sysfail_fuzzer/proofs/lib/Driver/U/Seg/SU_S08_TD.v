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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition SU_TD_OHEAD : Z := (addr! (AddrUS.f_target_run + 0xa44)).
Definition SU_TD_ISTEP : Z := (addr! (AddrUS.f_target_run + 0xa50)).
Definition SU_TD_ITAIL : Z := (addr! (AddrUS.f_target_run + 0xa64)).
Definition SU_TD_OTAIL : Z := (addr! (AddrUS.f_target_run + 0xa70)).
Definition SU_TD2_STEP : Z := (addr! (AddrUS.f_target_run + 0xa7c)).
Definition SU_TD2_TAIL : Z := (addr! (AddrUS.f_target_run + 0xa88)).

Section FragsSU.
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

  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).    
  #[local] Abbreviation MINV := (MemInvSU librep hp).

  

  Definition frag_TD_head_stmtSU : Prop :=
    forall (F : actxSU) (rep : Z) (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      evt psegsUS (fun ms' => ms' = MS (lregsSU F rep x1 x5 x6 x7 (wz 64) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz 64)
                                               (wz (ac_sp F + SU_VH_OFF)) x28 x29 x30 x31)
                                       FR (wz SU_TD_ISTEP) fc None m (seg_rom psegsUS))
          (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) FR (wz SU_TD_HEAD) fc None m
              (seg_rom psegsUS)).
   
  Definition frag_TD_ohead_stmtSU : Prop :=
    forall (F : actxSU) (rep k : Z) (m : mem) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      evt psegsUS (fun ms' => ms' = MS (lregsSU F rep x1 x5 x6 x7 (wz k) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz k)
                                               (wz (ac_sp F + SU_VH_OFF)) x28 x29 x30 x31)
                                       FR (wz SU_TD_ISTEP) fc None m (seg_rom psegsUS))
          (MS (lregsSU F rep x1 x5 x6 x7 (wz k) x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) FR (wz SU_TD_OHEAD) fc None
              m (seg_rom psegsUS)).
   
  Definition frag_TD1_body_stmtSU : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep k i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> MINV F d st m -> sprivSU F s sv m -> dconstSU K d -> dinv d -> 1 <= k <= 64 -> 0 <= i < 16 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m ->
      d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31 ->    
      implM psegsUS (bindD (handle_at (Z.to_N i)) (fun e => if h_kind e =? k then dsl_hclear KILL (Z.to_N i) else ret tt) d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                                 (fc' : bv 32) (m' : mem),
             ms' = MS (lregsSU F rep y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz k) (wz (ac_sp F + SU_VH_OFF + 24 * i))
                               y28 y29 y30 y31)
                      FR' (wz SU_TD_ITAIL) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m'
             /\ dinv (snd r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.td1_rel k (Z.to_N i) d (snd r)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m'
             /\ d_alloc_n (snd r) <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S)
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (ac_sp F + SU_VH_OFF + 24 * i))
                     x28 x29 x30 x31)
            FR (wz SU_TD_ISTEP) fc None m (seg_rom psegsUS)).
   
  Definition frag_TD_itail_stmtSU : Prop :=
    forall (F : actxSU) (rep k i : Z) (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      0 <= ac_sp F -> ac_sp F + SU_TR_FRAME <= 2^64 -> 0 <= i < 16 ->
      evt psegsUS (fun ms' => ms' = MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1)) (wz k)
                                               (wz (ac_sp F + SU_VH_OFF + 24 * (i + 1))) x28 x29 x30 x31)
                                       FR (wz (if i + 1 <? 16 then SU_TD_ISTEP else SU_TD_OTAIL)) fc None m (seg_rom psegsUS))
          (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (ac_sp F + SU_VH_OFF + 24 * i))
                       x28 x29 x30 x31)
              FR (wz SU_TD_ITAIL) fc None m (seg_rom psegsUS)).
  

  Definition frag_TD_otail_stmtSU : Prop :=
    forall (F : actxSU) (rep k : Z) (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      1 <= k <= 64 ->
      evt psegsUS (fun ms' => ms' = MS (lregsSU F rep x1 x5 x6 x7 (wz (k - 1)) x11 x12 x13 x14 x15 x16 x17
                                               (if 1 <? k then x20 else wz 0) (wz k) x27 x28 x29 x30 x31)
                                       FR (wz (if 1 <? k then SU_TD_OHEAD else SU_TD2_STEP)) fc None m (seg_rom psegsUS))
          (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 (wz k) x27 x28 x29 x30 x31) FR (wz SU_TD_OTAIL) fc None
              m (seg_rom psegsUS)).
   
  Definition frag_TD2_body_stmtSU : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> MINV F d st m -> sprivSU F s sv m -> dconstSU K d -> dinv d -> 0 <= i < 16 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m ->
      d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31 ->    
      implM psegsUS (dsl_hclear KILL (Z.to_N i) d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                                 (fc' : bv 32) (m' : mem),
             ms' = MS (lregsSU F rep y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) x25 x27 y28 y29 y30 y31)
                      FR' (wz SU_TD2_TAIL) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m'
             /\ dinv (snd r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel (Z.to_N i) d (snd r)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m'
             /\ d_alloc_n (snd r) <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S)
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x25 x27 x28 x29 x30 x31) FR (wz SU_TD2_STEP) fc None m
            (seg_rom psegsUS)).
   
  Definition frag_TD2_tail_stmtSU : Prop :=
    forall (F : actxSU) (rep i : Z) (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      0 <= i < 16 ->
      evt psegsUS (fun ms' => ms' = MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1)) x25 x27
                                               x28 x29 x30 x31)
                                       FR (wz (if i + 1 <? 16 then SU_TD2_STEP else SU_E0)) fc None m (seg_rom psegsUS))
          (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x25 x27 x28 x29 x30 x31) FR (wz SU_TD2_TAIL) fc None m
            (seg_rom psegsUS)).
End FragsSU.
