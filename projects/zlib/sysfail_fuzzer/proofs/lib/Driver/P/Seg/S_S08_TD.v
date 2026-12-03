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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition S_TD_OHEAD : Z := (addr! (AddrPS.f_target_run + 0xd48)).
Definition S_TD_ISTEP : Z := (addr! (AddrPS.f_target_run + 0xd54)).
Definition S_TD_ITAIL : Z := (addr! (AddrPS.f_target_run + 0xd68)).
Definition S_TD_OTAIL : Z := (addr! (AddrPS.f_target_run + 0xd74)).
Definition S_TD2_STEP : Z := (addr! (AddrPS.f_target_run + 0xd80)).
Definition S_TD2_TAIL : Z := (addr! (AddrPS.f_target_run + 0xd8c)).

Section FragsS.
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
  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).    
  #[local] Abbreviation MINV := (MemInvS librep hp).

  

  Definition frag_TD_head_stmtS : Prop :=
    forall (F : actxS) (m : mem) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      evt psegsS (fun ms' => ms' = MS (lregsS F x1 x5 x6 x7 (wz 64) (wz 64) x11 x12 x13 x14 x15 x16 x17 (wz 0)
                                              (wz (ac_sp F + S_VH_OFF)) x26 x28 x29 x30 x31)
                                      FR (wz S_TD_ISTEP) fc None m (seg_rom psegsS))
          (MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_TD_HEAD) fc None m
              (seg_rom psegsS)).
   
  Definition frag_TD_ohead_stmtS : Prop :=
    forall (F : actxS) (k : Z) (m : mem) (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      evt psegsS (fun ms' => ms' = MS (lregsS F x1 x5 x6 x7 (wz k) (wz k) x11 x12 x13 x14 x15 x16 x17 (wz 0)
                                              (wz (ac_sp F + S_VH_OFF)) x26 x28 x29 x30 x31)
                                      FR (wz S_TD_ISTEP) fc None m (seg_rom psegsS))
          (MS (lregsS F x1 x5 x6 x7 x8 (wz k) x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_TD_OHEAD) fc None m
              (seg_rom psegsS)).
   
  Definition frag_TD1_body_stmtS : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS) (k i : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> MINV F d st m -> sprivS F s sv m -> dconstS K d -> dinv d -> 1 <= k <= 64 -> 0 <= i < 16 -> frm0 fc ->
      ExitKitP.exit_kitP m -> d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->    
      implM psegsS (bindD (handle_at (Z.to_N i)) (fun e => if h_kind e =? k then dsl_hclear KILL (Z.to_N i) else ret tt) d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                                 (fc' : bv 32) (m' : mem),
             ms' = MS (lregsS F y1 y5 y6 y7 (wz k) y10 y11 y12 y13 y14 y15 y16 y17 (wz i) (wz (ac_sp F + S_VH_OFF + 24 * i)) x26
                              y28 y29 y30 y31)
                      FR' (wz S_TD_ITAIL) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m'
             /\ dinv (snd r) /\ SpinePure.td1_rel k (Z.to_N i) d (snd r)
             /\ ExitKitP.exit_kitP m' /\ d_alloc_n (snd r) <= d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S)
        (MS (lregsS F x1 x5 x6 x7 (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz (ac_sp F + S_VH_OFF + 24 * i)) x26
                    x28 x29 x30 x31)
            FR (wz S_TD_ISTEP) fc None m (seg_rom psegsS)).
   
  Definition frag_TD_itail_stmtS : Prop :=
    forall (F : actxS) (k i : Z) (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      0 <= ac_sp F -> ac_sp F + S_TR_FRAME <= 2^64 -> 0 <= i < 16 ->
      evt psegsS (fun ms' => ms' = MS (lregsS F x1 x5 x6 x7 (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1))
                                              (wz (ac_sp F + S_VH_OFF + 24 * (i + 1))) x26 x28 x29 x30 x31)
                                      FR (wz (if i + 1 <? 16 then S_TD_ISTEP else S_TD_OTAIL)) fc None m (seg_rom psegsS))
          (MS (lregsS F x1 x5 x6 x7 (wz k) x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz (ac_sp F + S_VH_OFF + 24 * i)) x26
                      x28 x29 x30 x31)
              FR (wz S_TD_ITAIL) fc None m (seg_rom psegsS)).
  

  Definition frag_TD_otail_stmtS : Prop :=
    forall (F : actxS) (k : Z) (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      1 <= k <= 64 ->
      evt psegsS (fun ms' => ms' = MS (lregsS F x1 x5 x6 x7 (wz k) (wz (k - 1)) x11 x12 x13 x14 x15 x16 x17
                                              (if 1 <? k then x20 else wz 0) x25 x26 x28 x29 x30 x31)
                                      FR (wz (if 1 <? k then S_TD_OHEAD else S_TD2_STEP)) fc None m (seg_rom psegsS))
          (MS (lregsS F x1 x5 x6 x7 (wz k) x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31) FR (wz S_TD_OTAIL) fc None m
              (seg_rom psegsS)).
   
  Definition frag_TD2_body_stmtS : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS) (i : Z)
           (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> MINV F d st m -> sprivS F s sv m -> dconstS K d -> dinv d -> 0 <= i < 16 -> frm0 fc ->
      ExitKitP.exit_kitP m -> d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 ->    
      implM psegsS (dsl_hclear KILL (Z.to_N i) d) st
        (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                                 (fc' : bv 32) (m' : mem),
             ms' = MS (lregsS F y1 y5 y6 y7 x8 y10 y11 y12 y13 y14 y15 y16 y17 (wz i) x25 x26 y28 y29 y30 y31)
                      FR' (wz S_TD2_TAIL) fc' None m' (seg_rom psegsS)
             /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m'
             /\ dinv (snd r) /\ SpinePure.hclear_rel (Z.to_N i) d (snd r)
             /\ ExitKitP.exit_kitP m' /\ d_alloc_n (snd r) <= d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S)
        (MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x25 x26 x28 x29 x30 x31) FR (wz S_TD2_STEP) fc None m
            (seg_rom psegsS)).
   
  Definition frag_TD2_tail_stmtS : Prop :=
    forall (F : actxS) (i : Z) (m : mem) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      0 <= i < 16 ->
      evt psegsS (fun ms' => ms' = MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz (i + 1)) x25 x26 x28 x29 x30 x31)
                                      FR (wz (if i + 1 <? 16 then S_TD2_STEP else S_E0)) fc None m (seg_rom psegsS))
          (MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x25 x26 x28 x29 x30 x31) FR (wz S_TD2_TAIL) fc None m
              (seg_rom psegsS)).
End FragsS.
