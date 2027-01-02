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
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 


 
Definition S_V_FETCH : Z := (addr! (AddrPS.f_target_run + 0x460)).
Definition S_V_SNAP : Z := (addr! (AddrPS.f_target_run + 0x484)).     Definition S_V_ALLOCS : Z := (addr! (AddrPS.f_target_run + 0x59c)).
 
Definition S_V_CHK : Z := (addr! (AddrPS.f_target_run + 0x5bc)).      Definition S_V_UNKNOWN : Z := (addr! (AddrPS.f_target_run + 0x640)).
Definition S_V_DIGEST : Z := (addr! (AddrPS.f_target_run + 0x5f0)).   Definition S_V_COUNT : Z := (addr! (AddrPS.f_target_run + 0x64c)).
Definition S_V_LAST : Z := (addr! (AddrPS.f_target_run + 0x61c)).     Definition S_V_LIVE : Z := (addr! (AddrPS.f_target_run + 0x62c)).
Definition S_V_SLOT : Z := (addr! (AddrPS.f_target_run + 0x608)).     Definition S_V_OBJ : Z := (addr! (AddrPS.f_target_run + 0x664)).
Definition S_V_ALLOC : Z := (addr! (AddrPS.f_target_run + 0x67c)).
 
Definition S_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then S_V_DIGEST else if sub =? 2 then S_V_COUNT else if sub =? 3 then S_V_LAST else if sub =? 4 then S_V_LIVE
  else if sub =? 5 then S_V_SLOT else if sub =? 6 then S_V_OBJ else S_V_ALLOC.
Definition S_T_FAIL : Z := (addr! (AddrPS.f_target_run + 0xbc8)).         
Definition S_T_NOTE_FAIL : Z := (addr! (AddrPS.f_target_run + 0x69c)).    

 
Definition vchk_d (d : DS) : DS := sd_n_chk (sd_pc d (d_pc d + 1)) (d_n_chk d + 1).
 
Definition aroom (d : DS) : Prop := d_n_fail d + 16 < 2^63 /\ d_out_bytes d + 2^16 < 2^63 /\ d_n_chk d + 16 < 2^63.



Section VStmtsS.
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

  

  Definition vpostS (F : actxS) (s : pslotsS) (sv : svregsS) (m : mem) (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31) FR' (wz S_JOIN) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m m'.

  

  Definition V_check_stmtS (sub : Z) : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS)
           (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> MINV F d st m -> sprivS F s sv m -> slots_invS F K s -> dconstS K d -> dinv d -> aroom d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = sub ->
      x10 = wz (ac_pay F) -> x11 = wz (d_fe d) -> x13 = wz (d_pc d) -> x14 = wz (d_pc d - 1) ->
      implM psegsS ((ok <- vop_checkD ps_so set_so_ps TGT sub ;; if ok then ret tt else chk_fail) d) st (vpostS F s sv m)
        (MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
            FR (wz (S_V_ENTRY sub)) fc None m (seg_rom psegsS)).

   
  Definition V_snap_stmtS : Prop :=
    forall (F : actxS) (K : spconstS) (d : DS) (st : PState) (m : mem) (s : pslotsS) (sv : svregsS)
           (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okS F K -> MINV F d st m -> sprivS F s sv m -> slots_invS F K s -> dconstS K d -> dinv d -> aroom d -> frm0 fc ->
      implM psegsS (dsl_snapD ps_so set_so_ps TGT d) st (vpostS F s sv m)
        (MS (lregsS F x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
            FR (wz S_V_SNAP) fc None m (seg_rom psegsS)).

  

  Definition chk_midS (F : actxS) (s : pslotsS) (sv : svregsS) (m0 : mem) (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsS F y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y26 y28 y29 y30 y31) FR' (wz (if fst r then S_JOIN else S_T_FAIL)) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivS F s sv m' /\ presS F (winSpS F) m0 m' /\ d_n_fail (snd r) + 2 < 2^63.
End VStmtsS.
