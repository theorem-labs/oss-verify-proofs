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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslRunD DslRunDFacts.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 


 
Definition SU_V_FETCH : Z := (addr! (AddrUS.f_target_run + 0x308)).
Definition SU_V_SNAP : Z := (addr! (AddrUS.f_target_run + 0x324)).     Definition SU_V_ALLOCS : Z := (addr! (AddrUS.f_target_run + 0x434)).
 
Definition SU_V_CHK : Z := (addr! (AddrUS.f_target_run + 0x450)).      Definition SU_V_UNKNOWN : Z := (addr! (AddrUS.f_target_run + 0x4f4)).
Definition SU_V_DIGEST : Z := (addr! (AddrUS.f_target_run + 0x484)).   Definition SU_V_COUNT : Z := (addr! (AddrUS.f_target_run + 0x504)).
Definition SU_V_LAST : Z := (addr! (AddrUS.f_target_run + 0x4c0)).     Definition SU_V_LIVE : Z := (addr! (AddrUS.f_target_run + 0x4d8)).
Definition SU_V_SLOT : Z := (addr! (AddrUS.f_target_run + 0x4a4)).     Definition SU_V_OBJ : Z := (addr! (AddrUS.f_target_run + 0x524)).
Definition SU_V_ALLOC : Z := (addr! (AddrUS.f_target_run + 0x544)).
 
Definition SU_V_ENTRY (sub : Z) : Z :=
  if sub =? 1 then SU_V_DIGEST else if sub =? 2 then SU_V_COUNT else if sub =? 3 then SU_V_LAST else if sub =? 4 then SU_V_LIVE
  else if sub =? 5 then SU_V_SLOT else if sub =? 6 then SU_V_OBJ else SU_V_ALLOC.
Definition SU_T_NOTE_FAIL : Z := (addr! (AddrUS.f_target_run + 0x8cc)).    

 
Definition vchk_d (d : DS) : DS := sd_n_chk (sd_pc d (d_pc d + 1)) (d_n_chk d + 1).
 
Definition aroom (d : DS) : Prop := d_n_fail d + 16 < 2^63 /\ d_out_bytes d + 2^16 < 2^63 /\ d_n_chk d + 16 < 2^63.

Section VStmtsSU.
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
  #[local] Abbreviation MINV := (MemInvSU librep hp).

  

  Definition vpostSU (F : actxSU) (s : pslotsSU) (sv : svregsSU) (rep : Z) (m : mem) (r : unit * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y27 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsSU F rep y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y27 y28 y29 y30 y31) FR' (wz SU_JOIN) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m m'.

  

  Definition V_check_stmtSU (sub : Z) : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> MINV F d st m -> sprivSU F s sv m -> slots_invSU F K s -> dconstSU K d -> dinv d -> aroom d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = sub ->
      implM psegsUS ((ok <- vop_checkD ps_so set_so_ps TGT sub ;; if ok then ret tt else chk_fail) d) st (vpostSU F s sv rep m)
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
            FR (wz (SU_V_ENTRY sub)) fc None m (seg_rom psegsUS)).

   
  Definition V_snap_stmtSU : Prop :=
    forall (F : actxSU) (K : spconstSU) (d : DS) (st : PState) (m : mem) (s : pslotsSU) (sv : svregsSU) (rep : Z)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSU F K -> MINV F d st m -> sprivSU F s sv m -> slots_invSU F K s -> dconstSU K d -> dinv d -> aroom d -> frm0 fc ->
      implM psegsUS (dsl_snapD ps_so set_so_ps TGT d) st (vpostSU F s sv rep m)
        (MS (lregsSU F rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
            FR (wz SU_V_SNAP) fc None m (seg_rom psegsUS)).

  

  Definition chk_midSU (F : actxSU) (s : pslotsSU) (sv : svregsSU) (rep : Z) (m0 : mem) (r : bool * DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y27 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (lregsSU F rep y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y25 y27 y28 y29 y30 y31) FR' (wz (if fst r then SU_JOIN else SU_FAIL_TAIL)) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc' /\ MINV F (snd r) st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m0 m' /\ d_n_fail (snd r) + 2 < 2^63.
End VStmtsSU.
