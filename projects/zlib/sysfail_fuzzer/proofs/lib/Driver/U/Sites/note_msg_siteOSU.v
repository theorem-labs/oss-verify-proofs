(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_NOTE_MSG_SU : Z := AddrUS.f_note_msg.

 
Abbreviation zlit_addrP_SU := ZRepU.zlit_addr (only parsing).
Abbreviation zmsgP_SU := ZRepU.zmsgU (only parsing).

 
Definition nm_linePSU (z : zstrm) : list Z :=
  if zs_msg z =? MSG_NULL then s"  msg none" ++ nl else firstn 239 (report_line (s"  msg") 0 (zmsg (zs_msg z))).

Section NoteMsgSiteOSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition note_msg_siteOSU_body : Prop :=
    forall F (sp : Z) (d : DS) st m c (z : zstrm) (pv ma : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - SU_DS_FRAME ->
    ac_lo F + SU_VNOTE_DEPTH <= sp ->
    zmsgP_SU (zs_msg z) = Some ma -> rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (wz ma)] ->
    pv mod 8 = 0 -> 0 <= pv -> pv + 112 <= ac_lo F ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegsUS (ZArmsGen.note_msg ps_so set_so_ps z d) st
      (noteG_postSU librep hp F sp d c (nm_linePSU z) m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_NOTE_MSG_SU) fc None m (seg_rom psegsUS)).
End NoteMsgSiteOSU.

 
Definition note_msg_siteOSU_stmt {rc : runConstT} : Prop :=
  forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop),
    LR_FRAME_lawSU librep -> LR_VM_lawSU librep -> towrite_stmt -> note_msg_siteOSU_body librep hp.
