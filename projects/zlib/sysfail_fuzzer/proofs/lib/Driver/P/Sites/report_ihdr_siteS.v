(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep SSpFrame SSpInv ArmStmtS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RihLinesS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepRih_r2.    
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS_S := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ReportIhdrSiteS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS_S -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  

  Definition S_RIH_DEPTH : Z := 48 + S_VNOTE_DEPTH.    

   
  Definition vnotes_d_S (ls : list (list Z)) (d : DS_S) : DS_S := fold_left (fun d l => vnote_d_S true l d) ls d.
  Definition vnotes_vmc_S (ls : list (list Z)) (c : vmc) : vmc :=
    fold_left (fun c l => vnote_vmc_f_S true l c (zlength l) (vnote_emitted_S c (zlength l))) ls c.

   
  Definition rih_postS (F : actxS) (sp : Z) (d : DS_S) (c : vmc) (m : (word -> option byte)) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS_S -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ snd r = vnotes_d_S (rih_lines (d_t d)) d
      /\ MemInvSc librep hp F (snd r) st' m' (vnotes_vmc_S (rih_lines (d_t d)) c)
      /\ rw_cells psegsS m' sp frame
      /\ presS F (winVS F) m m'
      /\ munch (noteW_GS F sp) m m' /\ wmono psegsS m m'.

  

  Definition report_ihdr_siteS_body : Prop :=
    forall F (sp : Z) (d : DS_S) st m c (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> MemInvSc librep hp F d st m c ->
    rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - S_DS_FRAME ->    
    ac_lo F + S_RIH_DEPTH <= sp ->
    d_out_bytes d + 4 * 239 < 2^63 -> frm0 fc ->
    implM psegsS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr ps_so set_so_ps (DslBytes.s "hdr"%string) d) st
      (rih_postS F sp d c m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) x11 x12 x13 x14
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrPS.f_report_ihdr) fc None m
          (seg_rom psegsS)).
End ReportIhdrSiteS.

 
Definition report_ihdr_siteS_stmt {rc : runConstT} : Prop :=
  forall librep hp, LR_FRAME_lawS librep -> LR_VM_lawS librep ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepRih_r2.LR_RIH_stmt librep -> towrite_stmt ->
    report_ihdr_siteS_body librep hp.
