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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep SUSpFrame ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RihLinesS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepRih_r2.    
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS_S := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ReportIhdrSiteSU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS_S -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition SU_RIH_DEPTH : Z := 48 + SU_VNOTE_DEPTH.

   
   
  Definition vnotes_d_SU (ls : list (list Z)) (d : DS_S) : DS_S := fold_left (fun d l => vnote_d_SU true l d) ls d.
  Definition vnotes_vmc_SU (ls : list (list Z)) (c : vmc) : vmc :=
    fold_left (fun c l => vnote_vmc_f_SU true l c (zlength l) (vnote_emitted_SU c (zlength l))) ls c.

   
  Definition rih_postSU (F : actxSU) (sp : Z) (d : DS_S) (c : vmc) (m : (word -> option byte)) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS_S -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc' /\ snd r = vnotes_d_SU (rih_lines (d_t d)) d
      /\ MemInvSUc librep hp F (snd r) st' m' (vnotes_vmc_SU (rih_lines (d_t d)) c)
      /\ rw_cells psegsUS m' sp frame
      /\ presSU F (winVSU F) m m'
      /\ munch (noteW_GSU F sp) m m' /\ wmono psegsUS m m'.

  Definition report_ihdr_siteSU_body : Prop :=
    forall F (sp : Z) (d : DS_S) st m c (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - SU_DS_FRAME ->
    ac_lo F + SU_RIH_DEPTH <= sp ->
    d_out_bytes d + 4 * 239 < 2^63 -> frm0 fc ->
    implM psegsUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr ps_so set_so_ps (DslBytes.s "hdr"%string) d) st
      (rih_postSU F sp d c m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) x11 x12 x13 x14
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrUS.f_report_ihdr) fc None m
          (seg_rom psegsUS)).
End ReportIhdrSiteSU.

 
Definition report_ihdr_siteSU_stmt {rc : runConstT} : Prop :=
  forall librep hp, LR_FRAME_lawSU librep -> LR_VM_lawSU librep -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepRih_r2.LR_RIH_stmt librep -> towrite_stmt ->
    report_ihdr_siteSU_body librep hp.
