(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import AddrPS DPSImg SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS.

Section TailReport.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LRF : LR_FRAME_lawS librep.
  Hypothesis LRV : LR_VM_lawS librep.
  Hypothesis TW : towrite_stmt.
  Hypothesis REPORT : report_siteGPS_stmt.           
  #[local] Abbreviation mem := (word -> option byte).

  Definition S_TAIL_E1 : Z := AddrPS.f_dsl_step + 0x1894.
  Definition S_TAIL_E2 : Z := AddrPS.f_dsl_step + 0x323c.
  Definition S_TAIL_RA : Z := AddrPS.f_dsl_step + 0x3240.      

  

  Definition tail_report_postS (F : actxS) (d : DS) (c : vmc) (L : list Z) (m : mem)
      (x8 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR (wz S_TAIL_RA) (wz (ac_sp F - S_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 (wz 0)
                   a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (wz S_DEPI) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ snd r = vnote_d_S true L d
      /\ MemInvSc librep hp F (snd r) st' m' (vnote_vmc_f_S true L c (zlength L) (vnote_emitted_S c (zlength L)))
      /\ presS F (winVS F) m m'
      /\ munch (noteW_GS F (ac_sp F - S_DS_FRAME)) m m' /\ wmono psegsS m m'.

  

  Definition S_TAIL_REPORT_E2_stmt : Prop :=
    forall (F : actxS) (d : DS) (st : PState) (m : mem) (c : vmc)
           (W rv P : Z) (what p : list Z)
           (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      let SPD := ac_sp F - S_DS_FRAME in
      sactx_ok F -> MemInvSc librep hp F d st m c ->
      SPD mod 16 = 0 -> ac_lo F + S_VNOTE_DEPTH <= SPD ->
      str_static_S W what = true -> (length what <= 64)%nat ->
      -2^31 <= rv < 2^31 ->
      Forall (fun b => 0 <= b < 256) p -> u8ro psegsS m P (F_fmt_fp_lib.zb p) -> 0 <= P -> P + zlength p < 2^64 ->
      d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      implM psegsS (zreport ps_so set_so_ps what rv p d) st
        (tail_report_postS F d c (firstn 239 (report_line what rv p)) m x8 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz W) (wz rv) (wz P)
                 (wz (zlength p)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz S_TAIL_E2) fc None m (seg_rom psegsS)).

   
  Definition S_TAIL_REPORT_E1_stmt : Prop :=
    forall (F : actxS) (d : DS) (st : PState) (m : mem) (c : vmc)
           (W rv P : Z) (what p : list Z)
           (x1 x5 x6 x7 x8 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      let SPD := ac_sp F - S_DS_FRAME in
      sactx_ok F -> MemInvSc librep hp F d st m c ->
      SPD mod 16 = 0 -> ac_lo F + S_VNOTE_DEPTH <= SPD ->
      str_static_S W what = true -> (length what <= 64)%nat ->
      -2^31 <= rv < 2^31 ->
      Forall (fun b => 0 <= b < 256) p -> u8ro psegsS m P (F_fmt_fp_lib.zb p) -> 0 <= P -> P + zlength p < 2^64 ->
      d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      implM psegsS (zreport ps_so set_so_ps what rv p d) st
        (tail_report_postS F d c (firstn 239 (report_line what rv p)) m x8 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 (wz P) (wz (ac_sp F + S_V_OFF)) (wz W) (wz rv) x13
                 (wz (zlength p)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz S_TAIL_E1) fc None m (seg_rom psegsS)).
End TailReport.
