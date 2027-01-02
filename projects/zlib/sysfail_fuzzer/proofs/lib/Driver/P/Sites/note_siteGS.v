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
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Pf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_vnote PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Abbreviation P_DSL_NOTE_S := P_vnote.P_DSL_NOTE (only parsing).
Abbreviation DSL_OUT_MAX_S := P_vnote.DSL_OUT_MAX (only parsing).
Abbreviation DSL_LINE_CLIP_S := P_vnote.DSL_LINE_CLIP (only parsing).
Abbreviation vnote_emitted_S := P_vnote.vnote_emitted (only parsing).
Abbreviation vnote_vmc_f_S := P_vnote.vnote_vmc_f (only parsing).
Abbreviation vnote_d_S := PA_model.vnote_d (only parsing).
Abbreviation fmt_static_S := Pf_iface.fmt_static (only parsing).
Abbreviation str_pad_S := Pf_iface.str_pad (only parsing).
Abbreviation str_static_S := Pf_iface.str_static (only parsing).
Abbreviation arg_static_S := Pf_iface.arg_static (only parsing).
Abbreviation args_static_S := Pf_iface.args_static (only parsing).

Section NoteSiteGS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).

   
  Definition noteW_GS (F : actxS) (sp : Z) : list (Z * Z) :=
    [(ac_lo F, sp); (ac_sp F + S_V_OFF + 144, ac_sp F + S_V_OFF + 168); (AddrPS.d___stdout_FILE, AddrPS.d___stdout_FILE + 232);
     ((addr! (AddrPS.d_stdout__buf + 0x8)), (addr! (AddrPS.d_stdout__buf + 0x8)) + 1024)].

   
  Definition noteG_postS (F : actxS) (sp : Z) (d : DS) (c : vmc) (l : list Z) (m : mem) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ snd r = vnote_d_S true l d
      /\ MemInvSc librep hp F (snd r) st' m' (vnote_vmc_f_S true l c (zlength l) (vnote_emitted_S c (zlength l)))
      /\ rw_cells psegsS m' sp frame
      /\ presS F (winVS F) m m'
      /\ munch (noteW_GS F sp) m m' /\ wmono psegsS m m'.

  

  Definition note_siteGS_body : Prop :=
    forall F (sp : Z) (d : DS) st m c (fmt line : list Z) (args : list parg) (A : Z) (stw : list word) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> MemInvSc librep hp F d st m c ->
    rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
    sp <= ac_sp F - S_DS_FRAME ->    
    ac_lo F + S_VNOTE_DEPTH <= sp ->
    bytes_at psegsS m sp (u64s stw) ->
    fmt_static_S A fmt = true -> args_static_S ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    sp + 8 * zlength stw <= ac_sp F + S_V_OFF ->
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegsS (znote ps_so set_so_ps line d) st
      (noteG_postS F sp d c line m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + S_V_OFF)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_NOTE_S) fc None m (seg_rom psegsS)).
End NoteSiteGS.



Definition note_siteGS_stmt {rc : runConstT} : Prop :=
  forall (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop),
    LR_FRAME_lawS librep -> LR_VM_lawS librep -> towrite_stmt -> note_siteGS_body librep hp.
