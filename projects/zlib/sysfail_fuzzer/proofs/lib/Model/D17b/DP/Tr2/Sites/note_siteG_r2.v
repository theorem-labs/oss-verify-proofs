(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Pf Require Pf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sp Require P_vnote PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).



Abbreviation P_DSL_NOTE_r2 := P_vnote.P_DSL_NOTE (only parsing).
Abbreviation P_VNOTE_DEPTH_r2 := P_vnote.P_VNOTE_DEPTH (only parsing).
Abbreviation DSL_OUT_MAX_r2 := P_vnote.DSL_OUT_MAX (only parsing).
Abbreviation DSL_LINE_CLIP_r2 := P_vnote.DSL_LINE_CLIP (only parsing).
Abbreviation vnote_emitted_r2 := P_vnote.vnote_emitted (only parsing).
Abbreviation vnote_vmc_f_r2 := P_vnote.vnote_vmc_f (only parsing).
Abbreviation vnote_d_r2 := PA_model.vnote_d (only parsing).
Abbreviation fmt_static_r2 := Pf_iface.fmt_static (only parsing).
Abbreviation str_pad_r2 := Pf_iface.str_pad (only parsing).
Abbreviation str_static_r2 := Pf_iface.str_static (only parsing).
Abbreviation arg_static_r2 := Pf_iface.arg_static (only parsing).
Abbreviation args_static_r2 := Pf_iface.args_static (only parsing).

Section NoteSiteGr2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).

   
  Definition noteW_G_r2 (F : actxP) (sp : Z) : list (Z * Z) :=
    [(ac_lo F, sp); (ac_sp F + P_V_OFF + 144, ac_sp F + P_V_OFF + 168); (AddrP.d___stdout_FILE, AddrP.d___stdout_FILE + 232);
     ((addr! (AddrP.d_stdout__buf + 0x8)), (addr! (AddrP.d_stdout__buf + 0x8)) + 1024)].

   
  Definition noteG_post_r2 (F : actxP) (sp : Z) (d : DS) (c : vmc) (l : list Z) (m : mem) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : unit * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ snd r = vnote_d_r2 true l d
      /\ MemInvPc librep hp F (snd r) st' m' (vnote_vmc_f_r2 true l c (zlength l) (vnote_emitted_r2 c (zlength l)))
      /\ rw_cells psegs m' sp frame
      /\ presP F (winVP F) m m'
      /\ munch (noteW_G_r2 F sp) m m' /\ wmono psegs m m'.

  

  Definition note_siteG_r2_body : Prop :=
    forall F (sp : Z) (d : DS) st m c (fmt line : list Z) (args : list parg) (A : Z) (stw : list word) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 -> ac_lo F + P_VNOTE_DEPTH_r2 <= sp ->
    bytes_at psegs m sp (u64s stw) ->
    fmt_static_r2 A fmt = true -> args_static_r2 ([x12; x13; x14; x15; x16; x17] ++ stw) args -> renders fmt args line ->
    fp_calls (length fmt) fmt args = [] -> 1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line ->
    sp + 8 * zlength stw <= ac_sp F + 520 ->    
    d_out_bytes d + 239 < 2^63 -> frm0 fc ->
    implM psegs (znote ps_so set_so_ps line d) st
      (noteG_post_r2 F sp d c line m frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz A) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_NOTE_r2) fc None m (seg_rom psegs)).
End NoteSiteGr2.

 
Definition LR_FRAME_law (P : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) : Prop :=
  forall m m' d ps LA LBL, P m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> P m' d ps LA LBL.
Definition LR_VM_law (P : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) : Prop :=
  forall m d d' ps LA LBL, P m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> P m d' ps LA LBL.



Definition note_siteG_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    LR_FRAME_law librep -> LR_VM_law librep -> towrite_stmt -> note_siteG_r2_body librep hp.
