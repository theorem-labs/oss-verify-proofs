(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import tr_hget_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require tr_hget_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS hget0_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A58_walks GzArmCallP GzArmCallPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzCallP SchedRepS ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap ZliftBremsS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzCloseRunNoWf GzCloseRunS GzCloseRunQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmtS GzCloseHinvP GzInHeapS ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From Stdlib Require Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A58.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A58_case S_A58_k0 S_A58_k1 S_A58_k3r S_A58_k3c S_A58_k3w.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.


#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ArmS58.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.


  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS) librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_DROP_GZ : LR_DROP_GZ_lawS librep.
  Hypothesis Z58S : zstepS 58%N = GzCloseArmS.op_gz_close raw_malloc raw_free ps_so set_so_ps.

  Hypothesis GZ_COMP_L_NW : GzRunNoWf.gz_comp_run_L_stmt_nowf.
  Hypothesis GZ_COMP_BUFS_NW : GzRunNoWf.gz_comp_run_bufs_stmt_nowf.
  Hypothesis GZ_ZERO_FINE_NW : GzRunNoWf.gz_zero_run_fine_stmt_nowf.

  Hypothesis GZCLOSE : GzCloseS.gzclose_spec_s_stmt psegsS AddrPS.d_fabsent AddrPS.f_gzclose RHEAP PSpPres.rpres
    LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
    LibBlkMap.bmap gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_R : GzCloseS.gzclose_r_spec_s_stmt psegsS AddrPS.d_fabsent AddrPS.f_gzclose_r RHEAP PSpPres.rpres
    LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
    LibBlkMap.bmap gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_W : GzCloseS.gzclose_w_spec_s_stmt psegsS AddrPS.d_fabsent AddrPS.f_gzclose_w RHEAP PSpPres.rpres
    LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
    LibBlkMap.bmap gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_R_MIS : GzCloseS.gzclose_r_mis_spec_s_stmt psegsS AddrPS.f_gzclose_r gz_defrep gz_infrep gz_rhinv.
  Hypothesis GZCLOSE_W_MIS : GzCloseS.gzclose_w_mis_spec_s_stmt psegsS AddrPS.f_gzclose_w gz_defrep gz_infrep gz_rhinv.
  Hypothesis NFDS : TrampSysStmtS.tramp_sysm_nfds_stmtS.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.

  Hypothesis GZHC : GzCloseHinvP.GZ_HINV_CLOSEOK gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsS).


  Hypothesis BK58S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 58%N.
  Hypothesis BKK58S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 58%N.


  Theorem gz_close_coreS :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 58%N.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC.
    unfold arm_stmtSx. intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      sv loc FR fc m H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 FS0 H12 H13.
    first [pose proof (fun HK => proj1 (FS0 HK)) as FS | pose proof FS0 as FS].
    destruct (S_A58_case.case58_cover d) as [C|[C|[C|[C|C]]]].
    - exact (@S_A58_k0.core58_K0 rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC F d C
               s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
               H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 FS H12 H13).
    - exact (@S_A58_k1.core58_K1 rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC F d C
               s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
               H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 FS H12 H13).
    - exact (@S_A58_k3r.core58_K3R rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC F d C
               s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
               H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 FS H12 H13).
    - exact (@S_A58_k3c.core58_K3C rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC F d C
               s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
               H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 FS H12 H13).
    - exact (@S_A58_k3w.core58_K3W rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC F d C
               s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
               H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 FS H12 H13).
  Qed.


  Theorem S_A58_proof : S_A58.S_A58_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using rc zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv librep hp LR_FRAME LR_FRAME_S LR_VM LR_KINDS LR_HP_NONE LR_HP_NZ LR_BLKS LR_ZTINV LR_DROP_GZ Z58S GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW GZCLOSE GZCLOSE_R GZCLOSE_W GZCLOSE_R_MIS GZCLOSE_W_MIS NFDS TW NOTE GZHC BK58S BKK58S.
    unfold S_A58.S_A58_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 58%N
             gz_close_coreS BK58S BKK58S).
  Qed.
End ArmS58.
