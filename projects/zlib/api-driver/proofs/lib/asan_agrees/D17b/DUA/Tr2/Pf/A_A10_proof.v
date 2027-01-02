(*                           (row A_A10 OWNER,                     ): THE ROW PROOF D17b/DUA/Tr2/Pf/A_A10_proof.v of
                   EDITION 2 (       RA-1): Seg.A_A10.A_A10_stmt = ArmBudAS.arm_stmtAxTSB .. (LibRepA.librepA ZdRepA.srep_defA
   ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 10. Theorem A_A10_body is that statement's body, word for word;
   Theorem A_A10_proof closes the row. The core is my r2 A10_topA.arm10_AxT (ArmStmtA.arm_stmtAxT at the instance: the
   head A10_topZA, the call A10_topCA, the tail A10_topTA, over the r2 walk A10_segA = A10_segA1 + A10_segA2), lifted by
   ArmBudAS.arm_stmtAxTSB_ofT with BK10 / BKK10 stated at the start-state premise BudKeepC.PSd and its MemInvA -> PS
   premise by ZdBudLiftA.MPS_A (as          's A_A06_proof edition 2; the 11-15 route lifted the deflate arms at PSd).
   Section hypotheses: A10_topA's (the arm-family equation, the shadow law and the image ranges, the sites, the image
   facts, the frame laws), word for word, plus BK10 / BKK10 (   ). No admitted proof, no axiom, no parameter. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA ZRepA FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_nsiteSo A_rsiteSo A_notemsgS A_kcurDS A_wdsiteS A_stageSo A_refileS A_refileOS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A10_segA A10_topA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.   (* the lift (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A10.   (* the row's statement, edition 2 (RA-1) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require BudKeepC.   (* PSd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdBudLiftA.   (* MPS_A *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.

(** ===== THE RA-1 INSTANCE (                edition 2) AND THE BUDGET LIFT (   ) ===== *)
Section A10Inst.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** A10_topA's Section hypotheses, word for word *)
  Hypothesis Z10 : zstepD 10%N = ZArmsGen.op_def_push_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA
                        AI glob_shzA.
  Hypothesis REFILEO : A_refileOS.refile_def_outA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
                         LibRepA.hpA AI glob_shzA.
  Hypothesis DEFL : ZdDeflW4A.deflate_hkGA AI ZRepA.HKA_FA.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis GS_FL10 : forall m, glob_shzA m -> shz psegs m A10_segA.A_FLUSHES10 28.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis MSITE : A_notemsgS.note_msg_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KCUR : A_kcurDS.keep_cur_defA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis ZERRA : forall (m : mem) err p, mem_inv psegs m -> glob_shzA m -> -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
      (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 < p mod 2^64 /\ A_notemsgS.msg_strA m (p mod 2^64) (ZApiMisc.zmsg (MSG_ERR err)).
  Hypothesis GS_SW10 : forall m, glob_shzA m -> shz psegs m A10_segA.A10_SWTAB 28.
  (** the budget facts the lift takes (   ), at the start-state premise BudKeepC.PSd *)
  Hypothesis BK10 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 10%N.
  Hypothesis BKK10 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 10%N.

  (**                 edition 2's A_A10_stmt, its body word for word *)
  Theorem A_A10_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 10%N.
  Proof.
    eapply ArmBudAS.arm_stmtAxTSB_ofT with (PS := BudKeepC.PSd);
      [ intros; eapply ZdBudLiftA.MPS_A; eassumption | eapply A10_topA.arm10_AxT; eassumption
      | exact BK10 | exact BKK10 ].
  Qed.

                                           
  Theorem A_A10_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A10.A_A10_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A10.A_A10_stmt. exact A_A10_body. Qed.
End A10Inst.
