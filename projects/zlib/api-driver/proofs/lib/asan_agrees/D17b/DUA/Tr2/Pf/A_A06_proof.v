(*                     (            ;    ,     ;        RA-1 / RA-2;                  ): THE PROOF OF ROW A_A06 (ASan arm 6,
   dsl.c OP_DEF_SETDICT, inlined in target_run of the r2 ASan pin         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A06_proof.
   Statement:                 EDITION 2 (        , placed in       round l0bj): A_A06_stmt := ArmBudAS.arm_stmtAxTSB ..
   (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 6.
   Route: the arm's top is the r2 library text D17b/DUA/Tr2/Sp/A6_setdictA.v (        's r2 port of           's e12 base;
   theorem setdict6_AxT at the instance, Section form RA-2: the LAWS bundle, the site statements WSITE / STAGE / NOTE /
   SDICT / REFILE, GS_CK and Z6). This text lifts it by ArmBudAS.arm_stmtAxTSB_ofT (PS := fun _ => True) with op 6's two
   budget keep facts BK6 / BKK6 as Section hypotheses (                   no placed ASan keep fact for op 6; the ASan
   BudConcA / BlkConcA are unported C2 texts; as          's A_A23_proof takes BK23 / BKK23). Theorem A_A06_body is the
   statement's body word for word; Theorem A_A06_proof : Seg.A_A06.A_A06_stmt closes the row. Imports: A6_setdictA's, so
   the Section hypotheses read as there.
   EDITION 2 (SUPERSEDES         ;           's       , the lead's check): op 6's two budget keep facts BK6 / BKK6 are
   stated at the start-state premise BudKeepC.PSd (edition 1: at (fun _ => True), which asks for the strongest keep;
   the only placed arm-6 block keep is BlkConcA.blk_keep_setdictA at PSd), and the lift is ArmBudAS.arm_stmtAxTSB_ofT
   with PS := BudKeepC.PSd, its MemInvA -> PS premise by ZdBudLiftA.MPS_A (the 11-15 route:         ZdBudLiftA lifted
   arm 6 at PSd). A_A06_stmt is unchanged; only the two     premises are weaker. *)
(* imports and local abbreviations: D17b/DUA/Tr2/Sp/A6_setdictA.v l.26-73, word for word *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 DeflInvBk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A6_bk.   (* setdict keeps bk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A6_lineA.   (*          r2: the note line (                row 14; was the UBSan D17b.DU.Sp.A6) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A8_tailA A8_axA A_nsiteS A_wdsiteS A_stageSo A_ksiteA ShadowKitA ArmKitM1A ArmKitM2A A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKitS A4_ubA A38_kitA A6_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (*          r2: RA-2's LAWS bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.   (*          r2: A_SCD_BASE + 52 = sc_dict *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.   (*          r2: the SKIP close (         ,         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A16_walk.   (* A16_SKIP = target_run+0x2ba0 *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A6_setdictA.   (* the arm's top (setdict6_AxT) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA2 ArmBudAS.   (* the RA-1 instance's lift *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A06.   (* the row's statement, edition 2 (RA-1) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require BudKeepC.   (* edition 2: PSd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdBudLiftA.   (* edition 2: MPS_A *)

Section A06Inst.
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
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** A6_setdictA's Section hypotheses, at the instance (as there) *)
  Hypothesis Z6 : zstepD 6%N = ZArmsGen.op_def_setdict (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis SDICT : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.deflateSetDictionary_stmtA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  (** the budget lift's two pure model facts for op 6 (   ; the composition discharges them, as for every A arm),
      edition 2: at the start-state premise BudKeepC.PSd (BlkConcA.blk_keep_setdictA / bud_keep_dfA weakened) *)
  Hypothesis BK6 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 6%N.
  Hypothesis BKK6 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 6%N.

  (**                 edition 2's A_A06_stmt, its body word for word *)
  Theorem A_A06_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 6%N.
  Proof.
    eapply ArmBudAS.arm_stmtAxTSB_ofT with (PS := BudKeepC.PSd);
      [ intros; eapply ZdBudLiftA.MPS_A; eassumption | eapply A6_setdictA.setdict6_AxT; eassumption
      | exact BK6 | exact BKK6 ].
  Qed.

                                           
  Theorem A_A06_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A06.A_A06_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A06.A_A06_stmt. exact A_A06_body. Qed.
End A06Inst.
