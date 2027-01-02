(*                        DRAFT for           (            ; writer line (c),                     ): THE PROOF OF ROW A_A26
   (ASan arm 26, dsl.c OP_CHECKSUM, inlined in target_run of the r2 ASan pin).           builds, checks and PUBLISHES
   this row over       alone after placement (   ; the row is never PROVISIONAL).
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A26_proof.
   Statement:       Seg/A_A26 EDITION 2 (        ): A_A26_stmt := ArmBudAS.arm_stmtAxTSB ..
   (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 26. Theorem A_A26_body
   is that statement's body, word for word; Theorem A_A26_proof : Seg.A_A26.A_A26_stmt closes the row.
   Route (Pf/A_A14_proof l.236-254's lift): the core Sp/A26A.arm26_A (ArmStmtA.arm_stmtA at k = 26) ->
   ArmStmtA.arm_stmtAx_of -> ArmBudAS.arm_stmtAxTSB_ofX with PS := fun _ => True and BK26 / BKK26 (   ).
   SECTION FORM (RULING RA-2, A_A14's forms): LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA; the representation laws
   are the placed instance's (A26A uses A_libfullA's), not hypotheses; the remaining Section hypotheses: the op equation
   Z26 (ZArmsGen.op_checksum), the sites STAGE (A_stageSo.stage_siteAo_stmt) / NSITE (A_nsiteSo.note_siteAo_stmt), the
   checksum call site CKA (Sites.CkCallA_r2.ck_callA_r2), the crc tables' zero shadow GS_CK, and BK26 / BKK26. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_stageSo A_nsiteSo A26A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2 CkCallA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA ArmBudA2 ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A26.   (* the row's statement, edition 2 (RA-1) *)
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation mem := (word -> option byte).

Section A26Top.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.

  (** the arm family has op_checksum at index 26 (op 26 is not among r2's changed ops) *)
  Hypothesis Z26 : zstepD 26%N = ZArmsGen.op_checksum psa_so set_so_psa.
  (** RA-2: the ASan Section-variable laws, one bundle *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the sites the core cites (A26A's Section hypotheses, word for word) *)
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis CKA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.CkCallA_r2.ck_callA_r2.

  (** the budget lift's two pure model facts for op 26 (   ; the composition discharges them,    ) *)
  Hypothesis BK26 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.
  Hypothesis BKK26 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 26%N.

  (** Seg/A_A26 edition 2's A_A26_stmt, its body word for word *)
  Theorem A_A26_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 26%N.
  Proof.
    apply (ArmBudAS.arm_stmtAxTSB_ofX RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA
             (fun _ => True) 26%N (fun _ _ _ _ _ _ => I)); [| exact BK26| exact BKK26].
    apply ArmStmtA.arm_stmtAx_of.
    exact (A26A.arm26_A RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA Z26 LAWS STAGE NSITE GS_CK CKA).
  Qed.

  (** THE ROW:       Seg/A_A26 edition 2 *)
  Theorem A_A26_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A26.A_A26_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A26.A_A26_stmt. exact A_A26_body. Qed.
End A26Top.
