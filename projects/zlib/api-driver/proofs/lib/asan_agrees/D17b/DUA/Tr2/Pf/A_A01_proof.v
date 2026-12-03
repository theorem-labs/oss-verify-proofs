(*                      (api r2         , ASan pin         , lps         ): ROW A_A01 = ARM 1 [compress] of the r2 ASan
   target_run, THE TOP. Statement: D17b/DUA/Tr2/Seg/A_A01.v EDITION 2 (       RA-1; md5         ; never edited):
     A_A01_stmt := ArmBudAS.arm_stmtAxTSB .. LIB LibRepA.hpA AI glob_shzA exit_kitA 1, at the composition's instance
     LIB := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
   Proof: the core D17b/DUA/Tr2/Sp/A1A.arm1_AW (r2's ArmStmtAS.arm_stmtAxTS at k = 1 with ONE more premise, last:
   the fake-frame header's four shadow bytes are mapped, the premise arm_stmtAxTSB carries for arm 1), lifted to
   arm_stmtAxTSB by ArmBudAS.arm_stmtAxTSB_of's proof with that premise passed through (ArmBudAS r1: "a top that
   states it (arm 1's) lifts by the same one line"), with the budget keeps BK1 / BKK1.
   The core's Section hypotheses are discharged here: GS_ACI and the nine ACI_* ranges by ONE Section hypothesis
   LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (       RA-2). Section hypotheses LEFT, each the core's (the 11-15
   A1A's) statement word for word: Z1 (op 1 = ZArmsGen.op_compress; r2 did not change op 1), HCI (the hook's image
   ranges), VERSC (compress.c's version string: my A1_versA.versc_globA proves it at GlobShzA.glob_shz_tabA),
   GS_TT / GS_CK (the library's tables' shadow), ZCL (the zlib contract set ZcStmtA.zc_libDA), STAGE / NOTE / REPORT /
   KEEP (the sites), HEAPFK (the allocator law,              ), BK1 / BKK1 (   ). INF_IMG is ZCL's Section variable.
   Every proof here ends in Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts DslMonad ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA ArmBudA2 ArmStmtAS ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_stageSo A_nsiteSo A_rsiteSo A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_A01.   (* the fixed statement, edition 2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

(* the core's ASan-layer law hypotheses, from LAWS *)
Local Ltac laws1 LAWS :=
  first [ exact (AsanLawsA_r2.al_gs_frame _ _ LAWS) | exact (AsanLawsA_r2.al_aci_file _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_buf _ _ LAWS) | exact (AsanLawsA_r2.al_aci_rseg _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_bufh _ _ LAWS) | exact (AsanLawsA_r2.al_aci_dslc _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_errno _ _ LAWS) | exact (AsanLawsA_r2.al_aci_gotstd _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_stdc _ _ LAWS) | exact (AsanLawsA_r2.al_aci_auxv _ _ LAWS)
        | exact (AsanLawsA_r2.al_aci_ssp _ _ LAWS) ].

Section A01P.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the ASan layer's laws (one site statement, RA-2) *)
  Hypothesis LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the core's other Section hypotheses (A1A's, word for word) *)
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis VERSC : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis ZCL : ZcStmtA.zc_libDA AI RESV INF_IMG.
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.stage_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (** the arm's budget keeps (   ) *)
  Hypothesis BK1 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.
  Hypothesis BKK1 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.

  Theorem A_A01_proof : A_A01_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold A_A01_stmt.
    (* the core, its law hypotheses from LAWS *)
    assert (AW : A1A.arm1_stmtAW RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA).
    { eapply A1A.arm1_AW.
      all: first [ laws1 LAWS | exact Z1 | exact HCI | exact VERSC | exact GS_TT | exact GS_CK | exact ZCL | exact STAGE
                 | exact NOTE | exact REPORT | exact KEEP | exact HEAPFK ]. }
    (* the lift: ArmBudAS.arm_stmtAxTSB_of's proof (PS := True), the header premise passed to the core *)
    unfold arm_stmtAxTSB.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
      AOK ESP FP MI FSZ AFR AFK DI AR NOK NLE NSK NB RV Egp Etp Es4 FC XK SM2 TRR TOP HSW BPRE.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    - eapply (ArmBudA.implMDA_tall_and RNG _ s _
                (fun p : (unit * DS) * PStateA => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AW; eassumption.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.BlkLift.tall_and2.
        * eapply ArmBudA2.bud_keepA_act; [exact BK1| exact DI| exact I| exact BPRE].
        * eapply ArmBudA2.blk_keepA_act; [exact BKK1| exact DI| exact I| exact BPRE].
    - intros [u d'] s' RNG' ms' [[FL PO] [BD KD]]. split; [exact FL|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      eapply ArmBudA2.bud_post_of_fl; [eapply ArmBudA2.arm_postA_fl; exact PO| exact BD| exact KD].
  Qed.
End A01P.
