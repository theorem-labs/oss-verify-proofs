(*                     (claim A_A18; r2 ASan pin         ): THE PROOF OF ROW A_A18 (ASan arm 18, dsl.c OP_INF_HEADER,
   inlined in target_run). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A18_proof.
   Statement:                        (placed): Theorem A_A18_proof : Seg.A_A18.A_A18_stmt closes the row.
   The arm theorem is my D17b/DUA/Tr2/Sp/A18_topA.infhdr_A (ArmStmtAS.arm_stmtAxTS .. 18); this text only LIFTS it, in
   the shape of          's placed                (bcb2ee44) Section A17Inst: ArmBudAS.arm_stmtAxTSB_of0 with the
   budget lift's two pure model facts BK18 / BKK18; the image-range and relro facts of infhdr_A come from        RA-2's
   LAWS bundle (Sites/AsanLawsA_r2.asan_lawsA_r2, destructured as A_A17_proof does); the op equation Z18, the runtime
   memset run MSETF and the site / law statements WSITE, NEW_HEAD, ZI_GH, REFILE_H, NSITE_H stay Section hypotheses
   (                 ). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ighStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslRunD DslZlibD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP A_wisiteS A_refileIS A_nsiteS RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A18_topA.   (* the arm theorem infhdr_A (mine) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A18.   (* the row's statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.   (* the RA-1 instance and the lift *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (* RA-2's LAWS bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.   (* as A_A20_proof *)

(** ===== THE ROW: Seg/A_A18 (RA-1 instance), in        RA-2's bundle form, lifted by     (as A_A17_proof's A17Inst) ===== *)
Section A18Inst.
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
  #[local] Abbreviation LIBi := (librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the op's equation (the arm theorem's Z18) *)
  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header (amallocD RESV) afreeD psa_so set_so_psa.
  (** RA-2: the image-range / relro law bundle, at the instance *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the runtime's memset run and the arm theorem's site / law statements, at the instance *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis NEW_HEAD : ZtLawsA.LU_NEW_HEAD_A ZdRepA.srep_defA ZiRepA.srep_infA.
  Hypothesis ZI_GH : A_ighStmt.inflateGetHeader_stmtA AI.
  Hypothesis REFILE_H : A_refileIS.refile_infHA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA.
  Hypothesis NSITE_H : forall HA, A_nsiteS.note_siteA_stmt
    (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA HA) LibRepA.hpA AI glob_shzA.
  (** the budget lift's two pure model facts for op 18 (   ; the composition discharges them) *)
  Hypothesis BK18 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.
  Hypothesis BKK18 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 18%N.

  Theorem A_A18_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A18.A_A18_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A18.A_A18_stmt.
    destruct LAWS as [LSF LFF LGS LFILE LBUF LRSEG LBUFH LDSLC LERRNO LGOT LSTDC LAUXV LSSP].
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK18| exact BKK18].
    eapply A18_topA.infhdr_A.
    all: first [ exact Z18 | exact MSETF | exact WSITE | exact NEW_HEAD | exact ZI_GH | exact REFILE_H | exact NSITE_H
               | exact LGS | exact LFILE | exact LBUF | exact LDSLC | exact LERRNO | exact LGOT | exact LSTDC
               | exact LAUXV | exact LSSP | exact LBUFH | exact LRSEG ].
  Qed.
End A18Inst.

(** the op equation at the composition's instance closes by eq_refl (op 18 is not an _r2 arm): Z18 at
    zstepD := ZArmsGen.z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa *)
Section Z18Inst.
  Context {rc : runConstT}.
  Lemma A_A18_Z18_refl : forall RESV : list (Z * Z),
    ZArmsGen.z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa 18%N
    = ZArmsGen.op_inf_header (amallocD RESV) afreeD psa_so set_so_psa.
  Proof. intros RESV. exact eq_refl. Qed.
End Z18Inst.
