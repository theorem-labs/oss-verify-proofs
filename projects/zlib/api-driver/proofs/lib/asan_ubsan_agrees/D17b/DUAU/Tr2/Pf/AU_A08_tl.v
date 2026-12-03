(*                      (             ): the AU_A08 TAIL, row piece 2 of 3 (D17b/DUAU/Tr2/Pf/AU_A08_tl): arm 8 from deflateSetHeader's call (target_run+0x3288,
   AU_A08_walkC.P8_SETH) to the accounting tail's clamp entry (+0x35e4, AU_A08_walkA.P8_ACCT), over my r2 AU walk
   (au8_sh, au8_nt, au8_ntr) and the AU kits A8_nhA / A8_tailA (               , the code-free cuts). The route is
            's ASan r2 tail8A (                                      ), carried to the AU: no frame of the arm's own (the
   locals are target_run's scratch words, my scr8A from the core), the call at sp = s1 = ac_sp F, the end at P8_ACCT with
   the loop file of arm_regsA (s5 reloaded from the F + 160 slot at SB+368).
   Steps: hd_new (A8_nhA.a8A_newheadA, NEW_HEAD) ; deflateSetHeader(s, h) (SH; its premises by A8_tailA.a8A_callpreA at
   sp = s1) ; the slot re-filed (A8_tailA.refile_defA_zok) ; rc on the stack at s1 - 16 (the invariant re-closed by
   A_minvA.minvc_close_armA) ; the note (NSITE, one stacked word) ; s4 := (rc != 0), s5 := [SB+368], s8 := 1, s6 := op.
   Section hypotheses: the image ranges (as A8_tailA's, AU spelling), NEW_HEAD (ZtLawsA.LU_NEW_HEAD_A), SH
   (Zd/ZdStmt2A.deflateSetHeader_stmtA), NSITE (Sites.note_siteA_r2). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
(*           A8_axA edition 2 (additive): imports the phase-2 lemmas need *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteAC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A8_axA A_hnslotA ArmTopKitA A_libfullA A8_tailA A8_nhA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileA A_refileS A_wdsiteA ASpPres AFpZoneA LibRepA LibRepAP ArmKit25A A8_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A08_walkA AU_A08_walkB AU_A08_walkC AU_A08_walkD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU A8_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A08_ax.

Local Notation SHO a := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
Local Notation scr8A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.scr8A.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
Local Notation PA_i := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i.
Local Notation PA_u := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_u.
Local Notation renders := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.renders.
Local Notation ZF_def_header_wb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_header_wb.

(** the F + 160 slot at SB+368 (slotsA_run4's first word, ta_dlen223 = ac_fr F + 160): the word au8_ntr reloads into s5 *)
Lemma slot_fr160A : forall F (m : mem), pslotsA F m ->
  rw_cells psegs m (ac_s1 F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))].
Proof.
  intros F m (sl & CTX & R1 & R2 & R3 & R4).
  unfold slots_ctxA in CTX. cbv zeta in CTX.
  destruct CTX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E160 & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  assert (K8 : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 z)] = 8%nat)
    by (intros; reflexivity).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.map_cells_nthA8 _ 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 sl) 0 m _ K8
                ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 length]; lia) R4) as S368.
  cbn [nth OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4] in S368.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in S368.
  rewrite E160 in S368.
  replace (ac_s1 F + 368 + Z.of_nat 8 * Z.of_nat 0) with (ac_s1 F + 368) in S368 by lia. exact S368.
Qed.

(** a footprint piece of the slot area [s1, s1 + 536), its range checked by computation (speed: no lia in the big context) *)
Lemma rng_sbA : forall RNG lo top s1 off n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (top - lo) -> lo <= s1 ->
  s1 + 536 <= top -> ((0 <=? off) && (0 <=? n) && (off + n <=? 536))%bool = true ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (s1 + off) n.
Proof.
  intros RNG lo top s1 off n R L T E. apply andb_true_iff in E as [E E3]. apply andb_true_iff in E as [E1 E2].
  apply Z.leb_le in E1. apply Z.leb_le in E2. apply Z.leb_le in E3.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R| lia| lia].
Qed.

Module CORE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A08_ax.
Module A8N := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_nhA.
Module A8T := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.
Module A8X := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.
Module ZS2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module MV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module HS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileA.
Module RFS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileS.
Module TK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.
Module K25 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.

Section AU8Tl.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
  #[local] Abbreviation hpL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VMc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_tailA.lr_vm_full.
  #[local] Abbreviation AX8 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A LIB hpL AI glob_shzA).
  (** the image ranges the closes read (A8_tailA's Section, AU spelling) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (** the new header's law at the library; deflateSetHeader's whole call; the note site *)
  Hypothesis NEW_HEAD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtLawsA.LU_NEW_HEAD_A
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.
  Hypothesis SH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.deflateSetHeader_stmtA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hpL AI glob_shzA.

  (** THE TAIL (         's ASan tail8A on the AU walk): at P8_SETH with the header, its buffers, the slot and the
      scratch words in place; ends at P8_ACCT in the continuation KX (the top closes the exit once, for every path) *)
  Lemma a8U_tailA : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (pre : list ablk3) (errv : word) (p : aptrA) (A : Z) (slot : N) (hn : Z)
      (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z)
      (text hcrc : bool) (time : Z) (os xf : N) (ex nm cm : option (list Z)) (exa nma cma : Z) (nn : word)
      (Q : (Z * DS)%type -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x23 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c pre errv ->
    pslotsA F m -> scr8A F m (wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) (wz rewound)
                          (wz (A + 16 + 32)) (wz hn) nn ->
    (4 <= length LA2)%nat -> 0 <= K ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot ps 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.a8A_bufsA pre (p, A, 96) m ex nm cm exa nma cma ->
    (forall l, nm = Some l -> In 0 l) -> (forall l, cm = Some l -> In 0 l) ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa
                                (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end) nma cma (Z.b2z hcrc)) ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 239 < 2^63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    (forall (RNG' : footprint) (D' : DS) (s' : PStateA) (m' : mem) (c' : vmc) (rcv : Z) (FR' : bvmap 5 word) (fc' : bv 32)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31 : word),
       fpk (ac_L F) RNG RNG' -> fpA F RNG' -> MemInvAc LIB hpL AI glob_shzA F RNG' D' s' m' c' ->
       presFA AI F (winArmA F) m0 m' -> pslotsA F m' ->
       scr8A F m' (wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) (wz rewound)
         (wz (A + 16 + 32)) (wz hn) nn ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv D' -> mfA (K + 1) d0 D' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> (rcv = Z_OK \/ rcv = Z_STREAM_ERROR) ->
       evtF psegs RNG' (Q (rc_okZ rcv, D') s' RNG')
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 y19 (wz (rc_okZ rcv)) (wz (ac_fr F + 160)) x18 x23 (wz 1) y25 (wz (V_A F)) x27 y28 y29 y30 y31)
             FR' (wz AU_A08_walkA.P8_ACCT) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (a8A_tailM slot hn ds1 z1 hn1 rewound (a8A_gzh text time os xf hcrc ex nm cm) d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 (wz (A + 16 + 40)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16))
               x23 (wz pv) (wz (A + 16 + 56)) (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz AU_A08_walkC.P8_SETH) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c pre errv p A slot hn ds1 z1 hn1 rewound pv
           text hcrc time os xf ex nm cm exa nma cma nn Q FR fc
           x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x23 x27 x28 x29 x30 x31
           AOK FP ES1 STOP S47 AX PS SC L4 K0 SLT NTH PWSL HNR RST RWR BUFS NULN NULC HC TMR OSR XFR FC OBQ SM0 SM3 KX.
    pose proof (CORE.geo8A_ofA F AOK ES1 S47) as G.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP as (RSTK & _).
    pose proof BUFS as (qe & qn & qc & EPRE & OE & ON & OC).
    assert (INH : In (p, A, 96) pre)
      by (rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    destruct (A8X.hdr_factsA AI F RNG s pre LA2 LBL m p A HP INH) as (HA16 & HTOP & H16 & HSH & HRNG & HRNGS & HSHZ).
    destruct (A8X.pre_infoA AI F RNG s pre LA2 LBL m p A 96 HP INH) as (_ & _ & RSH96 & _).
    assert (HB : AU_A08_walkB.hblk8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (A + 16))
      by (apply (CORE.hblk8_ofA F A); [exact G| lia| exact HA16| exact HTOP| exact HSH]).
    pose proof G as (G0 & G8 & G47 & GS1 & GF0 & GF & GFS).
    (* the stack-side numbers, once (speed:     ) *)
    assert (SP0 : 0 <= ac_sp F) by (clear - ALO AL ALS; lia).
    assert (SPS1 : ac_sp F <= ac_s1 F) by (rewrite ES1; apply Z.le_refl).
    assert (SPR : 0 <= ac_sp F < 2^64) by (clear - SP0 S47 ES1; lia).
    assert (VBS : V_A F + A_V_SIZE <= ac_sp F)
      by (eapply Z.le_trans; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AOK| lia]).
    assert (SB16 : 16 <= ac_s1 F) by (clear - ALO AL ALS ES1; lia).
    assert (SB64 : ac_s1 F + 536 <= 2^64) by (clear - S47; lia).
    assert (LOS1 : ac_lo F <= ac_s1 F) by (clear - ALS ES1; lia).
    pose proof (fun off n => rng_sbA RNG (ac_lo F) _ (ac_s1 F) off n RSTK LOS1 STOP) as RSB.
    assert (R16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_s1 F - 16) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - ALS ES1; lia| clear - ALS ES1 STOP; lia]).
    assert (FR160R : 0 <= ac_fr F + 160 < 2^64) by (clear - GF0 GF S47; lia).
    (* ---- the new header record over the whole arena (no machine step) ---- *)
    pose proof (A8N.a8A_newheadA AI glob_shzA NEW_HEAD F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) _ K d s m c pre errv p A
                  text hcrc time os xf ex nm cm exa nma cma AX AOK L4 BUFS HC TMR OSR XFR) as NH.
    cbv zeta in NH. destruct NH as (HA' & HA'0 & HID0 & LXa & HIN & HLK & HNIB).
    set (gh := a8A_gzh text time os xf hcrc ex nm cm) in *.
    set (hid := zt_next_hid (d_t d)) in *.
    set (tn1 := snd (zt_new_head (d_t d) gh)) in *.
    set (D1 := sd_t d tn1) in *.
    rewrite <- PWS in LXa.
    (* ---- the model: hd_new; deflateSetHeader's result named ---- *)
    unfold a8A_tailM. apply A8N.implMDA_hd_newA. change (zt_next_hid (d_t d)) with hid.
    change (sd_t d (snd (zt_new_head (d_t d) gh))) with D1. cbv beta.
    destruct (deflateSetHeader_m ds1 hid) as [ds2 rcv] eqn:EDSH. cbv beta iota.
    pose proof (A8N.dsh_factsA _ _ _ _ EDSH) as (EBLK & DSH).
    assert (RCV : rcv = Z_OK \/ rcv = Z_STREAM_ERROR) by (destruct DSH as [(_ & ->)|(_ & ->)]; auto).
    (* ---- the opened invariant at D1 (only the tables changed) ---- *)
    assert (WF1 : vm_wf D1) by (destruct WF; constructor; assumption).
    assert (DI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv D1).
    { destruct DI as [DW DL DA DH0 DB DIDS]. constructor; [exact WF1| exact DL| exact DA| exact DH0| exact DB| exact DIDS]. }
    assert (MO1 : MemInvAo LIB hpL AI glob_shzA F RNG D1 s m c (pre ++ LA2) LBL errv).
    { split; [exact V|]. split; [exact REL|]. split; [exact WF1|]. split; [exact CH|]. split; [exact SCR|].
      split; [exact HP|]. split; [exists HA'; exact LXa|]. split; [exact AEF|]. split; [exact SO|].
      split; [exact PAY|]. split; [exact CFG|]. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [exact ERR|]. split; [exact SPC|]. split; [exact MI|]. split; [exact STK|]. split; [exact AUX|].
      split; [exact RT|]. split; [exact SZS|]. split; [exact SW|]. split; [exact SZV|]. split; [exact GS|].
      split; [exact VH| exact PEN]. }
    assert (NTH1 : nthN slot (d_h D1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |})
      by (change (d_h D1) with (d_h d); rewrite EH; exact NTH).
    assert (PWSL1 : nthN slot (pws c) 0 = pv) by (rewrite PWS; exact PWSL).
    (* ==== P8_SETH: deflateSetHeader(s, h) ==== *)
    pose proof (A8T.a8A_callpreA AI glob_shzA F RNG D1 s m c (pre ++ LA2) LBL errv HA' slot z1 ds1 hn1 pv
                  (ac_sp F) ZS2.SETHEADER_STACK_A (wz AU_A08_walkC.P8_RET_SH) fc AOK FP MO1 LXa SLT NTH1 PWSL1
                  ltac:(unfold ZS2.SETHEADER_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A, ZS2.SETHEADER_STACK_A; lia)
                  ltac:(lia)
                  ltac:(clear - A32; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FC)
      as (SR1 & ZP1 & SA1 & ZF1).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkC.au8_sh FR fc _ RNG m pv (A + 16)).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (SH RNG (LibRepA.bmapA (d_blocks D1) LBL) HA' m FR fc) with (lo := ac_lo F) (pv := pv) (hp := A + 16)
        (hid := hid) (z := z1) (ds := ds1);
        [ exact SR1 | exact ZP1 | exact SA1 | exact ZF1 | exact HID0 | exact HA'0 | lia ]. }
    cbv beta. intros ms8 PO8. rewrite EDSH in PO8. cbv beta iota in PO8.
    destruct PO8 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc8 & m8 & -> & FRM8
                     & RCR & MU78 & WM78 & MI8 & RT8 & ST8 & SZ8 & SREP8).
    rewrite !unsigned_lit in MU78, ST8, SZ8 by exact SPR.
    set (L1 := LibRepA.bmapA (d_blocks D1) LBL) in *.
    (* ---- the slot re-filed (refile_defA_zok: the gzhead is now hid, or unchanged) ---- *)
    pose proof LXa as (_ & _ & _ & _ & _ & _ & H16' & _ & _ & ZTI1 & _).
    assert (OK0 : LibRepA.zt_slot_okA (d_t D1) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}).
    { apply (RF.zt_slot_ok_refileA D1 (nth (N.to_nat slot) (d_h D1) h_empty) z1 ds1 z1 ds1 hn1 ZTI1).
      - apply nth_In. rewrite H16'. lia.
      - rewrite <- nthN_nth, NTH1. reflexivity.
      - reflexivity.
      - rewrite <- nthN_nth, NTH1. cbn [h_n]. auto. }
    assert (ZOK : LibRepA.zt_slot_okA (d_t D1) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    { destruct DSH as [(-> & _)|(-> & _)]; [| exact OK0].
      unfold LibRepA.zt_slot_okA in OK0 |- *. cbn [h_p h_n] in OK0 |- *. split.
      - right. change (ds_gzhead (set_gzhead ds1 hid)) with hid. change (d_t D1) with tn1.
        split; [exact HIN|]. rewrite HLK. split; [apply A8N.a8A_gzh_nulA; assumption|].
        split; [apply A8N.a8A_gzh_xlenA| exact HNIB].
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.dho_newrec _ hn1 ds1 (set_gzhead ds1 hid) (proj2 OK0) RST eq_refl eq_refl). }
    assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> RFS.strm_XA L1 pv ds1 a)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA L1 (LibRepA.def_blksA ds1))).
    { apply A8T.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
      split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (BLK1 : forall b blk, In b (LibRepA.def_blksA ds1) -> L1 b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
    assert (FWB : Forall (fun iv : Z * Z => exists b, In b ((pre ++ LA2) ++ LBL) /\ ab3_addr b <= fst iv
                                                    /\ snd iv <= ab3_addr b + ab3_size b)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA L1 (LibRepA.def_blksA ds1))).
    { apply A8T.blk_ivlsA_forall. intros b blk Hb E. exists blk.
      split; [apply in_or_app; right; exact (BLK1 b blk Hb E)| cbn [fst snd]; lia]. }
    assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrAU.img_hi <= fst iv)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA L1 (LibRepA.def_blksA ds1))).
    { apply A8T.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
      pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m blk HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLK1 b blk Hb E))) as (X1 & _ & X2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in X1. clear - X1 X2. lia. }
    pose proof (A8T.call_frame_okA AI F RNG s (pre ++ LA2) LBL m m8 _ _ (ac_sp F) AOK HP MU78 WM78 FW1 ltac:(lia)) as ZPC.
    pose proof (A8T.call_heapA AI F RNG s (pre ++ LA2) LBL m m8 _ (ac_sp F) AOK HP MU78 WM78 FWB ltac:(lia)) as HP8.
    assert (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 D1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_aef_cells_munch _ m m8 D1 AEF MU78 WM78).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv X0; exact (proj2 X0)|].
      constructor; [cbn [fst snd]; lia| constructor]. }
    destruct (A8T.refile_defA_zok AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                ACI_SSP ACI_BUFH ACI_RSEG F RNG D1 s m m8 c (pre ++ LA2) LBL errv HA' slot z1 z1 ds1 ds2 hn1 hn1 pv
                (ac_sp F) AOK MO1 LXa DI1 SLT NTH1 PWSL1 ltac:(lia) ltac:(lia)
                ZPC HP8 AEF8 MI8 RT8 ST8 SREP8 EBLK ZOK) as (MO8 & PR8 & DI8 & LX8).
    set (D2 := RFS.refile_dA D1 slot z1 ds2 hn1) in *.
    assert (MO8' : MemInvAo LIB hpL AI glob_shzA F RNG D2 s m8 c (pre ++ LA2) LBL errv) by exact MO8.
    clear MO8.
    (* ---- the model: hstore (no machine step) ---- *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    unfold ZArmsGen.hstore. apply HS.implMDA_modify_bind. cbv beta. change (sd_h D1 _) with D2.
    pose proof MO8' as (V8 & REL8 & WF8 & CH8 & SCR8 & HP8' & LR8 & AEF8' & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & SPC8
                        & MI8' & STK8 & AUX8 & RT8' & SZS8 & SW8 & SZV8 & GS8 & VH8 & PEN8).
    fold (LBa F (pre ++ LA2) LBL) in HP8'.
    (* ---- what the call kept: the slots and the scratch words (presFA winVA), the header's cells ---- *)
    assert (PS8 : pslotsA F m8) by (eapply TK.pslotsA_presF; [exact SP0| exact SPS1| exact S47| exact VBS| exact PR8| exact PS]).
    pose proof (CORE.scr8A_presFA AI F m m8 _ _ _ _ _ AOK ES1 S47 PR8 SC) as SC8.
    assert (HC8 : rw_cells psegs m8 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa
                                              (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end) nma cma (Z.b2z hcrc))).
    { eapply rw_cells_transport; [exact HC| exact MU78| exact WM78|].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size.
      apply A8X.disjoint_from_ForallA. apply Forall_app. split.
      - apply A8T.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
        pose proof (A8N.pre_lbl_apartA AI F RNG s pre LA2 LBL m (p, A, 96) blk HP INH (BLK1 b blk Hb E)) as X0.
        revert X0. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - constructor; [cbn [fst snd]; left; lia| constructor]. }
    destruct (A8X.hdr_factsA AI F RNG s pre LA2 LBL m8 p A HP8' INH) as (_ & _ & _ & _ & _ & _ & HSHZ8).
    pose proof (A8N.rw_cells_atA _ _ _ HC8 6 _ _ eq_refl) as C48.
    pose proof (A8N.rw_cells_atA _ _ _ HC8 8 _ _ eq_refl) as C56.
    pose proof (A8N.rw_cells_atA _ _ _ HC8 11 _ _ eq_refl) as C72.
    pose proof (A8N.rw_cells_atA _ _ _ HC8 13 _ _ eq_refl) as C84.
    lazymatch type of HC8 with
    | rw_cells _ _ _ ?hcs =>
        change (Z.of_nat (cells_size (firstn 6 hcs))) with 32 in C48;
        change (Z.of_nat (cells_size (firstn 8 hcs))) with 40 in C56;
        change (Z.of_nat (cells_size (firstn 11 hcs))) with 56 in C72;
        change (Z.of_nat (cells_size (firstn 13 hcs))) with 68 in C84
    end.
    pose proof SC8 as (_ & C168 & C232 & C360 & C504 & _).
    pose proof (CORE.rw_cells_c8_cb8A m8 (ac_s1 F + 504) (wz hn) C504) as C504'.
    destruct (stk_split psegs m8 (ac_lo F) (ac_sp F - 8) (ac_sp F) ST8 ltac:(lia)) as [ST8a _].
    destruct (stk_carve psegs m8 (ac_lo F) (ac_sp F - 8) 8 ST8a ltac:(lia)) as [_ (j16 & C16)].
    replace (ac_sp F - 8 - Z.of_nat 8) with (ac_s1 F - 16) in C16 by (clear - ES1; lia).
    (* the field values' ranges *)
    assert (ELR : 0 <= (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end) <= 256).
    { destruct ex as [l|]; [destruct OE as (_ & _ & _ & _ & _ & _ & X0); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia| lia]. }
    assert (OBR : forall q o a, (forall b, In b q -> In b pre) -> A8X.obufA q o a m -> 0 <= a < 2^64).
    { intros q [l|] a SUB OB; [| destruct OB as (_ & ->); lia].
      destruct (A8N.obufA_facts AI F RNG s pre LA2 LBL m q (Some l) a HP AOK SUB OB ltac:(discriminate))
        as (b & _ & _ & -> & Sb & B0 & BT). unfold A8N.olenA in Sb. lia. }
    assert (SUBN : forall b, In b qn -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBC : forall b, In b qc -> In b pre) by (intros b Hb; rewrite EPRE; apply in_or_app; left; exact Hb).
    pose proof (OBR _ _ _ SUBN ON) as NMR. pose proof (OBR _ _ _ SUBC OC) as CMR.
    (* ==== au8_nt: the note's arguments ; rc on the stack at s1 - 16 ==== *)
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_SH) by (unfold AU_A08_walkC.P8_RET_SH; lia).
    rewrite <- ES1.
    assert (HS1 : A + 16 + 80 <= ac_s1 F - 16) by (clear - HTOP ALO AL ALS ES1; lia).
    assert (SHS : Z.shiftr (A + 16) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 10 <= ac_s1 F - 16).
    { pose proof GS1 as X. rewrite MV.shadow_of_div in X.
      rewrite Z.shiftr_div_pow2 by (apply Z.leb_le; reflexivity). change (2 ^ 3) with 8. clear - X HS1 HA16. Z.div_mod_to_equations. lia. }
    (* the note's field values' ranges and footprint pieces, once (speed:     ) *)
    assert (ELR' : 0 <= (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end) < 2^31)
      by (clear - ELR; lia).
    assert (HCR : 0 <= Z.b2z hcrc < 2^31) by (clear; destruct hcrc; cbn; lia).
    assert (RWR' : 0 <= rewound < 2^64) by (clear - RWR; lia).
    assert (RSH10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
                      (Z.shiftr (A + 16) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) 10).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSH96| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
        rewrite !Z.shiftr_div_pow2 by (apply Z.leb_le; reflexivity); change (2 ^ 3) with 8; clear - HA16 H16;
        Z.div_mod_to_equations; lia. }
    pose proof (HSHZ8 32 (conj (proj1 (Z.leb_le 0 32) eq_refl) (proj1 (Z.ltb_lt 32 80) eq_refl))) as SH32.
    pose proof (HSHZ8 40 (conj (proj1 (Z.leb_le 0 40) eq_refl) (proj1 (Z.ltb_lt 40 80) eq_refl))) as SH40.
    pose proof (HSHZ8 56 (conj (proj1 (Z.leb_le 0 56) eq_refl) (proj1 (Z.ltb_lt 56 80) eq_refl))) as SH56.
    pose proof (HSHZ8 68 (conj (proj1 (Z.leb_le 0 68) eq_refl) (proj1 (Z.ltb_lt 68 80) eq_refl))) as SH68.
    pose proof (HRNG 32 40 (proj1 (Z.leb_le 0 32) eq_refl) (proj1 (Z.leb_le 0 40) eq_refl) (proj1 (Z.leb_le (32 + 40) 80) eq_refl))
      as R3240.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkD.au8_nt FR fc8 _ RNG m8 (ac_s1 F) (V_A F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB hn
              (match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end) nma cma (Z.b2z hcrc)
              rewound (wz rcv) j16).
    1: exact SB16. 1: exact SB64. 1: exact HB. 1: exact (or_introl HS1). 1: exact (or_introl SHS).
    1: exact HNR. 1: exact ELR'. 1: exact NMR. 1: exact CMR. 1: exact HCR. 1: exact RWR'. 1: exact MI8.
    1: exact C168. 1: exact C232. 1: exact C360. 1: exact C504'.
    1: exact C48. 1: exact C56. 1: exact C72. 1: exact C84.
    1: exact SH32. 1: exact SH40. 1: exact SH56. 1: exact SH68.
    1: exact C16.
    1: exact (RSB 168 8 eq_refl). 1: exact (RSB 232 8 eq_refl). 1: exact (RSB 360 8 eq_refl). 1: exact (RSB 504 8 eq_refl).
    1: exact R3240. 1: exact RSH10. 1: exact R16.
    intros m9 MU89 WM89 MI9 RC9.
    set (W0 := [(ac_s1 F - 16, ac_s1 F - 8)]) in MU89.
    assert (DW0 : forall A0 n0, A0 + n0 <= ac_s1 F - 16 \/ ac_s1 F - 8 <= A0 -> disjoint_from W0 A0 n0).
    { intros A0 n0 H. unfold W0. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (WA0 : MV.warmA F W0 []).
    { unfold W0. apply MV.warmA_cons_stk; [lia| lia|]. apply MV.warmA_nil. }
    (* ---- the invariant at m9 (the rc store at s1 - 16, inside the free stack) ---- *)
    destruct (stk_split psegs m8 (ac_lo F) (ac_s1 F - 16) (ac_sp F) STK8 ltac:(lia)) as [S8a S8b].
    destruct (stk_split psegs m8 (ac_s1 F - 16) (ac_s1 F - 8) (ac_sp F) S8b ltac:(lia)) as [_ S8c].
    assert (S9a : stk psegs m9 (ac_lo F) (ac_s1 F - 16))
      by (eapply stk_transport_disjoint; [exact S8a| exact MU89| exact WM89| apply DW0; left; lia]).
    assert (S9c : stk psegs m9 (ac_s1 F - 8) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact S8c| exact MU89| exact WM89| apply DW0; right; lia]).
    assert (S9b : stk psegs m9 (ac_s1 F - 16) (ac_s1 F - 8)).
    { pose proof (stk_of_rw_cells psegs m9 _ _ RC9) as X0. cbn [cells_size csize Nat.add] in X0.
      replace (ac_s1 F - 8) with (ac_s1 F - 16 + Z.of_nat 8) by lia. exact X0. }
    assert (ST9F : stk psegs m9 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact S9a| eapply stk_merge; [exact S9b| exact S9c| lia]| lia]. }
    assert (SO9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m9 (psa_so s)).
    { eapply (HS.stdout_file_munchA W0 m8 m9); [exact SO8| exact MU89| exact WM89| |]; apply DW0; left; clear - AL ALO ALS ES1; lia. }
    assert (SZ9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m9 (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZS8| exact MU89|].
      rewrite repeat_length, MV.nshz_val by (unfold ARM_STACK_A in *; lia).
      apply DW0. left. rewrite MV.shadow_of_div.
      unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, HIGHMEM_LO in *.
      clear - AL AH ALO ALS AAB AB47 ES1 GS1 G0 G47. Z.div_mod_to_equations; lia. }
    assert (SCR9 : scratch_okA m9 D2 (pre ++ LA2)).
    { eapply (HS.scratch_okA_munchA W0 m8 m9 D2 D2 (pre ++ LA2)); [exact SCR8| reflexivity| exact MU89| exact WM89| | | | |].
      1-4: apply DW0; left; clear - AL ALO ALS ES1; lia.
      intros b Hb. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m8 b HP8'
                                 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & _ & BT).
      apply DW0. left. lia. }
    assert (V9 : VAT psegs m9 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V8| exact MU89| exact WM89|]. rewrite vcells_size. apply DW0. left.
      pose proof AOK as (_ & ALO' & _ & _ & _ & _ & _ & _ & _ & FKA' & (cf & INF & VSZ) & _).
      pose proof (FKA' _ INF) as FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
      clear - FK VSZ ALO' AL AH ES1 ALS.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    assert (MC9 : MemInvAc LIB hpL AI glob_shzA F RNG D2 s m9 c).
    { apply (MV.minvc_close_armA LIB hpL AI glob_shzA LR_FRAMEc LR_VMc GS_ACI ACI_FILE ACI_BUF
               F RNG D2 D2 s s m8 m9 W0 [] c c (pre ++ LA2) LBL errv MO8' AOK MU89 WM89 WA0);
        [ intros iv [] | exact MI9 | exact ST9F | exact SO9 | reflexivity | exact SZ9 | exact SCR9 | exact V9 | exact REL8
        | exact WF8 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity ]. }
    pose proof (MV.presF_armA AI F RNG s (pre ++ LA2) LBL m8 m9 W0 [] HP8' AOK MU89 WM89 WA0
                  (fun iv H => match H with end)) as P89.
    (* ==== the note (NSITE) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    set (nmf := match gzh_name gh with Some _ => 1 | None => 0 end).
    set (cmf := match gzh_comment gh with Some _ => 1 | None => 0 end).
    set (line := A8N.a8A_line (DslZlib.WB_OF hn) (gzh_extra_len gh) nmf cmf (gzh_hcrc gh) rewound rcv).
    apply HS.implMDA_bindD_cps.
    assert (WBR : -2^31 <= DslZlib.WB_OF hn < 2^31).
    { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hn (2^8) ltac:(lia)). lia. }
    assert (WBE : DslZlib.WB_OF hn = hn mod 256 - 64).
    { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
    assert (NMB : Z.b2z (0 <? nma) = nmf).
    { unfold nmf, gh, a8A_gzh. cbn [gzh_name]. destruct nm as [l|].
      - destruct (A8N.obufA_facts AI F RNG s pre LA2 LBL m qn (Some l) nma HP AOK SUBN ON
                    ltac:(discriminate)) as (b & _ & _ & -> & Sb & B0 & _).
        rewrite (proj2 (Z.ltb_lt 0 (ab3_addr b + 16))) by lia. reflexivity.
      - destruct ON as (_ & ->). reflexivity. }
    assert (CMB : Z.b2z (0 <? cma) = cmf).
    { unfold cmf, gh, a8A_gzh. cbn [gzh_comment]. destruct cm as [l|].
      - destruct (A8N.obufA_facts AI F RNG s pre LA2 LBL m qc (Some l) cma HP AOK SUBC OC
                    ltac:(discriminate)) as (b & _ & _ & -> & Sb & B0 & _).
        rewrite (proj2 (Z.ltb_lt 0 (ab3_addr b + 16))) by lia. reflexivity.
      - destruct OC as (_ & ->). reflexivity. }
    assert (ELE : gzh_extra_len gh = match ex with Some l => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l | None => 0 end)
      by reflexivity.
    assert (HCE : gzh_hcrc gh = Z.b2z hcrc) by (unfold gh, a8A_gzh; cbn [gzh_hcrc]; destruct hcrc; reflexivity).
    assert (RCR' : -2^31 <= rcv < 2^31) by (destruct RCV as [-> | ->]; unfold Z_OK, Z_STREAM_ERROR; lia).
    assert (NMR' : -2^31 <= nmf < 2^31) by (unfold nmf; destruct (gzh_name gh); lia).
    assert (CMR' : -2^31 <= cmf < 2^31) by (unfold cmf; destruct (gzh_comment gh); lia).
    assert (REN : renders ZF_def_header_wb [PA_i (DslZlib.WB_OF hn); PA_u (gzh_extra_len gh); PA_i nmf; PA_i cmf; PA_i (gzh_hcrc gh);
                                            PA_i rewound; PA_i rcv] line).
    { unfold line, A8N.a8A_line, nl. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A8_zlines.zline_def_header.
      1: exact WBR. 1: rewrite ELE; clear - ELR; lia. 1: exact NMR'. 1: exact CMR'.
      1: rewrite HCE; destruct hcrc; cbn; clear - RWR; lia. 1: clear - RWR; lia. exact RCR'. }
    assert (LL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength line <= 239) by exact (proj2 (A8N.a8A_line_len _ _ _ _ _ _ _)).
    assert (OB2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes D2 + 239 < 2^63)
      by (change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes D2) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d); exact OBQ).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG D2 s m9 c ZF_def_header_wb line
                [PA_i (DslZlib.WB_OF hn); PA_u (gzh_extra_len gh); PA_i nmf; PA_i cmf; PA_i (gzh_hcrc gh); PA_i rewound; PA_i rcv]
                AU_A08_walkD.P8_FMT (ac_s1 F - 16) [wz rcv]).
      - exact AOK.
      - exact FP.
      - exact MC9.
      - exact SM0.
      - exact SM3.
      - unfold ARM_STACK_A, NS.NOTE_STACK_A in *. lia.
      - match goal with |- _ + 8 * ?z <= _ => change z with 1 end. lia.
      - clear - A32 ES1. Z.div_mod_to_equations. lia.
      - change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s [wz rcv]) with (cells_bytes [C8 (wz rcv)]).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at. exact RC9.
      - vm_compute. reflexivity.
      - cbn [NS.args_staticA app].
        split; [apply A8T.arg_iA; [exact WBR| symmetry; exact WBE]|].
        split; [rewrite ELE; apply A8T.arg_uA; lia|].
        split; [apply A8T.arg_iA; [exact NMR'| exact NMB]|].
        split; [apply A8T.arg_iA; [exact CMR'| exact CMB]|].
        split; [apply A8T.arg_iA; [rewrite HCE; destruct hcrc; cbn; lia| symmetry; exact HCE]|].
        split; [apply A8T.arg_iA; [clear - RWR; lia| reflexivity]|].
        split; [apply A8T.arg_iA; [exact RCR'| reflexivity]| exact I].
      - exact REN.
      - vm_compute. reflexivity.
      - exact (A8N.a8A_line_len _ _ _ _ _ _ _).
      - exact (A8N.a8A_line_bytes _ _ _ _ _ _ _).
      - exact OB2.
      - exact FRM8. }
    cbv beta. intros [u d10] sN RNG10 ms10 (FPLE10 & PO10).
    destruct PO10 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR10 & fc10 & m10 & ->
                      & FRM10 & ED10 & MC10 & PR910 & MU910 & WM910 & KP10).
    cbn [snd] in ED10. subst d10. cbn [fst snd].
    change (NS.vnote_dA true line D2) with (K25.vnote_d true line D2) in *.
    apply HS.implMDA_retD'.
    (* ---- at m10: the slots and the scratch words (presFA winVA m8 m10), the preservation from m0, the footprint ---- *)
    assert (P810 : presFA AI F (winVA F) m8 m10) by (eapply (ASpPres.presFA_trans AI); [exact P89| exact PR910]).
    assert (PS10 : pslotsA F m10) by (eapply TK.pslotsA_presF; [exact SP0| exact SPS1| exact S47| exact VBS| exact P810| exact PS8]).
    pose proof (CORE.scr8A_presFA AI F m8 m10 _ _ _ _ _ AOK ES1 S47 P810 SC8) as SC10.
    assert (PR010 : presFA AI F (winArmA F) m0 m10).
    { eapply (ASpPres.presFA_trans AI); [exact PR0|].
      eapply (ASpPres.presFA_weaken AI F (winVA F) (winArmA F) m m10); [| intros a Ha; left; exact Ha].
      eapply (ASpPres.presFA_trans AI); [exact PR8| exact P810]. }
    assert (FP10 : fpA F RNG10)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG10 RNG _ _ m AOK HP FPLE10 FP).
    pose proof FP10 as (RSTK10 & _).
    assert (DI10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (K25.vnote_d true line D2))
      by exact (K25.vnote_d_dinv true line D2 LL OB2 DI8).
    assert (PC0 : d_pc d <= d_fe d) by (pose proof (vw_cur _ WF) as (_ & X0 & _); exact X0).
    assert (MT : mfA (K + 1) d0 (K25.vnote_d true line D2)).
    { assert (M1 : mfA 0 d D1) by (apply A8T.mfA_tputA; exact PC0).
      assert (M2 : mfA 0 D1 D2) by (apply A8T.mfA_hputA; exact PC0).
      assert (M3 : mfA 1 D2 (K25.vnote_d true line D2))
        by (apply A8T.mfA_of_mf8; apply (K25.vnote_d_mf true line D2 LL); exact PC0).
      replace (K + 1) with (K + 0 + 0 + 1) by lia.
      eapply A8X.mfA_trans; [eapply A8X.mfA_trans; [eapply A8X.mfA_trans; [exact MF| exact M1| lia| lia]| exact M2| lia| lia]
                            | exact M3| lia| lia]. }
    pose proof MC10 as MC10c. apply (proj1 (MV.MemInvAc_iff LIB hpL AI glob_shzA F RNG10 _ sN m10 _)) in MC10c.
    destruct MC10c as (LA10 & LBL10 & errv10 & MO10).
    pose proof MO10 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI10 & _).
    (* ==== au8_ntr: back from dsl_note: sp += 16 ; s4 := (rc != 0) ; s5 := [SB+368] ; s8 := 1 ; s6 := op ==== *)
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkD.P8_RET_NT) by (unfold AU_A08_walkD.P8_RET_NT; lia).
    pose proof (fun off n => rng_sbA RNG10 (ac_lo F) _ (ac_s1 F) off n RSTK10 LOS1 STOP) as RSB10.
    eapply (AU_A08_walkD.au8_ntr FR10 fc10 _ RNG10 m10 (ac_s1 F) (ac_fr F + 160) (wz rcv)).
    1: exact SB16. 1: exact SB64. 1: exact FR160R. 1: exact MI10. 1: exact (slot_fr160A F m10 PS10).
    1: exact (RSB10 368 8 eq_refl).
    rewrite (A8N.rc_ok_snezA rcv RCV).
    eapply KX; [ exact FPLE10 | exact FP10 | exact MC10 | exact PR010 | exact PS10 | exact SC10 | exact DI10 | exact MT
               | exact FRM10 | exact RCV ].
  Qed.

End AU8Tl.
