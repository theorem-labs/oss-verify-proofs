(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCAU LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLocaleAU GzArmCallSAU GzipRestoreAU.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipGetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU GzipGetcMacroAU
  GzipGetcMacroPostAU GzipGetcRepresentationAU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Module Site := GzipGetcSiteAU.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).
Local Notation bit := 0%Z.
Local Open Scope Z_scope.
Section Macro.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem pending F FB R d s m c sv idx e g p
  (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> ShadowGzipHandle.source d c idx e g p ->
  gz_mode g=GZ_READ -> 0<gz_have g -> GzBoundS.gz_runU (d_steps d) g ->
  impl R (Site.read resv 0 g d) s (Site.after F FB R d m sv idx (DslState.h_n e) p 0)
    (MS (arm_regsSAU F FB (wz bit) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) s7 s8 s9 (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (pc 0x17d8) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp mem frame fake inv cursor room frm src read count bound.
  pose proof src as (addr & slot & n & kind & payload & entry & ptr).
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & heap & _).
  rewrite <-GzArmCallSAU.gz_blocks_armA in heap.
  assert (mi:mem_inv image m) by (unfold M.MemInvAo in opened;tauto).
  pose proof (GzWriteIdlePfAU.gzwi_cellsA gd gi _ _ _ _ (proj1 (proj1 hand))) as (_ & _ & _ & ranges & _).
  pose proof (GzipGetcRepresentationAU.pending _ _ _ _ _ _ _ _ _ _ heap hand read count) as (_ & _ & byte & _).
  set (val:=GzRdOpsM.gz_out_at g (gz_next g)) in *. set (g':=GzRdOpsM.gz_take1 g).
  unfold Site.read. apply (ZliftSKitA.zliftS_idleA (amallocD resv) afreeD R _ ZHooksD.G0 _ (val,g') d s).
  { unfold GzRdOpsM.gzgetc_macro_m. rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia));reflexivity. }
  unfold arm_regsSAU. eapply GzipGetcMacroAU.pending with (d:=d)(g:=g)(lib:=lib);try solve [eassumption|lia].
  intros mm y0 y1 y2 y3 y4 mi' wm writes returned.
  pose proof (GzipGetcMacroPostAU.apply_stores F FB R d s m mm c la lib fc p g ok stack fp opened inv frm hand writes wm mi') as post.
  pose proof (GzipGetcIdleAU.restore F FB R d s m mm c la lib sv idx e p g g' 16 fc ok stack block len fp opened frame fake inv cursor room src hand returned eq_refl eq_refl
    (GzipGetcIdleAU.bounded _ _ ranges count bound) ltac:(unfold ARM_STACK_A,SAU_DS_FRAME;lia) post) as (fp' & memory & frame' & fake' & kept & ticks & valid & stored).
  
  apply ExecF.evtF_done. unfold Site.after. exists 0,c,mm,fc,fr,ra,t0,t1,t2,(wz y0),y1,y2,y3,y4,a5,a6,a7,s8,s9,(wz ShadowA.SHB),(wz (V_A F)),t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply FP.fpk_refl|].
  do 6 (split;[assumption|]). split;[lia|]. exact (conj valid (conj stored ptr)).
Qed.
End Macro.
