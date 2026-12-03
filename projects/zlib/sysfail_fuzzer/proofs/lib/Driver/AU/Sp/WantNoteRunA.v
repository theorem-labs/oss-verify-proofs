(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamNoteA CallerFramesA DriverDispatchA DriverRuntimeKitA
   AFpZoneSAU A_wdwalkA A_wdsegA ArmNoteRetSA WantNoteReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Words := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_tail_stmtOSU_proof.
Section Print.
Context {rc:runConstT}.
Variable rep : mem -> DS -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 nw:word) (lo mid:list BvBase.byte) (sv:list word).
Variables (hn q lv wb ml st rcz:Z).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation sp := (ac_s1 F + -96).
#[local] Abbreviation save m_ := (A_wdwalkA.wd_frameW ra s0 s1 s2 s3 s4 s5 s6 s7 s8 (ac_s1 F) m_ nw).
#[local] Abbreviation line := (Words.wd_lineO lv wb ml st rcz).
#[local] Abbreviation dnext := (Note.vnote_dA true line d).
#[local] Abbreviation cnext := (U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line))).
#[local] Abbreviation ret := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wdsegA.A_WD_RET_NOTE).
Variable (K:DS->Monad.M PStateA (option ZArmsGen.defh*DS)) (Q:option ZArmsGen.defh*DS->PStateA->ExecF.footprint->machine_state->Prop).
Theorem run x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x23 t3 t4 t5 t6 fr fc :
  Note.note_siteA_stmt rep HP AI -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc rep HP AI G R d s m c -> dinv d -> d_out_bytes d+239 < 2^63 -> frm0 fc ->
  -2^31<=lv<2^31 -> -2^31<=wb<2^31 -> -2^31<=ml<2^31 -> -2^31<=st<2^31 -> -2^31<=rcz<2^31 ->
  save m -> dframeA F FB lo mid sv m -> dfkA FB m -> DriverRuntimeKitA.kit m ->
  (forall s' R' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc',
   frm0 fc' -> WantNoteReturnA.ready rep F FB R d m c ra s0 s1 s2 s3 s4 s5 s6 s7 s8 nw lo mid sv lv wb ml st rcz s' R' m' ->
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' (K dnext) s' Q
      (WantNoteReturnA.returned F s9 s10 s11 hn q lv wb ml st rcz m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc')) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (bindD (znote psa_so set_so_psa line) (fun _ => K) d) s Q
     (StreamNoteA.entry F m hn q lv wb ml st rcz x1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x23 s9 s10 s11 t3 t4 t5 t6 fr fc).
Proof.
  intros print ctx top fake len fp inv di room f0 lv_ok wb_ok ml_ok st_ok rc_ok saved frame fk kit done.
  unfold bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - eapply (StreamNoteA.call rep F FB R s d m c hn q lv wb ml st rcz);assumption.
  - intros v s' R' ms' printed.
    destruct (WantNoteReturnA.collect rep F FB R d s m c ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 nw lo mid sv hn q lv wb ml st rcz
      v s' R' ms' ctx top fake len fp inv di room saved frame fk kit printed) as
      (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fr' & fc' & m' & -> & f0' & updated & ready).
    rewrite updated. apply done;assumption.
Qed.
End Print.
