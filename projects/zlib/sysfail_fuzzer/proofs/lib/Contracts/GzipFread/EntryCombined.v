(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.

Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation pc off := (wz (AddrAUS.f_dsl_step+off)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipRepAU.
#[local] Abbreviation lr := GzipRepAU.rep.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation buf := AddrAUS.d_sc_io.
#[local] Abbreviation image := psegsAUS.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Section Call.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (sv:list word) (idx:N) (n p:Z) (overflow:bool) (size items:Z).
#[local] Abbreviation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
#[local] Abbreviation shown n := (if overflow then 0 else n).

Definition buffer m result bytes := overflow=false -> 0<result ->
  let bs:=firstn (Z.to_nat (result*size)) bytes in
  zlength bs=result*size /\ 0<=zlength bs<=32768 /\ Forall (fun x=>0<=x<256) bs /\ bytes_at image m buf (to_bytes bs).
Definition spills m :=
  (overflow=false -> rw_cells image m (ac_s1 F+72) [C8 (wz items)]) /\
  (overflow=false -> rw_cells image m (ac_s1 F+80) [C8 (wz size)]) /\
  rw_cells image m (ac_s1 F+88) [C8 (wz (V_A F))].
Definition returned R (d:DS) m (x:(Z*list Z*gzst)*DS) s' R' ms :=
  let '(result,bytes,g',dr):=x in let filed:=ShadowGzipHandle.store idx n g' dr in
  exists k c' m' fc fr (ra a1 a2 a3 a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6:word),
    ms=MS (arm_regsSAU F FB (wz (FB+256)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz result) a1 a2 a3 a4 a5 a6 a7
      (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6) fr (pc 0x3a6c) fc None m' (seg_rom image) /\
    frm0 fc /\ 0<=result<2^64 /\ FP.fpk (ac_L F) R R' /\ fpA F R' /\ MemInvAc lr hp AI (arm_ctxA F FB) R' filed s' m' c' /\
    (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m' /\ pres m m' /\ ArmKitPA.mfSA k d filed /\ 0<=k<=62 /\ dinv filed /\
    DslState.h_p (DslBytes.nthN idx (d_h filed) DslState.h_empty)=Some (ZO_gz g') /\ DslBytes.nthN idx (pws c') 0=p /\
    spills m' /\ buffer m' result bytes.
End Call.
Section Entry.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition callee_when (domain:actxA->DS->(word->option byte)->gzst->Z->Z->Prop) : Prop :=
  forall F FB R (d:DS) s m c sv idx e g p (overflow:bool) size items
    (a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Blocks.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  ShadowGzipHandle.source d c idx e g p -> frm0 fc -> domain F d m g size items ->
  (if overflow then size=4294967297 /\ items=4294967296 else 0<=size<=16 /\ 0<=items<=4096 /\ size*items<=32768) ->
  spills F overflow size items m ->
  impl R (GzipFreadModel.read resv size items g d) s (returned F FB sv idx (DslState.h_n e) p overflow size items R d m)
    (MS (arm_regsSAU F FB (wz (FB+256)) (pc 0x3a6c) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz buf) (wz size)
      (wz items) (wz p) a4 a5 a6 a7 (wz (Z.b2z overflow)) (wz p) (wz (if overflow then 0 else items)) (wz (if overflow then 0 else size)) rerr rresult t3 t4 t5 t6) fr (wz AddrAUS.f_gzfread) fc None m (seg_rom image)).
End Entry.
