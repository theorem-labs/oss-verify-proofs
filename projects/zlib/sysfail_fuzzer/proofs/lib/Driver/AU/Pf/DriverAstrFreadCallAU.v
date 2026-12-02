(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadFinishAU DriverAstrFreadOutputAU DriverAstrFreadReturnAU DriverAstrRepAU.
From Stdlib Require Import List ZArith Lia Strings.String.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadFinishAU DriverAstrFreadReturnAU DriverAstrFreadOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (sv:list word) (idx:N) (n p:Z) (overflow:bool) (size items:Z).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Local Notation shown n := (if overflow then 0 else n).

Definition buffer m result bytes := overflow=false -> 0<result ->
  let bs:=firstn (Z.to_nat (result*size)) bytes in
  zlength bs=result*size /\ 0<=zlength bs<=32768 /\ Forall (fun x=>0<=x<256) bs /\ bytes_at image m buf (to_bytes bs).
Definition spills m :=
  (overflow=false -> rw_cells image m (ac_s1 F+72) [C8 (wz items)]) /\
  (overflow=false -> rw_cells image m (ac_s1 F+80) [C8 (wz size)]) /\
  rw_cells image m (ac_s1 F+88) [C8 (wz (V_A F))].
Definition returned R (d:DS) m (x:(Z*list Z*gzst)*DS) s' R' ms :=
  let '(result,bytes,g',dr):=x in let filed:=SA_A37_proof.hs37 idx n g' dr in
  exists k c' m' fc fr (ra a1 a2 a3 a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6:word),
    ms=MS (arm_regsSAU F FB (wz (FB+256)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz result) a1 a2 a3 a4 a5 a6 a7
      (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6) fr (pc 0x3a6c) fc None m' (seg_rom image) /\
    frm0 fc /\ 0<=result<2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ MemInvAc lr hp AI (arm_ctxA F FB) R' filed s' m' c' /\
    (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m' /\ pres m m' /\ ArmKitPA.mfSA k d filed /\ 0<=k<=62 /\ dinv filed /\
    DslState.h_p (DslBytes.nthN idx (d_h filed) DslState.h_empty)=Some (ZO_gz g') /\ DslBytes.nthN idx (pws c') 0=p /\
    spills m' /\ buffer m' result bytes.
Definition body g :=
  bindD (GzipFreadModel.read resv size items g) (fun '(result,bytes,g')=>
    bindD (ZArmsGen.hstore idx K_GZ (ZO_gz g') n) (fun _=>DriverAstrFreadOutputAU.output overflow size items result (gz_err g') (GzqS.gzeof_m g') bytes)).
Theorem read_call R0 (d0:DS) m0 R (d:DS) s m g a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 -> length sv=13%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> pres m0 m -> ArmKitPA.mfSA 0 d0 d -> d_pc d0<=d_fe d0 -> d_out_bytes d0+239*64<2^63 ->
  0<=size<2^64 -> 0<=items<2^64 -> 0<p -> (idx<16)%N ->
  let entry:=MS (arm_regsSAU F FB (wz (FB+256)) (pc 0x3a6c) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
    (wz buf) (wz size) (wz items) (wz p) a4 a5 a6 a7 (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6) fr (wz AddrAUS.f_gzfread) fc None m (seg_rom image) in
  impl R (GzipFreadModel.read resv size items g d) s (returned R d m) entry ->
  impl R (body g d) s (DriverAstrFreadFinishAU.post F FB R0 d0 m0 sv) entry.
Proof.
  intros ok sp block aligned len grew kept before cursor room sr ir positive valid entry native.
  unfold body,bindD at 1. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind;[exact native|].
  intros [[[result bytes] g'] dr] s' R' ms (k & c' & m' & fy & fr' & ra & b1 & b2 & b3 & b4 & b5 & b6 & b7 &
    zresult & zerr & y0 & y1 & y2 & y3 & y4 & y5 & y6 & -> & frm & result_range & grew' & fp' & mem' & frame' & fake' &
    kept' & ticks & budget & inv' & selected & pointed & (items_saved & size_saved & note_saved) & data).
  set (filed:=SA_A37_proof.hs37 idx n g' dr) in *.
  assert (effects:ArmKitPA.mfSA k d0 filed).
  { change k with (0+k). eapply ArmKitPA.mf_transA;eassumption || lia. }
  eapply (DriverAstrFreadReturnAU.from_fread F FB R0 d0 m0 sv R' filed s' m' c' k g' idx p overflow size items result bytes
    ra b1 b2 b3 b4 b5 b6 b7 zresult zerr y0 y1 y2 y3 y4 y5 y6 fr' fy);try solve [eassumption].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
  - pose proof (ArmKitPA.mf_pcA _ _ _ effects);rewrite (ArmKitPA.mf_feA _ _ _ effects);lia.
  - eapply ASpPresSAU.presFA_trans;eassumption.
  - pose proof (ArmKitPA.mf_out_bytesA _ _ _ effects);lia.
Qed.
End Call.
