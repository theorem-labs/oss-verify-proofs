(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require EntryCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrFreadCallAU DriverAstrFreadFinishAU DriverAstrFreadOutputAU DriverAstrFreadReturnAU DriverAstrRepAU.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadCallAU GzipGetcCallerAU GzErrorCallAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU ArmGzLeafRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA ArmStmtSAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word).
Variables (idx:N) (e:DslState.handle zobj) (g:gzst) (p:Z) (overflow:bool) (size items:Z).
Local Notation shown n := (if overflow then 0 else n).
Theorem restore_state (mm:word->option byte) a1 a2 a3 a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  ShadowGzipHandle.source d c idx e g p -> frm0 fc -> DriverAstrFreadCallAU.spills F overflow size items m ->
  munch [(ac_s1 F-64,ac_s1 F)] m mm -> mem_inv image mm -> stk image mm (ac_lo F) (ac_s1 F) -> wmono image m mm ->
  DriverAstrFreadCallAU.returned F FB sv idx (DslState.h_n e) p overflow size items R d m ((0,[],g),d) s R
    (MS (arm_regsSAU F FB (wz (FB+256)) (pc 0x3a6c) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz 0)
      a1 a2 a3 a4 a5 a6 a7 (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6) fr (pc 0x3a6c) fc None mm (seg_rom image)).
Proof.
  intros ok sp block fp len mem (lo & mid & frame) fake inv src frm saved changes mem' stack' writable.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  pose proof ok as (_ & _ & deep & _).
  assert (room:ac_lo F+4096<=ac_s1 F-64) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.arm_minv_stackSA lr hp AI
    ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(operation_cell) ltac:(operation_cell)
    F FB R d s m mm c lo mid sv 64 ok sp block len fp mem frame fake ltac:(lia) room changes writable mem' stack')
    as (memory & frame' & fake' & kept).
  assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
    by (destruct e;cbn in *;subst;reflexivity).
  assert (ident:ShadowGzipHandle.store idx (DslState.h_n e) g d=d).
  { unfold ShadowGzipHandle.store. rewrite entry,<-selected,A_A04_cur.set_nthN_nthN_id4c by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  unfold DriverAstrFreadCallAU.returned, EntryCombined.returned. rewrite ident.
  exists 0,c,mm,fc,fr,(pc 0x3a6c),a1,a2,a3,a4,a5,a6,a7,rresult,rerr,t0,t1,t2,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
  split;[exact fp|]. split;[exact memory|]. split;[now exists lo,mid|]. split;[exact fake'|]. split;[exact kept|].
  split;[apply ArmKitPA.mf_reflA;pose proof (vw_cur _ (di_wf _ inv));lia|]. split;[lia|]. split;[exact inv|]. split;[exact point|]. split;[exact ptr|].
  split;[|intros _ impossible;lia]. destruct saved as (count & width & vm). unfold DriverAstrFreadCallAU.spills.
  assert (keep:forall off w,0<=off -> rw_cells image m (ac_s1 F+off) [C8 w] -> rw_cells image mm (ac_s1 F+off) [C8 w]).
  { intros off w lower cell. eapply rw_cells_transport;[exact cell|exact changes|exact writable|]. cbn [disjoint_from];split;[right;lia|exact I]. }
  split;[intros normal;eapply keep;[lia|exact (count normal)]|]. split;[intros normal;eapply keep;[lia|exact (width normal)]|eapply keep;[lia|exact vm]].
Qed.
End Call.
