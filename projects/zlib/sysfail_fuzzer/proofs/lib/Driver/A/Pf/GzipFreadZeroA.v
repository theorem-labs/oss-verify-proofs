(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA ArmStmtSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadFinishA GzipFreadReturnA GzipFreadOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadInertA GzipFreadZeroLeafA GzipFreadCallA GzipGetcCallerA GzErrorCallA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA ArmGzLeafRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA ShadowA ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation buf := AddrAS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module Finish := GzipFreadFinishA.
Module Continuation := GzipFreadReturnA.
Module Output := GzipFreadOutputA.
Module Call := GzipFreadCallA.
Module Native := GzRdOpsNrLeafPfA.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word).
Variables (idx:N) (e:DslState.handle zobj) (g:gzst) (p:Z) (overflow:bool) (size items:Z).
Local Notation shown n := (if overflow then 0 else n).
Theorem read a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> Blocks.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  ShadowGzipHandle.source d c idx e g p -> frm0 fc -> gz_mode g=GZ_READ -> gz_again g=0 -> size*items=0 -> 0<=size<2^64 -> 0<=items<2^64 -> Call.spills F overflow size items m ->
  impl R (GzipFreadModel.read resv size items g d) s (Call.returned F FB sv idx (DslState.h_n e) p overflow size items R d m)
    (MS (arm_regsSA F FB (wz (FB+256)) (pc 0x4afc) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz buf) (wz size)
      (wz items) (wz p) a4 a5 a6 a7 (wz p) (wz (Z.b2z overflow)) (wz (shown size)) rresult rerr (wz items) t3 t4 t5 t6) fr (wz AddrAS.f_gzfread) fc None m (seg_rom image)).
Proof.
  intros ok sp block fp len mem (lo & mid & frame) fake inv src frm mode again empty sr ir saved.
  destruct (GzipFreadInertA.native_frame F FB R d s m c idx e g p ok sp block fp mem inv src)
    as (mapping & represented & mem0 & st & geometry & footprint & below & shadow & blk & gzfp & lit & pl).
  pose proof src as ((positive & hi) & _).
  destruct (GzipFreadInertA.status_cells m g p mapping represented) as (mode_cell & err_cell & again_cell & have_cell & err_range).
  rewrite mode in mode_cell.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & handle).
  pose proof (proj1 ((proj1 (proj2 (proj1 handle))) mode)) as rh.
  destruct rh as (_ & _ & _ & have_nonneg & nx_size & _ & _ & _ & again_ok & _ & _ & _ & _ & _ & maxsz & _).
  assert (have_ok:0<=gz_have g<2^31) by (destruct (Z.eq_dec (gz_have g) 0);[lia|specialize (nx_size ltac:(lia));lia]).
  unfold impl. rewrite GzipFreadModel.empty_request by eassumption. apply IK.implMDA_ret.
  unfold arm_regsSA. eapply (GzipFreadZeroLeafA.read R _ fr fc m p (ac_s1 F) (ac_lo F) (gz_err g) (gz_have g) size items);
    try solve [eassumption|lia|rewrite <-again;eassumption|left;lia].
  intros mm b2 b4 b5 b6 b7 y0 changes mem' stack' writable.
  replace (ret_pc _) with (pc 0x4afc) by (apply bv_eq;vm_compute;reflexivity).
  eapply (GzipFreadInertA.restore_state F FB R d s m c sv idx e g p overflow size items mm);try solve [eassumption|now exists lo,mid].
Qed.
End Call.
