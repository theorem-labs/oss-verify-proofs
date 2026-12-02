(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadCallA GzipGetcCallerA GzErrorCallA GzRdOpsNrLeafPfA GzipFreadSetupA GzipFreadOperationA GzipFreadWrongModeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA ArmGzLeafRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA ShadowA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import D_DISPATCH_proofSA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA.
Module Op := GzipFreadOperationA.
Module Setup := GzipFreadSetupA.
Module Slot := Setup.Slot.
Module Driver := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverOperationsA.
Section Arm.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition callee_when (domain:actxA->DS->(word->option byte)->gzst->Z->Z->Prop) : Prop :=
  forall F FB R (d:DS) s m c sv idx e g p (overflow:bool) size items
    (a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> Blocks.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  SA_A37_proof.src37 d c idx e g p -> frm0 fc -> domain F d m g size items ->
  (if overflow then size=4294967297 /\ items=4294967296 else 0<=size<=16 /\ 0<=items<=4096 /\ size*items<=32768) ->
  Call.spills F overflow size items m ->
  let shown:=(fun n:Z=>if overflow then 0 else n) in
  impl R (GzipFreadModel.read resv size items g d) s (Call.returned F FB sv idx (DslState.h_n e) p overflow size items R d m)
    (MS (arm_regsSA F FB (wz (FB+256)) (pc 0x4afc) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz buf) (wz size)
      (wz items) (wz p) a4 a5 a6 a7 (wz p) (wz (Z.b2z overflow)) (wz (shown size)) rresult rerr (wz items) t3 t4 t5 t6) fr (wz AddrAS.f_gzfread) fc None m (seg_rom image)).
Definition callee_for (domain:gzst->Z->Z->Prop) := callee_when (fun _ _ _ g size items=>domain g size items).
Definition callee (domain:gzst->Prop) := callee_for (fun g _ _=>domain g).
Lemma operand_range (z n:Z) (overflow:bool) : 0<=z<=16 -> 0<=n<=4096 ->
  let size:=Op.width overflow (Z.to_N z) in let items:=Op.item_count overflow (Z.to_N z) (Z.to_N n) in
  if overflow then size=4294967297 /\ items=4294967296 else 0<=size<=16 /\ 0<=items<=4096 /\ size*items<=32768.
Proof.
  intros zr nr. destruct overflow;[split;reflexivity|]. cbv zeta. unfold Op.item_count,Op.width.
  rewrite !Z2N.id by lia. destruct (Z.eqb_spec z 0) as [->|nz];cbn [negb andb];[lia|].
  destruct (Z.ltb_spec 32768 (z*n));[|lia]. pose proof (Z.div_mod 32768 z nz).
  pose proof (Z.mod_pos_bound 32768 z ltac:(lia)). assert (0<=32768/z) by (apply Z.div_pos;lia). nia.
Qed.
Lemma site_when (domain:actxA->DS->(word->option byte)->gzst->Prop)
    (keep:forall F FB d m mx g,presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx -> glob_shzSA mx -> domain F d m g -> domain F d mx g)
    (native:callee_when (fun F d m g _ _=>domain F d m g)) : Op.live_when resv domain.
Proof.
  unfold Op.live_when.
  intros F FB R0 d0 m0 sv R d s m c idx e g byte count overflow p ra t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 s6 s7 s10 t3 t4 t5 t6 fr fc
    ok stack block aligned len br cr addr fpk fp mem real fake preserved ticks inv frm cursor out src owned.
  cbv zeta. unfold impl. eapply ITreeAU2.implF_evtF;[|intros mx valid;exact valid].
  eapply (Setup.prepare F FB R d s c sv _ m p byte count overflow ra t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 s7 s10 t3 t4 t5 t6 fr fc);
    [exact br|exact cr|exact (conj ok (conj stack (conj block len)))|exact (conj fp (conj mem (conj real fake)))|].
  intros mx (fp' & mem' & real' & fake') kept spills.
  set (size:=Op.width overflow (Z.to_N (byte mod 17))) in *.
  set (items:=Op.item_count overflow (Z.to_N (byte mod 17)) (Z.to_N (count mod 4097))) in *.
  pose proof (Z.mod_pos_bound byte 17 ltac:(lia)) as sz. pose proof (Z.mod_pos_bound count 4097 ltac:(lia)) as ns.
  pose proof (operand_range (byte mod 17) (count mod 4097) overflow ltac:(lia) ltac:(lia)) as shape.
  cbv zeta in shape. fold size items in shape.
  assert (limits:forall (o:bool) (x y:Z), (if o then x=4294967297 /\ y=4294967296 else 0<=x<=16 /\ 0<=y<=4096 /\ x*y<=32768) ->
      0<=x<2^64 /\ 0<=y<2^64) by (intros [] x y bound;lia).
  destruct (limits overflow size items shape) as (sw & iw).
  pose proof src as ((pos & hi) & valid & other).
  eapply (Call.read_call resv F FB sv idx (DslState.h_n e) p overflow size items R0 d0 m0 R d s mx g b4 b5 b6 b7 (wz count) s10
    t0 t1 t2 t3 t4 t5 t6 fr fc);try solve [eassumption|lia].
  - eapply ASpPresSA.presFA_trans;eassumption.
  - eapply native;try eassumption. eapply keep;[exact kept|exact (minv_glob_shzSA lr hp AI _ _ _ _ _ (ex_intro _ _ mem'))|exact owned].
Qed.
Lemma site domain (native:callee domain) : Op.live_site resv domain.
Proof. eapply site_when;[intros;assumption|exact native]. Qed.
Lemma site_ctx domain (native:callee_when (fun F d m g _ _=>Op.runtime resv F d m g /\ domain g)) :
  Op.live_when resv (fun F d m g=>Op.runtime resv F d m g /\ domain g).
Proof.
  eapply site_when;[|exact native]. intros F FB d m mx g writes shadow (runtime & tag). split;[eapply Op.runtime_kept;eassumption|exact tag].
Qed.
Theorem fread_from_callee (native:callee (fun _=>True)) : Driver.operation resv 40%N.
Proof. apply Op.fread,site;exact native. Qed.
Theorem fread_from_read_mode (reads:callee (fun g=>gz_mode g=GZ_READ)) : Driver.operation resv 40%N.
Proof.
  apply fread_from_callee. unfold callee,callee_for,callee_when in *. intros F FB R d s m c sv idx e g p ov size items a4 a5 a6 a7 rr re t0 t1 t2 t3 t4 t5 t6 fr fc
    ok top block fp len mem frame fake inv src form _ shape spills.
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [mode|other].
  - eapply reads;eassumption.
  - eapply GzipFreadWrongModeA.read;eassumption.
Qed.
Theorem wrong_mode : Op.with_scope resv (fun g=>gz_mode g<>GZ_READ).
Proof.
  apply Op.for_handles,site. unfold callee,callee_for,callee_when. intros.
  eapply GzipFreadWrongModeA.read;eassumption.
Qed.
End Arm.
