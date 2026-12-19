(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Spec Asan.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst PropExec MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadM GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AFpZone ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipGetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof GzipGetcFinishA GzipGetcSelectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A41_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From Stdlib Require Import Lia.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation MD := (DslMonad.MD PStateA AsanCtrl.aptr zt zobj).
Module Call := GzipGetcSiteA.
Module Finish := GzipGetcFinishA.
Module Select := GzipGetcSelectA.
Module IX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk.
Module Driver := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverOperationsA.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition body (w:option (N*DslState.handle zobj)) (v:N) : MD Z :=
  match GzRdArmsS.gz_of w with
  | None=>retD DslState.DSL_SKIP
  | Some (idx,n,g)=>bindD (Call.read resv v g) (fun '(val,g')=>
    bindD (ZArmsGen.hstore idx K_GZ (ZO_gz g') n) (fun _=>
    bindD (znote psa_so set_so_psa (SU_A41_note.gc41_line v val (gz_err g') (GzqS.gzeof_m g'))) (fun _=>
    retD (if val <? 0 then DslState.DSL_LIBERR else DslState.DSL_OK))))
  end.
Definition with_scope (scope:SysState.sysS->list (DslState.handle zobj)->Prop) : Prop :=
  ltac:(let T:=eval unfold Driver.operation, arm_stmtSAx in (Driver.operation resv 41%N) in
    let lifted:=eval pattern gz_roomSA in T in lazymatch lifted with ?arm _ =>
      exact (arm (fun d=>gz_roomSA d /\ scope (zt_sys (d_t d)) (d_h d))) end).
Theorem getc_with_scope scope
    (service : GzipGetc.Spec.contract (GzipGetc.Asan.image resv scope GzipGetc.Asan.Regular)) : with_scope scope.
Proof.
  pose proof (GzipGetc.Asan.lower resv scope GzipGetc.Asan.Regular service) as native.
  unfold with_scope.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp (c & mem) len frame fake inv ((cursor & room & output) & live) nbits reserved -> -> frm cap (gzip & file) kit.
  eapply (SA_A37_proof.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 41%N d));
    [intros;apply GzipModel.capped_step;[lia|apply cap;lia]|].
  eapply (Select.select_state F FB R d s m c sv body (Finish.post F FB R d m sv) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz FB) s7 s8 s9 s10 t3 t4 t5 t6 fr fc);try solve [eassumption|now exists lo,mid].
  intros w bit p dx cx Rx mx fy frx ry u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 choice address fpk fp' mem' frame' fake' preserved mf inv' frm' handles target bits source.
  destruct w as [[idx e]|].
  - destruct source as (g & found). pose proof found as (pv & slot & n & kind & payload & entry & word_at).
    rewrite (proj2 (Z.eqb_neq p 0) ltac:(lia)). unfold body,GzRdArmsS.gz_of. rewrite payload. unfold bindD at 1.
    eapply IX.implMDA_bind.
    { eapply (native F FB Rx dx s mx cx sv idx e g p bit ry u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s7 s8 s9 s10 (wz ShadowA.SHB) u3 u4 u5 u6 frx fy);
        try eassumption.
      - pose proof (ArmKitPA.mf_pcA _ _ _ mf). rewrite (ArmKitPA.mf_feA _ _ _ mf). lia.
      - pose proof (ArmKitPA.mf_alloc_nA _ _ _ mf). lia.
      - rewrite (ArmKitPA.mf_stepsA _ _ _ mf);apply gzip.
      - rewrite (ArmKitPA.mf_stepsA _ _ _ mf). apply (proj2 gzip idx g slot). rewrite <-handles,entry. exact payload.
      - rewrite target,handles;exact file.
      - exists m;exact (conj kit preserved). }
    intros [[val g'] dr] sx Ry ms (k & cy & my & fz & fr' & rz & z0 & z1 & z2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v8 & v9 & v10 & v11 & z3 & z4 & z5 & z6 & -> & form & width & growing & fp'' & memory & real & fh & kept & ticks & bound & valid & stored & pointed).
    set (filed:=ShadowGzipHandle.store idx (DslState.h_n e) g' dr) in *.
    eapply (Finish.finish F FB R d m sv Ry filed sx my cy g' idx k p bit val rz z0 z1 z2 c0 c1 c2 c3 c4 c5 c6 c7 v8 v9 v10 v11 z3 z4 z5 z6 fr' fz);
      try solve [eassumption|lia].
    + eapply FrameAlignment.A.arm_frame_aligned;exact mem.
    + eapply FP.fpk_trans;eassumption.
    + eapply ASpPresSA.presFA_trans;eassumption.
    + change (ArmKitPA.mfSA (0+k) d filed). eapply ArmKitPA.mf_transA;eassumption || lia.
    + pose proof (ArmKitPA.mf_pcA _ _ _ ticks). rewrite (ArmKitPA.mf_feA _ _ _ ticks);lia.
    + pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf). pose proof (ArmKitPA.mf_out_bytesA _ _ _ ticks).
      unfold ARM_OUT_MAX,ARM_NOTES_MAX in output;lia.
  - subst p. cbn [Z.eqb]. unfold body,GzRdArmsS.gz_of,retD. apply IX.implMDA_ret,ExecF.evtF_done.
    eapply (Finish.exit_at F FB R d m sv Rx dx s mx cx 0);try solve [eassumption|unfold DslState.DSL_SKIP;lia].
Qed.
Definition with_files files := with_scope (fun sys _=>files sys).
Theorem getc_with_files files (native:Call.call_at resv files) : with_files files.
Proof. exact (getc_with_scope _ (GzipGetc.Asan.lift resv _ GzipGetc.Asan.Regular native)). Qed.
Theorem getc (native:Call.call resv) : Driver.operation resv 41%N.
Proof.
  pose proof (getc_with_files Call.capped native) as arm. unfold with_files,with_scope in arm. unfold Driver.operation,arm_stmtSAx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit.
  eapply arm;try eassumption. split;[exact gzip|unfold Call.capped;apply cap;lia].
Qed.
Theorem getc_at_dispatch (native:Call.call_at resv Call.read_file) : DriverStackOperationA.at_dispatch resv 41%N.
Proof.
  pose proof (getc_with_files Call.read_file native) as arm. unfold with_files,with_scope in arm. unfold DriverStackOperationA.at_dispatch. unfold arm_stmtSAx_for.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit.
  eapply arm;try solve [eassumption|eapply proj1;eassumption].
  split;[tauto|]. unfold Call.read_file,Call.capped. specialize (cap ltac:(lia)). tauto.
Qed.
Definition at_handles (guard:list (DslState.handle zobj)->Prop) : Prop :=
  ltac:(let T:=eval unfold DriverStackOperationA.at_dispatch in (DriverStackOperationA.at_dispatch resv 41%N) in
    let U:=eval unfold arm_stmtSAx_for in T in
    let lifted:=eval pattern gz_roomSA in U in lazymatch lifted with ?arm _ =>
      exact (arm (fun d=>gz_roomSA d /\ guard (d_h d))) end).
Theorem getc_at_handles guard (native:Call.call_with resv (fun sys slots=>Call.read_file sys /\ guard slots)) : at_handles guard.
Proof.
  pose proof (getc_with_scope _ (GzipGetc.Asan.lift resv _ GzipGetc.Asan.Regular native)) as arm. unfold with_scope in arm. unfold at_handles.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit.
  eapply arm;try solve [eassumption|eapply proj1;eassumption].
  unfold Call.read_file,Call.capped. specialize (cap ltac:(lia)). tauto.
Qed.
End Driver.
