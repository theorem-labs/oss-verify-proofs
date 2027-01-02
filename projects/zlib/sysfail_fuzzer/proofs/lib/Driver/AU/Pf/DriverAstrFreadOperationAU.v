(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadCallAU DriverAstrFreadFinishAU DriverAstrFreadSelectAU DriverAstrOperationsAU DriverAstrRepAU.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU DriverAstrFreadCallAU DriverAstrFreadFinishAU DriverAstrFreadSelectAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverStackOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition width (ov:bool) (size0:N) : Z := if ov then 4294967297 else Z.of_N size0.
Definition item_count (ov:bool) (size0 count0:N) : Z :=
  let size:=width ov size0 in
  if ov then 4294967296 else if negb (size=?0) && (32768 <? size*Z.of_N count0) then 32768/size else Z.of_N count0.
Definition body (w:option (N*DslState.handle zobj)) size0 count0 ov : MD Z :=
  match GzRdArmsS.gz_of w with
  | None=>retD DslState.DSL_SKIP
  | Some (idx,n,g)=>DriverAstrFreadCallAU.body resv idx n ov (width ov size0) (item_count ov size0 count0) g
  end.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Definition live_when (domain:actxA->DS->(word->option byte)->gzst->Prop) : Prop :=
  forall F FB R0 (d0:DS) m0 sv Rx (dx:DS) s mx cx idx e g byte count0 overflow p
    (ra t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 s6 s7 s10 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 -> length sv=13%nat ->
  0<=byte<256 -> 0<=count0<65536 -> 0<=p<2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx -> fpA F Rx ->
  MemInvAc LR HP AI (arm_ctxA F FB) Rx dx s mx cx -> (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx -> ArmKitPA.mfSA 0 d0 dx -> dinv dx -> frm0 fc ->
  d_pc d0<=d_fe d0 -> d_out_bytes d0+239*64<2^63 -> ShadowGzipHandle.source dx cx idx e g p -> domain F dx mx g ->
  let count:=count0 in
  impl Rx (DriverAstrFreadCallAU.body resv idx (DslState.h_n e) overflow (width overflow (Z.to_N (byte mod 17)))
    (item_count overflow (Z.to_N (byte mod 17)) (Z.to_N (count mod 4097))) g dx) s (DriverAstrFreadFinishAU.post F FB R0 d0 m0 sv)
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z overflow)) b1 b2 b3 b4 b5 b6 b7
      s6 (wz p) (wz (count mod 4097)) (wz byte) (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (AddrAUS.f_dsl_step+0x1160)) fc None mx (seg_rom psegsAUS)).
Definition live_site (domain:gzst->Prop) := live_when (fun _ _ _ g=>domain g).
Definition runtime F (d:DS) m g := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv /\ d_pc d<=d_fe d /\
  d_alloc_n d+ARM_TICKS_MAX<2^31 /\ GzBoundS.gz_runU (d_steps d) g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m.
Lemma runtime_kept F FB (d:DS) m mx g :
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> glob_shzSAU mx -> runtime F d m g -> runtime F d mx g.
Proof.
  intros keep shadow (reserved & cursor & room & run & kit).
  exact (conj reserved (conj cursor (conj room (conj run (DriverDispatchA.exit_kit_keep _ _ _ _ kit keep shadow))))).
Qed.
Definition read_runtime F (d:DS) m g := runtime F d m g /\ 1<=d_steps d /\ GzBoundS.gz_runU (d_steps d-1) g /\
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX.
Lemma read_runtime_kept F FB (d:DS) m mx g :
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx -> glob_shzSAU mx -> read_runtime F d m g -> read_runtime F d mx g.
Proof. intros writes shadow [run rest];split;[eapply runtime_kept;eassumption|exact rest]. Qed.
Definition all_selected (domain:gzst->Prop) (slots:list (DslState.handle zobj)) :=
  forall idx g, (idx<16)%N -> DslState.h_p (DslBytes.nthN idx slots DslState.h_empty)=Some (ZO_gz g) -> domain g.
Definition with_scope (domain:gzst->Prop) : Prop :=
  ltac:(let T:=eval unfold DriverAstrOperationsAU.operation, arm_stmtSAUx in (DriverAstrOperationsAU.operation resv 40%N) in
    let lifted:=eval pattern gz_roomSAU in T in lazymatch lifted with ?arm _ =>
      exact (arm (fun d=>gz_roomSAU d /\ all_selected domain (d_h d))) end).
Definition with_file_scope (file:SysState.sysS->Prop) (domain:gzst->Prop) : Prop :=
  ltac:(let T:=eval unfold DriverAstrOperationsAU.operation, arm_stmtSAUx in (DriverAstrOperationsAU.operation resv 40%N) in
    let lifted:=eval pattern gz_roomSAU in T in lazymatch lifted with ?arm _ =>
      exact (arm (fun d=>gz_roomSAU d /\ file (zt_sys (d_t d)) /\ all_selected domain (d_h d))) end).
Theorem for_handles_file file domain
    (native:live_when (fun F d m g=>file (zt_sys (d_t d)) /\ read_runtime F d m g /\ domain g)) :
  with_file_scope file domain.
Proof.
  unfold with_file_scope.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok sp block fp (c & mem) len frame fake inv ((cursor & room & output) & live) nbits reserved -> -> frm cap (gzip & initial_file & selected) kit.
  eapply (BufferContractAU.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 40%N d));
    [intros;apply GzipModel.capped_step;[lia|apply cap;lia]|].
  eapply (DriverAstrFreadSelectAU.select F FB R d s m c sv body (DriverAstrFreadFinishAU.post F FB R d m sv) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 (wz ShadowA.SHB) t3 t4 t5 t6 fr fc);try solve [eassumption|now exists lo,mid].
  intros w byte count0 overflow p dx cx Rx mx fy frx ry u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
    byte_range count_range address fpk fp' mem' frame' fake' preserved mf inv' frm' handles target source.
  destruct w as [[idx e]|].
  - destruct source as (g & found). pose proof found as (pv & slot & number & kind & payload & entry & word_at).
    rewrite (proj2 (Z.eqb_neq p 0) ltac:(lia)). unfold body,GzRdArmsS.gz_of. rewrite payload.
    eapply (native F FB R d m sv Rx dx s mx cx idx e g byte count0 overflow p ry u0 u1 u2 b1 b2 b3 b4 b5 b6 b7
      s6 s7 (wz ShadowA.SHB) u3 u4 u5 u6 frx fy);try eassumption.
    + eapply FrameAlignment.AU.arm_frame_aligned;exact mem.
    + unfold ARM_OUT_MAX,ARM_NOTES_MAX in output;lia.
    + split;[now rewrite target|]. split;[|apply (selected idx g slot);rewrite <-handles,entry;exact payload].
      assert (prior:GzBoundS.gz_runU (d_steps dx-1) g).
      { rewrite (ArmKitPA.mf_stepsA _ _ _ mf). apply (proj2 gzip idx g slot). rewrite <-handles,entry. exact payload. }
      split.
      2:{ rewrite (ArmKitPA.mf_stepsA _ _ _ mf),target. split;[exact (proj1 gzip)|].
          split;[now rewrite <-(ArmKitPA.mf_stepsA _ _ _ mf)|apply cap;lia]. }
      split;[exact reserved|]. split;[rewrite (ArmKitPA.mf_feA _ _ _ mf);exact (proj2 (ArmKitPA.mf_pcA _ _ _ mf))|].
      split;[pose proof (ArmKitPA.mf_alloc_nA _ _ _ mf);lia|]. split.
      * rewrite (ArmKitPA.mf_stepsA _ _ _ mf). apply (GzBoundS_proof.gz_runU_mono (d_steps d-1) (d_steps d) g ltac:(pose proof (proj1 gzip);lia)).
        apply (proj2 gzip idx g slot). rewrite <-handles,entry. exact payload.
      * exact (DriverDispatchA.exit_kit_keep _ _ _ _ kit preserved (minv_glob_shzSAU LR HP AI _ _ _ _ _ (ex_intro _ _ mem'))).
  - subst p. cbn [Z.eqb]. unfold body,GzRdArmsS.gz_of,retD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done.
    eapply (DriverAstrFreadFinishAU.exit_at F FB R d m sv Rx dx s mx cx 0);try solve [eassumption|unfold DslState.DSL_SKIP;lia].
Qed.
Theorem for_handles_read domain (native:live_when (fun F d m g=>read_runtime F d m g /\ domain g)) : with_scope domain.
Proof.
  assert (calls:live_when (fun F d m g=>True /\ read_runtime F d m g /\ domain g)).
  { unfold live_when in *. intros until fc. intros. eapply native;first [eassumption|tauto]. }
  pose proof (for_handles_file (fun _=>True) domain calls) as run.
  unfold with_file_scope in run. unfold with_scope. intros. eapply run;first [eassumption|tauto].
Qed.
Theorem for_handles_ctx domain (native:live_when (fun F d m g=>runtime F d m g /\ domain g)) : with_scope domain.
Proof.
  apply for_handles_read. unfold live_when in *. intros until fc.
  intros ok stack block aligned len br cr addr fpk fp mem frame fake saved mf inv form cursor out src ([run _] & tag).
  eapply native;try eassumption. exact (conj run tag).
Qed.
Theorem for_handles domain (native:live_site domain) : with_scope domain.
Proof.
  apply for_handles_ctx. unfold live_when,live_site in *.
  intros until fc. intros ok stack block aligned len br cr addr fpk fp mem frame fake saved mf inv form cursor out src (_ & tag).
  eapply native;eassumption.
Qed.
Theorem missing : with_scope (fun _=>False).
Proof. apply for_handles. unfold live_site,live_when. intros. contradiction. Qed.
Theorem fread (native:live_site (fun _=>True)) : DriverAstrOperationsAU.operation resv 40%N.
Proof.
  pose proof (for_handles _ native) as arm. unfold with_scope in arm. unfold DriverAstrOperationsAU.operation,arm_stmtSAUx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok sp block fp mem len frame fake inv running nbits reserved gp0 tp0 frm cap gzip kit.
  eapply arm;try eassumption. split;[exact gzip|intros idx g slot val;exact I].
Qed.
End Driver.
