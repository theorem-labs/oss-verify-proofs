(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Image Arr Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA StdioFilesA RTlsA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ASpPresSA ASpKitSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A28_probe SA_A54_cl SystemOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SyscallPostA InterceptedWritesA Plan28CallEnvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_tramp_sysm_file_set F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileEffectsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation dep := TrampSysStmt2SA.FSET_DEPTH_A.
Section Calls.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (R:footprint) (Q:machine_state->Prop) (FR:bvmap 5 word) (fc:bv 32) (d:DS) (s:PStateA) (m:mem) (c:vmc) (sv:list word).
 Variables (ra gp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
 Definition run pc (mx:mem) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
   evtF psegsAS R Q (MS (mkR ra (wz (ac_s1 F)) gp (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR pc fc None mx (seg_rom psegsAS)).
 Hypothesis OK:actx_okA F. Hypothesis ESP:ac_sp F=ac_s1 F+SA_DS_FRAME. Hypothesis BK:ABase.ablk FB (FB+1024). Hypothesis LEN:length sv=13%nat.
 Hypothesis FP:fpA F R. Hypothesis MC:MemInvAc librep hp AI (arm_ctxA F FB) R d s m c.
 Hypothesis DF:exists lo mid,dframeA F FB lo mid sv m. Hypothesis DK:dfkA FB m.
 Definition done k st r := forall mx, MemInvAc librep hp AI (arm_ctxA F FB) R (sd_t d (zt_set_sys (d_t d) st)) s mx c ->
  (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx ->
  munch (FileEffectsA.writes (ac_s1 F-k) (ac_s1 F)) m mx -> wmono psegsAS m mx ->
  forall z0 z1 z2 b1 b2 b3 b4 b5 b6 b7 z3 z4 z5 z6,run (ret_pc ra) mx z0 z1 z2 (wz r) b1 b2 b3 b4 b5 b6 b7 z3 z4 z5 z6.
 Lemma file_set P (p:list Z) t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
   let n:=Z.of_nat (length p) in 0<P<2^64 -> n<=SysState.FILE_MAX -> Forall (fun b=>0<=b<256) p ->
   bytes_at psegsAS m P (to_bytes p) -> TrampSysStmt2SA.buf_asanA m R P n ->
   TrampSysStmt.buf_apart AddrAS.d_fabsent dep P n (wz (ac_s1 F)) (wz RATP_A) ->
   (let '(r,st):=SysState.sysm_file_set (zt_sys (d_t d)) p n false in done dep st r) ->
   run (wz AddrAS.f_tramp_sysm_file_set) m t0 t1 t2 (wz P) (wz n) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
 Proof.
   intros n PV CAP BY CELL BUF AP K.
   pose proof (Plan28CallEnvSA.plan28_call_environment librep hp AI F FB R d s m OK ESP FP (ex_intro _ c MC)) as ENV.
   cbv zeta in ENV. destruct ENV as (PRE & IC & RI & RS).
   pose proof OK as (AL & LO & ROOM & SP & HI & _).
   assert (NUM:ac_lo F+4096<=ac_s1 F-dep /\ HIGHMEM_LO<=ac_s1 F-dep /\ ac_s1 F<=2^47) by (pose proof (@ATOP_lo rc);change dep with 4128;unfold ARM_STACK_A,SA_DS_FRAME,HIGHMEM_LO in *;lia).
   assert (SH:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply wa_unsigned;change dep with 4128 in NUM;unfold HIGHMEM_LO in NUM;lia).
   assert (PU:bv_unsigned (wz P)=P) by (apply wa_unsigned;lia).
   pose proof (F_tramp_sysm_file_set.tramp_sysm_file_setSA_spec rc R ra (wz (ac_s1 F)) gp (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F)) (wz P) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (zt_sys (d_t d)) n (ac_lo F) (to_bytes p) PRE eq_refl ltac:(unfold n,SysState.FILE_MAX in *;lia)
      ltac:(intros _ _;rewrite PU;split;[exact CELL|split;[unfold n,to_bytes;rewrite length_map,Nat2Z.id;reflexivity|exact AP]])
      IC ltac:(intros _ _;rewrite PU;exact BUF) RI ltac:(rewrite SH;exact RS)) as RUN.
   rewrite PU,(proj2 (Z.eqb_neq P 0) ltac:(lia)),(SA_A28_proof.to_bytes_unsigned28A p BY) in RUN.
   destruct (SysState.sysm_file_set (zt_sys (d_t d)) p n false) as [r st] eqn:SET.
   eapply evtF_cut;[exact RUN|].
   intros ms (z0 & z1 & z2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & mx & -> & MU & WM & MI & ST & Z1 & SYS).
   destruct IC as (_ & _ & _ & _ & Z0 & _).
   assert (M:munch (FileEffectsA.writes (ac_s1 F-dep) (ac_s1 F)) m mx).
   { rewrite <- SH. eapply FileEffectsA.stack_unchanged;[rewrite SH;unfold HIGHMEM_LO in NUM;lia|change dep with 4128;lia|rewrite SH;lia|exact Z0|exact Z1|exact MU]. }
   rewrite SH in ST. destruct (FileEffectsA.state F FB R d s m mx c sv dep st OK ESP BK LEN FP MC DF DK ltac:(change dep with 4128;lia) ltac:(lia) M WM MI ST SYS) as (M1 & DF1 & DK1 & P1).
   apply K;assumption.
 Qed.
 Lemma digest t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
   done 0 (zt_sys (d_t d)) (SysState.sysm_file_digest (zt_sys (d_t d))) ->
   run (wz AddrAS.f_tramp_sysm_file_digest) m t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
 Proof.
   intro K. pose proof (Plan28CallEnvSA.plan28_call_environment librep hp AI F FB R d s m OK ESP FP (ex_intro _ c MC)) as ENV.
   cbv zeta in ENV. destruct ENV as ((SYS & ST & DS & MI & AP & TP) & _ & RI & RS).
   pose proof OK as (AL & LO & ROOM & SP & HI & _). pose proof (@ATOP_lo rc) as AT.
   assert (NUM:ac_lo F+4096<=ac_s1 F /\ HIGHMEM_LO<=ac_s1 F /\ ac_s1 F<=2^47) by (unfold ARM_STACK_A,SA_DS_FRAME,HIGHMEM_LO in *;lia).
   assert (SH:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply wa_unsigned;unfold HIGHMEM_LO in NUM;lia).
   assert (PRE:TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent 0 m (zt_sys (d_t d)) (wz (ac_s1 F)) (wz RATP_A) (ac_lo F)).
   { unfold TrampSysStmt.sys_pre. split;[exact SYS|]. split;[exact ST|]. split;[rewrite SH;lia|]. split;[exact MI|]. split;[left;rewrite SH;assert (fin<=HIGHMEM_LO) by (vm_compute;discriminate);lia|exact TP]. }
   eapply evtF_cut;[apply (F_tramp_sysm_file_digest.tramp_sysm_file_digestSA_spec R ra (wz (ac_s1 F)) gp (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (zt_sys (d_t d)) (ac_lo F) PRE RI)|].
   intros ms (z0 & z1 & z2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & mx & -> & MU & WM & MX & STX & SYS').
   rewrite SH in MU,STX.
   destruct (FileEffectsA.state F FB R d s m mx c sv 0 (zt_sys (d_t d)) OK ESP BK LEN FP MC DF DK ltac:(lia) ltac:(lia) MU WM MX STX SYS') as (MC1 & DF1 & DK1 & PR).
   apply K;assumption.
 Qed.
End Calls.
