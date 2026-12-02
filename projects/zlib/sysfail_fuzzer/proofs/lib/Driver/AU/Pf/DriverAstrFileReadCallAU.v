(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPreservationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA StdioFilesA RTlsA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpPresSAU ASpKitSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciCellsStatSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SystemOperationsAU FileReadEnvAU FileReadStateAU FileReadMemoryAU FileReadCellsAU FileWindowAU BufferSourceAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ReadKitP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A30_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_file_get FileGetSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation buf := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_file.
Local Notation dep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.FGET_DEPTH_A.
Local Notation cap := (Z.of_N FILE_GET_MAX).
Local Notation sy d := (zt_sys (d_t d)) (only parsing).
Local Ltac num := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Section Read.
 Context {rc:runConstT}.
 Lemma memory : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadMemoryAU.statement OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI.
 Proof. assert (BI:A_DSLC_LO<=buf /\ buf+65536<=A_DSLC_HI) by (split;num).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadMemoryAU.restore;first [operation_frame|operation_cell|solve [destruct AciCellsSAU.cell_sysSAU as (iv & I & L & H);cell_end iv I]|destruct OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciCellsStatSAU.cell_dslcSAU as (iv & I & L & H);cell_end iv I]. Qed.
 Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (Q:machine_state->Prop) (d:DS) (s:PStateA) (m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
 #[local] Abbreviation sp := (ac_s1 F).
 #[local] Abbreviation gp := (wz (ac_gp F)).
 #[local] Abbreviation G := (arm_ctxA F FB).
 Let point pc mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 :=
    MS (mkR ra (wz sp) gp (wz RATP_A) u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
     FR pc fc None mx (seg_rom psegsAUS).
 Theorem run r bs : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
  MemInvAc librep hp AI G R d s m c -> length sv=13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
  SysState.sysm_file_get (sy d) cap false=(r,bs) ->
  (forall mx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6,MemInvAc librep hp AI G R d s mx c -> dframeA F FB lo mid sv mx -> dfkA FB mx ->
    presFA AI G (winArmSAU F FB) m mx -> Forall (fun b=>0<=b<256) bs -> 0<=zlength bs<=cap ->
    bytes_at psegsAUS mx buf (to_bytes bs) -> -2^31<=SysState.sysm_file_present (sy d)<2^31 -> 0<=SysState.sysm_file_size (sy d)<2^64 ->
    ExecF.evtF psegsAUS R Q (point (ret_pc ra) mx u0 u1 u2 (wz (zlength bs)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6)) ->
  ExecF.evtF psegsAUS R Q (point (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_tramp_sysm_file_get) m t0 t1 t2 (wz buf) (wz cap) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6).
 Proof.
  intros ctx top fake fp strong len df fk model K.
  apply DriverAstrRepAU.cells in strong as [inv buffer_ok].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadEnvAU.get_call_environment30SA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI F FB R d s m ctx top fp (ex_intro _ c inv)) as (pre & ic & ri & rs).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ (proj1 pre)) as wf.
  destruct (SU_A30_proof.fget_facts30 (sy d) r bs wf model) as (count & extent & valid).
  pose proof wf as (_ & _ & _ & _ & _ & _ & _ & _ & sz & _).
  assert (file_size:0<=SysState.sysm_file_size (sy d)<2^64) by (unfold SysState.sysm_file_size;destruct SysState.s_absent;lia).
  assert (present:-2^31<=SysState.sysm_file_present (sy d)<2^31) by (unfold SysState.sysm_file_present;destruct SysState.s_absent;lia).
  assert (count_bound:0<=r<=cap) by (change (0<=r<=16384);rewrite count;unfold SysState.zmin;destruct (Z.ltb_spec (SysState.sysm_file_size (sy d)) 16384);lia).
  destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) inv) as (la & lb & er & opened).
  pose proof opened as (_ & _ & _ & _ & _ & _ & old & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (buffer & cells) & _) & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadCellsAU.split_file30SA m 65536 buffer (Z.to_nat r) ltac:(apply Nat2Z.inj_le;rewrite Z2Nat.id by lia;change (r<=65536);change cap with 16384 in *;lia) cells) as (head & tail & front & back).
  pose proof ctx as (_ & floor & depth & high & ceiling & _). pose proof (@ATOP_lo rc) as atop.
  assert (bound:HIGHMEM_LO<=sp-dep /\ sp<=2^47) by (change dep with 4144;unfold ARM_STACK_A,SAU_DS_FRAME,HIGHMEM_LO in *;lia).
  assert (stack:bv_unsigned (wz sp)=sp) by (apply wa_unsigned;unfold HIGHMEM_LO in bound;change dep with 4144 in bound;lia).
  assert (ap:TrampSysStmt.buf_apart OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent dep buf r (wz sp) (wz RATP_A)).
  { right;rewrite stack. assert (buf+65536<=tab /\ buf+65536<=HIGHMEM_LO /\ buf+65536<=SysStep.errno_addr (wz RATP_A) \/ False) by (left;repeat split;num).
    change cap with 16384 in count_bound. repeat split;first [left;lia|lia]. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWindowAU.window F FB R d s m c r ctx top fp inv ltac:(change cap with 16384 in *;lia)) as (_ & win & _).
  assert (runtime:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FileGetSpecAU.buf_rt_apartA buf r).
  { right;split;[intros x [slot|[slot|[slot|[slot|[slot|slot]]]]];left;change cap with 16384 in count_bound;lia|repeat split;left;change cap with 16384 in count_bound;lia]. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sysm_file_get.tramp_sysm_file_getSAU_spec rc R ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz buf) (wz cap) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m (sy d) cap (ac_lo F) head pre eq_refl ltac:(change cap with 16384;lia)) as call.
  cbv zeta in call;rewrite (wa_unsigned buf ltac:(lia)),<-count in call. change (buf =? 0) with false in call.
  specialize (call (fun _=>conj front ap) ic (fun _=>win) (fun _=>runtime) ri ltac:(rewrite stack;exact rs)). rewrite model in call.
  eapply ExecF.evtF_cut;[exact call|].
  intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & -> & mu & mono & good & st & sh & sys & write).
  specialize (write ltac:(lia)). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadStateAU.get_writes_post30SA _ _ _ _ ctx top mu) as w.
  rewrite stack in sh. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileReadStateAU.file_get_close30SA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI memory OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SystemOperationsAU.syscall_state F FB R d s c m mx lo mid sv r _ ctx top fake fp inv len df fk count count_bound
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SystemOperationsAU.syscall_errno _ _ _ _ _ old) w mono good sh sys write) as (inv' & df' & fk' & pr).
  assert (buffer_after : KeepDefsSAU.astr_okSAU mx).
  { eapply GzipPrintfPreservationAU.outside_writes;[exact w|exact mono| |exact buffer_ok].
    apply FileReadStateAU.image_apart30.
    - change (ATOP+1024<=sp-4144 /\ sp+SAU_DS_FRAME<=2^47).
      unfold ARM_STACK_A,SAU_DS_FRAME in *;lia.
    - num.
    - first [left;num|right;num].
    - first [left;num|right;change cap with 16384 in count_bound;lia]. }
  pose proof (proj2 (DriverAstrRepAU.cells _ _ _ _ _ _) (conj inv' buffer_after)) as strong_after.
  rewrite <-extent. eapply K;first [exact strong_after|exact df'|exact fk'|exact pr|exact valid|lia|eapply ReadKitP.rw_CB_bytes_at;exact write|exact present|exact file_size].
 Qed.
End Read.
