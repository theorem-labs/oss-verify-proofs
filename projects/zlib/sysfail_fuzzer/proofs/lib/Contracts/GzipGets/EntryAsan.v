(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem PropExec AddrEval MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA SASpFrame ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require ShadowSite.
Local Open Scope Z_scope.

#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Definition resume : Z := (addr! (AddrAS.f_dsl_step + 0x474)).
Definition callsite {rc:runConstT} F FB p n fc m ms := exists t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 fr,
  ms=MS (arm_regsSA F FB (wz 2) (wz resume) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
    (wz p) (wz AddrAS.d_sc_io) (wz n) a3 a4 a5 a6 a7 (wz p) (wz (FB+208)) (wz n) s9 s10
    (wz ShadowA.SHB) t3 t4 t5 t6) fr (wz AddrAS.f_gzgets) fc None m (seg_rom psegsAS).

Section Site.
Context {rc : runConstT}.
Definition context_ok resv (F : actxA) (FB : Z) (sv : list word) : Prop :=
  actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
  /\ Driver.A.AsanW.ABase.ablk FB (FB + Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC)
  /\ length sv = 13%nat
  /\ Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv.

Definition state F FB R d s m c sv :=
  fpA F R /\ MemInvAc LibRepFullA.librepFullA Driver.A.Sp.LibRepA.hpA AI (arm_ctxA F FB) R d s m c /\
  (exists lo mid, dframeA F FB lo mid sv m) /\ dfkA FB m.

Definition returned_regs (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : word -> option byte)
    (ms' : machine_state) : Prop :=
  exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
    ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR' (wz RET) fc' None m' (seg_rom psegsAS).

Definition returned F FB R d0 m sv i serial p len (r : (option (list Z) * gzst) * DS) sy Ry ms :=
  let '((out,g),dy) := r in let filed := ShadowGzipHandle.store i serial g dy in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R Ry /\
  exists c my k fc s9 s10 s11,
    state F FB Ry filed sy my c sv /\ ShadowSite.room d0 k filed /\ 0<=k<=60 /\
    ShadowSite.filed filed c i g p /\ (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) /\
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m my /\ ShadowSite.line psegsAS AddrAS.d_sc_io my out /\ frm0 fc /\
    returned_regs F FB (wz 2) resume
      (wz (match out with None => 0 | Some _ => AddrAS.d_sc_io end))
      (wz p) (wz (FB+208)) (wz len) s9 s10 s11 fc my ms.

Definition call_for resv (domain : DS -> gzst -> Prop) := forall F FB R d0 d s m c sv i e g p b fc ms,
  domain d0 g -> ArmKitM1SA.boundedDA DslZlibS.SC_IO (ShadowSite.next d0)=(b,d) ->
  fst (ArmKitM1SA.hgetDA K_GZ d0)=Some (i,e) -> h_p e=Some (ZO_gz g) -> h_kind e=K_GZ ->
  context_ok resv F FB sv ->
  state F FB R d s m c sv -> ShadowSite.room d0 0 d ->
  ShadowSite.selected d c i e p -> GzBoundS.gz_runU (d_steps d-1) g -> 0<Z.of_N b<=32768 -> frm0 fc ->
  (exists mx, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit mx /\
    presFA AI (arm_ctxA F FB) (winArmSA F FB) mx m) -> callsite F FB p (Z.of_N b) fc m ms ->
  implMDA R (ShadowSite.run resv (Z.of_N b) g d) s (returned F FB R d0 m sv i (h_n e) p (Z.of_N b)) ms.
End Site.
