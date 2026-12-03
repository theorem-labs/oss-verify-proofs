(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsEntryA DeflateParamsByteA
  DeflateParamsScopeA DeflateParamsSelectA DeflateParamsSlotA DeflateParamsOpenA DeflateParamsReadA DeflateParamsBoundA
  DeflateParamsPendingA DeflateParamsPrintA DeflateParamsMessageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DeflateBlockOperationA DriverCloseSiteA DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsBodyA.
Section Operation.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx04 := (Q.ctx04 resv).
#[local] Abbreviation OPB04 := DeflateParamsBoundA.bounded.
#[local] Abbreviation dpar_post04 := (Q.dpar_post04 AI OPB04).
#[local] Abbreviation held04 := Q.held04.
#[local] Abbreviation room04 := Q.room04.
#[local] Abbreviation CAPN04 := Q.CAPN04.
#[local] Abbreviation evtF := ExecF.evtF.
Definition params_call : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (w40 w56 rcw : word) (k hnv lvl stg : Z) (z : zstrm)
      (ds ds' : deflate_state) zr
      (t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc [] w40 w56 (wz 0) (wz 0) -> room04 d0 k d -> dblk d ->
    held04 d slot z ds (Z.lor hnv 256) -> (oc <= CAPN04)%N -> -1 <= lvl <= 9 -> 0 <= stg <= 4 -> frm0 fc ->
    DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] (Z.of_N oc) z) lvl stg
      = (ds', zr) ->
    evtF psegsAS RNG
      (dpar_post04 F FB RNG d0 d s m sv hw slot pv so oc w40 w56 rcw (wz lvl) s8 s9 s10 (wz stg) k (Z.lor hnv 256) ds' zr)
      (MS (arm_regsSA F FB rcw (wz SA4_RET_PAR) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz lvl) (wz stg) a3 a4 a5 a6 a7
             (wz pv) (wz lvl) s8 s9 s10 (wz stg) t3 t4 t5 t6)
          FR (wz AddrAS.f_deflateParams) fc None m (seg_rom psegsAS)).

Theorem operation_4 : DriverCloseSiteA.close_spec resv -> params_call -> DeflateBlockOperationA.at_dispatch resv 4%N.
Proof.
  intros close params. unfold DeflateBlockOperationA.at_dispatch.
  intros. eapply Q.SA_A04_core with (exit_kitA:=DriverRuntimeKitA.kit) (IN04:=DeflateParamsScopeA.frame)
      (OPA04:=DeflateParamsOpenA.enabled) (OPB04:=DeflateParamsBoundA.bounded);
    first [eassumption|exact (DeflateParamsEntryA.store resv)|exact (DeflateParamsEntryA.want resv close)
      |exact (DeflateParamsByteA.byte resv)|exact (DeflateParamsScopeA.close_scope resv)|exact DriverDispatchA.exit_kit_keep
      |exact (DeflateParamsScopeA.open_scope resv)|exact (DeflateParamsSelectA.output_pointer resv)
      |exact (DeflateParamsSlotA.set_used resv)|exact (DeflateParamsOpenA.prepare resv)|exact (DeflateParamsReadA.read resv)
      |exact (DeflateParamsBoundA.set_capacity resv)|exact params|exact (DeflateParamsPendingA.pending resv)
      |exact (DeflateParamsPrintA.note resv)|exact (DeflateParamsBoundA.report_cells resv)|exact (DeflateParamsPrintA.report resv)
      |exact (DeflateParamsMessageA.message resv)|exact (DeflateParamsBoundA.finish resv)|reflexivity
      |eapply proj1; eassumption|eapply proj2; eassumption].
Qed.
End Operation.
