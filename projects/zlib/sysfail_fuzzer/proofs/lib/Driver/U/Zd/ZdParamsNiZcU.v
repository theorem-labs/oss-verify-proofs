(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdRdiBsU ZdParamsNiStmtU ZdParamsNiHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcRep0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzPswU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma bs_room_zc : forall (m : mem) L HA pv z ds,
  ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds + ds_lookahead ds < 2^63.
Proof.
  intros m L HA pv z ds SR.
  destruct SR as (ds' & DQ & (S & p & gh & SA) & _ & _ & _ & RD).
  pose proof (ZdRdiBsU.bsroom_rdi ds z RD) as B.
  destruct SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & LA & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_f ds ds' DQ) as F.
  do 21 (destruct F as (_ & F)). destruct F as (EL & _). lia.
Qed.

 
Lemma tbyx_nohead : forall (trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop),
  (forall m t LA HA, trep m t LA HA -> DslZlibS.zt_heads t = []) ->
  forall (m : mem) t LA HA g, trep m t LA HA ->
  Forall (fun b => 0 <= b < 256)
    (match gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros trep NH m t LA HA g TR. rewrite (NH m t LA HA TR).
  first [ constructor | cbn; constructor | vm_compute; constructor ].
Qed.

Section ParamsNiZc.
Context {rc : runConstT}.
Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
 
Hypothesis TREP_NOHEAD : forall m t LA HA, trep m t LA HA -> DslZlibS.zt_heads t = [].
Variable ni : Z.
 
Hypothesis ZD_BLOCK_NI : @ZdParamsNiHzU.zd_block_ni_stmt rc AddrUS.f_zcalloc AddrUS.f_zcfree 0 trep ni (fun g => g = 0).

Theorem deflateParams_stmtU_ni_zc0 :
  ZdParamsNiStmtU.deflateParams_stmtU_ni ZcRep0U.srep_def_zc0 trep ni.
Proof.
  change (ZdParamsNiStmtU.deflateParams_stmtU_ni
            (fun m L HA pv z ds => ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds
                                   /\ (fun g => g = 0) (ds_gzhead ds))
            trep ni).
  eapply ZdParamsNiHzU.deflateParams_stmtU_ok_zc_ni;
    first [ exact ZD_BLOCK_NI | exact bs_room_zc | exact ZdHzPswU.rdi_params_switch14 | exact (tbyx_nohead trep TREP_NOHEAD) ].
Qed.
End ParamsNiZc.

 
Definition deflateParams_stmtU_ni_zc0_sp {rc : runConstT} :=
  @deflateParams_stmtU_ni_zc0 rc ZdParamsNiStmtU.TREP_spU (fun m t LA HA H => H).
