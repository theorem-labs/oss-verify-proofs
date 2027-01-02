(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepCurDef_r2.

Open Scope Z_scope.

Lemma SDC : forall (m : word -> option byte) L HA pv z ds,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def m L HA pv z ds ->
    exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.zs_curwR m pv ni ai no ao.
Proof.
  intros m L HA pv z ds H.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_cur_ok m L HA pv z ds H) as (ni & ai & no & ao & C).
  exists ni, ai, no, ao. exact C.
Qed.

Lemma SDCF : forall (m m' : word -> option byte) L HA pv z ds,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def m L HA pv z ds ->
    (forall a, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm pv a
                /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZRepLawsP.cur_ivlP pv a)
               \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a ->
               m' (wa a) = m (wa a)) ->
    (exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.zs_curwR m' pv ni ai no ao) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRepP.srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds H AG CW.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_cur_frame_ok m m' L HA pv z ds H AG).
  destruct CW as (ni & ai & no & ao & CW). exists ni, ai, no, ao. exact CW.
Qed.

Lemma SREP_INF_CUR : forall (m : word -> option byte) L HA pv z st,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf m L HA pv z st ->
    exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.zs_curwR m pv ni ai no ao.
Proof.
  intros m L HA pv z st H.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_cur_ok m L HA pv z st H) as (ni & ai & no & ao & C).
  exists ni, ai, no, ao. exact C.
Qed.

Lemma SREP_INF_CUR_FRAME : forall (m m' : word -> option byte) L HA pv z st,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf m L HA pv z st ->
    (forall a, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm pv a
                /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZRepLawsP.cur_ivlP pv a)
               \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a ->
               m' (wa a) = m (wa a)) ->
    (exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurDef_r2.zs_curwR m' pv ni ai no ao) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf m' L HA pv z st.
Proof.
  intros m m' L HA pv z st H AG CW.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_cur_frame_ok m m' L HA pv z st H AG).
  destruct CW as (ni & ai & no & ao & CW). exists ni, ai, no, ao. exact CW.
Qed.
