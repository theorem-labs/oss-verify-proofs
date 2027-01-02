(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepCurDef_r2 LibRepCur_r2_proof.

Open Scope Z_scope.

Lemma SDC : forall (m : word -> option byte) L HA pv z ds,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds ->
    exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR m pv ni ai no ao.
Proof.
  intros m L HA pv z ds H.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.srep_def_cur_ok m L HA pv z ds H) as (ni & ai & no & ao & C).
  exists ni, ai, no, ao. exact C.
Qed.

Lemma SDCF : forall (m m' : word -> option byte) L HA pv z ds,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds ->
    (forall a, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm pv a
                /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.cur_ivlP pv a)
               \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a ->
               m' (wa a) = m (wa a)) ->
    (exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR m' pv ni ai no ao) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds H AG CW.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.srep_def_cur_frame_ok m m' L HA pv z ds H).
  - intros a [[FS NC]|FB]; apply AG; [left; split; [exact FS|] | right; exact FB].
    intros CP. apply NC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.cur_ivlP in CP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.cur_ivl. lia.
  - destruct CW as (ni & ai & no & ao & CW). exists ni, ai, no, ao. exact CW.
Qed.

Lemma SREP_INF_CUR : forall (m : word -> option byte) L HA pv z st,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiRepU.srep_inf m L HA pv z st ->
    exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR m pv ni ai no ao.
Proof.
  intros m L HA pv z st H.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_cur_ok m L HA pv z st H) as (ni & ai & no & ao & C).
  exists ni, ai, no, ao. exact C.
Qed.

Lemma SREP_INF_CUR_FRAME : forall (m m' : word -> option byte) L HA pv z st,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiRepU.srep_inf m L HA pv z st ->
    (forall a, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm pv a
                /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.cur_ivlP pv a)
               \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a ->
               m' (wa a) = m (wa a)) ->
    (exists ni ai no ao : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR m' pv ni ai no ao) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiRepU.srep_inf m' L HA pv z st.
Proof.
  intros m m' L HA pv z st H AG CW.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_cur_frame_ok m m' L HA pv z st H).
  - intros a [[FS NC]|FB]; apply AG; [left; split; [exact FS|] | right; exact FB].
    intros CP. apply NC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.cur_ivlP in CP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.cur_ivl. lia.
  - destruct CW as (ni & ai & no & ao & CW). exists ni, ai, no, ao. exact CW.
Qed.
