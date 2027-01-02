(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsModelA DeflateParamsSlotAU DeflateDictionaryCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsSlotAU.
Module HS:=ArmHsetSA.
Section Update.
Context {rc:runConstT}.
Variables (F:actxA) (RNG:footprint) (d d0:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z))
          (er:word) (HA:Z->option Z) (slot:N) (pv oc hn lvl stg k:Z) (z:zstrm) (ds ds':deflate_state) (zr:ZRet).
Let next:=Q.hsd04 slot (zr_strm zr) ds' hn d.
Hypotheses (opened:MemInvAo LR HP AI F RNG d s m c LA LBL er)
 (lib:LibRepFullA.librepFullAH HA m d (pws c) LA LBL)
 (held:Q.held04 d slot z ds hn) (ptr:nthN slot (pws c) 0=pv)
 (ocb:0<=oc<2^31) (room:Q.room04 d0 k d) (blk:dblk d)
 (model:DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl stg=(ds',zr)).
Lemma state : Q.room04 d0 k next /\ dblk next /\ Q.held04 next slot (zr_strm zr) ds' hn.
Proof.
  destruct opened as (_ & _ & wf & _). destruct held as [small at_slot].
  pose proof (vw_h_len _ wf) as length.
  assert (idx:(N.to_nat slot<List.length (d_h d))%nat) by lia.
  assert (now:Q.held04 next slot (zr_strm zr) ds' hn) by (split;[exact small|apply HS.nthN_setHS_same; exact idx]).
  assert (nr:0<=hn<2^64).
  { pose proof (vw_h _ wf) as values. apply Forall_forall with (x:=nth (N.to_nat slot) (d_h d) h_empty) in values;[|apply nth_In;exact idx].
    rewrite <-KitFacts.nthN_nth,at_slot in values;exact (proj2 values). }
  split.
  - destruct room as (sp & gz & mf & di). split;[exact sp|]. split;[exact gz|]. split.
    + apply SA_A05_proof_3.tune_mf_slot05;exact mf.
    + apply deflateReset_siteSA_proof.dinv_set_hDR;[exact di| | | |].
      * unfold next,Q.hsd04;cbn [sd_h d_h];rewrite KitFacts.set_nthN_set_nth,KitFacts.length_set_nth;exact length.
      * rewrite KitFacts.set_nthN_set_nth;apply HS.Forall_set_nthHS;[exact (vw_h _ wf)|split;[change (0<=3<=64);lia|exact nr]].
      * rewrite KitFacts.set_nthN_set_nth;apply HS.Forall_set_nthHS;[exact (di_h0 _ di)|cbn;discriminate].
      * rewrite KitFacts.set_nthN_set_nth;apply HS.Forall_set_nthHS;[exact (di_bytes _ di)|intros bs [v|v];discriminate].
  - split;[|exact now]. intros i z0 ds0 hit;destruct (N.eq_dec i slot) as [->|other].
    + pose proof (DeflateParamsModelA.block d m (pws c) LA LBL HA slot pv hn z ds lib small at_slot ptr oc lvl stg ds' zr blk ocb model) as after.
      rewrite (proj2 now) in hit. inversion hit;subst;exact after.
    + unfold next,Q.hsd04 in hit;cbn [sd_h d_h] in hit. rewrite HS.nthN_setHS_other in hit by exact other. exact (blk i z0 ds0 hit).
Qed.
End Update.
