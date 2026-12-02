(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushGuardA InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
Import ListNotations.
Local Open Scope Z_scope.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.

Local Lemma operands_dinv (d : DS) :
  dinv d -> let '(_,_,dc) := InflatePushModel.operands d in dinv dc.
Proof.
  intros valid. unfold InflatePushModel.operands,DeflateNewModel.choice.
  assert (draw : forall di : DS, dinv di -> dinv (snd (DeflateNewModel.draw di)))
    by exact A_hinsPfA.dinv_u8DA.
  pose proof (draw d valid) as first. destruct (DeflateNewModel.draw d) as (lo & d1).
  pose proof (draw d1 first) as second. destruct (DeflateNewModel.draw d1) as (hi & d2).
  pose proof (draw d2 second) as third. destruct (DeflateNewModel.draw d2) as (fl & dc). exact third.
Qed.

Section Stage.
Context {rc : runConstT}.
Theorem from_stage F FB dx cx mx hw pv slot hn z ist input s8 fr fc sx Rx
    bytes dy sy Ry msy cap fl dc :
  C.src23 dx cx slot hn z ist pv hw ->
  (exists la lbl err,
    Site.stageA_post LR HP AI (arm_ctxA F FB) dx cx mx (ac_s1 F) input 8192 la lbl err
      (wz Guard.stage_return) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz Guard.input_base)
      s8 (wz Guard.output_base) (wz SHB) (wz (V_A F)) fr fc sx Rx (bytes,dy) sy Ry msy) ->
  InflatePushModel.operands dy = ((cap,fl),dc) ->
  let F' := arm_ctxA F FB in let m := ms_mem msy in
  Forall (fun b => 0 <= b < 256) bytes /\ zlength bytes <= 8192 /\
  bytes_at psegsAUS m input (Stdio.to_bytes bytes) /\ dinv dy /\ dinv dc /\
  exists la lbl err cy ha,
    A_minvA.MemInvAo LR HP AI F' Ry dy sy m cy la lbl err /\ pws cy = pws cx /\
    C.src23 dy cy slot hn z ist pv hw /\ C.src23 dc cy slot hn z ist pv hw /\
    AMalloc_iface.AHEAP AI (ac_L F') Ry (psa_m sy) (A_minvA.LBa F' la lbl) m /\
    LibRepFullA.librepFullAH ha m dy (pws cy) la lbl /\
    LibRepFullA.librepFullAH ha m dc (pws cy) la lbl /\ scratch_okA m dc la.
Proof.
  intros source (la & lbl & err & post) read F' m.
  destruct post as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31
    & returned & cy & regs & _ & _ & opened & handles & _ & state & _ & valid & size & values & data & _).
  assert (memory : m = returned) by (unfold m; now rewrite regs).
  rewrite memory. pose proof opened as (_ & _ & _ & _ & scratch & heap & represented & _).
  assert (plain : LibRepFullA.librepFullA returned dy (pws cy) la lbl)
    by first [exact represented|exact (proj1 represented)].
  destruct plain as (ha & library).
  pose proof (InflatePushModel.operands_cursor dy) as cursor.
  pose proof (operands_dinv dy valid) as advanced. rewrite read in cursor, advanced.
  assert (old : d_h dy = d_h dx) by exact (f_equal (@d_h _ _ _) state).
  assert (same : d_h dc = d_h dy) by exact (f_equal (@d_h _ _ _) cursor).
  assert (words : pws cy = pws cx) by (unfold pws; now rewrite handles).
  assert (staged : C.src23 dy cy slot hn z ist pv hw)
    by (unfold C.src23; rewrite old,words; exact source).
  assert (selected : C.src23 dc cy slot hn z ist pv hw)
    by (unfold C.src23; rewrite same; exact staged).
  split; [exact values|]. split; [exact size|]. split; [exact data|].
  split; [exact valid|]. split; [exact advanced|].
  exists la,lbl,err,cy,ha. split; [exact opened|]. split; [exact words|].
  split; [exact staged|]. split; [exact selected|]. split; [exact heap|].
  split; [exact library|]. rewrite cursor. exact (conj library scratch).
Qed.
End Stage.
