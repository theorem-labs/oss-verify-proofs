(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReportOutputA InflatePushCountersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RihLinesS ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import ListNotations. Local Open Scope Z_scope.
Definition after_line (d:DS) (line:list Z) := A_nsiteS.vnote_dA true line d.

Lemma file_tick (d:DS) blocks n slot hn z st id hd :
  d_pc d<=d_fe d -> d_alloc_n d<=n<=d_alloc_n d+1 ->
  mfSA 1 d (InflatePushResult.file (sd_alloc_n (sd_blocks d blocks) n) slot hn z st id hd).
Proof.
  intros pc alloc. unfold InflatePushResult.file,InflatePushResult.synchronize;destruct (id=?0);
    constructor;try reflexivity;try (exists [];reflexivity);cbn;lia.
Qed.

Lemma fold_notes lines d0 d k :
  arm_roomA d0 -> mfSA k d0 d -> dinv d -> 0<=k -> k+zlength lines<=64 -> Forall (fun l=>zlength l<=239) lines ->
  mfSA (k+zlength lines) d0 (fold_left after_line lines d) /\ dinv (fold_left after_line lines d).
Proof.
  intros room. revert d k. induction lines as [|line lines ih];intros d k before valid low high typed.
  - cbn [fold_left]. change (mfSA (k+0) d0 d /\ dinv d). now rewrite Z.add_0_r.
  - inversion typed as [|? ? size rest];subst. pose proof (mf_out_bytesA _ _ _ before) as range.
    pose proof room as ((_ & _ & out) & _). unfold ARM_OUT_MAX,ARM_NOTES_MAX in out.
    assert (len:zlength (line::lines)=1+zlength lines) by (unfold zlength;cbn [List.length];rewrite Nat2Z.inj_succ;lia).
    assert (nonneg:0<=zlength line) by (unfold zlength;lia).
    assert (pc:d_pc d<=d_fe d) by exact (proj1 (proj2 (vw_cur _ (di_wf _ valid)))).
    assert (step:mfSA (k+1) d0 (after_line d line)).
    { eapply mf_transA;[exact before|apply ArmNoteRetSA.mf_vnoteA;assumption|lia|lia]. }
    assert (next:dinv (after_line d line)).
    { apply ArmNoteRetSA.dinv_vnoteA;[lia|rewrite len in high;unfold zlength in high;lia|exact valid]. }
    rewrite len. replace (k+(1+zlength lines)) with (k+1+zlength lines) by lia.
    apply ih;[exact step|exact next|lia|lia|exact rest].
Qed.

Definition status_line hn (input:list Z) (cap fl:N) zr :=
  S_A20_proof.push_line20 (DslZlib.WB_OF hn) (ZArmsGen.inf_flushes fl) (zlength input) (Z.of_N cap)
    (zr_rc zr) (zlength input-zr_consumed zr).
Definition output_line zr:=firstn 239 (DslState.report_line InflatePushReportOutputA.what (zr_rc zr) (zr_output zr)).
Definition before_header hn input cap fl zr :=
  [status_line hn input cap fl zr;output_line zr;InflatePushCountersA.line (zr_strm zr);note_msg_siteSA.nm_lineSA (zr_strm zr)].

Lemma four_bounded hn (input:list Z) cap fl zr : Forall (fun l=>zlength l<=239) (before_header hn input cap fl zr).
Proof.
  constructor;[apply S_A20_proof.push_line20_len|]. constructor;[unfold output_line;exact (proj1 (Nat2Z.inj_le _ _) (firstn_le_length 239 _))|].
  constructor;[apply InflatePushCountersA.Lines.tin_line_len|]. constructor;[|constructor].
  unfold note_msg_siteSA.nm_lineSA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.nm_linePSU.
  destruct (zs_msg (zr_strm zr)=?MSG_NULL);[change (11<=239);lia|exact (proj1 (Nat2Z.inj_le _ _) (firstn_le_length 239 _))].
Qed.

Theorem after_header d0 d dr blocks slot hn (input:list Z) cap fl zr st id hd dn dout dc dm dh :
  let filed:=InflatePushResult.file dr slot hn (zr_strm zr) st id hd in
  let header:=RihLinesS.rih_lines (d_t dm) in
  arm_roomA d0 -> mfSA 21 d0 d ->
  dr=sd_alloc_n (sd_blocks d blocks) (d_alloc_n dr) -> d_alloc_n d<=d_alloc_n dr<=d_alloc_n d+1 -> dinv filed ->
  dn=after_line filed (status_line hn input cap fl zr) ->
  dout=after_line dn (output_line zr) -> dc=after_line dout (InflatePushCountersA.line (zr_strm zr)) ->
  dm=after_line dc (note_msg_siteSA.nm_lineSA (zr_strm zr)) -> dh=fold_left after_line header dm ->
  Forall (fun l=>zlength l<=239) header -> zlength header<=4 ->
  mfSA 30 d0 dh /\ dinv dh /\ 0<zlength (d_prog dh) /\ d_alloc_n dh+15<2^31.
Proof.
  intros filed header room initial allocation ticks valid status output counters message final bounded count.
  assert (native:mfSA 1 d filed).
  { unfold filed;rewrite allocation. apply file_tick;[rewrite (mf_feA _ _ _ initial);exact (proj2 (mf_pcA _ _ _ initial))|exact ticks]. }
  pose proof (mf_transA 21 1 d0 d filed initial native ltac:(lia) ltac:(lia)) as entered.
  assert (four:dm=fold_left after_line (before_header hn input cap fl zr) filed) by
    (cbn [before_header fold_left];now rewrite message,counters,output,status).
  assert (all:dh=fold_left after_line (before_header hn input cap fl zr ++header) filed) by
    (rewrite fold_left_app,<-four;exact final).
  set (lines:=before_header hn input cap fl zr ++header) in all|-*.
  assert (types:Forall (fun l=>zlength l<=239) lines) by (apply Forall_app;split;[apply four_bounded|exact bounded]).
  assert (limit:zlength lines<=8).
  { unfold lines,zlength;rewrite length_app,Nat2Z.inj_add. change (4+zlength header<=8);lia. }
  pose proof (fold_notes lines d0 filed 22 room entered valid ltac:(lia) ltac:(lia) types) as (observed & good).
  rewrite <-all in observed,good.
  assert (done:mfSA 30 d0 dh) by (eapply mf_monoA;[exact observed|lia]).
  split;[exact done|]. split;[exact good|].
  destruct room as ((pc & alloc & out) & prog). split;[now rewrite (mf_progA _ _ _ done)|].
  pose proof (mf_alloc_nA _ _ _ done);unfold ARM_TICKS_MAX in alloc;lia.
Qed.
