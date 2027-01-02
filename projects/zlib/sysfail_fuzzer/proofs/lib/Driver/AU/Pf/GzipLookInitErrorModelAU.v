(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzErrorS GzReadM ZHooksS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookCleanupAU GzipGetcReadTraceAU GzipReadRetryFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations. Local Open Scope Z_scope.
Module H:=ZHooksS. Module K:=GzipReadRetryFactsAU.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation report:=LookCleanupAU.report.
Definition after g gh:=match gz_msg_freed g with
  | Some b=>H.gs_with gh (H.gs_tick gh) (H.gs_sys gh) (H.gs_errno gh) (ZF b::H.gs_log gh)
  | None=>gh end.
Lemma evaluated g gh : report g (H.hooksS G0) gh=Prog.MRet ((false,gz_set_errmsg (-4) GzNoMsg g),after g gh).
Proof. unfold after,report,GzErrorS.gz_error_h,GzErrorS.gz_msg_free_h;destruct (gz_msg_freed g);reflexivity. Qed.

Lemma returned {rc:runConstT} resv R d st ms Q g :
  let lift:=H.zliftS (amallocD resv) afreeD G0 (report g) in
  0<=d_alloc_n d -> d_alloc_n d<2^31 -> NoDup (map fst (d_blocks d)) ->
  impl R (lift d) st Q ms ->
  impl R (lift d) st (fun r sx Rx last=>Q r sx Rx last /\
    fst r=(false,gz_set_errmsg (-4) GzNoMsg g) /\ K.fresh d (snd r) /\
    DslZlibS.zt_sys (d_t (snd r))=DslZlibS.zt_sys (d_t d) /\
    DslZlibS.zt_errno (d_t (snd r))=DslZlibS.zt_errno (d_t d)) ms.
Proof.
  intros lift lo high unique native. set (gh:=after g (H.gs0 d)).
  set (value:=(false,gz_set_errmsg (-4) GzNoMsg g)).
  assert (run:report g (H.hooksS G0) (H.gs0 d)=Prog.MRet (value,gh)) by apply evaluated.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R lift d st ms (fun r sx Rx last=>Q r sx Rx last /\ K.fresh d (snd r))
       (fun val dx=>val=value /\ d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n dx=H.gs_tick gh /\
         DslZlibS.zt_sys (d_t dx)=H.gs_sys gh /\ DslZlibS.zt_errno (d_t dx)=H.gs_errno gh)).
    + exact (GzLiftSeqP.gzl_lift_leaves (amallocD resv) afreeD _ G0 (report g) d value gh run).
    + eapply (GzipGetcReadTraceAU.observe R lift d st ms Q (fun _ dx=>K.fresh d dx));[|exact native].
      eapply (GzLiftSeqP.gzl_fresh (amallocD resv) afreeD _ G0 (report g) d value gh
        (match gz_msg_freed g with Some b=>[b]|None=>[] end));[exact run| |exact lo| |exact unique].
      * unfold gh,after;destruct (gz_msg_freed g);cbn [H.gs0 H.gs_with H.gs_log rev app GzRunS.gz_events_ok In];intuition congruence.
      * unfold gh,after;destruct (gz_msg_freed g);cbn [H.gs0 H.gs_with H.gs_log rev app GzRunS.gz_ntick];lia.
  - intros [v dx] sx Rx last [[actual new] (eq & _ & _ & _ & sy & errno)].
    split;[exact actual|]. split;[exact eq|]. split;[exact new|].
    unfold gh,after in sy,errno;destruct (gz_msg_freed g);exact (conj sy errno).
Qed.
