(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzErrorRun GzErrorS GzRunS GzRunFacts ZHooksS GzReadRun GzReadRunPf GzReadM StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipGetcReadTraceAU GzipReadRetryFactsAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module K:=GzipReadRetryFactsAU.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Lemma msgok m table p g :rep m table p g -> GzReadRun.gz_msgok g.
Proof.
  intros (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & msg & _) & _) err.
  unfold GzLeafStateAU.msg_okA in msg;destruct (gz_msg g);[reflexivity|tauto].
Qed.
Section Run.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma returned D L R m st d lb lib fk ra sp tp fc lo B p g ms Q :
  let er:=DslZlibS.zt_errno (DState.d_t d) in let text:=Some (StrError.strerror_m er) in
  F.pre resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk ra sp tp fc lo B ->
  rep m (bmapA (DState.d_blocks d) lib) p g -> GzReadM.gz_rhinv g ->
  impl R (GzOpenSAU.gz_error_zA resv g (-1) text d) st Q ms ->
  impl R (GzOpenSAU.gz_error_zA resv g (-1) text d) st
    (fun out sx Rx mx=>Q out sx Rx mx /\ K.fresh d (snd out) /\ exists b,fst out=gz_error_m g (-1) text b) ms.
Proof.
  intros er text [(_ & _ & unique & _ & _ & sys & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _)] rep0 read call.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (initial & _).
  set (act:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk g (-1) text).
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g (-1) text (gz_blks g) (msgok _ _ _ _ rep0) (Permutation_refl _)
      ltac:(intros txt eq b;eapply GzReadRunPf.req_ok_msg;[exact (GzReadM.gz_rhinv_path _ read)|injection eq as <-;apply GzReadRunPf.strerror_short])
      (ZHooksS.gs0 d) (SysCellsP.sys_cells_wf _ _ _ _ initial))
    as (val & gh & es & eval & log & _ & _ & events & ticks & bound & ok & _ & _ & _ & shape).
  rewrite app_nil_r in log;fold act in eval.
  set (lift:=ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 act).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - apply (GzipGetcReadTraceAU.observe R lift d st ms (fun r sx Rx mx=>Q r sx Rx mx /\ K.fresh d (snd r))
       (fun x dx=>x=val /\ DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
       DState.d_alloc_n dx=ZHooksS.gs_tick gh /\ DslZlibS.zt_sys (DState.d_t dx)=ZHooksS.gs_sys gh /\
       DslZlibS.zt_errno (DState.d_t dx)=ZHooksS.gs_errno gh)).
    + exact (GzLiftSeqP.gzl_lift_leaves (amallocD resv) afreeD _ ZHooksD.G0 act d val gh eval).
    + eapply (GzipGetcReadTraceAU.observe R lift d st ms Q (fun _ dx=>K.fresh d dx));[|exact call].
      eapply (GzLiftSeqP.gzl_fresh (amallocD resv) afreeD _ ZHooksD.G0 act d val gh (gz_blks g));try eassumption.
      * now rewrite log,rev_involutive.
      * rewrite log,rev_involutive;unfold GzOpenS.GZERROR_TICKS in budget;lia.
  - intros [x dx] sx Rx mx [(native & fresh) (same & _)]. cbn [fst] in same. subst x. exact (conj native (conj fresh shape)).
Qed.
End Run.
