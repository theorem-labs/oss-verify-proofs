(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadF2Keep GzRdErrno StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP gzgets_siteP_kit gzgets_siteP_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU GzipGetcReadTraceAU.
Local Open Scope Z_scope.
Module W:=GzReadSAUW2.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Lemma file {rc:runConstT} resv R m d lib p g fuel st ms Q :
  let fetch:=gzgets_siteP_kit.fetch_m fuel g in let lift:=ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 fetch in
  hand m d lib p g -> gz_mode g=GZ_READ -> gz_have g=0 -> W.rd_f2sA g d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift d) st (fun v sx Rx last=>W.rd_f2sA (snd (fst v)) (snd v) -> Q v sx Rx last) ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift d) st Q ms.
Proof.
  intros fetch lift held mode empty initial call.
  destruct ((proj1 (proj2 (proj1 held))) mode) as (rh & wq & ui & wb & cp).
  destruct (gzgets_siteP_model.gm_fetch_runPdR g fuel (conj (conj rh empty) (GzipGetcInvokeAU.msgok m d lib p g held))
    (conj wb (conj wq ui)) (ZHooksS.gs0 d) (proj1 (proj2 initial)))
    as (v & gh & es & ran & log & sch & cfg & events & tick & cost & req & peak & wf & rest).
  pose proof (GzReadF2Keep.fetch_f2 ZHooksD.G0 fuel fuel g (ZHooksS.gs0 d) v gh (proj1 initial) ran) as descriptor.
  pose proof (GzRdErrno.gz_fetch_errno ZHooksD.G0 fuel fuel g (ZHooksS.gs0 d) v gh (proj2 (proj2 initial)) ran) as signed.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - apply (GzipGetcReadTraceAU.observe R lift d st ms (fun v sx Rx last=>W.rd_f2sA (snd (fst v)) (snd v) -> Q v sx Rx last) (fun a dx=>a=v /\
       DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\ DState.d_alloc_n dx=ZHooksS.gs_tick gh /\
       DslZlibS.zt_sys (DState.d_t dx)=ZHooksS.gs_sys gh /\ DslZlibS.zt_errno (DState.d_t dx)=ZHooksS.gs_errno gh)).
    + exact (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 fetch d v gh ran).
    + exact call.
  - intros [x dx] sx Rx last [native [same [_ [_ [_ [system errno]]]]]];cbn [fst snd] in *;subst x.
    apply native. unfold W.rd_f2sA,W.rd_f2A;rewrite system,errno. exact (conj descriptor (conj wf signed)).
Qed.
