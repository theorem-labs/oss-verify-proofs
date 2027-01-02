(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzUngetcRunS ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Local Open Scope Z_scope.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation program := gzgets_siteP_prefix.skl.
Theorem bind {rc:runConstT} resv R fuel turns ch h d st Q P ms :
  SysState.sys_wf (zt_sys (d_t d)) -> GzReadSkipW.INVW h -> gz_skip h<>0 ->
  impl R (lift resv (program fuel turns h) d) st Q ms ->
  (forall value dy sy Ry my,Q (value,dy) sy Ry my -> impl Ry (lift resv (GzUngetcRunS.ug_tail ch value) dy) sy P my) ->
  impl R (lift resv (GzUngetcRunS.ug_after_ac turns fuel ch h) d) st P ms.
Proof.
  intros wf inv pending child finish. unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp;rewrite (proj2 (Z.eqb_neq _ _) pending).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (program fuel turns h)
    (GzUngetcRunS.ug_tail ch) d 6 6 1 1 (gz_blks h) (fun r kept=>GzReadSkipW.INVW (snd r) /\ Permutation (gz_blks (snd r)) kept)
    (fun r=>gz_blks (snd r)) (fun _ _ _=>True) st Q _ _).
  - exact wf.
  - pose proof (GzUngetcRunS.ug_skp_runL turns fuel h inv) as skip.
    unfold GzUngetcRunS.ug_skp in skip;rewrite (proj2 (Z.eqb_neq _ _) pending) in skip;exact skip.
  - intros v kept [rhi _]. exact (GzUngetcRunS.ug_tail_runL ch v rhi).
  - apply GzUngetcRunS.ug_tail_lfr.
  - exact child.
  - exact finish.
Qed.
