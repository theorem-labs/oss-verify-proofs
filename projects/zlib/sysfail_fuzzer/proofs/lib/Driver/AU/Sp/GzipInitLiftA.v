(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Deflate Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzDinitSimS ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDinitBrZcA.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Definition init level strategy (hk : ZIface.zhooks zghost) := Deflate.deflateInit2_m hk (ZIface.mkZCall [] 0 ZIface.zstrm0)
  level ZIface.Z_DEFLATED 31 8 strategy.
Definition log level strategy (d : dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) := ZHooksSFacts.zlog req_zc G0 (init level strategy) d.

Lemma lift {rc : runConstT} resv level strategy d st RNG Q ms :
  ImplA.implMDA RNG (zliftD (amallocD resv) afreeD req_zc G0 (init level strategy) d) st
    (fun r => Q (fst r, ZHooksSFacts.zc_errno_fix (log level strategy d) (snd r))) ms ->
  ImplA.implMDA RNG (ZHooksS.zliftS (amallocD resv) afreeD G0
    (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) (ZIface.mkZCall [] 0 ZIface.zstrm0)
      level 8 31 8 strategy) d) st Q ms.
Proof.
  intros native. apply GzDinitBrZcA.dinit_modelA.
  assert (related : GzDinitSimS.dsim_rel (DslZlibS.zt_sys (d_t d)) (DslZlibS.zt_errno (d_t d)) (ZHooksS.gs0 d)
       (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
  { unfold ZHooksS.gs0; cbn; repeat split. }
  destruct (GzDinitSimS.dsim_dinit14 G0 _ _ (ZIface.mkZCall [] 0 ZIface.zstrm0) level 8 31 8 strategy _ _ related)
    as (r & gs & ghost & _ & ran & _).
  rewrite ZLogCompress.deflateInit2_14_G0 in ran.
  eapply GzDinitBrZcA.zliftZC_of_zliftD_anyA; [exact ran|].
  unfold log, ZHooksSFacts.zlog, ZHooksSFacts.zc_errno_fix, init in native. rewrite ran in native. exact native.
Qed.
