(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS ZHookAgreeS GzRunFacts SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require GzIinit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitLiftAU.
Import ListNotations. Local Open Scope Z_scope.
Module L:=GzipLookInitLiftAU. Module EK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition answer (d:DS):=if L.denied d then None else Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d)).
Section Observe.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD G0).

Lemma malloc R d st ms n Q :
  let f:=fun hk=>ZHooksS.gh_malloc hk n in
  impl R (lift f d) st Q ms -> impl R (lift f d) st (fun r sx Rx last=>Q r sx Rx last /\ fst r=answer d) ms.
Proof.
  intros f native. destruct (GzLookAllocU.malloc_ret n (ZHooksS.gs0 d)) as (value & gs & oracle).
  assert (chosen:value=answer d).
  { rewrite GzRunFacts.hooksS_malloc_eq in oracle. unfold ZHooksS.tramp_alloc in oracle;cbv zeta in oracle.
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg] in oracle.
    unfold answer,L.denied. destruct (DslState.aef_bit _ _ _);injection oracle as <- _;reflexivity. }
  pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (ModelA.amallocD resv) ModelA.afreeD R _ G0 f d value gs st Q ms oracle native) as observed.
  eapply EK.implMDA_mono;[exact observed|]. intros r sx Rx last (kept & same & _);split;congruence.
Qed.

Definition init hk:=L.model ZHooksS.zgS (ZHooksS.gh_z hk).
Lemma inflater R d st ms Q :
  SysState.sys_wf (DslZlibS.zt_sys (d_t d)) -> impl R (lift init d) st Q ms ->
  impl R (lift init d) st (fun r sx Rx last=>Q r sx Rx last /\ fst r=A_i2ModelA.i2k_res 31 (answer d)) ms.
Proof.
  intros wf native. destruct (GzLookAllocU.tot_init2 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 (ZHooksS.gs0 d) wf) as (value & gs & ran & _).
  destruct (ZHookAgreeS.zhook_agree AsanCtrl.aptr _ L.model (GzIinit2U.iinit2_uniform _ _) G0 d value gs ran) as (inner & run & _).
  destruct (L.alloc_run d) as (b & [t sc cfg log] & alloc & _).
  assert (chosen:b=answer d).
  { cbn [ZIface.zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log] in alloc;unfold answer,L.denied.
    destruct (DslState.aef_bit _ _ _);injection alloc as <- _;reflexivity. }
  unfold L.model in run. rewrite A_i2ModelA.i2_splitA,(L.bind_return _ _ _ _ _ alloc),A_i2ModelA.i2k_runA in run.
  injection run as <- _. subst b.
  pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (ModelA.amallocD resv) ModelA.afreeD R _ G0 init d _ gs st Q ms ran native) as observed.
  eapply EK.implMDA_mono;[exact observed|]. intros r sx Rx last (kept & same & _);now split.
Qed.
End Observe.
