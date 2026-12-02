(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZHooksS ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Inflate InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require GzIinit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDinitBrZcA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition model (G:Type) (hk:ZIface.zhooks G) :=
  Inflate.inflateInit2_m InflateState.ivar_16 hk (ZIface.mkZCall [] 0 ZIface.zstrm0) 31.
Definition denied (d:DS):=DslState.aef_bit (d_sched32 d) (DslState.sched_ext (d_cfg d)) (d_alloc_n d).
Definition returned (entry d:DS):=if denied entry then sd_t d (DslZlibS.zt_set_errno (d_t d) DslZlibS.ENOMEM) else d.

Local Lemma equal_denials {X} (x y:X) a b :
  Prog.MRet (x,a) = Prog.MRet (y,b) -> ZHooksS.has_deny (zg_log b) = ZHooksS.has_deny (zg_log a).
Proof. now injection 1 as _ <-. Qed.

Local Lemma alloc_run d :
  exists r g, ZIface.zalloc (hooksD req_zc G0) 1 InflateState.SIZEOF_inflate_state
     (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (r,g) /\
     ZHooksS.has_deny (zg_log g) = denied d.
Proof.
  unfold denied. cbn [ZIface.zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log].
  destruct (DslState.aef_bit (d_sched32 d) (DslState.sched_ext (d_cfg d)) (d_alloc_n d));
    do 2 eexists;split;reflexivity.
Qed.

Local Lemma bind_return {G X Y} (a:ZIface.SM G X) (k:X->ZIface.SM G Y) g x g' :
  a g=Prog.MRet (x,g') -> ZIface.sbind a k g=k x g'.
Proof. intros run;unfold ZIface.sbind;now rewrite run. Qed.

Lemma log d result ghost : model zghost (hooksD req_zc G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])=Prog.MRet (result,ghost) ->
   ZHooksS.has_deny (zg_log ghost)=denied d.
Proof.
  intro ran. destruct (alloc_run d) as (r & [t sc cf l] & allocated & denied_log).
  unfold model in ran. rewrite A_i2ModelA.i2_splitA, (bind_return _ _ _ _ _ allocated) in ran.
  pose proof (A_i2ModelA.i2k_runA req_zc G0 31 r t sc cf l) as returned.
  pose proof (equal_denials _ _ _ _ (eq_trans (eq_sym returned) ran)) as same.
  assert (empty:A_i2ModelA.i2k_log 31 r=[]) by (destruct r as [[b seed]|];reflexivity).
  cbn [zg_log] in same. now rewrite empty in same;rewrite same.
Qed.

Theorem run {rc:runConstT} resv R (d:DS) st Q ms : SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
  ImplA.implMDA R (zliftD (ModelA.amallocD resv) ModelA.afreeD req_zc G0 (model zghost) d) st Q ms ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD G0 (fun hk=>model ZHooksS.zgS (ZHooksS.gh_z hk)) d) st
    (fun r st' R' ms'=>exists raw,snd r=returned d raw /\ Q (fst r,raw) st' R' ms') ms.
Proof.
  intros wf engine. destruct (GzLookAllocU.tot_init2 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 (ZHooksS.gs0 d) wf) as (value & gs & ran & _).
  destruct (ZHookAgreeS.zhook_agree AsanCtrl.aptr _ model (GzIinit2U.iinit2_uniform _ _) G0 d value gs ran) as (ghost & sched & logs & tick & sys & errno).
  eapply (ZliftSKitA.zliftS_of_zcA (ModelA.amallocD resv) ModelA.afreeD R _ G0 model d value ghost gs st _ _ sched ran logs tick sys errno).
  eapply GzDinitBrZcA.zliftZC_of_zliftD_anyA;[exact sched|].
  eapply ImplAKit.implMDA_mono;[exact engine|];intros [v raw] st' R' ms' post.
  exists raw;split;[cbn [fst snd];unfold returned;now rewrite (log _ _ _ sched)|exact post].
Qed.
