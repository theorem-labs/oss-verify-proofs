(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS GzReadM GzErrorS GzReadFuel GzReadRun
  GzReadRunPf GzReadLfrS GzRunFacts StrError SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCloseKitAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Definition allocate g (hk:ZHooksS.gzhooks ZHooksS.zgS):=GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g.
Definition next (r:bool*gzst) (hk:ZHooksS.gzhooks ZHooksS.zgS):=let '(ok,h):=r in if ok then GzReadFuel.rd_look StrError.strerror_m hk h else ZIface.sret (-1,h).

Section Composition.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD G0).
Theorem run R d st ms Q g :
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
  impl R (lift (allocate g) d) st (fun r st1 R1 ms1=>impl R1 (lift (next (fst r)) (snd r)) st1 Q ms1) ms ->
  impl R (lift (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) d) st Q ms.
Proof.
  intros read msg wf machine.
  destruct (GzReadRunPf.gz_look_alloc_runL G0 g (GzReadRunPf.ilt_of_rhinvE g (conj read msg)) (ZHooksS.gs0 d) wf)
    as ([ok h] & [t sc cfg sys err log] & es & first & _ & s & c & _ & _ & _ & _ & _ & wf1 & _ & ilt & _ & _ & _ & _ & _ & _ & size).
  change (sc=d_sched32 d) in s;change (cfg=d_cfg d) in c;subst sc cfg.
  set (full:=fun hk=>ZIface.sbind (allocate g hk) (fun r=>next r hk)).
  eapply (GzCloseKitAU.gzk_run_eqAU resv R _ full).
  { unfold full,allocate,GzReadFuel.rd_look,GzReadM.gz_look_m at 1.
    unfold ZIface.sbind;rewrite first;cbn [Prog.mbind fst snd next].
    destruct ok;[|reflexivity]. specialize (size eq_refl). change (0<gz_size h) in size.
    unfold GzReadFuel.rd_look,GzReadM.gz_look_m,GzReadM.gz_look_alloc.
    rewrite (proj2 (Z.eqb_neq (gz_size h) 0) ltac:(lia));reflexivity. }
  unfold full.
  destruct ok.
  - destruct (GzReadRunPf.gz_look_runL2 G0 h ilt (ZHooksS.mkGS t (d_sched32 d) (d_cfg d) sys err []) wf1)
       as (v & [t2 sc cfg sys2 err2 log2] & refs & last & _ & s & c & _).
    change (sc=d_sched32 d) in s;change (cfg=d_cfg d) in c;subst sc cfg.
    eapply (GzCloseKitAU.gzk_seqAU resv R (allocate g) next d (true,h) t sys err log v t2 sys2 err2 log2);[exact first| |exact machine].
    intros l. exact (GzReadLfrS.rd_look_lfr StrError.strerror_m G0 h _ _ _ last l).
  - eapply (GzCloseKitAU.gzk_seqAU resv R (allocate g) next d (false,h) t sys err log (-1,h) t sys err []);[exact first|intro;reflexivity|exact machine].
Qed.
End Composition.
