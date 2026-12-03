(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzipInflateEffect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateHead InflateInvCall InflateCarDef InflateUiInflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfLeafA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressLiftTickA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDinitBrZcA.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Leaf := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.

Definition denied (entry returned : DS) :=
  if d_alloc_n returned =? d_alloc_n entry then false
  else DslState.aef_bit (d_sched32 entry) (DslState.sched_ext (d_cfg entry)) (d_alloc_n entry).

Definition set_errno (entry returned : DS) :=
  if denied entry returned then sd_t returned (DslZlibS.zt_set_errno (d_t returned) DslZlibS.ENOMEM)
  else returned.



Theorem run {rc : runConstT} reservations iv ist zc flush header (entry : DS) s R Q ms :
  InflateInvCall.zcall_ok zc -> ZIface.zlength (ZIface.zc_input zc) + 4 < 2^32 ->
  InflateCarDef.CAR ist -> InflateInvCall.UI ist ->
  implMDA R (zliftD (amallocD reservations) afreeD req_zc G0
    (fun hk => InflateHead.inflate_hm iv hk ist zc flush header) entry) s Q ms ->
  implMDA R (ZHooksS.zliftZC (amallocD reservations) afreeD req_zc G0
    (fun hk => InflateHead.inflate_hm iv hk ist zc flush header) entry) s
    (fun r s' R' ms' => exists returned,
       snd r = set_errno entry returned /\ Q (fst r, returned) s' R' ms' /\
       InflateInvCall.UI (fst (fst (fst r))) /\ 0 <= ZIface.zr_consumed (snd (fst (fst r)))) ms.
Proof.
  intros call length carrier invariant raw.
  destruct (GzipInflateEffect.schedule entry iv G0 ist zc flush header) as (a & g & ran & log).
  eapply GzDinitBrZcA.zliftZC_of_zliftD_anyA; [exact ran|].
  eapply UncompressLiftTickA.tick_post; [exact ran|].
  eapply IK.implMDA_mono; [apply Leaf.implMDA_leaves; exact raw|].
  intros [value returned] st fp state [post leaf] tick. cbn [fst snd] in tick |- *.
  exists returned. split.
  - unfold set_errno, denied. now rewrite tick, log.
  - split; [exact post|].
    destruct (Leaf.zliftD_leafA _ _ _ _ _ _ _ _ _ leaf) as (ghost & E).
    exact (InflateUiInflate.ui_inflate iv _ ist zc flush header _ value ghost call length E carrier invariant).
Qed.
