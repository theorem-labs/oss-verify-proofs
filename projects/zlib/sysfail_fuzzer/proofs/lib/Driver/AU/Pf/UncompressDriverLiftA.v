(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog InflateState InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2TopModelUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDinitBrZcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
Import ListNotations.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Section Lift.
  Context {rc : runConstT}.
  Variable reservations : list (Z * Z).
  Variables (capacity : Z) (input : list Z).
  Definition computation (hk : ZIface.zhooks zghost) :=
    InflateHead.uncompress2_hm InflateState.ivar_16 hk capacity input (ZIface.zlength input).

  Lemma run (d : DS) s R Q ms :
    implMDA R (zliftD (amallocD reservations) afreeD req_zc G0 computation d) s Q ms ->
    implMDA R (ZHooksS.zliftZC (amallocD reservations) afreeD req_zc G0 computation d) s
      (fun r s' R' ms' => exists returned,
        snd r = ZHooksSFacts.zc_errno_fix (ZHooksSFacts.zlog req_zc G0 computation d) returned /\
        Q (fst r, returned) s' R' ms') ms.
  Proof.
    intro raw. destruct (ZcU2TopModelUS.u2_hm_frees capacity input (ZIface.zlength input)
      (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (result & ghost & ran & _).
    unfold computation. eapply GzDinitBrZcA.zliftZC_of_zliftD_anyA; [exact ran|].
    eapply IK.implMDA_mono; [exact raw|].
    intros [value returned] st fp state post. exists returned. split; [|exact post].
    unfold ZHooksSFacts.zc_errno_fix, ZHooksSFacts.zlog. rewrite ran. reflexivity.
  Qed.
End Lift.
