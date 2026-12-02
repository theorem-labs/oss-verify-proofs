(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.    
Import ListNotations.
Open Scope Z_scope.

Section ZcErrnoPost.
  Context {ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

  Definition zc_post_errno_stmt : Prop :=
    forall (L : list zev) (d d' : DS) (B : list (N * (ptr * Z))) (n : Z) (errv : word),
      errv = Z_to_bv 64 (zt_errno (d_t d)) ->
      d' = sd_alloc_n (sd_blocks d B) n ->
      let d'' := ZHooksSFacts.zc_errno_fix L d' in
       
      d'' = sd_t d' (zt_set_errno (d_t d') (zt_errno (d_t d'')))
      /\ d'' = sd_alloc_n (sd_blocks (sd_t d (zt_set_errno (d_t d) (zt_errno (d_t d'')))) B) (d_alloc_n d'')
      /\ (zt_errno (d_t d'') = zt_errno (d_t d) \/ zt_errno (d_t d'') = DslZlibS.ENOMEM)
      /\ (if has_deny L then Z_to_bv 64 DslZlibS.ENOMEM else errv) = Z_to_bv 64 (zt_errno (d_t d''))
      /\ d_alloc_n d'' = d_alloc_n d' /\ d_blocks d'' = d_blocks d' /\ d_sched32 d'' = d_sched32 d' /\ d_cfg d'' = d_cfg d'.

  Lemma zc_post_errno : zc_post_errno_stmt.
  Proof.
    intros L d d' B n errv HE Hd'. subst d' errv. cbv zeta. unfold ZHooksSFacts.zc_errno_fix.
    destruct (has_deny L).
    - split; [reflexivity|].
      split; [destruct d; reflexivity|]. split; [right; reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    - split; [destruct d; cbn; rewrite ZHooksSFacts.zt_set_errno_same; reflexivity|].
      split; [destruct d; cbn; rewrite ZHooksSFacts.zt_set_errno_same; reflexivity|].
      split; [left; reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End ZcErrnoPost.
