(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.

Lemma returned d0 d ticked log before after :
  0 <= before -> before+C.ZC_TICKS_A <= after -> after <= ARM_TICKS_MAX ->
  Arm.room02 d0 before d ->
  ticked = sd_alloc_n d (d_alloc_n ticked) ->
  d_alloc_n d <= d_alloc_n ticked <= d_alloc_n d + C.ZC_TICKS_A ->
  Arm.room02 d0 after (ZHooksSFacts.zc_errno_fix log ticked).
Proof.
  intros start enough reserved (room & gzip & frame & inv) shape ticks.
  set (count := d_alloc_n ticked) in *. change (ticked = sd_alloc_n d count) in shape.
  rewrite shape. clearbody count. clear shape ticked. unfold C.ZC_TICKS_A in ticks,enough.
  pose proof (di_wf _ inv) as wf. pose proof (vw_cur _ wf) as cur.
  assert (bounded : count < 2^31).
  { destruct room as [[_ [bound _]] _]. pose proof (mf_alloc_nA _ _ _ frame).
    unfold ARM_TICKS_MAX in *. lia. }
  unfold Arm.room02. split; [exact room|]. split; [exact gzip|].
  split.
  - replace after with (before+(after-before)) by lia. eapply mf_transA; [exact frame| |lia|lia].
    unfold ZHooksSFacts.zc_errno_fix. destruct (ZHooksS.has_deny log);
      constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
  - destruct inv as [wf0 live arena h0 bytes ids]. destruct wf0.
    unfold ZHooksSFacts.zc_errno_fix. destruct (ZHooksS.has_deny log);
      (constructor; [constructor| | | | |]; cbn; try assumption; try lia;
       apply ids_ok_mono with (n:=d_alloc_n d); [exact ids|lia]).
Qed.
