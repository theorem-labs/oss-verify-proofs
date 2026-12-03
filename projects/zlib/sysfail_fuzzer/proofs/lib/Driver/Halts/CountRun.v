(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad MSafeP PState ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslRunD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import
  ArmSpec SpinePure SpineFactsP MutateFacts ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD SysOkInstD Run27InstD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require PlainModel.
Import ListNotations.
Open Scope Z_scope.



Local Definition repeats_ok :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpineFactsP.run_repeatsD_G ZS KD KI KG SD SI SG SF libinvS AssembleP.asm_am_P
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.MutateFacts.mutate_specP ZS KD KI KG libinvS AssembleP.asm_am_P)
    (PlainModel.keeps_syscalls SCP) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSW27_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.PS_OF_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_def_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_inf_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_gz_at
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE_at SCP) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE27_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Run27InstD.KRUN27_at.

Lemma run_count_nonnegative X bitmap config payload :
  inputs_ok config payload -> 0 <= bitmap < 2^32 ->
  mspecP (GI X) (RUNP bitmap config payload)
    (fun r s mo => (exists J, GI (J ++ X) s mo) /\ 0 <= snd r).
Proof.
  intros IO Hbm.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ProgD.runDP,
    runD_zlibSP, runD_zlibS, runD_zlibS_e, target_runD.
  set (c0 := nth 0 config 0).
  set (repeats := 1 + c0 mod 4).
  set (step_max := Z.shiftl _ _).
  set (d0 := init_dstate _ _ _ _).
  assert (G0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.ginv libinvS 0 d0).
  { subst d0. unfold init_dstate. constructor; cbn; [| reflexivity| lia| lia| unfold NB_MAX; lia].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.li_init _ _ _ _ _ AssembleP.asm_am_P); cbn; [| reflexivity].
    rewrite repeatN_repeat. apply Forall_forall. intros e He. apply repeat_spec in He.
    subst e. reflexivity. }
  eapply mspecP_bind.
  - eapply mspecP_pre.
    + pose proof (Z.mod_pos_bound c0 4 ltac:(lia)).
      exact (repeats_ok (Z.to_nat repeats) 0 X d0 0 config payload repeats (Z.testbit c0 2)
        step_max 0 false IO ltac:(unfold repeats; lia) (step_max_of_scale c0)
        G0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.spine_sysok_init 0) eq_refl
        ltac:(unfold repeats, NB_MAX, TD_TICKS_S; rewrite Z2Nat.id; lia) d0).
    + intros s mo HG. split; [reflexivity| exact HG].
  - intros [st d]. apply mspecP_ret. intros s mo [[[nb [G _]] _] HG].
    split; [eexists; exact HG|]. exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.gi_alloc_n _ _ _ G)).
Qed.
