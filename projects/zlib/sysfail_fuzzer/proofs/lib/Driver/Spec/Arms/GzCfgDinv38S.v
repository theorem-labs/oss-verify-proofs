(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzWriteRun GzErrorS StrError GzSetparamsM GzSetparamsRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS GzCfgDinv37S.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepS DinvKeepZ SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Lemma gz_wmode38 : forall g, GzCloseRunS.gzclose_ok g -> gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g.
Proof.
  intros g (_ & [[MR _]|[_ WW]] & _) MW; [| exact WW].
  exfalso. rewrite MR in MW. cbv in MW. discriminate MW.
Qed.

Lemma ad_step_38 : GzSetparamsRun.gzsetparams_run_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (GzCfgArmsS.op_gz_setparams (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
       (@GzErrorS.gz_error_h)).
Proof.
  intros RUN d0 s (D0 & R0 & Hp).
  pose proof (DPRE_okg d0 Hp) as O0. pose proof (DPRE_sys d0 Hp) as SW0.    
  enough (H : dT (fun d => d = d0)
                 (GzCfgArmsS.op_gz_setparams (St:=PState) (ptr:=bptr) raw_malloc raw_free ps_so set_so_ps
                    StrError.strerror_m (@GzErrorS.gz_error_h)) (fun _ d => dinv d))
    by exact (H d0 s eq_refl).
  unfold GzCfgArmsS.op_gz_setparams, DslPrimD.ret, DslPrimD.modify, znote.
   
  eapply dT_bind.
  { apply dT_and; [exact (GzCfgDinv37S.hget_slot37 K_GZ d0 D0 O0)|].
    eapply dT_conseq; [exact (KB_hget K_GZ (d_blocks d0, d_t d0)) | intros d ->; reflexivity | intros a d E; exact E]. }
  intros w. apply dT_at. intros d1 [(Hw & M1 & H1) E1].
  pose proof M1 as (D1 & O1 & F1).
   
  eapply dT_bind; [exact (JK_of _ _ _ (choice_J 14) ltac:(apply KH_choice) ltac:(apply KB_choice) d1 D1 O1)|].
  intros lv. apply dT_at. intros d2 [[_ M2] [H2 E2]]. pose proof M2 as (D2 & O2 & F2).
  eapply dT_bind; [exact (JK_of _ _ _ (choice_J 9) ltac:(apply KH_choice) ltac:(apply KB_choice) d2 D2 O2)|].
  intros sv. apply dT_at. intros d3 [[_ M3] [H3 E3]]. pose proof M3 as (D3 & O3 & F3).
  pose proof (MJ_trans 0 0 d0 d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02.
  pose proof (MJ_trans (0 + 0) 0 d0 d2 d3 M02 M3 ltac:(lia) ltac:(lia)) as M03.
  cbv zeta.
  destruct w as [[slot e]|]; [| apply dT_ret; intros d ->; exact D3].
  destruct (Hw slot e eq_refl) as [Ee EN].
  destruct (h_p e) as [o|] eqn:HP; [| apply dT_ret; intros d ->; exact D3].
  destruct o as [bs|bs|z ds|z st|g|fd]; try (apply dT_ret; intros d ->; exact D3).
   
  assert (OKg : GzCloseRunS.gzclose_ok g) by (apply (O0 slot g); rewrite <- Ee; exact HP).
  pose proof (RUN g (Z.of_N lv - 2) (Z.of_N sv - 2) (gz_wmode38 g OKg)) as RL.
  pose proof (gzlogD_of_runL 9 9 ZHooksD.G0 _ _ _ ltac:(lia) RL) as LG.
  assert (T3 : d_t d3 = d_t d0) by congruence.
  eapply dT_bind.
  { eapply (zliftS_J 9); [lia | exact LG | exact D3 | exact O3 | rewrite T3; exact SW0 |].
    pose proof (proj2 (proj2 M03)) as F03. destruct F03. pose proof R0 as (_ & RA & _). unfold ARM_TICKS_MAX in RA. lia. }
  intros res. apply dT_at. intros d4 M4.
  pose proof (MJ_trans (0 + 0 + 0) 9 d0 d3 d4 M03 M4 ltac:(lia) ltac:(lia)) as M04.
  pose proof M04 as (D4 & _ & F4).
  destruct res as [r g']. cbv beta iota.
   
  apply dT_modify_bind.
  set (E' := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
  assert (T5 : TJ (0 + 0 + 0 + 9) d0 (sd_h d4 (set_nthN slot (d_h d4) E'))).
  { split; [| split; [apply mf_set_h; [exact F4 | lia] | split; [exact R0 | lia]]].
    apply dinv_set_h; [exact D4 | rewrite length_set_nthN; exact (vw_h_len _ (di_wf _ D4)) | | |].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D4)) |].
      unfold E'. cbn [h_kind h_n]. split; [unfold K_GZ; lia | exact EN].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D4) |].
      unfold E'. cbn [h_kind]. unfold K_GZ. intros Hk. lia.
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D4) |].
      unfold E', hbytes_ok. cbn [h_p]. intros bs0 [E0|E0]; discriminate E0. }
  eapply noteT; [exact T5 | unfold ARM_TICKS_MAX; lia |].
  intros d6 T6. apply dT_ret. intros d ->. exact (proj1 T6).
Qed.
