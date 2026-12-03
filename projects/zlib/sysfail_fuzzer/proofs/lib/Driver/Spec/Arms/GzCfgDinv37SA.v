(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferLawsS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepS SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA DinvKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgDinv37S.
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).


Lemma hget_slot37A : forall kind (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 ->
  dT (fun d => d = d0) (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz kind)
     (fun w d => (forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d0) h_empty /\ 0 <= h_n e < 2^64)
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA 0 d0 d /\ d_h d = d_h d0).
Proof.
  intros kind d0 Hd Ho. unfold dsl_hget.
  eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.JK_ofA _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA _) ltac:(apply KH_choice) ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA) d0 Hd Ho)|].
  intros start. apply dT_pure. intros d1 [[_ M1] [H1 _]]. pose proof M1 as (D1 & O1 & F1). cbv beta.
  assert (HE : forall slot, 0 <= h_n (nthN slot (d_h d1) h_empty) < 2^64).
  { intros slot. rewrite nthN_nth.
    destruct (nth_in_or_default (N.to_nat slot) (d_h d1) h_empty) as [Hin| ->]; [| cbn; lia].
    exact (proj2 (proj1 (Forall_forall _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D1)) _ Hin)). }
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
  - split; [| split; [exact M1 | exact H1]]. intros slot' e E. inversion E; subst.
    split; [rewrite H1; reflexivity | apply HE].
  - split; [| split; [exact M1 | exact H1]]. intros slot' e E. discriminate.
Qed.


Lemma ad_step_37A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
                     (GzCfgArmsS.op_gz_buffer (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).
Proof.
  intros d0 s (D0 & R0 & _ & O0 & _).
  enough (H : dT (fun d => d = d0) (GzCfgArmsS.op_gz_buffer (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa) (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d))
    by exact (H d0 s eq_refl).
  unfold GzCfgArmsS.op_gz_buffer, DslPrimD.ret, DslPrimD.modify, znote.
  eapply dT_bind; [exact (hget_slot37A K_GZ d0 D0 O0)|]. intros w. apply dT_at. intros d1 (Hw & M1 & H1).
  pose proof M1 as (D1 & O1 & F1).
  eapply dT_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.JK_ofA _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 21) ltac:(apply KH_choice) ltac:(apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.KB_choiceA) d1 D1 O1)|].
  intros sel. apply dT_at. intros d2 [[Vs M2] [H2 B2]]. pose proof M2 as (D2 & O2 & F2).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA 0 0 d0 d1 d2 M1 M2 ltac:(lia) ltac:(lia)) as M02.
  destruct w as [[slot e]|]; [| apply dT_ret; intros d ->; exact D2].
  destruct (Hw slot e eq_refl) as [Ee EN].
  destruct (h_p e) as [o|] eqn:HP; [| apply dT_ret; intros d ->; exact D2].
  destruct o as [bs|bs|z ds|z st|g|fd]; try (apply dT_ret; intros d ->; exact D2).
  cbv zeta.
  assert (OKg : GzCloseRunS.gzclose_ok g) by (apply (O2 slot g); rewrite H2, H1, <- Ee; exact HP).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgDinv37S.gzclose_ok_buffer37 g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0) OKg
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzCfgDinv37S.tbl37m sel ltac:(apply Vs; discriminate))) as OKg'.
  destruct (GzBufferS.gzbuffer_m g (nthN sel GzCfgArmsS.GZ_BUFFER_SIZES 0)) as [r g'] eqn:EB.
  cbn [snd] in OKg'. cbv beta iota.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
  set (E' := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
  assert (M3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA 0 d0 (sd_h d2 (set_nthN slot (d_h d2) E'))).
  { split; [| split].
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_set_h; [exact D2 | rewrite length_set_nthN; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D2)) | | |].
      + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D2)) |].
        unfold E'. cbn [h_kind h_n]. split; [unfold K_GZ; lia | exact EN].
      + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_h0 _ D2) |].
        unfold E'. cbn [h_kind]. unfold K_GZ. intros Hk. lia.
      + rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_bytes _ D2) |].
        unfold E', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok. cbn [h_p]. intros bs0 [E0|E0]; discriminate E0.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.OKG_setA; [exact O2 |]. unfold E'. cbn [h_p]. intros g0 Hg0. injection Hg0 as <-. exact OKg'.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.mf_set_hA; [exact (proj2 (proj2 M02)) | lia]. }
  pose proof M3 as (D3 & O3 & F3).
  eapply dT_bind.
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.note_JA; [exact D3 | exact O3 |].
    destruct F3. cbn [d_out_bytes sd_h] in *. pose proof R0 as (_ & _ & RO). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX in RO. lia. }
  intros []. apply dT_at. intros d4 M4. apply dT_ret. intros d ->. exact (proj1 M4).
Qed.
