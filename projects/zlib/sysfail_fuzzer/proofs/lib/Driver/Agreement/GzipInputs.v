(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokCapsSA MokRoomSA MokRulesSA MokTickKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameState GzipGrant SlotBudget WalkRules.
Local Open Scope Z_scope.
#[local] Abbreviation ds := (dstate aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation md := (MD PStateA aptr DslZlibS.zt DslZlibS.zobj).
Definition location (w : option (N * handle DslZlibS.zobj)) (d : ds) :=
  match w with Some (i,e) => e = nthN i (d_h d) h_empty | None => True end.
Definition named (w : option (N * Z * GzStateS.gzst)) (d : ds) :=
  match w with Some (i,_,g) => GzipGrant.filed i g d | None => True end.
Lemma account_stable X ceiling j : FrameState.stable (GzipGrant.account X ceiling j).
Proof. intros d d' [C [T S]] V W. split; [exact (MokTickKitSA.CAPS_vstable _ _ _ C V)|].
  destruct V as (_ & _ & _ & _ & E & _). split; [unfold SlotBudget.remaining in *; now rewrite E|now rewrite W]. Qed.
Lemma location_stable w : FrameState.stable (location w).
Proof. intros d d' L (_ & _ & _ & E & _) _. destruct w as [[i e]|]; cbn in *; [now rewrite E|exact I]. Qed.
Lemma named_stable w : FrameState.stable (named w).
Proof. intros d d' L (_ & _ & _ & E & _) _. destruct w as [[[i n] g]|]; cbn in *; [unfold GzipGrant.filed in *; now rewrite E|exact I]. Qed.
Lemma and_stable (P Q : ds -> Prop) : FrameState.stable P -> FrameState.stable Q -> FrameState.stable (fun d => P d /\ Q d).
Proof. intros HP HQ d d' [A B] V S. exact (conj (HP _ _ A V S) (HQ _ _ B V S)). Qed.
Section Inputs.
  Context {rc : runConstT}.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation own := (MokRulesSA.OWNA_A MokRoomSA.LIM_A).
  #[local] Abbreviation db := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  #[local] Abbreviation vmp := (MokPrimSA.VMP nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own).
  Local Opaque MokRoomSA.NMAX_A.
  Definition private {A} (m : md A) := forall X kb c F, FrameState.stable F ->
    MokLogicSA.dspecT nm (db X kb c F) m (fun _ => db X kb c F).
  Lemma simple {A} (m : md A) : vmp m -> SysWfKeepD.KHS m -> private m.
  Proof. exact (FrameState.keep nm B6 L6 B8 NL0 NA0 N0 Y0 ks h own m). Qed.
  Lemma raw_get L kind X kb c F : FrameState.stable F ->
    MokLogicSA.dspecT nm (db X kb c F) (dsl_hget L kind)
      (fun w => db X kb c (fun d => F d /\ location w d)).
  Proof.
    intro SF. unfold dsl_hget.
    eapply MokLogicSA.dspecT_bind; [eapply simple; [apply MokPrimSA.VMP_choice|apply SysWfKeepD.KHS_choice|exact SF]|].
    intros start. apply MokPrimSA.dspecT_pure. intros d s mo R ar n B.
    split; [eapply MokPrimSA.DB_acct; exact B|].
    destruct (hscan _ _ _ _ _ _) as [i|]; cbn [fst snd]; destruct B as (D & P & Q).
    all: split; [exact D|]; split; [split; [exact P|first [reflexivity|exact I]]|exact Q].
  Qed.
  Lemma handle X kb c F : FrameState.stable F ->
    MokLogicSA.dspecT nm (db X kb c F) (@ArmsGzqS.gzq_handle PStateA aptr)
       (fun w => db X kb c (fun d => F d /\ named w d)).
  Proof.
    intros S. unfold ArmsGzqS.gzq_handle. eapply MokLogicSA.dspecT_bind; [apply raw_get, S|].
    intros [[i e]|]; [destruct (h_p e) as [o|] eqn:P; [destruct o|]|]; cbv beta iota.
    all: apply MokLogicSA.dspecT_ret; intros d s mo R ar k B; split; [eapply MokPrimSA.DB_acct; exact B|].
    all: destruct B as (D & [F0 L] & K); split; [exact D|]; split; [split; [exact F0|]|exact K]; simpl; try exact I.
    unfold GzipGrant.filed. cbn [location] in L. now rewrite <- L.
  Qed.
  Lemma bounded L cap X kb c F : FrameState.stable F ->
    MokLogicSA.dspecT nm (db X kb c F) (dsl_bounded L cap)
       (fun b d s mo R ar n => (b <= cap)%N /\ db X kb c F d s mo R ar n).
  Proof.
    intros S. unfold dsl_bounded.
    eapply MokLogicSA.dspecT_bind; [eapply simple; [apply MokPrimSA.VMP_u16|apply SysWfKeepD.KHS_u16|exact S]|].
    intros x. apply MokLogicSA.dspecT_ret. intros d s mo R ar n B.
    split; [eapply MokPrimSA.DB_acct; exact B|]. split; [|exact B].
    set (m := if (DSL_BUF_MAX L <? cap)%N then DSL_BUF_MAX L else cap).
    assert (M : (m <= cap)%N) by (unfold m; destruct (DSL_BUF_MAX L <? cap)%N eqn:E; [apply N.ltb_lt in E|]; lia).
    pose proof (N.mod_lt (Z.to_N x) (m + 1)%N ltac:(lia)). lia.
  Qed.
  Lemma finish {A} (a : A) X kb c ceiling j (F : ds -> Prop) : 0 <= c -> 0 <= j ->
    (forall d, F d -> GzipGrant.account X ceiling j d) ->
    MokLogicSA.dspecT nm (db X kb c F) (ret a) (fun _ => db X kb 0 (GzipGrant.account X ceiling 0)).
  Proof. intros C J P. apply MokPrimSA.ret_frame; [exact C|intros d W].
    destruct (P d W) as (Cap & [N B] & S). split; [exact Cap|split; [unfold SlotBudget.remaining; lia|exact S]]. Qed.
  Lemma note L line : private (dsl_note psa_so set_so_psa L line).
  Proof. apply simple; [eapply MokPrimSA.VMP_note; [apply WalkRules.io|apply MokRulesSA.OWNA_A_so]|apply SysWfKeepD.KHS_note]. Qed.
End Inputs.
