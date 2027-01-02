(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzCloseM ZHooksS GzCloseEndP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS DinvSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepDA DinvKeepWA SysWfDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysWfSysS DinvSysSA.

Section WSA.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation KILLPA := (@z_killS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV )).

Lemma dT_andSA : forall {A} (P : DSA -> Prop) (m : MDA A) (Q1 Q2 : A -> DSA -> Prop),
  dT P m Q1 -> dT P m Q2 -> dT P m (fun a d => Q1 a d /\ Q2 a d).
Proof. intros A P m Q1 Q2 H1 H2 d s HP. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.tall_andS _ _ _ (H1 d s HP) (H2 d s HP)). Qed.

Definition TKA {A} (m : MDA A) : Prop := forall t, dT (fun d => d_t d = t) m (fun _ d => d_t d = t).

Lemma TK_retA : forall {A} (a : A), TKA (retD a : MDA A).
Proof. intros A a t. apply dT_ret. intros d E. exact E. Qed.
Lemma TK_unrA : forall {A}, TKA (unrD : MDA A).
Proof. intros A t. apply dT_unr. Qed.
Lemma TK_bindA : forall {A B} (m : MDA A) (f : A -> MDA B), TKA m -> (forall a, TKA (f a)) -> TKA (bindD m f).
Proof. intros A B m f Hm Hf t. eapply dT_bind; [exact (Hm t)| intros a; exact (Hf a t)]. Qed.
Lemma TK_pureA : forall {A} (f : DSA -> A * DSA), (forall d, d_t (snd (f d)) = d_t d) -> TKA (pureD f : MDA A).
Proof. intros A f Hf t. apply dT_pure. intros d E. rewrite Hf. exact E. Qed.
Lemma TK_modifyA : forall (f : DSA -> DSA), (forall d, d_t (f d) = d_t d) -> TKA (modifyD f : MDA unit).
Proof. intros f Hf t. apply dT_modify. intros d E. rewrite Hf. exact E. Qed.
Lemma TK_getA : TKA (getD : MDA DSA).
Proof. intros t. apply dT_get. intros d E. exact E. Qed.
Lemma TK_liftPA : forall {A} (ma : Monad.M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA A), TKA (liftP ma : MDA A).
Proof. intros A ma t. apply dT_liftP. intros a d E. exact E. Qed.
Lemma TK_atA : forall {A} (m : MDA A) (d1 : DSA), TKA m -> dT (fun d => d = d1) m (fun _ d => d_t d = d_t d1).
Proof. intros A m d1 H. eapply dT_conseq; [exact (H (d_t d1))| intros d ->; reflexivity| intros a d E; exact E]. Qed.

Lemma TK_u8A : TKA (@dsl_u8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
Proof. unfold dsl_u8. apply TK_pureA. intros d. destruct (d_fe d <=? d_pc d); [reflexivity| destruct d; reflexivity]. Qed.
Lemma TK_u16A : TKA (@dsl_u16 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
Proof. unfold dsl_u16, DslPrimD.ret. apply TK_bindA; [exact TK_u8A| intros a]. apply TK_bindA; [exact TK_u8A| intros b]. apply TK_retA. Qed.
Lemma TK_choiceA : forall n, TKA (@dsl_choice OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj n).
Proof. intros n. unfold dsl_choice, DslPrimD.ret. apply TK_bindA; [exact TK_u8A| intros b]. apply TK_retA. Qed.
Lemma TK_boundedA : forall cap, TKA (@dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap).
Proof. intros cap. unfold dsl_bounded, DslPrimD.ret. apply TK_bindA; [exact TK_u16A| intros x]. cbv zeta. apply TK_retA. Qed.
Lemma TK_takeA : forall cap, TKA (@dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap).
Proof.
  intros cap. unfold dsl_take. apply TK_bindA; [exact (TK_boundedA cap)| intros want].
  apply TK_pureA. intros d. cbv zeta. destruct d; reflexivity.
Qed.
Lemma TK_fillA : forall n, TKA (@dsl_fill OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj n).
Proof.
  intros n. unfold dsl_fill. apply TK_pureA. intros d.
  match goal with |- context [match ?x with pair _ _ => _ end] => destruct x end. destruct d; reflexivity.
Qed.
Lemma TK_hgetA : forall kind, TKA (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz kind).
Proof.
  intros kind. unfold dsl_hget. apply TK_bindA; [exact (TK_choiceA _)| intros start].
  apply TK_pureA. intros d. match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end; reflexivity.
Qed.
Lemma TK_tgetA : TKA (@tget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
Proof. unfold tget. apply TK_pureA. intros d. reflexivity. Qed.
Lemma TK_noteA : forall line, TKA (dsl_note (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa Lz line).
Proof.
  intros line. unfold dsl_note, dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. cbv zeta.
  apply TK_bindA; [exact TK_getA| intros d0].
  apply TK_bindA; [apply TK_modifyA; intros d; destruct d; reflexivity| intros u].
  destruct (d_terse d0); [apply TK_retA|].
  match goal with |- TKA (if ?c then _ else _) => destruct c end; [apply TK_retA|].
  apply TK_bindA; [apply TK_modifyA; intros d; destruct d; reflexivity| intros u'].
  apply TK_liftPA.
Qed.
Lemma TK_zallocA : forall n, TKA (dsl_zalloc (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz n).
Proof.
  intros n. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify.
  apply TK_bindA; [exact TK_getA| intros d0].
  match goal with |- TKA (if ?c then _ else _) => destruct c end; [apply TK_retA|]. cbv zeta.
  match goal with |- TKA (if ?c then _ else _) => destruct c end; [apply TK_retA|].
  apply TK_bindA; [apply TK_liftPA| intros [q|]]; [| apply TK_unrA].
  apply TK_bindA; [apply TK_modifyA; intros d; destruct d; reflexivity| intros u]. apply TK_retA.
Qed.
Lemma TK_dupA : forall p extra, TKA (dsl_dup (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz p extra).
Proof.
  intros p extra. unfold dsl_dup, DslPrimD.ret. cbv zeta.
  match goal with |- TKA (if ?c then _ else _) => destruct c end; [apply TK_retA|].
  apply TK_bindA; [apply TK_zallocA| intros ok]. apply TK_retA.
Qed.

Lemma kill_gz_swSA : GzCloseRunS.gzclose_run_stmt -> forall g (d1 : DSA), GzCloseRunS.gzclose_ok g ->
  SysState.sys_wf (zt_sys (d_t d1)) -> dT (fun d => d = d1) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) g) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros RUN g d1 Hok SWA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA, zkillD_gz, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
  destruct (RUN GzCloseEndP.inf_end_free GzCloseEndP.def_end_free g Hok (ZHooksS.gs0 d1) eq_refl SWA)
    as (a & gh' & Erun & _ & _ & _ & _ & _ & _ & _ & SW' & _).
  cbv beta in Erun. rewrite Erun.
  eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
  destruct d1. exact SW'.
Qed.

Lemma kill_def_swSA : forall z ds (d1 : DSA), SysState.sys_wf (zt_sys (d_t d1)) ->
  dT (fun d => d = d1) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) z ds) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros z ds d1 SWA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA, zkillD_def, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
  lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
  eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
  destruct d1. exact SWA.
Qed.

Lemma kill_inf_swSA : forall z st (d1 : DSA), SysState.sys_wf (zt_sys (d_t d1)) ->
  dT (fun d => d = d1) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) z st) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros z st d1 SWA. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA, zkillD_inf, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_get_bindA. cbv beta.
  lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
  eapply dT_bind; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->.
  destruct d1. exact SWA.
Qed.

Lemma hput_swSA : GzCloseRunS.gzclose_run_stmt -> forall kind p n (d1 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> SysState.sys_wf (zt_sys (d_t d1)) ->
  dT (fun d => d = d1) (dsl_hput (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind p n)
     (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros RUN kind p n d1 D1 O1 SWA. unfold dsl_hput.
  eapply dT_bind with (R := fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d /\ SysState.sys_wf (zt_sys (d_t d))).
  { eapply dT_conseq; [exact (dT_andSA _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA _ d1 D1 O1) (TK_atA _ d1 (TK_choiceA _)))| intros d E; exact E|].
    intros a d [[_ (_ & O2 & _)] E]. split; [exact O2| rewrite E; exact SWA]. }
  intros slot. apply dT_at. intros d2 [O2 SW2].
  eapply dT_bind with (R := fun _ d => SysState.sys_wf (zt_sys (d_t d))).
  { unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind with (R := fun e d => e = nthN slot (d_h d2) h_empty /\ d = d2); [apply dT_pure; intros d ->; split; reflexivity|].
    intros e. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_propA. intros ->.
    destruct (h_kind (nthN slot (d_h d2) h_empty) =? 0); [apply dT_ret; intros d ->; exact SW2|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA.
    assert (SW3 : SysState.sys_wf (zt_sys (d_t (sd_h d2 (set_nthN slot (d_h d2) h_empty))))) by (destruct d2; exact SW2).
    unfold z_killS. destruct (h_p (nthN slot (d_h d2) h_empty)) as [o|] eqn:Ep; [destruct o|].
    all: first [ exact (kill_def_swSA _ _ _ SW3)
               | exact (kill_inf_swSA _ _ _ SW3)
               | exact (kill_gz_swSA RUN _ _ (O2 slot _ Ep) SW3)
               | (apply dT_ret; intros d ->; exact SW3) ]. }
  intros []. apply dT_at. intros d3 SW4. unfold DslPrimD.modify, DslPrimD.ret.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. apply dT_ret. intros d ->. destruct d3. exact SW4.
Qed.

Definition SWA (k : Z) (d0 d : DSA) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.WA k d0 d /\ SysState.sys_wf (zt_sys (d_t d)).

Lemma SW_startA : forall (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d0 -> SWA 0 d0 d0.
Proof. intros d0 D R P. split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepWA.W_startA d0 D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) R)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 P)]. Qed.

Lemma stepSW_atA : forall {A B} (m : MDA A) (g : A -> MDA B) j k (d0 d1 : DSA) (V : A -> Prop) (Q : B -> DSA -> Prop),
  SWA k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA j d1 d) -> TKA m ->
  (forall a d2, V a -> SWA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q [W1 S1] Hj Hm T Hg. pose proof W1 as (M1 & R & Hk).
  eapply dT_bind with (R := fun a d => (V a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA j d1 d) /\ d_t d = d_t d1); [exact (dT_andSA _ _ _ _ Hm (TK_atA m d1 T))|].
  intros a. apply dT_at. intros d2 [[Va M2] E]. apply (Hg a d2 Va). split; [| rewrite E; exact S1].
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k j d0 d1 d2 M1 M2 Hk Hj)| split; [exact R| lia]].
Qed.

Lemma stepSWA : forall {A B} (m : MDA A) (g : A -> MDA B) j k (d0 d1 : DSA) (V : A -> Prop) (Q : B -> DSA -> Prop),
  SWA k d0 d1 -> 0 <= j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.JAtA j m V -> TKA m ->
  (forall a d2, V a -> SWA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q S1 Hj J T Hg. pose proof S1 as (((D1 & O1 & _) & _) & _).
  exact (stepSW_atA m g j k d0 d1 V Q S1 Hj (J d1 D1 O1) T Hg).
Qed.

Lemma noteSWA : forall {B} line (g : unit -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
  SWA k d0 d1 -> k + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX ->
  (forall d2, SWA (k + 1) d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (dsl_note OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa Lz line) g) Q.
Proof.
  intros B line g k d0 d1 Q S1 Hk Hg. pose proof S1 as (((D1 & O1 & F1) & (_ & _ & Hob) & Hk0) & _).
  eapply (stepSW_atA _ g 1 k d0 d1 (fun _ => True) Q S1 ltac:(lia)).
  - eapply dT_conseq; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.note_JA; [exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX in *. lia.
  - apply TK_noteA.
  - intros [] d2 _ S2. exact (Hg d2 S2).
Qed.

Lemma putSWA : forall {B} t (g : unit -> MDA B) k (d0 d1 : DSA) (Q : B -> DSA -> Prop),
  SWA k d0 d1 -> SysState.sys_wf (zt_sys t) ->
  (forall d2, SWA k d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
  dT (fun d => d = d1) (bindD (@tput OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj t) g) Q.
Proof.
  intros B t g k d0 d1 Q [W1 S1] Ht Hg. pose proof W1 as ((D1 & O1 & _) & R & Hk).
  eapply dT_bind with (R := fun a d => (True /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJA 0 d1 d) /\ d_t d = t).
  - apply dT_andSA; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tput_JA t d1 D1 O1)|]. unfold tput, DslPrimD.modify. apply dT_modify. intros d ->. destruct d1; reflexivity.
  - intros []. apply dT_at. intros d2 [[_ M2] E]. apply Hg. split; [| rewrite E; exact Ht].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.MJ_transA k 0 d0 d1 d2 (proj1 W1) M2 Hk ltac:(lia)) as M3. rewrite Z.add_0_r in M3.
    split; [exact M3| split; [exact R| exact Hk]].
Qed.

Lemma retSWA : forall {A} (a : A) k (d0 d1 : DSA), SWA k d0 d1 -> dT (fun d => d = d1) (retD a : MDA A) (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof. intros A a k d0 d1 [_ S1]. apply dT_ret. intros d ->. exact S1. Qed.

Lemma hput_lastSA : forall {B} kind p n (g : N -> MDA B) (d1 : DSA) (Q : B -> DSA -> Prop),
  GzCloseRunS.gzclose_run_stmt -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> SysState.sys_wf (zt_sys (d_t d1)) ->
  (forall slot d2, SysState.sys_wf (zt_sys (d_t d2)) -> dT (fun d => d = d2) (g slot) Q) ->
  dT (fun d => d = d1) (bindD (dsl_hput (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind p n) g) Q.
Proof.
  intros B kind p n g d1 Q RUN D1 O1 SWA Hg.
  eapply dT_bind; [exact (hput_swSA RUN kind p n d1 D1 O1 SWA)|]. intros slot. apply dT_at. intros d2 S2. exact (Hg slot d2 S2).
Qed.

Lemma keep_capSWA : forall kind cap p k (d0 d1 : DSA), GzCloseRunS.gzclose_run_stmt -> SWA k d0 d1 ->
  dT (fun d => d = d1) (@ZArmsD.keep_capD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD kind cap p)
     (fun _ d => SysState.sys_wf (zt_sys (d_t d))).
Proof.
  intros kind cap p k d0 d1 RUN S1. unfold ZArmsD.keep_capD, DslPrimD.ret.
  destruct p as [|x p']; [apply dT_ret; intros d ->; exact (proj2 S1)|]. cbv zeta.
  eapply (stepSWA _ _ 0 k d0 d1 _ _ S1 ltac:(lia) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dup_JA RESV ) _ _) (TK_dupA _ _)). intros q d2 _ S2.
  destruct q as [bs|]; [| apply dT_ret; intros d ->; exact (proj2 S2)].
  pose proof S2 as (((D2 & O2 & _) & _) & SW2).
  eapply (hput_lastSA _ _ _ _ d2 _ RUN D2 O2 SW2). intros slot d3 S3. apply dT_ret. intros d ->. exact S3.
Qed.

Lemma keeps_sysw_of_dTSA : forall {A} (P : DSA -> Prop) (m : MDA A),
  dT P m (fun _ d => SysState.sys_wf (zt_sys (d_t d))) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA P m.
Proof. intros A P m H. exact H. Qed.

Definition keeps_sysw_31_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_file_unlink OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysw_31A : keeps_sysw_31_stmtA.
Proof.
  unfold keeps_sysw_31_stmtA. apply keeps_sysw_of_dTSA. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_startA d0 D R P) as S0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_sys d0 P) as SW0.
  unfold SysArmsS.op_file_unlink.
  eapply (stepSW_atA _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d0 D O) TK_tgetA).
  intros t d1 Et S1. subst t. cbv beta.
  destruct (SysState.sysm_unlink (zt_sys (d_t d0))) as [r s'] eqn:EU.
  eapply (putSWA _ _ _ d0 d1 _ S1); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sw_set_sysS; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sysm_unlink_wfS _ _ _ EU SW0)|]. intros d2 S2.
  unfold DslZlibDS.znote. eapply (noteSWA _ _ _ d0 d2 _ S2); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d3 S3. exact (retSWA _ _ d0 d3 S3).
Qed.

Definition keeps_sysw_32_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_sys_stat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysw_32A : keeps_sysw_32_stmtA.
Proof.
  unfold keeps_sysw_32_stmtA. apply keeps_sysw_of_dTSA. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_startA d0 D R P) as S0. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_okg d0 P) as O.
  unfold SysArmsS.op_sys_stat.
  eapply (stepSW_atA _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d0 D O) TK_tgetA).
  intros t d1 Et S1. subst t. cbv beta zeta.
  unfold DslZlibDS.znote. eapply (noteSWA _ _ _ d0 d1 _ S1); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d2 S2. exact (retSWA _ _ d0 d2 S2).
Qed.

Definition keeps_sysw_28_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_sys_plan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysw_28A : keeps_sysw_28_stmtA.
Proof.
  unfold keeps_sysw_28_stmtA. apply keeps_sysw_of_dTSA. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_startA d0 D R P) as S0.
  unfold SysArmsS.op_sys_plan.
  eapply (stepSWA _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 7) (TK_choiceA 7)). intros k d1 _ S1.
  eapply (stepSWA _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA _) (TK_takeA _)). intros e d2 [He _] S2.
  pose proof S2 as (((D2 & O2 & _) & _) & SW2).
  eapply (stepSW_atA _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ S2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d2 D2 O2) TK_tgetA).
  intros t d3 Et S3. subst t. cbv beta.
  eapply (putSWA _ _ _ d0 d3 _ S3); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sw_set_sysS; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sysm_plan_wfS; [exact SW2| lia| lia| exact He]|].
  intros d4 S4.
  unfold DslZlibDS.zreport, dsl_report. eapply (noteSWA _ _ _ d0 d4 _ S4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d5 S5. exact (retSWA _ _ d0 d5 S5).
Qed.

Definition keeps_sysw_29_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_file_set OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysw_29A : keeps_sysw_29_stmtA.
Proof.
  unfold keeps_sysw_29_stmtA. apply keeps_sysw_of_dTSA. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_startA d0 D R P) as S0.
  unfold SysArmsS.op_file_set.
  eapply (stepSWA _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 4) (TK_choiceA 4)). intros src d1 _ S1.
  eapply (dT_bind _ _ _ (fun po d2 => SWA 0 d0 d2 /\ forall p, po = Some p -> Forall (fun b => 0 <= b < 256) p)).
  - destruct (src =? 0)%N; [| destruct (src =? 1)%N].
    + eapply (stepSWA _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.take_JA _) (TK_takeA _)). intros e d2 [He _] S2.
      apply dT_ret. intros d ->. split; [exact S2| intros p E; injection E as <-; exact He].
    + eapply (stepSWA _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.bounded_JA _) (TK_boundedA _)). intros n d2 _ S2.
      destruct (n =? 0)%N.
      * apply dT_ret. intros d ->. split; [exact S2| intros p E; injection E as <-; constructor].
      * eapply (stepSWA _ _ 0 _ d0 d2 _ _ S2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.fill_JA _) (TK_fillA _)). intros bs d3 [Hb _] S3.
        apply dT_ret. intros d ->. split; [exact S3| intros p E; injection E as <-; exact Hb].
    + eapply (stepSWA _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA _) (TK_hgetA _)). intros w d2 Hw S2.
      apply dT_ret. intros d ->. split; [exact S2|]. intros p E.
      destruct w as [[slot e]|]; [| discriminate E].
      destruct (h_p e) as [o|] eqn:Eo; [| discriminate E]. injection E as <-.
      apply bytes_ok_ltakeN. exact (proj2 (Hw slot e eq_refl) o Eo).
  - intros po. apply dT_at. intros d2 [S2 Hpo]. destruct po as [p|]; [| exact (retSWA _ _ d0 d2 S2)].
    pose proof S2 as (((D2 & O2 & _) & _) & SW2).
    eapply (stepSW_atA _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ S2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d2 D2 O2) TK_tgetA).
    intros t d3 Et S3. subst t. cbv beta.
    destruct (SysState.sysm_file_set (zt_sys (d_t d2)) p (Z.of_nat (length p)) false) as [r s'] eqn:EF.
    eapply (putSWA _ _ _ d0 d3 _ S3); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sw_set_sysS; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sysm_file_set_wfS _ _ _ _ _ _ EF SW2 ltac:(lia) (Hpo p eq_refl))|].
    intros d4 S4.
    destruct (negb (r =? 0)); [exact (retSWA _ _ d0 d4 S4)|].
    unfold DslZlibDS.znote. eapply (noteSWA _ _ _ d0 d4 _ S4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
    intros d5 S5. exact (retSWA _ _ d0 d5 S5).
Qed.

Definition keeps_sysw_34_stmtA : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_fd_close OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysw_34A : keeps_sysw_34_stmtA.
Proof.
  unfold keeps_sysw_34_stmtA. apply keeps_sysw_of_dTSA. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_startA d0 D R P) as S0.
  unfold SysArmsS.op_fd_close.
  eapply (stepSWA _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.hget_JA _) (TK_hgetA _)). intros w d1 _ S1.
  destruct w as [[slot e]|]; [destruct (h_p e) as [o|]|]; cbv zeta; [| exact (retSWA _ _ d0 d1 S1)| exact (retSWA _ _ d0 d1 S1)].
  pose proof S1 as (((D1 & O1 & _) & _) & SW1).
  eapply (stepSW_atA _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d1 D1 O1) TK_tgetA).
  intros t d2 Et S2. subst t. cbv beta.
  destruct (SysState.sysm_close (zt_sys (d_t d1)) 0 (h_n e)) as [[r e'] s'] eqn:EC.
  eapply (putSWA _ _ _ d0 d2 _ S2); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sw_set_errnoS; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sw_set_sysS; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sysm_close_wfS _ _ _ _ _ _ EC SW1)|].
  intros d3 S3. cbv zeta.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.dT_modify_bindA. cbv beta.
  assert (S4 : SWA (0 + 0) d0 (sd_h d3 (DslZlibS.forget_fd (match o with ZO_fd x => x | _ => h_n e end) (d_h d3)))).
  { split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.DinvSysSA.forget_fdWA _ d0 d3 _ (proj1 S3))| destruct d3; exact (proj2 S3)]. }
  unfold DslZlibDS.znote. eapply (noteSWA _ _ _ d0 _ _ S4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|].
  intros d5 S5. exact (retSWA _ _ d0 d5 S5).
Qed.

Definition keeps_sysw_30_stmtA : Prop :=
  GzCloseRunS.gzclose_run_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_file_get OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysw_30A : keeps_sysw_30_stmtA.
Proof.
  unfold keeps_sysw_30_stmtA. intros RUN.
  apply keeps_sysw_of_dTSA. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_startA d0 D R P) as S0.
  unfold SysArmsS.op_file_get.
  eapply (stepSWA _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 2) (TK_choiceA 2)). intros c d1 _ S1. cbv zeta.
  pose proof S1 as (((D1 & O1 & _) & _) & _).
  eapply (stepSW_atA _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ S1 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d1 D1 O1) TK_tgetA).
  intros t d2 Et S2. subst t. cbv beta zeta.
  match goal with |- context [SysState.sysm_file_get ?s ?n ?b] => destruct (SysState.sysm_file_get s n b) as [r bs] end.
  unfold DslZlibDS.znote. eapply (noteSWA _ _ _ d0 d2 _ S2); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d3 S3.
  unfold DslZlibDS.zreport, dsl_report. eapply (noteSWA _ _ _ d0 d3 _ S3); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d4 S4.
  eapply dT_bind; [exact (keep_capSWA _ _ _ _ d0 d4 RUN S4)|].
  intros u. apply dT_ret. intros d H. exact H.
Qed.

Definition keeps_sysw_33_stmtA : Prop :=
  GzCloseRunS.gzclose_run_stmt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfDA.keeps_syswA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (@SysArmsS.op_fd_open OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa).

Lemma keeps_sysw_33A : keeps_sysw_33_stmtA.
Proof.
  unfold keeps_sysw_33_stmtA. intros RUN.
  apply keeps_sysw_of_dTSA. apply dT_at. intros d0 (D & R & P).
  pose proof (SW_startA d0 D R P) as S0.
  unfold SysArmsS.op_fd_open.
  eapply (stepSWA _ _ 0 _ d0 d0 _ _ S0 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.choice_JA 3) (TK_choiceA 3)). intros acc d1 _ S1.
  eapply (stepSWA _ _ 0 _ d0 d1 _ _ S1 ltac:(lia) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.u8_JA TK_u8A). intros b d2 _ S2. cbv zeta.
  pose proof S2 as (((D2 & O2 & _) & _) & SW2).
  eapply (stepSW_atA _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ S2 ltac:(lia) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.tget_JSA d2 D2 O2) TK_tgetA).
  intros t d3 Et S3. subst t. cbv beta.
  match goal with |- context [SysState.sysm_open ?s ?e ?f] => destruct (SysState.sysm_open s e f) as [[r e'] s'] eqn:EO end.
  eapply (putSWA _ _ _ d0 d3 _ S3); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sw_set_errnoS; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sw_set_sysS; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysWfSysS.sysm_open_wfS _ _ _ _ _ _ EO SW2)|].
  intros d4 S4. cbv zeta.
  unfold DslZlibDS.znote. eapply (noteSWA _ _ _ d0 d4 _ S4); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia|]. intros d5 S5.
  destruct (r <? 0); [exact (retSWA _ _ d0 d5 S5)|].
  pose proof S5 as (((D5 & O5 & _) & _) & SW5).
  eapply (hput_lastSA _ _ _ _ d5 _ RUN D5 O5 SW5). intros slot d6 S6. apply dT_ret. intros d ->. exact S6.
Qed.

End WSA.
