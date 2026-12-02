(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzModeTie GzTieD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
Section TieLogic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

   
  Definition grel (d0 d : DS) : Prop := forall e, In e (d_h d) -> In e (d_h d0) \/ ZtInvGzU.gz_slot_mode_ok e.

  Lemma grel_refl : forall d, grel d d.
  Proof. intros d e Hin. left. exact Hin. Qed.

  Lemma grel_eqh : forall d0 d d', grel d0 d -> d_h d' = d_h d -> grel d0 d'.
  Proof. intros d0 d d' H E e Hin. rewrite E in Hin. exact (H e Hin). Qed.

  Lemma grel_setN : forall d0 d i e, grel d0 d -> ZtInvGzU.gz_slot_mode_ok e -> grel d0 (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d0 d i e H OK x Hx. destruct d. cbn in Hx. rewrite KitFacts.set_nthN_set_nth in Hx.
    destruct (ZtInvGzU.gz_in_set_nth _ _ _ _ Hx) as [->|Hin]; [right; exact OK| exact (H x Hin)].
  Qed.

  Lemma grel_forget : forall d0 d kind same, grel d0 d -> grel d0 (sd_h d (forget_first kind same (d_h d))).
  Proof.
    intros d0 d kind same H x Hx. destruct d. cbn in Hx.
    destruct (ZtInvGzU.gz_in_forget_first _ _ _ _ Hx) as [->|Hin]; [right; exact ZtInvGzU.gz_slot_mode_ok_empty| exact (H x Hin)].
  Qed.

  Definition KG {A} (m : MD A) : Prop := forall d0, dT (grel d0) m (fun _ => grel d0).

  Lemma KH_KG : forall {A} (m : MD A), KH m -> KG m.
  Proof.
    intros A m H d0. apply dT_at. intros d1 R1. eapply dT_conseq; [exact (H (d_h d1))| intros d ->; reflexivity|].
    intros a d E. exact (grel_eqh d0 d1 d R1 E).
  Qed.
  Lemma KG_bind : forall {A B} (m : MD A) (f : A -> MD B), KG m -> (forall a, KG (f a)) -> KG (bindD m f).
  Proof. intros A B m f Hm Hf d0. eapply dT_bind; [exact (Hm d0)| intros a; exact (Hf a d0)]. Qed.
  Lemma KG_if : forall {A} (b : bool) (m1 m2 : MD A), KG m1 -> KG m2 -> KG (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma KG_modify_set : forall i (e : DS -> handle zobj), (forall d, ZtInvGzU.gz_slot_mode_ok (e d)) ->
    KG (modifyD (fun d => sd_h d (set_nthN i (d_h d) (e d)))).
  Proof. intros i e OK d0. apply dT_modify. intros d R. exact (grel_setN d0 d i (e d) R (OK d)). Qed.
  Lemma KG_modify_forget : forall kind same, KG (modifyD (fun d : DS => sd_h d (forget_first kind same (d_h d)))).
  Proof. intros kind same d0. apply dT_modify. intros d R. exact (grel_forget d0 d kind same R). Qed.
End TieLogic.

 
Lemma ok_nongzS : forall kind p n, (forall g, p <> Some (ZO_gz g)) -> ZtInvGzU.gz_slot_mode_ok {| h_kind := kind; h_p := p; h_n := n |}.
Proof. intros kind p n Np g E. exfalso. exact (Np g E). Qed.

Section TiePrims.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variable L : dsl_limits.
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).

  Lemma KG_hclear : forall slot, KG (dsl_hclear (St:=St) KILL slot).
  Proof.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KG_bind; [apply KH_KG, KH_handle_at| intros e].
    apply KG_if; [apply KH_KG, KH_ret|].
    apply KG_bind; [apply (KG_modify_set slot (fun _ => h_empty)); intros _; exact ZtInvGzU.gz_slot_mode_ok_empty| intros _].
    apply KH_KG, KH_kill.
  Qed.
  Lemma KG_hput : forall kind p n, (forall g, p <> Some (ZO_gz g)) -> KG (dsl_hput (St:=St) L KILL kind p n).
  Proof.
    intros kind p n Np. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KG_bind; [apply KH_KG, KH_choice| intros slot].
    apply KG_bind; [apply KG_hclear| intros _].
    apply KG_bind; [apply (KG_modify_set slot (fun _ => {| h_kind := kind; h_p := p; h_n := n |})); intros _; exact (ok_nongzS kind p n Np)| intros _].
    apply KH_KG, KH_ret.
  Qed.
  Lemma KG_hdrop : forall kind, KG (dsl_hdrop (St:=St) L KILL kind).
  Proof.
    intros kind. unfold dsl_hdrop, DslPrimD.ret.
    apply KG_bind; [apply KH_KG, KH_choice| intros start].
    apply KG_bind; [apply KH_KG, KH_get| intros d].
    destruct (hscan _ _ _ _ _ _); [| apply KH_KG, KH_ret].
    apply KG_bind; [apply KG_hclear| intros _]. apply KH_KG, KH_ret.
  Qed.
End TiePrims.

Section TieHelpers.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

  Lemma KG_hstore_nongz : forall slot kind p n, (forall g, p <> ZO_gz g) -> KG (hstore (St:=St) (ptr:=ptr) slot kind p n).
  Proof.
    intros slot kind p n Np. unfold hstore, DslPrimD.modify.
    apply (KG_modify_set slot (fun _ => {| h_kind := kind; h_p := Some p; h_n := n |})).
    intros _. apply ok_nongzS. intros g E. injection E as E. exact (Np g E).
  Qed.
  Lemma KG_keep : forall kind p, KG (keepD dmalloc dfree kind p).
  Proof.
    intros kind p. unfold keepD, DslPrimD.ret. destruct p as [|b p]; [apply KH_KG, KH_ret|].
    apply KG_bind; [apply KH_KG, KH_dup| intros q]. destruct q as [bs|]; [| apply KH_KG, KH_ret].
    apply KG_bind; [| intros; apply KH_KG, KH_ret].
    apply KG_hput. intros g E. injection E as E. unfold obj_of_kind in E. destruct (kind =? K_ZBUF); discriminate E.
  Qed.
  Lemma KG_keep_cap : forall kind cap p, KG (keep_capD dmalloc dfree kind cap p).
  Proof.
    intros kind cap p. unfold keep_capD, DslPrimD.ret. destruct p as [|b p]; [apply KH_KG, KH_ret|].
    apply KG_bind; [apply KH_KG, KH_dup| intros q]. destruct q as [bs|]; [| apply KH_KG, KH_ret].
    apply KG_bind; [| intros; apply KH_KG, KH_ret].
    apply KG_hput. intros g E. injection E as E. unfold obj_of_kind in E. destruct (kind =? K_ZBUF); discriminate E.
  Qed.
End TieHelpers.

 
Ltac kg_step :=
  lazymatch goal with
  | |- KG (bindD _ _) => apply KG_bind; [| intros]
  | |- KG (if _ then _ else _) => apply KG_if
  | |- KG (match ?x with _ => _ end) => destruct x
  | |- KG (DslPrimD.ret _) => apply KH_KG, KH_ret
  | |- KG (retD _) => apply KH_KG, KH_ret
  | |- KG (unrD) => apply KH_KG, KH_unr
  | |- KG (dsl_hput _ _ _ _ _) =>
      apply KG_hput; intros ? E; first [discriminate E | unfold obj_of_kind in E; destruct (_ =? K_ZBUF); discriminate E]
  | |- KG (hstore _ _ _ _) => apply KG_hstore_nongz; intros ?; discriminate
  | |- KG (keepD _ _ _ _) => apply KG_keep
  | |- KG (keep_capD _ _ _ _ _) => apply KG_keep_cap
  | |- KG (dsl_hdrop _ _ _) => apply KG_hdrop
  | |- KG (dsl_hclear _ _) => apply KG_hclear
  | |- KG (dsl_u8) => apply KH_KG, KH_u8
  | |- KG (dsl_u16) => apply KH_KG, KH_u16
  | |- KG (dsl_u32) => apply KH_KG, KH_u32
  | |- KG (dsl_flag) => apply KH_KG, KH_flag
  | |- KG (dsl_choice _) => apply KH_KG, KH_choice
  | |- KG (dsl_bounded _ _) => apply KH_KG, KH_bounded
  | |- KG (dsl_take _ _) => apply KH_KG, KH_take
  | |- KG (dsl_fill _) => apply KH_KG, KH_fill
  | |- KG (DslPrimD.dsl_zalloc _ _ _) => apply KH_KG, KH_zalloc
  | |- KG (DslPrimD.dsl_dup _ _ _ _) => apply KH_KG, KH_dup
  | |- KG (DslPrimD.dsl_cstr _ _ _) => apply KH_KG, KH_cstr
  | |- KG (dsl_note _ _ _ _) => apply KH_KG, KH_note
  | |- KG (dsl_report _ _ _ _ _ _) => apply KH_KG, KH_report
  | |- KG (tget) => apply KH_KG, KH_tget
  | |- KG (tput _) => apply KH_KG, KH_tput
  | |- KG (dsl_hget _ _) => apply KH_KG, KH_hget
  | |- KG (handle_at _) => apply KH_KG, KH_handle_at
  | |- KG (getD) => apply KH_KG, KH_get
  | |- KG (ZHooksD.zliftD _ _ _ _ _) => apply KH_KG, KH_zlift
  | |- KG (ZHooksS.zliftZC _ _ _ _ _) => apply KH_KG, KH_zliftZC
  | |- KG (ZHooksS.zliftS _ _ _ _) => apply KH_KG, KH_zliftS
  | |- KG (refuseD _ _) => apply KH_KG, KH_refuse
  | |- KG (stageD _ _) => apply KH_KG, KH_stage
  | |- KG (hd_get _) => apply KH_KG, KH_hd_get
  | |- KG (hd_new _) => apply KH_KG, KH_hd_new
  | |- KG (hd_put _ _) => apply KH_KG, KH_hd_put
  | |- KG (ib_put _ _) => apply KH_KG, KH_ib_put
  | |- KG (hd_put_sync _ _) => apply KH_KG, KH_hd_put_sync
  | |- KG (report_ihdr _ _ _) => apply KH_KG, KH_report_ihdr
  | |- KG (note_msg _ _ _) => apply KH_KG, KH_note_msg
  | |- KG (note_counters _ _ _) => apply KH_KG, KH_note_counters
  | |- KG (znote _ _ _) => unfold znote
  | |- KG (zreport _ _ _ _ _) => unfold zreport
  | |- KG (let _ := _ in _) => cbv zeta
  end.
Ltac kg_tac := repeat kg_step.

 
 
 
 
Lemma tie_slot_ok : forall h, GzModeTie.gz_mode_tie h <-> (forall e, In e h -> ZtInvGzU.gz_slot_mode_ok e).
Proof. intros h. split; [intros T e Hin g E; exact (T e g Hin E)| intros H e g Hin E; exact (H e Hin g E)]. Qed.

Lemma nthN_in_or_dflt : forall {X} (i : N) (h : list X) (x0 x : X), nthN i h x0 = x -> In x h \/ x = x0.
Proof.
  intros X i h x0 x E. rewrite KitFacts.nthN_nth in E.
  destruct (Nat.lt_ge_cases (N.to_nat i) (length h)) as [L|L].
  - left. subst x. apply nth_In. exact L.
  - right. subst x. apply nth_overflow. exact L.
Qed.

 
Lemma tie_refile : forall (h : list (handle zobj)) slot e g g' kind,
  GzModeTie.gz_mode_tie h -> nthN slot h h_empty = e -> h_p e = Some (ZO_gz g) ->
  GzStateS.gz_mode g' = GzStateS.gz_mode g ->
  GzModeTie.gz_mode_tie (set_nthN slot h {| h_kind := kind; h_p := Some (ZO_gz g'); h_n := h_n e |}).
Proof.
  intros h slot e g g' kind T E Ep Em. apply (proj2 (tie_slot_ok _)). intros x Hx.
  rewrite KitFacts.set_nthN_set_nth in Hx.
  destruct (ZtInvGzU.gz_in_set_nth _ _ _ _ Hx) as [->|Hin]; [| exact (proj1 (tie_slot_ok _) T x Hin)].
  destruct (nthN_in_or_dflt slot h h_empty e E) as [He| ->]; [| discriminate Ep].
  intros g0 E0. cbn [h_p h_n] in E0 |- *. injection E0 as E1. subst g0. unfold ZtInvGzU.gz_mode_n. rewrite Em. exact (T e g He Ep).
Qed.

 
 
 
Section TieK.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

  Definition TIE (d : DS) : Prop := GzModeTie.gz_mode_tie (d_h d).
  Definition TS (slot : N) (e : handle zobj) (d : DS) : Prop := TIE d /\ nthN slot (d_h d) h_empty = e.

  Lemma KG_T : forall {A} (m : MD A), KG m -> dT TIE m (fun _ => TIE).
  Proof.
    intros A m H. apply dT_at. intros d0 T0. eapply dT_conseq; [exact (H d0)| intros d ->; apply grel_refl|].
    intros a d R. unfold TIE. apply (proj2 (tie_slot_ok _)). intros e Hin.
    destruct (R e Hin) as [Hin0|OK]; [exact (proj1 (tie_slot_ok _) T0 e Hin0)| exact OK].
  Qed.

  Lemma KH_TS : forall {A} (m : MD A) slot e, KH m -> dT (TS slot e) m (fun _ => TS slot e).
  Proof.
    intros A m slot e H. apply dT_at. intros d0 S0.
    eapply dT_conseq; [exact (H (d_h d0))| intros d ->; reflexivity|].
    intros a d E. unfold TS, TIE. rewrite E. exact S0.
  Qed.

  Lemma TS_TIE : forall slot e (d : DS), TS slot e d -> TIE d.
  Proof. intros slot e d [T _]. exact T. Qed.

   
  Lemma dT_hget_TS : forall L kind, dT TIE (dsl_hget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L kind)
    (fun w d => match w with Some (slot, e) => TS slot e d | None => TIE d end).
  Proof.
    intros L kind. unfold dsl_hget. eapply dT_bind; [apply KG_T, KH_KG, KH_choice| intros start].
    apply dT_pure. intros d T. cbv beta.
    destruct (hscan _ _ _ _ _ _); cbn [fst snd]; [unfold TS; split; [exact T| reflexivity]| exact T].
  Qed.

   
  Lemma dT_zliftS_TS : forall {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) slot e (V : A -> Prop),
    (forall (d : DS) a gh, TS slot e d -> m (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = Prog.MRet (a, gh) -> V a) ->
    dT (TS slot e) (ZHooksS.zliftS dmalloc dfree garb m) (fun a d => TS slot e d /\ V a).
  Proof.
    intros A garb m slot e V HV. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind with (R := fun a d => a = d /\ TS slot e d);
      [apply dT_get; intros d S; split; [reflexivity| exact S]| intros d1].
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a gh]|? ?|?|?] eqn:Em; try apply dT_unr.
    apply dT_at. intros d0 [<- S1]. pose proof (HV d1 a gh S1 Em) as Va.
    eapply dT_bind with (R := fun _ => TS slot e);
      [eapply dT_conseq; [apply KH_TS, KH_replay| intros d ->; exact S1| intros u d S; exact S]| intros _].
    eapply dT_bind with (R := fun _ => TS slot e); [apply dT_modify; intros d S; destruct d; exact S| intros _].
    apply dT_ret. intros d S. split; [exact S| exact Va].
  Qed.

   
  Lemma dT_refile_TS : forall slot e g g' kind, h_p e = Some (ZO_gz g) -> GzStateS.gz_mode g' = GzStateS.gz_mode g ->
    dT (TS slot e)
       (modifyD (fun d : DS => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some (ZO_gz g'); h_n := h_n e |})) : MD unit)
       (fun _ => TIE).
  Proof.
    intros slot e g g' kind Ep Em. apply dT_modify. intros d [T E]. destruct d. unfold TIE in T |- *. cbn in T, E |- *.
    exact (tie_refile _ slot e g g' kind T E Ep Em).
  Qed.
End TieK.

 
 
 
Section ApiArms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).

  Lemma KG_want_inf : KG (want_inf dmalloc dfree get_so set_so).
  Proof. unfold want_inf. kg_tac. Qed.
  Lemma KG_want_def : KG (want_def dmalloc dfree get_so set_so).
  Proof. unfold want_def. kg_tac. Qed.

  Ltac kg_arm :=
    repeat lazymatch goal with
           | |- KG (want_inf _ _ _ _) => apply KG_want_inf
           | |- KG (want_def _ _ _ _) => apply KG_want_def
           | _ => kg_step
           end.

  Lemma KG_op0 : KG (ZS 0). Proof. cbn [z_stepD_all]. unfold op_info_r2. kg_arm. Qed.
  Lemma KG_op1 : KG (ZS 1). Proof. cbn [z_stepD_all]. unfold op_compress. kg_arm. Qed.
  Lemma KG_op2 : KG (ZS 2). Proof. cbn [z_stepD_all]. unfold op_uncompress. kg_arm. Qed.
  Lemma KG_op3 : KG (ZS 3). Proof. cbn [z_stepD_all]. unfold op_def_new. kg_arm. Qed.
  Lemma KG_op4 : KG (ZS 4). Proof. cbn [z_stepD_all]. unfold op_def_params_r2. kg_arm. Qed.
  Lemma KG_op5 : KG (ZS 5). Proof. cbn [z_stepD_all]. unfold op_def_tune. kg_arm. Qed.
  Lemma KG_op6 : KG (ZS 6). Proof. cbn [z_stepD_all]. unfold op_def_setdict. kg_arm. Qed.
  Lemma KG_op7 : KG (ZS 7). Proof. cbn [z_stepD_all]. unfold op_def_getdict_r2. kg_arm. Qed.
  Lemma KG_op8 : KG (ZS 8). Proof. cbn [z_stepD_all]. unfold op_def_header. kg_arm. Qed.
  Lemma KG_op9 : KG (ZS 9). Proof. cbn [z_stepD_all]. unfold op_def_prime. kg_arm. Qed.
  Lemma KG_op10 : KG (ZS 10). Proof. cbn [z_stepD_all]. unfold op_def_push_r2. kg_arm. Qed.
  Lemma KG_op11 : KG (ZS 11). Proof. cbn [z_stepD_all]. unfold op_def_query. kg_arm. Qed.
  Lemma KG_op12 : KG (ZS 12). Proof. cbn [z_stepD_all]. unfold op_def_copy. kg_arm. Qed.
  Lemma KG_op13 : KG (ZS 13). Proof. cbn [z_stepD_all]. unfold op_def_reset_r2. kg_arm. Qed.
  Lemma KG_op14 : KG (ZS 14). Proof. cbn [z_stepD_all]. unfold op_inf_new. kg_arm. Qed.
  Lemma KG_op15 : KG (ZS 15). Proof. cbn [z_stepD_all]. unfold op_inf_reset_r2. kg_arm. Qed.
  Lemma KG_op16 : KG (ZS 16). Proof. cbn [z_stepD_all]. unfold op_inf_setdict. kg_arm. Qed.
  Lemma KG_op17 : KG (ZS 17). Proof. cbn [z_stepD_all]. unfold op_inf_getdict. kg_arm. Qed.
  Lemma KG_op18 : KG (ZS 18). Proof. cbn [z_stepD_all]. unfold op_inf_header. kg_arm. Qed.
  Lemma KG_op19 : KG (ZS 19). Proof. cbn [z_stepD_all]. unfold op_inf_prime. kg_arm. Qed.
  Lemma KG_op20 : KG (ZS 20). Proof. cbn [z_stepD_all]. unfold op_inf_push. kg_arm. Qed.
  Lemma KG_op21 : KG (ZS 21). Proof. cbn [z_stepD_all]. unfold op_inf_query_r2. kg_arm. Qed.
  Lemma KG_op22 : KG (ZS 22). Proof. cbn [z_stepD_all]. unfold op_inf_sync_r2. kg_arm. Qed.
  Lemma KG_op23 : KG (ZS 23). Proof. cbn [z_stepD_all]. unfold op_inf_copy. kg_arm. Qed.
  Lemma KG_op24 : KG (ZS 24). Proof. cbn [z_stepD_all]. unfold op_inf_back. kg_arm. Qed.
  Lemma KG_op25 : KG (ZS 25). Proof. cbn [z_stepD_all]. unfold op_end. kg_arm. Qed.
  Lemma KG_op26 : KG (ZS 26). Proof. cbn [z_stepD_all]. unfold op_checksum. kg_arm. Qed.
  Lemma KG_op27 : KG (ZS 27). Proof. cbn [z_stepD_all]. unfold op_mutate. kg_arm. Qed.
End ApiArms.

 
 
 
#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Definition PT (d : DS) : Prop := (dinv d /\ arm_room d /\ DPRE d) /\ GzModeTie.gz_mode_tie (d_h d).

 
Lemma dT_TIE_PT : forall {A} (m : MDP A), dT TIE m (fun _ => TIE) -> GzTieD.keeps_tie PT m.
Proof. intros A m H d s [_ T]. exact (H d s T). Qed.

 
Lemma KG_PT : forall {A} (m : MDP A), KG m -> GzTieD.keeps_tie PT m.
Proof. intros A m H. apply dT_TIE_PT, KG_T, H. Qed.

 
 
 
Definition keeps_tie_api_stmt (k : N) : Prop := GzTieD.keeps_tie PT (ZArmsGen.z_stepD_allP k).

Lemma keeps_tie_0 : keeps_tie_api_stmt 0. Proof. apply KG_PT, KG_op0. Qed.
Lemma keeps_tie_1 : keeps_tie_api_stmt 1. Proof. apply KG_PT, KG_op1. Qed.
Lemma keeps_tie_2 : keeps_tie_api_stmt 2. Proof. apply KG_PT, KG_op2. Qed.
Lemma keeps_tie_3 : keeps_tie_api_stmt 3. Proof. apply KG_PT, KG_op3. Qed.
Lemma keeps_tie_4 : keeps_tie_api_stmt 4. Proof. apply KG_PT, KG_op4. Qed.
Lemma keeps_tie_5 : keeps_tie_api_stmt 5. Proof. apply KG_PT, KG_op5. Qed.
Lemma keeps_tie_6 : keeps_tie_api_stmt 6. Proof. apply KG_PT, KG_op6. Qed.
Lemma keeps_tie_7 : keeps_tie_api_stmt 7. Proof. apply KG_PT, KG_op7. Qed.
Lemma keeps_tie_8 : keeps_tie_api_stmt 8. Proof. apply KG_PT, KG_op8. Qed.
Lemma keeps_tie_9 : keeps_tie_api_stmt 9. Proof. apply KG_PT, KG_op9. Qed.
Lemma keeps_tie_10 : keeps_tie_api_stmt 10. Proof. apply KG_PT, KG_op10. Qed.
Lemma keeps_tie_11 : keeps_tie_api_stmt 11. Proof. apply KG_PT, KG_op11. Qed.
Lemma keeps_tie_12 : keeps_tie_api_stmt 12. Proof. apply KG_PT, KG_op12. Qed.
Lemma keeps_tie_13 : keeps_tie_api_stmt 13. Proof. apply KG_PT, KG_op13. Qed.
Lemma keeps_tie_14 : keeps_tie_api_stmt 14. Proof. apply KG_PT, KG_op14. Qed.
Lemma keeps_tie_15 : keeps_tie_api_stmt 15. Proof. apply KG_PT, KG_op15. Qed.
Lemma keeps_tie_16 : keeps_tie_api_stmt 16. Proof. apply KG_PT, KG_op16. Qed.
Lemma keeps_tie_17 : keeps_tie_api_stmt 17. Proof. apply KG_PT, KG_op17. Qed.
Lemma keeps_tie_18 : keeps_tie_api_stmt 18. Proof. apply KG_PT, KG_op18. Qed.
Lemma keeps_tie_19 : keeps_tie_api_stmt 19. Proof. apply KG_PT, KG_op19. Qed.
Lemma keeps_tie_20 : keeps_tie_api_stmt 20. Proof. apply KG_PT, KG_op20. Qed.
Lemma keeps_tie_21 : keeps_tie_api_stmt 21. Proof. apply KG_PT, KG_op21. Qed.
Lemma keeps_tie_22 : keeps_tie_api_stmt 22. Proof. apply KG_PT, KG_op22. Qed.
Lemma keeps_tie_23 : keeps_tie_api_stmt 23. Proof. apply KG_PT, KG_op23. Qed.
Lemma keeps_tie_24 : keeps_tie_api_stmt 24. Proof. apply KG_PT, KG_op24. Qed.
Lemma keeps_tie_25 : keeps_tie_api_stmt 25. Proof. apply KG_PT, KG_op25. Qed.
Lemma keeps_tie_26 : keeps_tie_api_stmt 26. Proof. apply KG_PT, KG_op26. Qed.
Lemma keeps_tie_27 : keeps_tie_api_stmt 27. Proof. apply KG_PT, KG_op27. Qed.

 
 
 
 
Ltac kg_sys :=
  repeat lazymatch goal with
         | |- KG (DslPrimD.modify (fun d => sd_h d (DslZlibS.forget_fd _ (d_h d)))) =>
             unfold DslZlibS.forget_fd, DslPrimD.modify; apply KG_modify_forget
         | |- KG (DslPrimD.modify (fun d => sd_h d (DslZlibS.forget_slot _ (d_h d)))) =>
             unfold DslZlibS.forget_slot, DslPrimD.modify; apply (KG_modify_set _ (fun _ => h_empty));
             intros _; exact ZtInvGzU.gz_slot_mode_ok_empty
         | |- KG (GzCloseArmS.gzc_call _ _ _ _) => unfold GzCloseArmS.gzc_call
         | _ => kg_step
         end.

Lemma KG_sys28 : KG (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps).
Proof. unfold SysArmsS.op_sys_plan. kg_sys. Qed.
Lemma KG_sys29 : KG (@SysArmsS.op_file_set PState bptr ps_so set_so_ps).
Proof. unfold SysArmsS.op_file_set. kg_sys. Qed.
Lemma KG_sys30 : KG (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. unfold SysArmsS.op_file_get. kg_sys. Qed.
Lemma KG_sys31 : KG (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps).
Proof. unfold SysArmsS.op_file_unlink. kg_sys. Qed.
Lemma KG_sys32 : KG (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps).
Proof. unfold SysArmsS.op_sys_stat. kg_sys. Qed.
Lemma KG_sys33 : KG (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. unfold SysArmsS.op_fd_open. kg_sys. Qed.
Lemma KG_sys34 : KG (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps).
Proof. unfold SysArmsS.op_fd_close. kg_sys. Qed.
Lemma KG_gz58 : KG (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. unfold GzCloseArmS.op_gz_close. kg_sys. Qed.

Definition keeps_tie_28_stmt : Prop := GzTieD.keeps_tie PT (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps).
Definition keeps_tie_29_stmt : Prop := GzTieD.keeps_tie PT (@SysArmsS.op_file_set PState bptr ps_so set_so_ps).
Definition keeps_tie_30_stmt : Prop := GzTieD.keeps_tie PT (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_31_stmt : Prop := GzTieD.keeps_tie PT (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps).
Definition keeps_tie_32_stmt : Prop := GzTieD.keeps_tie PT (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps).
Definition keeps_tie_33_stmt : Prop := GzTieD.keeps_tie PT (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_34_stmt : Prop := GzTieD.keeps_tie PT (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps).
Definition keeps_tie_58_stmt : Prop := GzTieD.keeps_tie PT (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma keeps_tie_28 : keeps_tie_28_stmt. Proof. apply KG_PT, KG_sys28. Qed.
Lemma keeps_tie_29 : keeps_tie_29_stmt. Proof. apply KG_PT, KG_sys29. Qed.
Lemma keeps_tie_30 : keeps_tie_30_stmt. Proof. apply KG_PT, KG_sys30. Qed.
Lemma keeps_tie_31 : keeps_tie_31_stmt. Proof. apply KG_PT, KG_sys31. Qed.
Lemma keeps_tie_32 : keeps_tie_32_stmt. Proof. apply KG_PT, KG_sys32. Qed.
Lemma keeps_tie_33 : keeps_tie_33_stmt. Proof. apply KG_PT, KG_sys33. Qed.
Lemma keeps_tie_34 : keeps_tie_34_stmt. Proof. apply KG_PT, KG_sys34. Qed.
Lemma keeps_tie_58 : keeps_tie_58_stmt. Proof. apply KG_PT, KG_gz58. Qed.
