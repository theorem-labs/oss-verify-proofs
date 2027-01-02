(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure ZArmsD DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma dT_keepsS : forall {A} (P : DS -> Prop) (m : MDP A), dT P m (fun _ d => dinv d) -> keeps_dinv P m.
Proof. intros A P m H. exact H. Qed.

 
 
 
Definition ad_step_31_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps).

Lemma ad_step_31 : ad_step_31_stmt.
Proof.
  unfold ad_step_31_stmt. apply dT_keepsS. apply dT_at. intros d0 (D & R & P).
  pose proof (DPRE_okg d0 P) as O. pose proof (W_start d0 D O R) as W0.
  unfold SysArmsS.op_file_unlink.
  eapply (stepW_at _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ W0 ltac:(lia) (tget_J d0 D O)).
  intros t d1 Et W1. subst t. cbv beta.
  destruct (SysState.sysm_unlink (zt_sys (d_t d0))) as [r s'].
  eapply (stepW _ _ 0 (0 + 0) d0 d1 _ _ W1 ltac:(lia) (tput_J _)).
  intros [] d2 _ W2.
  unfold DslZlibDS.znote. eapply (noteW _ _ (0 + 0 + 0) d0 d2 _ W2); [unfold ARM_TICKS_MAX; lia|].
  intros d3 W3. exact (retW _ _ d0 d3 W3).
Qed.

 
 
 
Definition ad_step_32_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps).

Lemma ad_step_32 : ad_step_32_stmt.
Proof.
  unfold ad_step_32_stmt. apply dT_keepsS. apply dT_at. intros d0 (D & R & P).
  pose proof (DPRE_okg d0 P) as O. pose proof (W_start d0 D O R) as W0.
  unfold SysArmsS.op_sys_stat.
  eapply (stepW_at _ _ 0 0 d0 d0 (fun t => t = d_t d0) _ W0 ltac:(lia) (tget_J d0 D O)).
  intros t d1 Et W1. subst t. cbv beta zeta.
  unfold DslZlibDS.znote. eapply (noteW _ _ (0 + 0) d0 d1 _ W1); [unfold ARM_TICKS_MAX; lia|].
  intros d2 W2. exact (retW _ _ d0 d2 W2).
Qed.

 
 
 
Definition ad_step_28_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps).

Lemma ad_step_28 : ad_step_28_stmt.
Proof.
  unfold ad_step_28_stmt. apply dT_keepsS. apply dT_at. intros d0 (D & R & P).
  pose proof (DPRE_okg d0 P) as O. pose proof (W_start d0 D O R) as W0.
  unfold SysArmsS.op_sys_plan.
  eapply (stepW _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (choice_J 7)). intros k d1 _ W1.
  eapply (stepW _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (take_J _)). intros e d2 _ W2.
  pose proof W2 as ((D2 & O2 & _) & _).
  eapply (stepW_at _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ W2 ltac:(lia) (tget_J d2 D2 O2)).
  intros t d3 Et W3. subst t. cbv beta.
  eapply (stepW _ _ 0 _ d0 d3 _ _ W3 ltac:(lia) (tput_J _)). intros [] d4 _ W4.
  unfold DslZlibDS.zreport, dsl_report. eapply (noteW _ _ _ d0 d4 _ W4); [unfold ARM_TICKS_MAX; lia|].
  intros d5 W5. exact (retW _ _ d0 d5 W5).
Qed.

 
 
 
Definition ad_step_29_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_file_set PState bptr ps_so set_so_ps).

Lemma ad_step_29 : ad_step_29_stmt.
Proof.
  unfold ad_step_29_stmt. apply dT_keepsS. apply dT_at. intros d0 (D & R & P).
  pose proof (DPRE_okg d0 P) as O. pose proof (W_start d0 D O R) as W0.
  unfold SysArmsS.op_file_set.
  eapply (stepW _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (choice_J 4)). intros src d1 _ W1.
  eapply (dT_bind _ _ _ (fun _ d2 => W 0 d0 d2)).
  - destruct (src =? 0)%N; [| destruct (src =? 1)%N].
    + eapply (stepW _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (take_J _)). intros e d2 _ W2.
      apply dT_ret. intros d ->. exact W2.
    + eapply (stepW _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (bounded_J _)). intros n d2 _ W2.
      destruct (n =? 0)%N.
      * apply dT_ret. intros d ->. exact W2.
      * eapply (stepW _ _ 0 _ d0 d2 _ _ W2 ltac:(lia) (fill_J _)). intros bs d3 _ W3.
        apply dT_ret. intros d ->. exact W3.
    + eapply (stepW _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (hget_J _)). intros w d2 _ W2.
      apply dT_ret. intros d ->. exact W2.
  - intros po. apply dT_at. intros d2 W2. destruct po as [p|]; [| exact (retW _ _ d0 d2 W2)].
    pose proof W2 as ((D2 & O2 & _) & _).
    eapply (stepW_at _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ W2 ltac:(lia) (tget_J d2 D2 O2)).
    intros t d3 Et W3. subst t. cbv beta.
    destruct (SysState.sysm_file_set (zt_sys (d_t d2)) p (Z.of_nat (length p)) false) as [r s'].
    eapply (stepW _ _ 0 _ d0 d3 _ _ W3 ltac:(lia) (tput_J _)). intros [] d4 _ W4.
    destruct (negb (r =? 0)); [exact (retW _ _ d0 d4 W4)|].
    unfold DslZlibDS.znote. eapply (noteW _ _ _ d0 d4 _ W4); [unfold ARM_TICKS_MAX; lia|].
    intros d5 W5. exact (retW _ _ d0 d5 W5).
Qed.

 
 
 
 
Lemma forget_first_casesS : forall kind same (hs : list (handle zobj)),
  DslZlibS.forget_first kind same hs = hs \/ exists i : N, DslZlibS.forget_first kind same hs = set_nthN i hs h_empty.
Proof.
  intros kind same. induction hs as [|e r IH]; [left; reflexivity|].
  cbn [DslZlibS.forget_first].
  destruct ((h_kind e =? kind) && match h_p e with Some o => same o | None => false end).
  - right. exists 0%N. reflexivity.
  - destruct IH as [E | (i & E)]; rewrite E.
    + left; reflexivity.
    + right. exists (N.succ i). cbn [set_nthN].
      replace (N.succ i =? 0)%N with false by (symmetry; apply N.eqb_neq; lia). rewrite N.pred_succ. reflexivity.
Qed.

 
Lemma forget_fdW : forall k (d0 d : DS) fd, W k d0 d -> W k d0 (sd_h d (DslZlibS.forget_fd fd (d_h d))).
Proof.
  intros k d0 d fd ((D & O & F) & R & K). unfold DslZlibS.forget_fd.
  destruct (forget_first_casesS K_FD (DslZlibS.same_fd fd) (d_h d)) as [E | (i & E)]; rewrite E.
  - assert (Ed : sd_h d (d_h d) = d) by (destruct d; reflexivity). rewrite Ed.
    split; [split; [exact D| split; [exact O| exact F]]| split; [exact R| exact K]].
  - split; [split; [| split]| split; [exact R| exact K]].
    + exact (SpinePure.dinv_clear_slot d i D).
    + apply OKG_set; [exact O| cbn; intros g Eg; discriminate Eg].
    + apply mf_set_h; [exact F| exact K].
Qed.

Definition ad_step_34_stmt : Prop :=
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps).

Lemma ad_step_34 : ad_step_34_stmt.
Proof.
  unfold ad_step_34_stmt. apply dT_keepsS. apply dT_at. intros d0 (D & R & P).
  pose proof (DPRE_okg d0 P) as O. pose proof (W_start d0 D O R) as W0.
  unfold SysArmsS.op_fd_close.
  eapply (stepW _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (hget_J _)). intros w d1 _ W1.
  destruct w as [[slot e]|]; [destruct (h_p e) as [o|]|]; cbv zeta; [| exact (retW _ _ d0 d1 W1)| exact (retW _ _ d0 d1 W1)].
  pose proof W1 as ((D1 & O1 & _) & _).
  eapply (stepW_at _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ W1 ltac:(lia) (tget_J d1 D1 O1)).
  intros t d2 Et W2. subst t. cbv beta.
  destruct (SysState.sysm_close (zt_sys (d_t d1)) 0 (h_n e)) as [[r e'] s'].
  eapply (stepW _ _ 0 _ d0 d2 _ _ W2 ltac:(lia) (tput_J _)). intros [] d3 _ W3. cbv zeta.
  apply dT_modify_bind. cbv beta.
  pose proof (forget_fdW _ d0 d3 (match o with ZO_fd x => x | _ => h_n e end) W3) as W4.
  unfold DslZlibDS.znote. eapply (noteW _ _ _ d0 _ _ W4); [unfold ARM_TICKS_MAX; lia|].
  intros d5 W5. exact (retW _ _ d0 d5 W5).
Qed.

 
 
 
 
Lemma keep_capW : forall kind cap p k (d0 d1 : DS), KGZ_J -> W k d0 d1 -> k + GZCLOSE_TICKS_S <= ARM_TICKS_MAX ->
  1 <= kind <= 64 -> (kind = K_RAW \/ kind = K_ZBUF) -> Z.of_N cap < 2^64 ->
  dT (fun d => d = d1) (@ZArmsD.keep_capD PState bptr raw_malloc raw_free kind cap p)
     (fun _ d => W (k + GZCLOSE_TICKS_S) d0 d).
Proof.
  intros kind cap p k d0 d1 KG W1 Hk Hkind Hk2 Hcap. unfold ZArmsD.keep_capD, DslPrimD.ret.
  assert (HG0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  destruct p as [|x p']; [apply dT_ret; intros d ->; eapply W_mono; [exact W1| lia]|]. cbv zeta.
  eapply (stepW _ _ 0 k d0 d1 _ _ W1 ltac:(lia) (dup_J _ _)). intros q d2 Hq W2.
  destruct q as [bs|]; [| apply dT_ret; intros d ->; eapply W_mono; [exact W2| lia]].
  assert (Hbs : Forall (fun b => 0 <= b < 256) bs).
  { rewrite (Hq bs eq_refl), repeatN_repeat. apply Forall_app. split; [apply DslPrimD.map_byte_of_bytes| constructor]. }
  eapply (hputW _ _ _ _ (k + 0) d0 d2 _ KG W2 ltac:(lia) Hkind).
  - assert (HL : (length bs <= N.to_nat cap)%nat).
    { rewrite (Hq bs eq_refl), repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r, length_map. apply length_ltakeN_le. }
    apply Nat2Z.inj_le in HL. rewrite N_nat_Z in HL. rewrite lengthN_length, nat_N_Z. lia.
  - intros bs' [E|E]; cbn [h_p] in E; unfold obj_of_kind in E; destruct (_ =? K_ZBUF); inversion E; subst; exact Hbs.
  - intros g E. unfold obj_of_kind in E. destruct (_ =? K_ZBUF); discriminate E.
  - intros slot d3 W3. apply dT_ret. intros d ->. eapply W_mono; [exact W3| lia].
Qed.

Definition ad_step_30_stmt : Prop :=
  GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma ad_step_30 : ad_step_30_stmt.
Proof.
  unfold ad_step_30_stmt. intros RUN. pose proof (DinvKeepGz.KGZ_J_of_run RUN) as KG.
  apply dT_keepsS. apply dT_at. intros d0 (D & R & P).
  pose proof (DPRE_okg d0 P) as O. pose proof (W_start d0 D O R) as W0.
  unfold SysArmsS.op_file_get.
  eapply (stepW _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (choice_J 2)). intros c d1 _ W1. cbv zeta.
  pose proof W1 as ((D1 & O1 & _) & _).
  eapply (stepW_at _ _ 0 _ d0 d1 (fun t => t = d_t d1) _ W1 ltac:(lia) (tget_J d1 D1 O1)).
  intros t d2 Et W2. subst t. cbv beta zeta.
  match goal with |- context [SysState.sysm_file_get ?s ?n ?b] => destruct (SysState.sysm_file_get s n b) as [r bs] end.
  unfold DslZlibDS.znote. eapply (noteW _ _ _ d0 d2 _ W2); [unfold ARM_TICKS_MAX; lia|]. intros d3 W3.
  unfold DslZlibDS.zreport, dsl_report. eapply (noteW _ _ _ d0 d3 _ W3); [unfold ARM_TICKS_MAX; lia|]. intros d4 W4.
  eapply dT_bind.
  { eapply (keep_capW _ _ _ _ d0 d4 KG W4).
    - unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia.
    - destruct (c =? 0)%N; cbv; split; discriminate.
    - destruct (c =? 0)%N; [left| right]; reflexivity.
    - vm_compute; reflexivity. }
  intros u. apply dT_at. intros d5 W5. exact (retW _ _ d0 d5 W5).
Qed.

 
 
 
 
Lemma first_freeS_range : forall (l : list SysState.desc) i0 i,
  SysState.first_free l i0 = Some i -> i0 <= i < i0 + Z.of_nat (length l).
Proof.
  induction l as [|x r IH]; intros i0 i E; cbn [SysState.first_free] in E; [discriminate E|].
  destruct (SysState.d_used x =? 0); [injection E as <-; cbn [length]; lia|].
  apply IH in E. cbn [length]. lia.
Qed.

Lemma first_free_firstnS : forall n (l : list SysState.desc) i,
  SysState.first_free (firstn n l) 0 = Some i -> 0 <= i < Z.of_nat n.
Proof.
  intros n l i E. apply first_freeS_range in E. pose proof (firstn_le_length n l) as HL. lia.
Qed.

 
Lemma sysm_open_fd_lt : forall s e flags r e' s', SysState.sysm_open s e flags = (r, e', s') -> r < 2^64.
Proof.
  intros s e flags r e' s'. unfold SysState.sysm_open, SysState.open_commit. cbv zeta.
  destruct (negb (SysState.open_check s flags =? 0)).
  { intros E. injection E as <- _ _. lia. }
  match goal with |- context [SysState.first_free ?l 0] => destruct (SysState.first_free l 0) as [i|] eqn:EF end.
  - intros E. cbv beta iota in E. injection E as <- _ _.
    apply first_free_firstnS in EF. rewrite Z2Nat.id in EF by (unfold SysState.NFD; lia).
    unfold SysState.FD_BASE, SysState.NFD in *. lia.
  - intros E. cbv beta iota in E. injection E as <- _ _. lia.
Qed.

Definition ad_step_33_stmt : Prop :=
  GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).

Lemma ad_step_33 : ad_step_33_stmt.
Proof.
  unfold ad_step_33_stmt. intros RUN. pose proof (DinvKeepGz.KGZ_J_of_run RUN) as KG.
  apply dT_keepsS. apply dT_at. intros d0 (D & R & P).
  pose proof (DPRE_okg d0 P) as O. pose proof (W_start d0 D O R) as W0.
  unfold SysArmsS.op_fd_open.
  eapply (stepW _ _ 0 _ d0 d0 _ _ W0 ltac:(lia) (choice_J 3)). intros acc d1 _ W1.
  eapply (stepW _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) u8_J). intros b d2 _ W2. cbv zeta.
  pose proof W2 as ((D2 & O2 & _) & _).
  eapply (stepW_at _ _ 0 _ d0 d2 (fun t => t = d_t d2) _ W2 ltac:(lia) (tget_J d2 D2 O2)).
  intros t d3 Et W3. subst t. cbv beta.
  match goal with |- context [SysState.sysm_open ?s ?e ?f] => destruct (SysState.sysm_open s e f) as [[r e'] s'] eqn:EO end.
  eapply (stepW _ _ 0 _ d0 d3 _ _ W3 ltac:(lia) (tput_J _)). intros [] d4 _ W4. cbv zeta.
  unfold DslZlibDS.znote. eapply (noteW _ _ _ d0 d4 _ W4); [unfold ARM_TICKS_MAX; lia|]. intros d5 W5.
  destruct (r <? 0) eqn:Er; [exact (retW _ _ d0 d5 W5)|].
  apply Z.ltb_ge in Er. pose proof (sysm_open_fd_lt _ _ _ _ _ _ EO) as Hr.
  eapply (hputW _ _ _ _ _ d0 d5 _ KG W5).
  - unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia.
  - cbv; split; discriminate.
  - lia.
  - intros bs' [E|E]; cbn [h_p] in E; discriminate E.
  - intros g E. discriminate E.
  - intros slot d6 W6. exact (retW _ _ d0 d6 W6).
Qed.
