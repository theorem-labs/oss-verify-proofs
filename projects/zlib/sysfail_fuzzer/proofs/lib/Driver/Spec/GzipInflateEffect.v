(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateHead.

Local Open Scope Z_scope.



Definition window_effect (start finish : ZHooksS.zgS) :=
  finish = start \/ exists size,
    let tick := ZHooksS.gs_tick start in
    let next := DslBytes.m32 (tick + 1) in
    finish =
      if DslState.aef_bit (ZHooksS.gs_sched32 start) (DslState.sched_ext (ZHooksS.gs_cfg start)) tick
      then ZHooksS.gs_with start next (ZHooksS.gs_sys start) DslZlibS.ENOMEM
             (ZHooksD.ZD tick :: ZHooksS.gs_log start)
      else ZHooksS.gs_with start next (ZHooksS.gs_sys start) (ZHooksS.gs_errno start)
             (ZHooksD.ZA (Z.to_N tick) size :: ZHooksS.gs_log start).

Local Definition returns {A} (P : ZHooksS.zgS -> Prop) (m : ZIface.SM ZHooksS.zgS A) g :=
  exists a g', m g = Prog.MRet (a, g') /\ P g'.

Local Lemma pure {A} (P : ZHooksS.zgS -> Prop) (a : A) g : P g -> returns P (ZIface.sret a) g.
Proof. intro H. exists a, g. split; [reflexivity|exact H]. Qed.

Local Lemma bind {A B} (P Q : ZHooksS.zgS -> Prop) (m : ZIface.SM ZHooksS.zgS A)
    (k : A -> ZIface.SM ZHooksS.zgS B) g :
  returns P m g -> (forall a g', P g' -> returns Q (k a) g') -> returns Q (ZIface.sbind m k) g.
Proof.
  intros (a & g' & E & H) K. destruct (K a g' H) as (b & g'' & F & Post).
  exists b, g''. unfold ZIface.sbind. rewrite E. split; assumption.
Qed.

Local Lemma advance_neq tick : DslBytes.m32 (tick + 1) <> tick.
Proof.
  rewrite DslBytes.m32_mod, Z.mod_eq by discriminate. unfold DslBytes.two32. lia.
Qed.

Lemma denial {ptr} (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) finish :
  window_effect (ZHooksS.gs0 d) finish ->
  ZHooksS.has_deny (ZHooksS.gs_log finish) =
    if ZHooksS.gs_tick finish =? DState.d_alloc_n d then false
    else DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d).
Proof.
  intros [-> | [size ->]].
  - cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log ZHooksS.has_deny]. now rewrite Z.eqb_refl.
  - cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg].
    destruct (DslState.aef_bit _ _ _);
      cbn [ZHooksS.gs_with ZHooksS.gs_log ZHooksS.has_deny ZHooksS.gs_tick ZHooksS.gs0];
      now rewrite (proj2 (Z.eqb_neq _ _) (advance_neq _)).
Qed.

Local Lemma alloc garb n sz g :
  returns (window_effect g) (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) n sz) g.
Proof.
  unfold returns, window_effect. cbn [ZHooksS.gh_z ZHooksS.hooksS ZIface.zalloc].
  unfold ZHooksS.tramp_alloc. destruct (DslState.aef_bit _ _ _);
    (do 2 eexists; split; [reflexivity|right; exists (ZHooksD.req_zc n sz); reflexivity]).
Qed.

Theorem run iv garb ist zc flush header g :
  returns (window_effect g)
    (InflateHead.inflate_hm iv (ZHooksS.gh_z (ZHooksS.hooksS garb)) ist zc flush header) g.
Proof.
  unfold InflateHead.inflate_hm. cbv zeta.
  lazymatch goal with |- returns _ (if ?c then _ else _) _ => destruct c end.
  { apply pure. left. reflexivity. }
  lazymatch goal with |- context [InflateHead.inf_loop_h ?iv ?flush ?w] =>
    destruct (InflateHead.inf_loop_h iv flush w) as [stop [w' hd']]
  end.
  destruct stop; try (apply pure; left; reflexivity).
  eapply bind with (P := window_effect g); [|intros; apply pure; assumption].
  unfold InflateHead.inf_leave_h. cbv zeta.
  lazymatch goal with |- context [match ?x with pair _ _ => _ end] => destruct x as [s c] end.
  eapply bind with (P := window_effect g); [|intros [s'|] g' H; apply pure; exact H].
  lazymatch goal with |- returns _ (if ?c then _ else _) _ => destruct c end.
  2: { apply pure. left. reflexivity. }
  unfold Inflate.updatewindow. eapply bind with (P := window_effect g).
  - destruct (InflateState.is_window_blk s).
    + apply pure. left. reflexivity.
    + eapply bind with (P := window_effect g); [apply alloc | intros; apply pure; assumption].
  - intros [s'|] g' H; [|apply pure; exact H]. cbv zeta.
    repeat lazymatch goal with
    | |- returns _ (ZIface.sret _) _ => apply pure; exact H
    | |- returns _ (if ?c then _ else _) _ => destruct c
    end.
Qed.

Theorem schedule {ptr} (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) iv garb ist zc flush header :
  exists a ghost,
    InflateHead.inflate_hm iv (ZHooksD.hooksD ZHooksD.req_zc garb) ist zc flush header
      (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) nil) = Prog.MRet (a, ghost) /\
    ZHooksS.has_deny (ZHooksD.zg_log ghost) =
      (if ZHooksD.zg_tick ghost =? DState.d_alloc_n d then false
       else DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d)).
Proof.
  destruct (run iv garb ist zc flush header (ZHooksS.gs0 d)) as (a & gs & runS & effect).
  destruct (ZHookAgreeS.zhook_agree ptr _
    (fun (G : Type) (hk : ZIface.zhooks G) => InflateHead.inflate_hm iv hk ist zc flush header)
    (ZHookAgreeS.infl_hm_uniform iv ist zc flush header) garb d a gs runS)
    as (ghost & runD & log & tick & _).
  exists a, ghost. split; [exact runD|]. rewrite <- log, <- tick. exact (denial d gs effect).
Qed.
