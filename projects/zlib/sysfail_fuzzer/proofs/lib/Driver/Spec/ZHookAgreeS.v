(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState GzHeader Inflate InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
Import ListNotations.
Local Open Scope Z_scope.

 
 
 



Definition zh_fsim {G1 G2 : Type} (R : G1 -> G2 -> Prop) (h1 : ZIface.zhooks G1) (h2 : ZIface.zhooks G2) : Prop :=
  (forall items size g1 g2 r g1', R g1 g2 -> ZIface.zalloc h1 items size g1 = Prog.MRet (r, g1') ->
     exists g2', ZIface.zalloc h2 items size g2 = Prog.MRet (r, g2') /\ R g1' g2')
  /\ (forall b g1 g2 u g1', R g1 g2 -> ZIface.zfree h1 b g1 = Prog.MRet (u, g1') ->
     exists g2', ZIface.zfree h2 b g2 = Prog.MRet (u, g2') /\ R g1' g2').

 
Definition zh_uniform {A : Type} (mz : forall G : Type, ZIface.zhooks G -> ZIface.SM G A) : Prop :=
  forall (G1 G2 : Type) (R : G1 -> G2 -> Prop) (h1 : ZIface.zhooks G1) (h2 : ZIface.zhooks G2), zh_fsim R h1 h2 ->
    forall g1 g2 a g1', R g1 g2 -> mz G1 h1 g1 = Prog.MRet (a, g1') ->
      exists g2', mz G2 h2 g2 = Prog.MRet (a, g2') /\ R g1' g2'.

 
Definition ZHOOK_AGREE_stmt : Prop :=
  forall (ptr A : Type) (mz : forall G : Type, ZIface.zhooks G -> ZIface.SM G A), zh_uniform mz ->
  forall (garb : Z -> Z -> Z) (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (a : A) (gs : ZHooksS.zgS),
    mz ZHooksS.zgS (ZHooksS.gh_z (ZHooksS.hooksS garb)) (ZHooksS.gs0 d) = Prog.MRet (a, gs) ->
    exists gz : ZHooksD.zghost,
      mz ZHooksD.zghost (ZHooksD.hooksD ZHooksD.req_zc garb)
        (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, gz)
      /\ ZHooksS.gs_log gs = ZHooksD.zg_log gz /\ ZHooksS.gs_tick gs = ZHooksD.zg_tick gz
      /\ ZHooksS.gs_sys gs = DslZlibS.zt_sys (DState.d_t d)
      /\ ZHooksS.gs_errno gs = (if ZHooksS.has_deny (ZHooksD.zg_log gz) then DslZlibS.ENOMEM else DslZlibS.zt_errno (DState.d_t d)).

 
Definition INFL_HM_UNIFORM_stmt : Prop :=
  forall (iv : InflateState.ivariant) (s : InflateState.inflate_state) (zc : ZIface.ZCall) (flush : Z) (hd : GzHeader.gz_header),
    zh_uniform (fun (G : Type) (hk : ZIface.zhooks G) => InflateHead.inflate_hm iv hk s zc flush hd).

 
Definition INFLRUN_stmt : Prop :=
  forall (ptr : Type) (garb : Z -> Z -> Z) (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (ist : InflateState.inflate_state)
         (inb : list Z) (left : Z) (z : ZIface.zstrm) (a : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header)
         (gs : ZHooksS.zgS),
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) ist (ZIface.mkZCall inb left z)
      ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (ZHooksS.gs0 d) = Prog.MRet (a, gs) ->
    exists gz : ZHooksD.zghost,
      InflateHead.inflate_hm InflateState.ivar_16 (ZHooksD.hooksD ZHooksD.req_zc garb) ist (ZIface.mkZCall inb left z)
        ZIface.Z_NO_FLUSH GzHeader.gz_header_zero
        (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, gz)
      /\ ZHooksS.gs_log gs = ZHooksD.zg_log gz /\ ZHooksS.gs_tick gs = ZHooksD.zg_tick gz
      /\ ZHooksS.gs_sys gs = DslZlibS.zt_sys (DState.d_t d)
      /\ ZHooksS.gs_errno gs = (if ZHooksS.has_deny (ZHooksD.zg_log gz) then DslZlibS.ENOMEM else DslZlibS.zt_errno (DState.d_t d)).

 
 
 

 
Definition sm_fsim {G1 G2 A : Type} (R : G1 -> G2 -> Prop) (m1 : ZIface.SM G1 A) (m2 : ZIface.SM G2 A) : Prop :=
  forall g1 g2 a g1', R g1 g2 -> m1 g1 = Prog.MRet (a, g1') -> exists g2', m2 g2 = Prog.MRet (a, g2') /\ R g1' g2'.

Lemma sm_fsim_ret : forall {G1 G2 A : Type} (R : G1 -> G2 -> Prop) (v : A), sm_fsim R (ZIface.sret v) (ZIface.sret v).
Proof.
  intros G1 G2 A R v g1 g2 a g1' HR H. unfold ZIface.sret in *. injection H as <- <-.
  exists g2. split; [reflexivity|exact HR].
Qed.

Lemma sm_fsim_bind : forall {G1 G2 A B : Type} (R : G1 -> G2 -> Prop) (m1 : ZIface.SM G1 A) (m2 : ZIface.SM G2 A)
    (f1 : A -> ZIface.SM G1 B) (f2 : A -> ZIface.SM G2 B),
  sm_fsim R m1 m2 -> (forall x, sm_fsim R (f1 x) (f2 x)) -> sm_fsim R (ZIface.sbind m1 f1) (ZIface.sbind m2 f2).
Proof.
  intros G1 G2 A B R m1 m2 f1 f2 HM HF g1 g2 b g1' HR H. unfold ZIface.sbind in *.
  destruct (m1 g1) as [[x g1m]|bs k|c|k] eqn:E1; cbn in H; [|discriminate H ..].
  destruct (HM g1 g2 x g1m HR E1) as (g2m & E2 & HR2).
  destruct (HF x g1m g2m b g1' HR2 H) as (g2' & E3 & HR3).
  exists g2'. rewrite E2. cbn. split; [exact E3|exact HR3].
Qed.

Lemma sm_fsim_zalloc : forall {G1 G2 : Type} (R : G1 -> G2 -> Prop) (h1 : ZIface.zhooks G1) (h2 : ZIface.zhooks G2) items size,
  zh_fsim R h1 h2 -> sm_fsim R (ZIface.zalloc h1 items size) (ZIface.zalloc h2 items size).
Proof. intros G1 G2 R h1 h2 items size [FA _] g1 g2 r g1' HR H. exact (FA items size g1 g2 r g1' HR H). Qed.

Lemma sm_fsim_zfree : forall {G1 G2 : Type} (R : G1 -> G2 -> Prop) (h1 : ZIface.zhooks G1) (h2 : ZIface.zhooks G2) b,
  zh_fsim R h1 h2 -> sm_fsim R (ZIface.zfree h1 b) (ZIface.zfree h2 b).
Proof. intros G1 G2 R h1 h2 b [_ FF] g1 g2 u g1' HR H. exact (FF b g1 g2 u g1' HR H). Qed.

 
 
 

 
Definition ag_rel {ptr : Type} (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (gs : ZHooksS.zgS) (gz : ZHooksD.zghost)
  : Prop :=
  ZHooksS.gs_tick gs = ZHooksD.zg_tick gz /\ ZHooksS.gs_sched32 gs = ZHooksD.zg_sched32 gz
  /\ ZHooksS.gs_cfg gs = ZHooksD.zg_cfg gz /\ ZHooksS.gs_log gs = ZHooksD.zg_log gz
  /\ ZHooksS.gs_sys gs = DslZlibS.zt_sys (DState.d_t d)
  /\ ZHooksS.gs_errno gs = (if ZHooksS.has_deny (ZHooksD.zg_log gz) then DslZlibS.ENOMEM else DslZlibS.zt_errno (DState.d_t d)).

Lemma ag_fsim : forall (ptr : Type) (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (garb : Z -> Z -> Z),
  zh_fsim (ag_rel d) (ZHooksS.gh_z (ZHooksS.hooksS garb)) (ZHooksD.hooksD ZHooksD.req_zc garb).
Proof.
  intros ptr d garb. split.
  - intros items size [t1 sc1 cf1 sy1 e1 l1] [t2 sc2 cf2 l2] r g1' (T & SC & CF & L & SY & E) H.
    cbn in T, SC, CF, L, SY, E. subst t2 sc2 cf2 l2.
    cbn in H |- *. unfold ZHooksS.tramp_alloc, ZHooksS.gs_with in H. cbn in H.
    lazymatch type of H with
    | (if ?c then _ else _) = _ => destruct c
    end; injection H as <- <-; eexists; (split; [reflexivity|]); unfold ag_rel; cbn;
      repeat split; assumption.
  - intros b [t1 sc1 cf1 sy1 e1 l1] [t2 sc2 cf2 l2] u g1' (T & SC & CF & L & SY & E) H.
    cbn in T, SC, CF, L, SY, E. subst t2 sc2 cf2 l2.
    cbn in H |- *. unfold ZHooksS.tramp_free, ZHooksS.gs_with in H. cbn in H.
    injection H as <- <-. eexists. split; [reflexivity|]. unfold ag_rel; cbn. repeat split; assumption.
Qed.

 
 
 

Theorem zhook_agree : ZHOOK_AGREE_stmt.
Proof.
  intros ptr A mz U garb d a gs H.
  destruct (U _ _ (ag_rel d) _ _ (ag_fsim ptr d garb) (ZHooksS.gs0 d)
              (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) a gs)
    as (gz & H2 & T & SC & CF & L & SY & E).
  - unfold ag_rel, ZHooksS.gs0. cbn. repeat split; reflexivity.
  - exact H.
  - exists gz. split; [exact H2|]. split; [exact L|]. split; [exact T|]. split; [exact SY|exact E].
Qed.

Theorem infl_hm_uniform : INFL_HM_UNIFORM_stmt.
Proof.
  intros iv s zc flush hd G1 G2 R h1 h2 HF.
  change (sm_fsim R (InflateHead.inflate_hm iv h1 s zc flush hd) (InflateHead.inflate_hm iv h2 s zc flush hd)).
  unfold InflateHead.inflate_hm. cbv zeta.
  lazymatch goal with
  | |- sm_fsim _ (if ?c then _ else _) _ => destruct c; [apply sm_fsim_ret|]
  end.
  lazymatch goal with
  | |- context [InflateHead.inf_loop_h ?x ?y ?w] => destruct (InflateHead.inf_loop_h x y w) as [stop [w' hd']]
  end.
  destruct stop; try apply sm_fsim_ret.
  apply sm_fsim_bind; [|intro; apply sm_fsim_ret].
  unfold InflateHead.inf_leave_h. cbv zeta.
  lazymatch goal with
  | |- context [match ?c with pair _ _ => _ end] => destruct c as [s1 c1]
  end.
  apply sm_fsim_bind.
  - lazymatch goal with
    | |- sm_fsim _ (if ?c then _ else _) _ => destruct c; [|apply sm_fsim_ret]
    end.
    unfold Inflate.updatewindow. apply sm_fsim_bind.
    + destruct (InflateState.is_window_blk s1); [apply sm_fsim_ret|].
      apply sm_fsim_bind; [apply sm_fsim_zalloc; exact HF|intro; apply sm_fsim_ret].
    + intros [s2|]; [|apply sm_fsim_ret]. cbv zeta.
      repeat match goal with
             | |- sm_fsim _ (ZIface.sret _) _ => apply sm_fsim_ret
             | |- sm_fsim _ (if ?c then _ else _) _ => destruct c
             end.
  - intros [s2|]; apply sm_fsim_ret.
Qed.

Theorem inflrun : INFLRUN_stmt.
Proof.
  intros ptr garb d ist inb left z a gs H.
  exact (zhook_agree ptr _ (fun (G : Type) (hk : ZIface.zhooks G) =>
           InflateHead.inflate_hm InflateState.ivar_16 hk ist (ZIface.mkZCall inb left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
           (infl_hm_uniform InflateState.ivar_16 ist (ZIface.mkZCall inb left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
           garb d a gs H).
Qed.
