(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.
Import ListNotations.
Open Scope Z_scope.

Section GzDinitSim.
  Variable garb : Z -> Z -> Z.
  Variable s0 : SysState.sysS.
  Variable e0 : Z.

  

  Definition dsim_rel (gs : ZHooksS.zgS) (gz : ZHooksD.zghost) : Prop :=
    ZHooksS.gs_tick gs = ZHooksD.zg_tick gz /\ ZHooksS.gs_sched32 gs = ZHooksD.zg_sched32 gz
    /\ ZHooksS.gs_cfg gs = ZHooksD.zg_cfg gz /\ ZHooksS.gs_log gs = ZHooksD.zg_log gz
    /\ ZHooksS.gs_sys gs = s0
    /\ ZHooksS.gs_errno gs = (if ZHooksS.has_deny (ZHooksD.zg_log gz) then DslZlibS.ENOMEM else e0).

   
  Definition dsimT {A} (mS : ZIface.SM ZHooksS.zgS A) (mD : ZIface.SM ZHooksD.zghost A) : Prop :=
    forall gs gz, dsim_rel gs gz -> exists a gs' gz',
      mS gs = Prog.MRet (a, gs') /\ mD gz = Prog.MRet (a, gz') /\ dsim_rel gs' gz'.

  Lemma dsim_ret : forall {A} (a : A), dsimT (ZIface.sret a) (ZIface.sret a).
  Proof. intros A a gs gz R. exists a, gs, gz. split; [reflexivity|]. split; [reflexivity| exact R]. Qed.

  Lemma dsim_bind : forall {A B} (mS : ZIface.SM ZHooksS.zgS A) (mD : ZIface.SM ZHooksD.zghost A)
      (fS : A -> ZIface.SM ZHooksS.zgS B) (fD : A -> ZIface.SM ZHooksD.zghost B),
    dsimT mS mD -> (forall x, dsimT (fS x) (fD x)) -> dsimT (ZIface.sbind mS fS) (ZIface.sbind mD fD).
  Proof.
    intros A B mS mD fS fD H1 H2 gs gz R. destruct (H1 gs gz R) as (x & gs1 & gz1 & E1 & E2 & R1).
    destruct (H2 x gs1 gz1 R1) as (a & gs2 & gz2 & F1 & F2 & R2).
    exists a, gs2, gz2. unfold ZIface.sbind. rewrite E1, E2. cbn. split; [exact F1|]. split; [exact F2| exact R2].
  Qed.

  Lemma dsim_zalloc : forall items size,
    dsimT (ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) items size)
          (ZIface.zalloc (ZHooksD.hooksD ZHooksD.req_zc garb) items size).
  Proof.
    intros items size gs gz (Ht & Hs & Hc & Hl & Hsy & He).
    unfold ZHooksS.hooksS, ZHooksD.hooksD, ZHooksS.tramp_alloc. cbv beta iota zeta. cbn [ZIface.zalloc ZHooksS.gh_z].
    rewrite Ht, Hs, Hc.
    match goal with |- context [if ?c then _ else _] => destruct c eqn:EA end.
    - eexists _, _, _. split; [reflexivity|]. split; [reflexivity|].
      unfold ZHooksS.gs_with. cbn. rewrite Hs, Hc, Hl. repeat split.
      all: first [reflexivity | exact Hsy | exact He].
    - eexists _, _, _. split; [reflexivity|]. split; [reflexivity|].
      unfold ZHooksS.gs_with. cbn. rewrite Hs, Hc, Hl. repeat split.
      all: first [reflexivity | exact Hsy | exact He].
  Qed.

  Lemma dsim_zfree : forall b,
    dsimT (ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b) (ZIface.zfree (ZHooksD.hooksD ZHooksD.req_zc garb) b).
  Proof.
    intros b gs gz (Ht & Hs & Hc & Hl & Hsy & He).
    unfold ZHooksS.hooksS, ZHooksD.hooksD, ZHooksS.tramp_free. cbv beta iota zeta. cbn [ZIface.zfree ZHooksS.gh_z].
    eexists _, _, _. split; [reflexivity|]. split; [reflexivity|].
    unfold ZHooksS.gs_with. cbn. rewrite Ht, Hs, Hc, Hl. repeat split.
    all: first [reflexivity | exact Hsy | exact He].
  Qed.

  Lemma dsim_try_free : forall o,
    dsimT (Deflate.try_free (ZHooksS.gh_z (ZHooksS.hooksS garb)) o) (Deflate.try_free (ZHooksD.hooksD ZHooksD.req_zc garb) o).
  Proof. intros [b|]; [apply dsim_zfree| apply dsim_ret]. Qed.

  Lemma dsim_end : forall s,
    dsimT (Deflate.deflateEnd_core (ZHooksS.gh_z (ZHooksS.hooksS garb)) s)
          (Deflate.deflateEnd_core (ZHooksD.hooksD ZHooksD.req_zc garb) s).
  Proof.
    intros s. unfold Deflate.deflateEnd_core. cbv zeta.
    repeat (apply dsim_bind; [first [apply dsim_try_free| apply dsim_zfree]| intros _]).
    apply dsim_ret.
  Qed.

  Lemma dsim_dinit14 : forall zc level method windowBits memLevel strategy,
    dsimT (Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) zc level method windowBits memLevel strategy)
          (Api14.deflateInit2_14_m (ZHooksD.hooksD ZHooksD.req_zc garb) zc level method windowBits memLevel strategy).
  Proof.
    intros zc level method windowBits memLevel strategy. unfold Api14.deflateInit2_14_m.
    match goal with |- context [if ?c then _ else _] => destruct c end; [apply dsim_ret|].
    unfold Api14.dinit14_body. apply dsim_bind; [apply dsim_zalloc|]. intros [[b0 i0]|]; [| apply dsim_ret].
    unfold Api14.dinit14_k1. apply dsim_bind; [apply dsim_zalloc|]. intros rw.
    unfold Api14.dinit14_k2. apply dsim_bind; [apply dsim_zalloc|]. intros rp.
    unfold Api14.dinit14_k3. apply dsim_bind; [apply dsim_zalloc|]. intros rh.
    unfold Api14.dinit14_k4. apply dsim_bind; [apply dsim_zalloc|]. intros rb.
    unfold Api14.dinit14_k5.
    repeat match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end;
      try (apply dsim_bind; [apply dsim_end| intros _; apply dsim_ret]).
    match goal with |- context [let '(_, _) := ?p in _] => destruct p end. apply dsim_ret.
  Qed.
End GzDinitSim.



Section GzDinitLift.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).

  Lemma dinit_lift_bridge : forall (segs : list Segment) (zc : ZIface.ZCall) (level strategy : Z) (d : DS) (s : St)
      (Q : (option DeflateState.deflate_state * ZIface.ZRet) * DS -> St -> machine_state -> Prop) (ms : machine_state),
    implM segs (ZHooksS.zliftZC dmalloc dfree ZHooksD.req_zc ZHooksD.G0
                  (fun hk => Deflate.deflateInit2_m hk zc level ZIface.Z_DEFLATED 31 8 strategy) d) s Q ms ->
    implM segs (ZHooksS.zliftS dmalloc dfree ZHooksD.G0
                  (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level 8 31 8 strategy) d) s Q ms.
  Proof.
    intros segs zc level strategy d s Q ms H.
    assert (R0 : dsim_rel (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (ZHooksS.gs0 d)
                   (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) [])).
    { unfold ZHooksS.gs0. cbn. repeat split. }
    destruct (dsim_dinit14 ZHooksD.G0 _ _ zc level 8 31 8 strategy _ _ R0) as (a & gs' & gz' & ES & ED & R').
    assert (ED' : Deflate.deflateInit2_m (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) zc level ZIface.Z_DEFLATED 31 8 strategy
                    (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, gz')).
    { rewrite <- ZLogCompress.deflateInit2_14_G0. exact ED. }
    apply (proj1 (ZHooksSFacts.zliftZC_unfold dmalloc dfree segs _ _ _ _ d a gz' s Q ms ED')) in H.
    unfold ZHooksS.zliftS. apply (ZcLift.implMD_get_l segs). cbv beta. rewrite ES. cbv beta iota.
    destruct R' as (Ht & Hs & Hc & Hl & Hsy & He). rewrite Hl.
    eapply (ZcLift.implMD_bind_contP segs (fun _ d' => DState.d_t d' = DState.d_t d));
      [apply ZHooksSFacts.replayD_leaves_t| exact H|].
    intros [] d' s' ms' Et HZ. cbv beta in HZ |- *.
    apply (ZcLift.implMD_modify_r segs) in HZ. apply (ZcLift.implMD_modify_l segs). cbv beta in HZ |- *.
    rewrite He, Ht, Hsy. rewrite <- Et.
    destruct (ZHooksS.has_deny (ZHooksD.zg_log gz')).
    - apply (ZcLift.implMD_modify_r segs) in HZ. cbv beta in HZ.
      destruct d'. match goal with t : DslZlibS.zt |- _ => destruct t end. exact HZ.
    - destruct d'. match goal with t : DslZlibS.zt |- _ => destruct t end. exact HZ.
  Qed.

   
  Lemma implM_mret_mono : forall {A} (segs : list Segment) (a : A) (s : St) (Q Q' : A -> St -> machine_state -> Prop)
      (ms : machine_state),
    implM segs (Monad.mret a) s Q ms -> (forall ms', Q a s ms' -> Q' a s ms') -> implM segs (Monad.mret a) s Q' ms.
  Proof.
    intros A segs a s Q Q' ms H HQ. unfold implM, Monad.mret in *. cbn in *.
    eapply Exec.evt_mono; [exact H|]. exact HQ.
  Qed.

  

  Lemma dinit_lift_bridgeV : forall (segs : list Segment) (zc : ZIface.ZCall) (level strategy : Z) (d : DS) (s : St)
      (Q Q' : (option DeflateState.deflate_state * ZIface.ZRet) * DS -> St -> machine_state -> Prop) (ms : machine_state)
      (a : option DeflateState.deflate_state * ZIface.ZRet) (gz' : ZHooksD.zghost),
    Deflate.deflateInit2_m (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) zc level ZIface.Z_DEFLATED 31 8 strategy
      (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a, gz') ->
    (forall (d' : DS) (s' : St) (ms' : machine_state), Q (a, d') s' ms' -> Q' (a, d') s' ms') ->
    implM segs (ZHooksS.zliftZC dmalloc dfree ZHooksD.req_zc ZHooksD.G0
                  (fun hk => Deflate.deflateInit2_m hk zc level ZIface.Z_DEFLATED 31 8 strategy) d) s Q ms ->
    implM segs (ZHooksS.zliftS dmalloc dfree ZHooksD.G0
                  (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level 8 31 8 strategy) d) s Q' ms.
  Proof.
    intros segs zc level strategy d s Q Q' ms a gz' ED HQ H.
    assert (R0 : dsim_rel (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (ZHooksS.gs0 d)
                   (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) [])).
    { unfold ZHooksS.gs0. cbn. repeat split. }
    destruct (dsim_dinit14 ZHooksD.G0 _ _ zc level 8 31 8 strategy _ _ R0) as (a1 & gs' & gz1 & ES & ED1 & R').
    assert (ED2 : Deflate.deflateInit2_m (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) zc level ZIface.Z_DEFLATED 31 8 strategy
                    (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet (a1, gz1)).
    { rewrite <- ZLogCompress.deflateInit2_14_G0. exact ED1. }
    rewrite ED in ED2. injection ED2 as Ea Eg. subst a1 gz1.
    apply (proj1 (ZHooksSFacts.zliftZC_unfold dmalloc dfree segs _ _ _ _ d a gz' s Q ms ED)) in H.
    unfold ZHooksS.zliftS. apply (ZcLift.implMD_get_l segs). cbv beta. rewrite ES. cbv beta iota.
    destruct R' as (Ht & Hs & Hc & Hl & Hsy & He). rewrite Hl.
    eapply (ZcLift.implMD_bind_contP segs (fun _ d' => DState.d_t d' = DState.d_t d));
      [apply ZHooksSFacts.replayD_leaves_t| exact H|].
    intros [] d' s' ms' Et HZ. cbv beta in HZ |- *.
    apply (ZcLift.implMD_modify_r segs) in HZ. apply (ZcLift.implMD_modify_l segs). cbv beta in HZ |- *.
    rewrite He, Ht, Hsy. rewrite <- Et.
    destruct (ZHooksS.has_deny (ZHooksD.zg_log gz')).
    - apply (ZcLift.implMD_modify_r segs) in HZ. cbv beta in HZ.
      destruct d'. match goal with t : DslZlibS.zt |- _ => destruct t end.
      unfold DslMonad.retD in HZ |- *. eapply implM_mret_mono; [exact HZ|]. intros ms1 HQ1. apply HQ. exact HQ1.
    - destruct d'. match goal with t : DslZlibS.zt |- _ => destruct t end.
      unfold DslMonad.retD in HZ |- *. eapply implM_mret_mono; [exact HZ|]. intros ms1 HQ1. apply HQ. exact HQ1.
  Qed.
End GzDinitLift.
