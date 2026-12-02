(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzRunFacts GzCloseM ZHooksS GzCloseEndP GzCompRunPf.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import SysWfSysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation KILLP := (@z_killS PState bptr zkillD_defP zkillD_infP zkillD_gzP).
#[local] Abbreviation GHK := (ZHooksS.gzhooks ZHooksS.zgS).

 
 
 
Lemma TK_of_KB : forall {X} (m : MDP X), DinvKeepS.KB m -> TK m.
Proof.
  intros X m H t. apply dT_at. intros d0 E0.
  eapply dT_conseq; [exact (H (d_blocks d0, d_t d0))| intros d ->; reflexivity|].
  intros a d E. injection E as _ E. rewrite E. exact E0.
Qed.

 


 
Definition gz_wfk {X} (garb : Z -> Z -> Z) (m : GHK -> SM ZHooksS.zgS X) : Prop :=
  forall gh a gh', SysState.sys_wf (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    SysState.sys_wf (ZHooksS.gs_sys gh').

Lemma gz_wfk_ret : forall {X} garb (a : X), gz_wfk garb (fun _ => ZIface.sret a).
Proof. intros X garb a gh a' gh' W E. unfold ZIface.sret in E. inversion E; subst. exact W. Qed.

Lemma gz_wfk_bind : forall {X Y} garb (m : GHK -> SM ZHooksS.zgS X) (k : X -> GHK -> SM ZHooksS.zgS Y),
  gz_wfk garb m -> (forall a, gz_wfk garb (k a)) -> gz_wfk garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros X Y garb m k Hm Hk gh b gh2 W E. unfold ZIface.sbind in E.
  destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E; try discriminate.
  exact (Hk a gh1 b gh2 (Hm gh a gh1 W E1) E).
Qed.

Lemma gz_wfk_tramp_alloc : forall garb req, gz_wfk garb (fun _ => ZHooksS.tramp_alloc req garb).
Proof.
  intros garb req gh a gh' W E. unfold ZHooksS.tramp_alloc in E. cbv beta zeta in E.
  match type of E with context [if ?c then _ else _] => destruct c end; inversion E; subst; exact W.
Qed.

Lemma gz_wfk_tramp_free : forall garb b, gz_wfk garb (fun _ => ZHooksS.tramp_free b).
Proof. intros garb b gh a gh' W E. unfold ZHooksS.tramp_free in E. inversion E; subst. exact W. Qed.

Lemma gz_wfk_sys_step : forall {X} garb (f : SysState.sysS -> Z -> X * Z * SysState.sysS),
  (forall s e, SysState.sys_wf s -> SysState.sys_wf (snd (f s e))) -> gz_wfk garb (fun _ => ZHooksS.sys_step f).
Proof.
  intros X garb f Hf gh a gh' W E. unfold ZHooksS.sys_step in E.
  pose proof (Hf (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) W) as H.
  destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s']. inversion E; subst. exact H.
Qed.

Lemma gz_wfk_malloc : forall garb size, gz_wfk garb (fun hk => ZHooksS.gh_malloc hk size).
Proof. intros garb size. exact (gz_wfk_tramp_alloc garb size). Qed.

Lemma gz_wfk_free : forall garb b, gz_wfk garb (fun hk => ZHooksS.gh_free hk b).
Proof. intros garb b. exact (gz_wfk_tramp_free garb b). Qed.

Lemma gz_wfk_open : forall garb path fl md, gz_wfk garb (fun hk => ZHooksS.gh_open hk path fl md).
Proof.
  intros garb path fl md.
  exact (gz_wfk_sys_step garb (fun s e => SysState.sys_open s e fl) (fun s e W => SysStateBody.sys_open_wf s e fl W)).
Qed.

Lemma gz_wfk_lseek : forall garb fd off wh, gz_wfk garb (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof.
  intros garb fd off wh.
  exact (gz_wfk_sys_step garb (fun s e => SysState.sys_lseek s e fd off wh) (fun s e W => SysStateBody.sys_lseek_wf s e fd off wh W)).
Qed.

Lemma gz_wfk_close : forall garb fd, gz_wfk garb (fun hk => ZHooksS.gh_close hk fd).
Proof.
  intros garb fd.
  exact (gz_wfk_sys_step garb (fun s e => SysState.sys_close s e fd) (fun s e W => SysStateBody.sys_close_wf s e fd W)).
Qed.

Lemma gz_wfk_fcntl : forall garb fd cmd arg, gz_wfk garb (fun hk => ZHooksS.gh_fcntl hk fd cmd arg).
Proof.
  intros garb fd cmd arg.
  exact (gz_wfk_sys_step garb (fun s e => SysState.sys_fcntl s e fd cmd arg)
           (fun s e W => SysStateBody.sys_fcntl_wf s e fd cmd arg W)).
Qed.

Lemma gz_wfk_read : forall garb fd n, 0 <= n -> gz_wfk garb (fun hk => ZHooksS.gh_read hk fd n).
Proof.
  intros garb fd n Hn gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_read] in E. unfold ZHooksS.sys_read_step in E.
  pose proof (SysStateBody.sys_read_wf (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false W Hn) as H.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'].
  inversion E; subst. exact H.
Qed.

Lemma gz_wfk_errno : forall garb, gz_wfk garb (fun hk => ZHooksS.gh_errno hk).
Proof. intros garb gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_errno] in E. inversion E; subst. exact W. Qed.

Lemma gz_wfk_set_errno : forall garb v, gz_wfk garb (fun hk => ZHooksS.gh_set_errno hk v).
Proof. intros garb v gh a gh' W E. cbn [ZHooksS.hooksS ZHooksS.gh_set_errno] in E. inversion E; subst. exact W. Qed.

Section Kit.
   
  Variable A : SysState.sysS -> Prop.

  Definition sokA (s : SysState.sysS) : Prop := SysState.sys_wf s /\ A s.

   
  Hypothesis KGZ_A : forall g gh a gh', GzCloseRunS.gzclose_ok g -> A (ZHooksS.gs_sys gh) ->
    GzCloseM.gzclose_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh').

   
   
   
   
  Lemma zliftS_sokA : forall {X} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) (d1 : DS),
    (forall gh a gh', ZHooksS.gs_log gh = [] -> sokA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
       sokA (ZHooksS.gs_sys gh')) ->
    sokA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (@ZHooksS.zliftS PState bptr raw_malloc raw_free X garb m) (fun _ d => sokA (zt_sys (d_t d))).
  Proof.
    intros X garb m d1 Hm S1. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d1)) as [[a gh']|bs k|code|k] eqn:Erun; try apply dT_unr.
    pose proof (Hm (ZHooksS.gs0 d1) a gh' eq_refl S1 Erun) as S'.
    eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
    destruct d1. exact S'.
  Qed.

   
  Lemma run_sokA_S : forall {X} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R,
    GzRunS.gz_runS n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    forall gh a gh', ZHooksS.gs_log gh = [] -> sokA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
      sokA (ZHooksS.gs_sys gh').
  Proof.
    intros X n j garb m own R RUN HA gh a gh' L0 [W0 A0] E.
    destruct (RUN gh L0 W0) as (a1 & gh1 & E1 & _ & _ & _ & _ & _ & _ & _ & W1 & _).
    rewrite E in E1. injection E1 as <- <-. split; [exact W1| exact (HA gh a gh' A0 E)].
  Qed.

   
  Lemma run_sokA_L : forall {X} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) own R,
    GzRunFacts.gz_runL n j garb m own R ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    forall gh a gh', ZHooksS.gs_log gh = [] -> sokA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
      sokA (ZHooksS.gs_sys gh').
  Proof.
    intros X n j garb m own R RUN HA gh a gh' _ [W0 A0] E.
    destruct (RUN gh W0) as (a1 & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & _).
    rewrite E in E1. injection E1 as <- <-. split; [exact W1| exact (HA gh a gh' A0 E)].
  Qed.

   
  Lemma run_sokA_W : forall {X} garb (m : GHK -> SM ZHooksS.zgS X),
    gz_wfk garb m ->
    (forall gh a gh', A (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> A (ZHooksS.gs_sys gh')) ->
    forall gh a gh', ZHooksS.gs_log gh = [] -> sokA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
      sokA (ZHooksS.gs_sys gh').
  Proof. intros X garb m HW HA gh a gh' _ [W0 A0] E. split; [exact (HW gh a gh' W0 E)| exact (HA gh a gh' A0 E)]. Qed.

   
   
   
  Lemma kill_gz_sokA : forall g (d1 : DS), GzCloseRunS.gzclose_ok g -> sokA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (zkillD_gzP g) (fun _ d => sokA (zt_sys (d_t d))).
  Proof.
    intros g d1 Hok S1. unfold zkillD_gzP, zkillD_gz, DslPrimD.ret.
    eapply dT_bind with (R := fun _ d => sokA (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
    apply (zliftS_sokA _ _ d1); [| exact S1].
    apply (run_sokA_S _ _ _ _ _ _
             (GzCloseEndP.gzclose_run_3 GzCompRunPf.gz_comp_run_L GzCompRunPf.gz_comp_run_bufs GzCompRunPf.gz_zero_run_fine g Hok)).
    intros gh a gh' A0 E. exact (KGZ_A g gh a gh' Hok A0 E).
  Qed.

  Lemma kill_def_sokA : forall z ds (d1 : DS), sokA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (zkillD_defP z ds) (fun _ d => sokA (zt_sys (d_t d))).
  Proof.
    intros z ds d1 S1. unfold zkillD_defP, zkillD_def, DslPrimD.ret.
    eapply dT_bind with (R := fun _ d => sokA (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
    unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
    lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
    eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
    destruct d1. exact S1.
  Qed.

  Lemma kill_inf_sokA : forall z st (d1 : DS), sokA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (zkillD_infP z st) (fun _ d => sokA (zt_sys (d_t d))).
  Proof.
    intros z st d1 S1. unfold zkillD_infP, zkillD_inf, DslPrimD.ret.
    eapply dT_bind with (R := fun _ d => sokA (zt_sys (d_t d))); [| intros a; apply dT_ret; intros d H; exact H].
    unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
    lazymatch goal with |- dT _ (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k|code|k]; try apply dT_unr end.
    eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
    destruct d1. exact S1.
  Qed.

   
  Lemma hput_sokA : forall kind p n (d1 : DS), dinv d1 -> OKG d1 -> sokA (zt_sys (d_t d1)) ->
    dT (fun d => d = d1) (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n)
       (fun _ d => sokA (zt_sys (d_t d))).
  Proof.
    intros kind p n d1 D1 O1 S1. unfold dsl_hput.
    eapply dT_bind with (R := fun _ d => OKG d /\ sokA (zt_sys (d_t d))).
    { eapply dT_conseq; [exact (dT_andS _ _ _ _ (choice_J _ d1 D1 O1) (TK_at _ d1 (TK_choice _)))| intros d E; exact E|].
      intros a d [[_ (_ & O2 & _)] E]. split; [exact O2| rewrite E; exact S1]. }
    intros slot. apply dT_at. intros d2 [O2 S2].
    eapply dT_bind with (R := fun _ d => sokA (zt_sys (d_t d))).
    { unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
      eapply dT_bind with (R := fun e d => e = nthN slot (d_h d2) h_empty /\ d = d2); [apply dT_pure; intros d ->; split; reflexivity|].
      intros e. apply dT_prop. intros ->.
      destruct (h_kind (nthN slot (d_h d2) h_empty) =? 0); [apply dT_ret; intros d ->; exact S2|].
      apply dT_modify_bind.
      assert (S3 : sokA (zt_sys (d_t (sd_h d2 (set_nthN slot (d_h d2) h_empty))))) by (destruct d2; exact S2).
      unfold z_killS. destruct (h_p (nthN slot (d_h d2) h_empty)) as [o|] eqn:Ep; [destruct o|].
      all: first [ exact (kill_def_sokA _ _ _ S3)
                 | exact (kill_inf_sokA _ _ _ S3)
                 | exact (kill_gz_sokA _ _ (O2 slot _ Ep) S3)
                 | (apply dT_ret; intros d ->; exact S3) ]. }
    intros []. apply dT_at. intros d3 S4. unfold DslPrimD.modify, DslPrimD.ret.
    apply dT_modify_bind. apply dT_ret. intros d ->. destruct d3. exact S4.
  Qed.

   
   
   
  Definition SOK (k : Z) (d0 d : DS) : Prop := W k d0 d /\ sokA (zt_sys (d_t d)).

  Lemma SOK_start : forall (d0 : DS), dinv d0 -> arm_room d0 -> DPRE d0 -> A (zt_sys (d_t d0)) -> SOK 0 d0 d0.
  Proof. intros d0 D R P HA. split; [exact (W_start d0 D (DPRE_okg d0 P) R)| split; [exact (DPRE_sys d0 P)| exact HA]]. Qed.

   
  Lemma stepSOK_gen : forall {X B} (m : MDP X) (g : X -> MDP B) j k (d0 d1 : DS) (V : X -> Prop) (Q : B -> DS -> Prop),
    SOK k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ MJ j d1 d) ->
    dT (fun d => d = d1) m (fun _ d => sokA (zt_sys (d_t d))) ->
    (forall a d2, V a -> SOK (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD m g) Q.
  Proof.
    intros X B m g j k d0 d1 V Q [W1 S1] Hj Hm Hs Hg. pose proof W1 as (M1 & R & Hk).
    eapply dT_bind with (R := fun a d => (V a /\ MJ j d1 d) /\ sokA (zt_sys (d_t d))); [exact (dT_andS _ _ _ _ Hm Hs)|].
    intros a. apply dT_at. intros d2 [[Va M2] S2]. apply (Hg a d2 Va). split; [| exact S2].
    split; [exact (MJ_trans k j d0 d1 d2 M1 M2 Hk Hj)| split; [exact R| lia]].
  Qed.

   
  Lemma stepSOK_at : forall {X B} (m : MDP X) (g : X -> MDP B) j k (d0 d1 : DS) (V : X -> Prop) (Q : B -> DS -> Prop),
    SOK k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ MJ j d1 d) -> TK m ->
    (forall a d2, V a -> SOK (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD m g) Q.
  Proof.
    intros X B m g j k d0 d1 V Q S1 Hj Hm T Hg. apply (stepSOK_gen m g j k d0 d1 V Q S1 Hj Hm); [| exact Hg].
    eapply dT_conseq; [exact (TK_at m d1 T)| intros d E; exact E| intros a d E; rewrite E; exact (proj2 S1)].
  Qed.

  Lemma stepSOK : forall {X B} (m : MDP X) (g : X -> MDP B) j k (d0 d1 : DS) (V : X -> Prop) (Q : B -> DS -> Prop),
    SOK k d0 d1 -> 0 <= j -> JAt j m V -> TK m ->
    (forall a d2, V a -> SOK (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD m g) Q.
  Proof.
    intros X B m g j k d0 d1 V Q S1 Hj J T Hg. pose proof S1 as (((D1 & O1 & _) & _) & _).
    exact (stepSOK_at m g j k d0 d1 V Q S1 Hj (J d1 D1 O1) T Hg).
  Qed.

  Lemma noteSOK : forall {B} line (g : unit -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
    SOK k d0 d1 -> k + 1 <= ARM_TICKS_MAX ->
    (forall d2, SOK (k + 1) d0 d2 -> dT (fun d => d = d2) (g tt) Q) ->
    dT (fun d => d = d1) (bindD (dsl_note ps_so set_so_ps Lz line) g) Q.
  Proof.
    intros B line g k d0 d1 Q S1 Hk Hg. pose proof S1 as (((D1 & O1 & F1) & (_ & _ & Hob) & Hk0) & _).
    eapply (stepSOK_at _ g 1 k d0 d1 (fun _ => True) Q S1 ltac:(lia)).
    - eapply dT_conseq; [apply note_J; [exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
      destruct F1. unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX in *. lia.
    - apply TK_note.
    - intros [] d2 _ S2. exact (Hg d2 S2).
  Qed.

  Lemma retSOK : forall {X} (a : X) k (d0 d1 : DS), SOK k d0 d1 ->
    dT (fun d => d = d1) (retD a : MDP X) (fun _ d => sokA (zt_sys (d_t d))).
  Proof. intros X a k d0 d1 [_ S1]. apply dT_ret. intros d ->. exact S1. Qed.

   
  Lemma zliftSOK : forall {X B} n garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS X) (g : X -> MDP B) k (d0 d1 : DS)
      (V : X -> Prop) (Q : B -> DS -> Prop),
    SOK k d0 d1 -> 0 <= n ->
    dT (fun d => d = d1) (@ZHooksS.zliftS PState bptr raw_malloc raw_free X garb m) (fun a d => V a /\ MJ n d1 d) ->
    (forall gh a gh', ZHooksS.gs_log gh = [] -> sokA (ZHooksS.gs_sys gh) -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
       sokA (ZHooksS.gs_sys gh')) ->
    (forall a d2, V a -> SOK (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
    dT (fun d => d = d1) (bindD (@ZHooksS.zliftS PState bptr raw_malloc raw_free X garb m) g) Q.
  Proof.
    intros X B n garb m g k d0 d1 V Q S1 Hn Hm Hrun Hg.
    exact (stepSOK_gen _ g n k d0 d1 V Q S1 Hn Hm (zliftS_sokA garb m d1 Hrun (proj2 S1)) Hg).
  Qed.

   
  Lemma hput_lastSOK : forall {B} kind p n (g : N -> MDP B) (d1 : DS) (Q : B -> DS -> Prop),
    dinv d1 -> OKG d1 -> sokA (zt_sys (d_t d1)) ->
    (forall slot d2, sokA (zt_sys (d_t d2)) -> dT (fun d => d = d2) (g slot) Q) ->
    dT (fun d => d = d1) (bindD (dsl_hput (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz KILLP kind p n) g) Q.
  Proof.
    intros B kind p n g d1 Q D1 O1 S1 Hg.
    eapply dT_bind; [exact (hput_sokA kind p n d1 D1 O1 S1)|]. intros slot. apply dT_at. intros d2 S2. exact (Hg slot d2 S2).
  Qed.

   
  Definition keeps_sokA {X} (P : DS -> Prop) (m : MDP X) : Prop :=
    forall (d : DS) (s : PState), P d -> tall (fun p : (X * DS) * PState => sokA (zt_sys (d_t (snd (fst p))))) (m d s).

  Lemma keeps_sokA_of_dT : forall {X} (P : DS -> Prop) (m : MDP X), dT P m (fun _ d => sokA (zt_sys (d_t d))) -> keeps_sokA P m.
  Proof. intros X P m H. exact H. Qed.

   
  Lemma keeps_sokA_TK : forall {X} (m : MDP X), TK m ->
    keeps_sokA (fun d => (dinv d /\ arm_room d /\ DPRE d) /\ A (zt_sys (d_t d))) m.
  Proof.
    intros X m T. apply keeps_sokA_of_dT. apply dT_at. intros d0 ((D & R & P) & HA).
    eapply dT_conseq; [exact (TK_at m d0 T)| intros d E; exact E|].
    intros a d E. rewrite E. split; [exact (DPRE_sys d0 P)| exact HA].
  Qed.
End Kit.
