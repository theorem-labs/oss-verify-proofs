(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState SysStateBody GzRunS.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gz_ntick_app : forall es1 es2,
  GzRunS.gz_ntick (es1 ++ es2) = (GzRunS.gz_ntick es1 + GzRunS.gz_ntick es2)%nat.
Proof.
  induction es1 as [|e es1 IH]; intros es2; [reflexivity|].
  destruct e; cbn [app GzRunS.gz_ntick]; rewrite IH; reflexivity.
Qed.

Lemma gz_granted_app : forall es1 es2, GzRunS.gz_granted (es1 ++ es2) = GzRunS.gz_granted es1 ++ GzRunS.gz_granted es2.
Proof.
  induction es1 as [|e es1 IH]; intros es2; [reflexivity|].
  destruct e; cbn [app GzRunS.gz_granted]; rewrite IH; reflexivity.
Qed.

Lemma gz_freed_app : forall es1 es2, GzRunS.gz_freed (es1 ++ es2) = GzRunS.gz_freed es1 ++ GzRunS.gz_freed es2.
Proof.
  induction es1 as [|e es1 IH]; intros es2; [reflexivity|].
  destruct e; cbn [app GzRunS.gz_freed]; rewrite IH; reflexivity.
Qed.

 
Lemma ticks_add : forall a b t, ZLiftFacts.ticks (a + b) t = ZLiftFacts.ticks b (ZLiftFacts.ticks a t).
Proof.
  intros a b t. induction b as [|b IH]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite Nat.add_succ_r. cbn [ZLiftFacts.ticks]. rewrite IH. reflexivity.
Qed.

Lemma ticks_one : forall t, ZLiftFacts.ticks 1 t = DslBytes.m32 (t + 1).
Proof. reflexivity. Qed.

 
Definition gz_tick_end (t : Z) (es : list ZHooksD.zev) : Z := ZLiftFacts.ticks (GzRunS.gz_ntick es) t.

Lemma gz_tick_end_app : forall t es1 es2, gz_tick_end t (es1 ++ es2) = gz_tick_end (gz_tick_end t es1) es2.
Proof. intros t es1 es2. unfold gz_tick_end. rewrite gz_ntick_app, ticks_add. reflexivity. Qed.

 
 
Lemma gz_events_ok_mono : forall es t own own' g g',
  GzRunS.gz_events_ok t own g es -> (forall b, In b own -> In b own') -> (forall b, In b g -> In b g') ->
  GzRunS.gz_events_ok t own' g' es.
Proof.
  induction es as [|e es IH]; intros t own own' g g' H HO HG; [exact I|].
  destruct e as [b r|i|b]; cbn [GzRunS.gz_events_ok] in H |- *.
  - destruct H as (E & H). split; [exact E|]. eapply IH; [exact H | exact HO |].
    intros x [Ex|Ex]; [left; exact Ex | right; exact (HG x Ex)].
  - destruct H as (E & H). split; [exact E|]. eapply IH; [exact H | exact HO | exact HG].
  - destruct H as ([Hb|Hb] & H); split.
    + left; exact (HO b Hb).
    + eapply IH; [exact H | exact HO | exact HG].
    + right; exact (HG b Hb).
    + eapply IH; [exact H | exact HO | exact HG].
Qed.



Lemma gz_events_ok_app : forall es1 es2 t own g,
  GzRunS.gz_events_ok t own g (es1 ++ es2) <->
  GzRunS.gz_events_ok t own g es1
  /\ GzRunS.gz_events_ok (gz_tick_end t es1) own (rev (GzRunS.gz_granted es1) ++ g) es2.
Proof.
  induction es1 as [|e es1 IH]; intros es2 t own g.
  - cbn [app GzRunS.gz_events_ok rev GzRunS.gz_granted]. unfold gz_tick_end. cbn [GzRunS.gz_ntick ZLiftFacts.ticks].
    tauto.
  - destruct e as [b r|i|b]; cbn [app GzRunS.gz_events_ok GzRunS.gz_granted].
    + rewrite IH. unfold gz_tick_end. cbn [GzRunS.gz_ntick].
      change (S (GzRunS.gz_ntick es1)) with (1 + GzRunS.gz_ntick es1)%nat.
      rewrite ticks_add, ticks_one. cbn [rev]. rewrite <- app_assoc. cbn [app]. tauto.
    + rewrite IH. unfold gz_tick_end. cbn [GzRunS.gz_ntick].
      change (S (GzRunS.gz_ntick es1)) with (1 + GzRunS.gz_ntick es1)%nat.
      rewrite ticks_add, ticks_one. tauto.
    + rewrite IH. unfold gz_tick_end. cbn [GzRunS.gz_ntick]. tauto.
Qed.

 
 
Fixpoint gz_net (es : list ZHooksD.zev) : Z :=
  match es with
  | [] => 0
  | ZHooksD.ZA _ _ :: es' => 1 + gz_net es'
  | ZHooksD.ZF _ :: es' => gz_net es' - 1
  | ZHooksD.ZD _ :: es' => gz_net es'
  end.

Lemma gz_net_app : forall es1 es2, gz_net (es1 ++ es2) = gz_net es1 + gz_net es2.
Proof.
  induction es1 as [|e es1 IH]; intros es2; [reflexivity|].
  destruct e; cbn [app gz_net]; rewrite IH; lia.
Qed.

Lemma gz_peak_ge : forall es c, c <= GzRunS.gz_peak c es.
Proof. destruct es as [|e es]; intros c; [cbn; lia|]. destruct e; cbn [GzRunS.gz_peak]; lia. Qed.

Lemma gz_peak_shift : forall es c d, GzRunS.gz_peak (c + d) es = GzRunS.gz_peak c es + d.
Proof.
  induction es as [|e es IH]; intros c d; [reflexivity|].
  destruct e; cbn [GzRunS.gz_peak].
  - replace (c + d + 1) with ((c + 1) + d) by lia. rewrite IH. lia.
  - rewrite IH. lia.
  - replace (c + d - 1) with ((c - 1) + d) by lia. rewrite IH. lia.
Qed.

 
Lemma gz_net_le_peak : forall es c, c + gz_net es <= GzRunS.gz_peak c es.
Proof.
  induction es as [|e es IH]; intros c; [cbn; lia|].
  destruct e; cbn [gz_net GzRunS.gz_peak].
  - specialize (IH (c + 1)). lia.
  - specialize (IH c). lia.
  - specialize (IH (c - 1)). lia.
Qed.

Lemma gz_peak_app : forall es1 es2 c,
  GzRunS.gz_peak c (es1 ++ es2) = Z.max (GzRunS.gz_peak c es1) (GzRunS.gz_peak (c + gz_net es1) es2).
Proof.
  induction es1 as [|e es1 IH]; intros es2 c.
  - cbn [app GzRunS.gz_peak gz_net]. rewrite Z.add_0_r. pose proof (gz_peak_ge es2 c). lia.
  - destruct e; cbn [app GzRunS.gz_peak gz_net].
    + rewrite IH. replace (c + 1 + gz_net es1) with (c + (1 + gz_net es1)) by lia. lia.
    + rewrite IH. lia.
    + rewrite IH. replace (c - 1 + gz_net es1) with (c + (gz_net es1 - 1)) by lia. lia.
Qed.

 
Lemma gz_peak_app_le : forall es1 es2 j1 j2,
  GzRunS.gz_peak 0 es1 <= j1 -> GzRunS.gz_peak 0 es2 <= j2 -> 0 <= j2 ->
  GzRunS.gz_peak 0 (es1 ++ es2) <= j1 + j2.
Proof.
  intros es1 es2 j1 j2 H1 H2 J2. rewrite gz_peak_app. cbn [Z.add].
  replace (gz_net es1) with (0 + gz_net es1) by lia. rewrite gz_peak_shift.
  pose proof (gz_net_le_peak es1 0). lia.
Qed.

Lemma gz_ntick_rev : forall es, GzRunS.gz_ntick (rev es) = GzRunS.gz_ntick es.
Proof.
  induction es as [|e es IH]; [reflexivity|]. cbn [rev]. rewrite gz_ntick_app, IH.
  destruct e; cbn [GzRunS.gz_ntick]; lia.
Qed.

 
Lemma gz_events_ok_mono2 : forall es t own own' g g',
  GzRunS.gz_events_ok t own g es -> (forall b, In b own -> In b own' \/ In b g') -> (forall b, In b g -> In b g') ->
  GzRunS.gz_events_ok t own' g' es.
Proof.
  induction es as [|e es IH]; intros t own own' g g' H HO HG; [exact I|].
  destruct e as [b r|i|b]; cbn [GzRunS.gz_events_ok] in H |- *.
  - destruct H as (E & H). split; [exact E|]. eapply IH; [exact H | |].
    + intros x Hx. destruct (HO x Hx) as [Hx'|Hx']; [left; exact Hx' | right; right; exact Hx'].
    + intros x [Ex|Ex]; [left; exact Ex | right; exact (HG x Ex)].
  - destruct H as (E & H). split; [exact E|]. eapply IH; [exact H | exact HO | exact HG].
  - destruct H as (Hb & H). split.
    + destruct Hb as [Hb|Hb]; [exact (HO b Hb) | right; exact (HG b Hb)].
    + eapply IH; [exact H | exact HO | exact HG].
Qed.

 
Lemma gz_rem1_incl : forall b l x, In x (GzRunS.gz_rem1 b l) -> In x l.
Proof.
  intros b l x. induction l as [|y l IH]; cbn [GzRunS.gz_rem1]; [intros []|].
  destruct (N.eqb y b); [intros H; right; exact H|].
  intros [H|H]; [left; exact H | right; exact (IH H)].
Qed.

 
Lemma gz_kept_incl : forall es own b, In b (GzRunS.gz_kept own es) -> In b own \/ In b (GzRunS.gz_granted es).
Proof.
  induction es as [|e es IH]; intros own b H; [left; exact H|].
  destruct e as [x r|i|x]; unfold GzRunS.gz_kept in H; cbn [fold_left] in H; fold (GzRunS.gz_kept (own ++ [x]) es) in H
  || fold (GzRunS.gz_kept own es) in H || fold (GzRunS.gz_kept (GzRunS.gz_rem1 x own) es) in H.
  - destruct (IH _ _ H) as [Hb|Hb].
    + apply in_app_or in Hb. destruct Hb as [Hb|[Hb|[]]]; [left; exact Hb | right; left; exact Hb].
    + right; right; exact Hb.
  - destruct (IH _ _ H) as [Hb|Hb]; [left; exact Hb | right; exact Hb].
  - destruct (IH _ _ H) as [Hb|Hb]; [left; exact (gz_rem1_incl _ _ _ Hb) | right; exact Hb].
Qed.

 
 

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition gz_runL {A : Type} (n j : Z) (garb : Z -> Z -> Z) (m : GH -> SMG A) (own : list N)
    (R : A -> list N -> Prop) : Prop :=
  forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) ->
    exists a gh' es, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) own [] es
      /\ ZHooksS.gs_tick gh' = gz_tick_end (ZHooksS.gs_tick gh) es
      /\ Z.of_nat (GzRunS.gz_ntick es) <= n
      /\ Forall ZLiftFacts.req_okT es
      /\ GzRunS.gz_peak 0 es <= j
      /\ SysState.sys_wf (ZHooksS.gs_sys gh')
      /\ R a (GzRunS.gz_kept own es).

 
Lemma gz_runS_of_runL : forall {A} n j garb (m : GH -> SMG A) own R,
  gz_runL n j garb m own R -> GzRunS.gz_runS n j garb m own R.
Proof.
  intros A n j garb m own R H gh L0 SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & HR).
  rewrite L0, app_nil_r in L. exists a, gh'. rewrite L, rev_involutive.
  split; [exact E|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [rewrite T; unfold gz_tick_end; rewrite gz_ntick_rev; reflexivity|].
  split; [rewrite gz_ntick_rev; exact N|]. split; [apply Forall_rev; exact Q|].
  split; [exact P|]. split; [exact SW'|]. exact HR.
Qed.

Lemma gz_runL_ret : forall {A} n j garb (a : A) own R, 0 <= n -> 0 <= j -> R a own ->
  gz_runL n j garb (fun _ => ZIface.sret a) own R.
Proof.
  intros A n j garb a own R N0 J0 HR gh SW. exists a, gh, [].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact I|]. split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|].
  split; [cbn; lia|]. split; [exact SW | exact HR].
Qed.

Lemma gz_runL_weaken : forall {A} n j n' j' garb (m : GH -> SMG A) own R R',
  n <= n' -> j <= j' -> (forall a kept, R a kept -> R' a kept) -> gz_runL n j garb m own R -> gz_runL n' j' garb m own R'.
Proof.
  intros A n j n' j' garb m own R R' Hn Hj HR H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & R0).
  exists a, gh', es. repeat (split; [eassumption|]). split; [lia|]. split; [exact Q|]. split; [lia|].
  split; [exact SW' | exact (HR _ _ R0)].
Qed.

 
Lemma gz_runL_bind : forall {A B} n1 j1 n2 j2 garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 ->
  gz_runL n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> gz_runL n2 j2 garb (k a) kept R) ->
  gz_runL (n1 + n2) (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 garb m k own R1 R J2 H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & SW1 & HR1).
  destruct (H2 a _ HR1 gh1 SW1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & SW2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, gz_tick_end_app; reflexivity|].
  split; [rewrite gz_ntick_app, Nat2Z.inj_add; lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [exact (gz_peak_app_le es1 es2 j1 j2 P1 P2 J2)|].
  split; [exact SW2|]. rewrite GzRunS.gz_kept_app. exact HR2.
Qed.

 
 

 
Lemma gz_runL_malloc : forall garb size own R,
  (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b size)) ->
  R None own -> (forall t, R (Some (Z.to_N t, garb t)) (own ++ [Z.to_N t])) ->
  gz_runL 1 1 garb (fun hk => ZHooksS.gh_malloc hk size) own R.
Proof.
  intros garb size own R RQ HN HS gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
    split; [exact SW | exact HN].
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) size]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [constructor; [exact (RQ _) | constructor]|].
    split; [cbn; lia|]. split; [exact SW | exact (HS _)].
Qed.

 
Lemma gz_runL_zalloc : forall garb items size own R,
  (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (ZHooksD.req_zc items size))) ->
  R None own -> (forall t, R (Some (Z.to_N t, garb t)) (own ++ [Z.to_N t])) ->
  gz_runL 1 1 garb (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size) own R.
Proof.
  intros garb items size own R RQ HN HS gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_z ZIface.zalloc].
  unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
    split; [exact SW | exact HN].
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) (ZHooksD.req_zc items size)]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity | exact I]|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [constructor; [exact (RQ _) | constructor]|].
    split; [cbn; lia|]. split; [exact SW | exact (HS _)].
Qed.

 
Lemma gz_runL_free : forall garb b own R, In b own -> R tt (GzRunS.gz_rem1 b own) ->
  gz_runL 0 0 garb (fun hk => ZHooksS.gh_free hk b) own R.
Proof.
  intros garb b own R Hb HR gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_free]. unfold ZHooksS.tramp_free.
  eexists _, _, [ZHooksD.ZF b]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [left; exact Hb | exact I]|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
  split; [exact SW | exact HR].
Qed.

 
Lemma gz_runL_zfree : forall garb b own R, In b own -> R tt (GzRunS.gz_rem1 b own) ->
  gz_runL 0 0 garb (fun hk => ZIface.zfree (ZHooksS.gh_z hk) b) own R.
Proof.
  intros garb b own R Hb HR gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_z ZIface.zfree]. unfold ZHooksS.tramp_free.
  eexists _, _, [ZHooksD.ZF b]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [split; [left; exact Hb | exact I]|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [repeat constructor|]. split; [cbn; lia|].
  split; [exact SW | exact HR].
Qed.

 
Lemma gz_runL_errno : forall garb own R, (forall e, R e own) -> gz_runL 0 0 garb (fun hk => ZHooksS.gh_errno hk) own R.
Proof.
  intros garb own R HR gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_errno].
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  split; [exact SW | exact (HR _)].
Qed.

Lemma gz_runL_set_errno : forall garb v own R, R tt own -> gz_runL 0 0 garb (fun hk => ZHooksS.gh_set_errno hk v) own R.
Proof.
  intros garb v own R HR gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_set_errno].
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  split; [exact SW | exact HR].
Qed.

 
Section SysCalls.
  #[local] Abbreviation sys_write_wf := SysStateBody.sys_write_wf.
  #[local] Abbreviation sys_read_wf := SysStateBody.sys_read_wf.
  #[local] Abbreviation sys_lseek_wf := SysStateBody.sys_lseek_wf.
  #[local] Abbreviation sys_open_wf := SysStateBody.sys_open_wf.
  #[local] Abbreviation sys_close_wf := SysStateBody.sys_close_wf.
  #[local] Abbreviation sys_fcntl_wf := SysStateBody.sys_fcntl_wf.

   
  Lemma gz_runL_sys_step : forall {A} garb (f : SysState.sysS -> Z -> A * Z * SysState.sysS) own R,
    (forall s e, SysState.sys_wf s -> SysState.sys_wf (snd (f s e))) -> (forall a, R a own) ->
    gz_runL 0 0 garb (fun _ => ZHooksS.sys_step f) own R.
  Proof.
    intros A garb f own R FW HR gh SW. unfold ZHooksS.sys_step.
    destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s'] eqn:EF.
    eexists _, _, []. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
    split; [| exact (HR _)]. cbn [ZHooksS.gs_with ZHooksS.gs_sys].
    pose proof (FW (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) SW) as W. rewrite EF in W. exact W.
  Qed.

   
  Lemma gz_runL_write : forall garb fd bs own R, Forall (fun b => 0 <= b < 256) bs -> (forall r, R r own) ->
    gz_runL 0 0 garb (fun hk => ZHooksS.gh_write hk fd bs) own R.
  Proof.
    intros garb fd bs own R BS HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_write].
    apply (gz_runL_sys_step garb (fun s e => SysState.sys_write s e fd bs (ZIface.zlength bs) false) own R);
      [intros s e W; apply (sys_write_wf s e fd bs _ false W BS); unfold ZIface.zlength; lia | exact HR].
  Qed.

  Lemma gz_runL_lseek : forall garb fd off wh own R, (forall r, R r own) ->
    gz_runL 0 0 garb (fun hk => ZHooksS.gh_lseek hk fd off wh) own R.
  Proof.
    intros garb fd off wh own R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_lseek].
    apply (gz_runL_sys_step garb (fun s e => SysState.sys_lseek s e fd off wh) own R);
      [intros s e W; exact (sys_lseek_wf s e fd off wh W) | exact HR].
  Qed.

  Lemma gz_runL_open : forall garb path fl md own R, (forall r, R r own) ->
    gz_runL 0 0 garb (fun hk => ZHooksS.gh_open hk path fl md) own R.
  Proof.
    intros garb path fl md own R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_open].
    apply (gz_runL_sys_step garb (fun s e => SysState.sys_open s e fl) own R);
      [intros s e W; exact (sys_open_wf s e fl W) | exact HR].
  Qed.

  Lemma gz_runL_close : forall garb fd own R, (forall r, R r own) ->
    gz_runL 0 0 garb (fun hk => ZHooksS.gh_close hk fd) own R.
  Proof.
    intros garb fd own R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_close].
    apply (gz_runL_sys_step garb (fun s e => SysState.sys_close s e fd) own R);
      [intros s e W; exact (sys_close_wf s e fd W) | exact HR].
  Qed.

  Lemma gz_runL_fcntl : forall garb fd cmd arg own R, (forall r, R r own) ->
    gz_runL 0 0 garb (fun hk => ZHooksS.gh_fcntl hk fd cmd arg) own R.
  Proof.
    intros garb fd cmd arg own R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_fcntl].
    apply (gz_runL_sys_step garb (fun s e => SysState.sys_fcntl s e fd cmd arg) own R);
      [intros s e W; exact (sys_fcntl_wf s e fd cmd arg W) | exact HR].
  Qed.

   
  Lemma gz_runL_read : forall garb fd n own R, 0 <= n -> (forall r, R r own) ->
    gz_runL 0 0 garb (fun hk => ZHooksS.gh_read hk fd n) own R.
  Proof.
    intros garb fd n own R N0 HR gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_read]. unfold ZHooksS.sys_read_step.
    destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'] eqn:ER.
    eexists _, _, []. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
    split; [| exact (HR _)]. cbn [ZHooksS.gs_with ZHooksS.gs_sys].
    pose proof (sys_read_wf (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false SW N0) as W. rewrite ER in W. exact W.
  Qed.
End SysCalls.

 
 

Lemma gz_rem1_perm : forall b l, In b l -> Permutation l (b :: GzRunS.gz_rem1 b l).
Proof.
  intros b l. induction l as [|y l IH]; [intros []|]. intros H. cbn [GzRunS.gz_rem1].
  destruct (N.eqb y b) eqn:E.
  - apply N.eqb_eq in E. subst y. reflexivity.
  - destruct H as [H|H]; [subst y; rewrite N.eqb_refl in E; discriminate|].
    eapply perm_trans; [apply perm_skip; exact (IH H)| apply perm_swap].
Qed.

Lemma gz_rem1_notin : forall b l, ~ In b l -> GzRunS.gz_rem1 b l = l.
Proof.
  intros b l. induction l as [|y l IH]; [reflexivity|]. intros H. cbn [GzRunS.gz_rem1].
  destruct (N.eqb y b) eqn:E.
  - apply N.eqb_eq in E. subst y. exfalso; apply H; left; reflexivity.
  - f_equal. apply IH. intros Hb; apply H; right; exact Hb.
Qed.

 



Definition gz_totL {A : Type} (garb : Z -> Z -> Z) (m : GH -> SMG A) (R : A -> Prop) : Prop :=
  forall gh, exists a gh' es, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
    /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh /\ Forall ZLiftFacts.req_okT es /\ R a.

Lemma gz_totalS_of_totL : forall {A} garb (m : GH -> SMG A) R, gz_totL garb m R -> GzRunS.gz_totalS garb m.
Proof.
  intros A garb m R H gh L0. destruct (H gh) as (a & gh' & es & E & L & Q & _).
  exists a, gh'. split; [exact E|]. rewrite L, L0, app_nil_r. apply Forall_rev. exact Q.
Qed.

Lemma gz_totL_ret : forall {A} garb (a : A) (R : A -> Prop), R a -> gz_totL garb (fun _ => ZIface.sret a) R.
Proof. intros A garb a R HR gh. exists a, gh, []. repeat split; [constructor | exact HR]. Qed.

Lemma gz_totL_weaken : forall {A} garb (m : GH -> SMG A) (R R' : A -> Prop),
  (forall a, R a -> R' a) -> gz_totL garb m R -> gz_totL garb m R'.
Proof.
  intros A garb m R R' HR H gh. destruct (H gh) as (a & gh' & es & E & L & Q & R0).
  exists a, gh', es. repeat split; [exact E | exact L | exact Q | exact (HR _ R0)].
Qed.

Lemma gz_totL_bind : forall {A B} garb (m : GH -> SMG A) (k : A -> GH -> SMG B) (R1 : A -> Prop) (R : B -> Prop),
  gz_totL garb m R1 -> (forall a, R1 a -> gz_totL garb (k a) R) ->
  gz_totL garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) R.
Proof.
  intros A B garb m k R1 R H1 H2 gh.
  destruct (H1 gh) as (a & gh1 & es1 & E1 & L1 & Q1 & HR1).
  destruct (H2 a HR1 gh1) as (b & gh2 & es2 & E2 & L2 & Q2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2] | exact HR2].
Qed.

Lemma gz_totL_malloc : forall garb size (R : option (Prog.blk * (Z -> Z)) -> Prop),
  (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b size)) -> R None -> (forall t, R (Some (Z.to_N t, garb t))) ->
  gz_totL garb (fun hk => ZHooksS.gh_malloc hk size) R.
Proof.
  intros garb size R RQ HN HS gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|]. split; [reflexivity|].
    split; [repeat constructor | exact HN].
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) size]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; [exact (RQ _) | constructor] | exact (HS _)].
Qed.

Lemma gz_totL_zalloc : forall garb items size (R : option (Prog.blk * (Z -> Z)) -> Prop),
  (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (ZHooksD.req_zc items size))) -> R None ->
  (forall t, R (Some (Z.to_N t, garb t))) ->
  gz_totL garb (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size) R.
Proof.
  intros garb items size R RQ HN HS gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_z ZIface.zalloc].
  unfold ZHooksS.tramp_alloc.
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - eexists _, _, [ZHooksD.ZD (ZHooksS.gs_tick gh)]. split; [reflexivity|]. split; [reflexivity|].
    split; [repeat constructor | exact HN].
  - eexists _, _, [ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick gh)) (ZHooksD.req_zc items size)].
    split; [reflexivity|]. split; [reflexivity|]. split; [constructor; [exact (RQ _) | constructor] | exact (HS _)].
Qed.

Lemma gz_totL_free : forall garb b (R : unit -> Prop), R tt -> gz_totL garb (fun hk => ZHooksS.gh_free hk b) R.
Proof.
  intros garb b R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_free]. unfold ZHooksS.tramp_free.
  eexists _, _, [ZHooksD.ZF b]. split; [reflexivity|]. split; [reflexivity|]. split; [repeat constructor | exact HR].
Qed.

Lemma gz_totL_zfree : forall garb b (R : unit -> Prop), R tt -> gz_totL garb (fun hk => ZIface.zfree (ZHooksS.gh_z hk) b) R.
Proof.
  intros garb b R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_z ZIface.zfree]. unfold ZHooksS.tramp_free.
  eexists _, _, [ZHooksD.ZF b]. split; [reflexivity|]. split; [reflexivity|]. split; [repeat constructor | exact HR].
Qed.

Lemma gz_totL_errno : forall garb (R : Z -> Prop), (forall e, R e) -> gz_totL garb (fun hk => ZHooksS.gh_errno hk) R.
Proof.
  intros garb R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_errno].
  eexists _, _, []. split; [reflexivity|]. split; [reflexivity|]. split; [constructor | exact (HR _)].
Qed.

Lemma gz_totL_set_errno : forall garb v (R : unit -> Prop), R tt -> gz_totL garb (fun hk => ZHooksS.gh_set_errno hk v) R.
Proof.
  intros garb v R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_set_errno].
  eexists _, _, []. split; [reflexivity|]. split; [reflexivity|]. split; [constructor | exact HR].
Qed.

 
Lemma gz_totL_sys_step : forall {A} garb (f : SysState.sysS -> Z -> A * Z * SysState.sysS) (R : A -> Prop),
  (forall a, R a) -> gz_totL garb (fun _ => ZHooksS.sys_step f) R.
Proof.
  intros A garb f R HR gh. unfold ZHooksS.sys_step.
  destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s'].
  eexists _, _, []. split; [reflexivity|]. split; [reflexivity|]. split; [constructor | exact (HR _)].
Qed.

Lemma gz_totL_write : forall garb fd bs (R : Z -> Prop), (forall r, R r) ->
  gz_totL garb (fun hk => ZHooksS.gh_write hk fd bs) R.
Proof.
  intros garb fd bs R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_write].
  exact (gz_totL_sys_step garb (fun s e => SysState.sys_write s e fd bs (ZIface.zlength bs) false) R HR).
Qed.

Lemma gz_totL_read : forall garb fd n (R : Z * list Z -> Prop), (forall r, R r) ->
  gz_totL garb (fun hk => ZHooksS.gh_read hk fd n) R.
Proof.
  intros garb fd n R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_read]. unfold ZHooksS.sys_read_step.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'].
  eexists _, _, []. split; [reflexivity|]. split; [reflexivity|]. split; [constructor | exact (HR _)].
Qed.

Lemma gz_totL_lseek : forall garb fd off wh (R : Z -> Prop), (forall r, R r) ->
  gz_totL garb (fun hk => ZHooksS.gh_lseek hk fd off wh) R.
Proof.
  intros garb fd off wh R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_lseek].
  exact (gz_totL_sys_step garb (fun s e => SysState.sys_lseek s e fd off wh) R HR).
Qed.

Lemma gz_totL_open : forall garb path fl md (R : Z -> Prop), (forall r, R r) ->
  gz_totL garb (fun hk => ZHooksS.gh_open hk path fl md) R.
Proof.
  intros garb path fl md R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_open].
  exact (gz_totL_sys_step garb (fun s e => SysState.sys_open s e fl) R HR).
Qed.

Lemma gz_totL_close : forall garb fd (R : Z -> Prop), (forall r, R r) ->
  gz_totL garb (fun hk => ZHooksS.gh_close hk fd) R.
Proof.
  intros garb fd R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_close].
  exact (gz_totL_sys_step garb (fun s e => SysState.sys_close s e fd) R HR).
Qed.

Lemma gz_totL_fcntl : forall garb fd cmd arg (R : Z -> Prop), (forall r, R r) ->
  gz_totL garb (fun hk => ZHooksS.gh_fcntl hk fd cmd arg) R.
Proof.
  intros garb fd cmd arg R HR. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_fcntl].
  exact (gz_totL_sys_step garb (fun s e => SysState.sys_fcntl s e fd cmd arg) R HR).
Qed.

 



Definition gs_app (gh : ZHooksS.zgS) (l : list ZHooksD.zev) : ZHooksS.zgS :=
  ZHooksS.gs_with gh (ZHooksS.gs_tick gh) (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) (ZHooksS.gs_log gh ++ l).

Definition gz_lfr {A : Type} (garb : Z -> Z -> Z) (m : GH -> SMG A) : Prop :=
  forall gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    forall l, m (ZHooksS.hooksS garb) (gs_app gh l) = Prog.MRet (a, gs_app gh' l).

#[local] Ltac gs_simpl :=
  unfold gs_app, ZHooksS.gs_with in *;
  cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log] in *.

Lemma gz_lfr_ret : forall {A} garb (a : A), gz_lfr garb (fun _ => ZIface.sret a).
Proof. intros A garb a gh a' gh' E l. unfold ZIface.sret in *. inversion E; subst. reflexivity. Qed.

Lemma gz_lfr_bind : forall {A B} garb (m : GH -> SMG A) (k : A -> GH -> SMG B),
  gz_lfr garb m -> (forall a, gz_lfr garb (k a)) ->
  gz_lfr garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)).
Proof.
  intros A B garb m k Hm Hk gh b gh2 E l. unfold ZIface.sbind in *.
  destruct (m (ZHooksS.hooksS garb) gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind fst snd] in E;
    try discriminate.
  rewrite (Hm _ _ _ E1 l). cbn [Prog.mbind fst snd]. exact (Hk a _ _ _ E l).
Qed.

 
Lemma gz_lfr_if : forall {A} garb (c : bool) (m1 m2 : GH -> SMG A),
  gz_lfr garb m1 -> gz_lfr garb m2 -> gz_lfr garb (fun hk => if c then m1 hk else m2 hk).
Proof. intros A garb c m1 m2 H1 H2. destruct c; [exact H1 | exact H2]. Qed.

Lemma gz_lfr_tramp_alloc : forall garb req, gz_lfr garb (fun _ => ZHooksS.tramp_alloc req garb).
Proof.
  intros garb req gh a gh' E l. unfold ZHooksS.tramp_alloc in *. cbv beta zeta in E |- *. gs_simpl.
  match goal with E : context [if ?c then _ else _] |- _ => destruct c end; inversion E; subst; reflexivity.
Qed.

Lemma gz_lfr_tramp_free : forall garb b, gz_lfr garb (fun _ => ZHooksS.tramp_free b).
Proof. intros garb b gh a gh' E l. unfold ZHooksS.tramp_free in *. gs_simpl. inversion E; subst. reflexivity. Qed.

Lemma gz_lfr_sys_step : forall {A} garb (f : SysState.sysS -> Z -> A * Z * SysState.sysS),
  gz_lfr garb (fun _ => ZHooksS.sys_step f).
Proof.
  intros A garb f gh a gh' E l. unfold ZHooksS.sys_step in *. gs_simpl.
  destruct (f (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh)) as [[r e'] s']. inversion E; subst. reflexivity.
Qed.

Lemma gz_lfr_malloc : forall garb size, gz_lfr garb (fun hk => ZHooksS.gh_malloc hk size).
Proof. intros garb size. exact (gz_lfr_tramp_alloc garb size). Qed.

Lemma gz_lfr_zalloc : forall garb items size, gz_lfr garb (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size).
Proof. intros garb items size. exact (gz_lfr_tramp_alloc garb (ZHooksD.req_zc items size)). Qed.

Lemma gz_lfr_free : forall garb b, gz_lfr garb (fun hk => ZHooksS.gh_free hk b).
Proof. intros garb b. exact (gz_lfr_tramp_free garb b). Qed.

Lemma gz_lfr_zfree : forall garb b, gz_lfr garb (fun hk => ZIface.zfree (ZHooksS.gh_z hk) b).
Proof. intros garb b. exact (gz_lfr_tramp_free garb b). Qed.

Lemma gz_lfr_write : forall garb fd bs, gz_lfr garb (fun hk => ZHooksS.gh_write hk fd bs).
Proof. intros garb fd bs. exact (gz_lfr_sys_step garb (fun s e => SysState.sys_write s e fd bs (ZIface.zlength bs) false)). Qed.

Lemma gz_lfr_lseek : forall garb fd off wh, gz_lfr garb (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof. intros garb fd off wh. exact (gz_lfr_sys_step garb (fun s e => SysState.sys_lseek s e fd off wh)). Qed.

Lemma gz_lfr_open : forall garb path fl md, gz_lfr garb (fun hk => ZHooksS.gh_open hk path fl md).
Proof. intros garb path fl md. exact (gz_lfr_sys_step garb (fun s e => SysState.sys_open s e fl)). Qed.

Lemma gz_lfr_close : forall garb fd, gz_lfr garb (fun hk => ZHooksS.gh_close hk fd).
Proof. intros garb fd. exact (gz_lfr_sys_step garb (fun s e => SysState.sys_close s e fd)). Qed.

Lemma gz_lfr_fcntl : forall garb fd cmd arg, gz_lfr garb (fun hk => ZHooksS.gh_fcntl hk fd cmd arg).
Proof. intros garb fd cmd arg. exact (gz_lfr_sys_step garb (fun s e => SysState.sys_fcntl s e fd cmd arg)). Qed.

Lemma gz_lfr_read : forall garb fd n, gz_lfr garb (fun hk => ZHooksS.gh_read hk fd n).
Proof.
  intros garb fd n gh a gh' E l. cbn [ZHooksS.hooksS ZHooksS.gh_read] in *. unfold ZHooksS.sys_read_step in *. gs_simpl.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[r e'] bs] s'].
  inversion E; subst. reflexivity.
Qed.

Lemma gz_lfr_errno : forall garb, gz_lfr garb (fun hk => ZHooksS.gh_errno hk).
Proof. intros garb gh a gh' E l. cbn [ZHooksS.hooksS ZHooksS.gh_errno] in *. inversion E; subst. reflexivity. Qed.

Lemma gz_lfr_set_errno : forall garb v, gz_lfr garb (fun hk => ZHooksS.gh_set_errno hk v).
Proof. intros garb v gh a gh' E l. cbn [ZHooksS.hooksS ZHooksS.gh_set_errno] in *. inversion E; subst. reflexivity. Qed.

 
 

Lemma hooksS_malloc_eq : forall garb size, ZHooksS.gh_malloc (ZHooksS.hooksS garb) size = ZHooksS.tramp_alloc size garb.
Proof. reflexivity. Qed.
Lemma hooksS_zalloc_eq : forall garb items size,
  ZIface.zalloc (ZHooksS.gh_z (ZHooksS.hooksS garb)) items size = ZHooksS.tramp_alloc (ZHooksD.req_zc items size) garb.
Proof. reflexivity. Qed.
Lemma hooksS_free_eq : forall garb b, ZHooksS.gh_free (ZHooksS.hooksS garb) b = ZHooksS.tramp_free b.
Proof. reflexivity. Qed.
Lemma hooksS_zfree_eq : forall garb b, ZIface.zfree (ZHooksS.gh_z (ZHooksS.hooksS garb)) b = ZHooksS.tramp_free b.
Proof. reflexivity. Qed.
Lemma hooksS_open_eq : forall garb path fl md,
  ZHooksS.gh_open (ZHooksS.hooksS garb) path fl md = ZHooksS.sys_step (fun s e => SysState.sys_open s e fl).
Proof. reflexivity. Qed.
Lemma hooksS_read_eq : forall garb fd n, ZHooksS.gh_read (ZHooksS.hooksS garb) fd n = ZHooksS.sys_read_step fd n.
Proof. reflexivity. Qed.
Lemma hooksS_write_eq : forall garb fd bs,
  ZHooksS.gh_write (ZHooksS.hooksS garb) fd bs
  = ZHooksS.sys_step (fun s e => SysState.sys_write s e fd bs (ZIface.zlength bs) false).
Proof. reflexivity. Qed.
Lemma hooksS_lseek_eq : forall garb fd off wh,
  ZHooksS.gh_lseek (ZHooksS.hooksS garb) fd off wh = ZHooksS.sys_step (fun s e => SysState.sys_lseek s e fd off wh).
Proof. reflexivity. Qed.
Lemma hooksS_close_eq : forall garb fd,
  ZHooksS.gh_close (ZHooksS.hooksS garb) fd = ZHooksS.sys_step (fun s e => SysState.sys_close s e fd).
Proof. reflexivity. Qed.
Lemma hooksS_fcntl_eq : forall garb fd cmd arg,
  ZHooksS.gh_fcntl (ZHooksS.hooksS garb) fd cmd arg = ZHooksS.sys_step (fun s e => SysState.sys_fcntl s e fd cmd arg).
Proof. reflexivity. Qed.
Lemma hooksS_errno_eq : forall garb gh, ZHooksS.gh_errno (ZHooksS.hooksS garb) gh = Prog.MRet (ZHooksS.gs_errno gh, gh).
Proof. reflexivity. Qed.
Lemma hooksS_set_errno_eq : forall garb v gh,
  ZHooksS.gh_set_errno (ZHooksS.hooksS garb) v gh
  = Prog.MRet (tt, ZHooksS.gs_with gh (ZHooksS.gs_tick gh) (ZHooksS.gs_sys gh) v (ZHooksS.gs_log gh)).
Proof. reflexivity. Qed.

 
Lemma tramp_alloc_grant : forall req garb g,
  DslState.aef_bit (ZHooksS.gs_sched32 g) (DslState.sched_ext (ZHooksS.gs_cfg g)) (ZHooksS.gs_tick g) = false ->
  ZHooksS.tramp_alloc req garb g
  = Prog.MRet (Some (Z.to_N (ZHooksS.gs_tick g), garb (ZHooksS.gs_tick g)),
               ZHooksS.gs_with g (DslBytes.m32 (ZHooksS.gs_tick g + 1)) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)
                 (ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick g)) req :: ZHooksS.gs_log g)).
Proof. intros req garb g H. unfold ZHooksS.tramp_alloc. cbv beta zeta. rewrite H. reflexivity. Qed.

Lemma tramp_alloc_deny : forall req garb g,
  DslState.aef_bit (ZHooksS.gs_sched32 g) (DslState.sched_ext (ZHooksS.gs_cfg g)) (ZHooksS.gs_tick g) = true ->
  ZHooksS.tramp_alloc req garb g
  = Prog.MRet (None, ZHooksS.gs_with g (DslBytes.m32 (ZHooksS.gs_tick g + 1)) (ZHooksS.gs_sys g)
                       LinuxProcessSemantics.LinuxProcessSem.State.ENOMEM
                       (ZHooksD.ZD (ZHooksS.gs_tick g) :: ZHooksS.gs_log g)).
Proof. intros req garb g H. unfold ZHooksS.tramp_alloc. cbv beta zeta. rewrite H. reflexivity. Qed.

Lemma tramp_free_eq : forall b g,
  ZHooksS.tramp_free b g
  = Prog.MRet (tt, ZHooksS.gs_with g (ZHooksS.gs_tick g) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)
                     (ZHooksD.ZF b :: ZHooksS.gs_log g)).
Proof. reflexivity. Qed.

Lemma sys_step_eq : forall {A} (f : SysState.sysS -> Z -> A * Z * SysState.sysS) g,
  ZHooksS.sys_step f g
  = Prog.MRet (fst (fst (f (ZHooksS.gs_sys g) (ZHooksS.gs_errno g))),
               ZHooksS.gs_with g (ZHooksS.gs_tick g) (snd (f (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)))
                 (snd (fst (f (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)))) (ZHooksS.gs_log g)).
Proof.
  intros A f g. unfold ZHooksS.sys_step. destruct (f (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)) as [[r e'] s'].
  reflexivity.
Qed.

 



Definition gz_runLd {A : Type} (n : A -> Z) (j : Z) (garb : Z -> Z -> Z) (m : GH -> SMG A) (own : list N)
    (R : A -> list N -> Prop) : Prop :=
  forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) ->
    exists a gh' es, m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) own [] es
      /\ ZHooksS.gs_tick gh' = gz_tick_end (ZHooksS.gs_tick gh) es
      /\ Z.of_nat (GzRunS.gz_ntick es) <= n a
      /\ Forall ZLiftFacts.req_okT es
      /\ GzRunS.gz_peak 0 es <= j
      /\ SysState.sys_wf (ZHooksS.gs_sys gh')
      /\ R a (GzRunS.gz_kept own es).

Lemma gz_runLd_of_runL : forall {A} n j garb (m : GH -> SMG A) own R,
  gz_runL n j garb m own R -> gz_runLd (fun _ => n) j garb m own R.
Proof. intros A n j garb m own R H gh SW. exact (H gh SW). Qed.

Lemma gz_runLd_weaken : forall {A} (n n' : A -> Z) j j' garb (m : GH -> SMG A) own R R',
  (forall a, n a <= n' a) -> j <= j' -> (forall a kept, R a kept -> R' a kept) ->
  gz_runLd n j garb m own R -> gz_runLd n' j' garb m own R'.
Proof.
  intros A n n' j j' garb m own R R' Hn Hj HR H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  exists a, gh', es. repeat (split; [eassumption|]). split; [specialize (Hn a); lia|]. split; [exact Q|].
  split; [lia|]. split; [exact SW' | exact (HR _ _ R0)].
Qed.

Lemma gz_runL_of_runLd : forall {A} (n : A -> Z) N j garb (m : GH -> SMG A) own R,
  (forall a, n a <= N) -> gz_runLd n j garb m own R -> gz_runL N j garb m own R.
Proof.
  intros A n N j garb m own R HN H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  exists a, gh', es. repeat (split; [eassumption|]). split; [specialize (HN a); lia|]. split; [exact Q|].
  split; [exact P|]. split; [exact SW' | exact R0].
Qed.

Lemma gz_runS_of_runLd : forall {A} (n : A -> Z) N j garb (m : GH -> SMG A) own R,
  (forall a, n a <= N) -> gz_runLd n j garb m own R -> GzRunS.gz_runS N j garb m own R.
Proof. intros A n N j garb m own R HN H. apply gz_runS_of_runL. exact (gz_runL_of_runLd n N j garb m own R HN H). Qed.



Lemma gz_runLd_bind : forall {A B} (n1 n2 : A -> Z) j1 j2 N garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  0 <= j2 -> (forall a, n1 a + n2 a <= N) ->
  gz_runLd n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept -> gz_runL (n2 a) j2 garb (k a) kept R) ->
  gz_runL N (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 n2 j1 j2 N garb m k own R1 R J2 HN H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & SW1 & HR1).
  destruct (H2 a _ HR1 gh1 SW1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & SW2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, gz_tick_end_app; reflexivity|].
  split; [rewrite gz_ntick_app, Nat2Z.inj_add; specialize (HN a); lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split; [exact (gz_peak_app_le es1 es2 j1 j2 P1 P2 J2)|].
  split; [exact SW2|]. rewrite GzRunS.gz_kept_app. exact HR2.
Qed.



Lemma gz_rem1_perm_cong : forall b l l', Permutation l l' -> Permutation (GzRunS.gz_rem1 b l) (GzRunS.gz_rem1 b l').
Proof.
  intros b l l' P. destruct (in_dec N.eq_dec b l) as [H|H].
  - assert (H' : In b l') by (eapply Permutation_in; [exact P | exact H]).
    apply (Permutation_cons_inv (a := b)).
    eapply perm_trans; [apply Permutation_sym, gz_rem1_perm; exact H|].
    eapply perm_trans; [exact P | apply gz_rem1_perm; exact H'].
  - assert (H' : ~ In b l') by (intros X; apply H; eapply Permutation_in; [apply Permutation_sym; exact P | exact X]).
    rewrite (gz_rem1_notin b l H), (gz_rem1_notin b l' H'). exact P.
Qed.

Lemma gz_kept_perm : forall es own own', Permutation own own' ->
  Permutation (GzRunS.gz_kept own es) (GzRunS.gz_kept own' es).
Proof.
  induction es as [|e es IH]; intros own own' P; [exact P|].
  unfold GzRunS.gz_kept in *. cbn [fold_left]. apply IH.
  destruct e as [b r|i|b]; cbv beta iota.
  - apply Permutation_app_tail. exact P.
  - exact P.
  - apply gz_rem1_perm_cong. exact P.
Qed.

Lemma gz_runL_perm : forall {A} n j garb (m : GH -> SMG A) own own' R,
  Permutation own own' -> (forall a k k', Permutation k k' -> R a k -> R a k') ->
  gz_runL n j garb m own R -> gz_runL n j garb m own' R.
Proof.
  intros A n j garb m own own' R P HR H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & Pk & SW' & R0).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [eapply gz_events_ok_mono2;
          [exact EV | intros b Hb; left; eapply Permutation_in; [exact P | exact Hb] | intros b Hb; exact Hb]|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact Pk|]. split; [exact SW'|].
  exact (HR _ _ _ (gz_kept_perm es own own' P) R0).
Qed.

Lemma gz_runLd_perm : forall {A} (n : A -> Z) j garb (m : GH -> SMG A) own own' R,
  Permutation own own' -> (forall a k k', Permutation k k' -> R a k -> R a k') ->
  gz_runLd n j garb m own R -> gz_runLd n j garb m own' R.
Proof.
  intros A n j garb m own own' R P HR H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & Pk & SW' & R0).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [eapply gz_events_ok_mono2;
          [exact EV | intros b Hb; left; eapply Permutation_in; [exact P | exact Hb] | intros b Hb; exact Hb]|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact Pk|]. split; [exact SW'|].
  exact (HR _ _ _ (gz_kept_perm es own own' P) R0).
Qed.

 


Lemma gz_rem1_app_notin : forall b L extra, ~ In b extra ->
  GzRunS.gz_rem1 b (L ++ extra) = GzRunS.gz_rem1 b L ++ extra.
Proof.
  intros b L. induction L as [|x L IH]; intros extra H; cbn [app GzRunS.gz_rem1].
  - exact (gz_rem1_notin b extra H).
  - destruct (N.eqb x b); [reflexivity|]. cbn [app]. rewrite (IH extra H). reflexivity.
Qed.

 
Lemma gz_kept_frame : forall es L extra, (forall b, In b (GzRunS.gz_freed es) -> ~ In b extra) ->
  Permutation (GzRunS.gz_kept (L ++ extra) es) (GzRunS.gz_kept L es ++ extra).
Proof.
  induction es as [|e es IH]; intros L extra H; [unfold GzRunS.gz_kept; reflexivity|].
  unfold GzRunS.gz_kept in *. cbn [fold_left].
  destruct e as [b r|i|b]; cbv beta iota; cbn [GzRunS.gz_freed] in H.
  - eapply perm_trans; [apply gz_kept_perm | apply (IH (L ++ [b]) extra H)].
    rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
  - exact (IH L extra H).
  - rewrite (gz_rem1_app_notin b L extra (H b (or_introl eq_refl))).
    apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

 
Lemma gz_freed_of_notick : forall es t own g, GzRunS.gz_ntick es = O -> GzRunS.gz_events_ok t own g es ->
  forall b, In b (GzRunS.gz_freed es) -> In b own \/ In b g.
Proof.
  induction es as [|e es IH]; intros t own g N EV b Hb; [destruct Hb|].
  destruct e as [b' r|i|b']; cbn [GzRunS.gz_ntick] in N; try discriminate.
  cbn [GzRunS.gz_freed GzRunS.gz_events_ok] in Hb, EV. destruct EV as (Hb' & EV).
  destruct Hb as [E|Hb]; [subst b'; exact Hb' | exact (IH t own g N EV b Hb)].
Qed.

Lemma gz_runL_frame0 : forall {A} j garb (m : GH -> SMG A) own extra R,
  (forall b, In b extra -> ~ In b own) ->
  gz_runL 0 j garb m own R ->
  gz_runL 0 j garb m (own ++ extra) (fun a kept => exists k, R a k /\ Permutation kept (k ++ extra)).
Proof.
  intros A j garb m own extra R HD H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & SW' & R0).
  assert (N0 : GzRunS.gz_ntick es = O) by lia.
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [eapply gz_events_ok_mono2; [exact EV | intros b Hb; left; apply in_or_app; left; exact Hb | intros b Hb; exact Hb]|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact P|]. split; [exact SW'|].
  exists (GzRunS.gz_kept own es). split; [exact R0|].
  apply gz_kept_frame. intros b Hb Hx.
  destruct (gz_freed_of_notick es _ own [] N0 EV b Hb) as [Ho|[]]. exact (HD b Hx Ho).
Qed.

 


Lemma gz_rem1_length : forall b l, (length l <= S (length (GzRunS.gz_rem1 b l)))%nat.
Proof.
  intros b l. induction l as [|x l IH]; cbn [GzRunS.gz_rem1 length]; [lia|].
  destruct (N.eqb x b); cbn [length]; lia.
Qed.

Lemma gz_net_le_kept : forall es own,
  gz_net es <= Z.of_nat (length (GzRunS.gz_kept own es)) - Z.of_nat (length own).
Proof.
  induction es as [|e es IH]; intros own; [unfold GzRunS.gz_kept; cbn; lia|].
  unfold GzRunS.gz_kept in *. cbn [fold_left].
  destruct e as [b r|i|b]; cbv beta iota; cbn [gz_net].
  - specialize (IH (own ++ [b])). rewrite length_app in IH. cbn [length] in IH. lia.
  - exact (IH own).
  - specialize (IH (GzRunS.gz_rem1 b own)). pose proof (gz_rem1_length b own). lia.
Qed.

Lemma gz_runL_bind_net : forall {A B} n1 j1 (n2 j2 d : A -> Z) N J garb (m : GH -> SMG A) (k : A -> GH -> SMG B)
    own R1 R,
  (forall a, n1 + n2 a <= N) -> j1 <= J -> (forall a, d a + j2 a <= J) ->
  gz_runL n1 j1 garb m own R1 ->
  (forall a kept, R1 a kept ->
     Z.of_nat (length kept) - Z.of_nat (length own) <= d a /\ gz_runL (n2 a) (j2 a) garb (k a) kept R) ->
  gz_runL N J garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 d N J garb m k own R1 R HN HJ1 HJ2 H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & Q1 & P1 & SW1 & HR1).
  destruct (H2 a _ HR1) as (DL & H2').
  destruct (H2' gh1 SW1) as (b & gh2 & es2 & E2 & L2 & S2 & C2 & EV2 & T2 & N2 & Q2 & P2 & SW2 & HR2).
  exists b, gh2, (es1 ++ es2).
  split; [unfold ZIface.sbind; rewrite E1; cbn [Prog.mbind fst snd]; exact E2|].
  split; [rewrite L2, L1, rev_app_distr, app_assoc; reflexivity|].
  split; [rewrite S2, S1; reflexivity|]. split; [rewrite C2, C1; reflexivity|].
  split.
  { apply gz_events_ok_app. split; [exact EV1|]. rewrite <- T1.
    eapply gz_events_ok_mono2; [exact EV2 | | intros x []].
    intros x Hx. destruct (gz_kept_incl es1 own x Hx) as [Hx'|Hx']; [left; exact Hx'|].
    right. rewrite app_nil_r. apply in_rev. rewrite rev_involutive. exact Hx'. }
  split; [rewrite T2, T1, gz_tick_end_app; reflexivity|].
  split; [rewrite gz_ntick_app, Nat2Z.inj_add; specialize (HN a); lia|].
  split; [apply Forall_app; split; [exact Q1 | exact Q2]|].
  split.
  { rewrite gz_peak_app. replace (0 + gz_net es1) with (0 + gz_net es1) by reflexivity.
    rewrite gz_peak_shift. pose proof (gz_net_le_kept es1 own) as NK. specialize (HJ2 a). lia. }
  split; [exact SW2|]. rewrite GzRunS.gz_kept_app. exact HR2.
Qed.



Lemma gz_runL_of_runS_lfr : forall {A} n j garb (m : GH -> SMG A) own R,
  GzRunS.gz_runS n j garb m own R -> gz_lfr garb m -> gz_runL n j garb m own R.
Proof.
  intros A n j garb m own R H LF gh SW.
  assert (EQ : gs_app (ZHooksS.gs_with gh (ZHooksS.gs_tick gh) (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) [])
                 (ZHooksS.gs_log gh) = gh) by (destruct gh; reflexivity).
  destruct (H (ZHooksS.gs_with gh (ZHooksS.gs_tick gh) (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) []) eq_refl SW)
    as (a & gh0' & E & S & C & EV & T & N & Q & P & SW' & HR).
  pose proof (LF _ _ _ E (ZHooksS.gs_log gh)) as E'. rewrite EQ in E'.
  exists a, (gs_app gh0' (ZHooksS.gs_log gh)), (rev (ZHooksS.gs_log gh0')).
  split; [exact E'|].
  split; [unfold gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_log]; rewrite rev_involutive; reflexivity|].
  split; [unfold gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_sched32]; exact S|].
  split; [unfold gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_cfg]; exact C|].
  split; [exact EV|].
  split; [unfold gs_app, ZHooksS.gs_with; cbn [ZHooksS.gs_tick]; rewrite T; unfold gz_tick_end;
          rewrite gz_ntick_rev; reflexivity|].
  split; [rewrite gz_ntick_rev; exact N|].
  split; [apply Forall_rev; exact Q|].
  split; [exact P|]. split; [exact SW'|]. exact HR.
Qed.

 


Lemma short_count_range : forall m arg, 2 <= m -> 1 <= SysState.short_count m arg <= m - 1.
Proof.
  intros m arg H. unfold SysState.short_count. cbv zeta.
  destruct (_ =? 22); [|destruct (_ =? 23)];
  match goal with |- context [if ?k <? 1 then _ else _] => destruct (k <? 1) eqn:E1 end;
  try apply Z.ltb_ge in E1;
  match goal with |- context [if ?k >? ?b then _ else _] => destruct (k >? b) eqn:E2 end;
  try (apply Z.gtb_lt in E2); try (rewrite Z.gtb_ltb in E2; apply Z.ltb_ge in E2); lia.
Qed.

Lemma sys_write_res : forall s e fd src n bn, 0 <= n ->
  fst (fst (SysState.sys_write s e fd src n bn)) = -1 \/ 0 <= fst (fst (SysState.sys_write s e fd src n bn)) <= n.
Proof.
  intros s e fd src n bn N0. unfold SysState.sys_write.
  destruct (SysState.tick s SysState.K_WRITE) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [d|]; [|left; reflexivity].
  destruct (SysState.d_acc d =? SysState.O_RDONLY); [left; reflexivity|].
  destruct (n >? SysState.SSIZE_MAX); [left; reflexivity|].
  destruct (SysState.rw_overflows (SysState.d_off d) n); [left; reflexivity|].
  destruct (n =? 0) eqn:EN.
  { apply Z.eqb_eq in EN. subst n.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; lia. }
  apply Z.eqb_neq in EN.
  match goal with |- context [if ?p >=? SysState.INT64_MAX then _ else _] => destruct (p >=? SysState.INT64_MAX) eqn:EP end;
    [left; reflexivity|].
  rewrite Z.geb_leb in EP. apply Z.leb_gt in EP.
  destruct bn; [left; reflexivity|].
  match goal with |- context [if ?w >? SysState.INT64_MAX - ?p then _ else _] =>
    set (P := p) in *; set (W0 := w) in * end.
  assert (W1 : 1 <= W0 <= n).
  { subst W0. destruct (n <? SysState.MAX_RW_COUNT) eqn:EM; [apply Z.ltb_lt in EM; lia|].
    apply Z.ltb_ge in EM. unfold SysState.MAX_RW_COUNT in *. lia. }
  set (W := if W0 >? SysState.INT64_MAX - P then SysState.INT64_MAX - P else W0).
  assert (W2 : 1 <= W <= n).
  { subst W. destruct (W0 >? SysState.INT64_MAX - P) eqn:EW; [rewrite Z.gtb_ltb in EW; apply Z.ltb_lt in EW; lia | lia]. }
  clearbody W.
  repeat match goal with
         | |- context [if ?w >=? 2 then _ else _] =>
             destruct (w >=? 2) eqn:E2; [rewrite Z.geb_leb in E2; apply Z.leb_le in E2;
                                          pose proof (short_count_range w (SysState.entry_arg SysState.K_WRITE en) E2) |]
         | |- context [if ?c then _ else _] => destruct c
         end; cbn [fst]; lia.
Qed.

 
Lemma gz_runL_write_res : forall garb fd bs own R, Forall (fun b => 0 <= b < 256) bs ->
  (forall r, r = -1 \/ 0 <= r <= ZIface.zlength bs -> R r own) ->
  gz_runL 0 0 garb (fun hk => ZHooksS.gh_write hk fd bs) own R.
Proof.
  intros garb fd bs own R BS HR gh SW. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_write]. unfold ZHooksS.sys_step.
  assert (N0 : 0 <= ZIface.zlength bs) by (unfold ZIface.zlength; lia).
  match goal with |- context [SysState.sys_write ?s0 ?e0 ?f0 ?b0 ?n0 ?u0] =>
    pose proof (sys_write_res s0 e0 f0 b0 n0 u0 N0) as RB;
    pose proof (SysStateBody.sys_write_wf s0 e0 f0 b0 n0 u0 SW BS N0) as W;
    destruct (SysState.sys_write s0 e0 f0 b0 n0 u0) as [[r e'] s'] eqn:EF
  end.
  cbn [fst snd] in RB, W.
  eexists _, _, []. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [cbn; lia|]. split; [constructor|]. split; [cbn; lia|].
  split; [cbn [ZHooksS.gs_with ZHooksS.gs_sys]; exact W | exact (HR _ RB)].
Qed.

Lemma gz_totL_write_res : forall garb fd bs (R : Z -> Prop),
  (forall r, r = -1 \/ 0 <= r <= ZIface.zlength bs -> R r) ->
  gz_totL garb (fun hk => ZHooksS.gh_write hk fd bs) R.
Proof.
  intros garb fd bs R HR gh. unfold ZHooksS.hooksS. cbn [ZHooksS.gh_write]. unfold ZHooksS.sys_step.
  assert (N0 : 0 <= ZIface.zlength bs) by (unfold ZIface.zlength; lia).
  match goal with |- context [SysState.sys_write ?s0 ?e0 ?f0 ?b0 ?n0 ?u0] =>
    pose proof (sys_write_res s0 e0 f0 b0 n0 u0 N0) as RB;
    destruct (SysState.sys_write s0 e0 f0 b0 n0 u0) as [[r e'] s'] eqn:EF
  end.
  cbn [fst snd] in RB.
  eexists _, _, []. split; [reflexivity|]. split; [reflexivity|]. split; [constructor | exact (HR _ RB)].
Qed.

 


Section BlockIds.
  Context {ptr : Type}.
  Definition blocks_ids_ok (bl : list (N * (ptr * Z))) (n : Z) : Prop :=
    Forall (fun x => Z.of_N (fst x) < n) bl /\ NoDup (map fst bl).

  Lemma blocks_ids_mono : forall bl n n', blocks_ids_ok bl n -> n <= n' -> blocks_ids_ok bl n'.
  Proof.
    intros bl n n' [F N] L. split; [|exact N].
    eapply Forall_impl; [|exact F]. intros x H. cbv beta in *. lia.
  Qed.

   
  Lemma blocks_ids_cons : forall bl n b (x : ptr * Z) n',
    blocks_ids_ok bl n -> n <= Z.of_N b < n' -> blocks_ids_ok ((b, x) :: bl) n'.
  Proof.
    intros bl n b x n' [F N] [L1 L2]. split.
    - constructor; [cbn; lia|]. eapply Forall_impl; [|exact F]. intros y H. cbv beta in *. lia.
    - cbn [map fst]. constructor; [|exact N]. intros HIn. apply in_map_iff in HIn as ([b' y] & E & HIn).
      cbn in E. subst b'. rewrite Forall_forall in F. specialize (F _ HIn). cbn in F. lia.
  Qed.

  Lemma blk_remove_sub : forall (b : N) (bl : list (N * (ptr * Z))) x,
    In x (map fst (ZHooksD.blk_remove b bl)) -> In x (map fst bl).
  Proof.
    intros b bl. induction bl as [|[b' y] bl IH]; intros x H; cbn [ZHooksD.blk_remove] in H; [exact H|].
    destruct (N.eqb b' b); cbn [map fst] in *; [right; exact H|].
    destruct H as [H|H]; [left; exact H | right; exact (IH _ H)].
  Qed.

   
  Lemma blocks_ids_remove : forall bl n b, blocks_ids_ok bl n -> blocks_ids_ok (ZHooksD.blk_remove b bl) n.
  Proof.
    intros bl. induction bl as [|[b' y] bl IH]; intros n b [F N]; cbn [ZHooksD.blk_remove].
    - split; constructor.
    - inversion F as [|? ? Fh Ft]; subst. cbn [map fst] in N. inversion N as [|? ? Nh Nt]; subst.
      destruct (N.eqb b' b).
      + split; assumption.
      + destruct (IH n b (conj Ft Nt)) as [F' N']. split; [constructor; assumption|].
        cbn [map fst]. constructor; [|exact N']. intros HIn. apply Nh. exact (blk_remove_sub b bl b' HIn).
  Qed.
End BlockIds.
