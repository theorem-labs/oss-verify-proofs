(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf GzRunS GzRunFacts SysState
     ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz DinvKeep35 LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdDinvS GzRdRun39.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).



Lemma zliftS_valW_J : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own
    (R : A -> list N -> Prop) (d0 : DS), 0 <= n -> GzRunFacts.gz_runL n j garb m own R ->
  List.NoDup own -> Forall (fun b => Z.of_N b < d_alloc_n d0) own ->
  dinv d0 -> OKG d0 -> SysState.sys_wf (zt_sys (d_t d0)) -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m)
     (fun a d => (exists kept, R a kept /\ List.NoDup kept) /\ MJ n d0 d).
Proof.
  intros A n j garb m own R d0 Hn RL NDo Lo Hd Ho Hwf Hroom.
  pose proof (gzlogD_of_runL n j garb m own R Hn RL) as LOG.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d0 Hd) as Hpc.
  destruct (RL (ZHooksS.gs0 d0) Hwf) as (a0 & g0 & es & E0 & _ & _ & _ & Ev & _ & Nt & _ & _ & _ & HR).
  cbn [ZHooksS.gs0 ZHooksS.gs_tick] in Ev.
  destruct (DinvKeepGz.events_ids _ _ _ _ Ev ltac:(lia) ltac:(lia)) as [Fz NDz].
  assert (NDk : List.NoDup (GzRunS.gz_kept own es)).
  { apply DinvKeep35.gz_kept_nodup. apply NoDup_app; [exact NDo| exact NDz|].
    intros x Hx Hz. pose proof (proj1 (Forall_forall _ _) Lo x Hx) as H1. pose proof (proj1 (Forall_forall _ _) Fz x Hz) as H2.
    cbv beta in H1, H2. lia. }
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) as [[a g]|bs k|code|k] eqn:Em; try discriminate E0.
  injection E0 as Ea Eg. subst a0 g0.
  destruct (LOG (ZHooksS.gs0 d0) a g eq_refl Hwf ltac:(cbn; lia) ltac:(cbn; lia) Em) as [Ht Hids].
  cbn [ZHooksS.gs0 ZHooksS.gs_tick] in Ht, Hids.
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply dT_modify_bind. apply dT_ret.
  intros d ->.
  split; [exists (GzRunS.gz_kept own es); exact (conj HR NDk)|].
  pose proof (dinv_lift d0 (ZHooksS.gs_log g) ps (ZHooksS.gs_tick g) Hd ltac:(lia) Hl Hids) as D'.
  split; [destruct D' as [W0 L A' H00 HBY HID]; destruct W0; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OKG_eqh; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma zliftSW_val : forall {A B} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) own
    (R : A -> list N -> Prop) (g : A -> MDP B) k (d0 d1 : DS) (Q : B -> DS -> Prop),
  W k d0 d1 -> SysState.sys_wf (zt_sys (d_t d1)) -> 0 <= n -> k + n <= ARM_TICKS_MAX ->
  GzRunFacts.gz_runL n j garb m own R -> List.NoDup own -> Forall (fun b => Z.of_N b < d_alloc_n d1) own ->
  (forall a d2, (exists kept, R a kept /\ List.NoDup kept) -> W (k + n) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) g) Q.
Proof.
  intros A B n j garb m own R g k d0 d1 Q W1 Hwf Hn Hk RL NDo Lo Hg. pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & Hk0).
  eapply (stepW_at _ g n k d0 d1 (fun a => exists kept, R a kept /\ List.NoDup kept) Q W1 Hn).
  - apply (zliftS_valW_J n j garb m own R d1 Hn RL NDo Lo D1 O1 Hwf). destruct F1. unfold ARM_TICKS_MAX in *. lia.
  - exact Hg.
Qed.

 
Lemma hget_slot_at : forall (d1 : DS), dinv d1 -> OKG d1 ->
  dT (fun d => d = d1) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
     (fun w d => forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d1) h_empty).
Proof.
  intros d1 Hd Ho. unfold dsl_hget.
  eapply dT_bind; [exact (JK_of _ _ _ (choice_J _) (KH_choice _) (KB_choice _) d1 Hd Ho)|]. intros start.
  apply dT_pure. intros d2 [[_ _] [Eh _]]. cbv beta.
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start K_GZ (d_h d2)) as [slot|]; cbn [fst snd].
  - intros slot' e E. injection E as E1 E2. subst slot'. rewrite <- E2. congruence.
  - intros slot' e E. discriminate E.
Qed.

Lemma gz_slot_ids_lt : forall (d : DS) slot g, dinv d -> Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) ->
  h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> Forall (fun b => Z.of_N b < d_alloc_n d) (GzStateS.gz_blks g).
Proof.
  intros d slot g D P E. apply Forall_forall. intros b Hb.
  assert (Hin : In b (LibInvD.slots_blks (d_h d))).
  { unfold LibInvD.slots_blks. apply in_flat_map. exists (nthN slot (d_h d) h_empty). split.
    - rewrite nthN_nth in E |- *.
      destruct (nth_in_or_default (N.to_nat slot) (d_h d) h_empty) as [Hi| Edf]; [exact Hi|].
      rewrite Edf in E. cbn in E. discriminate E.
    - rewrite E. exact Hb. }
  apply (Permutation_in _ (Permutation_sym P)) in Hin.
  destruct (di_ids _ D) as [F _]. apply in_map_iff in Hin. destruct Hin as ([b' x] & Eb & Hx). cbn in Eb. subst b'.
  exact (proj1 (Forall_forall _ _) F _ Hx).
Qed.

Section GzReadDinv39.
  Hypothesis GZREAD_RUN : GzRdRun39.gzread_run_stmt.
  Hypothesis GZCLOSE_RUN : GzCloseRunNoWf.gzclose_run_nowf_stmt.

   
  Theorem ad_step_39 :
    keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
      (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).
  Proof using GZREAD_RUN GZCLOSE_RUN.
    pose proof (DinvKeepGz.KGZ_J_of_run GZCLOSE_RUN) as KG.
    match goal with |- keeps_dinv ?P ?m => change (dT P m (fun _ d => dinv d)) end.
    apply dT_at. intros d0 (D & R & Hp).
    pose proof (DPRE_okg d0 Hp) as O. pose proof (DPRE_sys d0 Hp) as SW. pose proof (DPRE_perm d0 Hp) as PM.
    pose proof (DPRE_wq d0 Hp) as WQ0. pose proof (DPRE_ui d0 Hp) as UI0. pose proof (DPRE_wb d0 Hp) as WB0.
    unfold GzReadArmS.op_gz_read.
     
    assert (HG : dT (fun d => d = d0) (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz K_GZ)
                   (fun w d => ((forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
                                  (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
                                  (forall g, h_p e = Some (ZO_gz g) -> GzRdDinvS.rd_entry g))
                                /\ (forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d0) h_empty))
                               /\ MJ 0 d0 d)).
    { eapply dT_conseq; [exact (dT_and _ _ _ _ (GzRdDinvS.hget_rd_at d0 D O WQ0 UI0 WB0) (hget_slot_at d0 D O))
                        | intros d E; exact E|].
      intros w d [[A M] B]. exact (conj (conj A B) M). }
    eapply (stepWK_at _ _ 0 0 d0 d0 _ _ (WK_start d0 D O R) ltac:(lia) HG (KB_hget K_GZ)).
    intros w d2 [Vw Vs] WK2.
     
    eapply (stepWK _ _ 0 (0 + 0) d0 d2 _ _ WK2 ltac:(lia) (bounded_J SC_IO) (KB_bounded SC_IO)).
    intros b d3 _ WK3.
    eapply (stepWK _ _ 0 (0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) flag_J KB_flag).
    intros keepit d4 _ WK4.
    destruct w as [[slot e]|]; [| eapply retW; exact (proj1 WK4)].
    destruct (Vw slot e eq_refl) as (Hn & _ & Hok).
    pose proof (Vs slot e eq_refl) as Ee.
    destruct (h_p e) as [o|] eqn:Ep; [| eapply retW; exact (proj1 WK4)].
    destruct o as [bs|bs|z ds|z st|g|fd]; try (eapply retW; exact (proj1 WK4)).
    pose proof (Hok g eq_refl) as HE.
     
    assert (NDo : List.NoDup (GzStateS.gz_blks g)) by exact (proj1 (proj1 HE)).
    assert (Lo : Forall (fun b0 => Z.of_N b0 < d_alloc_n d4) (GzStateS.gz_blks g)).
    { assert (E0 : h_p (nthN slot (d_h d0) h_empty) = Some (ZO_gz g)) by (rewrite <- Ee; exact Ep).
      pose proof (gz_slot_ids_lt d0 slot g D PM E0) as L0.
      pose proof (mf_alloc_n _ _ _ (proj2 (proj2 (proj1 (proj1 WK4))))) as MA.
      eapply Forall_impl; [| exact L0]. cbv beta. intros b0 Hb0. lia. }
    cbv zeta.
    destruct (GZREAD_RUN g (Z.of_N b) HE (N2Z.is_nonneg b)) as [j RUN].
     
    eapply (zliftSW_val GzRdRun39.GZREAD_RUN_TICKS j ZHooksD.G0 _ _ _ _ (0 + 0 + 0 + 0) d0 d4 _ (proj1 WK4)
              (WK_sys _ _ _ WK4 SW) ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS; lia)
              ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS, ARM_TICKS_MAX; lia) RUN NDo Lo).
    intros [[r bytes] g'] d5 [kept [[_ Hcl] Hnd]] W5. cbn [snd] in Hcl. pose proof (Hcl Hnd) as Hc. cbv beta iota zeta.
     
    eapply (stepW _ _ 0 _ d0 d5 _ _ W5 ltac:(lia)
              (hstore_J slot K_GZ (ZO_gz g') (h_n e) ltac:(unfold K_GZ; lia) Hn
                 ltac:(unfold hbytes_ok; intros bs' [E|E]; discriminate E)
                 ltac:(intros g0 E; injection E as <-; exact Hc))).
    intros [] d6 _ W6.
     
    unfold znote. eapply (noteW _ _ _ d0 d6 _ W6); [unfold GzRdRun39.GZREAD_RUN_TICKS, ARM_TICKS_MAX; lia|].
    intros d7 W7.
     
    eapply (dT_bind _ _ _ (fun _ d => W (0 + 0 + 0 + 0 + GzRdRun39.GZREAD_RUN_TICKS + 0 + 1 + 1 + GZCLOSE_TICKS_S) d0 d)).
    - destruct (0 <? r).
      + unfold zreport, DslPrimD.dsl_report.
        eapply (noteW _ _ _ d0 d7 _ W7); [unfold GzRdRun39.GZREAD_RUN_TICKS, ARM_TICKS_MAX; lia|].
        intros d8 W8.
        destruct keepit.
        * eapply dT_conseq;
            [exact (keepW K_RAW bytes _ d0 d8 KG W8
                      ltac:(unfold GzRdRun39.GZREAD_RUN_TICKS, GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia) ltac:(unfold K_RAW; lia)
                      (or_introl eq_refl))
            | intros d E; exact E| intros a d W9; exact W9].
        * apply dT_ret. intros d ->. eapply W_mono; [exact W8| unfold GZCLOSE_TICKS_S; lia].
      + apply dT_ret. intros d ->. eapply W_mono; [exact W7| unfold GZCLOSE_TICKS_S; lia].
    - intros _. apply dT_at. intros d9 W9. eapply retW; exact W9.
  Qed.
End GzReadDinv39.
