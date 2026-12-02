(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv
  LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD ZArmsGenS48 LibInvZtEs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSD ZArmsWalkS GzRunsAllD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma zt_set_sys_errno_same : forall (t : zt) s, zt_set_errno (zt_set_sys t s) (zt_errno t) = zt_set_sys t s.
Proof. intros [] s. reflexivity. Qed.

 
Lemma forget_first_cases : forall kind same (hs : list (handle zobj)),
  forget_first kind same hs = hs \/
  exists n o, (n < length hs)%nat /\ h_p (nth n hs h_empty) = Some o /\ same o = true /\
              forget_first kind same hs = set_nth n hs h_empty.
Proof.
  intros kind same hs. induction hs as [|e r IH]; [left; reflexivity|].
  cbn [forget_first].
  destruct ((h_kind e =? kind) && match h_p e with Some o => same o | None => false end)%bool eqn:C.
  - right. apply andb_true_iff in C as [_ C]. destruct (h_p e) as [o|] eqn:Ep; [|discriminate C].
    exists 0%nat, o. cbn [length nth set_nth]. split; [lia|]. split; [exact Ep|]. split; [exact C| reflexivity].
  - destruct IH as [E|(n & o & Hn & Hp & Hs & E)].
    + left. rewrite E. reflexivity.
    + right. exists (S n), o. cbn [length nth set_nth]. split; [lia|]. split; [exact Hp|]. split; [exact Hs|].
      rewrite E. reflexivity.
Qed.

 
Lemma first_free_range : forall (l : list SysState.desc) j i, SysState.first_free l j = Some i -> j <= i < j + Z.of_nat (length l).
Proof.
  intros l. induction l as [|x r IH]; intros j i H; cbn [SysState.first_free] in H; [discriminate H|].
  destruct (SysState.d_used x =? 0); [injection H as <-; cbn [length]; lia|].
  apply IH in H. cbn [length]. lia.
Qed.
Lemma sysm_open_fd_lt : forall s e flags, fst (fst (SysState.sysm_open s e flags)) < 2 ^ 64.
Proof.
  intros s e flags. unfold SysState.sysm_open. destruct (negb (SysState.open_check s flags =? 0)); [cbn; lia|].
  unfold SysState.open_commit.
  match goal with |- context [SysState.first_free ?l 0] => destruct (SysState.first_free l 0) as [i|] eqn:F end; [|cbn; lia].
  apply first_free_range in F. rewrite length_firstn in F. cbn [fst]. unfold SysState.FD_BASE, SysState.NFD in *. lia.
Qed.

Section SysArmsP.
  Variable zstepD : N -> MDP Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv.
  Hypothesis LZ : LI_ZT_ES_law libinv.

  #[local] Abbreviation MP := (ArmKitP.MP libinv).
  #[local] Abbreviation ST X k d0 := (stG X (MP k d0)).
  #[local] Abbreviation bind_mf := (ArmKitP.bind_mf libinv).
  #[local] Abbreviation ret_mf := (ArmKitP.ret_mf libinv).
  #[local] Abbreviation step_mf := (ArmKitP.step_mf libinv).
  #[local] Abbreviation stepk_mf := (ArmKitP.stepk_mf libinv).
  #[local] Abbreviation ret_rc_mf := (ArmKitP.ret_rc_mf libinv).
  #[local] Abbreviation tput_mf := (ArmKitP.tput_mf libinv).
  #[local] Abbreviation note_step_mf := (ArmKitP.note_step_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_choice_mf := (ArmKitP.dsl_choice_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_take_mf := (ArmKitP.dsl_take_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_bounded_mf := (ArmKitP.dsl_bounded_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_fill_mf := (ArmKitP.dsl_fill_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_hget_mfv := (ArmKitP.dsl_hget_mfv zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_u8_mf := (ArmKitP.dsl_u8_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_dup_mfv := (ArmKitP.dsl_dup_mfv zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_hput_mf := (ArmKitP.dsl_hput_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).

   
  Lemma tget_same : forall X (d0 : DS),
    dspecP (atG X d0) (@tget PState bptr zt zobj) (stGv X (fun t d' => t = d_t d0 /\ d' = d0)).
  Proof using.
    intros X d0. unfold tget. eapply resG_stGv; [apply pure_G; reflexivity|]. cbn [fst snd]. split; reflexivity.
  Qed.

   
  Lemma tput_sys_errno_mf : forall {B} s e (g : unit -> MDP B) X k (d0 d1 : DS) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> (forall d2, MP k d0 d2 -> dspecP (atG X d2) (g tt) Q) ->
    dspecP (atG X d1) (bindD (@tput PState bptr zt zobj (zt_set_errno (zt_set_sys (d_t d1) s) e)) g) Q.
  Proof using LZ.
    intros B s e g X k d0 d1 Q M1 Hg. pose proof M1 as (D1 & L1 & F1).
    eapply bind_stG; [apply tput_mf; [exact D1| apply LZ; exact L1| destruct F1; lia]|].
    intros [] d3 (D3 & L3 & F3). apply Hg. split; [exact D3|]. split; [exact L3|].
    replace k with (k + 0) by lia. eapply mf_trans; [exact F1| exact F3| destruct F1; lia| lia].
  Qed.
  Lemma tput_sys_mf : forall {B} s (g : unit -> MDP B) X k (d0 d1 : DS) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> (forall d2, MP k d0 d2 -> dspecP (atG X d2) (g tt) Q) ->
    dspecP (atG X d1) (bindD (@tput PState bptr zt zobj (zt_set_sys (d_t d1) s)) g) Q.
  Proof using LZ.
    intros B s g X k d0 d1 Q M1 Hg. rewrite <- (zt_set_sys_errno_same (d_t d1) s).
    exact (tput_sys_errno_mf s _ g X k d0 d1 Q M1 Hg).
  Qed.

   
  Lemma specP_of_walk : forall (m : MDP Z) k (d : DS) (X : list bptr), 239 * k <= ARM_OUT_MAX ->
    dspecP (atG X d) m (stGv X (fun rc d' => MP k d d' /\ 0 <= rc <= 2)) ->
    mspecP (GI (dheld d ++ X)) (m d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using.
    intros m k d X Hk W. eapply mspecP_conseq; [exact (W d)| intros s mo HG; split; [reflexivity| exact HG]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] HG]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|].
    split; [| exact Hrc]. eapply mf_arm_frame; [exact F| exact Hk].
  Qed.

   
  Lemma sys_plan_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps) (stGv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_sys_plan.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mf_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros k d1 M1.
    eapply (step_mf _ _ X 0 d0 d1 _ M1); [intros; apply dsl_take_mf; auto|]. intros e d2 M2.
    eapply bind_stGv; [apply tget_same|]. intros t d3 [-> ->]. cbv beta.
    eapply (tput_sys_mf _ _ X 0 d0 d2 _ M2). intros d4 M4. unfold zreport, dsl_report.
    eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d5 M5.
    apply (ret_rc_mf X 1); [exact M5| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma file_set_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (@SysArmsS.op_file_set PState bptr ps_so set_so_ps) (stGv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_file_set.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mf_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros src d1 M1.
    eapply (step_mf _ _ X 0 d0 d1 _ M1).
    { intros d D L P. destruct (src =? 0)%N.
      - eapply (bind_mf _ _ X 0 0); [apply dsl_take_mf; auto| | lia| lia].
        intros e d' (D' & L' & F'). apply ret_mf; [exact D'| exact L'| destruct F'; lia].
      - destruct (src =? 1)%N.
        + eapply (bind_mf _ _ X 0 0); [apply dsl_bounded_mf; auto| | lia| lia].
          intros n d' (D' & L' & F'). destruct (n =? 0)%N; [apply ret_mf; [exact D'| exact L'| destruct F'; lia]|].
          eapply (bind_mf _ _ X 0 0); [apply dsl_fill_mf; [exact D'| exact L'| destruct F'; lia]| | lia| lia].
          intros bs d'' (D'' & L'' & F''). apply ret_mf; [exact D''| exact L''| destruct F''; lia].
        + eapply bind_stGv; [apply dsl_hget_mfv; auto|]. intros w d' [M' _]. eapply resG_stG; [apply ret_G| exact M']. }
    intros po d2 M2. destruct po as [p|]; [| apply (ret_rc_mf X 0); [exact M2| lia| unfold DSL_SKIP; lia]].
    eapply bind_stGv; [apply tget_same|]. intros t d3 [-> ->]. cbv beta.
    destruct (SysState.sysm_file_set (zt_sys (d_t d2)) p (Z.of_nat (length p)) false) as [r s'].
    eapply (tput_sys_mf s' _ X 0 d0 d2 _ M2). intros d4 M4.
    destruct (negb (r =? 0)); [apply (ret_rc_mf X 0); [exact M4| lia| unfold DSL_SKIP; lia]|].
    unfold znote. eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d5 M5. apply (ret_rc_mf X 1); [exact M5| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma keep_capD_mf : forall X (d0 : DS) kind cap p, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 -> (kind = K_RAW \/ kind = K_ZBUF) -> Z.of_N cap < 2^64 ->
    dspecP (atG X d0) (keep_capD raw_malloc raw_free kind cap p) (ST X GZCLOSE_TICKS_S d0).
  Proof using AM.
    intros X d0 kind cap p Hd Hl Hpc Hroom Hk Hcap. unfold keep_capD.
    destruct p as [|b p']; [apply (ArmKitP.weaken_mf libinv _ X 0); [apply ret_mf; auto| unfold GZCLOSE_TICKS_S; lia]|].
    eapply (bind_stGv _ _ X _ (fun q d1 => MP 0 d0 d1 /\ forall bs, q = Some bs -> bs = map byte_of (ltakeN cap (b :: p')) ++ repeatN 0 0));
      [apply dsl_dup_mfv; auto|].
    intros q d1 [M1 Hq]. pose proof M1 as (D1 & L1 & F1). destruct q as [bs|].
    - specialize (Hq bs eq_refl). eapply (stepk_mf _ _ X 0 GZCLOSE_TICKS_S d0 d1 _ M1); [lia| unfold GZCLOSE_TICKS_S; lia| |].
      + apply dsl_hput_mf; [exact D1| exact L1| destruct F1; lia| destruct F1; lia
                           | unfold obj_of_kind; destruct (kind =? K_ZBUF); reflexivity
                           | destruct Hk as [->| ->]; cbv; split; discriminate| |].
        * rewrite Hq. split; [lia|]. rewrite lengthN_length, length_app, length_map, repeatN_repeat, repeat_length.
          pose proof (length_ltakeN_le cap (b :: p')). lia.
        * unfold obj_of_kind. rewrite Hq, repeatN_repeat. destruct (kind =? K_ZBUF); cbn [zobj_bytes];
            (apply Forall_app; split; [apply map_byte_of_bytes| constructor]).
      + intros slot d2 M2. eapply resG_stG; [apply ret_G|]. replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by lia. exact M2.
    - eapply resG_stG; [apply ret_G|]. pose proof (mf_mono _ GZCLOSE_TICKS_S _ _ F1 ltac:(unfold GZCLOSE_TICKS_S; lia)).
      split; [exact D1| split; [exact L1| assumption]].
  Qed.

   
  Lemma forget_fd_mf : forall X (d0 : DS) fd, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecP (atG X d0) (@modify PState bptr zt zobj (fun d : dstate bptr zt zobj => sd_h d (forget_fd fd (d_h d)))) (ST X 0 d0).
  Proof using AM.
    intros X d0 fd Hd Hl Hpc. eapply resG_stG; [apply modify_G; reflexivity|]. cbv beta. unfold forget_fd.
    destruct (forget_first_cases K_FD (same_fd fd) (d_h d0)) as [E|(n & o & Hn & Hp & Hs & E)]; rewrite E.
    - assert (EQ : sd_h d0 (d_h d0) = d0) by (destruct d0; reflexivity). rewrite EQ.
      split; [exact Hd|]. split; [exact Hl| apply mf_refl; [lia| exact Hpc]].
    - assert (EH : sd_h d0 (set_nth n (d_h d0) h_empty) = hclr (N.of_nat n) d0).
      { unfold hclr. rewrite set_nthN_set_nth, Nat2N.id. reflexivity. }
      rewrite EH. split; [eapply dinv_clear_slot; exact Hd|]. split.
      + apply (li_clear _ _ _ _ _ AM); [exact Hl|]. rewrite nthN_nth, Nat2N.id, Hp.
        unfold same_fd in Hs. destruct o; try discriminate Hs. reflexivity.
      + unfold hclr. destruct d0; constructor; cbn in *; try reflexivity; try lia. all: try (exists []; reflexivity).
  Qed.

   
  Lemma file_get_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps)
           (stGv X (fun rc d' => MP (1 + 1 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2)).
  Proof using AM.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_file_get.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mf_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros c d1 M1. cbv zeta.
    eapply bind_stGv; [apply tget_same|]. intros t d2 [-> ->]. cbv beta zeta.
    destruct (SysState.sysm_file_get (zt_sys (d_t d1)) (Z.of_N FILE_GET_MAX) false) as [n bs].
    unfold znote. eapply (note_step_mf _ X 0 d0 d1); [exact M1| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d3 M3. unfold zreport, dsl_report.
    eapply (note_step_mf _ X (0 + 1) d0 d3); [exact M3| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d4 M4.
    pose proof M4 as (D4 & L4 & F4).
    eapply (stepk_mf _ _ X (0 + 1 + 1) GZCLOSE_TICKS_S d0 d4 _ M4); [lia| unfold GZCLOSE_TICKS_S; lia| |].
    - apply keep_capD_mf; [exact D4| exact L4| destruct F4; lia| destruct F4; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia
                          | destruct (c =? 0)%N; [left| right]; reflexivity| unfold FILE_GET_MAX; lia].
    - intros [] d5 M5. apply (ret_rc_mf X (0 + 1 + 1 + GZCLOSE_TICKS_S)); [exact M5| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma file_unlink_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps) (stGv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_file_unlink.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mf_refl; lia]]).
    eapply bind_stGv; [apply tget_same|]. intros t d1 [-> ->]. cbv beta.
    destruct (SysState.sysm_unlink (zt_sys (d_t d0))) as [r s'].
    eapply (tput_sys_mf s' _ X 0 d0 d0 _ M0). intros d2 M2.
    unfold znote. eapply (note_step_mf _ X 0 d0 d2); [exact M2| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d3 M3. apply (ret_rc_mf X 1); [exact M3| lia| destruct (r =? 0); unfold DSL_OK, DSL_SKIP; lia].
  Qed.

   
  Lemma sys_stat_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps) (stGv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_sys_stat.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mf_refl; lia]]).
    eapply bind_stGv; [apply tget_same|]. intros t d1 [-> ->]. cbv beta zeta.
    unfold znote. eapply (note_step_mf _ X 0 d0 d0); [exact M0| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d2 M2. apply (ret_rc_mf X 1); [exact M2| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma fd_open_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps)
           (stGv X (fun rc d' => MP (0 + 1 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_fd_open.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mf_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros acc d1 M1.
    eapply (step_mf _ _ X 0 d0 d1 _ M1); [intros; apply dsl_u8_mf; auto|]. intros b d2 M2. cbv zeta.
    eapply bind_stGv; [apply tget_same|]. intros t d3 [-> ->]. cbv beta.
    destruct (SysState.sysm_open (zt_sys (d_t d2)) 0 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b 63))) as [[r e'] s'] eqn:Eo.
    eapply (tput_sys_errno_mf s' e' _ X 0 d0 d2 _ M2). intros d4 M4. cbv zeta.
    unfold znote. eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d5 M5. destruct (r <? 0) eqn:Er.
    { apply (ret_rc_mf X (0 + 1)); [exact M5| unfold GZCLOSE_TICKS_S; lia| unfold DSL_LIBERR; lia]. }
    pose proof (sysm_open_fd_lt (zt_sys (d_t d2)) 0 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b 63))) as Hlt.
    rewrite Eo in Hlt. cbn [fst] in Hlt. apply Z.ltb_ge in Er. pose proof M5 as (D5 & L5 & F5).
    eapply (stepk_mf _ _ X (0 + 1) GZCLOSE_TICKS_S d0 d5 _ M5); [lia| unfold GZCLOSE_TICKS_S; lia| |].
    - apply dsl_hput_mf; [exact D5| exact L5| destruct F5; lia| destruct F5; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia
                         | reflexivity| unfold K_FD; lia| lia| cbn; constructor].
    - intros slot d6 M6. apply (ret_rc_mf X (0 + 1 + GZCLOSE_TICKS_S)); [exact M6| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma fd_close_mf : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecP (atG X d0) (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps) (stGv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_fd_close.
    eapply bind_stGv; [apply dsl_hget_mfv; auto|]. intros w d1 [M1 _].
    destruct w as [[slot e]|]; [| apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]].
    destruct (h_p e) as [o|]; [| apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]].
    cbv zeta. eapply bind_stGv; [apply tget_same|]. intros t d2 [-> ->]. cbv beta.
    destruct (SysState.sysm_close (zt_sys (d_t d1)) 0 (h_n e)) as [[r e'] s'].
    eapply (tput_sys_errno_mf s' e' _ X 0 d0 d1 _ M1). intros d3 M3. cbv zeta.
    eapply (step_mf _ _ X 0 d0 d3 _ M3); [intros; apply forget_fd_mf; auto|]. intros [] d4 M4.
    unfold znote. eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d5 M5. apply (ret_rc_mf X 1); [exact M5| lia| destruct (r =? 0); unfold DSL_OK, DSL_LIBERR; lia].
  Qed.

   
  Ltac spec_close W := intros d X Hd Hl Hr; eapply specP_of_walk; [| apply W; assumption];
    unfold ARM_OUT_MAX, ARM_NOTES_MAX, GZCLOSE_TICKS_S; lia.
  Theorem sys_plan_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_close sys_plan_mf. Qed.
  Theorem file_set_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@SysArmsS.op_file_set PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_close file_set_mf. Qed.
  Theorem file_get_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM. spec_close file_get_mf. Qed.
  Theorem file_unlink_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_close file_unlink_mf. Qed.
  Theorem sys_stat_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM. spec_close sys_stat_mf. Qed.
  Theorem fd_open_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_close fd_open_mf. Qed.
  Theorem fd_close_specP : forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_close fd_close_mf. Qed.
End SysArmsP.

Section SysArmsL.
  Variable zstepD : N -> MDP Z.
  Variable libinv : DS -> Prop.
  Hypothesis AM : arm_model zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv.
  Hypothesis LZ : LI_ZT_ES_law libinv.

  #[local] Abbreviation MP := (ArmKitL.MPL libinv).
  #[local] Abbreviation ST X k d0 := (stQ X (MP k d0)).
  #[local] Abbreviation bind_mf := (ArmKitL.bind_mf libinv).
  #[local] Abbreviation ret_mf := (ArmKitL.ret_mf libinv).
  #[local] Abbreviation step_mf := (ArmKitL.step_mf libinv).
  #[local] Abbreviation stepk_mf := (ArmKitL.stepk_mf libinv).
  #[local] Abbreviation ret_rc_mf := (ArmKitL.ret_rc_mf libinv).
  #[local] Abbreviation tput_mf := (ArmKitL.tput_mf libinv).
  #[local] Abbreviation note_step_mf := (ArmKitL.note_step_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_choice_mf := (ArmKitL.dsl_choice_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_take_mf := (ArmKitL.dsl_take_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_bounded_mf := (ArmKitL.dsl_bounded_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_fill_mf := (ArmKitL.dsl_fill_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_hget_mfv := (ArmKitL.dsl_hget_mfv zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_u8_mf := (ArmKitL.dsl_u8_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_dup_mfv := (ArmKitL.dsl_dup_mfv zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).
  #[local] Abbreviation dsl_hput_mf := (ArmKitL.dsl_hput_mf zstepD ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP libinv AM).

   
  Lemma tget_sameL : forall X (d0 : DS),
    dspecL (atQ X d0) (@tget PState bptr zt zobj) (stQv X (fun t d' => t = d_t d0 /\ d' = d0)).
  Proof using.
    intros X d0. unfold tget. eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd]. split; reflexivity.
  Qed.

   
  Lemma tput_sys_errno_mfL : forall {B} s e (g : unit -> MDP B) X k (d0 d1 : DS) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> (forall d2, MP k d0 d2 -> dspecL (atQ X d2) (g tt) Q) ->
    dspecL (atQ X d1) (bindD (@tput PState bptr zt zobj (zt_set_errno (zt_set_sys (d_t d1) s) e)) g) Q.
  Proof using LZ.
    intros B s e g X k d0 d1 Q M1 Hg. pose proof M1 as (D1 & L1 & F1).
    eapply bind_stQ; [apply tput_mf; [exact D1| apply LZ; exact L1| destruct F1; lia]|].
    intros [] d3 (D3 & L3 & F3). apply Hg. split; [exact D3|]. split; [exact L3|].
    replace k with (k + 0) by lia. eapply mfL_trans; [exact F1| exact F3| destruct F1; lia| lia].
  Qed.
  Lemma tput_sys_mfL : forall {B} s (g : unit -> MDP B) X k (d0 d1 : DS) (Q : B -> DS -> assn PState),
    MP k d0 d1 -> (forall d2, MP k d0 d2 -> dspecL (atQ X d2) (g tt) Q) ->
    dspecL (atQ X d1) (bindD (@tput PState bptr zt zobj (zt_set_sys (d_t d1) s)) g) Q.
  Proof using LZ.
    intros B s g X k d0 d1 Q M1 Hg. rewrite <- (zt_set_sys_errno_same (d_t d1) s).
    exact (tput_sys_errno_mfL s _ g X k d0 d1 Q M1 Hg).
  Qed.

   
  Lemma specL_of_walk : forall (m : MDP Z) k (d : DS) (X : list (bptr * Z)), 239 * k <= ARM_OUT_MAX -> callerX X ->
    dspecL (atQ X d) m (stQv X (fun rc d' => MP k d d' /\ 0 <= rc <= 2)) ->
    mspecL LBUDGET (QD X d) (m d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using.
    intros m k d X Hk HX W. eapply mspecL_conseq; [exact (W d)| intros s mo HG; split; [reflexivity| split; [exact HG| exact HX]]|].
    intros [rc d'] s mo [[(D & L & F) Hrc] [HG _]]. cbn in *. split; [exact HG|]. split; [exact D|]. split; [exact L|].
    split; [| exact Hrc]. eapply mfL_arm_frame; [exact F| exact Hk].
  Qed.

   
  Lemma sys_plan_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps) (stQv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_sys_plan.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros k d1 M1.
    eapply (step_mf _ _ X 0 d0 d1 _ M1); [intros; apply dsl_take_mf; auto|]. intros e d2 M2.
    eapply bind_stQv; [apply tget_sameL|]. intros t d3 [-> ->]. cbv beta.
    eapply (tput_sys_mfL _ _ X 0 d0 d2 _ M2). intros d4 M4. unfold zreport, dsl_report.
    eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d5 M5.
    apply (ret_rc_mf X 1); [exact M5| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma file_set_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@SysArmsS.op_file_set PState bptr ps_so set_so_ps) (stQv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_file_set.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros src d1 M1.
    eapply (step_mf _ _ X 0 d0 d1 _ M1).
    { intros d D L P. destruct (src =? 0)%N.
      - eapply (bind_mf _ _ X 0 0); [apply dsl_take_mf; auto| | lia| lia].
        intros e d' (D' & L' & F'). apply ret_mf; [exact D'| exact L'| destruct F'; lia].
      - destruct (src =? 1)%N.
        + eapply (bind_mf _ _ X 0 0); [apply dsl_bounded_mf; auto| | lia| lia].
          intros n d' (D' & L' & F'). destruct (n =? 0)%N; [apply ret_mf; [exact D'| exact L'| destruct F'; lia]|].
          eapply (bind_mf _ _ X 0 0); [apply dsl_fill_mf; [exact D'| exact L'| destruct F'; lia]| | lia| lia].
          intros bs d'' (D'' & L'' & F''). apply ret_mf; [exact D''| exact L''| destruct F''; lia].
        + eapply bind_stQv; [apply dsl_hget_mfv; auto|]. intros w d' [M' _]. eapply resQ_stQ; [apply ret_Q| exact M']. }
    intros po d2 M2. destruct po as [p|]; [| apply (ret_rc_mf X 0); [exact M2| lia| unfold DSL_SKIP; lia]].
    eapply bind_stQv; [apply tget_sameL|]. intros t d3 [-> ->]. cbv beta.
    destruct (SysState.sysm_file_set (zt_sys (d_t d2)) p (Z.of_nat (length p)) false) as [r s'].
    eapply (tput_sys_mfL s' _ X 0 d0 d2 _ M2). intros d4 M4.
    destruct (negb (r =? 0)); [apply (ret_rc_mf X 0); [exact M4| lia| unfold DSL_SKIP; lia]|].
    unfold znote. eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d5 M5. apply (ret_rc_mf X 1); [exact M5| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma keep_capD_mfL : forall X (d0 : DS) kind cap p, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 -> (kind = K_RAW \/ kind = K_ZBUF) -> Z.of_N cap < 2^64 ->
    dspecL (atQ X d0) (keep_capD raw_malloc raw_free kind cap p) (ST X GZCLOSE_TICKS_S d0).
  Proof using AM.
    intros X d0 kind cap p Hd Hl Hpc Hroom Hk Hcap. unfold keep_capD.
    destruct p as [|b p']; [apply (ArmKitL.weaken_mf libinv _ X 0); [apply ret_mf; auto| unfold GZCLOSE_TICKS_S; lia]|].
    eapply (bind_stQv _ _ X _ (fun q d1 => MP 0 d0 d1 /\ forall bs, q = Some bs -> bs = map byte_of (ltakeN cap (b :: p')) ++ repeatN 0 0));
      [apply dsl_dup_mfv; auto|].
    intros q d1 [M1 Hq]. pose proof M1 as (D1 & L1 & F1). destruct q as [bs|].
    - specialize (Hq bs eq_refl). eapply (stepk_mf _ _ X 0 GZCLOSE_TICKS_S d0 d1 _ M1); [lia| unfold GZCLOSE_TICKS_S; lia| |].
      + apply dsl_hput_mf; [exact D1| exact L1| destruct F1; lia| destruct F1; lia
                           | unfold obj_of_kind; destruct (kind =? K_ZBUF); reflexivity
                           | destruct Hk as [->| ->]; cbv; split; discriminate| |].
        * rewrite Hq. split; [lia|]. rewrite lengthN_length, length_app, length_map, repeatN_repeat, repeat_length.
          pose proof (length_ltakeN_le cap (b :: p')). lia.
        * unfold obj_of_kind. rewrite Hq, repeatN_repeat. destruct (kind =? K_ZBUF); cbn [zobj_bytes];
            (apply Forall_app; split; [apply map_byte_of_bytes| constructor]).
      + intros slot d2 M2. eapply resQ_stQ; [apply ret_Q|]. replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by lia. exact M2.
    - eapply resQ_stQ; [apply ret_Q|]. pose proof (mfL_mono _ GZCLOSE_TICKS_S _ _ F1 ltac:(unfold GZCLOSE_TICKS_S; lia)).
      split; [exact D1| split; [exact L1| assumption]].
  Qed.

   
  Lemma forget_fd_mfL : forall X (d0 : DS) fd, dinv d0 -> libinv d0 -> d_pc d0 <= d_fe d0 ->
    dspecL (atQ X d0) (@modify PState bptr zt zobj (fun d : dstate bptr zt zobj => sd_h d (forget_fd fd (d_h d)))) (ST X 0 d0).
  Proof using AM.
    intros X d0 fd Hd Hl Hpc. eapply resQ_stQ; [apply modify_Q; reflexivity|]. cbv beta. unfold forget_fd.
    destruct (forget_first_cases K_FD (same_fd fd) (d_h d0)) as [E|(n & o & Hn & Hp & Hs & E)]; rewrite E.
    - assert (EQ : sd_h d0 (d_h d0) = d0) by (destruct d0; reflexivity). rewrite EQ.
      split; [exact Hd|]. split; [exact Hl| apply mfL_refl; [lia| exact Hpc]].
    - assert (EH : sd_h d0 (set_nth n (d_h d0) h_empty) = hclr (N.of_nat n) d0).
      { unfold hclr. rewrite set_nthN_set_nth, Nat2N.id. reflexivity. }
      rewrite EH. split; [eapply dinv_clear_slot; exact Hd|]. split.
      + apply (li_clear _ _ _ _ _ AM); [exact Hl|]. rewrite nthN_nth, Nat2N.id, Hp.
        unfold same_fd in Hs. destruct o; try discriminate Hs. reflexivity.
      + unfold hclr. destruct d0; constructor; cbn in *; try reflexivity; try lia. all: try (exists []; reflexivity).
  Qed.

   
  Lemma file_get_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps)
           (stQv X (fun rc d' => MP (1 + 1 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2)).
  Proof using AM.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_file_get.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros c d1 M1. cbv zeta.
    eapply bind_stQv; [apply tget_sameL|]. intros t d2 [-> ->]. cbv beta zeta.
    destruct (SysState.sysm_file_get (zt_sys (d_t d1)) (Z.of_N FILE_GET_MAX) false) as [n bs].
    unfold znote. eapply (note_step_mf _ X 0 d0 d1); [exact M1| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d3 M3. unfold zreport, dsl_report.
    eapply (note_step_mf _ X (0 + 1) d0 d3); [exact M3| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|]. intros d4 M4.
    pose proof M4 as (D4 & L4 & F4).
    eapply (stepk_mf _ _ X (0 + 1 + 1) GZCLOSE_TICKS_S d0 d4 _ M4); [lia| unfold GZCLOSE_TICKS_S; lia| |].
    - apply keep_capD_mfL; [exact D4| exact L4| destruct F4; lia| destruct F4; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia
                          | destruct (c =? 0)%N; [left| right]; reflexivity| unfold FILE_GET_MAX; lia].
    - intros [] d5 M5. apply (ret_rc_mf X (0 + 1 + 1 + GZCLOSE_TICKS_S)); [exact M5| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma file_unlink_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps) (stQv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_file_unlink.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply bind_stQv; [apply tget_sameL|]. intros t d1 [-> ->]. cbv beta.
    destruct (SysState.sysm_unlink (zt_sys (d_t d0))) as [r s'].
    eapply (tput_sys_mfL s' _ X 0 d0 d0 _ M0). intros d2 M2.
    unfold znote. eapply (note_step_mf _ X 0 d0 d2); [exact M2| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d3 M3. apply (ret_rc_mf X 1); [exact M3| lia| destruct (r =? 0); unfold DSL_OK, DSL_SKIP; lia].
  Qed.

   
  Lemma sys_stat_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps) (stQv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_sys_stat.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply bind_stQv; [apply tget_sameL|]. intros t d1 [-> ->]. cbv beta zeta.
    unfold znote. eapply (note_step_mf _ X 0 d0 d0); [exact M0| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d2 M2. apply (ret_rc_mf X 1); [exact M2| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma fd_open_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps)
           (stQv X (fun rc d' => MP (0 + 1 + GZCLOSE_TICKS_S) d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_fd_open.
    assert (M0 : MP 0 d0 d0) by (split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]]).
    eapply (step_mf _ _ X 0 d0 d0 _ M0); [intros; apply dsl_choice_mf; auto|]. intros acc d1 M1.
    eapply (step_mf _ _ X 0 d0 d1 _ M1); [intros; apply dsl_u8_mf; auto|]. intros b d2 M2. cbv zeta.
    eapply bind_stQv; [apply tget_sameL|]. intros t d3 [-> ->]. cbv beta.
    destruct (SysState.sysm_open (zt_sys (d_t d2)) 0 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b 63))) as [[r e'] s'] eqn:Eo.
    eapply (tput_sys_errno_mfL s' e' _ X 0 d0 d2 _ M2). intros d4 M4. cbv zeta.
    unfold znote. eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d5 M5. destruct (r <? 0) eqn:Er.
    { apply (ret_rc_mf X (0 + 1)); [exact M5| unfold GZCLOSE_TICKS_S; lia| unfold DSL_LIBERR; lia]. }
    pose proof (sysm_open_fd_lt (zt_sys (d_t d2)) 0 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b 63))) as Hlt.
    rewrite Eo in Hlt. cbn [fst] in Hlt. apply Z.ltb_ge in Er. pose proof M5 as (D5 & L5 & F5).
    eapply (stepk_mf _ _ X (0 + 1) GZCLOSE_TICKS_S d0 d5 _ M5); [lia| unfold GZCLOSE_TICKS_S; lia| |].
    - apply dsl_hput_mf; [exact D5| exact L5| destruct F5; lia| destruct F5; unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia
                         | reflexivity| unfold K_FD; lia| lia| cbn; constructor].
    - intros slot d6 M6. apply (ret_rc_mf X (0 + 1 + GZCLOSE_TICKS_S)); [exact M6| lia| unfold DSL_OK; lia].
  Qed.

   
  Lemma fd_close_mfL : forall X (d0 : DS), dinv d0 -> libinv d0 -> arm_room d0 ->
    dspecL (atQ X d0) (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps) (stQv X (fun rc d' => MP 1 d0 d' /\ 0 <= rc <= 2)).
  Proof using AM LZ.
    intros X d0 Hd Hl (Hpc & Han & Hob). unfold SysArmsS.op_fd_close.
    eapply bind_stQv; [apply dsl_hget_mfv; auto|]. intros w d1 [M1 _].
    destruct w as [[slot e]|]; [| apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]].
    destruct (h_p e) as [o|]; [| apply (ret_rc_mf X 0); [exact M1| lia| unfold DSL_SKIP; lia]].
    cbv zeta. eapply bind_stQv; [apply tget_sameL|]. intros t d2 [-> ->]. cbv beta.
    destruct (SysState.sysm_close (zt_sys (d_t d1)) 0 (h_n e)) as [[r e'] s'].
    eapply (tput_sys_errno_mfL s' e' _ X 0 d0 d1 _ M1). intros d3 M3. cbv zeta.
    eapply (step_mf _ _ X 0 d0 d3 _ M3); [intros; apply forget_fd_mfL; auto|]. intros [] d4 M4.
    unfold znote. eapply (note_step_mf _ X 0 d0 d4); [exact M4| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hob; lia|].
    intros d5 M5. apply (ret_rc_mf X 1); [exact M5| lia| destruct (r =? 0); unfold DSL_OK, DSL_LIBERR; lia].
  Qed.

   
  Ltac spec_closeL W := intros d X Hd Hl Hr HX; eapply specL_of_walk; [| exact HX| apply W; assumption];
    unfold ARM_OUT_MAX, ARM_NOTES_MAX, GZCLOSE_TICKS_S; lia.
  Theorem sys_plan_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_closeL sys_plan_mfL. Qed.
  Theorem file_set_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@SysArmsS.op_file_set PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_closeL file_set_mfL. Qed.
  Theorem file_get_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM. spec_closeL file_get_mfL. Qed.
  Theorem file_unlink_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_closeL file_unlink_mfL. Qed.
  Theorem sys_stat_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM. spec_closeL sys_stat_mfL. Qed.
  Theorem fd_open_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_closeL fd_open_mfL. Qed.
  Theorem fd_close_specL : forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Proof using AM LZ. spec_closeL fd_close_mfL. Qed.
End SysArmsL.

 
Local Ltac skip_to_dinv := repeat (match goal with |- dinv _ -> _ => fail 1 | |- _ -> _ => intros _ end).
Lemma armPS_28 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armPS sc 28.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr.
  change (ZArmsModelS.ZSTEPS sc 28 d) with (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps d).
  exact (sys_plan_specP _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr).
Qed.
Lemma armLS_28 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armLS sc 28.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr HX.
  change (ZArmsModelS.ZSTEPS sc 28 d) with (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps d).
  exact (sys_plan_specL _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr HX).
Qed.
Lemma armPS_29 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armPS sc 29.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr.
  change (ZArmsModelS.ZSTEPS sc 29 d) with (@SysArmsS.op_file_set PState bptr ps_so set_so_ps d).
  exact (file_set_specP _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr).
Qed.
Lemma armLS_29 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armLS sc 29.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr HX.
  change (ZArmsModelS.ZSTEPS sc 29 d) with (@SysArmsS.op_file_set PState bptr ps_so set_so_ps d).
  exact (file_set_specL _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr HX).
Qed.
Lemma armPS_30 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armPS sc 30.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr.
  change (ZArmsModelS.ZSTEPS sc 30 d) with (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps d).
  exact (file_get_specP _ _ (ZArmsWalkS.AM0D GZ) d X Hd Hl Hr).
Qed.
Lemma armLS_30 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armLS sc 30.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr HX.
  change (ZArmsModelS.ZSTEPS sc 30 d) with (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps d).
  exact (file_get_specL _ _ (ZArmsWalkS.AM0D GZ) d X Hd Hl Hr HX).
Qed.
Lemma armPS_31 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armPS sc 31.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr.
  change (ZArmsModelS.ZSTEPS sc 31 d) with (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps d).
  exact (file_unlink_specP _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr).
Qed.
Lemma armLS_31 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armLS sc 31.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr HX.
  change (ZArmsModelS.ZSTEPS sc 31 d) with (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps d).
  exact (file_unlink_specL _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr HX).
Qed.
Lemma armPS_32 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armPS sc 32.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr.
  change (ZArmsModelS.ZSTEPS sc 32 d) with (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps d).
  exact (sys_stat_specP _ _ (ZArmsWalkS.AM0D GZ) d X Hd Hl Hr).
Qed.
Lemma armLS_32 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armLS sc 32.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr HX.
  change (ZArmsModelS.ZSTEPS sc 32 d) with (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps d).
  exact (sys_stat_specL _ _ (ZArmsWalkS.AM0D GZ) d X Hd Hl Hr HX).
Qed.
Lemma armPS_33 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armPS sc 33.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr.
  change (ZArmsModelS.ZSTEPS sc 33 d) with (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps d).
  exact (fd_open_specP _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr).
Qed.
Lemma armLS_33 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armLS sc 33.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr HX.
  change (ZArmsModelS.ZSTEPS sc 33 d) with (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps d).
  exact (fd_open_specL _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr HX).
Qed.
Lemma armPS_34 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armPS sc 34.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr.
  change (ZArmsModelS.ZSTEPS sc 34 d) with (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps d).
  exact (fd_close_specP _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr).
Qed.
Lemma armLS_34 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> forall sc, ZArmsModelS.armLS sc 34.
Proof.
  intros GZ sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. skip_to_dinv. intros Hd Hl Hr HX.
  change (ZArmsModelS.ZSTEPS sc 34 d) with (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps d).
  exact (fd_close_specL _ _ (ZArmsWalkS.AM0D GZ) (LibInvZtEs.LI_zt_es_ok OIdef.OI_D) d X Hd Hl Hr HX).
Qed.
