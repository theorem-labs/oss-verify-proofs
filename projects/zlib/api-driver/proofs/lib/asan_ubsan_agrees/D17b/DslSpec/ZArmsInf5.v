(* The open inflate arms: OP_INF_COPY (23), OP_INF_BACK (24) and OP_INF_PUSH (20), P / L / R each.
   Arm 23 follows             's ZArmsDef4 (arm 12): inflateCopy_m's run lemma for the unbalanced atom (the state
   block, then the window block when the source has a window; a refused window frees the state block), then the arm's
   P / L through want_inf + zliftD_new + note_X + hput_fileX, and R in a restated R section (ZArmsR's is local). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2
     InfBack.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation HKfa := (hooksD req_fa G0).

(* ===================================================================== *)
(** ** The requests *)
(* ===================================================================== *)
(** bounded by the u32 [items] alone (the lockstep pass, R) *)
Lemma req_fa_u32_I : forall x c, 0 <= c <= 4 -> 0 <= req_fa (wrap32 x) c <= REQMAXD.
Proof. intros x c Hc. pose proof (wrap32_range x). unfold req_fa, REQMAXD. nia. Qed.

(* ===================================================================== *)
(** ** OP_INF_COPY (23): inflateCopy as a run lemma for the unbalanced atom *)
(* ===================================================================== *)
Definition CIf (a : option inflate_state * Z) : Prop := fst a = None.
Definition CIs (z : zstrm) (t : Z) (a : option inflate_state * Z) (es : list zev) : Prop :=
  exists dd, fst a = Some dd /\ snd a = Z_OK /\ inf_blks dd = za_ids es /\ OI_D (ZO_inf z dd).

Section Copy.
  Variables (z : zstrm) (st : inflate_state).
  Hypothesis HOI : OI_D (ZO_inf z st).

  Theorem inflateCopy_runN : run_lemmaN 2 req_fa G0 (fun hk => Api14.inflateCopy14_m hk st) CIf (CIs z).
  Proof.
    (* zlib 1.4 (      ,           ): the row is Api14.inflateCopy14_m (the copy's window is the source's first whave
       bytes over the new block's own bytes); OI_D carries the reqbits clause *)
    pose proof (OI_D_inf z st HOI) as Hc. pose proof HOI as HOI2. cbn [OI_D] in HOI2. destruct HOI2 as (Hm & Hw & Hrq).
    pose proof req_fa_istate as RS. pose proof (req_fa_window (is_wbits st) Hw) as RW.
    intros t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []).
    unfold Api14.inflateCopy14_m. rewrite Hc. cbv beta iota.
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
    unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
    { (* the state block refused *)
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
      - exists 1%nat. split; [reflexivity| lia].
      - unfold gev. rewrite F0. repeat constructor.
      - unfold gev. rewrite F0. cbn; lia.
      - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
    destruct (is_window_blk st) as [w0|] eqn:Hwb; cbv beta iota.
    - (* the source has a window: a second grant *)
      rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
      pose (ISSUE := [gev t sc cf 0 (req_fa 1 SIZEOF_inflate_state); gev t sc cf 1 (req_fa (shl32 1 (is_wbits st)) 1)]).
      unfold ggr at 1. destruct (gden t sc cf 1) eqn:F1; cbv beta iota.
      + (* the window refused: the state block is freed (LIFO) *)
        rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zfree_run req_fa G0 _ _)). rewrite ZLogFacts.sret_run.
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [| reflexivity].
        constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity;
          [ exists 2%nat; split; [reflexivity| lia]
          | unfold gev; rewrite ?F0, ?F1; cbv beta iota;
            repeat (apply Forall_cons; [cbn [req_okT]; first [exact I| assumption]|]); apply Forall_nil
          | unfold gev; rewrite ?F0, ?F1; cbv beta iota; cbn [nZA]; lia
          | apply (balanced_lifo _ ISSUE);
            [ unfold allocs_only, ISSUE; repeat constructor; apply gev_alloc
            | unfold ISSUE, gev; rewrite ?F0, ?F1; reflexivity ] ].
      + (* both granted: the copy holds the two new blocks *)
        rewrite ZLogFacts.sret_run.
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
        right. unfold gev. rewrite F0, F1. cbv beta iota.
        split.
        { cbn [rev app chrono]. unfold gtk.
          repeat match goal with
                 | |- True => exact I
                 | |- _ = _ /\ _ => split; [reflexivity|]
                 | |- (1 <= _ <= _) /\ _ => split; [assumption|]
                 end. }
        split; [cbn [length]; lia|]. split; [reflexivity|].
        eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        cbn [OI_D]. split; [exact Hm| split; [exact Hw| exact Hrq]].
    - (* no window: one grant *)
      rewrite ZLogFacts.sret_run.
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
      right. unfold gev. rewrite F0. cbv beta iota.
      split.
      { cbn [rev app chrono]. unfold gtk.
        repeat match goal with
               | |- True => exact I
               | |- _ = _ /\ _ => split; [reflexivity|]
               | |- (1 <= _ <= _) /\ _ => split; [assumption|]
               end. }
      split; [cbn [length]; lia|]. split; [reflexivity|].
      eexists. split; [reflexivity|]. split; [reflexivity|]. split; [unfold inf_blks; cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_self_blk iset_reqwrap iset_reqbits]; rewrite Hwb; reflexivity|].
      cbn [OI_D]. split; [exact Hm| split; [exact Hw| exact Hrq]].
  Qed.
End Copy.

(** the lockstep pass: every grant is u32-sized, whatever the state *)
Theorem inflateCopy_reqsD : forall st t sc cf a g',
  Api14.inflateCopy14_m HKfa st (mkG t sc cf []) = Prog.MRet (a, g') -> Forall req_ok (zg_log g').
Proof.
  intros st t sc cf a g'. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold Api14.inflateCopy14_m.
  destruct (inflateStateCheck st); cbv beta iota; [rewrite ZLogFacts.sret_run; intros E; injection E as _ <-; constructor|].
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  { rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0. repeat constructor. }
  destruct (is_window_blk st) as [w0|]; cbv beta iota.
  - rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
    unfold ggr at 1. destruct (gden t sc cf 1) eqn:F1; cbv beta iota.
    + rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zfree_run req_fa G0 _ _)). rewrite ZLogFacts.sret_run.
      intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0, F1. cbv beta iota.
      repeat (apply Forall_cons; [cbn [req_ok]; first [exact I| unfold shl32; apply req_fa_u32_I; lia
                                                     | unfold req_fa, SIZEOF_inflate_state, REQMAXD; lia]|]).
      apply Forall_nil.
    + rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0, F1. cbv beta iota.
      repeat (apply Forall_cons; [cbn [req_ok]; first [exact I| unfold shl32; apply req_fa_u32_I; lia
                                                     | unfold req_fa, SIZEOF_inflate_state, REQMAXD; lia]|]).
      apply Forall_nil.
  - rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0. cbv beta iota.
    repeat (apply Forall_cons; [cbn [req_ok]; first [exact I| unfold req_fa, SIZEOF_inflate_state, REQMAXD; lia]|]).
    apply Forall_nil.
Qed.

(* ===================================================================== *)
(** ** P *)
(* ===================================================================== *)
Lemma armG_zalloc_i5 : forall {B} (g : bool -> MDP B) X k (d0 : DS) n Q,
  (forall ok, armG X k d0 (g ok) Q) -> armG X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armG_step; [intros; apply dsl_zalloc_mfZ; assumption| exact Hg]. Qed.

Theorem arm23_P : armPZ 23%N.
Proof.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_copy.
  apply (armG_specP X 23 d0 _ D L P); [cbv; discriminate|].
  apply armG_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
  destruct w as [[[[slot hn] z] st]|]; cbv beta iota; [| asteps].
  cbn [WINFv] in Hw. destruct Hw as (Hs & Hn64 & HOI).
  apply armG_zalloc_i5; intros ok. cbv beta. asteps.
  intros d1 M1.
  eapply (zliftD_new _ _ X (0 + 2) 2 d0 d1 req_fa G0 CIf (CIs z));
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (inflateCopy_runN z st HOI)| |].
  - (* failure: balanced *)
    intros [od rc] d2 HRf M2. unfold CIf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
    lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 2 + 2) d0 m Q) by exact (G d M2) end.
    asteps.
  - (* the copy: its grants pending, then filed *)
    intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & HOI'). cbn [fst snd] in Hod, Hrc. subst od rc.
    cbv beta iota. rewrite Z.eqb_refl.
    unfold znote at 1. eapply bind_stG.
    { eapply stG_weaken; [apply (note_X X (za_ids es) (0 + 2 + 2) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
    intros [] d3 M3. cbv beta iota.
    eapply bind_stGv.
    { eapply (hput_fileX X (za_ids es) (0 + 2 + 2 + 1) d0 d3 _ _ _ M3);
        [lia| reflexivity| exact HOI'| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
    intros slot' d4 (M4 & _ & _). eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M4| lia]| cbv; split; discriminate].
Qed.

(* ===================================================================== *)
(** ** L *)
(* ===================================================================== *)
Lemma armQ_zalloc_i5 : forall {B} (g : bool -> MDP B) (X : list (bptr * Z)) k (d0 : DS) n Q,
  (forall ok, armQ X k d0 (g ok) Q) -> armQ X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armQ_step; [intros; apply dsl_zalloc_mfLZ; assumption| exact Hg]. Qed.

Theorem arm23_L : armLZ 23%N.
Proof.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_copy.
  apply (armQ_specL X 23 d0 _ D L P HX); [cbv; discriminate|].
  apply armQ_want_inf; [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
  destruct w as [[[[slot hn] z] st]|]; cbv beta iota; [| lsteps].
  cbn [WINFv] in Hw. destruct Hw as (Hs & Hn64 & HOI).
  apply armQ_zalloc_i5; intros ok. cbv beta. lsteps.
  intros d1 M1.
  eapply (zliftD_newL _ _ X (0 + 2) 2 d0 d1 req_fa G0 CIf (CIs z));
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (inflateCopy_runN z st HOI)| |].
  - intros [od rc] d2 HRf M2. unfold CIf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
    lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 2 + 2) d0 m Q) by exact (G d M2) end.
    lsteps.
  - intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & HOI'). cbn [fst snd] in Hod, Hrc. subst od rc.
    cbv beta iota. rewrite Z.eqb_refl.
    unfold znote at 1. eapply bind_stQ.
    { eapply stQ_weaken; [apply (note_XL X (za_ids es) (0 + 2 + 2) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
    intros [] d3 M3. cbv beta iota.
    eapply bind_stQv.
    { eapply (hput_fileXL X (za_ids es) (0 + 2 + 2 + 1) d0 d3 _ _ _ M3);
        [lia| reflexivity| exact HOI'| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
    intros slot' d4 (M4 & _ & _). eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M4| lia]| cbv; split; discriminate].
Qed.

(* ===================================================================== *)
(** ** OP_INF_BACK (24): inflateBackInit_m grants the state block (pending), inflateBack_m is pure, and
       inflateBackEnd_m frees the pending block again *)
(* ===================================================================== *)
Definition BIf (a : option inflate_state * zstrm * Z) : Prop := fst (fst a) = None.
Definition BIs (t : Z) (a : option inflate_state * zstrm * Z) (es : list zev) : Prop :=
  exists st, fst (fst a) = Some st /\ snd a = Z_OK /\ [is_self_blk st] = za_ids es.

Theorem inflateBackInit_runN : forall z wb, run_lemmaN 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb false) BIf BIs.
Proof.
  intros z wb t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold inflateBackInit_m.
  pose proof req_fa_istate as RS.
  destruct (false || (wb <? 8) || (15 <? wb)) eqn:Hb; cbv beta iota.
  { (* windowBits refused: nothing is asked *)
    eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
    - exists 0%nat. split; [reflexivity| lia].
    - constructor.
    - cbn; lia.
    - intros ps bs _. reflexivity. }
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  { (* the state block refused *)
    eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
    - exists 1%nat. split; [reflexivity| lia].
    - unfold gev. rewrite F0. repeat constructor.
    - unfold gev. rewrite F0. cbn; lia.
    - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
  (* granted: the state block stays pending *)
  cbv zeta. rewrite ZLogFacts.sret_run.
  eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
  right. unfold gev. rewrite F0. cbv beta iota.
  split.
  { cbn [rev app chrono]. unfold gtk.
    repeat match goal with
           | |- True => exact I
           | |- _ = _ /\ _ => split; [reflexivity|]
           | |- (1 <= _ <= _) /\ _ => split; [assumption|]
           end. }
  split; [cbn [length]; lia|]. split; [reflexivity|].
  eexists. split; [reflexivity|]. split; reflexivity.
Qed.

(** inflateBackEnd frees exactly the state block *)
Theorem inflateBackEnd_runF : forall s z,
  run_lemmaF req_fa G0 (fun hk => inflateBackEnd_m hk s z) (fun _ F => F = [is_self_blk s]).
Proof.
  intros s z t sc cf. exists (z, Z_OK), (mkG t sc cf [ZF (is_self_blk s)]), [is_self_blk s].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** the pending-block twin of ArmGrowP's handle-block replay: frees of pending blocks leave the rest pending *)
Lemma libinvX_of_frees : forall (d : DS) nb F rest ps,
  libinvXZ nb d -> Permutation nb (F ++ rest) ->
  libinvXZ rest (sd_blocks d (rapply (map ZF (rev F)) ps (d_blocks d))).
Proof.
  intros d nb F rest ps (P & O & S) HF.
  assert (PB : Permutation (map fst (d_blocks d)) (rev F ++ (rest ++ slots_blks (d_h d)))).
  { etransitivity; [exact P|]. rewrite app_assoc. apply Permutation_app_tail.
    etransitivity; [exact HF|]. apply Permutation_app_tail. apply Permutation_rev. }
  pose proof (rapply_frees_perm (rev F) ps (d_blocks d) _ PB) as PR.
  split; [| split; [destruct d; exact O| destruct d; cbn [DState.d_blocks DState.sd_blocks]; apply incl_Forall with (l1 := d_blocks); [apply rapply_frees_incl; apply frees_onlyZ_map| exact S]]].
  destruct d; cbn [DState.d_blocks DState.sd_blocks DState.d_h] in *. exact PR.
Qed.

Theorem zliftD_freeX : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X nb k (d0 d1 : DS)
                             (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  MPX nb k d0 d1 -> run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation nb (F ++ rest)) ->
  (forall a F rest d2, RF a F -> Permutation nb (F ++ rest) -> MPX rest k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 ->
     dspecP (atG X d2) (g a) Q) ->
  dspecP (atG X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X nb k d0 d1 req garb RF Q (D1 & L1 & F1) RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecP_bind; [apply (zliftD_G X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_req_okP|].
  intros a'. apply dspecP_pointwise. intros d s mo (-> & (ps & Hlenp & ->) & HG).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecP_pre; [apply (Hg a F rest)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HG]];
    [exact HR| exact HP| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) ps d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - exact (libinvX_of_frees d1 nb F rest ps L1 HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

Theorem zliftD_freeXL : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) (X : list (bptr * Z)) nb k (d0 d1 : DS)
                              (req garb : Z -> Z -> Z) (RF : A -> list N -> Prop) (Q : B -> DS -> assn PState),
  MPXL nb k d0 d1 -> run_lemmaF req garb m RF ->
  (forall a F, RF a F -> exists rest, Permutation nb (F ++ rest)) ->
  (forall a F rest d2, RF a F -> Permutation nb (F ++ rest) -> MPXL rest k d0 d2 -> d_h d2 = d_h d1 -> d_t d2 = d_t d1 ->
     dspecL (atQ X d2) (g a) Q) ->
  dspecL (atQ X d1) (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof.
  intros A B m g X nb k d0 d1 req garb RF Q (D1 & L1 & F1) RUN HRF Hg.
  destruct (RUN (d_alloc_n d1) (d_sched32 d1) (d_cfg d1)) as (a & g' & F & Hrun & Hsc & Hcf & Htk & Hlog & HR).
  eapply dspecL_bind; [apply (zliftD_frees_L X d1 req garb m a g' Hrun); rewrite Hlog; apply frees_onlyZ_map|].
  intros a'. apply dspecL_pointwise. intros d s mo (-> & -> & HQ).
  destruct (HRF a F HR) as [rest HP].
  eapply dspecL_pre; [apply (Hg a F rest)| intros d' s' mo' (-> & -> & ->); split; [reflexivity| exact HQ]];
    [exact HR| exact HP| | unfold zapply; destruct d1; reflexivity| unfold zapply; destruct d1; reflexivity].
  unfold zapply. rewrite Htk, Hlog, <- map_rev.
  assert (EA : forall bs, sd_alloc_n (sd_blocks d1 bs) (d_alloc_n d1) = sd_blocks d1 bs) by (intros bs; destruct d1; reflexivity). rewrite EA.
  split; [| split].
  - pose proof (dinv_zapply (map ZF (rev F)) [] d1 (frees_onlyZ_map _) D1) as D2. unfold zapply in D2. rewrite EA in D2. exact D2.
  - exact (libinvX_of_frees d1 nb F rest [] L1 HP).
  - destruct F1; destruct d1; constructor; cbn in *; try assumption; try lia.
Qed.

(** inflateBack keeps the state's own block id (the model restates it) *)
Lemma ibr_self : forall {Ti To} (inf : Ti -> Ti * list Z) (outf : To -> list Z -> To * bool) s win in_null bytes ic oc in_n,
  is_self_blk (ibr_s (inflateBack_m inf outf s win in_null bytes ic oc in_n)) = is_self_blk s.
Proof. intros. reflexivity. Qed.

(** the request halves (R) *)
Theorem inflateBackInit_reqs : forall z wb, log_reqsN 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb false).
Proof.
  intros z wb t sc cf a g' E.
  destruct (inflateBackInit_runN z wb t sc cf) as (r & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT _]|(CH & LEN & _)]; [exact (conj (lt_req _ _ _ LT) (lt_nza _ _ _ LT))|].
  split; [rewrite <- (rev_involutive (zg_log g2)); apply Forall_rev; eapply chrono_req; exact CH|].   (* J3 (e): log_reqsN 1 *)
  rewrite <- nZA_rev, (chrono_nZA _ _ _ CH), length_rev. exact LEN.
Qed.
Theorem inflateBackEnd_reqs : forall s z, log_reqsN 0 req_fa G0 (fun hk => inflateBackEnd_m hk s z).
Proof.
  intros s z t sc cf a g' E.
  destruct (inflateBackEnd_runF s z t sc cf) as (a2 & g2 & F & E2 & _ & _ & _ & Hlog & _).
  rewrite E2 in E. injection E as <- <-. rewrite Hlog.
  split; [apply Forall_map, Forall_forall; intros; exact I|].   (* J3 (e): frees only, log_reqsN 0 *)
  assert (N0 : forall F' : list N, nZA (map ZF F') = O) by (intros F'; induction F' as [|? ? IH]; [reflexivity| exact IH]).
  rewrite N0. cbn. lia.
Qed.

Theorem arm24_P : armPZ 24%N.
Proof.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_back.
  apply (armG_specP X 24 d0 _ D L P); [cbv; discriminate|].
  asteps.
  intros d1 M1.
  eapply (zliftD_new _ _ X 0 1 d0 d1 req_fa G0 BIf BIs);
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateBackInit_runN| |].
  - (* init failed: nothing pending *)
    intros [[os z1] rc0] d2 HRf M2. unfold BIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
    lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M2) end.
    asteps.
  - (* the state block pending until inflateBackEnd frees it *)
    intros [[os z1] rc0] d2 es HRs M2. destruct HRs as (st & Hos & Hrc & Hbl). cbn [fst snd] in Hos, Hrc. subst os rc0.
    cbv beta iota. rewrite Z.eqb_refl. cbn [negb].
    eapply bind_stGv; [apply (tget_X X (za_ids es) (0 + 1) d0 d2 M2)|]. intros t1 d3 (_ & M3). cbv beta.
    eapply bind_stG; [apply (tput_X X (za_ids es) (0 + 1) d0 d3 _ M3)|]. intros [] d4 M4. cbv beta.
    eapply (zliftD_freeX _ _ X (za_ids es) (0 + 1) d0 d4 req_fa G0 _ _ M4 (inflateBackEnd_runF _ _)).
    + intros ra F ->. exists []. rewrite app_nil_r, <- Hbl. destruct a0; rewrite ibr_self; apply Permutation_refl.
    + intros ra F rest d5 HF HP M5 _ _. subst F.
      assert (Hr : rest = []).
      { rewrite <- Hbl in HP. apply Permutation_length in HP. destruct rest; [reflexivity| cbn in HP; lia]. }
      subst rest. apply MPX_nil in M5. destruct ra as [z2 rce]. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 1) d0 m Q) by exact (G d M5) end.
      asteps.
Qed.

Theorem arm24_L : armLZ 24%N.
Proof.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_back.
  apply (armQ_specL X 24 d0 _ D L P HX); [cbv; discriminate|].
  lsteps.
  intros d1 M1.
  eapply (zliftD_newL _ _ X 0 1 d0 d1 req_fa G0 BIf BIs);
    [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateBackInit_runN| |].
  - intros [[os z1] rc0] d2 HRf M2. unfold BIf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
    lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M2) end.
    lsteps.
  - intros [[os z1] rc0] d2 es HRs M2. destruct HRs as (st & Hos & Hrc & Hbl). cbn [fst snd] in Hos, Hrc. subst os rc0.
    cbv beta iota. rewrite Z.eqb_refl. cbn [negb].
    eapply bind_stQv; [apply (tget_XL X (za_ids es) (0 + 1) d0 d2 M2)|]. intros t1 d3 (_ & M3). cbv beta.
    eapply bind_stQ; [apply (tput_XL X (za_ids es) (0 + 1) d0 d3 _ M3)|]. intros [] d4 M4. cbv beta.
    eapply (zliftD_freeXL _ _ X (za_ids es) (0 + 1) d0 d4 req_fa G0 _ _ M4 (inflateBackEnd_runF _ _)).
    + intros ra F ->. exists []. rewrite app_nil_r, <- Hbl. destruct a0; rewrite ibr_self; apply Permutation_refl.
    + intros ra F rest d5 HF HP M5 _ _. subst F.
      assert (Hr : rest = []).
      { rewrite <- Hbl in HP. apply Permutation_length in HP. destruct rest; [reflexivity| cbn in HP; lia]. }
      subst rest. apply MPXL_nil in M5. destruct ra as [z2 rce]. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 1) d0 m Q) by exact (G d M5) end.
      lsteps.
Qed.

(* ===================================================================== *)
(** ** R (generic in the two instances; ZArmsR's section and atom tables are local to it, so restated here) *)
(* ===================================================================== *)
Section RZ.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
(** J3 (e): RSimD's capacity laws, one record (RSimD.CapLaws; True at U / P) *)
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killD (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killD (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2)).
#[local] Abbreviation ARMk k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Lemma killZ_Rr5 k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF). Qed.
Lemma zliftZ_Rk5 {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.

Ltac atomZ5 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) _ => eapply dsl_hdrop_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) _ => eapply dsl_hclear_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => eapply keepD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_get _) (hd_get _) _ => unfold hd_get; grchain_with atomZ5
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hstore _ _ _ _) (hstore _ _ _ _) _ => unfold hstore; gropen
  | |- _ => gratom_prim
  end.
Ltac fsetupZ5 k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killZ_Rr5 k ltac:(lia)) as HK.
(** the room chain's budgeted atoms of this file: inflateInit2 (1 grant), inflateBackInit (1), inflateBackEnd (frees only) *)
Ltac atomZp5 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZp5
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateInit2_m _ hk _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk5 1 _ _ _ (inflateInit2_reqs _ _) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateBackInit_m hk _ _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk5 1 _ _ _ (inflateBackInit_reqs _ _) _ _ k); [lia| eassumption]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflateBackEnd_m hk _ _)) _ _ =>
      let k := gproom_k in eapply (zliftZ_Rk5 0 _ _ _ (inflateBackEnd_reqs _ _) _ _ k); [lia| eassumption]
  end.

(** arm 23 (inf_copy), by the value-fact route (                       ): want_inf's answer carries the source stream's
    OI_D, which bounds inflateCopy's requests (inflateCopy_runN: 2 grants) *)
#[local] Abbreviation ARMkO k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).
Lemma want_inf_RkO5 : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1) /\ WOK_inf a1).
Proof. intros. eapply want_inf_RkO; eassumption. Qed.
Ltac atompRW5 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let k := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ => eapply (want_inf_RkO5 _ _ k); [lia| eassumption| exact HO] end
  end.
Ltac atomZp5c :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => Api14.inflateCopy14_m hk ?st)) _ _ =>
      let k := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, ?z, st)) |- _ =>
        eapply (zliftZ_Rk5 2 _ _ _ (runN_reqsN _ _ _ _ _ _ (inflateCopy_runN z st HOI)) _ _ k); [lia| eassumption] end
  | |- _ => atomZp5
  end.
Theorem arm23_RkO : ARMkO 23%N 3.
Proof.
  intros E0 w0 kk Hkk HR0 HO0. pose proof RSimD.Lz_req as HLz. cbn [z_stepD_all]. unfold op_inf_copy.
  gpchainR atompRW5 leafOI atomZp5c fsetupZ5 atomZ5.
Qed.

(**                           SPEED EDIT (no statement changed): RSimD's gpchainR / gpleafR with a DEPTH budget [n] (a nat
    literal), word for word otherwise, so one long room-chain walk can be split over several sentences (each sentence walks [n]
    levels; leftover goals are RSDat or leaf goals, which the next [gpleafRf] / RSimD.gpleafR continues exactly where the
    unbounded walk would). 74% of the walk is its per-step [autorewrite with rdmap] (Ltac profile,           round pr1). *)
Local Ltac gpchainRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpleafRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_post_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpleafRf m atompR leafR atomp fsetup fatom])
  end
  end
with gpleafRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainRf m atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainRf m atompR leafR atomp fsetup fatom
  end
  end.

Theorem arm24_Rk : ARMk 24%N 1.
Proof.
  intros E0 w0 kk Hkk HR0. pose proof RSimD.Lz_req as HLz. cbn [z_stepD_all]. unfold op_inf_back.
  (*                 the walk split by depth (was one 2.1 s sentence: gpchain atomZp5 fsetupZ5 atomZ5 = gpchainR gpnoR gpnoR ..) *)
  gpchainRf constr:(6%nat) gpnoR gpnoR atomZp5 fsetupZ5 atomZ5.
  all: gpleafRf constr:(6%nat) gpnoR gpnoR atomZp5 fsetupZ5 atomZ5.
  all: gpleafR gpnoR gpnoR atomZp5 fsetupZ5 atomZ5.
Qed.
End RZ.

(** THE instance: ZArmsR's [armRZ 24] (room is free there: EquivD.CL_P) *)
Theorem arm24_R : armRZ 24%N.
Proof.
  unfold armRZ, z_stepD_allP. intros E0 w0 _. eapply RSDat_room_eqA.
  exact (@arm24_Rk _ _ _ _ nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps raw_malloc raw_malloc raw_free raw_free
                   RXP RXP_get RXP_set RXP_perm _ _ _ malloc_pairC CL_P free_pair E0 w0 1 ltac:(lia) I).
Qed.
(** J3 (e) (d): arm 23 (a value-fact arm) at the instance *)
Theorem arm23_R : armRZ 23%N.
Proof. unfold armRZ, z_stepD_allP. instZkO @arm23_RkO 3. Qed.
