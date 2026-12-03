(* OP_DEF_COPY (arm 12): Api14.deflateCopy14_m's run lemma (zlib 1.4,                        ; was
   DeflateApi2.deflateCopy_m: the two rows differ only in the copy's state on success) for the unbalanced atom (its five grants stay with the copy, or
   deflateEnd(dest) frees what it got), then the arm's P / L / R.  The requests are library-sized under OI_D's [dsz]
   (P / L); the lockstep pass knows no stream invariant, so R uses the u32 [items] alone (RSimD.REQMAXD). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsR.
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
(** library-sized under OI_D's [dsz] (the run lemma, P / L) *)
Lemma req_fa_copy_ok : forall ds, dsz ds ->
  1 <= req_fa 1 SIZEOF_deflate_state <= LIBREQ_MAX /\ 1 <= req_fa (wrap32 (ds_w_size ds)) 2 <= LIBREQ_MAX
  /\ 1 <= req_fa (wrap32 (ds_hash_size ds)) 2 <= LIBREQ_MAX /\ 1 <= req_fa (wrap32 (ds_lit_bufsize ds)) LIT_BUFS <= LIBREQ_MAX.
Proof.
  intros ds (W & H & B). rewrite !wrap32_id by lia. unfold SIZEOF_deflate_state, LIT_BUFS.
  split; [apply req_fa_range; lia|]. split; [apply req_fa_range; lia|]. split; apply req_fa_range; lia.
Qed.
(** bounded by the u32 [items] alone (the lockstep pass, R) *)
Lemma req_fa_u32_D : forall x c, 0 <= c <= 4 -> 0 <= req_fa (wrap32 x) c <= REQMAXD.
Proof. intros x c Hc. pose proof (wrap32_range x). unfold req_fa, REQMAXD. nia. Qed.

(** the cleanup of a refused array grant: deflateEnd(dest) frees what it got (pending, head, prev, window), then the state block *)
Lemma copy_fail_run : forall (rw rp rh rb : option (N * (Z -> Z))) b0 tk sc cf L,
  ZIface.sbind (try_free HKfa (option_map fst rb)) (fun _ => ZIface.sbind (try_free HKfa (option_map fst rh)) (fun _ =>
  ZIface.sbind (try_free HKfa (option_map fst rp)) (fun _ => ZIface.sbind (try_free HKfa (option_map fst rw)) (fun _ =>
  ZIface.sbind (zfree HKfa b0) (fun _ => ZIface.sret (@None deflate_state, Z_MEM_ERROR)))))) (mkG tk sc cf L)
  = Prog.MRet ((None, Z_MEM_ERROR), mkG tk sc cf (ZF b0 :: ofree (option_map fst rw) ++ ofree (option_map fst rp)
                                                ++ ofree (option_map fst rh) ++ ofree (option_map fst rb) ++ L)).
Proof. intros. destruct rw as [[? ?]|], rp as [[? ?]|], rh as [[? ?]|], rb as [[? ?]|]; reflexivity. Qed.

(* ===================================================================== *)
(** ** deflateCopy as a run lemma for the unbalanced atom *)
(* ===================================================================== *)
Section Copy.
  Variable ds : deflate_state.
  Definition CRf (a : option deflate_state * Z) : Prop := fst a = None.
  Definition CRs (t : Z) (a : option deflate_state * Z) (es : list zev) : Prop :=
    exists dd, fst a = Some dd /\ snd a = Z_OK /\ def_blks dd = za_ids es /\ dleg dd /\ dsz dd.

  Hypothesis Hd : dleg ds.
  Hypothesis Hz : dsz ds.

  Theorem deflateCopy_runN : run_lemmaN 5 req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) CRf CRs.
  Proof.
    destruct (req_fa_copy_ok ds Hz) as (RS & RW & RH & RB).
    intros t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []).
    unfold Api14.deflateCopy14_m. pose proof Hd as Hc. unfold dleg in Hc. rewrite Hc. cbv beta iota.
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_deflate_state)). cbv beta.
    unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
    { (* the state block refused *)
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [| reflexivity]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
      - exists 1%nat. split; [reflexivity| lia].
      - unfold gev. rewrite F0. repeat constructor.
      - unfold gev. rewrite F0. cbn; lia.
      - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 2 _ _ _)). cbv beta.
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 3 _ _ _)). cbv beta.
    rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 4 _ _ _)). cbv beta.
    pose (ISSUE := [gev t sc cf 0 (req_fa 1 SIZEOF_deflate_state); gev t sc cf 1 (req_fa (wrap32 (ds_w_size ds)) 2);
                    gev t sc cf 2 (req_fa (wrap32 (ds_w_size ds)) 2); gev t sc cf 3 (req_fa (wrap32 (ds_hash_size ds)) 2);
                    gev t sc cf 4 (req_fa (wrap32 (ds_lit_bufsize ds)) LIT_BUFS)]).
    unfold ggr, ggh.
    destruct (gden t sc cf 1) eqn:F1, (gden t sc cf 2) eqn:F2, (gden t sc cf 3) eqn:F3, (gden t sc cf 4) eqn:F4; cbv beta iota.
    (* an array grant refused: deflateEnd(dest), balanced (LIFO) *)
    all: try solve [
      eexists _, _; split; [apply copy_fail_run|];
      cbn [zg_sched32 zg_cfg zg_tick zg_log fst]; split; [reflexivity|]; split; [reflexivity|];
      left; split; [| reflexivity];
      constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log]; try reflexivity;
      [ exists 5%nat; split; [reflexivity| lia]
      | unfold gev; rewrite ?F0, ?F1, ?F2, ?F3, ?F4; cbv beta iota; cbn [option_map fst ofree app];
        repeat (apply Forall_cons; [cbn [req_okT]; first [exact I| assumption]|]); apply Forall_nil
      | unfold gev; rewrite ?F0, ?F1, ?F2, ?F3, ?F4; cbv beta iota; cbn [option_map fst ofree app nZA]; lia
      | apply (balanced_lifo _ ISSUE);
        [ unfold allocs_only, ISSUE; repeat constructor; apply gev_alloc
        | unfold ISSUE, gev; rewrite ?F0, ?F1, ?F2, ?F3, ?F4; reflexivity ] ] ].
    (* all granted: the copy holds the five new blocks *)
    eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log fst snd]. split; [reflexivity|]. split; [reflexivity|].
    right. unfold gev. rewrite F0, F1, F2, F3, F4. cbv beta iota.
    split.
    { cbn [rev app chrono]. unfold gtk.
      repeat match goal with
             | |- True => exact I
             | |- _ = _ /\ _ => split; [reflexivity|]
             | |- (1 <= _ <= _) /\ _ => split; [assumption|]
             end. }
    split; [cbn [length]; lia|]. split; [reflexivity|].
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [eapply (dleg_of_sk ds); [reflexivity| exact Hd]| exact Hz].
  Qed.
End Copy.

(** the lockstep pass: every grant is u32-sized, whatever the state *)
Theorem deflateCopy_reqsD : forall ds t sc cf a g',
  Api14.deflateCopy14_m HKfa ds (mkG t sc cf []) = Prog.MRet (a, g') -> Forall req_ok (zg_log g').
Proof.
  intros ds t sc cf a g'. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold Api14.deflateCopy14_m.
  destruct (deflateStateCheck ds); cbv beta iota; [rewrite ZLogFacts.sret_run; intros E; injection E as _ <-; constructor|].
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_deflate_state)). cbv beta.
  unfold ggr at 1. destruct (gden t sc cf 0) eqn:F0; cbv beta iota.
  { rewrite ZLogFacts.sret_run. intros E. injection E as _ <-. cbn [zg_log ggh]. unfold gev. rewrite F0. repeat constructor. }
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 1 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 2 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 3 _ _ _)). cbv beta.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (zalloc_ggh req_fa t sc cf 4 _ _ _)). cbv beta.
  unfold ggr, ggh.
  destruct (gden t sc cf 1) eqn:F1, (gden t sc cf 2) eqn:F2, (gden t sc cf 3) eqn:F3, (gden t sc cf 4) eqn:F4; cbv beta iota.
  all: first [rewrite copy_fail_run | cbv zeta; rewrite ZLogFacts.sret_run]; intros E; injection E as _ <-; cbn [zg_log];
       unfold gev; rewrite ?F0, ?F1, ?F2, ?F3, ?F4; cbv beta iota; cbn [option_map fst ofree app];
       repeat (apply Forall_cons; [cbn [req_ok]; first [exact I| apply req_fa_u32_D; try unfold LIT_BUFS; lia
                                                       | unfold req_fa, SIZEOF_deflate_state, REQMAXD; lia]|]);
       apply Forall_nil.
Qed.

(* ===================================================================== *)
(** ** P *)
(* ===================================================================== *)
Lemma armG_zalloc_d4 : forall {B} (g : bool -> MDP B) X k (d0 : DS) n Q,
  (forall ok, armG X k d0 (g ok) Q) -> armG X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armG_step; [intros; apply dsl_zalloc_mfZ; assumption| exact Hg]. Qed.

Section P.
  Theorem arm12_P : armPZ 12%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_copy.
    apply (armG_specP X 12 d0 _ D L P); [cbv; discriminate|].
    apply armG_want_def; [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbv beta iota; [| asteps].
    cbn [WDEFv] in Hw. destruct Hw as (Hs & Hn64 & Hdl & Hsz).
    apply armG_zalloc_d4; intros ok. cbv beta. asteps.
    intros d1 M1.
    eapply (zliftD_new _ _ X (0 + 6) 5 d0 d1 req_fa G0 CRf CRs);
      [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (deflateCopy_runN ds Hdl Hsz)| |].
    - (* failure: balanced *)
      intros [od rc] d2 HRf M2. unfold CRf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 6 + 5) d0 m Q) by exact (G d M2) end.
      asteps.
    - (* the copy: its five grants pending, then filed *)
      intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & Hdl' & Hsz'). cbn [fst snd] in Hod, Hrc. subst od rc.
      cbv beta iota. rewrite Z.eqb_refl.
      unfold znote at 1. eapply bind_stG.
      { eapply stG_weaken; [apply (note_X X (za_ids es) (0 + 6 + 5) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      eapply bind_stGv.
      { eapply (hput_fileX X (za_ids es) (0 + 6 + 5 + 1) d0 d3 _ _ _ M3);
          [lia| reflexivity| exact (conj Hdl' Hsz')| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot' d4 (M4 & _ & _). eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End P.

(* ===================================================================== *)
(** ** L *)
(* ===================================================================== *)
Lemma armQ_zalloc_d4 : forall {B} (g : bool -> MDP B) (X : list (bptr * Z)) k (d0 : DS) n Q,
  (forall ok, armQ X k d0 (g ok) Q) -> armQ X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 n Q Hg. apply armQ_step; [intros; apply dsl_zalloc_mfLZ; assumption| exact Hg]. Qed.

Section L.
  Theorem arm12_L : armLZ 12%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_copy.
    apply (armQ_specL X 12 d0 _ D L P HX); [cbv; discriminate|].
    apply armQ_want_def; [lia| cbv; discriminate| exact HR|]. intros w Hw. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbv beta iota; [| lsteps].
    cbn [WDEFv] in Hw. destruct Hw as (Hs & Hn64 & Hdl & Hsz).
    apply armQ_zalloc_d4; intros ok. cbv beta. lsteps.
    intros d1 M1.
    eapply (zliftD_newL _ _ X (0 + 6) 5 d0 d1 req_fa G0 CRf CRs);
      [exact M1| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply (deflateCopy_runN ds Hdl Hsz)| |].
    - (* failure: balanced *)
      intros [od rc] d2 HRf M2. unfold CRf in HRf. cbn [fst] in HRf. subst od. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 6 + 5) d0 m Q) by exact (G d M2) end.
      lsteps.
    - (* the copy: its five grants pending, then filed *)
      intros [od rc] d2 es HRs M2. destruct HRs as (dd & Hod & Hrc & Hbl & Hdl' & Hsz'). cbn [fst snd] in Hod, Hrc. subst od rc.
      cbv beta iota. rewrite Z.eqb_refl.
      unfold znote at 1. eapply bind_stQ.
      { eapply stQ_weaken; [apply (note_XL X (za_ids es) (0 + 6 + 5) d0 d2); [exact M2| lia| destruct M2 as (_ & _ & F2); destruct F2; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d3 M3; exact M3]. }
      intros [] d3 M3. cbv beta iota.
      eapply bind_stQv.
      { eapply (hput_fileXL X (za_ids es) (0 + 6 + 5 + 1) d0 d3 _ _ _ M3);
          [lia| reflexivity| exact (conj Hdl' Hsz')| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot' d4 (M4 & _ & _). eapply resQ_stQv; [apply ret_Q|]. split; [eapply MPL_mono; [exact M4| lia]| cbv; split; discriminate].
  Qed.
End L.

(* ===================================================================== *)
(** ** R (generic in the two instances; ZArmsR's section, which waits on ZWantI, restated for this arm) *)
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

#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killD (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killD (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2)).
#[local] Abbreviation ARMkO k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Lemma killZ_Rr4 k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF). Qed.
Lemma zliftZ_Rk4 {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.

Ltac atomZ4 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) _ => eapply dsl_hdrop_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) _ => eapply dsl_hclear_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => eapply keepD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_get _) (hd_get _) _ => unfold hd_get; grchain_with atomZ4
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hstore _ _ _ _) (hstore _ _ _ _) _ => unfold hstore; gropen
  | |- _ => gratom_prim
  end.
Ltac fsetupZ4 k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killZ_Rr4 k ltac:(lia)) as HK.
Lemma want_def_RkO4 : forall E (w : dstate (P1 * P2) zt zobj) k, 5 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (want_def malloc1 free1 get1 set1) (want_def malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 5) /\ WOK_def a1).
Proof. intros. eapply want_def_RkO; eassumption. Qed.
Ltac atompRW4 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_def _ _ _ _) (want_def _ _ _ _) _ =>
      let k := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ => eapply (want_def_RkO4 _ _ k); [lia| eassumption| exact HO] end
  end.
(** deflateCopy: the source stream's OI_D (want_def's answer: dleg / dsz) bounds its requests (deflateCopy_runN: 5 grants) *)
Ltac atomZp4 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => Api14.deflateCopy14_m hk ?ds)) _ _ =>
      let k := gproom_k in
      lazymatch goal with HOI : WOK_def (Some (_, _, _, ds)) |- _ =>
        eapply (zliftZ_Rk4 5 _ _ _ (runN_reqsN _ _ _ _ _ _ (deflateCopy_runN ds (proj1 HOI) (proj2 HOI))) _ _ k); [lia| eassumption] end
  end.

(** arm 12 (def_copy), by the value-fact route (                       ): want_def (5) + deflateCopy (5) *)
Theorem arm12_RkO : ARMkO 12%N 10.
Proof.
  intros E0 w0 kk Hkk HR0 HO0. pose proof RSimD.Lz_req as HLz. cbn [z_stepD_all]. unfold op_def_copy.
  gpchainR atompRW4 leafOI atomZp4 fsetupZ4 atomZ4.
Qed.
End RZ.
(** J3 (e) (d): arm 12 at the instance (the arm interface field carries the OKH premise) *)
Theorem arm12_R : armRZ 12%N.
Proof. unfold armRZ, z_stepD_allP. instZkO @arm12_RkO 10. Qed.
