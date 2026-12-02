(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate DeflInitLib.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MP := (ArmKitP.MP libinvZ).
#[local] Abbreviation KILLP := (z_killS zkillD_defP zkillD_infP zkillD_gzP).
#[local] Abbreviation ST X k d0 := (stG X (MP k d0)).

 
 
 
Lemma hscan_hit : forall k i start kind (hs : list (handle zobj)) slot,
  hscan Lz k i start kind hs = Some slot -> (slot < 16)%N /\ h_kind (nthN slot hs h_empty) = kind.
Proof.
  induction k as [|k IH]; intros i start kind hs slot H; cbn -[N.modulo N.add nthN] in H; [discriminate H|].
  destruct (Z.eqb_spec (h_kind (nthN ((start + i) mod 16) hs h_empty)) kind) as [E|NE].
  - injection H as <-. split; [apply N.mod_upper_bound; discriminate| exact E].
  - exact (IH _ _ _ _ _ H).
Qed.

 
Lemma dsl_hget_hit : forall X (d0 : DS) kind, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  dspecP (atG X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget Lz kind)
         (stGv X (fun g d' => MP 0 d0 d' /\ forall slot e, g = Some (slot, e) ->
                              (slot < 16)%N /\ e = nthN slot (d_h d') h_empty /\ h_kind e = kind)).
Proof.
  intros X d0 kind Hd Hl Hpc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget.
  eapply bind_stGv; [apply (dsl_choice_X X [] 0 d0 d0 _ (proj2 (MPX_nil 0 d0 d0) (MP_start d0 Hd Hl Hpc))); cbv; discriminate|].
  intros start d1 [_ M1]. apply MPX_nil in M1.
  eapply resG_stGv; [apply pure_G; cbn [fst snd]; destruct (hscan _ _ _ _ _ _); reflexivity|]. cbn [fst snd].
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|] eqn:HS; cbn [fst snd].
  - split; [exact M1|]. intros slot' e E. injection E as <- <-. destruct (hscan_hit _ _ _ _ _ _ HS) as [H1 H2]. auto.
  - split; [exact M1|]. intros slot' e E. discriminate E.
Qed.

 
Lemma libinvZ_OI : forall (d : DS) i o, dinv d -> libinvZ d -> h_p (nthN i (d_h d) h_empty) = Some o -> lib_payload (Some o) = true -> OI_D o.
Proof.
  intros d i o Hd (_ & O & _) Hp Hl. rewrite nthN_nth in Hp.
  destruct (Nat.lt_ge_cases (N.to_nat i) (length (d_h d))) as [Hi|Hi]; [| rewrite nth_oob in Hp by exact Hi; discriminate Hp].
  apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| exact Hl].
Qed.

 
 
 
Lemma dsl_zalloc_mf : forall X (d0 : DS) n, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  dspecP (atG X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) (ST X 0 d0).
Proof.
  intros X d0 n Hd Hl Hpc. eapply dsl_zalloc_stG; [exact Hd|]. intros d' Hd' [->|[p ->]].
  - apply MP_start; assumption.
  - split; [exact Hd'|]. split.
    + destruct Hl as (A & B & C). split; [destruct d0; exact A| split; [destruct d0; exact B| destruct d0; exact C]].
    + unfold zalloc_push. destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
Qed.

 
 
 
 
Lemma gsOK_dsz : forall t zc lvl method wb ml st, di_bad lvl method wb ml st = false -> dsz (gsOK t zc lvl method wb ml st).
Proof.
  intros t zc lvl method wb ml st Hok. destruct (di_ranges lvl method wb ml st Hok) as (HM & _ & HW & _).
  unfold gsOK.
  lazymatch goal with |- dsz (sLM ?a1 ?a2 ?a3 ?a4 ?a5 ?b1 ?b2 ?b3 ?b4 ?b5 ?c ?w ?w9 ?m ?lv ?s ?me) =>
    destruct (sizes_LM a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c w w9 m lv s me) as (W & H & B & _) end.
  unfold dsz. rewrite W, H, B, !Z.shiftl_1_l.
  split; [apply pow2_range_9_15; lia| split; [apply pow2_range_8_16; lia| apply pow2_range_7_15; lia]].
Qed.

Section Init.
  Variables (zc : ZCall) (lvl method wb ml st : Z).
  Definition RDf (a : option deflate_state * ZRet) : Prop := fst a = None.
  Definition RDs (t : Z) (a : option deflate_state * ZRet) (es : list zev) : Prop :=
    di_bad lvl method wb ml st = false
    /\ fst a = Some (gsOK t zc lvl method wb ml st) /\ zr_rc (snd a) = Z_OK
    /\ def_blks (gsOK t zc lvl method wb ml st) = za_ids es /\ dleg (gsOK t zc lvl method wb ml st) /\ dsz (gsOK t zc lvl method wb ml st).

  Theorem deflateInit2_runN : run_lemmaN 5 req_fa G0 (fun hk => deflateInit2_m hk zc lvl method wb ml st) RDf RDs.
  Proof.
    intros t sc cf.
    destruct (deflateInit2_run req_fa t sc cf zc lvl method wb ml st req_fa_ok) as (r & g' & E & Hs & Hc & CASES).
    exists r, g'. split; [exact E|]. split; [exact Hs|]. split; [exact Hc|].
    destruct CASES as [[N LT]|(Hbad & F0 & F1 & F2 & F3 & F4 & Hr & Hz & ->)]; [left; split; [exact LT| exact N]| right].
    destruct (init_ok_facts req_fa t sc cf zc lvl method wb ml st Hbad req_fa_ok F0 F1 F2 F3 F4) as (REV & _ & NZA & BL & DL & RC).
    cbn [zg_log zg_tick ggh]. rewrite REV.
    split.
    { cbn [chrono]. unfold gtk.
      repeat match goal with
             | |- True => exact I
             | |- _ = _ /\ _ => split; [reflexivity|]
             | |- (1 <= _ <= _) /\ _ => split; [solve [first [eapply (req_QS req_fa)| eapply (req_QW req_fa)| eapply (req_QH req_fa)| eapply (req_QB req_fa)]; eauto using req_fa_ok]|]
             end. }
    split; [cbn [length ginit_evs Z.of_nat Pos.of_succ_nat Pos.succ]; lia|]. split; [reflexivity|].
    unfold RDs. split; [exact Hbad|]. split; [exact Hr|]. split; [rewrite Hz; exact RC|].
    split; [rewrite BL; reflexivity| split; [exact DL| exact (gsOK_dsz t zc lvl method wb ml st Hbad)]].
  Qed.

   
  Theorem deflateInit2_reqs : ZArmsFacts12.log_reqsN 5 req_fa G0 (fun hk => deflateInit2_m hk zc lvl method wb ml st).
  Proof.
    intros t sc cf a g' E.
    destruct (deflateInit2_runN t sc cf) as (r & g2 & E2 & _ & _ & CASES).
    rewrite E2 in E. injection E as <- <-.
    destruct CASES as [[LT _]|(CH & LEN & _)]; [exact (conj (lt_req _ _ _ LT) (lt_nza _ _ _ LT))|].
    split; [rewrite <- (rev_involutive (zg_log g2)); apply Forall_rev; exact (chrono_req _ _ _ CH)|].
    rewrite <- nZA_rev, (chrono_nZA _ _ _ CH), length_rev. exact LEN.
  Qed.
End Init.

 
 
 
 
Definition WDEF (w : option defh) (d : DS) : Prop :=
  match w with
  | None => True
  | Some (slot, hn, z, ds) =>
      (slot < 16)%N /\ h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds) /\ h_kind (nthN slot (d_h d) h_empty) = K_DEF
      /\ h_n (nthN slot (d_h d) h_empty) = hn /\ 0 <= hn < 2^64 /\ dleg ds /\ dsz ds
  end.

Lemma wb_of_range : forall base wrap, 8 <= base <= 16 -> -16 <= wb_of base wrap <= 32.
Proof. intros base wrap Hb. unfold wb_of. destruct (wrap =? 0)%N; [lia|]. destruct (wrap =? 1)%N; lia. Qed.

Theorem want_def_P : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) X k (d0 d : DS), MP k d0 d -> 0 <= k ->
  k + 6 + GZCLOSE_TICKS_S <= ARM_NOTES_MAX -> arm_room d0 ->
  dspecP (atG X d) (want_def raw_malloc raw_free ps_so set_so_ps) (stGv X (fun w d' => MP (k + 6 + GZCLOSE_TICKS_S) d0 d' /\ WDEF w d')).
Proof.
  intros GZ X k d0 d M Hk HK HR. pose proof HR as (P0 & HT & HO). unfold want_def.
  assert (HG15 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  destruct M as (D & L & F). pose proof (mf_pc _ _ _ F) as Pd.
   
  eapply bind_stGv; [apply dsl_hget_hit; [exact D| exact L| destruct F; lia]|]. intros g d1 [M1 Hg].
  assert (M1' : MP k d0 d1) by (eapply MP_join0; [split; [exact D| split; [exact L| exact F]]| exact M1]).
  destruct g as [[slot e]|].
  -  
    destruct (Hg slot e eq_refl) as (Hs & -> & Hk3). destruct M1' as (D1 & L1 & F1).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) (nthN slot (d_h d1) h_empty)) as Hn.
    destruct (h_p (nthN slot (d_h d1) h_empty)) as [[bs|bs|z ds|z st'|g|fd]|] eqn:Hp;
      try (eapply resG_stGv; [apply ret_G|]; split; [split; [exact D1| split; [exact L1| eapply mf_mono; [exact F1| lia]]]| exact I]).
    eapply resG_stGv; [apply ret_G|]. split; [split; [exact D1| split; [exact L1| eapply mf_mono; [exact F1| lia]]]|].
    cbn [WDEF]. split; [exact Hs|]. split; [exact Hp|]. split; [exact Hk3|]. split; [reflexivity|].
    split; [apply Hn; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ (di_wf _ D1)); lia|].
    exact (libinvZ_OI d1 slot _ D1 L1 Hp eq_refl).
  -  
    destruct M1' as (D1 & L1 & F1).
    eapply (bind_stG _ _ X _ (MP k d0)); [eapply stG_weaken; [apply dsl_zalloc_mf; [exact D1| exact L1| destruct F1; lia]| intros d2 M2; eapply MP_join0; [split; [exact D1| split; [exact L1| exact F1]]| exact M2]]|].
    intros ok d2 M2. destruct ok; cbn [negb].
    2:{ eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M2| lia]| exact I]. }
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.step_mf libinvZ _ _ X k d0 d2 _ M2); [intros; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros lv d3 M3.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.stepv_mf libinvZ _ _ X k d0 d3 (fun c => (8%N <> 0%N -> (c < 8)%N)) _ M3); [intros; apply (dsl_choice_mfv _ _ _ _ _ (AMZ GZ)); auto|]. intros bsc d4 Hbsc M4.
    specialize (Hbsc ltac:(discriminate)).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.step_mf libinvZ _ _ X k d0 d4 _ M4); [intros; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros wrap d5 M5. cbv zeta.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.step_mf libinvZ _ _ X k d0 d5 _ M5); [intros; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros mlc d6 M6.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.step_mf libinvZ _ _ X k d0 d6 _ M6); [intros; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto|]. intros stc d7 M7. cbv zeta.
     
    match goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => deflateInit2_m hk ?zc ?lvl ?method ?wb ?ml ?st)) _) _ =>
      eapply (zliftD_new _ _ X k 5 d0 d7 req_fa G0 (RDf) (RDs zc lvl method wb ml st));
        [exact M7| exact Hk| lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia| exact HT| apply deflateInit2_runN| |] end.
    +  
      intros [os zr] d8 HRf M8. unfold RDf in HRf. cbn [fst] in HRf. subst os. cbv beta iota.
      unfold znote. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitP.note_step_mf _ _ _ _ _ (AMZ GZ) _ X (k + 5) d0 d8); [exact M8| lia| unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia|]. intros d9 M9.
      eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M9| lia]| exact I].
    +  
      intros [os zr] d8 es HRs M8. unfold RDs in HRs. cbn [fst snd] in HRs. destruct HRs as (Hbad & Hos & Hrc & Hbl & Hdl). subst os. cbv beta iota.
      unfold znote. eapply bind_stG.
      { eapply stG_weaken; [apply (note_X X (za_ids es) (k + 5) d0 d8); [exact M8| lia| destruct M8 as (_ & _ & F8); destruct F8; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| intros d9 M9; exact M9]. }
      intros [] d9 M9. rewrite Hrc, Z.eqb_refl.
      match goal with |- context [wb_of ?b ?w + WB_BIAS] => assert (Hn64 : 0 <= wb_of b w + WB_BIAS < 2^64) end.
      { match goal with |- 0 <= wb_of ?b ?w + _ < _ => pose proof (wb_of_range b w) as Hw end.
        unfold WB_BIAS. match type of Hw with ?p -> _ => assert (Hb : p); [| specialize (Hw Hb); lia] end.
        match goal with |- 8 <= (if ?c then 9 else _) <= 16 => destruct c; lia end. }
      eapply bind_stGv.
      { eapply (hput_fileX GZ X (za_ids es) (k + 5 + 1) d0 d9 _ _ _ M9);
          [lia| unfold ARM_TICKS_MAX, ARM_NOTES_MAX in *; lia
          | cbn [obj_blks]; unfold def_blks; cbn [length]; rewrite !length_app;
            match goal with |- (S (length (oblk (ds_window_blk ?ds)) + _) <= 5)%nat =>
              pose proof (oblk_len (ds_window_blk ds)); pose proof (oblk_len (ds_prev_blk ds));
              pose proof (oblk_len (ds_head_blk ds)); pose proof (oblk_len (ds_pending_buf_blk ds)); lia end
          | reflexivity| exact Hdl| rewrite <- Hbl; cbn [obj_blks]; apply Permutation_refl| cbv; split; [discriminate| discriminate]| exact Hn64]. }
      intros slot d10 (M10 & Hslot & HE).
      eapply resG_stGv; [apply ret_G|]. split; [eapply MP_mono; [exact M10| lia]|].
      cbn [WDEF]. rewrite HE. cbn [h_p h_kind h_n]. split; [exact Hslot|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hn64| exact Hdl].
Qed.

 
Definition WDEFv (w : option defh) : Prop :=
  match w with None => True | Some (slot, hn, z, ds) => (slot < 16)%N /\ 0 <= hn < 2^64 /\ dleg ds /\ dsz ds end.
Lemma WDEF_v : forall w d, WDEF w d -> WDEFv w.
Proof. intros [[[[slot hn] z] ds]|] d; cbn; [| exact id]. intros (A & _ & _ & _ & B & C). auto. Qed.

Lemma armG_want_def : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) {B} (g : option defh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 6 + GZCLOSE_TICKS_S <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w, WDEFv w -> armG X (k + 6 + GZCLOSE_TICKS_S) d0 (g w) Q) ->
  armG X k d0 (bindD (want_def raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros GZ B g X k d0 Q Hk HK HR Hg d M. eapply bind_stGv; [apply (want_def_P GZ X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. apply (Hg w (WDEF_v w d' W) d' M').
Qed.
 
Lemma armG_want_def_st : forall (GZ : GzCloseRunNoWf.gzclose_run_nowf_stmt) {B} (g : option defh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 6 + GZCLOSE_TICKS_S <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w d', WDEF w d' -> MP (k + 6 + GZCLOSE_TICKS_S) d0 d' -> dspecP (atG X d') (g w) Q) ->
  armG X k d0 (bindD (want_def raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros GZ B g X k d0 Q Hk HK HR Hg d M. eapply bind_stGv; [apply (want_def_P GZ X k d0 d M Hk HK HR)|].
  intros w d' [M' W]. exact (Hg w d' W M').
Qed.
