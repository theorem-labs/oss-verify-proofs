(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface GzHeader DeflateState Deflate InflateState Inflate InflateApi2 InflateSync.
Import -(notations) ZIface GzHeader DeflateState Deflate InflateState Inflate InflateApi2 InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmGrowP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsBridgeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
Definition ik5 (s : inflate_state) : N * option N * Z * Z := (is_self_blk s, is_window_blk s, is_wbits s, is_mode s).


Lemma ik5_facts : forall s s' md, ik5 s' = (is_self_blk s, is_window_blk s, is_wbits s, md) -> rqk s' = rqk s ->
  mode_okb md = true -> gmodeW s -> inf_blks s' = inf_blks s /\ gmodeW s'.
Proof.
  intros s s' md E R Hmd (G & W & RQ). unfold ik5 in E. injection E as E1 E2 E3 E4. unfold inf_blks, gmodeW, gmode, pmode. rewrite E1, E2, E3, E4.
  split; [reflexivity| split; [exact Hmd| split; [exact W| exact (CARq_rqk _ _ R RQ)]]].
Qed.
Lemma gmodeW_okb : forall s, gmodeW s -> mode_okb (is_mode s) = true.
Proof. intros s [G _]. exact G. Qed.

 
Lemma igethdr_facts : forall st hid h st' rc h', inflateGetHeader_m st hid h = (st', rc, h') -> gmodeW st -> inf_blks st' = inf_blks st /\ gmodeW st'.
Proof.
  intros st hid h st' rc h' E GW. revert E. unfold inflateGetHeader_m.
  destruct (inflateStateCheck st); [intros E; injection E as <- _ _; split; [reflexivity| exact GW]|].
  destruct (Z.land (is_wrap st) 2 =? 0); intros E; injection E as <- _ _; [split; [reflexivity| exact GW]|].
  apply (ik5_facts st _ (is_mode st)); [destruct st; reflexivity| destruct st; reflexivity| apply gmodeW_okb; exact GW| exact GW].
Qed.

 
Lemma ik5_sync_drain : forall f s acc, ik5 (fst (sync_drain f s acc)) = ik5 s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [sync_drain]; [reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| reflexivity]. rewrite IH. destruct s; reflexivity.
Qed.
 
Lemma ik5_facts15 : forall s s' md, ik5 s' = (is_self_blk s, is_window_blk s, 15, md) -> rqk s' = rqk s ->
  mode_okb md = true -> gmodeW s -> inf_blks s' = inf_blks s /\ gmodeW s'.
Proof.
  intros s s' md E R Hmd (G & W & RQ). unfold ik5 in E. injection E as E1 E2 E3 E4. unfold inf_blks, gmodeW, gmode, pmode.
  rewrite E1, E2, E3, E4. split; [reflexivity| split; [exact Hmd| split; [right; lia| exact (CARq_rqk _ _ R RQ)]]].
Qed.
Lemma rq_sync_drain : forall f s acc, rqk (fst (sync_drain f s acc)) = rqk s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [sync_drain]; [reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| reflexivity]. rewrite IH. destruct s; reflexivity.
Qed.


Lemma isync_facts : forall st zc st' zr, inflateSync_m ivar_16 st zc = (st', zr) -> gmodeW st -> inf_blks st' = inf_blks st /\ gmodeW st'.
Proof.
  intros st zc st' zr E GW. pose proof GW as [G W]. revert E. unfold inflateSync_m.
  destruct (inflateStateCheck st) eqn:Hc; [intros E; injection E as <- _; split; [reflexivity| exact GW]|].
  lazymatch goal with |- (if ?c then _ else _) = _ -> _ => destruct c end; [intros E; injection E as <- _; split; [reflexivity| exact GW]|].
   
  lazymatch goal with |- context [syncsearch (is_have (if ?c then ?A else st)) (zc_input zc)] =>
    assert (H1 : exists md, ik5 (if c then A else st) = (is_self_blk st, is_window_blk st, is_wbits st, md) /\ mode_okb md = true
                            /\ rqk (if c then A else st) = rqk st);
    [| generalize H1; generalize (if c then A else st); intros s1 (md & K1 & Hmd & R1) E]
  end.
  { destruct (negb (Z.eqb (is_mode st) SYNC)); [| exists (is_mode st); split; [reflexivity| split; [exact G| reflexivity]]].
    exists SYNC.
    lazymatch goal with |- context [sync_drain ?f ?s2 []] =>
      pose proof (ik5_sync_drain f s2 []) as KD; pose proof (rq_sync_drain f s2 []) as KR;
      destruct (sync_drain f s2 []) as [s3 buf]; cbn [fst] in KD, KR end.
    cbv beta iota. destruct (syncsearch _ _) as [got x]. unfold ik5 in KD |- *. unfold rqk in KR |- *.
    destruct s3; destruct st; cbn in KD, KR |- *.
    split; [congruence| split; [reflexivity| congruence]]. }
  destruct (syncsearch (is_have s1) (zc_input zc)) as [got len].
  destruct (negb (Z.eqb (is_have (iset_have s1 got)) 4)).
  { injection E as <- _.
    apply (ik5_facts st _ md); [rewrite <- K1; destruct s1; reflexivity| rewrite <- R1; destruct s1; reflexivity| exact Hmd| exact GW]. }
  match type of E with context [inflateReset ivar_16 ?s3 ?z3] =>
    assert (K3 : ik5 s3 = ik5 s1) by (destruct (Z.eqb _ (-1)); destruct s1; reflexivity);
    assert (R3 : rqk s3 = rqk s1) by (destruct (Z.eqb _ (-1)); destruct s1; reflexivity);
    assert (Hc3 : inflateStateCheck s3 = false)
      by (unfold inflateStateCheck; replace (is_mode s3) with md by (rewrite K1 in K3; unfold ik5 in K3; injection K3 as _ _ _ E4; symmetry; exact E4);
          unfold mode_okb in Hmd; apply andb_prop in Hmd as [A B]; apply Z.leb_le in A; apply Z.leb_le in B;
          apply Bool.orb_false_intro; apply Z.ltb_ge; lia);
    destruct (ireset_shape16 s3 z3 Hc3) as (s4 & z4 & E4 & K4 & R4 & RW4); rewrite E4 in E;
    assert (R5 : rqk s4 = rqk st) by (unfold rqk at 1; rewrite R4, RW4; exact (eq_trans R3 R1)); clear R4 RW4 R3
  end.
  injection E as <- _.
  destruct (Z.eqb (is_wbits _) 0).
  - apply (ik5_facts15 st _ TYPE); [| rewrite <- R5; destruct s4; reflexivity| reflexivity| exact GW].
    unfold ik5, ikp in *. rewrite K1 in K3. injection K3 as A1 A2 A3 A4. injection K4 as B1 B2 B3 B4.
    destruct s4; cbn in *. subst. rewrite A1, A2. reflexivity.
  - apply (ik5_facts st _ TYPE); [| rewrite <- R5; destruct s4; reflexivity| reflexivity| exact GW].
    unfold ik5, ikp in *. rewrite K1 in K3. injection K3 as A1 A2 A3 A4. injection K4 as B1 B2 B3 B4.
    destruct s4; cbn in *. subst. rewrite A1, A2, A3. reflexivity.
Qed.

 
 
 
Ltac hstep18 :=
  first [ lazymatch goal with
          | |- armGH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) _) _ => apply armGH_ret_bind; cbv beta iota
          | |- armGH _ _ _ _ (bindD (DslPrimD.dsl_zalloc _ _ _) _) _ => apply armGH_zalloc; intros ?
          end
        | hstep ].
Ltac hsteps18 := repeat hstep18.
Ltac lhstep18 :=
  first [ lazymatch goal with
          | |- armQH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) _) _ => apply armQH_ret_bind; cbv beta iota
          | |- armQH _ _ _ _ (bindD (DslPrimD.dsl_zalloc _ _ _) _) _ => apply armQH_zalloc; intros ?
          end
        | lhstep ].
Ltac lhsteps18 := repeat lhstep18.

 
 
 
Section P.
  Theorem arm18_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 18%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_header.
    unfold hd_new, ib_put, hd_put.
    apply (armG_specP X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps18.
    all: cbn -[OI_D] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI); rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf in HOI.
    all: lazymatch goal with E : inflateGetHeader_m _ _ _ = (?st', ?rc, ?h') |- _ => destruct (igethdr_facts _ _ _ _ _ _ E HOI) as [HB HG] end.
    all: (eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact HG
            | cbv; split; discriminate| exact Hn64|]).
    all: asteps_k.
  Qed.

  Theorem arm22_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 22%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_sync_r2. unfold note_msg.
    apply (armG_specP X (6 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    all: cbn -[OI_D] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI); rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf in HOI.
     
    intros d M E.
    lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.V14.inflateSync_m _ hk ?st (mkZCall ?inb 0 ?z))) _) _ =>
      eapply (zliftD_freeW _ _ X _ d0 d req_fa G0 (RSYNC14 st) _ (ZO_inf z st));
        [exact M| rewrite E; exact Hp| exact Hs| apply inflateSync14_runF| intros ra Fr0 [HPF0 _]; exists (inf_blks (fst ra)); exact HPF0|] end.
    intros [st' zr] Fr d2 [HPF HG] MW Eh Et. cbn [fst] in HPF, HG. cbv beta iota zeta.
    eapply bind_stG;
      [ lazymatch type of Hp with _ = Some ?o => eapply (hstore_shrinkW X Fr _ d0 d2 _ K_INF o (ZO_inf (zr_strm zr) st') _ _) end;
          [exact MW| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPF| reflexivity
          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64]
      | intros [] d3 M3;
        lazymatch goal with |- dspecP (atG X ?d) ?m ?Q => enough (G : armG X (0 + 2 + GZCLOSE_TICKS_S) d0 m Q) by exact (G d M3) end; asteps_k ].
  Qed.
End P.

 
 
 
Section L.
  Theorem arm18_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 18%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_header.
    unfold hd_new, ib_put, hd_put.
    apply (armQ_specL X (4 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps18.
    all: cbn -[OI_D] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI); rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf in HOI.
    all: lazymatch goal with E : inflateGetHeader_m _ _ _ = (?st', ?rc, ?h') |- _ => destruct (igethdr_facts _ _ _ _ _ _ E HOI) as [HB HG] end.
    all: (eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact HG
            | cbv; split; discriminate| exact Hn64|]).
    all: lsteps_k.
  Qed.

  Theorem arm22_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 22%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_sync_r2. unfold note_msg.
    apply (armQ_specL X (6 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    all: cbn -[OI_D] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI); rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf in HOI.
     
    intros d M E.
    lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => InflateSync.V14.inflateSync_m _ hk ?st (mkZCall ?inb 0 ?z))) _) _ =>
      eapply (zliftD_freeWL _ _ X _ d0 d req_fa G0 (RSYNC14 st) _ (ZO_inf z st));
        [exact M| rewrite E; exact Hp| exact Hs| apply inflateSync14_runF| intros ra Fr0 [HPF0 _]; exists (inf_blks (fst ra)); exact HPF0|] end.
    intros [st' zr] Fr d2 [HPF HG] MW Eh Et. cbn [fst] in HPF, HG. cbv beta iota zeta.
    eapply bind_stQ;
      [ lazymatch type of Hp with _ = Some ?o => eapply (hstore_shrinkWL X Fr _ d0 d2 _ K_INF o (ZO_inf (zr_strm zr) st') _ _) end;
          [exact MW| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPF| reflexivity
          | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64]
      | intros [] d3 M3;
        lazymatch goal with |- dspecL (atQ X ?d) ?m ?Q => enough (G : armQ X (0 + 2 + GZCLOSE_TICKS_S) d0 m Q) by exact (G d M3) end; lsteps_k ].
  Qed.
End L.

 
 
 
Theorem armLS_18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 18%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm18_L GZ)]. Qed.

Theorem armPS_18 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 18%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm18_P GZ)]. Qed.

Theorem armLS_22 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 22%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm22_L GZ)]. Qed.

Theorem armPS_22 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 22%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm22_P GZ)]. Qed.
