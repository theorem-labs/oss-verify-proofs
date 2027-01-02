(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2 InflateLeave HarnessFacts.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InflateLeave HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv StepB RSim RSimProg PTotal
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmGrowP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf2.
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
#[local] Abbreviation MP := (ArmKitP.MP libinvZ).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).

 
 
 


Definition ikq (s : inflate_state) : N * Z * Z * Z * Z := (is_self_blk s, is_mode s, is_wbits s, is_reqbits s, is_reqwrap s).

Lemma ikq_uw_core s src e c : ikq (uw_core s src e c) = ikq s.
Proof. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->). destruct s; reflexivity. Qed.
Lemma ikq_uw_fresh s b g : ikq (uw_fresh s b g) = ikq s.
Proof. unfold uw_fresh. destruct s; reflexivity. Qed.
Lemma ikq_havedict s v : ikq (iset_havedict s v) = ikq s.  Proof. destruct s; reflexivity. Qed.
Lemma wb_uw_core s src e c : is_window_blk (uw_core s src e c) = is_window_blk s.
Proof. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->). destruct s; reflexivity. Qed.
Lemma wb_uw_fresh s b g : is_window_blk (uw_fresh s b g) = Some b.
Proof. unfold uw_fresh. destruct s; reflexivity. Qed.
Lemma wb_havedict s v : is_window_blk (iset_havedict s v) = is_window_blk s.  Proof. destruct s; reflexivity. Qed.

 
Lemma ikq_same_facts : forall s s', ikq s' = ikq s -> is_window_blk s' = is_window_blk s -> gmodeW s ->
  inf_blks s' = inf_blks s /\ gmodeW s'.
Proof.
  intros s s' E W (G & WB & Q). unfold ikq in E. injection E as E1 E2 E3 E4 E5. unfold inf_blks, gmodeW, gmode, pmode in *.
  rewrite E1, E2, E3, W. split; [reflexivity| split; [exact G| split; [exact WB| exact (carq_eq2 _ _ E5 E4 Q)]]].
Qed.
 
Lemma ikq_grow_facts : forall s s' b, ikq s' = ikq s -> is_window_blk s = None -> is_window_blk s' = Some b -> gmodeW s ->
  Permutation (inf_blks s') ([b] ++ inf_blks s) /\ gmodeW s'.
Proof.
  intros s s' b E W W' (G & WB & Q). unfold ikq in E. injection E as E1 E2 E3 E4 E5. unfold inf_blks, gmodeW, gmode, pmode in *.
  rewrite E1, E2, E3, W, W'.
  cbn [oblk app]. split; [apply perm_swap| split; [exact G| split; [exact WB| exact (carq_eq2 _ _ E5 E4 Q)]]].
Qed.
 
Lemma gmodeW_MEM : forall s, gmodeW s -> gmodeW (iset_mode s MEM).
Proof. intros s [_ W]. unfold gmodeW, gmode, pmode. destruct s; cbn in *. split; [reflexivity| exact W]. Qed.
Lemma inf_blks_MEM : forall s, inf_blks (iset_mode s MEM) = inf_blks s.  Proof. intros s; destruct s; reflexivity. Qed.

 
Lemma req_fa_window : forall w, (w = 0 \/ 8 <= w <= 23) -> 1 <= req_fa (shl32 1 w) 1 <= LIBREQ_MAX.
Proof.
  intros w Hw. unfold req_fa, shl32, wrap32, LIBREQ_MAX. rewrite Z.shiftl_1_l.
  assert (H : w = 0 \/ w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15
              \/ w = 16 \/ w = 17 \/ w = 18 \/ w = 19 \/ w = 20 \/ w = 21 \/ w = 22 \/ w = 23) by lia.
  repeat (destruct H as [-> | H]; [vm_compute; split; discriminate|]).
  subst w. vm_compute; split; discriminate.
Qed.

 
 
 
Section Ghost.
  Variables (req : Z -> Z -> Z) (t sc : Z) (cf : list Z).
  #[local] Abbreviation HK := (hooksD req G0).
  #[local] Abbreviation GGH := (ggh t sc cf).

  Lemma updatewindow_ggh : forall i L s src e c,
    updatewindow HK s src e c (GGH i L)
    = match is_window_blk s with
      | Some _ => Prog.MRet (Some (uw_core s src e c), GGH i L)
      | None => Prog.MRet (match ggr t sc cf i with
                           | Some (b, g) => Some (uw_core (uw_fresh s b g) src e c)
                           | None => None
                           end, GGH (S i) (gev t sc cf i (req (shl32 1 (is_wbits s)) 1) :: L))
      end.
  Proof.
    intros i L s src e c. unfold updatewindow. destruct (is_window_blk s) as [b|].
    - rewrite (sbind_run _ _ (GGH i L) (Some s) (GGH i L)) by reflexivity. apply uw_core_run.
    - rewrite (sbind_run _ _ (GGH i L) (match ggr t sc cf i with Some (b, g) => Some (uw_fresh s b g) | None => None end)
                 (GGH (S i) (gev t sc cf i (req (shl32 1 (is_wbits s)) 1) :: L))).
      + destruct (ggr t sc cf i) as [[b g]|]; [apply uw_core_run| reflexivity].
      + rewrite (sbind_run _ _ (GGH i L) _ _ (zalloc_ggh req t sc cf i L _ _)). rewrite sret_run.
        unfold ggr. destruct (gden t sc cf i); reflexivity.
  Qed.
End Ghost.

 
 
 
 
Definition RSAME (st : inflate_state) (a : inflate_state * ZRet) : Prop := inf_blks (fst a) = inf_blks st /\ (gmodeW st -> gmodeW (fst a)).
Definition RGROW (st : inflate_state) (t : Z) (a : inflate_state * ZRet) (es : list zev) : Prop :=
  Permutation (inf_blks (fst a)) (za_ids es ++ inf_blks st) /\ (gmodeW st -> gmodeW (fst a)).

Theorem inflateSetDictionary_runN : forall st zc dict, gmodeW st ->
  run_lemmaN 1 req_fa G0 (fun hk => inflateSetDictionary_m hk st zc dict) (RSAME st) (RGROW st).
Proof.
  intros st zc dict GW t sc cf. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold inflateSetDictionary_m.
   
  Ltac refuse := rewrite sret_run; eexists _, _; split; [reflexivity|]; cbn [zg_sched32 zg_cfg fst ggh]; split; [reflexivity|]; split; [reflexivity|];
                 left; split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]
                             | split; [reflexivity| exact (fun H => H)]].
  destruct (inflateStateCheck st); [refuse|].
  destruct (negb (is_wrap st =? 0) && negb (is_mode st =? DICT)); [refuse|].
  cbv zeta. match goal with |- context [if ?bad then ZIface.sret _ else _] => destruct bad end; [refuse|].
  pose proof (updatewindow_ggh req_fa t sc cf 0 [] st (arr_of_list dict) (zlength dict) (zlength dict)) as UW.
  destruct (is_window_blk st) as [b|] eqn:Hwb.
  -  
    rewrite (sbind_run _ _ _ _ _ UW). rewrite sret_run. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]|].
    unfold RSAME. cbn [fst].
    destruct (ikq_same_facts st (iset_havedict (uw_core st (arr_of_list dict) (zlength dict) (zlength dict)) 1)
                ltac:(rewrite ikq_havedict; apply ikq_uw_core) ltac:(rewrite wb_havedict, wb_uw_core; reflexivity) GW) as [A B].
    split; [exact A| intros _; exact B].
  - unfold ggr, gev in UW. destruct (gden t sc cf 0) eqn:F0; rewrite (sbind_run _ _ _ _ _ UW).
    +  
      rewrite sret_run. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 1%nat; split; [reflexivity| lia]| repeat constructor| cbn; lia| intros ps bs _; reflexivity]|].
      unfold RSAME. cbn [fst]. split; [apply inf_blks_MEM| intros G; apply gmodeW_MEM; exact G].
    +  
      rewrite sret_run. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      right. cbn [zg_log zg_tick rev app length za_ids]. unfold gtk. cbn [ticks].
      split; [split; [reflexivity| split; [apply req_fa_window; exact (proj1 (proj2 GW))| exact I]]|]. split; [cbn; lia|]. split; [reflexivity|].
      unfold RGROW. cbn [fst za_ids app].
      lazymatch goal with |- Permutation (inf_blks ?s2) _ /\ _ =>
        destruct (ikq_grow_facts st s2 (Z.to_N t) ltac:(rewrite ikq_havedict, ikq_uw_core; apply ikq_uw_fresh) Hwb
                    ltac:(rewrite wb_havedict, wb_uw_core; apply wb_uw_fresh) GW) as [A B] end.
      split; [exact A| intros _; exact B].
Qed.

Theorem inflateSetDictionary_reqs : forall st zc dict, gmodeW st ->
  ZArmsFacts12.log_reqsN 1 req_fa G0 (fun hk => inflateSetDictionary_m hk st zc dict).
Proof.
  intros st zc dict GW t sc cf a g' E.
  destruct (inflateSetDictionary_runN st zc dict GW t sc cf) as (r & g2 & E2 & _ & _ & CASES).
  rewrite E2 in E. injection E as <- <-.
  destruct CASES as [[LT _]|(CH & LEN & _)]; [exact (conj (lt_req _ _ _ LT) (lt_nza _ _ _ LT))|].
  split; [rewrite <- (rev_involutive (zg_log g2)); apply Forall_rev; eapply chrono_req; exact CH|].    
  rewrite <- nZA_rev, (chrono_nZA _ _ _ CH), length_rev. exact LEN.
Qed.


 
 
 
Section P.
  Theorem arm16_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 16%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_setdict. unfold note_msg.
    apply (armG_specP X (6 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf in HOI.
    intros d M E.
    lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateSetDictionary_m hk ?st ?zc ?dict)) _) _ =>
      eapply (zliftD_newK _ _ X _ 1 d0 d req_fa G0 (RSAME st) (RGROW st));
        [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateSetDictionary_runN; exact HOI| |] end.
    -  
      intros [st' zr] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
      lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armGH X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 H m Q) by exact (G dd M2 (eq_trans Eh E)) end.
      eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
      asteps_k.
    -  
      intros [st' zr] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
      eapply bind_stG.
      { lazymatch type of Hp with _ = Some ?o =>
          eapply (hstore_growX X (za_ids es) _ d0 d2 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
            [exact M2| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPB| reflexivity
            | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64| cbn [obj_blks]; unfold inf_blks; cbn [length];
              match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end] end. }
      intros [] d3 M3.
      lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armG X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 m Q) by exact (G dd M3) end.
      asteps_k.
  Qed.
End P.

Section L.
  Theorem arm16_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 16%N.
  Proof.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_inf_setdict. unfold note_msg.
    apply (armQ_specL X (6 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf in HOI.
    intros d M E.
    lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflateSetDictionary_m hk ?st ?zc ?dict)) _) _ =>
      eapply (zliftD_newKL _ _ X _ 1 d0 d req_fa G0 (RSAME st) (RGROW st));
        [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflateSetDictionary_runN; exact HOI| |] end.
    -  
      intros [st' zr] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
      lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQH X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 H m Q) by exact (G dd M2 (eq_trans Eh E)) end.
      eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
      lsteps_k.
    -  
      intros [st' zr] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
      eapply bind_stQ.
      { lazymatch type of Hp with _ = Some ?o =>
          eapply (hstore_growXL X (za_ids es) _ d0 d2 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
            [exact M2| lia| exact Hs| rewrite Eh, E; exact Hp| rewrite Eh, E; exact Hk| rewrite Eh, E; exact Hn| cbn [obj_blks]; exact HPB| reflexivity
            | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.OI_D_inf; exact (HG HOI)| cbv; split; discriminate| exact Hn64| cbn [obj_blks]; unfold inf_blks; cbn [length];
              match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end] end. }
      intros [] d3 M3.
      lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQ X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 m Q) by exact (G dd M3) end.
      lsteps_k.
  Qed.
End L.

 
 
 
Theorem armLS_16 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 16%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm16_L GZ)]. Qed.

Theorem armPS_16 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 16%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm16_P GZ)]. Qed.
