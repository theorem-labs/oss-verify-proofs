(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2
     InfBack.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsBridgeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf3S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsInf5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader InflateHead InflateLeave HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeepH. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf2.
#[local] Abbreviation DS := (dstate bptr zt zobj).



Lemma iko_uw_core : forall s src e c, iko (uw_core s src e c) = iko s.
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.
Lemma gko_gmodeW : forall s, gko s <-> gmodeW s.
Proof.
  intros s. unfold gko, wlb, gmodeW, gmode.
  rewrite !andb_true_iff, carqb_iff, orb_true_iff, andb_true_iff, Z.eqb_eq, !Z.leb_le. tauto.
Qed.

Section A20.
  Variables (t sc : Z) (cf : list Z).

  Lemma inf_leave_h_run20 : forall flush w, gko (w_s w) ->
    exists s' zr g', inf_leave_h (hooksD req_fa G0) flush w (ggh t sc cf 0 []) = Prog.MRet ((s', zr), g')
      /\ is_self_blk s' = is_self_blk (w_s w) /\ is_head s' = is_head (w_s w) /\ gko s'
      /\ ((g' = ggh t sc cf 0 [] /\ is_window_blk s' = is_window_blk (w_s w))
          \/ (is_window_blk (w_s w) = None /\ g' = ggh t sc cf 1 [gev t sc cf 0 (req_fa (shl32 1 (is_wbits (w_s w))) 1)]
              /\ is_window_blk s' = option_map fst (ggr t sc cf 0))).
  Proof.
    intros flush [s c r] Hg. cbn [w_s] in Hg |- *. unfold gko in *. unfold inf_leave_h. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
    match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota.
    all: match goal with |- context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
     
    all: try solve [
      rewrite (ZLogFacts.sbind_run _ _ (ggh t sc cf 0 []) _ (ggh t sc cf 0 [])) by reflexivity; cbv beta iota; unfold ZIface.sret;
      eexists _, _, _; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact Hg|];
      left; split; reflexivity ].
     
    all: unfold ZIface.sbind at 1; rewrite (updatewindow_ggh req_fa t sc cf 0 []);
         match goal with |- context [match is_window_blk ?S with Some _ => _ | None => _ end] =>
           change (is_window_blk S) with (is_window_blk s); change (is_wbits S) with (is_wbits s) end;
         destruct (is_window_blk s) as [bw|] eqn:W; cbn [Prog.mbind fst snd]; unfold ZIface.sret.
    all: first
      [ solve [
          match goal with |- context [uw_core ?S ?a ?b ?d] => pose proof (iko_uw_core S a b d) as U end;
          unfold iko in U; injection U as U1 U2 U3 U4;
          eexists _, _, _; split; [reflexivity|]; rewrite U1, U3, U4;
          split; [reflexivity|]; split; [reflexivity|]; split; [exact Hg|]; left; split; [reflexivity| rewrite U2; exact W] ]
      | destruct (ggr t sc cf 0) as [[b g]|] eqn:G; cbn [option_map fst];
        [ solve [
            match goal with |- context [uw_core ?S ?a ?b ?d] => pose proof (iko_uw_core S a b d) as U end;
            unfold iko in U; injection U as U1 U2 U3 U4;
            eexists _, _, _; split; [reflexivity|]; rewrite U1, U3, U4;
            split; [reflexivity|]; split; [reflexivity|]; split; [exact Hg|];
            right; split; [reflexivity| split; [reflexivity| rewrite U2; reflexivity]] ]
        | solve [
            eexists _, _, _; split; [reflexivity|];
            split; [reflexivity|]; split; [reflexivity|];
            split; [apply gko_gmodeW, gmodeW_MEM, gko_gmodeW; exact Hg|];
            right; split; [reflexivity| split; [reflexivity| rewrite <- W; reflexivity]] ] ] ].
  Qed.
End A20.

 
Definition RSAMEh (st : inflate_state) (a : (inflate_state * ZRet) * gz_header) : Prop := RSAME st (fst a).
Definition RGROWh (st : inflate_state) (t : Z) (a : (inflate_state * ZRet) * gz_header) (es : list zev) : Prop :=
  RGROW st t (fst a) es.

Theorem inflate_hm_runN : forall st zc flush hd, gmodeW st ->
  run_lemmaN 1 req_fa G0 (fun hk => inflate_hm ivar_16 hk st zc flush hd) (RSAMEh st) (RGROWh st).
Proof.
  intros st zc flush hd GW t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []).
  pose proof (proj2 (gko_gmodeW st) GW) as Gk.
  assert (Hc : inflateStateCheck st = false) by exact (OIdef.OI_D_inf (zc_strm zc) st GW).
  unfold inflate_hm. rewrite Hc. cbv beta iota zeta.
  set (s1 := if is_mode st =? TYPE then iset_mode st TYPEDO else st).
  assert (E1 : iko s1 = iko st) by (subst s1; destruct (is_mode st =? TYPE); [apply iko_mode; [reflexivity| exact Gk]| reflexivity]).
  assert (G1 : gko s1) by exact (gko_iko st s1 E1 Gk).
  clearbody s1.
  match goal with |- context [inf_loop_h ?iv ?fl ?x] =>
    pose proof (inf_loop_h_keepsO iv fl x G1) as [KO KG];
    destruct (inf_loop_h iv fl x) as [stop [w1 hd1]] end.
  cbn [fst snd] in KO, KG.
  assert (K1 : iko (w_s w1) = iko st) by (rewrite KO; exact E1).
  unfold iko in K1. injection K1 as A1 A2 A3 A4.
  destruct stop as [|rc]; swap 1 2.
  -  
    unfold ZIface.sret. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]|].
    unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite A1, A2; reflexivity| intros _; apply gko_gmodeW; exact KG].
  -  
    destruct (inf_leave_h_run20 t sc cf flush w1 KG) as (s' & zr & g' & E & Sf & Hh & Gs & CASES).
    unfold ZIface.sbind. rewrite E. cbn [Prog.mbind fst snd]. unfold ZIface.sret.
    destruct CASES as [(-> & Wb)|(Wn & -> & Wb)].
    + eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]|].
      unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite Sf, Wb, A1, A2; reflexivity| intros _; apply gko_gmodeW; exact Gs].
    + unfold ggr, gev in *. destruct (gden t sc cf 0) eqn:F0; cbn [option_map fst] in Wb; cbv beta iota.
      *  
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 1%nat; split; [reflexivity| lia]| repeat constructor| cbn; lia| intros ps bs _; reflexivity]|].
        unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite Sf, Wb, A1, <- A2, Wn; reflexivity| intros _; apply gko_gmodeW; exact Gs].
      *  
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        right. cbn [zg_log zg_tick rev app length za_ids]. unfold gtk. cbn [ticks].
        split; [split; [reflexivity| split; [apply req_fa_window; exact (proj1 (proj2 (proj1 (gko_gmodeW _) KG)))| exact I]]|].
        split; [cbn; lia|]. split; [reflexivity|].
        unfold RGROWh, RGROW. cbn [fst za_ids app].
        split; [unfold inf_blks; rewrite Sf, Wb, A1, <- A2, Wn; cbn [oblk]; apply perm_swap| intros _; apply gko_gmodeW; exact Gs].
Qed.

 
Lemma tget_Xh : forall X nb k (d0 d : DS), MPX nb k d0 d ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget PState bptr zt zobj) (stGv X (fun t d' => t = d_t d /\ MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. eapply resG_stGv; [apply pure_G; reflexivity|]. cbn [fst snd]. split; [reflexivity| split; [exact M| reflexivity]]. Qed.
Lemma tput_Xh : forall X nb k (d0 d : DS) t, MPX nb k d0 d ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stG X (fun d' => MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. eapply resG_stG; [apply modify_G; destruct d; reflexivity|].
  split; [| destruct d; reflexivity].
  split; [| split].
  - destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; assumption.
  - eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
  - destruct F; destruct d; constructor; cbn in *; try assumption.
Qed.
Lemma hd_put_sync_Xh : forall X nb k (d0 d : DS) id h, MPX nb k d0 d ->
  dspecP (atG X d) (hd_put_sync (St:=PState) (ptr:=bptr) id h) (stG X (fun d' => MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d id h M. unfold hd_put_sync, hd_put. destruct (id =? 0).
  - eapply resG_stG; [apply ret_G|]. split; [exact M| reflexivity].
  - eapply (bind_stG _ _ X _ (fun d' => MPX nb k d0 d' /\ d_h d' = d_h d)).
    { eapply bind_stGv; [apply (tget_Xh X nb k d0 d M)|]. intros t d1 (_ & M1 & E1). eapply stG_weaken; [apply (tput_Xh X nb k d0 d1 _ M1)|].
      intros d2 (M2 & E2). split; [exact M2| rewrite E2; exact E1]. }
    intros [] d3 (M3 & E3).
    eapply bind_stGv; [apply (tget_Xh X nb k d0 d3 M3)|]. intros t d4 (_ & M4 & E4). eapply stG_weaken; [apply (tput_Xh X nb k d0 d4 _ M4)|].
    intros d5 (M5 & E5). split; [exact M5| rewrite E5, E4; exact E3].
Qed.

Theorem arm20_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 20%N.
Proof.
  assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all].
  unfold op_inf_push, note_counters, note_msg, report_ihdr.
  apply (armG_specP X (16 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
  apply (armG_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
  hsteps.
  cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
  intros d M E.
  lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _) _ =>
    eapply (zliftD_newK _ _ X _ 1 d0 d req_fa G0 (RSAMEh st) (RGROWh st));
      [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflate_hm_runN; exact HOI| |] end.
  - intros [[st' zr] hd'] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
    apply (proj2 (MPX_nil _ _ _)) in M2.
    eapply bind_stG; [apply (hd_put_sync_Xh X [] _ d0 d2 _ _ M2)|]. intros [] d3 (M3 & E3). apply MPX_nil in M3.
    lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armGH X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 H m Q) by exact (G dd M3 (eq_trans E3 (eq_trans Eh E))) end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
    asteps_k.
  - intros [[st' zr] hd'] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
    eapply bind_stG; [apply hd_put_sync_Xh; exact M2|]. intros [] d3 (M3 & E3).
    eapply bind_stG.
    { lazymatch type of Hp with _ = Some ?o =>
        eapply (hstore_growX X (za_ids es) _ d0 d3 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
          [exact M3| lia| exact Hs| rewrite E3, Eh, E; exact Hp| rewrite E3, Eh, E; exact Hk| rewrite E3, Eh, E; exact Hn
          | cbn [obj_blks]; exact HPB| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64| cbn [obj_blks]; unfold inf_blks; cbn [length];
              match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end] end. }
    intros [] d4 M4.
    lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armG X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 m Q) by exact (G dd M4) end.
    asteps_k.
Qed.

Lemma tget_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS), MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget PState bptr zt zobj) (stQv X (fun t d' => t = d_t d /\ MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd]. split; [reflexivity| split; [exact M| reflexivity]]. Qed.
Lemma tput_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS) t, MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stQ X (fun d' => MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. eapply resQ_stQ; [apply modify_Q; destruct d; reflexivity|].
  split; [| destruct d; reflexivity].
  split; [| split].
  - destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; assumption.
  - eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
  - destruct F; destruct d; constructor; cbn in *; try assumption.
Qed.
Lemma hd_put_sync_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS) id h, MPXL nb k d0 d ->
  dspecL (atQ X d) (hd_put_sync (St:=PState) (ptr:=bptr) id h) (stQ X (fun d' => MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d id h M. unfold hd_put_sync, hd_put. destruct (id =? 0).
  - eapply resQ_stQ; [apply ret_Q|]. split; [exact M| reflexivity].
  - eapply (bind_stQ _ _ X _ (fun d' => MPXL nb k d0 d' /\ d_h d' = d_h d)).
    { eapply bind_stQv; [apply (tget_XLh X nb k d0 d M)|]. intros t d1 (_ & M1 & E1). eapply stQ_weaken; [apply (tput_XLh X nb k d0 d1 _ M1)|].
      intros d2 (M2 & E2). split; [exact M2| rewrite E2; exact E1]. }
    intros [] d3 (M3 & E3).
    eapply bind_stQv; [apply (tget_XLh X nb k d0 d3 M3)|]. intros t d4 (_ & M4 & E4). eapply stQ_weaken; [apply (tput_XLh X nb k d0 d4 _ M4)|].
    intros d5 (M5 & E5). split; [exact M5| rewrite E5, E4; exact E3].
Qed.

Theorem arm20_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 20%N.
Proof.
  assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all].
  unfold op_inf_push, note_counters, note_msg, report_ihdr.
  apply (armQ_specL X (16 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
  apply (armQ_want_inf_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
  lhsteps.
  cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
  intros d M E.
  lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _) _ =>
    eapply (zliftD_newKL _ _ X _ 1 d0 d req_fa G0 (RSAMEh st) (RGROWh st));
      [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflate_hm_runN; exact HOI| |] end.
  - intros [[st' zr] hd'] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
    apply (proj2 (MPXL_nil _ _ _)) in M2.
    eapply bind_stQ; [apply (hd_put_sync_XLh X [] _ d0 d2 _ _ M2)|]. intros [] d3 (M3 & E3). apply MPXL_nil in M3.
    lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQH X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 H m Q) by exact (G dd M3 (eq_trans E3 (eq_trans Eh E))) end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
    lsteps_k.
  - intros [[st' zr] hd'] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
    eapply bind_stQ; [apply hd_put_sync_XLh; exact M2|]. intros [] d3 (M3 & E3).
    eapply bind_stQ.
    { lazymatch type of Hp with _ = Some ?o =>
        eapply (hstore_growXL X (za_ids es) _ d0 d3 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
          [exact M3| lia| exact Hs| rewrite E3, Eh, E; exact Hp| rewrite E3, Eh, E; exact Hk| rewrite E3, Eh, E; exact Hn
          | cbn [obj_blks]; exact HPB| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64| cbn [obj_blks]; unfold inf_blks; cbn [length];
              match goal with |- (S (length (oblk ?w)) <= 5)%nat => pose proof (oblk_len w); lia end] end. }
    intros [] d4 M4.
    lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQ X (0 + 2 + GZCLOSE_TICKS_S + 1) d0 m Q) by exact (G dd M4) end.
    lsteps_k.
Qed.

 
 
 
Theorem armLS_20 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 20%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm20_L GZ)]. Qed.

Theorem armPS_20 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 20%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm20_P GZ)]. Qed.
