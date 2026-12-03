(* OP_INF_PUSH (arm 20), P / L / R.  A file of its own, after ZArmsInf5 (arms 23 / 24), so that the extra imports
   it needs (ZInfKeep / ZInfKeepH / ZArmsInf2, whose names shadow OIdef's) cannot touch arms 23 / 24.
   inflate_hm's run lemma (inflate_hm_runN): the loop keeps [iko] (ZInfKeepH.inf_loop_h_keepsO); the leave path
   (inf_leave_h_run20) asks at most the window, and only when there is none yet, so the handle either keeps its blocks
   (RSAMEh) or grows by the window (RGROWh).  P / L follow ZArmsInf3's arm 16 (want_inf_lock, zliftD_newK, then
   hd_put_sync and hstore, or hstore_growX with the window pending); R restates the R section with an inflate_hm atom
   (inflate_hm_reqsD: the window request is u32-sized whatever the state). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf5.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader InflateHead InflateLeave HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeepH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf2.
#[local] Abbreviation DS := (dstate bptr zt zobj).

(** ** OP_INF_PUSH (20): inflate_hm under the hooks.  The loop keeps [iko] (ZInfKeepH); the leave path allocates at most
    the window, and only when there is none yet *)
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
    (* no window update *)
    all: try solve [
      rewrite (ZLogFacts.sbind_run _ _ (ggh t sc cf 0 []) _ (ggh t sc cf 0 [])) by reflexivity; cbv beta iota; unfold ZIface.sret;
      eexists _, _, _; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact Hg|];
      left; split; reflexivity ].
    (* updatewindow *)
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

(** one inflate() call with the header record: the balanced answers keep the block list; the growing one names the window *)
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
  - (* returned from inside the loop: nothing asked *)
    unfold ZIface.sret. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]|].
    unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite A1, A2; reflexivity| intros _; apply gko_gmodeW; exact KG].
  - (* the leave path *)
    destruct (inf_leave_h_run20 t sc cf flush w1 KG) as (s' & zr & g' & E & Sf & Hh & Gs & CASES).
    unfold ZIface.sbind. rewrite E. cbn [Prog.mbind fst snd]. unfold ZIface.sret.
    destruct CASES as [(-> & Wb)|(Wn & -> & Wb)].
    + eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]|].
      unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite Sf, Wb, A1, A2; reflexivity| intros _; apply gko_gmodeW; exact Gs].
    + unfold ggr, gev in *. destruct (gden t sc cf 0) eqn:F0; cbn [option_map fst] in Wb; cbv beta iota.
      * (* the window refused *)
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 1%nat; split; [reflexivity| lia]| repeat constructor| cbn; lia| intros ps bs _; reflexivity]|].
        unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite Sf, Wb, A1, <- A2, Wn; reflexivity| intros _; apply gko_gmodeW; exact Gs].
      * (* the window granted: one pending grant *)
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        right. cbn [zg_log zg_tick rev app length za_ids]. unfold gtk. cbn [ticks].
        split; [split; [reflexivity| split; [apply req_fa_window; exact (proj1 (proj2 (proj1 (gko_gmodeW _) KG)))| exact I]]|].
        split; [cbn; lia|]. split; [reflexivity|].
        unfold RGROWh, RGROW. cbn [fst za_ids app].
        split; [unfold inf_blks; rewrite Sf, Wb, A1, <- A2, Wn; cbn [oblk]; apply perm_swap| intros _; apply gko_gmodeW; exact Gs].
Qed.

(** the header store-back under a pending block: tget / tput keep [MPX] and the handle table *)
Lemma tget_Xh : forall X nb k (d0 d : DS), MPX nb k d0 d ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PState bptr zt zobj) (stGv X (fun t d' => t = d_t d /\ MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. eapply resG_stGv; [apply pure_G; reflexivity|]. cbn [fst snd]. split; [reflexivity| split; [exact M| reflexivity]]. Qed.
Lemma tput_Xh : forall X nb k (d0 d : DS) t, MPX nb k d0 d ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stG X (fun d' => MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. eapply resG_stG; [apply modify_G; destruct d; reflexivity|].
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

Theorem arm20_P : armPZ 20%N.
Proof.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all].
  unfold op_inf_push, note_counters, note_msg, report_ihdr.
  apply (armG_specP X 16 d0 _ D L P); [cbv; discriminate|].
  apply armG_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
  hsteps.
  cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
  intros d M E.
  lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _) _ =>
    eapply (zliftD_newK _ _ X _ 1 d0 d req_fa G0 (RSAMEh st) (RGROWh st));
      [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflate_hm_runN; exact HOI| |] end.
  - intros [[st' zr] hd'] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
    apply (proj2 (MPX_nil _ _ _)) in M2.
    eapply bind_stG; [apply (hd_put_sync_Xh X [] _ d0 d2 _ _ M2)|]. intros [] d3 (M3 & E3). apply MPX_nil in M3.
    lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armGH X (0 + 2 + 1) d0 H m Q) by exact (G dd M3 (eq_trans E3 (eq_trans Eh E))) end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
    asteps.
  - intros [[st' zr] hd'] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
    eapply bind_stG; [apply hd_put_sync_Xh; exact M2|]. intros [] d3 (M3 & E3).
    eapply bind_stG.
    { lazymatch type of Hp with _ = Some ?o =>
        eapply (hstore_growX X (za_ids es) _ d0 d3 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
          [exact M3| lia| exact Hs| rewrite E3, Eh, E; exact Hp| rewrite E3, Eh, E; exact Hk| rewrite E3, Eh, E; exact Hn
          | cbn [obj_blks]; exact HPB| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64] end. }
    intros [] d4 M4.
    lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armG X (0 + 2 + 1) d0 m Q) by exact (G dd M4) end.
    asteps.
Qed.

Lemma tget_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS), MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PState bptr zt zobj) (stQv X (fun t d' => t = d_t d /\ MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd]. split; [reflexivity| split; [exact M| reflexivity]]. Qed.
Lemma tput_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS) t, MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stQ X (fun d' => MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. eapply resQ_stQ; [apply modify_Q; destruct d; reflexivity|].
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

Theorem arm20_L : armLZ 20%N.
Proof.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all].
  unfold op_inf_push, note_counters, note_msg, report_ihdr.
  apply (armQ_specL X 16 d0 _ D L P HX); [cbv; discriminate|].
  apply armQ_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
  lhsteps.
  cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
  intros d M E.
  lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _) _ =>
    eapply (zliftD_newKL _ _ X _ 1 d0 d req_fa G0 (RSAMEh st) (RGROWh st));
      [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflate_hm_runN; exact HOI| |] end.
  - intros [[st' zr] hd'] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
    apply (proj2 (MPXL_nil _ _ _)) in M2.
    eapply bind_stQ; [apply (hd_put_sync_XLh X [] _ d0 d2 _ _ M2)|]. intros [] d3 (M3 & E3). apply MPXL_nil in M3.
    lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQH X (0 + 2 + 1) d0 H m Q) by exact (G dd M3 (eq_trans E3 (eq_trans Eh E))) end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
    lsteps.
  - intros [[st' zr] hd'] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
    eapply bind_stQ; [apply hd_put_sync_XLh; exact M2|]. intros [] d3 (M3 & E3).
    eapply bind_stQ.
    { lazymatch type of Hp with _ = Some ?o =>
        eapply (hstore_growXL X (za_ids es) _ d0 d3 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
          [exact M3| lia| exact Hs| rewrite E3, Eh, E; exact Hp| rewrite E3, Eh, E; exact Hk| rewrite E3, Eh, E; exact Hn
          | cbn [obj_blks]; exact HPB| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64] end. }
    intros [] d4 M4.
    lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQ X (0 + 2 + 1) d0 m Q) by exact (G dd M4) end.
    lsteps.
Qed.

(** the lockstep pass: inflate() asks at most the window, and that request is u32-sized whatever the state *)
Lemma inf_leave_h_log : forall flush w t sc cf, exists a g',
  inf_leave_h (hooksD req_fa G0) flush w (ggh t sc cf 0 []) = Prog.MRet (a, g') /\ Forall req_ok (zg_log g').
Proof.
  intros flush [s c r] t sc cf. unfold inf_leave_h. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota.
  all: match goal with |- context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  all: try solve [
    rewrite (ZLogFacts.sbind_run _ _ (ggh t sc cf 0 []) _ (ggh t sc cf 0 [])) by reflexivity; cbv beta iota; unfold ZIface.sret;
    eexists _, _; split; [reflexivity| constructor] ].
  all: unfold ZIface.sbind at 1; rewrite (updatewindow_ggh req_fa t sc cf 0 []);
       match goal with |- context [match is_window_blk ?S with Some _ => _ | None => _ end] => destruct (is_window_blk S) end;
       cbn [Prog.mbind fst snd]; unfold ZIface.sret.
  all: try solve [eexists _, _; split; [reflexivity| constructor]].
  all: unfold ggr, gev; destruct (gden t sc cf 0); cbv beta iota.
  all: solve [
       eexists _, _; split; [reflexivity|]; cbn [zg_log ggh];
       apply Forall_cons; [cbn [req_ok]; first [exact I| apply req_fa_window_D]| apply Forall_nil] ].
Qed.

Theorem inflate_hm_reqsD : forall st zc flush hd t sc cf a g',
  inflate_hm ivar_16 (hooksD req_fa G0) st zc flush hd (mkG t sc cf []) = Prog.MRet (a, g') -> Forall req_ok (zg_log g').
Proof.
  intros st zc flush hd t sc cf a g'. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold inflate_hm.
  destruct (inflateStateCheck st); cbv beta iota zeta.
  { unfold ZIface.sret. intros E. injection E as _ <-. constructor. }
  match goal with |- context [inf_loop_h ?iv ?fl ?x] => destruct (inf_loop_h iv fl x) as [stop [w1 hd1]] end.
  destruct stop as [|rc].
  - destruct (inf_leave_h_log flush w1 t sc cf) as (a2 & g2 & E2 & F2).
    unfold ZIface.sbind. rewrite E2. cbn [Prog.mbind fst snd]. unfold ZIface.sret. intros E. injection E as _ <-. exact F2.
  - unfold ZIface.sret. intros E. injection E as _ <-. constructor.
Qed.

(* ===================================================================== *)
(** ** R (generic in the two instances; ZArmsInf5's and ZArmsR's sections are local, so restated here) *)
(* ===================================================================== *)
Section RZ6.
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
Variables (malloc1 : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S1 (option P1)) (malloc2 : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S2 (option P2)).
Variables (free1 : P1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S1 unit) (free2 : P2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S2 unit).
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

Lemma killZ_Rr6 k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF). Qed.
Lemma zliftZ_Rk6 {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.

Ltac atomZ6 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) _ => eapply dsl_hdrop_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) _ => eapply dsl_hclear_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => eapply keepD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_get _) (hd_get _) _ => unfold hd_get; grchain_with atomZ6
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_put_sync _ _) (hd_put_sync _ _) _ => unfold hd_put_sync, hd_put; grchain_with atomZ6
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hstore _ _ _ _) (hstore _ _ _ _) _ => unfold hstore; gropen
  | |- _ => gratom_prim
  end.
Ltac fsetupZ6 k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killZ_Rr6 k ltac:(lia)) as HK.
Lemma want_inf_RkO6 : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1) /\ WOK_inf a1).
Proof. intros. eapply want_inf_RkO; eassumption. Qed.
Ltac atompRW6 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let k := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ => eapply (want_inf_RkO6 _ _ k); [lia| eassumption| exact HO] end
  end.
(** inflate's lazy window: the stream's OI_D (want_inf's answer) bounds it (inflate_hm_runN: 1 grant) *)
Ltac atomZp6 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZp6
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _ _ =>
      let k := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, _, st)) |- _ =>
        eapply (zliftZ_Rk6 1 _ _ _ (runN_reqsN _ _ _ _ _ _ (inflate_hm_runN st zc fl hd HOI)) _ _ k); [lia| eassumption] end
  end.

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

(** arm 20 (inf_push), by the value-fact route (                       ) *)
Theorem arm20_RkO : ARMkO 20%N 2.
Proof.
  intros E0 w0 kk Hkk HR0 HO0. pose proof RSimD.Lz_req as HLz. cbn [z_stepD_all].
  unfold op_inf_push, note_counters, note_msg, report_ihdr.
  (*                 the walk split by depth (was one 5.3 s sentence: gpchainR atompRW6 leafOI atomZp6 fsetupZ6 atomZ6) *)
  gpchainRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafRf constr:(6%nat) atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
  all: gpleafR atompRW6 leafOI atomZp6 fsetupZ6 atomZ6.
Qed.
End RZ6.
(** J3 (e) (d): arm 20 at the instance (the arm interface field carries the OKH premise) *)
Theorem arm20_R : armRZ 20%N.
Proof. unfold armRZ, z_stepD_allP. instZkO @arm20_RkO 2. Qed.
