(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

 
#[local] Ltac cszS_in H := cbn [cells_size csize fkhdr_cells fksh_hd_cells fksh_tl_cells fksh_hd_bytes fksh_tl_bytes
                                map repeat app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.

 
Definition win_vs1 (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ (LOW <= fst iv /\ snd iv <= ac_s1 F)) W.
Definition win_vss1 (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ (LOW <= fst iv /\ snd iv <= ac_s1 F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_s1 F))) W.

Lemma win_vs1_vss1 : forall F LOW W, win_vs1 F LOW W -> win_vss1 F LOW W.
Proof. intros F LOW W HW. eapply Forall_impl; [| exact HW]. intros [l h] [X|X]; [left| right; left]; exact X. Qed.

Lemma outside_vss1 : forall F LOW W x, win_vss1 F LOW W ->
  ~ (V_A F <= x < V_A F + A_V_SIZE) -> ~ (LOW <= x < ac_s1 F) -> ~ (shadow_of LOW <= x < shadow_of (ac_s1 F)) ->
  outside W x.
Proof.
  intros F LOW W x HW H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section KitS.
Context {rc : runConstT}.

 
Lemma eqon_munchA : forall W m m' a, munch W m m' -> wmono psegs m m' -> 0 <= a < 2^64 -> outside W a -> eqon m m' a.
Proof.
  intros W m m' a MU WM Ha O. split; [| intros X; apply WM; exact X].
  apply MU. rewrite Mem.wa_unsigned by lia. exact O.
Qed.

 
Lemma aframeA_eqonA : forall F T X hv sn st h2 fsv m m',
  cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m ->
  (forall a, ac_s1 F <= a < ac_s1 F + 704 -> eqon m m' a) -> aframeA F T X hv sn st h2 fsv m'.
Proof.
  intros F T X hv sn st h2 fsv m m' SZ AF K. unfold aframeA in *.
  eapply rw_cells_eqon; [exact AF|]. intros a Ha. rewrite (aframe_cells_size _ _ _ _ _ _ _ _ SZ) in Ha.
  change (Z.of_nat 704) with 704 in Ha. apply K. exact Ha.
Qed.



Lemma sprestA_eqonA : forall F SPE sv fsv m m',
  sprestA F SPE sv fsv m ->
  (forall a, ac_sp F <= a < SPE -> eqon m m' a) ->
  (forall a, ac_fr F <= a < ac_fr F + 32 \/ ac_fr F + 1128 <= a < ac_fr F + 2048 -> eqon m m' a) ->
  (forall a, shadow_of (ac_fr F) <= a < shadow_of (ac_fr F) + 4
             \/ shadow_of (ac_fr F) + 141 <= a < shadow_of (ac_fr F) + 196 -> eqon m m' a) ->
  (forall a, shadow_of (ac_sp F) <= a < shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) -> eqon m m' a) ->
  sprestA F SPE sv fsv m'.
Proof.
  intros F SPE sv fsv m m' ((top & pad & TS & EQ & TP) & FK & Z1 & ST & SW) KR KF KS KZ.
  destruct FK as (K1 & (j2 & K2) & (j3 & K3) & (ln & K4) & (j5 & K5) & K6 & K7 & K8).
  unfold sprestA, fkprivA. unfold A_TR_LINE, A_FKSH_TL in *.
  split.
  { exists top, pad. split; [exact TS|]. split; [exact EQ|].
    eapply rw_cells_eqon; [exact TP|]. intros a Ha. rewrite TS in Ha. apply KR. lia. }
  split.
  { split; [eapply rw_cells_eqon; [exact K1|]; intros a Ha; cszS_in Ha; apply KF; lia|].
    split; [exists j2; eapply rw_cells_eqon; [exact K2|]; intros a Ha; cszS_in Ha; apply KF; lia|].
    split; [exists j3; eapply rw_cells_eqon; [exact K3|]; intros a Ha; cszS_in Ha; apply KF; lia|].
    split; [exists ln; eapply rw_cells_eqon; [exact K4|]; intros a Ha; cszS_in Ha; apply KF; lia|].
    split; [exists j5; eapply rw_cells_eqon; [exact K5|]; intros a Ha; cszS_in Ha; apply KF; lia|].
    split; [eapply rw_cells_eqon; [exact K6|]; intros a Ha; cszS_in Ha; apply KF; lia|].
    split; [eapply rw_cells_eqon; [exact K7|]; intros a Ha; cszS_in Ha; apply KS; lia
          | eapply rw_cells_eqon; [exact K8|]; intros a Ha; cszS_in Ha; apply KS; lia]. }
  split; [eapply shz0_eqon; [exact Z1| exact KZ]|].
  split; [eapply stk_eqon; [exact ST| exact KR]|].
  eapply shw_eqon; [exact SW| exact KZ].
Qed.

Lemma sprivA_eqonA : forall F SPE T X hv sn st h2 sv m m',
  sprivA F SPE T X hv sn st h2 sv m -> ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_sp F <= SPE ->
  (forall a, ac_s1 F <= a < SPE -> eqon m m' a) ->
  (forall a, ac_fr F <= a < ac_fr F + 32 \/ ac_fr F + 1128 <= a < ac_fr F + 2048 -> eqon m m' a) ->
  (forall a, shadow_of (ac_fr F) <= a < shadow_of (ac_fr F) + 4
             \/ shadow_of (ac_fr F) + 141 <= a < shadow_of (ac_fr F) + 196 -> eqon m m' a) ->
  (forall a, shadow_of (ac_sp F) <= a < shadow_of (ac_sp F) + Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F)) -> eqon m m' a) ->
  sprivA F SPE T X hv sn st h2 sv m'.
Proof.
  intros F SPE T X hv sn st h2 sv m m' (fsv & SZ & AF & RS) ESP LE KR KF KS KZ. unfold A_TRF_SIZE in ESP.
  exists fsv. split; [exact SZ|]. split.
  - eapply aframeA_eqonA; [exact SZ| exact AF|]. intros a Ha. apply KR. lia.
  - eapply sprestA_eqonA; [exact RS| | exact KF| exact KS| exact KZ]. intros a Ha. apply KR. lia.
Qed.

 
Lemma sprivA_munchVSS : forall F SPE T X hv sn st h2 sv m m' W LOW,
  sprivA F SPE T X hv sn st h2 sv m -> munch W m m' -> wmono psegs m m' -> win_vss1 F LOW W ->
  amem_rng (ac_fr F) 2048 -> 0 <= ac_fr F -> ac_fr F + 2048 <= LOW -> HIGHMEM_LO <= LOW -> LOW <= ac_s1 F ->
  ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_sp F <= SPE -> SPE <= 2^47 ->
  sprivA F SPE T X hv sn st h2 sv m'.
Proof.
  intros F SPE T X hv sn st h2 sv m m' W LOW SP MU WM HW RF F0 F1 HL LS ESP LE S47.
  pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. unfold amem_rng in RF.
  eapply sprivA_eqonA; [exact SP| exact ESP| exact LE| | | |].
  - intros a Ha. apply (eqon_munchA W); [exact MU| exact WM| lia|].
    eapply outside_vss1; [exact HW| | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. apply (eqon_munchA W); [exact MU| exact WM| lia|].
    eapply outside_vss1; [exact HW| | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. rewrite shadow_of_div in Ha.
    apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    eapply outside_vss1; [exact HW| | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
    rewrite shadow_of_div in Ha.
    apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    eapply outside_vss1; [exact HW| | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
Qed.

Lemma sprivA_munchVS : forall F SPE T X hv sn st h2 sv m m' W LOW,
  sprivA F SPE T X hv sn st h2 sv m -> munch W m m' -> wmono psegs m m' -> win_vs1 F LOW W ->
  amem_rng (ac_fr F) 2048 -> 0 <= ac_fr F -> ac_fr F + 2048 <= LOW -> HIGHMEM_LO <= LOW -> LOW <= ac_s1 F ->
  ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_sp F <= SPE -> SPE <= 2^47 ->
  sprivA F SPE T X hv sn st h2 sv m'.
Proof.
  intros F SPE T X hv sn st h2 sv m m' W LOW SP MU WM HW RF F0 F1 HL LS ESP LE S47.
  exact (sprivA_munchVSS F SPE T X hv sn st h2 sv m m' W LOW SP MU WM (win_vs1_vss1 F LOW W HW) RF F0 F1 HL LS ESP LE S47).
Qed.

 
 
Lemma sprestA_presFA : forall AI F SPE sv fsv m m',
  sprestA F SPE sv fsv m -> presFA AI F (winArmA F) m m' ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
        (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F) ->
  ac_fr F mod 32 = 0 -> 0 <= ac_fr F -> ac_fr F + 2048 <= ac_sp F -> ac_sp F mod 32 = 0 ->
  ac_sp F <= SPE -> SPE <= 2^47 ->
  sprestA F SPE sv fsv m'.
Proof.
  intros AI F SPE sv fsv m m' RS PR IN5 FR32 F0 F1 SP32 LE S47.
   
  assert (KR : forall a, ac_sp F <= a < SPE -> eqon m m' a).
  { intros a Ha. apply PR; [lia|]. left. split; [lia|]. unfold winArmA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC. lia. }
  assert (KF : forall a, ac_fr F <= a < ac_fr F + 32 \/ ac_fr F + 1128 <= a < ac_fr F + 2048 -> eqon m m' a).
  { intros a Ha. apply PR; [lia|]. right. right. left.
    eexists. split; [exact IN5|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size].
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048.
    unfold winArmA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC. lia. }
  assert (KS : forall a, SHB <= a ->
                 (ac_sp F <= 8 * (a - SHB) < 2^47
                  \/ (ac_fr F <= 8 * (a - SHB) < ac_fr F + 2048 /\ ~ (ac_fr F + 32 <= 8 * (a - SHB) < ac_fr F + 1128)))
                 -> eqon m m' a).
  { intros a HS Ha. rewrite <- (shadow_of_granule a HS). apply PR.
    { rewrite shadow_of_granule by exact HS. unfold SHB in *. lia. }
    right. right. right. right. exists (8 * (a - SHB)). split; [| split; [| reflexivity]].
    - destruct Ha as [H|[H NV]]; [left; lia| right].
      eexists. split; [exact IN5|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size].
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
    - unfold winArmA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC. lia. }
  eapply sprestA_eqonA; [exact RS| exact KR| exact KF| |].
  - intros a Ha. rewrite shadow_of_div in Ha. apply KS; unfold SHB in *; [Z.div_mod_to_equations; lia|].
    right. Z.div_mod_to_equations. lia.
  - intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
    rewrite shadow_of_div in Ha. apply KS; unfold SHB in *; [Z.div_mod_to_equations; lia|].
    left. Z.div_mod_to_equations. lia.
Qed.



Lemma sprivA_presFA : forall AI F SPE T X hv sn st h2 sv m,
  sprivA F SPE T X hv sn st h2 sv m ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
        (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F) ->
  ac_fr F mod 32 = 0 -> 0 <= ac_fr F -> ac_fr F + 2048 <= ac_sp F -> ac_sp F mod 32 = 0 ->
  ac_sp F <= SPE -> SPE <= 2^47 ->
  exists fsv : list cell,
    cells_size fsv = 104%nat /\ aframeA F T X hv sn st h2 fsv m
    /\ (forall X' hv' h2' m', aframeA F T X' hv' sn st h2' fsv m' -> presFA AI F (winArmA F) m m' ->
          sprivA F SPE T X' hv' sn st h2' sv m').
Proof.
  intros AI F SPE T X hv sn st h2 sv m (fsv & SZ & AF & RS) IN5 FR32 F0 F1 SP32 LE S47.
  exists fsv. split; [exact SZ|]. split; [exact AF|].
  intros X' hv' h2' m' AF' PR. exists fsv. split; [exact SZ|]. split; [exact AF'|].
  exact (sprestA_presFA AI F SPE sv fsv m m' RS PR IN5 FR32 F0 F1 SP32 LE S47).
Qed.

 


 


Lemma afk_keepVA : forall AI (F : actxA) (ma mb : mem),
  actx_okA F -> presFA AI F (winVA F) ma mb -> afkA F ma -> afkA F mb.
Proof.
  intros AI F ma mb AOK PR ((bs & LOC) & SH).
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as FKF.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
  pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
  assert (SHF0 : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
  unfold A_V_OFF, A_V_SIZE in VSZ.
  split.
  - exists bs. eapply rw_cells_eqon; [exact LOC|]. intros a Ha. cbn [cells_size csize] in Ha.
    unfold A_FK_LOC, A_FK_LOCSZ in Ha. rewrite Nat.add_0_r in Ha. change (Z.of_nat 448) with 448 in Ha.
    apply PR; [lia|]. right. right. left. eexists. split; [exact INF|].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size].
    split; [lia|]. unfold winVA, V_A, A_V_OFF. lia.
  - eapply rw_cells_eqon; [exact SH|]. intros a Ha. rewrite fkloc_shcells_size in Ha. change (Z.of_nat 56) with 56 in Ha.
    apply PR.
    + rewrite SHF0 in Ha. unfold SHB in *. clear - Ha FKF AH VSZ. Z.div_mod_to_equations. lia.
    + right. right. right. right.
      exists (ac_fr F + 8 * (a - shadow_of (ac_fr F))).
      assert (EQS : shadow_of (ac_fr F + 8 * (a - shadow_of (ac_fr F))) = a).
      { rewrite (shadow_of_div (ac_fr F + 8 * (a - shadow_of (ac_fr F)))).
        clear - Ha FR32 SHF0. Z.div_mod_to_equations. lia. }
      split; [right; eexists; split; [exact INF|]|].
      * cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        clear - Ha VSZ. lia.
      * split; [unfold winVA, V_A, A_V_OFF; clear - Ha; lia| symmetry; exact EQS].
Qed.



Lemma trrec_keepA : forall L (m m' : mem) sp s0,
  trrec_okA L m sp s0 ->
  (forall a, s0 - 16 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L -> m' (Mem.wa a) = m (Mem.wa a)) ->
  trrec_okA L m' sp s0.
Proof.
  intros L m m' sp s0 (T1 & T2 & CM & CF) K. split; [exact T1|]. split; [exact T2|]. split.
  - intros p k Hp Hk. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uchain_frame; [exact (CM p k Hp Hk)| exact K].
  - intros p k Hp Hk. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uchain_frame; [exact (CF p k Hp Hk)| exact K].
Qed.

 


 
Lemma uchain_frame_mrdA : forall (m m' : mem) top pc prev frame k tr,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uchain m top pc prev frame k tr ->
  (forall a, frame - 16 <= a < top ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd psegs m' (Mem.wa a) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd psegs m (Mem.wa a)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uchain m' top pc prev frame k tr.
Proof.
  intros m m' top pc prev frame k tr H.
  induction H as [prev frame k Hn | prev frame k fp ra H1 H2 H3 H4 B1 B2 Hra
                 | prev frame k fp ra tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH]; intros HM.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uc_stop. exact Hn.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uc_lowpc; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi).
      refine (HM _ _). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi).
      refine (HM _ _). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le8 in Hi. lia.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uc_step; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi).
      refine (HM _ _). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi).
      refine (HM _ _). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.length_le8 in Hi. lia.
    + destruct (Z_lt_le_dec frame fp) as [LT|GE].
      * apply IH. intros a Ha. apply HM. lia.
      * inversion HC; subst;
          [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uc_stop; assumption | exfalso; lia | exfalso; lia].
Qed.

Lemma trrec_keep_mrdA : forall L (m m' : mem) sp s0,
  trrec_okA L m sp s0 ->
  (forall a, s0 - 16 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd psegs m' (Mem.wa a) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd psegs m (Mem.wa a)) ->
  trrec_okA L m' sp s0.
Proof.
  intros L m m' sp s0 (T1 & T2 & CM & CF) K. split; [exact T1|]. split; [exact T2|]. split.
  - intros p k Hp Hk. eapply uchain_frame_mrdA; [exact (CM p k Hp Hk)| exact K].
  - intros p k Hp Hk. eapply uchain_frame_mrdA; [exact (CF p k Hp Hk)| exact K].
Qed.

End KitS.
