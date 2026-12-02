(*                         LOCAL LEMMAS of row U_A03 = ARM 3 (def_new) on the r2 UBSAN pin (api r2         ,             ubsan
           , lps         ), module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A03_lib (tree path D17b/DU/Tr2/Seg/U_A03_lib.v).
   The model side and the frame helpers come from BUILT       modules (   ): D17b/DU/Tr2/Sp/PA_model (dkeep, u8_sim, prstep,
   flagD, dsl_flag_run, flag_sim, flagD_mf, flagD_dinv;              363bff19), PA_lib (implMD_run_bind, u8_pre_ofA),
   PA_hnO (presP_weakenO, rw_cells_presP_keepO), PA_sites (implMD_bind_cps), PA_fr_lib, PA_minv. What is here:
   (1)      band_presO (11-15 P_icopyO.v l.216, the r2 UBSan three-piece band as          's), no built twin;
       presP_munch_arm (11-15 P_defnewO.v l.211 presP_W17V_dn, the arm-3 r2 UBSan window), winVP_arm (as          's);
   (2) the arm-3 model head: dsl_choice 12, 11, 6, 8, 3 and dsl_flag against V's cell record in the walk's terms
       (D17b/DU/Tr2/Seg/U_A03_walk: ua3_v5, ua3_b1..b3, ua3_wb0), the form of 11-15 w2 D17b/DP/Sp/P_defnewO.v l.273 dn_choices_sim.
   No machine step and no image address here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ByteFacts ArmKitP ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_hnO PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DState.   (* d_t is the D-state's again (Printf_model's record dir has a field d_t) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2 dsl_zalloc_spec_r2 note_siteG_r2 PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A03_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** (1) frame helpers (    / own)                                      *)
(* ===================================================================== *)
Section Local.
  Context {rc : runConstT}.

  (** V is inside the arm window (as          's winVP_arm) *)
  Lemma winVP_arm : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.

  (** the five scratch bands ride a presP over V alone (all five lie at / above SPF, outside V;          's text) *)
  Lemma pscratch_keepV : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & (hl & S3) & (loc & S4)) PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
    unfold pscratch, winVP, P_V_OFF, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_keepO; [eassumption| exact PR| cbn; lia| cbn; lia| intros a Ha; unfold winVP, P_V_OFF; cbn in Ha; lia]).
  Qed.

  (** the constant band rides across a [presP] whose window misses it (11-15 P_icopyO.v l.216 band_presO, r2 UBSan three
      pieces as          's: C [SPF+48, +64), A [SPF+96, +144), B [SPF+152, +264)) *)
  Lemma band_presO : forall F (W : Z -> Prop) m m', PCONSTS_any F m -> presP F W m m' -> pactx_ok F ->
    (forall a, ac_sp F + P_BANDC_OFF <= a < ac_sp F + P_S_OFF -> ~ W a) -> PCONSTS_any F m'.
  Proof.
    intros F W m m' (af & rp & PCC & PCA & PCB) PR AOK NW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    exists af, rp. unfold PCONSTS in *. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF in *.
    split; [| split].
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCC| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCA| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCB| exact PR| lia| rewrite const_cellsB_size; cbn; lia|].
      intros a Ha. apply NW. rewrite const_cellsB_size in Ha. cbn in Ha. lia.
  Qed.

  (** an arm write set that lies in [lo, SPF) (callee frames), in the op-spill word [SPF+144, +152) or in V keeps what
      [presP F (winArmP F)] protects (11-15 P_defnewO.v l.211 presP_W17V_dn, the r2 UBSan arm-3 window) *)
  Lemma presP_munch_arm : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + 144 <= fst iv /\ snd iv <= ac_sp F + 152)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF + 648)) W ->
    presP F (winArmP F) m m'.
  Proof.
    intros F st L m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 144 <= x < ac_sp F + 152)
                                             /\ ~ (ac_sp F + 504 <= x < ac_sp F + 504 + 648))) -> outside W x).
    { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. lia. }
    unfold pclient, winArmP, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI,
      P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT. right. split; [exact H1|]. split; intros X; apply H2; lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT. lia.
    - unfold ralloc_static in NU. apply OUT. lia.
  Qed.
End Local.

(** one model byte keeps [dinv], is a 0-graded frame and keeps the cursor inside the frame (PA_model's u8D_prstep,
    prstep_mf, prstep_dinv, mf_pcfe, composed) *)
Lemma u8D_frame : forall (d : DS), dinv d -> d_pc d <= d_fe d ->
  dinv (snd (u8D d)) /\ mf 0 d (snd (u8D d)) /\ d_pc (snd (u8D d)) <= d_fe (snd (u8D d)).
Proof.
  intros d DI LE. pose proof (u8D_prstep d) as PS. pose proof (prstep_mf _ _ PS LE) as M.
  split; [exact (prstep_dinv _ _ PS LE DI)|]. split; [exact M| exact (mf_pcfe _ _ _ M)].
Qed.

(** the model's wrap test (N, ZArmsGen.wb_of) is the walk's (Z, U_A03_walk.wbZ) *)
Lemma wrap_eqb : forall b k, 0 <= b -> 0 <= k -> (Z.to_N b mod 3 =? Z.to_N k)%N = (b mod 3 =? k).
Proof.
  intros b k Hb Hk. rewrite <- (Z2N.inj_mod b 3) by lia.
  destruct (Z.eqb_spec (b mod 3) k) as [E|E].
  - rewrite E. apply N.eqb_refl.
  - apply N.eqb_neq. intros X. apply E. apply Z2N.inj in X; [exact X| pose proof (Z.mod_pos_bound b 3); lia| exact Hk].
Qed.
Lemma wrap_eqb0 : forall b, 0 <= b -> (Z.to_N b mod 3 =? 0)%N = (b mod 3 =? 0).
Proof. intros b Hb. change 0%N with (Z.to_N 0). apply wrap_eqb; lia. Qed.
Lemma wrap_eqb1 : forall b, 0 <= b -> (Z.to_N b mod 3 =? 1)%N = (b mod 3 =? 1).
Proof. intros b Hb. change 1%N with (Z.to_N 1). apply wrap_eqb; lia. Qed.

(* ===================================================================== *)
(** ** (2) the arm-3 model head in the walk's terms                       *)
(* ===================================================================== *)
Section Head.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.

  (** one dsl_choice n (n <> 0) on the model side *)
  Lemma choice_step : forall (n : N) (d : DS) c (P : list byte), vm_rel hp PAY CFG d c -> dinv d -> d_pc d <= d_fe d ->
    P = to_bytes (d_prog d) -> (n =? 0)%N = false ->
    fst (choiceD n d) = (Z.to_N (u8_val c P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n d)) (set_pc c (u8_pc c))
    /\ dinv (snd (choiceD n d)) /\ dkeep d (snd (choiceD n d)) /\ mf 0 d (snd (choiceD n d))
    /\ d_pc (snd (choiceD n d)) <= d_fe (snd (choiceD n d)).
  Proof.
    intros n d c P R DI LE EP Hn. pose proof (u8_sim hp PAY CFG d c R (di_wf _ DI)) as (A & R1 & W1 & K1).
    pose proof (u8D_frame d DI LE) as (D1 & M1 & L1).
    unfold choiceD. destruct (u8D d) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact D1|]. split; [exact K1|]. split; [exact M1| exact L1].
  Qed.

  (** the five choices (dn_choices_sim's form): V's record after the five reads is the walk's [ua3_v5 c], the four values *)
  Lemma ua3_choices_sim : forall (d : DS) c, vm_rel hp PAY CFG d c -> dinv d -> d_pc d <= d_fe d ->
    let P := to_bytes (d_prog d) in
    let d5 := snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))))) in
    vm_rel hp PAY CFG d5 (U_A03_walk.ua3_v5 c) /\ dinv d5 /\ dkeep d d5 /\ mf 0 d d5 /\ d_pc d5 <= d_fe d5
    /\ -2 + Z.of_N (fst (choiceD 12 d)) = U_A03_walk.ua3_b1 c P mod 12 - 2
    /\ Z.of_N (fst (choiceD 11 (snd (choiceD 12 d)))) = U_A03_walk.ua3_b2 c P mod 11
    /\ Z.of_N (fst (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))) = U_A03_walk.ua3_b3 c P mod 6
    /\ ZArmsGen.wb_of (8 + Z.of_N (fst (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))
                      (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d)))))))))) = U_A03_walk.ua3_wb0 c P.
  Proof.
    intros d c REL DI LE P. cbv zeta.
    destruct (choice_step 12%N d c P REL DI LE eq_refl eq_refl) as (F1 & R1 & D1 & K1 & M1 & L1).
    pose proof K1 as (E1 & _).
    destruct (choice_step 11%N _ _ P R1 D1 L1 ltac:(subst P; rewrite E1; reflexivity) eq_refl) as (F2 & R2 & D2 & K2 & M2 & L2).
    pose proof K2 as (E2 & _).
    destruct (choice_step 6%N _ _ P R2 D2 L2 ltac:(subst P; rewrite E2, E1; reflexivity) eq_refl) as (F3 & R3 & D3 & K3 & M3 & L3).
    pose proof K3 as (E3 & _).
    destruct (choice_step 8%N _ _ P R3 D3 L3 ltac:(subst P; rewrite E3, E2, E1; reflexivity) eq_refl) as (F4 & R4 & D4 & K4 & M4 & L4).
    pose proof K4 as (E4 & _).
    destruct (choice_step 3%N _ _ P R4 D4 L4 ltac:(subst P; rewrite E4, E3, E2, E1; reflexivity) eq_refl) as (F5 & R5 & D5 & K5 & M5 & L5).
    assert (K05 : dkeep d (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))))))).
    { eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3
      | eapply dkeep_trans; [exact K4| exact K5]]]]. }
    assert (M05 : mf 0 d (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 6 (snd (choiceD 11 (snd (choiceD 12 d))))))))))).
    { change 0 with (0 + (0 + (0 + (0 + 0)))). eapply mf_trans; [exact M1| eapply mf_trans; [exact M2| eapply mf_trans; [exact M3
      | eapply mf_trans; [exact M4| exact M5| lia| lia]| lia| lia]| lia| lia]| lia| lia]. }
    split; [exact R5|]. split; [exact D5|]. split; [exact K05|]. split; [exact M05|]. split; [exact L5|].
    rewrite F1, F2, F3, F4, F5.
    unfold U_A03_walk.ua3_b1, U_A03_walk.ua3_b2, U_A03_walk.ua3_b3, U_A03_walk.ua3_wb0, U_A03_walk.ua3_bs, U_A03_walk.ua3_wrap,
      U_A03_walk.ua3_b4, U_A03_walk.ua3_b5, U_A03_walk.ua3_v1, U_A03_walk.ua3_v2, U_A03_walk.ua3_v3, U_A03_walk.ua3_v4.
    set (b1 := u8_val c P). set (b2 := u8_val (set_pc c (u8_pc c)) P).
    set (b3 := u8_val (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) P).
    set (v3 := set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
                      (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))))).
    set (b4 := u8_val v3 P). set (b5 := u8_val (set_pc v3 (u8_pc v3)) P).
    pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (set_pc c (u8_pc c)) P) as B2.
    pose proof (u8_val_range (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) P) as B3.
    pose proof (u8_val_range v3 P) as B4. pose proof (u8_val_range (set_pc v3 (u8_pc v3)) P) as B5.
    fold b1 b2 b3 b4 b5 in B1, B2, B3, B4, B5.
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N].
    split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
    unfold ZArmsGen.wb_of, U_A03_walk.wbZ.
    rewrite (wrap_eqb0 b5), (wrap_eqb1 b5) by lia. reflexivity.
  Qed.

  (** the flag after the five choices (PA_model's flagD / flag_sim, flagD_dinv, flagD_mf) *)
  Lemma ua3_flag_sim : forall (d5 : DS) c5 (P : list byte), vm_rel hp PAY CFG d5 c5 -> dinv d5 -> d_pc d5 <= d_fe d5 ->
    P = to_bytes (d_prog d5) ->
    Z.b2z (fst (flagD d5)) = flag_val c5 P /\ vm_rel hp PAY CFG (snd (flagD d5)) (flag_vmc c5 P)
    /\ dinv (snd (flagD d5)) /\ dkeep d5 (snd (flagD d5)) /\ mf 0 d5 (snd (flagD d5)).
  Proof.
    intros d5 c5 P R DI LE ->. pose proof (flag_sim hp PAY CFG d5 c5 R (di_wf _ DI)) as (A & R6 & W6 & K6).
    split; [exact A|]. split; [exact R6|]. split; [apply flagD_dinv; exact DI|]. split; [exact K6| apply flagD_mf; exact LE].
  Qed.
End Head.

(* ===================================================================== *)
(** ** (3) the grant branch's small facts (     no built r2 DU twin; each cites its source) *)
(* ===================================================================== *)
(** (11-15 UBSan D17b/DU/Sp/A_sites.v l.62-80, over du/dsl_zalloc_spec_r2's zgrant, the same body) *)
Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

(** (11-15 D17b/DP/Sp/P_icopyO.v l.103 zgrant_mf0O;          's text) *)
Lemma zgrant_mf0O : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v l.151 + l.158 composed, over du/PendRep_r2's u8D_r2;          's text) *)
Lemma u8D_r2_mf0 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (u8D_r2 d)).
Proof.
  intros d LE. unfold u8D_r2. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply mf_refl; lia|].
  destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** (11-15 D17b/DP/Sp/P_icopyO.v l.121 mf0_hput_shapeO, over u8D_r2;          's text) *)
Lemma mf0_hput_shapeO : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D_r2 dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (u8D_r2_mf0 dA PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(* vnote_d_r2_mf / vnote_d_r2_dinv: now the BUILT PA_model.vnote_d_mf / vnote_d_dinv (du/note_siteG_r2 rev 2: vnote_d_r2 := PA_model.vnote_d) *)
(** (11-15 D17b/DP/Sp/P_defnewO.v l.100 dn_nodup_app3) *)
Lemma dn_nodup_app3 {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

(** (11-15 D17b/DP/Sp/P_defnewO.v l.136-153 dn_lineO and its two facts) the note's line *)
Definition dn_lineO (level wb ml st0 pl rcv : Z) : list Z :=
  s"def_new lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st0
  ++ s" plain=" ++ sdecZ pl ++ s" rc=" ++ sdecZ rcv ++ nl.
Lemma dn_lineO_len : forall a b c e f g, 1 <= zlength (dn_lineO a b c e f g) <= 239.
Proof.
  intros a b c e f g. unfold dn_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length a) as L1. pose proof (sdecZ_length b) as L2. pose proof (sdecZ_length c) as L3.
  pose proof (sdecZ_length e) as L4. pose proof (sdecZ_length f) as L5. pose proof (sdecZ_length g) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ c). generalize dependent (sdecZ e).
  generalize dependent (sdecZ f). generalize dependent (sdecZ g). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dn_lineO_bytes : forall a b c e f g, Forall (fun ch => 0 <= ch < 256) (dn_lineO a b c e f g).
Proof.
  intros a b c e f g. unfold dn_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** (11-15 D17b/DP/Sp/P_defnewO.v l.165-168) the note's two closed premises on the r2 UBSan image (the format at
    target_run's .rodata reference U_A3_FMT), by computation *)
Lemma dn_fmt_static : fmt_static_r2 U_A03_walk.U_A3_FMT ZF_def_new_lvl = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dn_fp_calls : forall a b c e f g, fp_calls (length ZF_def_new_lvl) ZF_def_new_lvl [PA_i a; PA_i b; PA_i c; PA_i e; PA_i f; PA_i g] = [].
Proof. intros a b c e f g. vm_compute. reflexivity. Qed.

Section ArgsR.
  Context {rc : runConstT}.

  (** a %d argument held as a 64-bit word of an int (         's li_arg, the 11-15 li17 step) *)
  Lemma li_arg : forall i, -2^31 <= i < 2^31 -> arg_static_r2 (Z_to_bv 64 i) (PA_i i).
  Proof.
    intros i Hi. cbn [Pf_iface.arg_static]. split; [exact Hi|]. rewrite Z_to_bv_unsigned. unfold bv_wrap.
    replace (bv_modulus 64) with (2^64) by reflexivity.
    Z.div_mod_to_equations. lia.
  Qed.

  (** an empty frame's cells (11-15 D17b/DP/Sp/P_defnewO.v l.173 dn_rw_cells_nil) *)
  Lemma dn_rw_cells_nil : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split; [split; [constructor| apply bytes_at_nil; lia]|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  Qed.

  (** a fresh block is apart from every block of the list it joined (11-15 D17b/DP/Sp/P_defnewO.v l.180 dn_fresh_apart) *)
  Lemma dn_fresh_apart : forall st (LB LA LBL : list block) (b b' : block) m,
    RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof.
    intros st LB LA LBL b b' m HP Hb'.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
    { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
    cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
    assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
    eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
    apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
  Qed.

  (** a store inside a library block keeps what a [presP F (winVP F)] protects (11-15 D17b/DP/Sp/P_defnewO.v l.194) *)
  Lemma presP_dn_blkwrite : forall (F : actxP) st (LB L2 : list block) (b : block) m m' (q n : Z),
    pactx_ok F -> RHEAP st (ac_lb F ++ (b :: LB) ++ L2) m ->
    blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    munch [(q, q + n)] m m' -> wmono psegs m m' -> presP F (winVP F) m m'.
  Proof.
    intros F st LB L2 b m m' q n AOK HP B1 B2 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (INbL : In b (ac_lb F ++ (b :: LB) ++ L2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - clear - H1 Q4 CE ALO B1 B2. lia.
    - destruct HC as (b' & Hb' & Hr'). pose proof (dn_fresh_apart st (ac_lb F) LB L2 b b' m HP ltac:(apply in_or_app; left; exact Hb')) as D. clear - D Hr' B1 B2. lia.
    - clear - HC Q5 B1 B2 Q1 Q3. lia.
  Qed.
End ArgsR.
