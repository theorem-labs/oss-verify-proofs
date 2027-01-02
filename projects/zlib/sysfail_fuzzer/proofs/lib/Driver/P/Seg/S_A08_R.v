(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model PA_lib P_vop_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require flag_siteS u32_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A08_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A08_stages S_A08_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepPin_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma flagD_steps8R : forall d : DS, d_steps (snd (PA_model.flagD d)) = d_steps d.
Proof.
  intros d. unfold PA_model.flagD, PA_model.flag_refill.
  destruct (d_nbits d =? 0).
  - pose proof (PA_model.u8D_prstep d) as (pc & rng & E & _). destruct (A26D.u8D d) as [bb d1]. cbn [fst snd] in E |- *.
    subst d1. destruct d; reflexivity.
  - destruct d; reflexivity.
Qed.
Lemma u8D_steps8R : forall d : DS, d_steps (snd (A26D.u8D d)) = d_steps d.
Proof. intros d. pose proof (PA_model.u8D_prstep d) as (pc & rng & E & _). rewrite E. destruct d; reflexivity. Qed.

Lemma flag_ok8R : forall (hp : option DslZlibS.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  vm_rel hp PAY CFG d c -> vm_wf d -> flag_ok c.
Proof.
  intros hp PAY CFG d c REL WF.
  assert (EBN : mv_bits c = d_bits d /\ mv_nbits c = d_nbits d).
  { pose proof REL as RR. unfold vm_rel in RR. repeat match type of RR with _ /\ _ /\ _ => destruct RR as [_ RR] end. exact RR. }
  destruct EBN as [EBT ENB]. unfold flag_ok. rewrite EBT, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)].
Qed.

 
Lemma vm_rel_sd_pc8R : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc8R : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dkeep_sd_pc8R : forall (d : DS) x, PA_model.dkeep d (sd_pc d x).
Proof. intros d x. destruct d. repeat split; reflexivity. Qed.
Lemma steps_sd_pc8R : forall (d : DS) x, d_steps (sd_pc d x) = d_steps d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma prstep_sd_pc8R : forall (d : DS) x, d_pc d <= x <= Z.max (d_pc d) (d_fe d) -> PA_model.prstep d (sd_pc d x).
Proof. intros d x R. exists x, (d_rng d). split; [destruct d; reflexivity| split; [exact R| tauto]]. Qed.

 
Lemma u32_funP_eq8R : forall fe payload pc, P_vop_lib.u32_funP fe payload pc = u32_siteS.u32_fun fe payload pc.
Proof. intros. reflexivity. Qed.
Lemma u32_fun_bounds8R : forall fe payload pc, 0 <= pc <= fe ->
  0 <= fst (u32_siteS.u32_fun fe payload pc) < 2^32 /\ pc <= snd (u32_siteS.u32_fun fe payload pc) <= fe.
Proof.
  intros fe payload pc R. unfold u32_siteS.u32_fun.
  pose proof (u16_bounds fe payload pc ltac:(lia)) as [R1 P1]. destruct (u16_fun fe payload pc) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (u16_bounds fe payload pc1 ltac:(lia)) as [R2 P2]. destruct (u16_fun fe payload pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  cbn [fst snd]. lia.
Qed.

 
Lemma choice256_eq8R : forall d : DS, A26D.choiceD 256 d = (Z.to_N (fst (A26D.u8D d)) mod 256, snd (A26D.u8D d))%N.
Proof. intros d. unfold A26D.choiceD. destruct (A26D.u8D d). reflexivity. Qed.
Lemma choice256_val8R : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 256) = b /\ (Z.to_N b mod 256 < 256)%N.
Proof. intros b R. rewrite N.mod_small by lia. split; lia. Qed.

Lemma b2z_if8R : forall b : bool, Z.b2z b = (if b then 1 else 0).
Proof. intros [|]; reflexivity. Qed.

 
Lemma u8_pre_pc8R : forall vA v payload pc', u8_pre vA v payload -> mv_pc v <= pc' <= mv_frame_end v ->
  u8_pre vA (set_pc v pc') payload.
Proof.
  intros vA v payload pc' (WF & AL & VP & VB & PL & LE & FE & PP & SEP) R. pose proof (wf_pc v WF) as R1.
  pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  split; [destruct WF; split; cbn; try assumption; unfold zu64; lia| cbn; repeat split; try assumption; lia].
Qed.
Lemma opnd_pre_of8R : forall vA v payload, u8_pre vA v payload -> opnd_pre vA v payload.
Proof.
  intros vA v payload (WF & AL & VP & VB & PL & LE & FE & PP & SEP). unfold opnd_pre.
  refine (conj WF (conj _ (conj VB (conj PL (conj LE (conj FE (conj _ SEP))))))); lia.
Qed.

 
 
 
Lemma s8_g1_split : forall (m : mem) A tx z tm xfl osv,
  rw_cells psegsS m (A + 16) [C4 tx; CB 4 z; C8 tm; C4 xfl; C4 osv] ->
  rw_cells psegsS m (A + 16) [C4 tx] /\ rw_cells psegsS m (A + 20) [CB 4 z] /\ rw_cells psegsS m (A + 24) [C8 tm]
  /\ rw_cells psegsS m (A + 32) [C4 xfl; C4 osv].
Proof.
  intros m A tx z tm xfl osv H.
  change [C4 tx; CB 4 z; C8 tm; C4 xfl; C4 osv] with ([C4 tx] ++ [CB 4 z] ++ [C8 tm] ++ [C4 xfl; C4 osv]) in H.
  apply (proj1 (rw_cells_app psegsS _ _ _ _)) in H. destruct H as [H1 H]. cbn [cells_size csize] in H.
  apply (proj1 (rw_cells_app psegsS _ _ _ _)) in H. destruct H as [H2 H]. cbn [cells_size csize] in H.
  apply (proj1 (rw_cells_app psegsS _ _ _ _)) in H. destruct H as [H3 H4]. cbn [cells_size csize] in H4.
  replace (A + 16 + Z.of_nat 4) with (A + 20) in H2 by lia.
  replace (A + 16 + Z.of_nat 4 + Z.of_nat 4) with (A + 24) in H3 by lia.
  replace (A + 16 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) with (A + 32) in H4 by lia.
  exact (conj H1 (conj H2 (conj H3 H4))).
Qed.
Lemma s8_g1_join : forall (m : mem) A tx z tm xfl osv,
  rw_cells psegsS m (A + 16) [C4 tx] -> rw_cells psegsS m (A + 20) [CB 4 z] -> rw_cells psegsS m (A + 24) [C8 tm] ->
  rw_cells psegsS m (A + 32) [C4 xfl; C4 osv] ->
  rw_cells psegsS m (A + 16) [C4 tx; CB 4 z; C8 tm; C4 xfl; C4 osv].
Proof.
  intros m A tx z tm xfl osv H1 H2 H3 H4.
  change [C4 tx; CB 4 z; C8 tm; C4 xfl; C4 osv] with ([C4 tx] ++ [CB 4 z] ++ [C8 tm] ++ [C4 xfl; C4 osv]).
  apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact H1|]. cbn [cells_size csize].
  apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [replace (A + 16 + Z.of_nat 4) with (A + 20) by lia; exact H2|].
  cbn [cells_size csize].
  apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [replace (A + 16 + Z.of_nat 4 + Z.of_nat 4) with (A + 24) by lia; exact H3|].
  cbn [cells_size csize]. replace (A + 16 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) with (A + 32) by lia. exact H4.
Qed.

 
 
 
Lemma mem_split8R : forall (m m' : mem) lo hi W, munch ((lo, hi) :: W) m m' -> wmono psegsS m m' ->
  mem_inv psegsS m -> mem_inv psegsS m' ->
  exists mm : mem, munch [(lo, hi)] m mm /\ wmono psegsS m mm /\ mem_inv psegsS mm /\ munch W mm m' /\ wmono psegsS mm m'.
Proof.
  intros m m' lo hi W MU WM MI MI'.
  set (inI := fun x : word => ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi))%bool).
  exists (fun x => if inI x then m' x else m x).
  assert (WV : forall (f g : mem) x, f x = g x -> wview psegsS f x = wview psegsS g x)
    by (intros f g x E; unfold wview; rewrite E; reflexivity).
  split; [| split; [| split; [| split]]].
  - intros x O. cbn [outside] in O. destruct O as [O _]. cbv beta. unfold inI.
    destruct (Z.leb_spec lo (bv_unsigned x)); destruct (Z.ltb_spec (bv_unsigned x) hi); cbn; try reflexivity. lia.
  - intros x H. destruct (inI x) eqn:E.
    + rewrite (WV _ m' x) by (cbv beta; rewrite E; reflexivity). exact (WM x H).
    + rewrite (WV _ m x) by (cbv beta; rewrite E; reflexivity). exact H.
  - intros a b H. cbv beta in H. destruct (inI a); [exact (MI' a b H)| exact (MI a b H)].
  - intros x O. cbv beta. destruct (inI x) eqn:E; [reflexivity|].
    apply MU. cbn [outside]. split; [| exact O]. unfold inI in E.
    destruct (Z.leb_spec lo (bv_unsigned x)); destruct (Z.ltb_spec (bv_unsigned x) hi); cbn in E; try discriminate; lia.
  - intros x H. destruct (inI x) eqn:E.
    + rewrite (WV _ m' x) in H by (cbv beta; rewrite E; reflexivity). exact H.
    + rewrite (WV _ m x) in H by (cbv beta; rewrite E; reflexivity). exact (WM x H).
Qed.

 
 
 
Lemma s8_struct_split8 : forall (m : mem) A tx tm xfl osv xl hc pe pn pc,
  s8_struct m A tx tm xfl osv xl hc pe pn pc <->
  rw_cells psegsS m (A + 16) [C4 (Z_to_bv 64 tx)] /\ rw_cells psegsS m (A + 16 + 4) [CB 4 (repeat (Z_to_bv 8 0) 4)]
  /\ rw_cells psegsS m (A + 16 + 8) [C8 (Z_to_bv 64 tm)]
  /\ rw_cells psegsS m (A + 16 + 16) [C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]
  /\ rw_cells psegsS m (A + 40) [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn);
                                C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsS m (A + 16 + 68) [C4 (Z_to_bv 64 hc)]
  /\ rw_cells psegsS m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)].
Proof.
  intros m A tx tm xfl osv xl hc pe pn pc. unfold s8_struct.
  change [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]
    with ([C4 (Z_to_bv 64 tx)] ++ [CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 tm)]
          ++ [C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]).
  rewrite !rw_cells_app. cbn [cells_size csize Nat.add].
  replace (A + 16 + Z.of_nat 4) with (A + 16 + 4) by lia.
  replace (A + 16 + 4 + Z.of_nat 4) with (A + 16 + 8) by lia.
  replace (A + 16 + 8 + Z.of_nat 8) with (A + 16 + 16) by lia.
  replace (A + 84) with (A + 16 + 68) by lia.
  tauto.
Qed.

 
Ltac st8_close C MU WM :=
  apply s8_struct_split8;
  match goal with H : s8_struct _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    apply s8_struct_split8 in H; destruct H as (? & ? & ? & ? & ? & ? & ?) end;
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
  first [exact C | eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn; lia]].

Lemma s8_struct_tx8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc tx',
  s8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16, A + 16 + 4)] m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' (A + 16) [C4 (Z_to_bv 64 tx')] -> s8_struct m' A tx' tm xfl osv xl hc pe pn pc.
Proof. intros m m' A tx tm xfl osv xl hc pe pn pc tx' S MU WM C. st8_close C MU WM. Qed.

Lemma s8_struct_hc8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc hc',
  s8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16 + 68, A + 16 + 72)] m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' (A + 16 + 68) [C4 (Z_to_bv 64 hc')] -> s8_struct m' A tx tm xfl osv xl hc' pe pn pc.
Proof. intros m m' A tx tm xfl osv xl hc pe pn pc hc' S MU WM C. st8_close C MU WM. Qed.

 
Lemma s8_struct_tmxo8 : forall (m m' : mem) A vA tx tm xfl osv xl hc pe pn pc tm' xfl' osv',
  A + 96 <= vA ->
  s8_struct m A tx tm xfl osv xl hc pe pn pc -> munch [(A + 16 + 8, A + 16 + 24); (vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' (A + 16 + 8) [C8 (Z_to_bv 64 tm')] ->
  rw_cells psegsS m' (A + 16 + 16) [C4 (Z_to_bv 64 xfl'); C4 (Z_to_bv 64 osv')] ->
  s8_struct m' A tx tm' xfl' osv' xl hc pe pn pc.
Proof.
  intros m m' A vA tx tm xfl osv xl hc pe pn pc tm' xfl' osv' HV S MU WM C1 C2.
  apply s8_struct_split8. apply s8_struct_split8 in S. destruct S as (T & PD & TM & XO & G2 & HC & G4).
  refine (conj _ (conj _ (conj C1 (conj C2 (conj _ (conj _ _)))))); eapply rw_cells_transport; try eassumption; cbn; lia.
Qed.

Ltac cw8 := unfold s8_callW; repeat (apply Forall_cons; [cbn [fst snd]; unfold VSIZE in *; lia|]); apply Forall_nil.

 
Lemma u32D_eq8 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= d_pc d ->
  P_vop_lib.u32D d = (fst (u32_siteS.u32_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)),
                      sd_pc d (snd (u32_siteS.u32_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)))).
Proof.
  intros hp PAY CFG d c R WF PC. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
  rewrite (P_vop_lib.u32D_fun d (vw_prog _ WF) PC). rewrite E3, E5. reflexivity.
Qed.

Section S8R.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis FLAG : flag_siteS.P_dsl_flag_S_stmt.
  Hypothesis U32 : u32_siteS.P_dsl_u32_S_stmt.

  #[local] Abbreviation POST8 F d m sv := (arm_postS librep hp F 8%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)).

   
  Local Ltac s8K_open K :=
    pose proof K as ((LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX) & PA & PH & PT & PB & DI & MF & BLK & SLT & NTH & PWSL & PVR & HNR & USED
                     & RWR & INhb & HBS & BD & PRA).

   
  Lemma s8K_stepV : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC dC' : DS) st (mC mC' : mem) (cC cC' : vmc) W,
    sactx_ok F -> s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch W mC mC' -> wmono psegsS mC mC' -> s8_callW F W -> mem_inv psegsS mC' -> stk psegsS mC' (ac_lo F) (ac_sp F) ->
    VAT psegsS mC' (ac_sp F + S_V_OFF) cC' -> vm_rel hp (ac_pay F) (ac_cfg F) dC' cC' -> vm_wf dC' ->
    mv_arena cC' = mv_arena cC -> mv_h cC' = mv_h cC -> PA_model.dkeep dC dC' -> d_steps dC' = d_steps dC ->
    dinv dC' -> mf 0 dC dC' ->
    s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC' st mC' cC'.
  Proof using LR_FRAME.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dC' st mC mC' cC cC' W AOK K MU WM CW MI' ST' V' REL' WF'
           EAR EH KP ES DI' MF0.
    pose proof KP as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _).
    eapply (s8K_callV librep hp LR_FRAME F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dC' st mC mC' cC cC' W); try eassumption.
    unfold pws. rewrite EH. reflexivity.
  Qed.

   
  Lemma s8K_hb8 : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc),
    sactx_ok F -> s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    0 < blk_addr hb /\ blk_addr hb + 96 <= ATOP /\ ATOP <= ac_lo F /\ blk_size hb = 96 /\ In hb pre /\ mem_inv psegsS mC
    /\ (mv_prog cC + mv_prog_len cC <= blk_addr hb + 16 \/ blk_addr hb + 16 + 80 <= mv_prog cC).
  Proof using Type.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K. s8K_open K.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    set (L := ac_lb F ++ (pre ++ LA0) ++ LBL) in HP.
    assert (HbL : In hb L) by (unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb).
    assert (BL : In (ac_buf F) L) by (unfold L; apply in_or_app; left; exact INB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _). rewrite HBS in R4.
    assert (NEB : ac_buf F <> hb).
    { intros E. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. unfold L in ND.
      apply (PA_minv.nodup_map_split _ _ _ hb hb ND ltac:(rewrite <- E; exact INB)
               ltac:(apply in_or_app; left; apply in_or_app; left; exact INhb) eq_refl). }
    pose proof (blk_apart8P st L mC (ac_buf F) hb HP BL HbL NEB) as APB. rewrite HBS in APB.
    pose proof REL as (EPR & EPL & _).
    assert (ZL : 0 <= zlength (d_cfg dC)) by (unfold zlength; lia).
    split; [lia|]. split; [lia|]. split; [exact CE|]. split; [exact HBS|]. split; [exact INhb|]. split; [exact MEMI|].
    rewrite EPR, EPL. clear - APB IB1 IB2 IB3 ZL. lia.
  Qed.

   
  Lemma s8_flag_K : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      (tx tm xfl osv xl hc pe pn pc : Z) (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    s8_struct mC (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
    (forall (mC' : mem) (y1 y11 y12 y13 y14 : word),
       s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (PA_model.flagD dC)) st mC'
           (flag_vmc cC (to_bytes (d_prog dC))) ->
       s8_struct mC' (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
       evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 336)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.b2z (fst (PA_model.flagD dC))))
                         y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    FR (ret_pc x1) fc None mC' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 (ac_sp F - 336)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + S_V_OFF))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 FR (Z_to_bv 64 AddrPS.f_dsl_flag) fc None mC (seg_rom psegsS)).
  Proof using LR_FRAME FLAG.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC tx tm xfl osv xl hc pe pn pc Q FR fc
           x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K S0 CONT.
    s8K_open K.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof (S_A15_lib.u8_pre_ofS hp F dC st mC cC (pre ++ LA0) LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog dC)) in *.
    assert (PBY : u8ro psegsS mC (mv_prog cC) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    pose proof (flag_ok8R hp _ _ dC cC REL WF) as FOK.
    assert (PCF : d_pc dC <= d_fe dC) by (rewrite <- F3, <- F5; destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X).
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & REL1 & WF1 & DK1).
    pose proof (PA_model.flagD_dinv dC DI) as DI1. pose proof (PA_model.flagD_mf dC PCF) as MF1.
    pose proof (flagD_steps8R dC) as EST1.
    eapply evt_cut.
    { change (Z_to_bv 64 AddrPS.f_dsl_flag) with (Z_to_bv 64 flag_siteS.S_DSL_FLAG).
      eapply (FLAG (ac_sp F - 336) (ac_sp F + S_V_OFF) cC P mC FR fc); [exact V0| exact PBY| exact MEMI| exact PRE| exact FOK]. }
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    rewrite <- FV.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; unfold VSIZE in *; lia]).
    apply CONT.
    - eapply s8K_stepV;
        [exact AOK| exact K| exact MU1| exact WM1| cw8| exact MI1| exact ST1| exact V1| exact REL1| exact WF1
        | reflexivity| reflexivity| exact DK1| exact EST1| exact DI1| exact MF1].
    - eapply (s8_struct_callV librep hp); [exact AOK| exact K| exact S0| exact MU1| exact WM1| cw8].
  Qed.

   
  Lemma s8_u32_K : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      (tx tm xfl osv xl hc pe pn pc : Z) (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    s8_struct mC (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
    (forall (mC' : mem) (y1 y11 y12 y13 y14 : word),
       s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (P_vop_lib.u32D dC)) st mC'
           (set_pc cC (snd (u32_siteS.u32_fun (mv_frame_end cC) (to_bytes (d_prog dC)) (mv_pc cC)))) ->
       s8_struct mC' (blk_addr hb) tx tm xfl osv xl hc pe pn pc -> 0 <= fst (P_vop_lib.u32D dC) < 2^32 ->
       evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 336)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (P_vop_lib.u32D dC)))
                         y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    FR (ret_pc x1) fc None mC' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 (ac_sp F - 336)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + S_V_OFF))
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 FR (Z_to_bv 64 AddrPS.f_dsl_u32) fc None mC (seg_rom psegsS)).
  Proof using LR_FRAME U32.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC tx tm xfl osv xl hc pe pn pc Q FR fc
           x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K S0 CONT.
    s8K_open K.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof (S_A15_lib.u8_pre_ofS hp F dC st mC cC (pre ++ LA0) LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog dC)) in *.
    assert (PBY : u8ro psegsS mC (mv_prog cC) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    destruct (stk_split _ _ _ (ac_sp F - 336) _ ST ltac:(lia)) as [STlo SThi].
    pose proof PRE as (_ & _ & _ & _ & _ & LEpc & _).
    pose proof (wf_pc cC WFC) as RPC. unfold zu64 in RPC.
    assert (PC0 : 0 <= d_pc dC) by (rewrite <- F3; lia).
    rewrite (u32D_eq8 hp _ _ dC cC REL WF PC0) in CONT. fold P in CONT. cbn [fst snd] in CONT.
    pose proof (u32_fun_bounds8R (mv_frame_end cC) P (mv_pc cC) ltac:(lia)) as (TR & PR2).
    set (pc2 := snd (u32_siteS.u32_fun (mv_frame_end cC) P (mv_pc cC))) in *.
    pose proof (vm_rel_sd_pc8R hp _ _ dC cC pc2 REL) as REL1.
    assert (WF1 : vm_wf (sd_pc dC pc2)) by (apply vm_wf_sd_pc8R; [exact WF| pose proof (vw_cur _ WF) as CUR; rewrite <- F5; lia]).
    assert (PCF : d_pc dC <= d_fe dC) by (rewrite <- F3, <- F5; exact LEpc).
    assert (PS1 : PA_model.prstep dC (sd_pc dC pc2)) by (apply prstep_sd_pc8R; rewrite <- F3, <- F5; lia).
    eapply evt_cut.
    { change (Z_to_bv 64 AddrPS.f_dsl_u32) with (Z_to_bv 64 u32_siteS.S_DSL_U32).
      eapply (U32 (ac_sp F - 336) (ac_sp F + S_V_OFF) cC P (ac_lo F) mC FR fc);
        [exact V0| exact PBY| exact MEMI| exact (opnd_pre_of8R _ _ _ PRE)| exact STlo| lia| lia| clear - F1 F2 PTOP CE ALO AL; unfold zlength in *; lia]. }
    cbv beta. intros ms1 (y1 & y11 & y12 & y13 & y14 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & STlo1).
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo1| eapply stk_transport_disjoint; [exact SThi| exact MU1| exact WM1| cbn; unfold VSIZE in *; lia]| lia]).
    apply CONT; [| | exact TR].
    - eapply s8K_stepV;
        [exact AOK| exact K| exact MU1| exact WM1| cw8| exact MI1| exact ST1| exact V1| exact REL1| exact WF1
        | reflexivity| reflexivity| exact (dkeep_sd_pc8R dC pc2)| exact (steps_sd_pc8R dC pc2)
        | exact (PA_model.prstep_dinv _ _ PS1 PCF DI)| exact (PA_model.prstep_mf _ _ PS1 PCF)].
    - eapply (s8_struct_callV librep hp); [exact AOK| exact K| exact S0| exact MU1| exact WM1| cw8].
  Qed.

   
  Lemma s8_u32back_K : forall F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      (tx xl hc pe pn pc tmv : Z) (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    s8_struct mC (blk_addr hb) tx 0 0 0 xl hc pe pn pc ->
    (forall (mC' : mem) (y11 y12 : word),
       s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (A26D.u8D (snd (A26D.u8D dC)))) st mC'
           (set_pc (set_pc cC (u8_pc cC)) (u8_pc (set_pc cC (u8_pc cC)))) ->
       s8_struct mC' (blk_addr hb) tx tmv (u8_val (set_pc cC (u8_pc cC)) (to_bytes (d_prog dC)))
                 (u8_val cC (to_bytes (d_prog dC))) xl hc pe pn pc ->
       evt psegsS Q (MS (mkR (Z_to_bv 64 S_T8_RET_F2) (Z_to_bv 64 (ac_sp F - 336)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9
                         (Z_to_bv 64 (ac_sp F + S_V_OFF)) y11 y12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (blk_addr hb + 16))
                         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    FR (Z_to_bv 64 AddrPS.f_dsl_flag) fc None mC' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (Z_to_bv 64 (ac_sp F - 336)) x3 x4 x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 tmv)
                      x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (blk_addr hb + 16)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 FR (Z_to_bv 64 S_T8_RET_U32) fc None mC (seg_rom psegsS)).
  Proof using LR_FRAME.
    intros F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC tx xl hc pe pn pc tmv Q FR fc
           x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K S0 CONT.
    pose proof (s8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK K) as (HB0 & HBT & HBL & HBS' & INhb' & MEMI' & SEPP).
    s8K_open K.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. pose proof PA_fr_lib.S_V_OFF_val as EVO.
    pose proof (S_A15_lib.u8_pre_ofS hp F dC st mC cC (pre ++ LA0) LBL AOK V0 REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog dC)) in *.
    assert (PBY : u8ro psegsS mC (mv_prog cC) P) by (rewrite F1; unfold u8ro; subst P; exact PAY).
    assert (PCF : d_pc dC <= d_fe dC) by (rewrite <- F3, <- F5; destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X).
     
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (KU3 & REL3 & WF3 & K3).
    pose proof (PA_model.u8D_prstep dC) as PS3. pose proof (u8D_steps8R dC) as ES3.
    pose proof (PA_model.prstep_mf _ _ PS3 PCF) as MF3. pose proof (PA_model.prstep_dinv _ _ PS3 PCF DI) as DI3.
    set (d3 := snd (A26D.u8D dC)) in *. set (c3 := set_pc cC (u8_pc cC)) in *.
    pose proof REL3 as (_ & _ & G3 & _ & G5 & _).
    assert (PRE3 : u8_pre (ac_sp F + S_V_OFF) c3 P) by exact (u8_pre_next _ _ _ PRE).
    assert (PCF3 : d_pc d3 <= d_fe d3) by (rewrite <- G3, <- G5; destruct PRE3 as (_ & _ & _ & _ & _ & X & _); exact X).
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (KU4 & REL4 & WF4 & K4).
    pose proof (PA_model.u8D_prstep d3) as PS4. pose proof (u8D_steps8R d3) as ES4.
    pose proof (PA_model.prstep_mf _ _ PS4 PCF3) as MF4. pose proof (PA_model.prstep_dinv _ _ PS4 PCF3 DI3) as DI4.
     
    apply s8_struct_split8 in S0. destruct S0 as (T0 & PD0 & TM0 & XO0 & G20 & HC0 & G40).
    eapply (t8_u32back _ (ac_sp F + S_V_OFF) (blk_addr hb + 16) cC P (Z_to_bv 64 tmv) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
              mC FR fc); [exact V0| exact PBY| exact MEMI| exact PRE| lia| lia| left; unfold VSIZE; lia| exact SEPP| exact TM0| exact XO0|].
    intros m' y11 y12 V' PB' MI' TM' XO' MU WM.
    destruct (mem_split8R mC m' (blk_addr hb + 16 + 8) (blk_addr hb + 16 + 24) [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)]
                MU WM MEMI MI') as (mm & MUa & WMa & MIa & MUb & WMb).
    pose proof (s8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16 + 8) (blk_addr hb + 16 + 24)
                  AOK K INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MUa WMa MIa) as Ka.
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; unfold VSIZE in *; lia]).
    apply CONT.
    - eapply s8K_stepV;
        [exact AOK| exact Ka| exact MUb| exact WMb| cw8| exact MI'| exact ST'| exact V'| exact REL4| exact WF4
        | reflexivity| reflexivity| exact (PA_model.dkeep_trans _ _ _ K3 K4)| rewrite ES4; exact ES3| exact DI4| ].
      rewrite <- (Z.add_0_r 0). eapply mf_trans; [exact MF3| exact MF4| lia| lia].
    - eapply (s8_struct_tmxo8 mC m' (blk_addr hb) (ac_sp F + S_V_OFF)); [lia| | exact MU| exact WM| exact TM'| exact XO'].
      apply s8_struct_split8. exact (conj T0 (conj PD0 (conj TM0 (conj XO0 (conj G20 (conj HC0 G40)))))).
  Qed.

   
  Lemma s8_R5 : s8_E_stmt librep hp ->
    forall (F : actxS) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> arm_room d ->
    s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    s8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    implM psegsS (bindD DslPrimD.dsl_flag
                    (fun hcrc => HT8.hdr_extra8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc) dC)
      st (POST8 F d m sv)
      (s8_ms F hb rw pv FR fc AddrPS.f_dsl_flag mC (Z_to_bv 64 S_T8_RET_F2) x5 x6 x7 (Z_to_bv 64 2) (Z_to_bv 64 (ac_sp F + S_V_OFF))
             x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof using LR_FRAME FLAG.
    intros STE F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16
           x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 TR OSR XFR FRM.
    unfold s8_ms.
    pose proof (s8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK K) as (HB0 & HBT & HBL & HBS & INhb & _ & _).
    pose proof ATOP_hi as AH.
    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    apply PA_fr_lib.implM_prefix'.
    eapply (s8_flag_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre); [exact AOK| exact K| exact S0|].
    intros m9 y9 y91 y92 y93 y94 K9 S9.
    rewrite (ret_pc_even S_T8_RET_F2) by (unfold S_T8_RET_F2; cbn; lia).
    pose proof (s8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK K9) as (_ & _ & _ & _ & _ & MI9 & _).
    pose proof (proj1 (s8_struct_split8 _ _ _ _ _ _ _ _ _ _ _) S9) as (_ & _ & _ & _ & _ & H6 & _).
    eapply (t8_f2back _ (blk_addr hb + 16) _ (Z_to_bv 64 0) m9 FR fc); [lia| lia| exact MI9| exact H6|].
    intros m10 C10 MU10 WM10 MI10.
    pose proof (s8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16 + 68) (blk_addr hb + 16 + 72)
                  AOK K9 INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU10 WM10 MI10) as K10.
    pose proof (s8_struct_hc8 _ _ _ _ _ _ _ _ _ _ _ _ _ S9 MU10 WM10 C10) as S10.
    apply evt_done. cbv beta.
    unfold s8_E_stmt, s8_ms in STE. rewrite b2z_if8R in S10.
    eapply STE.
    - exact AOK.
    - exact ROOM.
    - exact K10.
    - exact S10.
    - exact TR.
    - exact OSR.
    - exact XFR.
    - exact FRM.
  Qed.

   
  Lemma s8_R2 : s8_E_stmt librep hp ->
    forall (F : actxS) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc) (sv : list word) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    sactx_ok F -> arm_room d ->
    s8K librep hp F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    s8_struct mC (blk_addr hb) (if text then 1 else 0) 0 0 0 0 0 0 0 0 -> frm0 fc ->
    implM psegsS (bindD DslPrimD.dsl_u32 (fun time => bindD (DslPrimD.dsl_choice 256) (fun os =>
                    bindD (DslPrimD.dsl_choice 256) (fun xf => bindD DslPrimD.dsl_flag
                    (fun hcrc => HT8.hdr_extra8 raw_malloc ps_so set_so_ps slot hnv ds1 z1 hn1 rw text time os xf hcrc)))) dC)
      st (POST8 F d m sv)
      (s8_ms F hb rw pv FR fc AddrPS.f_dsl_u32 mC (Z_to_bv 64 S_T8_RET_U32) x5 x6 x7 (Z_to_bv 64 2) (Z_to_bv 64 (ac_sp F + S_V_OFF))
             x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof using LR_FRAME FLAG U32.
    intros STE F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv text hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16
           x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 FRM.
    unfold s8_ms.
    eapply (PA_lib.implMD_run_bind _ P_vop_lib.u32D); [intros st0; apply P_vop_lib.dsl_u32_eval|]. cbv beta.
    apply PA_fr_lib.implM_prefix'.
    eapply (s8_u32_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre); [exact AOK| exact K| exact S0|].
    intros m3 y3 y31 y32 y33 y34 K3 S3 TR.
    rewrite (ret_pc_even S_T8_RET_U32) by (unfold S_T8_RET_U32; cbn; lia).
    set (d2 := snd (P_vop_lib.u32D dC)) in *.
    set (c2 := set_pc cC (snd (u32_siteS.u32_fun (mv_frame_end cC) (to_bytes (d_prog dC)) (mv_pc cC)))) in *.
    eapply (s8_u32back_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre d2 st m3 c2); [exact AOK| exact K3| exact S3|].
    intros m4 y41 y42 K4 S4.
    apply evt_done. cbv beta.
     
    s8K_open K3.
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL WF) as (KU3 & REL3 & WF3 & K3').
    pose proof K3' as (K3P & _).
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) _ _ REL3 WF3) as (KU4 & _ & _ & _). rewrite K3P in KU4.
    assert (RB3 : 0 <= fst (A26D.u8D d2) < 256) by (rewrite KU3; apply u8_val_range).
    assert (RB4 : 0 <= fst (A26D.u8D (snd (A26D.u8D d2))) < 256) by (rewrite KU4; apply u8_val_range).
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 256)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 256)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta.
    rewrite !choice256_eq8R. cbn [fst snd].
    pose proof (choice256_val8R _ RB3) as (OV & OSR). pose proof (choice256_val8R _ RB4) as (XV & XFR).
    pose proof (s8_R5 STE) as R5. unfold s8_ms in R5.
    eapply R5.
    - exact AOK.
    - exact ROOM.
    - exact K4.
    - rewrite OV, XV, KU3, KU4. exact S4.
    - exact TR.
    - exact OSR.
    - exact XFR.
    - exact FRM.
  Qed.

   
  Lemma s8_R_of_E : s8_E_stmt librep hp -> s8_R_stmt librep hp.
  Proof using LR_FRAME FLAG U32.
    intros STE. unfold s8_R_stmt, s8_ms.
    intros F d dC m mC st cC sv LA0 pre b slot hnv ds1 z1 hn1 rw pv hb FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 AOK ROOM K S0 FRM.
    pose proof (s8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK K) as (HB0 & HBT & HBL & HBS & INhb & _ & _).
    pose proof ATOP_hi as AH.
    unfold HT8.hdr_fields8.
    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    apply PA_fr_lib.implM_prefix'.
    eapply (s8_flag_K F d m sv slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC); [exact AOK| exact K| exact S0|].
    intros m1 y1 y11 y12 y13 y14 K1 S1.
    rewrite (ret_pc_even S_T8_RET_F1) by (unfold S_T8_RET_F1; cbn; lia).
    pose proof (s8K_hb8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK K1) as (_ & _ & _ & _ & _ & MI1 & _).
    pose proof (proj1 (s8_struct_split8 _ _ _ _ _ _ _ _ _ _ _) S1) as (T0 & _).
    eapply (t8_f1back _ (blk_addr hb + 16) _ (Z_to_bv 64 0) m1 FR fc); [lia| lia| exact MI1| rewrite Z.add_0_r; exact T0|].
    intros m2 C2 MU2 WM2 MI2. rewrite Z.add_0_r in C2.
    pose proof (s8K_storeH librep hp LR_FRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb (blk_addr hb + 16) (blk_addr hb + 16 + 4)
                  AOK K1 INhb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MU2 WM2 MI2) as K2.
    pose proof (s8_struct_tx8 _ _ _ _ _ _ _ _ _ _ _ _ _ S1 MU2 WM2 C2) as S2.
    apply evt_done. cbv beta.
    rewrite b2z_if8R in S2.
    pose proof (s8_R2 STE) as R2. unfold s8_ms in R2.
    eapply R2.
    - exact AOK.
    - exact ROOM.
    - exact K2.
    - exact S2.
    - exact FRM.
  Qed.
End S8R.
