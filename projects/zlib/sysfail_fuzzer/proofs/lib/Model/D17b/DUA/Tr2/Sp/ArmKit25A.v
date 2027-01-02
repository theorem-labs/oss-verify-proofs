(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require Import PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_hsiteS A_hsiteA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.

 
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t] in H.
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn; vmcbn_in E1; vmcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Implicit Types (d : DS).
 
Lemma dkeepA_refl : forall (d : DS), dkeepA d d. Proof. intros d. repeat split; reflexivity. Qed.
Lemma dkeepA_trans : forall (d1 d2 d3 : DS), dkeepA d1 d2 -> dkeepA d2 d3 -> dkeepA d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeepA in *. intuition congruence. Qed.
 
Fixpoint hdrop_scan (hs : list (Z * Z * Z)) (t : Z) (c : nat) (kind : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat (t mod 16)) with
            | Some (k, _, _) => if k =? kind then Some (t mod 16) else hdrop_scan hs (t + 1) c' kind
            | None => None
            end
  end.

Lemma hdrop_scan_some : forall hs t c kind slot, hdrop_scan hs t c kind = Some slot ->
  0 <= slot < 16 /\ exists p n, nth_error hs (Z.to_nat slot) = Some (kind, p, n).
Proof.
  intros hs t c kind. revert t. induction c as [|c IH]; intros t slot H; cbn [hdrop_scan] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k kind) as [->|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia|]. exists p, n. exact E.
  - exact (IH _ _ H).
Qed.

 
Section Sim.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Lemma hdrop_sim : forall (k : nat) (i : N) (b kind : Z) (hs : list (handle DslZlib.zobj)) (cs : list (Z * Z * Z)),
    hs_rel hp hs cs -> length hs = 16%nat -> 0 <= b ->
    match hscan Lz k i (Z.to_N b mod 16)%N kind hs with
    | Some slot => hdrop_scan cs (b + Z.of_N i) k kind = Some (Z.of_N slot) /\ (slot < 16)%N /\ h_kind (nthN slot hs h_empty) = kind
    | None => hdrop_scan cs (b + Z.of_N i) k kind = None
    end.
  Proof.
    induction k as [|k IH]; intros i b kind hs cs HR LEN B0; cbn [hscan hdrop_scan]; [reflexivity|].
    change (DslState.DSL_HANDLES Lz) with 16%N.
    pose proof (hs_rel_length hp hs cs HR) as LC.
    set (slot := ((Z.to_N b mod 16 + i) mod 16)%N).
    assert (SLT : (slot < 16)%N) by (subst slot; apply N.mod_upper_bound; lia).
    assert (ESZ : (b + Z.of_N i) mod 16 = Z.of_N slot).
    { subst slot. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, Z2N.id by lia. cbn [Z.of_N]. rewrite Zplus_mod_idemp_l. reflexivity. }
    rewrite ESZ. replace (Z.to_nat (Z.of_N slot)) with (N.to_nat slot) by lia.
    destruct (nth_error cs (N.to_nat slot)) as [[[k0 p0] n0]|] eqn:E.
    2:{ exfalso. apply nth_error_None in E. lia. }
    pose proof (hs_rel_nth hp hs cs (N.to_nat slot) h_empty (0, 0, 0) HR ltac:(lia)) as HRn.
    rewrite (nth_error_nth _ _ _ E) in HRn. rewrite <- nthN_nth in HRn. destruct HRn as (Hk & Hp & Pr & Hn).
    subst k0 n0.
    destruct (Z.eqb_spec (h_kind (nthN slot hs h_empty)) kind) as [EK|NK].
    - split; [reflexivity|]. split; [exact SLT| exact EK].
    - replace (b + Z.of_N i + 1) with (b + Z.of_N (N.succ i)) by lia. apply IH; assumption.
  Qed.
End Sim.
 
 
Record mf (k : Z) (d d' : DS) : Prop := mkMf {
  mf_prog : d_prog d' = d_prog d;  mf_cfg : d_cfg d' = d_cfg d;  mf_op_off : d_op_off d' = d_op_off d;  mf_fe : d_fe d' = d_fe d;
  mf_repeats : d_repeats d' = d_repeats d;  mf_terse : d_terse d' = d_terse d;  mf_step_max : d_step_max d' = d_step_max d;
  mf_budget : d_budget d' = d_budget d;  mf_steps : d_steps d' = d_steps d;  mf_n_ok : d_n_ok d' = d_n_ok d;
  mf_n_liberr : d_n_liberr d' = d_n_liberr d;  mf_n_skip : d_n_skip d' = d_n_skip d;  mf_saw : d_saw_liberr d' = d_saw_liberr d;
  mf_last_rc : d_last_rc d' = d_last_rc d;  mf_n_chk : d_n_chk d' = d_n_chk d;  mf_n_fail : d_n_fail d' = d_n_fail d;
  mf_failed : d_failed d' = d_failed d;  mf_alloc_base : d_alloc_base d' = d_alloc_base d;  mf_sched32 : d_sched32 d' = d_sched32 d;
  mf_alloc_n : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k;    
  mf_pc : d_pc d <= d_pc d' <= d_fe d;
  mf_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
  mf_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  mf_out : exists new, d_out d' = new ++ d_out d;
  mf_arena : exists new, d_arena d' = new ++ d_arena d;
  mf_arena_calls : (d_arena_calls d <= d_arena_calls d')%N }.

Lemma mf_refl : forall k d, 0 <= k -> d_pc d <= d_fe d -> mf k d d.
Proof. intros k d Hk Hpc. constructor; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma mf_trans : forall k1 k2 d d' d'', mf k1 d d' -> mf k2 d' d'' -> 0 <= k1 -> 0 <= k2 -> mf (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' A B Hk1 Hk2. destruct A, B. constructor; try congruence; try lia.
  - destruct mf_out0 as [n1 E1], mf_out1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mf_arena0 as [n1 E1], mf_arena1 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

Lemma mf_mono : forall k k' d d', mf k d d' -> k <= k' -> mf k' d d'.
Proof. intros k k' d d' A Hk. destruct A; constructor; auto; lia. Qed.

Lemma mf_arm_frame : forall k d d', mf k d d' -> 239 * k <= ARM_OUT_MAX -> arm_frame d d'.
Proof. intros k d d' A Hk. unfold ARM_OUT_MAX, ARM_NOTES_MAX in Hk. destruct A; constructor; auto; unfold ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX; lia. Qed.
 
Definition vnote_d (fold : bool) (l : list Z) (d : DS) : DS :=
  let n := zlength l in
  let d1 := sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d) in
  if d_terse d then d1
  else if 262144 <? d_out_written d + n then d1
  else sd_out (sd_out_written d1 (d_out_written d1 + n)) (l :: d_out d1).
 
Definition upd_pr d (pc rng : Z) : DS := sd_rng (sd_pc d pc) rng.

Lemma upd_pr_id : forall d, upd_pr d (d_pc d) (d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma upd_pr_upd : forall d p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros d p1 r1 p2 r2. destruct d. reflexivity. Qed.
Lemma upd_pr_pc : forall d p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng : forall d p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe : forall d p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_prog : forall d p r, d_prog (upd_pr d p r) = d_prog d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_h : forall d p r, d_h (upd_pr d p r) = d_h d. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_pc_upd : forall d p r p', sd_pc (upd_pr d p r) p' = upd_pr d p' r. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_rng_upd : forall d p r r', sd_rng (upd_pr d p r) r' = upd_pr d p r'. Proof. intros; destruct d; reflexivity. Qed.

Lemma upd_pr_same : forall d p r,
  d_arena (upd_pr d p r) = d_arena d /\ d_h (upd_pr d p r) = d_h d /\ d_t (upd_pr d p r) = d_t d /\ d_blocks (upd_pr d p r) = d_blocks d
  /\ d_prog (upd_pr d p r) = d_prog d /\ d_cfg (upd_pr d p r) = d_cfg d /\ d_sched32 (upd_pr d p r) = d_sched32 d
  /\ d_alloc_n (upd_pr d p r) = d_alloc_n d /\ d_terse (upd_pr d p r) = d_terse d /\ d_out_written (upd_pr d p r) = d_out_written d
  /\ d_out_bytes (upd_pr d p r) = d_out_bytes d /\ d_fe (upd_pr d p r) = d_fe d /\ d_live (upd_pr d p r) = d_live d
  /\ d_digest (upd_pr d p r) = d_digest d /\ d_out (upd_pr d p r) = d_out d.
Proof. intros; destruct d; repeat split; reflexivity. Qed.

 
Definition prstep d (d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ d_pc d <= pc <= Z.max (d_pc d) (d_fe d) /\ (0 <= d_rng d < 2^64 -> 0 <= rng < 2^64).

Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.
Lemma prstep_trans : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd.
  rewrite upd_pr_pc, upd_pr_fe in B2. rewrite upd_pr_rng in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma u8D_prstep : forall d, prstep d (snd (u8DA d)).
Proof.
  intros d. unfold u8DA. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.
 

 
Lemma prstep_mf : forall d d', prstep d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma prstep_dinv : forall d d', prstep d d' -> d_pc d <= d_fe d -> dinv d -> dinv d'.
Proof.
  intros d d' (p & r & -> & B & R) LE [W L A H00 HB HI]. pose proof (vw_rng _ W) as RR. specialize (R RR).
  destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.
 
 
 
 
 
Definition flag_refill d : DS :=
  if d_nbits d =? 0 then (let '(b, d1) := u8DA d in sd_nbits (sd_bits d1 b) 8) else d.
Definition flagD d : bool * DS :=
  let d1 := flag_refill d in (Z.odd (d_bits d1), sd_nbits (sd_bits d1 (Z.shiftr (d_bits d1) 1)) (d_nbits d1 - 1)).

Section Run.
  Context {St : Type}.
  #[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD St aptrA DslZlib.zt DslZlib.zobj).
  Lemma dsl_flag_run : forall d (st : St), (DslPrimD.dsl_flag : MDS bool) d st = mret (flagD d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_flag, flagD, flag_refill, u8DA, DslPrimD.dsl_u8.
    unfold bindD, pureD, retD, getD, modifyD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, mbind, mret, mget. cbn [ITree.ebind ITree.bind fst snd].
    destruct (d_nbits d =? 0); cbn [ITree.ebind ITree.bind fst snd]; [destruct (d_fe d <=? d_pc d); cbn [ITree.ebind ITree.bind fst snd]|]; reflexivity.
  Qed.
End Run.

Lemma sd_bits_fields : forall d b, d_pc (sd_bits d b) = d_pc d /\ d_fe (sd_bits d b) = d_fe d /\ d_prog (sd_bits d b) = d_prog d /\ d_bits (sd_bits d b) = b /\ d_nbits (sd_bits d b) = d_nbits d.
Proof. intros d b. destruct d; repeat split; reflexivity. Qed.
Lemma sd_nbits_fields : forall d k, d_pc (sd_nbits d k) = d_pc d /\ d_fe (sd_nbits d k) = d_fe d /\ d_prog (sd_nbits d k) = d_prog d /\ d_bits (sd_nbits d k) = d_bits d /\ d_nbits (sd_nbits d k) = k.
Proof. intros d k. destruct d; repeat split; reflexivity. Qed.

Lemma land1_b2z_odd : forall x, 0 <= x -> Z.b2z (Z.odd x) = Z.land x 1.
Proof.
  intros x Hx. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.

 
Lemma flag_sim : forall hp PAY CFG d c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.b2z (fst (flagD d)) = flag_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (flagD d)) (flag_vmc c (to_bytes (d_prog d)))
  /\ vm_wf (snd (flagD d)) /\ dkeepA d (snd (flagD d)).
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
  pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
  unfold flagD, flag_refill, flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite ENB, EB, E3, E5.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  -  
    pose proof (u8_simA hp PAY CFG d c REL WF) as (A1 & R1 & W1 & K1). destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in A1, R1, W1, K1.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A1 in BR.
    rewrite (u8_val_obyte c (to_bytes (d_prog d))) in A1. rewrite (u8_pc_obyte c (to_bytes (d_prog d))) in R1. rewrite E3, E5 in A1, R1.
    rewrite <- A1. cbn [fst snd].
    pose proof (sd_bits_fields d1 b) as (P1 & F1 & G1 & B1 & N1).
    pose proof (sd_nbits_fields (sd_bits d1 b) 8) as (P2 & F2 & G2 & B2 & N2).
    rewrite B2, B1, N2.
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof R1 as RR. unfold vm_rel in RR |- *. destruct d1; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct K1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); destruct d1; cbn in *; subst; repeat split; reflexivity].
      destruct W1; destruct d1; cbn in *; subst; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  -  
    cbn [fst snd].
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof REL as RR. unfold vm_rel in RR |- *. destruct d; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct d; cbn; repeat split; reflexivity].
      destruct WF; destruct d; cbn in *; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

 
Lemma flagD_mf : forall d, d_pc d <= d_fe d -> mf 0 d (snd (flagD d)).
Proof.
  intros d LE. unfold flagD, flag_refill.
  destruct (d_nbits d =? 0).
  - pose proof (u8D_prstep d) as PS. destruct (u8DA d) as [b d1]. cbn [fst snd] in PS |- *.
    pose proof (prstep_mf _ _ PS LE) as M. destruct M. destruct d1; cbn in *. constructor; cbn; try assumption; try lia.
  - cbn [fst snd]. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma flagD_dinv : forall d, dinv d -> dinv (snd (flagD d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _).
  pose proof (vw_bits _ (di_wf _ DI)) as RB. pose proof (vw_nbits _ (di_wf _ DI)) as RNB.
  unfold flagD, flag_refill.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - pose proof (u8D_prstep d) as PS. pose proof (u8D_range d) as BR || idtac.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in PS |- *.
    pose proof (prstep_dinv _ _ PS LE DI) as D1.
    assert (Hb : 0 <= b < 256).
    { unfold u8DA in EU. destruct (d_fe d <=? d_pc d); [injection EU as <- _; lia|]. injection EU as E _. rewrite <- E.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      pose proof (bytes_ok_nthN (N.of_nat (Z.to_nat (d_pc d))) (d_prog d) 0 (vw_prog _ (di_wf _ DI)) ltac:(lia)) as R.
      rewrite nthN_nth, Nat2N.id in R. exact R. }
    destruct D1 as [W1 L1 A1 H1 B1 I1]. destruct W1. destruct d1; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - cbn [fst snd]. destruct DI as [W L A H0 HB HI]. destruct W. destruct d; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma flagD_keep : forall d, dkeepA d (snd (flagD d)).
Proof.
  intros d. unfold flagD, flag_refill. destruct (d_nbits d =? 0).
  - pose proof (proj2 (proj2 (proj2 (u8_keep d)))) as K || idtac.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd].
    assert (K1 : dkeepA d d1).
    { unfold u8DA in EU. destruct (d_fe d <=? d_pc d); injection EU as _ <-; [apply dkeepA_refl| destruct d; repeat split; reflexivity]. }
    eapply dkeepA_trans; [exact K1|]. destruct d1; repeat split; reflexivity.
  - cbn [fst snd]. destruct d; repeat split; reflexivity.
Qed.

Lemma flagD_keep' : forall d kf d1, flagD d = (kf, d1) -> dkeepA d d1.
Proof. intros d kf d1 E. pose proof (flagD_keep d) as K. rewrite E in K. exact K. Qed.
 
Lemma sd_h_mf : forall d hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma kill_frame_mf : forall d d', kill_frame d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' [E _] LE. rewrite E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_pcfe : forall k d d', mf k d d' -> d_pc d' <= d_fe d'.
Proof. intros k d d' M. destruct M. lia. Qed.
Lemma sd_h_pcfe : forall d hs, d_pc (sd_h d hs) = d_pc d /\ d_fe (sd_h d hs) = d_fe d /\ d_out_bytes (sd_h d hs) = d_out_bytes d.
Proof. intros d hs. destruct d; repeat split; reflexivity. Qed.
Lemma kill_frame_pcfe : forall d d', kill_frame d d' -> d_pc d' = d_pc d /\ d_fe d' = d_fe d /\ d_out_bytes d' = d_out_bytes d /\ d_h d' = d_h d /\ d_arena d' = d_arena d.
Proof. intros d d' [E _]. rewrite E. destruct d; repeat split; reflexivity. Qed.
 

 
 
 
Lemma vnote_d_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

Lemma vnote_d_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.
