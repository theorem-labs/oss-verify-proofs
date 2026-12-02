(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_mut TakeModelS P_stage.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


 
Definition DSL_BUF_MAX : Z := 65536.

Definition cap_clamp (cap : Z) : Z := if DSL_BUF_MAX <? cap then DSL_BUF_MAX else cap.
Definition bounded_val (v : vmc) (payload : list byte) (cap : Z) : Z := (u16_val v payload) mod (cap_clamp cap + 1).

Lemma bounded_val_range : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= bounded_val v payload cap <= cap_clamp cap /\ cap_clamp cap <= cap /\ cap_clamp cap <= DSL_BUF_MAX.
Proof.
  intros v payload cap Hc LE. unfold bounded_val, cap_clamp, DSL_BUF_MAX.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R _]. unfold u16_val.
  destruct (Z.ltb_spec 65536 cap).
  - pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (65536 + 1) ltac:(lia)). lia.
  - pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)). lia.
Qed.

 

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section Sim.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

  Lemma bounded_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d ->
    Z.of_N (fst (boundedD cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
    /\ REL (snd (boundedD cap d)) (set_pc c (u16_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (boundedD cap d)) /\ dkeep d (snd (boundedD cap d)).
  Proof.
    intros cap d c R WF. unfold boundedD, bounded_val, cap_clamp.
    pose proof (u16_sim hp PAY CFG d c R WF) as (A & R1 & W1 & K1).
    

    change PA_mut.u16_val with TakeModelS.u16_val in A. change PA_mut.u16_pc with TakeModelS.u16_pc in R1.
    destruct (u16D d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _]. fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    unfold DSL_BUF_MAX. change (DslState.DSL_BUF_MAX Lz) with 65536%N.
    destruct (N.ltb_spec 65536 cap); [replace (65536 <? Z.of_N cap) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (65536 <? Z.of_N cap) with false by (symmetry; apply Z.ltb_ge; lia)];
      rewrite N2Z.inj_mod, Z2N.id, ?N2Z.inj_add by lia; cbn [Z.of_N]; reflexivity.
  Qed.

   
  Lemma fillpath_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d -> (Z.of_N cap <= 65535) ->
    let r := (let '(n, d3) := boundedD cap d in if (n =? 0)%N then ([], d3) else fillD n d3) in
    to_bytes (fst r) = fst (fill_src c (to_bytes (d_prog d)) (Z.of_N cap))
    /\ REL (snd r) (snd (fill_src c (to_bytes (d_prog d)) (Z.of_N cap))) /\ vm_wf (snd r) /\ dkeep d (snd r).
  Proof.
    intros cap d c R WF HC. cbv zeta.
    pose proof (bounded_sim cap d c R WF) as (A & R1 & W1 & K1). destruct (boundedD cap d) as [n d3]. cbn [fst snd] in *.
    unfold fill_src. unfold bounded_val, cap_clamp, DSL_BUF_MAX in A.
    replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
    rewrite <- A.
    destruct (N.eqb_spec n 0) as [->|NZ].
    - cbn [Z.of_N Z.eqb fst snd]. split; [reflexivity|]. split; [exact R1|]. split; [exact W1| exact K1].
    - replace (Z.of_N n =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd].
      unfold fillD. rewrite fill_bytes_post. cbn [fst snd].
      pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
      assert (ERNG : mv_rng c = d_rng d3) by (decompose [and] ER; congruence).
      replace (N.to_nat n) with (Z.to_nat (Z.of_N n)) by lia. vmcbn. rewrite ERNG.
      split; [reflexivity|]. split; [vm_rel_from R1|].
      split; [| eapply dkeep_trans; [exact K1| repeat split; reflexivity]].
      destruct W1; constructor; dvcbn; try assumption. apply fb_last_range. assumption.
  Qed.

   
  Lemma take_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d -> (Z.of_N cap <= 65535) ->
    to_bytes (fst (takeD cap d)) = fst (take_src c (to_bytes (d_prog d)) (Z.of_N cap))
    /\ REL (snd (takeD cap d)) (snd (take_src c (to_bytes (d_prog d)) (Z.of_N cap))) /\ vm_wf (snd (takeD cap d)) /\ dkeep d (snd (takeD cap d)).
  Proof.
    intros cap d c R WF HC. unfold takeD, take_src, take_vmc, take_w.
    pose proof (bounded_sim cap d c R WF) as (A & R1 & W1 & K1). destruct (boundedD cap d) as [want d1]. cbn [fst snd] in *.
    unfold bounded_val, cap_clamp, DSL_BUF_MAX in A. replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
    pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
    assert (EPC : d_pc d1 = u16_pc c (to_bytes (d_prog d))) by (decompose [and] ER; congruence).
    assert (EFE : d_fe d1 = mv_frame_end c) by (decompose [and] ER; congruence).
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    pose proof (vw_cur _ W1) as CUR1.
    pose proof (Z.mod_pos_bound (u16_val c (to_bytes (d_prog d))) (Z.of_N cap + 1) ltac:(lia)) as MB.
    set (pc1 := u16_pc c (to_bytes (d_prog d))) in *. set (fe := mv_frame_end c) in *.
    set (w := if fe - pc1 <? Z.of_N want then fe - pc1 else Z.of_N want).
    assert (W0 : 0 <= w <= fe - pc1) by (subst w; destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia).
    rewrite EPC, EFE, EPG. fold w. replace (if w <? 0 then 0 else w) with w by (destruct (Z.ltb_spec w 0); lia).
    assert (TW : (if pc1 <? fe then Z.min (u16_val c (to_bytes (d_prog d)) mod (Z.of_N cap + 1)) (fe - pc1) else 0) = w).
    { rewrite <- A. subst w. destruct (Z.ltb_spec pc1 fe); destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia. }
    rewrite TW.
    split. { unfold zslice, to_bytes. rewrite <- firstn_map, <- skipn_map. replace (pc1 + w - pc1) with w by lia. reflexivity. }
    split; [vm_rel_from R1|]. split; [| eapply dkeep_trans; [exact K1| repeat split; reflexivity]].
    destruct W1; constructor; dvcbn; try assumption. lia.
  Qed.

  

  Lemma stage_sim : forall (cap : N) (kind : Z) (d : DS) c (hsrc : list byte),
    REL d c -> vm_wf d -> Z.of_N cap <= 65535 -> kind <> 0 ->
    (forall pv, hp None pv -> pv = 0) ->
    (forall slot e o, fst (hgetD kind (snd (choiceD 3 d))) = Some (slot, e) -> h_p e = Some o ->
        pword slot (mv_h c) <> 0 /\ h_n e = zlength (zobj_bytes o) /\ hsrc = to_bytes (zobj_bytes o)) ->
    to_bytes (fst (stageDf cap kind d)) = fst (stage_res c (to_bytes (d_prog d)) (Z.of_N cap) kind hsrc)
    /\ REL (snd (stageDf cap kind d)) (snd (stage_res c (to_bytes (d_prog d)) (Z.of_N cap) kind hsrc))
    /\ vm_wf (snd (stageDf cap kind d)) /\ dkeep d (snd (stageDf cap kind d)).
  Proof.
    intros cap kind d c hsrc R WF HC KNZ HPN HIT.
    unfold stageDf, stage_res. unfold choiceD in *.
    pose proof (u8_sim hp PAY CFG d c R WF) as (A & R1 & W1 & K1). destruct (u8D d) as [b d1]. cbn [fst snd] in *.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A in BR. rewrite <- A.
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    change (3 =? 0)%N with false. cbn [andb].
    replace (kind =? 0) with false by (symmetry; apply Z.eqb_neq; exact KNZ). cbn [negb andb].
    pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as M3.
    assert (EM : (Z.to_N b mod 3)%N = Z.to_N (b mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
    rewrite EM in *.
    destruct (Z.eq_dec (b mod 3) 1) as [P1|N1].
    { rewrite P1 in *. cbn [Z.to_N N.eqb Pos.eqb Z.eqb].
      pose proof (take_sim cap d1 _ R1 W1 HC) as (T1 & T2 & T3 & T4). rewrite EPG in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| exact T4]]. }
    destruct (Z.eq_dec (b mod 3) 2) as [P2|N2].
    { rewrite P2 in *. cbn [Z.to_N N.eqb Pos.eqb Z.eqb].
      pose proof (fillpath_sim cap d1 _ R1 W1 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| exact T4]]. }
    assert (P0 : b mod 3 = 0) by lia. rewrite P0 in *. cbn [Z.to_N N.eqb Z.eqb andb negb].
    pose proof (hget_sim hp PAY CFG kind d1 _ R1 W1) as HG. rewrite EPG in HG.
    destruct (hgetD kind d1) as [g d2] eqn:EG. cbn [fst snd] in *. destruct HG as (R2 & W2 & K2 & HG).
    assert (EPG2 : d_prog d2 = d_prog d) by (destruct K2 as [? _]; congruence).
    destruct g as [[slot e]|].
    - destruct HG as (Ee & SLT & HK & p & HRES & Hp & Pr & PW). rewrite HRES.
      destruct (h_p e) as [o|] eqn:EO.
      + destruct (HIT slot e o eq_refl EO) as (PNZ & EN & EH). vmcbn_in PW. rewrite <- PW in PNZ.
        replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; exact PNZ). cbn [fst snd].
        split. { rewrite EH, EN. unfold zfirstn, to_bytes. rewrite firstn_map. f_equal. f_equal. unfold zlength.
                 destruct (Z.ltb_spec (Z.of_N cap) (Z.of_nat (length (zobj_bytes o)))); lia. }
        split; [exact R2|]. split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]].
      + rewrite (HPN p Hp). cbn [Z.eqb fst snd].
        pose proof (fillpath_sim cap d2 _ R2 W2 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG2 in *.
        split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| exact T4]]].
    - rewrite HG. cbn [fst snd].
      pose proof (fillpath_sim cap d2 _ R2 W2 HC) as (T1 & T2 & T3 & T4). cbv zeta in T1, T2, T3, T4. rewrite EPG2 in *.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3| eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| exact T4]]].
  Qed.
End Sim.

 
Implicit Types (d : DS).
Lemma upd_pr_prog : forall d p r, d_prog (upd_pr d p r) = d_prog d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_h : forall d p r, d_h (upd_pr d p r) = d_h d. Proof. intros; destruct d; reflexivity. Qed.
Lemma sd_pc_upd : forall d p r p', sd_pc (upd_pr d p r) p' = upd_pr d p' r. Proof. intros; destruct d; reflexivity. Qed.

Lemma upd_pr_same : forall d p r,
  d_arena (upd_pr d p r) = d_arena d /\ d_h (upd_pr d p r) = d_h d /\ d_t (upd_pr d p r) = d_t d /\ d_blocks (upd_pr d p r) = d_blocks d
  /\ d_prog (upd_pr d p r) = d_prog d /\ d_cfg (upd_pr d p r) = d_cfg d /\ d_sched32 (upd_pr d p r) = d_sched32 d
  /\ d_alloc_n (upd_pr d p r) = d_alloc_n d /\ d_terse (upd_pr d p r) = d_terse d /\ d_out_written (upd_pr d p r) = d_out_written d
  /\ d_out_bytes (upd_pr d p r) = d_out_bytes d /\ d_fe (upd_pr d p r) = d_fe d /\ d_live (upd_pr d p r) = d_live d
  /\ d_digest (upd_pr d p r) = d_digest d /\ d_out (upd_pr d p r) = d_out d.
Proof. intros; destruct d; repeat split; reflexivity. Qed.
Lemma boundedD_prstep : forall cap d, prstep d (snd (boundedD cap d)).
Proof. intros cap d. unfold boundedD. pose proof (u16D_prstep d) as A. destruct (u16D d) as [x d1]. exact A. Qed.
Lemma takeD_prstep : forall cap d, prstep d (snd (takeD cap d)).
Proof.
  intros cap d. unfold takeD. pose proof (boundedD_prstep cap d) as (p1 & r1 & E1 & B1 & R1). destruct (boundedD cap d) as [want d1]. cbn [snd] in *.
  subst d1. rewrite ?upd_pr_pc, ?upd_pr_fe, ?upd_pr_prog, ?sd_pc_upd.
  match goal with |- prstep d (upd_pr _ (p1 + ?ww) _) => set (w := ww) end.
  assert (HW : 0 <= w /\ p1 + w <= Z.max p1 (d_fe d)).
  { subst w. destruct (Z.ltb_spec (d_fe d - p1) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d - p1) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia. }
  exists (p1 + w), r1. split; [reflexivity|]. split; [lia| rewrite ?upd_pr_rng in R1; exact R1].
Qed.
Lemma stageDf_prstep : forall cap kind d, prstep d (snd (stageDf cap kind d)).
Proof.
  intros cap kind d. unfold stageDf.
  pose proof (choiceD_prstep 3 d) as A. destruct (choiceD 3 d) as [pick d1]. cbn [snd] in A.
  assert (TL : forall d2, prstep d d2 ->
    prstep d (snd (if (pick =? 1)%N then takeD cap d2 else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3))).
  { intros d2 B. destruct (pick =? 1)%N; [eapply prstep_trans; [exact B| apply takeD_prstep]|].
    pose proof (boundedD_prstep cap d2) as C. destruct (boundedD cap d2) as [n d3]. cbn [snd] in C.
    destruct (n =? 0)%N; cbn [snd]; [eapply prstep_trans; [exact B| exact C]|].
    eapply prstep_trans; [exact B| eapply prstep_trans; [exact C| apply fillD_prstep]]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool.
  - pose proof (hgetD_prstep kind d1) as B. destruct (hgetD kind d1) as [g d2]. cbn [snd] in B.
    assert (B' : prstep d d2) by (eapply prstep_trans; [exact A| exact B]).
    destruct g as [[slot e]|]; [destruct (h_p e) as [o|]; cbn [snd]; [exact B'| apply TL; exact B']| apply TL; exact B'].
  - cbn [snd]. apply TL. exact A.
Qed.

 
Lemma zslice_bytes : forall lo hi l, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok l -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (zslice lo hi l).
Proof. intros lo hi l H. unfold zslice. apply bytes_ok_firstn. apply bytes_ok_skipn. exact H. Qed.

Lemma takeD_bytes : forall cap d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (takeD cap d)).
Proof.
  intros cap d H. unfold takeD. pose proof (boundedD_prstep cap d) as (p & r & E & _). destruct (boundedD cap d) as [w d1]. cbn [fst snd] in *.
  subst d1. rewrite upd_pr_prog. apply zslice_bytes. exact H.
Qed.
Lemma fillD_bytes : forall n d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (fillD n d)).
Proof. intros n d. unfold fillD. destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x] eqn:E. cbn [fst].
  pose proof (fill_bytes_ok (N.to_nat n) (d_rng d) [] bytes_ok_nil) as B. rewrite E in B. exact B. Qed.

Lemma stageDf_bytes : forall cap kind d, dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (stageDf cap kind d)).
Proof.
  intros cap kind d DI. pose proof (vw_prog _ (di_wf _ DI)) as PB. pose proof (di_bytes _ DI) as HB. unfold stageDf.
  pose proof (choiceD_prstep 3 d) as (p0 & r0 & E0 & _). destruct (choiceD 3 d) as [pick d1]. cbn [snd] in E0.
  assert (PB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d1)) by (rewrite E0, upd_pr_prog; exact PB).
  assert (TL : forall d2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d2) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst (if (pick =? 1)%N then takeD cap d2 else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3))).
  { intros d2 PB2. destruct (pick =? 1)%N; [apply takeD_bytes; exact PB2|].
    destruct (boundedD cap d2) as [n d3]. destruct (n =? 0)%N; cbn [fst]; [apply bytes_ok_nil| apply fillD_bytes]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool; [| apply TL; exact PB1].
  pose proof (hgetD_prstep kind d1) as (p2 & r2 & E2 & _).
  unfold hgetD in E2 |- *. destruct (choiceD (DSL_HANDLES Lz) d1) as [start d1'] eqn:EC. cbn [fst snd] in E2 |- *.
  pose proof (choiceD_prstep (DSL_HANDLES Lz) d1) as (p3 & r3 & E3 & _). rewrite EC in E3. cbn [snd] in E3.
  assert (EH : d_h d1' = d_h d) by (rewrite E3, upd_pr_h, E0, upd_pr_h; reflexivity).
  assert (PB1' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (d_prog d1')) by (rewrite E3, upd_pr_prog; exact PB1).
  destruct (hscan Lz _ 0 start kind (d_h d1')) as [slot|]; cbn [fst snd]; [| apply TL; exact PB1'].
  destruct (h_p (nthN slot (d_h d1') h_empty)) as [o|] eqn:EO; cbn [fst]; [| apply TL; exact PB1'].
  unfold zfirstn. apply bytes_ok_firstn. rewrite EH in EO.
  rewrite nthN_nth in EO. destruct (nth_in_or_default (N.to_nat slot) (d_h d) h_empty) as [HIN|HE]; [| rewrite HE in EO; discriminate EO].
  pose proof (proj1 (Forall_forall _ _) HB _ HIN) as HO. unfold hbytes_ok in HO. rewrite EO in HO.
  destruct o; cbn [DslZlibS.zobj_bytes]; try apply bytes_ok_nil; apply HO; [left| right]; reflexivity.
Qed.

 
Section Hit.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsS m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).

   
  Lemma stage_hit_sim : forall (st : PState) m (d : DS) c LA LBL PAY CFG kind,
    (kind = K_RAW \/ kind = K_ZBUF) ->
    librep m d (pws c) LA LBL -> vm_rel hp PAY CFG d c -> vm_wf d -> RHEAP st LA m \/ (forall p A t, In (p, A, t) (lib_arena LA) -> 0 < A) ->
    forall slot e o, fst (hgetD kind (snd (choiceD 3 d))) = Some (slot, e) -> h_p e = Some o ->
      pword slot (mv_h c) <> 0 /\ h_n e = zlength (zobj_bytes o) /\ hsrc_of kind d = to_bytes (zobj_bytes o).
  Proof.
    intros st m d c LA LBL PAY CFG kind HK LR REL WF APOS slot e o HG EO.
    destruct (stage_hit librep hp LR_BYTES LR_KINDS m d c LA LBL PAY CFG kind HK LR REL WF slot e o HG EO) as (bs & p & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HS).
    rewrite Eb. split; [| split; [exact EN| exact HS]].
    rewrite EA. destruct APOS as [HP|POS].
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_lib_arena _ _ INA)) as (R1 & _). cbn in R1. Lia.lia.
    - pose proof (POS _ _ _ INA). Lia.lia.
  Qed.
End Hit.

 

 
Lemma stage_same_arena : forall v payload cap kind hsrc,
  mv_arena (snd (stage_res v payload cap kind hsrc)) = mv_arena v.
Proof.
  intros v payload cap kind hsrc. unfold stage_res, take_src, fill_src, take_vmc.
  destruct (u8_val v payload mod 3 =? 1); [cbn; reflexivity|].
  destruct (u8_val v payload mod 3 =? 2). { destruct (_ =? 0); cbn; reflexivity. }
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|].
  - destruct (p =? 0); [destruct (_ =? 0); cbn; reflexivity| cbn; reflexivity].
  - destruct (_ =? 0); cbn; reflexivity.
Qed.
