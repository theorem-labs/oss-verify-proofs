(*                      (piece            for       ,             /    ): the r2 twin                         of the 11-15 w2                     (md5             ): the 11-15 text, ONLY the import lines 27-28 changed to the r2 vocabulary (            ,                , the        twins,             ; PA_sites and PA_note dropped: no name of theirs is used here,              ). Same module and lemma names. Needs the r2 twins of PA_mut (u16_val, u16_sim, hget_sim, hget_res, pword, stage_hit, the prstep lemmas), P_take (take_w, take_vmc) and P_stage (fill_src, take_src, stage_res). *)
(* mmap-port             the relation-level and image-free pieces of plain arm 26 (checksum), extracted with their closure from the U files H_u16, H_take, H_hget, H_fill, H_bounded, H_stage, A26_sim, A26_model, A26_agree, A26_calls, A_lib, A26_head, A26 (                        ) and ported (                 ); generator                        The image-free copies are candidates for the image-free model module. NEW. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of PA_a26.sub.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_u16_u64 P_mut_lib PA_fr_lib PA_lib PA_minv PA_model PA_mut P_take P_stage.   (* 11-15: also PA_sites PA_note, whose names this file does not use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.


(* ---- from H_bounded.v (md5         ) ---- *)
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

(* ---- from H_stage.v (md5         ) ---- *)

(* ---- from A26_sim.v (md5         ) ---- *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Sim.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

  Lemma bounded_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d ->
    Z.of_N (fst (boundedD cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
    /\ REL (snd (boundedD cap d)) (set_pc c (u16_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (boundedD cap d)) /\ dkeep d (snd (boundedD cap d)).
  Proof.
    intros cap d c R WF. unfold boundedD, bounded_val, cap_clamp.
    pose proof (u16_sim hp PAY CFG d c R WF) as (A & R1 & W1 & K1). destruct (u16D d) as [x d1]. cbn [fst snd] in *. subst x.
    pose proof (vw_cur _ WF) as CUR. pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (u16_bounds (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c) ltac:(rewrite E3, E5; lia)) as [B _]. fold (u16_val c (to_bytes (d_prog d))) in B.
    split; [| split; [exact R1| split; [exact W1| exact K1]]].
    unfold DSL_BUF_MAX. change (DslState.DSL_BUF_MAX Lz) with 65536%N.
    destruct (N.ltb_spec 65536 cap); [replace (65536 <? Z.of_N cap) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (65536 <? Z.of_N cap) with false by (symmetry; apply Z.ltb_ge; lia)];
      rewrite N2Z.inj_mod, Z2N.id, ?N2Z.inj_add by lia; cbn [Z.of_N]; reflexivity.
  Qed.

  (** the filler path of stage_bytes: bounded then (n = 0 ? nothing : fill n) = H_stage's [fill_src] *)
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

  (** the literal path: dsl_take = H_stage's [take_src] *)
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

  (** stage_bytes: gs's [stageDf] vs H_stage's [stage_res].  The handle hit's CONTENT enters both sides: the D side reads
      [zobj_bytes o] of the slot's payload, the machine side the caller's [hsrc]; hypothesis [HIT] ties them (the arm walk gets it
      from arm_machU's lr_bytes / lr_hp_none at the slot the scan hits). *)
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

(* ---- from A26_model.v (md5         ) ---- *)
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

(** the staged input is a list of BYTES (program slice / fill bytes / a K_RAW-K_ZBUF object's bytes by [dinv]'s di_bytes) *)
Lemma zslice_bytes : forall lo hi l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (zslice lo hi l).
Proof. intros lo hi l H. unfold zslice. apply bytes_ok_firstn. apply bytes_ok_skipn. exact H. Qed.

Lemma takeD_bytes : forall cap d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (d_prog d) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (fst (takeD cap d)).
Proof.
  intros cap d H. unfold takeD. pose proof (boundedD_prstep cap d) as (p & r & E & _). destruct (boundedD cap d) as [w d1]. cbn [fst snd] in *.
  subst d1. rewrite upd_pr_prog. apply zslice_bytes. exact H.
Qed.
Lemma fillD_bytes : forall n d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (fst (fillD n d)).
Proof. intros n d. unfold fillD. destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x] eqn:E. cbn [fst].
  pose proof (fill_bytes_ok (N.to_nat n) (d_rng d) [] bytes_ok_nil) as B. rewrite E in B. exact B. Qed.

Lemma stageDf_bytes : forall cap kind d, dinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (fst (stageDf cap kind d)).
Proof.
  intros cap kind d DI. pose proof (vw_prog _ (di_wf _ DI)) as PB. pose proof (di_bytes _ DI) as HB. unfold stageDf.
  pose proof (choiceD_prstep 3 d) as (p0 & r0 & E0 & _). destruct (choiceD 3 d) as [pick d1]. cbn [snd] in E0. 
  assert (PB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (d_prog d1)) by (rewrite E0, upd_pr_prog; exact PB).
  assert (TL : forall d2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (d_prog d2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (fst (if (pick =? 1)%N then takeD cap d2 else let '(n, d3) := boundedD cap d2 in if (n =? 0)%N then ([], d3) else fillD n d3))).
  { intros d2 PB2. destruct (pick =? 1)%N; [apply takeD_bytes; exact PB2|].
    destruct (boundedD cap d2) as [n d3]. destruct (n =? 0)%N; cbn [fst]; [apply bytes_ok_nil| apply fillD_bytes]. }
  destruct ((pick =? 0)%N && negb (kind =? 0))%bool; [| apply TL; exact PB1].
  pose proof (hgetD_prstep kind d1) as (p2 & r2 & E2 & _).
  unfold hgetD in E2 |- *. destruct (choiceD (DSL_HANDLES Lz) d1) as [start d1'] eqn:EC. cbn [fst snd] in E2 |- *.
  pose proof (choiceD_prstep (DSL_HANDLES Lz) d1) as (p3 & r3 & E3 & _). rewrite EC in E3. cbn [snd] in E3.
  assert (EH : d_h d1' = d_h d) by (rewrite E3, upd_pr_h, E0, upd_pr_h; reflexivity).
  assert (PB1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (d_prog d1')) by (rewrite E3, upd_pr_prog; exact PB1).
  destruct (hscan Lz _ 0 start kind (d_h d1')) as [slot|]; cbn [fst snd]; [| apply TL; exact PB1'].
  destruct (h_p (nthN slot (d_h d1') h_empty)) as [o|] eqn:EO; cbn [fst]; [| apply TL; exact PB1'].
  unfold zfirstn. apply bytes_ok_firstn. rewrite EH in EO.
  rewrite nthN_nth in EO. destruct (nth_in_or_default (N.to_nat slot) (d_h d) h_empty) as [HIN|HE]; [| rewrite HE in EO; discriminate EO].
  pose proof (proj1 (Forall_forall _ _) HB _ HIN) as HO. unfold hbytes_ok in HO. rewrite EO in HO.
  destruct o; cbn [DslZlib.zobj_bytes]; try apply bytes_ok_nil; apply HO; [left| right]; reflexivity.
Qed.

Lemma vnote_d_pcfe : forall fold l d, d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_out_bytes (vnote_d fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

(* ===================================================================== *)
(** ** The path of opD_checksum from [d0]                                *)
(* ===================================================================== *)
Section Path.
  Variable d0 : DS.
  Definition st26 : list Z * DS := stageDf 8192%N 1 d0.
  Definition inb26 : list Z := fst st26.
  Definition d26a : DS := snd st26.
  Definition bd26 : N * DS := boundedD (lengthN inb26) d26a.
  Definition d26b : DS := snd bd26.
  Lemma path26_b : prstep d0 d26b.
  Proof. unfold d26b, bd26, d26a, st26. eapply prstep_trans; [apply stageDf_prstep| apply boundedD_prstep]. Qed.

  (** the same over ANY three lines below the clip (what the walk uses: no line text in the statement, so the kernel never compares
      two spellings of the fourteen values) *)
  Lemma path26_mf_lines : forall (l1 l2 l3 : list Z), zlength l1 <= 239 -> zlength l2 <= 239 -> zlength l3 <= 239 -> d_pc d0 <= d_fe d0 ->
    mf 3 d0 (vnote_d true l3 (vnote_d true l2 (vnote_d true l1 d26b))).
  Proof.
    intros l1 l2 l3 L1 L2 L3 LE.
    pose proof path26_b as PB. pose proof (prstep_mf _ _ PB LE) as M0.
    destruct PB as (p & r & EB & B & R).
    assert (LEb : d_pc d26b <= d_fe d26b) by (rewrite EB, upd_pr_pc, upd_pr_fe; lia).
    pose proof (vnote_d_mf true l1 d26b L1 LEb) as M1. pose proof (vnote_d_pcfe true l1 d26b) as (P1 & F1 & _).
    assert (LEc : d_pc (vnote_d true l1 d26b) <= d_fe (vnote_d true l1 d26b)) by (rewrite P1, F1; exact LEb).
    pose proof (vnote_d_mf true l2 _ L2 LEc) as M2. pose proof (vnote_d_pcfe true l2 (vnote_d true l1 d26b)) as (P2 & F2 & _).
    assert (LEd : d_pc (vnote_d true l2 (vnote_d true l1 d26b)) <= d_fe (vnote_d true l2 (vnote_d true l1 d26b))) by (rewrite P2, F2; exact LEc).
    pose proof (vnote_d_mf true l3 _ L3 LEd) as M3.
    replace 3 with (((0 + 1) + 1) + 1) by reflexivity.
    eapply mf_trans; [| exact M3| lia| lia]. eapply mf_trans; [| exact M2| lia| lia]. eapply mf_trans; [exact M0| exact M1| lia| lia].
  Qed.
  Lemma path26_arm_frame_lines : forall (l1 l2 l3 : list Z), zlength l1 <= 239 -> zlength l2 <= 239 -> zlength l3 <= 239 -> d_pc d0 <= d_fe d0 ->
    arm_frame d0 (vnote_d true l3 (vnote_d true l2 (vnote_d true l1 d26b))).
  Proof. intros l1 l2 l3 L1 L2 L3 LE. eapply mf_arm_frame; [apply path26_mf_lines; assumption| cbv; discriminate]. Qed.
  Lemma path26_dinv_lines : forall (l1 l2 l3 : list Z), zlength l1 <= 239 -> zlength l2 <= 239 -> zlength l3 <= 239 ->
    dinv d0 -> arm_room d0 -> dinv (vnote_d true l3 (vnote_d true l2 (vnote_d true l1 d26b))).
  Proof.
    intros l1 l2 l3 L1 L2 L3 DI (LE & _ & OB). unfold ARM_OUT_MAX, ARM_NOTES_MAX in OB.
    pose proof path26_b as PB. pose proof (prstep_dinv _ _ PB LE DI) as D0. pose proof (prstep_mf _ _ PB LE) as M0.
    assert (OB0 : d_out_bytes d26b = d_out_bytes d0) by (destruct M0; lia).
    pose proof (vnote_d_pcfe true l1 d26b) as (_ & _ & O1). pose proof (vnote_d_pcfe true l2 (vnote_d true l1 d26b)) as (_ & _ & O2).
    assert (Z1 : 0 <= zlength l1) by (unfold zlength; lia). assert (Z2 : 0 <= zlength l2) by (unfold zlength; lia).
    apply vnote_d_dinv; [exact L3| rewrite O2, O1, OB0; lia|].
    apply vnote_d_dinv; [exact L2| rewrite O1, OB0; lia|].
    apply vnote_d_dinv; [exact L1| rewrite OB0; lia| exact D0].
  Qed.
End Path.

(* ---- from A26_agree.v (md5         ) ---- *)

(** the word identity, on plain integers *)
Definition agree3 (a c ac cc cg : Z) : bool := ((a =? ac) && (c =? cc) && (c =? cg))%bool.

(* ---- from A26_calls.v (md5         ) ---- *)

Section Calls.
  Variables (sp lo pin vA n : Z) (staged junk : list byte) (cut : Z).
  #[local] Notation inb := (map bv_unsigned staged).
  Hypothesis NB : n <= 8192.
  Hypothesis CUT : 0 <= cut <= n.

  (** bytes lists of [bv_unsigned] are [bytes] *)
  Lemma bytes_map_unsigned : forall (l : list byte), bytes (map bv_unsigned l).
  Proof. intros l. unfold bytes. apply Forall_map. apply Forall_forall. intros b _. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. Qed.

  (** the values the segment computes (cks models over the staged bytes) *)
  Definition vA26_a  : Z := adler32_z_model 1 inb.
  Definition vA26_c  : Z := crc32_z_model pin 0 inb.
  Definition vA26_a1 : Z := adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged)).
  Definition vA26_a2 : Z := adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged)).
  Definition vA26_c1 : Z := crc32_z_model pin 0 (map bv_unsigned (firstn (Z.to_nat cut) staged)).
  Definition vA26_c2 : Z := crc32_z_model (pin + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) staged)).
  Definition vA26_ac : Z := adler32_combine_model vA26_a1 vA26_a2 (n - cut).
  (* NO definitions for the combine values: a folded name next to its unfolded body makes unification explore x2nmodp's
     64 rounds (see the lessons in pf's notes); they travel as variables with equations *)

  Lemma vA26_ranges : 0 <= vA26_a < 2^32 /\ 0 <= vA26_c < 2^32 /\ 0 <= vA26_a1 < 2^32 /\ 0 <= vA26_a2 < 2^32
    /\ 0 <= vA26_c1 < 2^32 /\ 0 <= vA26_c2 < 2^32 /\ 0 <= crc32_combine_gen (n - cut) < 2^32 /\ crc32_combine_gen (n - cut) mod 2^32 <> 0.
  Proof.
    unfold vA26_a, vA26_c, vA26_a1, vA26_a2, vA26_c1, vA26_c2, crc32_combine_gen, crc32_combine_gen64.
    (* zlib 1.4 (      ): crc32_combine_gen64 answers 0 for a negative length; n - cut is not negative *)
    try replace (n - cut <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    pose proof (bytes_map_unsigned staged) as B.
    pose proof (bytes_map_unsigned (firstn (Z.to_nat cut) staged)) as B1. pose proof (bytes_map_unsigned (skipn (Z.to_nat cut) staged)) as B2.
    repeat split; try (apply adler32_z_model_range; assumption); try (apply crc32_z_model_range; assumption); try apply x2nmodp_range_any.
    apply x2nmodp_nz_mod; [lia|]. change (2 ^ (32 - 3)) with 536870912. lia.
  Qed.
End Calls.

(* ---- from A_lib.v (md5         ) ---- *)

(* ===================================================================== *)
(** ** the K_RAW / K_ZBUF handle a stage scan hits                       *)
(* ===================================================================== *)
Section Hit.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocBlocks.block -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc.MallocBlocks.block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).

  (** the [HIT] premise of A26_sim.stage_sim *)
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

(* ---- from A26_head.v (md5         ) ---- *)

(** stage_bytes leaves V's arena head alone (as everything but pc / rng) *)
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

(* ---- from A26.v (md5         ) ---- *)
Open Scope dmd_scope.

(* ===================================================================== *)
(** ** opD_checksum with its tail factored over the twelve values          *)
(* ===================================================================== *)
Section Split.
  Context {St ptr : Type}.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).

  Definition tail26 (nz cut a az c cz a1 a2 c1 c2 ac cc gen cg : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD St ptr DslZlib.zt DslZlib.zobj Z :=
    let agree := ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool in
    (note (s"checksum n=" ++ udecZ nz ++ s" cut=" ++ udecZ cut ++ s" adler=" ++ DslZlib.hex8 a ++ s" crc=" ++ DslZlib.hex8 c
           ++ s" agree=" ++ sdecZ (if agree then 1 else 0) ++ nl) ;;;
     note (s"  adler_z=" ++ DslZlib.hex8 az ++ s" a1=" ++ DslZlib.hex8 a1 ++ s" a2=" ++ DslZlib.hex8 a2 ++ s" comb=" ++ DslZlib.hex8 ac ++ nl) ;;;
     note (s"  crc_z=" ++ DslZlib.hex8 cz ++ s" c1=" ++ DslZlib.hex8 c1 ++ s" c2=" ++ DslZlib.hex8 c2 ++ s" comb=" ++ DslZlib.hex8 cc
           ++ s" gen=" ++ DslZlib.hex8 gen ++ s" op=" ++ DslZlib.hex8 cg ++ nl) ;;;
     retD DSL_OK).

  Lemma opD_checksum_split :
    opD_checksum (ptr:=ptr) get_so set_so
    = (t <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget ;;
       if negb (zt_in_ok t) then retD DSL_SKIP
       else
         inb <- stageD SC_IN K_RAW ;;
         ct <- DslPrimD.dsl_bounded Lz (lengthN inb) ;;
         tail26 (Z.of_N (lengthN inb)) (Z.of_N ct)
                (adler32_m (adler32_m 0 None) (Some inb)) (adler32_m (adler32_m 0 None) (Some inb))
                (crc32_m (crc32_m 0 None) (Some inb)) (crc32_m (crc32_m 0 None) (Some inb))
                (adler32_m (adler32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (adler32_m (adler32_m 0 None) (Some (zskipn (Z.of_N ct) inb)))
                (crc32_m (crc32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (crc32_m (crc32_m 0 None) (Some (zskipn (Z.of_N ct) inb)))
                (adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (adler32_m (adler32_m 0 None) (Some (zskipn (Z.of_N ct) inb))) (Z.of_N (lengthN inb) - Z.of_N ct))
                (crc32_combine_m (crc32_m (crc32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (crc32_m (crc32_m 0 None) (Some (zskipn (Z.of_N ct) inb))) (Z.of_N (lengthN inb) - Z.of_N ct))
                (crc32_combine_gen_m (Z.of_N (lengthN inb) - Z.of_N ct))
                (crc32_combine_op_m (crc32_m (crc32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (crc32_m (crc32_m 0 None) (Some (zskipn (Z.of_N ct) inb)))
                                    (crc32_combine_gen_m (Z.of_N (lengthN inb) - Z.of_N ct)))).
  Proof. reflexivity. Qed.
End Split.

(* ===================================================================== *)
(** ** the machine values (cks models over the staged bytes) are the zmodel values *)
(* ===================================================================== *)
Lemma to_bytes_unsigned : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.
Lemma bytes_of_ok : forall l, Forall (fun b => 0 <= b < 256) l -> bytes l.
Proof. intros l FB. exact FB. Qed.

Lemma adler26_agree : forall l, Forall (fun b => 0 <= b < 256) l -> adler32_z_model 1 l = adler32_m (adler32_m 0 None) (Some l).
Proof. intros l FB. cbn [adler32_m]. apply adler32_z_agree; [apply adler_ok_1| exact FB]. Qed.
Lemma crc26_agree : forall adr l, Forall (fun b => 0 <= b < 256) l -> crc32_z_model adr 0 l = crc32_m (crc32_m 0 None) (Some l).
Proof. intros adr l FB. cbn [crc32_m]. rewrite (crc32_m_agree adr 0 l FB). reflexivity. Qed.

(* ===================================================================== *)
(** ** line lengths / bytes                                              *)
(* ===================================================================== *)
Lemma hexdigits_aux_length : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [Lia.lia|]. destruct (v =? 0); [Lia.lia|]. etransitivity; [apply IH|]. cbn. Lia.lia. Qed.
Lemma hex8_length : forall v, (1 <= length (DslZlib.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length 20 v []) as L. cbn [length Nat.add] in L. Lia.lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall f v acc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok acc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma bytes_ok_hex8 : forall v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.bytes_ok (DslZlib.hex8 v).
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. Lia.lia.
Qed.
#[local] Hint Resolve bytes_ok_hex8 : bytes.
Ltac line_bytes := unfold nl; repeat first [apply bytes_ok_hex8| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                                            | apply bytes_ok_app| apply bytes_ok_cons; [Lia.lia|]].
Ltac line_len :=
  unfold zlength, nl; cbv delta [DslBytes.byte];
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  | |- context [sdecZ ?v] =>
      let X := fresh "L" in pose proof (sdecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (sdecZ v); intros
  | |- context [DslZlib.hex8 ?v] =>
      let X := fresh "L" in pose proof (hex8_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (DslZlib.hex8 v); intros
  end;
  repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; Lia.lia.
