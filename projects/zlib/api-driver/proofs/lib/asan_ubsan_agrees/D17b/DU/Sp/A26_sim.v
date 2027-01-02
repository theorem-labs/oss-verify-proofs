(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_bounded. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fill. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hget. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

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

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the D-fields an arm's staging steps never touch (what minv_reframe asks to be equal) *)
Definition dkeep (d d' : DS) : Prop :=
  d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_fe d' = d_fe d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_arena d' = d_arena d
  /\ d_blocks d' = d_blocks d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_out_bytes d' = d_out_bytes d
  /\ d_out_written d' = d_out_written d /\ d_digest d' = d_digest d /\ d_terse d' = d_terse d.
Lemma dkeep_refl : forall d, dkeep d d. Proof. intros d. repeat split; reflexivity. Qed.
Lemma dkeep_trans : forall d1 d2 d3, dkeep d1 d2 -> dkeep d2 d3 -> dkeep d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeep in *. intuition congruence. Qed.

Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

(** the address word of V's handle triple [slot] (= [nthN slot (ArmStmtP.pws c) 0] for cs = mv_h c) *)
Definition pword (slot : N) (cs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) cs (0, 0, 0))).

Section Sim.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

  Lemma u8_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d)) /\ REL (snd (u8D d)) (set_pc c (u8_pc c)) /\ vm_wf (snd (u8D d)) /\ dkeep d (snd (u8D d)).
  Proof.
    intros d c R WF. pose proof R as (E1 & E2 & E3 & E4 & E5 & Erest). pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    unfold u8D, u8_val, u8_pc. rewrite E3, E5.
    destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      split; [reflexivity|]. split; [vm_rel_from R| split; [exact WF| apply dkeep_refl]].
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|].
      split; [vm_rel_from R|]. split; [| repeat split; reflexivity].
      destruct WF; constructor; dvcbn; try assumption. lia.
  Qed.

  (** two u8 steps = the u16 pair (machine side) *)
  Lemma u16_two_u8 : forall c P,
    u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P /\ u16_pc c P = u8_pc (set_pc c (u8_pc c)).
  Proof.
    intros c P. unfold u16_val, u16_pc, u16_fun. rewrite !(u8_val_obyte _ P), !(u8_pc_obyte _ P). vmcbn.
    destruct (obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.

  Lemma u16_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u16D d) = u16_val c (to_bytes (d_prog d)) /\ REL (snd (u16D d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (u16D d)) /\ dkeep d (snd (u16D d)).
  Proof.
    intros d c R WF. unfold u16D.
    pose proof (u8_sim d c R WF) as (A1 & R1 & W1 & K1). destruct (u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (u8_sim d1 _ R1 W1) as (A2 & R2 & W2 & K2). destruct (u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|]. split; [| split; [exact W2| eapply dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. replace (set_pc c (u8_pc (set_pc c (u8_pc c)))) with (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) by reflexivity.
    exact R2.
  Qed.

  Lemma bounded_sim : forall (cap : N) (d : DS) c, REL d c -> vm_wf d ->
    Z.of_N (fst (boundedD cap d)) = bounded_val c (to_bytes (d_prog d)) (Z.of_N cap)
    /\ REL (snd (boundedD cap d)) (set_pc c (u16_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (boundedD cap d)) /\ dkeep d (snd (boundedD cap d)).
  Proof.
    intros cap d c R WF. unfold boundedD, bounded_val, cap_clamp.
    pose proof (u16_sim d c R WF) as (A & R1 & W1 & K1). destruct (u16D d) as [x d1]. cbn [fst snd] in *. subst x.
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

  (** the handle scan: H_hget's [hget_scan] over V's triples vs the kit's [hscan] over the D handles *)
  Lemma hscan_sim : forall (k : nat) (i : N) (b kind : Z) (hs : list (handle DslZlib.zobj)) (cs : list (Z * Z * Z)),
    hs_rel hp hs cs -> length hs = 16%nat -> 0 <= b ->
    match hscan Lz k i (Z.to_N b mod 16)%N kind hs with
    | Some slot => exists p, hget_scan cs (b + Z.of_N i) k kind = Some (kind, p, h_n (nthN slot hs h_empty))
                             /\ hp (h_p (nthN slot hs h_empty)) p /\ 0 <= p < 2^64 /\ (slot < 16)%N
                             /\ p = pword slot cs /\ h_kind (nthN slot hs h_empty) = kind
    | None => hget_scan cs (b + Z.of_N i) k kind = None
    end.
  Proof.
    induction k as [|k IH]; intros i b kind hs cs HR LEN B0; cbn [hscan hget_scan]; [reflexivity|].
    change (DslState.DSL_HANDLES Lz) with 16%N.
    pose proof (hs_rel_length hp hs cs HR) as LC.
    set (slot := ((Z.to_N b mod 16 + i) mod 16)%N).
    assert (SLT : (slot < 16)%N) by (subst slot; apply N.mod_upper_bound; lia).
    assert (ES : Z.to_nat ((b + Z.of_N i) mod 16) = N.to_nat slot).
    { subst slot.
      replace (N.to_nat ((Z.to_N b mod 16 + i) mod 16)) with (Z.to_nat (Z.of_N ((Z.to_N b mod 16 + i) mod 16)%N)) by lia.
      f_equal. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, Z2N.id by lia. cbn [Z.of_N].
      rewrite Zplus_mod_idemp_l. reflexivity. }
    rewrite ES.
    destruct (nth_error cs (N.to_nat slot)) as [[[k0 p0] n0]|] eqn:E.
    2:{ exfalso. apply nth_error_None in E. lia. }
    pose proof (hs_rel_nth hp hs cs (N.to_nat slot) h_empty (0, 0, 0) HR ltac:(lia)) as HRn.
    rewrite (nth_error_nth _ _ _ E) in HRn. rewrite <- nthN_nth in HRn. destruct HRn as (Hk & Hp & Pr & Hn).
    subst k0 n0.
    destruct (Z.eqb_spec (h_kind (nthN slot hs h_empty)) kind) as [EK|NK].
    - rewrite EK. exists p0. split; [reflexivity|]. split; [exact Hp|]. split; [exact Pr|]. split; [exact SLT|].
      split; [| reflexivity]. unfold pword. rewrite (nth_error_nth _ _ _ E). reflexivity.
    - replace (b + Z.of_N i + 1) with (b + Z.of_N (N.succ i)) by lia. apply IH; assumption.
  Qed.

  Lemma hget_sim : forall (kind : Z) (d : DS) c, REL d c -> vm_wf d ->
    let '(g, d1) := hgetD kind d in
    REL d1 (set_pc c (u8_pc c)) /\ vm_wf d1 /\ dkeep d d1
    /\ match g with
       | Some (slot, e) => e = nthN slot (d_h d) h_empty /\ (slot < 16)%N /\ h_kind e = kind /\
                          exists p, hget_res c (to_bytes (d_prog d)) kind = Some (kind, p, h_n e) /\ hp (h_p e) p /\ 0 <= p < 2^64
                                    /\ p = pword slot (mv_h c)
       | None => hget_res c (to_bytes (d_prog d)) kind = None
       end.
  Proof.
    intros kind d c R WF. unfold hgetD, choiceD, hget_res.
    pose proof (u8_sim d c R WF) as (A & R1 & W1 & K1). destruct (u8D d) as [b d1]. cbn [fst snd] in *.
    change (DslState.DSL_HANDLES Lz) with 16%N. change (N.to_nat 16) with 16%nat. cbn [N.eqb].
    assert (EH : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & ? & _); assumption).
    rewrite EH.
    pose proof R as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A in BR.
    pose proof (hscan_sim 16 0 b kind (d_h d) (mv_h c) HSR (vw_h_len _ WF) ltac:(lia)) as S. rewrite Z.add_0_r in S. rewrite <- A.
    split; [exact R1|]. split; [exact W1|]. split; [exact K1|].
    destruct (hscan Lz 16 0 (Z.to_N b mod 16) kind (d_h d)) as [slot|]; [| exact S].
    destruct S as (p & HS & Hp & Pr & SLT & PW & HK). split; [reflexivity|]. split; [exact SLT|]. split; [exact HK|].
    exists p. split; [exact HS|]. split; [exact Hp|]. split; [exact Pr| exact PW].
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
    pose proof (u8_sim d c R WF) as (A & R1 & W1 & K1). destruct (u8D d) as [b d1]. cbn [fst snd] in *.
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
    pose proof (hget_sim kind d1 _ R1 W1) as HG. rewrite EPG in HG.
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
