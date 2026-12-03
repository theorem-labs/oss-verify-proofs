(*                       arm 27 (mutate) on r2 UBSAN, phase A of the op walk: the arm entry target_run+0x514, the model's flag /
   mode choice / hget prefix against U27_WA.tr_A1; the skip exits through U27_G1.mut_skipU; the found exit handed to segment B
   (        's U27_PBS.mut_phB_stmt, a Section hypothesis PHB here). Route: 11-15 plain D17b/DP/Sp/P_fr_mut4.v mut_ph1 (w2 source,
   l.430-560) over the DU r2 libraries. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib P_fr_core P_fr_mut4 P_mut_model P_mut_lib P_fr_td.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_vop_lib.   (* u8D / dsl_u8_eval, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_G1 U27_G2 U27_G3 U27_PBS.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the hand-off to segment B converts the reduced op_mutateD rest to U27_PBS.mutB_rest: unfold that side first *)
#[local] Strategy expand [mutB_rest U27_ML.mut_line].

(** the record-update projections the D-state reads need (DU P_fr_mut4 has the nbits / bits ones and d_h_sd_pc) *)
Lemma d_fe_sd_pc' : forall (d : DS) x, d_fe (sd_pc d x) = d_fe d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_prog_sd_pc' : forall (d : DS) x, d_prog (sd_pc d x) = d_prog d. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma d_pc_sd_pc' : forall (d : DS) x, d_pc (sd_pc d x) = x. Proof. intros d x; destruct d; reflexivity. Qed.
Lemma sd_pc_sd_pc' : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y. Proof. intros d x y; destruct d; reflexivity. Qed.
Ltac dproj := repeat progress (rewrite ?d_fe_sd_nbits, ?d_fe_sd_bits, ?d_fe_sd_pc', ?d_prog_sd_nbits, ?d_prog_sd_bits, ?d_prog_sd_pc',
                                       ?d_pc_sd_nbits, ?d_pc_sd_bits, ?d_pc_sd_pc', ?d_h_sd_nbits, ?d_h_sd_bits, ?d_h_sd_pc, ?sd_pc_sd_pc').

(** POINTWISE runs of dsl_choice / dsl_hget (     no functional_extensionality in new text; P_mut_model's dsl_choice_pure /
    dsl_hget_pure are function equalities proved with it and marked "do not use in an arm"). Used with P_fr_mut4.implMD_run_bind. *)
Lemma bindD_run_eval27 : forall {A B} (m : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
    (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) (st : PState),
  m d st = Monad.mret (g d) st -> bindD m f d st = f (fst (g d)) (snd (g d)) st.
Proof. intros A B m g f d st H. unfold bindD, Monad.mbind. rewrite H. reflexivity. Qed.
Lemma dsl_choice_eval27 : forall n (d : DS) (st : PState),
  (@dsl_choice PState bptr DslZlib.zt DslZlib.zobj n) d st = Monad.mret (choiceD n d) st.
Proof.
  intros n d st. unfold dsl_choice. rewrite (bindD_run_eval27 _ P_vop_lib.u8D _ d st (P_vop_lib.dsl_u8_eval d st)).
  unfold choiceD. destruct (P_vop_lib.u8D d) as [b d1]. reflexivity.
Qed.
Lemma dsl_hget_eval27 : forall L kind (d : DS) (st : PState),
  (@dsl_hget PState bptr DslZlib.zt DslZlib.zobj L kind) d st = Monad.mret (hgetD L kind d) st.
Proof.
  intros L kind d st. unfold dsl_hget. rewrite (bindD_run_eval27 _ (choiceD (DSL_HANDLES L)) _ d st (dsl_choice_eval27 _ d st)).
  unfold pureD, hgetD. destruct (choiceD (DSL_HANDLES L) d) as [start d1]. cbn [fst snd].
  destruct (hscan L _ 0 start kind (d_h d1)); reflexivity.
Qed.

(** D-state / V-record update tactics (image-free; text of 11-15 D17b/DP/Sp/P_fr_lib.v l.87-115 dvcbn / dvcbn_in / vm_rel_from) *)
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

Section GA.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis PHB : mut_phB_stmt zkill_def zkill_inf librep hp.
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation OPMUT := (@op_mutateD PState bptr raw_malloc ps_so set_so_ps zkill_def zkill_inf).

  (** part A's footprint is win27 (each interval's disjunct named: no blind constructor search) *)
  Lemma win27_WA1 : forall F, ac_lo F + 32 <= ac_sp F -> Forall (win27 F) (WA1 (ac_sp F)).
  Proof.
    intros F H. unfold WA1, win27.
    apply Forall_cons; [cbn [fst snd]; right; right; right; right; lia|].
    apply Forall_cons; [cbn [fst snd]; right; right; right; right; lia|].
    apply Forall_cons; [cbn [fst snd]; left; lia|].
    apply Forall_cons; [cbn [fst snd]; right; right; right; left; lia|].
    apply Forall_cons; [cbn [fst snd]; right; right; right; right; lia|].
    apply Forall_nil.
  Qed.

  Lemma mut_phA : forall (F : actxP) (d : DS) (s : PState) (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    pactx_ok F -> MemInvP librep hp F d s m -> pscratch F m -> dinv d -> arm_room d ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 -> frm0 fc ->
    implM psegs (OPMUT d) s (AtJoin librep hp F d m)
      (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 27) s10 t3 t4 t5 t6)
          FR (wz (P_ARM_ENTRY 27)) fc None m (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK MI PSCR DINV ROOM NOK NLE NSK NB0 FRM.
    destruct MI as (c & LA & LBL & errv & AIb).
    assert (AI : AINV librep hp F d st m c LA LBL errv) by exact AIb. clear AIb.
    pose proof AI as (V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct (aminv_machine hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & SA1 & SA2 & SA3 & SA4 & SA5 & SA6 & SB1 & SB2 & SB3 & SB4).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HSR & EB1 & EB2).
    pose proof (vw_cur _ WF) as (VC1 & VC2 & VC3). pose proof (vw_prog _ WF) as VPR. pose proof (vw_h_len _ WF) as DHL.
    pose proof (vw_bits _ WF) as VBI. pose proof (vw_nbits _ WF) as VNB.
    pose proof (hs_rel_length _ _ _ HSR) as HL. rewrite DHL in HL.
    pose proof PSCR as ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (hl & S4) & (loc & S5)).
    unfold P_S_OFF, P_LOCALS_OFF in S4, S5.
    destruct (cb8_word m (ac_sp F + 144) sc3 S3) as (z144 & C144). clear S3.
    destruct (line_split2 m (ac_sp F + 264) hl S4) as (z264 & rest & C264 & CREST). clear S4.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite E1; exact PAY).
    (* ---- the model's head: flag (nbits = 0), choice 3, hget ---- *)
    unfold op_mutateD.
    eapply (implMD_run_bind _ flagD); [intros st0; apply dsl_flag_run0; exact NB0|].
    rewrite (flagD_fun d VPR ltac:(lia)). cbn [fst snd]. fold P.
    pose proof (obyte_range (d_fe d) P (d_pc d) VC2) as [B0R P1R].
    remember (obyte (d_fe d) P (d_pc d)) as ob0 eqn:EOB0. destruct ob0 as [b0 pc1]. cbn [fst snd] in *.
    eapply (implMD_run_bind _ (choiceD 3)); [intros st0; apply dsl_choice_eval27|].
    rewrite (choiceD_fun 3 (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) ltac:(dproj; exact VPR) ltac:(dproj; lia)). cbn [fst snd N.eqb]. dproj. fold P.
    pose proof (obyte_range (d_fe d) P pc1 ltac:(lia)) as [B1R P2R].
    remember (obyte (d_fe d) P pc1) as ob1 eqn:EOB1. destruct ob1 as [b1 pc2]. cbn [fst snd] in *.
    eapply (implMD_run_bind _ (hgetD _ _)); [intros st0; apply dsl_hget_eval27|]. unfold hgetD.
    rewrite (choiceD_fun (DSL_HANDLES DslZlib.Lz) (sd_pc (sd_nbits (sd_bits (sd_pc d pc1) (Z.shiftr b0 1)) 7) pc2) ltac:(dproj; exact VPR) ltac:(dproj; lia)).
    cbn [fst snd]. dproj. fold P.
    change (DSL_HANDLES DslZlib.Lz) with 16%N. cbn [N.eqb]. change (N.to_nat 16) with 16%nat.
    pose proof (obyte_range (d_fe d) P pc2 ltac:(lia)) as [B2R P3R].
    remember (obyte (d_fe d) P pc2) as ob2 eqn:EOB2. destruct ob2 as [b2 pc3]. cbn [fst snd] in *.
    assert (EKD : (if Z.odd b0 then K_ZBUF else K_RAW) = b0 mod 2 + 1).
    { rewrite <- b2z_odd_mod2. destruct (Z.odd b0); reflexivity. }
    rewrite EKD.
    pose proof (Z.mod_pos_bound b0 2 ltac:(lia)) as KFR.
    pose proof (hscan_mscan hp 16 0 b2 (b0 mod 2 + 1) (d_h d) (mv_h c) HSR DHL B2R ltac:(lia)) as HSC. cbn [Z.to_N] in HSC.
    rewrite HSC. clear HSC.
    rewrite (Z.shiftr_div_pow2 b0 1) by lia. change (2 ^ 1) with 2.
    assert (PRE0 : u8_pre (ac_sp F + 504) c P).
    { unfold u8_pre, VSIZE. unfold P_TR_FRAME in SA3. subst P. rewrite to_bytes_length.
      unfold zlength in *. split; [exact WFC|]. repeat split; first [lia| left; lia]. }
    assert (FOK : flag_ok c) by (unfold flag_ok; rewrite EB1, EB2; lia).
    pose proof ATOP_lo as AL.
    (* ---- the machine: tr_A1 ---- *)
    apply implM_prefix.
    eapply (tr_A1 dsl_flag_spec_r2 _ (ac_sp F) (ac_lo F) c P (Z_to_bv 64 z144) (Z_to_bv 64 z264) m FR fc);
      [lia| lia| unfold P_TR_FRAME in SA3; lia| exact V| exact PB| exact MEMI| exact PRE0| exact FOK| rewrite EB2; exact NB0| exact ST
      | unfold zlength in *; rewrite E1, E2; lia| exact C144| exact C264| |].
    - (* the skip exits *)
      intros m' y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y27 COND V' PB' MI' ST' C144' [w264' C264'] MU' WM'.
      apply evt_done.
      unfold hget_res in COND. rewrite E3, E5 in COND, V'. rewrite <- EOB0 in COND, V'. cbn [fst snd] in COND, V'.
      rewrite <- EOB1 in COND, V'. cbn [fst snd] in COND, V'.
      rewrite (u8_val_obyte _ P) in COND. rewrite (u8_pc_obyte _ P) in V'. vmcbn_in COND. vmcbn_in V'.
      rewrite E5 in COND, V'. rewrite <- EOB2 in COND, V'. cbn [fst snd] in COND, V'.
      replace b2 with (b2 + 0) in COND by lia.
      rewrite (hget_scan_mscan 16 0 b2 _ (mv_h c) (eq_sym HL) ltac:(lia) ltac:(lia)) in COND.
      replace (b2 + 0) with b2 in COND by lia.
      (* the skip state's accounted post, once *)
      lazymatch goal with |- implM _ (?M ?D3) _ (AtJoin ?l ?h ?F0 ?d0 ?m0) ?ms =>
        assert (SKIPC : AtJoin l h F0 d0 m0 (2, D3) st ms) end.
      { unfold AtJoin. cbn [fst snd].
        lazymatch type of V' with VAT _ _ _ ?V3 =>
          eapply (mut_skipU librep hp LR_FRAME LR_VM acct_post_t3788_r2 F d _ st m m' c V3 LA LBL errv (WA1 (ac_sp F))) end.
        all: first [exact AOK| exact FRM| exact AI| exact DINV| exact NOK| exact NLE| exact NSK| exact MU'| exact WM'| exact MI'| exact ST'
                   | exact V'| exact C144'| idtac].
        - apply win27_WA1. lia.
        - vm_rel_from REL.
        - destruct WF; constructor; dvcbn; try assumption; try lia.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - constructor; dvcbn; try reflexivity; try lia; eexists []; reflexivity.
        - unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split; [| split]]].
          + exists scr. eapply rw_cells_transport; [exact S1| exact MU'| exact WM'| unfold WA1; cbn; lia].
          + exists sc2. eapply rw_cells_transport; [exact S2| exact MU'| exact WM'| unfold WA1; cbn; lia].
          + exact (word_cb8 _ _ _ C144').
          + eapply line_merge2; [exact C264'|]. eapply rw_cells_transport; [exact CREST| exact MU'| exact WM'| unfold WA1; cbn; lia].
          + exists loc. eapply rw_cells_transport; [exact S5| exact MU'| exact WM'| unfold WA1; cbn; lia]. }
      destruct (mscan 16 0 b2 (b0 mod 2 + 1) (mv_h c)) as [slot|] eqn:MSC.
      + destruct COND as [CN|(k & pp & nn & CS & PN)]; [discriminate CN|]. injection CS as CS.
        pose proof (mscan_range _ _ _ _ _ _ MSC) as [SR SK].
        destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd p0] n0]|] eqn:NTH; [| apply nth_error_None in NTH; lia].
        rewrite (nth_error_nth _ _ hzero NTH) in CS. injection CS as -> -> ->.
        pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN).
        cbv beta iota.
        assert (ENTH : nthN (Z.to_N slot) (d_h d) h_empty = nth (Z.to_nat slot) (d_h d) h_empty) by (rewrite nthN_nth; f_equal; lia).
        rewrite ENTH.
        destruct (h_p (nth (Z.to_nat slot) (d_h d) h_empty)) as [o|] eqn:EP; cbv beta iota.
        * destruct PN as [P0|N0]; [exfalso; subst pp; pose proof (LR_HP_NZ o 0 HPP); lia|].
          rewrite <- HNN, N0. cbn [Z.eqb]. apply implMD_ret. apply evt_done. exact SKIPC.
        * apply implMD_ret. apply evt_done. exact SKIPC.
      + cbv beta iota. apply implMD_ret. apply evt_done. exact SKIPC.
    - (* found: a live byte object of the kind, p <> 0, n <> 0 -> segment B *)
      intros m' k pp n y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y23 y24 HR EK PR NR V' PB' MI' ST' C144' C264' MU' WM'.
      apply evt_done.
      unfold hget_res in HR. rewrite E3, E5 in HR, V', EK |- *. rewrite <- EOB0 in HR, V', EK |- *. cbn [fst snd] in HR, V', EK |- *.
      rewrite <- EOB1 in HR, V' |- *. cbn [fst snd] in HR, V' |- *.
      rewrite (u8_val_obyte _ P) in HR. rewrite (u8_pc_obyte _ P) in V'. vmcbn_in HR. vmcbn_in V'.
      rewrite E5 in HR, V'. rewrite <- EOB2 in HR, V'. cbn [fst snd] in HR, V'.
      replace b2 with (b2 + 0) in HR by lia.
      rewrite (hget_scan_mscan 16 0 b2 _ (mv_h c) (eq_sym HL) ltac:(lia) ltac:(lia)) in HR.
      replace (b2 + 0) with b2 in HR by lia.
      destruct (mscan 16 0 b2 (b0 mod 2 + 1) (mv_h c)) as [slot|] eqn:MSC; [| discriminate HR].
      injection HR as HR.
      pose proof (mscan_range _ _ _ _ _ _ MSC) as [SR SK].
      destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd p0] n0]|] eqn:NTH; [| apply nth_error_None in NTH; lia].
      rewrite (nth_error_nth _ _ hzero NTH) in HR, SK. injection HR as -> -> ->. unfold hkd in SK. cbn [fst] in SK.
      pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HSR NTH) as (HK & HPP & PPR & HNN).
      cbv beta iota.
      assert (ENTH : nthN (Z.to_N slot) (d_h d) h_empty = nth (Z.to_nat slot) (d_h d) h_empty) by (rewrite nthN_nth; f_equal; lia).
      rewrite ENTH.
      set (e := nth (Z.to_nat slot) (d_h d) h_empty) in *.
      destruct (h_p e) as [o|] eqn:EP; [| exfalso; apply (proj1 (LR_HP_NONE pp)) in HPP; lia].
      cbv beta iota. rewrite <- HNN. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota.
      (* the slot holds bytes of the kind *)
      assert (INE : In e (d_h d)) by (subst e; apply nth_In; lia).
      pose proof (LR_KINDS m d (pws c) LA LBL e LR INE) as (KDF & KIF & K0F & _ & KRF & KZF).
      assert (OBS : exists bs, o = ZO_raw bs \/ o = ZO_zbuf bs).
      { assert (KD12 : b0 mod 2 + 1 = K_RAW \/ b0 mod 2 + 1 = K_ZBUF) by (unfold K_RAW, K_ZBUF; lia).
        rewrite HK in SK. destruct KD12 as [K1|K2].
        - destruct (proj1 KRF ltac:(congruence)) as [bs Hb]. exists bs. left. congruence.
        - destruct (proj1 KZF ltac:(congruence)) as [bs Hb]. exists bs. right. congruence. }
      destruct OBS as [bs OBS].
      assert (EPN : h_p (nthN (Z.to_N slot) (d_h d) h_empty) = Some o) by (rewrite ENTH; exact EP).
      pose proof (LR_BYTES m d (pws c) LA LBL (Z.to_N slot) o bs LR ltac:(lia) EPN OBS) as (ENN & SRCB & pb & Ab & tb & INb & EPV & TB).
      rewrite (pws_nthN c slot k pp n ltac:(lia) NTH) in SRCB, EPV. rewrite ENTH in ENN.
      assert (EZB : zobj_bytes o = bs) by (destruct OBS as [-> | ->]; reflexivity). rewrite EZB.
      (* ---- the facts segment B takes, at the found state ---- *)
      pose proof (in_lib_arena _ _ INb) as INbL.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact INbL)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
      assert (TBR : tb <= 16 + 65536).
      { clear - CH INbL. revert CH. generalize (mv_arena c). generalize (d_arena d). induction LA as [|[[b' A'] sz] LA' IH]; intros ar hd CH; [destruct INbL|].
        destruct ar as [|[bb tt] ar']; [destruct CH|]. cbn [arena_chain] in CH. destruct CH as (_ & -> & _ & _ & TT & nx & _ & CH').
        destruct INbL as [EQ|INbL']; [injection EQ as _ _ <-; lia| exact (IH INbL' ar' nx CH')]. }
      pose proof (win27_WA1 F ltac:(lia)) as FW.
      assert (BANDS : PCONSTS_any F m').
      { destruct BAND as (af & rp & BD). exists af, rp. unfold PCONSTS in *. destruct BD as (BC & BA & BB).
        split; [| split].
        - eapply rw_cells_transport; [exact BC| exact MU'| exact WM'|]. apply (win27_bands F); [exact FW|]. unfold P_BANDC_OFF. cbn. left. lia.
        - eapply rw_cells_transport; [exact BA| exact MU'| exact WM'|]. apply (win27_bands F); [exact FW|]. unfold P_BAND_OFF. cbn. right; left. lia.
        - eapply rw_cells_transport; [exact BB| exact MU'| exact WM'|]. apply (win27_bands F); [exact FW|]. unfold P_BANDB_OFF.
          rewrite const_cellsB_size. right; right. lia. }
      assert (WB : wbelow (WA1 (ac_sp F)) (ac_lo F) (ac_sp F + P_LOCALS_OFF)).
      { unfold wbelow, P_LOCALS_OFF. eapply Forall_impl; [| exact FW]. intros [l h] X. unfold win27 in X. cbn [fst snd] in X |- *. lia. }
      lazymatch type of V' with VAT _ _ _ ?V3 =>
        lazymatch goal with |- implM _ (?M ?D3) _ _ _ =>
          assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) D3 V3) by (vm_rel_from REL);
          assert (WF3 : vm_wf D3) by (destruct WF; constructor; dvcbn; try assumption; try lia);
          assert (AI3 : AINV librep hp F D3 st m' V3 LA LBL errv)
            by (eapply (ainv_reframeL librep hp LR_FRAME LR_VM F d D3 st m m' (WA1 (ac_sp F)) c V3 LA LBL errv);
                first [exact AI| exact AOK| exact BANDS| exact MU'| exact WM'| exact WB| exact MI'| exact ST'| exact V'| exact REL3| exact WF3| reflexivity]);
          assert (DINV3 : dinv D3)
            by (destruct DINV as [W0 L0 A0 H0 HB HID]; constructor; [exact WF3| exact L0| exact A0| exact H0| exact HB| exact HID]);
          assert (MF3 : mf 0 d D3) by (constructor; dvcbn; try reflexivity; try lia; eexists []; reflexivity) end end.
      assert (PR3 : presP F (winArmP F) m m') by (eapply (win27_presP F st (LA ++ LBL) (WA1 (ac_sp F))); [exact AOK| exact HP| exact MU'| exact WM'| exact FW]).
      assert (SC1 : exists scr', rw_cells psegs m' (ac_sp F) [CB 48 scr']) by (exists scr; eapply rw_cells_transport; [exact S1| exact MU'| exact WM'| unfold WA1; cbn; lia]).
      assert (SC2 : exists sc2', rw_cells psegs m' (ac_sp F + 64) [CB 32 sc2']) by (exists sc2; eapply rw_cells_transport; [exact S2| exact MU'| exact WM'| unfold WA1; cbn; lia]).
      assert (SC4 : exists hl', rw_cells psegs m' (ac_sp F + 272) [CB 232 hl']) by (exists rest; replace (ac_sp F + 272) with (ac_sp F + 264 + 8) by lia; eapply rw_cells_transport; [exact CREST| exact MU'| exact WM'| unfold WA1; cbn; lia]).
      assert (SC5 : exists lc', rw_cells psegs m' (ac_sp F + 1152) [CB 56 lc']) by (exists loc; eapply rw_cells_transport; [exact S5| exact MU'| exact WM'| unfold WA1; cbn; lia]).
      assert (SRCB' : bytes_at psegs m' pp (to_bytes bs)).
      { eapply bytes_at_transport; [exact SRCB| exact MU'|]. unfold WA1. cbn [disjoint_from]. rewrite to_bytes_length. unfold zlength in *. lia. }
      assert (FBS : Forall (fun b => 0 <= b < 256) bs) by exact (hbytes_of_dinv d (Z.to_N slot) o bs DINV EPN OBS).
      assert (PWS3 : nthN (Z.to_N slot) (pws c) 0 = pp) by exact (pws_nthN c slot k pp n ltac:(lia) NTH).
      rewrite <- (b2z_odd_mod2 b0).
      lazymatch goal with |- implM _ (?M ?D3) _ _ _ =>
        change (M D3) with (mutB_rest zkill_def zkill_inf (Z.odd b0) (Z.b2z (Z.odd b0) + 1) (Z.to_N b1 mod 3)%N bs n D3) end.
      eapply (PHB F d _ st m m' _ LA LBL errv (Z.odd b0) (Z.b2z (Z.odd b0) + 1) (Z.to_N b1 mod 3)%N b1 n pp (Z.to_N slot) o bs).
      all: first [exact AOK| exact FRM| exact AI3| exact DINV3| exact MF3| exact ROOM| exact NOK| exact NLE| exact NSK| exact PR3| exact C144'| exact C264'
                 | exact SC1| exact SC2| exact SC4| exact SC5| exact OBS| exact SRCB'| exact FBS| exact B1R| idtac].
      + destruct ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. dvcbn. lia.
      + lia.
      + exact EPN.
      + rewrite ENTH. symmetry. exact HNN.
      + rewrite HNN. exact ENN.
      + split; [lia|]. unfold zlength in *. lia.
      + exact PWS3.
      + exists pb, Ab, tb. split; [exact INb|]. split; [lia|]. unfold zlength in *. lia.
      + destruct (Z.odd b0); reflexivity.
      + rewrite Z2N.inj_mod by lia. reflexivity.
  Qed.
End GA.
