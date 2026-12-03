(*                           (api r2          UBSAN, pin                     , lps         ): the proof of segment U_V3_SUB23,
   statements D17b/DU/Tr2/Seg/U_V_stmts.V_check_stmt 3 (the VM sub-op table entry 2 = CHECK sub 3 "last", entry
   target_run+0x1c64) and V_check_stmt 4 (entry 3 = CHECK sub 4 "live", entry target_run+0x1c7c); exit the join target_run+0x29a4
   (directly, or through the fail tail target_run+0x1f3c and chk_fail).
                   11-15 proofs                        (V_last_proof l.214, V_live_proof l.651, minv_advance l.175, ZN_eqb
   l.644, close_mid l.206), the same steps, on the r2 UBSan machine walks of D17b/DU/Tr2/Seg/U_V3_SUB23_walk (11-15 P_tr_Vc.v
   tr_V3 / tr_V4). Tree path of this file: D17b/DU/Tr2/Seg/U_V3_SUB23_proof.v; Print Assumptions in Chk_U_V3_SUB23.v.
   Built r2 modules used (           ,    ):       D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}, Seg/{SegBase, U_V_stmts},
   Sp/PA_fr_lib (        minv_reframe, vm_rel_wf, presP_trans, zbyte_at_to_bytes, dvcbn), D17b/DU/Sp/U_u8; the shared VM-check
   library D17b/DU/Tr2/Pf/U_Vchk_lib (               chk_finish, minv_machine, presP_of_munch, spriv_frame, spriv_band,
   dconst_vnote_d, vnote_d_n_fail, u8D, dsl_u8_eval, implMD_bind_eval) and              's D17b/DU/Tr2/Pf/U_S06_VOP_wH
   (tr_F_stub). The small pure helpers of 11-15 P_fr_note.v (udigits_aux_length l.82, udecZ_length l.87, sdecZ_length l.93)
   and P_vop_lib.v (lengthN_length l.145, live_cnt_rel l.147) are proved here under their 11-15 names (RULING    ).
   Section hypotheses (        R1,    , R3,    ;              section 2):
     LR_FRAME, LR_VM  = the 11-15 AMP (P_fr_vchk.v:47, arm_machP) carried as the two fields this proof uses (lr_frame, lr_vm),
                        in the shapes LR_FRAME_law / LR_VM_law of                                 ;
     TW               = P_fr_vchk.v:48 (towrite_stmt, D17b/DU/Pf/F_printf_iface);
     note_siteP_r2    = the 11-15 note_siteP (P_fr_note.v:423), used at P_fr_vchk.v:53 (NOTE): the DU site
                                                         (             , md5         ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH U_Vchk_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V3_SUB23_walk.   (* the segment's own walks *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ==================================================================== *)
(** ** small pure helpers (RULING    ; 11-15 sources by line) *)
(* ==================================================================== *)
(** 11-15 P_fr_note.v:82 *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
(** 11-15 P_fr_note.v:87 *)
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
(** 11-15 P_fr_note.v:93 *)
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.

(** 11-15 P_vop_lib.v:145 *)
Lemma lengthN_length : forall {A} (l : list A), DslBytes.lengthN l = N.of_nat (length l).
Proof. intros A l. induction l as [|x l IH]; cbn [DslBytes.lengthN length]; [reflexivity|]. rewrite IH. lia. Qed.
(** 11-15 P_vop_lib.v:147: the machine's count over V's cell record (U_V3_SUB23_walk.live_cnt) vs the model's filter over [d_h] *)
Lemma live_cnt_rel : forall (hp : option DslZlib.zobj -> Z -> Prop) kind (dh : list (handle DslZlib.zobj)) (mh : list (Z * Z * Z)),
  hs_rel hp dh mh ->
  Z.of_N (DslBytes.lengthN (filter (fun e => negb (h_kind e =? 0) && ((kind =? 0) || kind_matches_u (h_kind e) kind)) dh)) = live_cnt kind mh.
Proof.
  intros hp kind dh. unfold kind_matches_u, DslBytes.m32, DslBytes.ones32.
  induction dh as [|e dh IH]; intros [|[[kd p] n] mh] R; cbn [hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek [_ [_ En]]] R']. subst kd. cbn [live_cnt]. unfold live_hit.
    destruct (negb (h_kind e =? 0) && ((kind =? 0) || (Z.land (h_kind e) 4294967295 =? kind))) eqn:EB.
    + rewrite list_basics.list.filter_cons_True by (rewrite EB; exact I). cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh R'). lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite EB; exact id). rewrite (IH mh R'). lia.
Qed.

(** 11-15 P_fr_vchk.v:644 *)
Lemma ZN_eqb : forall (a : Z) (g : N), 0 <= a -> (Z.to_N a =? g)%N = (a =? Z.of_N g).
Proof.
  intros a g Ha. destruct (Z.eqb_spec a (Z.of_N g)) as [E|NE].
  - apply N.eqb_eq. lia.
  - apply N.eqb_neq. lia.
Qed.

Section FrVchkU.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the 11-15 AMP (P_fr_vchk.v:47), as the two arm_machP fields used here (RULING    ) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (** P_fr_vchk.v:48 *)
  Hypothesis TW : towrite_stmt.
  (** the DU site                                  (11-15 P_fr_note.v:423) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_mid librep hp).

  (** the MemInvP of a cursor advance (dsl_u8 by call): [d2 = sd_pc d pc'], V = set_pc c pc' (11-15 P_fr_vchk.v:175;
      r2 UBSan: V at SPF+504, the pc cell [SPF+520, SPF+528), the locals at SPF+1152) *)
  Lemma minv_advance : forall F K (d : DS) st m m' s sv c LA LBL errv pc' W,
    spctx_ok F K -> spriv F s sv m -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
    d_pc d <= pc' <= d_fe d ->
    VAT psegs m' (ac_sp F + P_V_OFF) (set_pc c pc') -> munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + P_V_OFF + 24) -> disjoint_from W (ac_sp F) P_V_OFF ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    MINV F (sd_pc d pc') st m' /\ spriv F s sv m' /\ presP F (winF F) m m' /\ dconst K (sd_pc d pc') /\ vm_wf (sd_pc d pc').
  Proof.
    intros F K d st m m' s sv c LA LBL errv pc' W SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX PCR V' MU WM WB WD MI' ST'.
    pose proof (proj1 SP) as AOK. destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof DC as (DP & DCF & DR & DT & DSM). pose proof (vw_cur _ WF) as CUR.
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; unfold P_LOCALS_OFF; cbn in *; lia).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')).
    { pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
      repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbn; try assumption; lia).
    assert (SPR2 : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU| exact WM| exact WD| eapply wbelow_disjoint; [exact WB| cbn; lia]]).
    split; [| split; [exact SPR2| split; [| split; [exact DC| exact WF2]]]].
    - eapply (minv_reframe librep hp LR_FRAME LR_VM F d (sd_pc d pc') st m m' W c (set_pc c pc') LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| exact REL2| exact WF2| exact WB'].
      all: try solve [dvcbn; reflexivity].
      all: try solve [eapply spriv_band; exact SPR2].
      all: try solve [unfold zlength in *; lia].
      all: try solve [eapply arena_chain_blocks_of; exact CH].
    - eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM|]. eapply Forall_impl; [| exact WB]. intros [l h] Hx; cbn in *; lia.
  Qed.

  (** the end of a check arm: the note at the midpoint's ra, [ret ok] (11-15 P_fr_vchk.v:206) *)
  Ltac close_mid ra ED3 DCx :=
    cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *; rewrite (ret_pc_even ra) by (unfold P_T_FAIL, P_R_SHORT, P_R3, P_R4; cbn; lia); apply implMD_ret.

  (* ------------------------------------------------------------------ *)
  (** ** sub 3: last (11-15 P_fr_vchk.v:214) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_last_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_last_rc _ WF) as RLR. pose proof (vw_out_bytes _ WF) as ROB.
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PRE : u8_pre (ac_sp F + 504) c (to_bytes (d_prog d))).
    { unfold u8_pre, VSIZE. rewrite to_bytes_length. split; [exact WFC|]. rewrite E1, E2, E3, E5. unfold zlength in *. repeat split; lia. }
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, wz, P_V_OFF in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd]. unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 3) with P_V_LAST.
    set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c)).
    assert (WANT : znth (d_prog d) (d_pc d) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as WR. fold want in WR.
    eapply (tr_V3 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc);
      [lia| unfold P_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PB| exact PRE| | |]; fold want.
    - (* no operand: the short FAIL line *)
      intros EQ. rewrite E5, E3 in EQ.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_last_short _ [] P_FMT_LAST_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC
          | vm_compute; reflexivity
          | exact I
          | apply line_expect_last_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM ]. }
      close_mid P_R_SHORT ED3 DC.
      apply tr_F_stub. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ED3, vnote_d_n_fail. lia.
    - (* want > DSL_NONE: the unknown FAIL line *)
      intros m' y13 LT GE4 V' PB' MU' WM' MI'. rewrite E5, E3 in LT.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. reflexivity. }
      apply implM_getD. unfold DSL_NONE. replace (3 <? want) with true by (symmetry; apply Z.ltb_lt; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia]).
      destruct (minv_advance F K d st m m' s sv c LA LBL errv (d_pc d + 1) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 1)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length want) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 1)) st m' s sv FMT_expect_last_unknown _ [PA_u want] P_FMT_LAST_UNKNOWN []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_last_unknown; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid P_T_FAIL ED3 DC2.
      apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the want/got line *)
      intros m' LT LE3 V' PB' MU' WM' MI'. rewrite E5, E3 in LT.
      replace (1 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. reflexivity. }
      apply implM_getD. unfold DSL_NONE. replace (3 <? want) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia]).
      destruct (minv_advance F K d st m m' s sv c LA LBL errv (d_pc d + 1) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 1)) + 239 < 2^63) by (dvcbn; lia).
      replace (d_last_rc (sd_pc d (d_pc d + 1))) with (mv_last_rc c) by (dvcbn; exact E17).
      set (ok := want =? mv_last_rc c).
      rewrite <- E17 in RLR.
      pose proof (udecZ_length want) as LN1. pose proof (sdecZ_length (mv_last_rc c)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 1)) st m' s sv FMT_expect_last _ [PA_u want; PA_i (mv_last_rc c); PA_s (pass_fail ok)] P_FMT_LAST []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
            split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| rewrite !Z.mod_small by lia; reflexivity]| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_last; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid P_R3 ED3 DC2.
      eapply (tr_R3 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want (mv_last_rc c)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** sub 4: live (11-15 P_fr_vchk.v:651) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_live_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 4.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & HS & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_out_bytes _ WF) as ROB.
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PRE : u8_pre (ac_sp F + 504) c (to_bytes (d_prog d))).
    { unfold u8_pre, VSIZE. rewrite to_bytes_length. split; [exact WFC|]. rewrite E1, E2, E3, E5. unfold zlength in *. repeat split; lia. }
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    unfold lregsP, wz, P_V_OFF in *.
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE. cbn [Z.eqb Pos.eqb].
    apply implM_prefix. change (P_V_ENTRY 4) with P_V_LIVE.
    set (kind := zbyte_at (to_bytes (d_prog d)) (mv_pc c)). set (want := zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1)).
    assert (KIND : znth (d_prog d) (d_pc d) = kind) by (subst kind; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    assert (WANT : znth (d_prog d) (d_pc d + 1) = want) by (subst want; rewrite E3; symmetry; apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| lia]).
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c)) as SR. fold kind in SR.
    pose proof (zbyte_at_range (to_bytes (d_prog d)) (mv_pc c + 1)) as WR. fold want in WR.
    pose proof (live_cnt_rel hp kind (d_h d) (mv_h c) HS) as GOTZ.
    pose proof (live_cnt_range kind (mv_h c)) as GR. rewrite (wf_h_len c WFC) in GR. unfold NHANDLES in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
    set (got := live_cnt kind (mv_h c)) in *.
    eapply (tr_V4 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc);
      [lia| unfold P_TR_FRAME; lia| exact V| exact WFC| exact MEMI| exact PB| exact PRE| | |]; fold kind want got.
    - (* short *)
      intros LT. rewrite E5, E3 in LT.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_live_short _ [] P_FMT_LIVE_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC
          | vm_compute; reflexivity
          | exact I
          | apply line_expect_live_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM ]. }
      close_mid P_R_SHORT ED3 DC.
      apply tr_F_stub. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ED3, vnote_d_n_fail. lia.
    - (* kind out of range *)
      intros m' y13 GE KG V' PB' MU' WM' MI'. rewrite E5, E3 in GE.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d kind (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      apply implM_getD. change (DSL_KIND_MAX (dtD_limits TGT)) with 64. replace (64 <? kind) with true by (symmetry; apply Z.ltb_lt; lia).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia]).
      destruct (minv_advance F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length kind) as LN1.
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_live_range _ [PA_u kind] P_FMT_LIVE_RANGE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [split; [lia| apply Z.mod_small; lia]| exact I]
          | apply line_expect_live_range; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid P_T_FAIL ED3 DC2.
      apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
    - (* the line *)
      intros m' GE KLE V' PB' MU' WM' MI'. rewrite E5, E3 in GE.
      replace (2 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      eapply (implMD_bind_eval _ _ d kind (sd_pc d (d_pc d + 1)) st).
      { rewrite dsl_u8_eval. unfold u8D. replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia). rewrite KIND. reflexivity. }
      eapply (implMD_bind_eval _ _ (sd_pc d (d_pc d + 1)) want (sd_pc d (d_pc d + 2)) st).
      { rewrite dsl_u8_eval. unfold u8D. rewrite d_fe_sd_pc, d_pc_sd_pc, d_prog_sd_pc, sd_pc_sd_pc.
        replace (d_fe d <=? d_pc d + 1) with false by (symmetry; apply Z.leb_gt; lia). rewrite WANT. replace (d_pc d + 1 + 1) with (d_pc d + 2) by lia. reflexivity. }
      apply implM_getD. change (DSL_KIND_MAX (dtD_limits TGT)) with 64. replace (64 <? kind) with false by (symmetry; apply Z.ltb_ge; lia).
      assert (EH : d_h (sd_pc d (d_pc d + 2)) = d_h d) by (dvcbn; reflexivity). rewrite EH.
      set (gN := DslBytes.lengthN _). assert (EG : Z.of_N gN = got) by exact GOTZ.
      rewrite (ZN_eqb want gN) by lia. rewrite <- EG. set (ok := want =? Z.of_N gN).
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'| unfold P_V_OFF; cbn; lia]).
      destruct (minv_advance F K d st m m' s sv c LA LBL errv (d_pc d + 2) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) ltac:(rewrite <- E3; exact V') MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (d_pc d + 2)) + 239 < 2^63) by (dvcbn; lia).
      pose proof (udecZ_length kind) as LN1. pose proof (udecZ_length want) as LN2. pose proof (udecZ_length (Z.of_N gN)) as LN3.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (d_pc d + 2)) st m' s sv FMT_expect_live _ [PA_u kind; PA_u want; PA_u (Z.of_N gN); PA_s (pass_fail ok)] P_FMT_LIVE []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia;
            split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [split; [lia| apply Z.mod_small; lia]| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]]
          | unfold pass_fail; apply line_expect_live; lia
          | vm_compute; reflexivity
          | unfold zlength, DslBytes.udecN; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail, DslBytes.udecN; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid P_R4 ED3 DC2.
      eapply (tr_R4 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want (Z.of_N gN)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.

  (** the segment U_V3_SUB23: both statements *)
  Theorem U_V3_SUB23_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 3
                             /\ V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 4.
  Proof. split; [exact V_last_proof| exact V_live_proof]. Qed.
End FrVchkU.
