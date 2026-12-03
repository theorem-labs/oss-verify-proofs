(*                          (api r2          UBSAN, pin                     , lps         ): the proof of segment U_V6_SUB6,
   statement D17b/DU/Tr2/Seg/U_V_stmts.V_check_stmt 7 (the VM sub-op table word 6 = CHECK sub 7 "alloc", entry
   P_V_ALLOC = target_run+0x1ce8, exit the join P_JOIN = target_run+0x29a4, directly or through the fail tail
   P_T_FAIL = target_run+0x1f3c by chk_fail).
   Route: the 11-15 D17b/DP/Sp/P_fr_vchk.v V_alloc_proof (l.330) and minv_advance (l.175), the same steps, as              's
   r2 plain port (                                                              ) carries them; UBSan values: V at SPF+504,
   frame 1312, the UBSan loop register file (DU Tr2/PSpFrame.plregs, lregsP with s10 = 16); V_check_stmt fixes no a-register.
   r2 UBSan code (symbol plus offset; dsl.h fa6ddf48 l.1394-1398): the walk D17b/DU/Tr2/Pf/U_V6_SUB6_walk.tr_V7 (mine:
   jal tramp_alloc_count, the avail test, the short note or jal dsl_u32 + the want/got note), the short note's return
   target_run+0x1d10 =              's U_S06_VOP_wH.tr_F_stub, the want/got return target_run+0x26dc = U_Vchk_lib.tr_Rwg.
   Imports:       (   ) for the vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv, Seg/SegBase, Seg/U_V_stmts},       's
   D17b/DU/Tr2/Sp/PA_fr_lib (minv_reframe, presP_trans, dvcbn, vm_rel_from ...), the DU sites note_siteG_r2 (helpers) and
   note_siteP_r2 (             ,         );              's D17b/DU/Tr2/Pf/U_S06_VOP_wH (        );              's shared
   D17b/DU/Tr2/Pf/U_Vchk_lib (chk_finish, tr_Rwg, minv_machine, spriv_frame, spriv_band, presP_of_munch, the readers
   dsl_u32_eval / u32D_fun, implMD_bind_eval, dconst_vnote_d, vnote_d_n_fail, pactx_parts:              's assignment       ).
   Section hypotheses (        R1,    , R3;             ):
     LR_FRAME, LR_VM  = the 11-15 AMP (P_fr_vchk.v:47, arm_machP) carried as the two fields this proof uses (lr_frame, lr_vm),
                        in the shape of note_siteG_r2.LR_FRAME_law / LR_VM_law;
     TW               = P_fr_vchk.v:48 (towrite_stmt);
     note_siteP_r2    = the 11-15 note_siteP (P_fr_note.v:423), used at P_fr_vchk.v:53 (NOTE); site                                   *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_allocinj RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH U_Vchk_lib U_V6_SUB6_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the line lengths (11-15 P_fr_note.v:82-92, pure;    ) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.

(* =================================================================== *)
(** ** The segment *)
(* =================================================================== *)
Section FrValloc.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** the 11-15 AMP (P_fr_vchk.v:47, arm_machP) carried as the two fields this proof uses (RULING    ) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (** 11-15 P_fr_vchk.v:48 *)
  Hypothesis TW : towrite_stmt.
  (** the callee dsl_vnote at target_run+0x1d0c and target_run+0x26d8 (11-15 P_fr_note.v:423 note_siteP, used at
      P_fr_vchk.v:53; site D17b/DU/Tr2/Sites/note_siteP_r2) *)
  Hypothesis note_siteP_r2 : note_siteP_r2_stmt.

  #[local] Abbreviation NOTE := (note_siteP_r2 librep hp LR_FRAME LR_VM TW (dtD_limits TGT) eq_refl eq_refl).
  #[local] Abbreviation CHKMID := (chk_mid librep hp).

  (** the side goals [minv_reframe] leaves, by shape (11-15 P_fr_vchk.v:56) *)
  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- wbelow _ _ _ => unfold wbelow; repeat constructor; cbn; lia
    | |- stk _ _ _ _ => eapply stk_transport_disjoint; [eassumption| eassumption| eassumption| cbn; lia]
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  (** the MemInvP of a cursor advance (dsl_u32 by call): [d2 = sd_pc d pc'], V = set_pc c pc' (11-15 P_fr_vchk.v:175;
      r2 UBSan: V at SPF+504, the pc cell [SPF+520, SPF+528), locals at SPF+1152, frame 1312) *)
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
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof DC as (DP & DCF & DR & DT & DSM). pose proof (vw_cur _ WF) as CUR.
    assert (WB' : wbelow W (ac_lo F) (ac_sp F + 1152)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (WB2 : wbelow W (ac_lo F) (ac_sp F + 1312)) by (eapply Forall_impl; [| exact WB]; intros [l h] Hx; cbn in *; lia).
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d pc') (set_pc c pc')).
    { pose proof REL as RL. unfold vm_rel, set_pc in RL |- *. dvcbn_in RL. dvcbn.
      repeat match type of RL with _ /\ _ => destruct RL as [? RL] end. repeat split; try assumption; try reflexivity; try congruence. }
    assert (WF2 : vm_wf (sd_pc d pc')) by (destruct WF; constructor; dvcbn; try assumption; lia).
    assert (SPR2 : spriv F s sv m') by (eapply spriv_frame; [exact SPR| exact MU| exact WM| exact WD| eapply wbelow_disjoint; [exact WB| cbn; lia]]).
    split; [| split; [exact SPR2| split; [| split; [exact DC| exact WF2]]]].
    - eapply (minv_reframe librep hp LR_FRAME LR_VM F d (sd_pc d pc') st m m' _ c (set_pc c pc') LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| exact REL2| exact WF2| exact WB'].
      all: try (dvcbn; reflexivity). all: reframe_sides. eapply spriv_band. exact SPR2.
    - eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| exact WB2].
  Qed.

  (** the end of a check arm: the note at the midpoint's ra, [ret ok], then the stub to the fail tail / the join
      (11-15 P_fr_vchk.v:206) *)
  Ltac close_mid ra ED3 DCx :=
    cbv beta; intros [] ?d3 ?st3 ?ms3 PO;
    destruct PO as (?t0 & ?t1 & ?t2 & ?a0 & ?a1 & ?a2 & ?a3 & ?a4 & ?a5 & ?a6 & ?a7 & ?t3 & ?t4 & ?t5 & ?t6 & ?FR3 & ?fc3 & ?m3 & -> & ?FRM3 & ?MI3 & ?SPR3 & ?PR3 & ED3);
    cbn [snd] in *; rewrite (ret_pc_even ra) by (cbn; lia); apply implMD_ret.

  (* ------------------------------------------------------------------ *)
  (** ** sub 7: alloc (11-15 P_fr_vchk.v:330) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_alloc_proof : V_check_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp 7.
  Proof.
    unfold V_check_stmt. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 y16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR SINV DC DI AR FRM PC1 SUB.
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (minv_machine hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM). pose proof ATOP_lo as AL.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & Erest).
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_out_bytes _ WF) as ROB.
    unfold aroom in AR. destruct AR as (AR1 & AR2 & AR3).
    assert (PRE : u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d))).
    { unfold u8_pre, VSIZE, P_V_OFF. rewrite to_bytes_length, E1, E2, E3, E5. unfold zlength in *.
      refine (conj WFC (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))); lia. }
    unfold lregsP, wz in *.
    pose proof ALLOCINJ as (_ & AEFN & _).
    eapply (implMD_bind _ _ _ _ _ (fun r st' ms' => CHKMID F s sv m r st' ms' /\ dconst K (snd r)));
      [| intros ok d3 st3 ms3 [H3 DC3]; exact (chk_finish librep hp LR_FRAME LR_VM F K s sv m ok d3 st3 ms3 SP DC3 H3)].
    unfold vop_checkD. apply implMD_pure_bind. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC. cbn [Z.eqb Pos.eqb].
    apply implM_getD.
    assert (GOT : alloc_this_repeat d = (d_alloc_n d - mv_alloc_base c) mod 2^32) by (unfold alloc_this_repeat; rewrite E21, DslBytes.m32_mod; reflexivity).
    pose proof (m32_range (d_alloc_n d - d_alloc_base d)) as GOTR. change (m32 _) with (alloc_this_repeat d) in GOTR.
    apply implM_prefix. change (P_V_ENTRY 7) with P_V_ALLOC.
    eapply (tr_V7 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) (d_alloc_n d) c (to_bytes (d_prog d)) (Z_to_bv 64 (d_sched32 d)) m FR fc);
      [lia| rewrite E1, E2; unfold zlength in *; lia| exact V| exact WFC| exact MEMI| exact PB| exact PRE| exact ST| exact AEFN| lia| |]; rewrite <- ?GOT.
    - (* fewer than 4 bytes: the short line, ret false *)
      intros y12' LT. rewrite E5, E3 in LT.
      replace (4 <=? Z.to_N (d_fe d - d_pc d))%N with false by (symmetry; apply N.leb_gt; lia). cbn [negb].
      apply evt_done.
      assert (OB : d_out_bytes d + 239 < 2^63) by lia.
      eapply implMD_bind.
      { eapply (NOTE F K d st m s sv FMT_expect_alloc_short _ [] P_FMT_ALLOC_SHORT []);
          [ exact SP | exact MI0 | exact SPR | exact DC
          | vm_compute; reflexivity
          | exact I
          | apply line_expect_alloc_short
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app; cbn [length DslBytes.s]; lia
          | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB | exact FRM ]. }
      close_mid (addr! (AddrU.f_target_run + 0x1d10)) ED3 DC.
      eapply tr_F_stub. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ED3, vnote_d_n_fail. lia.
    - (* want = dsl_u32; the want/got line, ret (want =? got) *)
      intros m' GE V' PB' MU' WM' MI' ST'. rewrite E5, E3 in GE.
      replace (4 <=? Z.to_N (d_fe d - d_pc d))%N with true by (symmetry; apply N.leb_le; lia). cbn [negb].
      apply evt_done.
      set (pay := to_bytes (d_prog d)) in *.
      set (uf := u32_fun (d_fe d) pay (d_pc d)).
      assert (UV : u32_val c pay = fst uf) by (unfold u32_val, uf; rewrite E5, E3; reflexivity).
      assert (UPC : u32_pc c pay = snd uf) by (unfold u32_pc, uf; rewrite E5, E3; reflexivity).
      rewrite UV in *. rewrite UPC in V'.
      pose proof (u32_bounds (d_fe d) pay (d_pc d) ltac:(lia)) as [WR WP]. fold uf in WR, WP.
      set (want := fst uf) in *.
      eapply (implMD_bind_eval _ _ d want (sd_pc d (snd uf)) st).
      { rewrite dsl_u32_eval, (u32D_fun d (vw_prog _ WF)) by lia. reflexivity. }
      destruct (minv_advance F K d st m m' s sv c LA LBL errv (snd uf) _ SP SPR DC V REL WF BANDA CH SC HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX
                  ltac:(lia) V' MU' WM' ltac:(unfold wbelow, P_V_OFF; repeat constructor; cbn; lia) ltac:(unfold P_V_OFF; cbn; lia) MI' ST')
        as (MINV2 & SPR2 & PR2 & DC2 & WF2).
      assert (OB2 : d_out_bytes (sd_pc d (snd uf)) + 239 < 2^63) by (dvcbn; lia).
      set (ok := want =? alloc_this_repeat d).
      pose proof (udecZ_length want) as LN1. pose proof (udecZ_length (alloc_this_repeat d)) as LN2.
      assert (LPF : length (pass_fail ok) = 4%nat) by (destruct ok; reflexivity).
      eapply implMD_bind.
      { eapply (NOTE F K (sd_pc d (snd uf)) st m' s sv FMT_expect_alloc _ [PA_lu want; PA_lu (alloc_this_repeat d); PA_s (pass_fail ok)] P_FMT_ALLOC []);
          [ exact SP | exact MINV2 | exact SPR2 | exact DC2
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; rewrite !unsigned_lit by lia; split; [lia| split; [lia| split; [unfold pf_str; destruct ok; vm_compute; reflexivity| exact I]]]
          | unfold pass_fail; apply line_expect_alloc; lia
          | vm_compute; reflexivity
          | unfold zlength; rewrite !length_app, LPF; cbn [length DslBytes.s]; lia
          | unfold pass_fail; destruct ok; repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
          | apply bytes_at_nil; lia | unfold zlength, P_BANDC_OFF; cbn [length Z.of_nat]; lia | exact OB2 | exact FRM ]. }
      close_mid (addr! (AddrU.f_target_run + 0x26dc)) ED3 DC2.
      eapply (tr_Rwg _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) want (alloc_this_repeat d)); [lia| lia|]. fold ok. apply evt_done.
      split; [| rewrite ED3; apply dconst_vnote_d; exact DC2].
      do 23 eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eapply presP_trans; [exact PR2| eassumption]|]. rewrite ED3, vnote_d_n_fail. dvcbn. lia.
  Qed.
End FrValloc.
