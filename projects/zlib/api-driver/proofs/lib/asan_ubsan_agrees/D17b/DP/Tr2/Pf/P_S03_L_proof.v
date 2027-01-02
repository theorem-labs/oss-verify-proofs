(*                         PROOF of the target_run segment P_S03_L (api r2          PLAIN, pin            , lps         ):
   frag_L0x_stmtP and frag_L0_stmtP of D17b/DP/Tr2/Seg/P_S03_L.v (fixed statement, not edited), entry target_run+0x39c,
   exits target_run+0x3c00 (budget spent), target_run+0x3c8 (raw = 255), target_run+0x400 (dispatch); 11 instructions.
   Port of the 11-15 proof                                                                          (minv_machine, hbyte_fetchZ,
   fetchZ_snd, frame_hdr_fun_hdrZ, l0_pre, frag_L0x_proof, frag_L0_proof), text from the plain-tactic w2 source of the same.
   r2 changes: V at SPF+520 (11-15: +536), frame 1328 (11-15: 1344), the r2 loop register file (PSpFrame.plregs: s4..s10 fixed,
   no x26 binder), the header call's return address P_HDR_RA = target_run+0x3b4.
   The machine walk of target_run+0x39c .. target_run+0x3c4 (ld step_max ; ld budget ; bltu ; [j target_run+0x3c00] ; addi a0 = V ;
   jal dsl_frame_hdr ; ld budget ; sw nbits := 0 ; addi ; sd budget ; bne a0,s11) is          's SP1Walk.tr_LH (RULING    ),
   with dsl_frame_hdr's contract H_frame_hdr2.P_dsl_frame_hdr_spec (proved there).
   Premises (        R1,    ): the Section hypothesis AMP : arm_machP, as the 11-15 P_fr_loop.v:48.
   Imported, read only: w2 D17b/DP/Tr2/Pf/P_fr_lib (   ,    ),                              H_frame_hdr2          and
   SP1Walk          (   ; compiled here as md5-identical copies at their tree path D17b/DP/Tr2/Seg). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import H_frame_hdr2 SP1Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_S03_L.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section SegL.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the 11-15 hypothesis (P_fr_loop.v:48); the proof uses its fields lr_frame and lr_vm only *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  (* ------------------------------------------------------------------ *)
  (** ** the opened invariant (11-15 P_fr_loop.v:53; r2 frame 1328) *)
  (* ------------------------------------------------------------------ *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrP.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1328 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.   (*            C1: 7 conjuncts *)
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  Ltac open_minv MI :=
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).

  (** the side goals [minv_reframe] leaves, by shape (11-15 P_fr_loop.v) *)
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

  (* ------------------------------------------------------------------ *)
  (** ** the header decoder in the two vocabularies (11-15 P_fr_loop.v:94-110) *)
  (* ------------------------------------------------------------------ *)
  Lemma hbyte_fetchZ : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
    hbyte (zlength prog) (to_bytes prog) p = fetchZ prog p.
  Proof.
    intros prog p FB Hp. unfold hbyte, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
    rewrite zbyte_at_to_bytes by assumption. reflexivity.
  Qed.

  Lemma fetchZ_snd : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
  Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

  Lemma frame_hdr_fun_hdrZ : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
    frame_hdr_fun (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
  Proof.
    intros prog pc FB Hpc. unfold frame_hdr_fun, hdrZ.
    rewrite (hbyte_fetchZ prog pc) by assumption. pose proof (fetchZ_snd prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
    rewrite (hbyte_fetchZ prog p1) by (try assumption; lia). pose proof (fetchZ_snd prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
    destruct (lenb =? 255).
    - rewrite (hbyte_fetchZ prog p2) by (try assumption; lia). pose proof (fetchZ_snd prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
      rewrite (hbyte_fetchZ prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
    - reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** frag_L0x / frag_L0 (11-15 P_fr_loop.v:112-130) *)
  (* ------------------------------------------------------------------ *)
  (** what tr_LH wants besides the V chunk, out of the opened invariant *)
  Lemma l0_pre : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ hdr_pre (ac_sp F + 520) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold P_V_OFF in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold hdr_pre. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  Lemma frag_L0x_proof : frag_L0x_stmtP librep hp.
  Proof.
    unfold frag_L0x_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc SP MI DC EXH.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    unfold lregsP, wz, P_V_OFF in *.
    eapply (tr_LH _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc); [lia| lia| exact V| exact PB| exact MEMI| exact PRE| exact BUD| | |].
    - intros _. apply evt_done. rewrite E10, E11. reflexivity.
    - intros m' y12 y13 y14 y15 y16 y17 BLT. exfalso. rewrite E10, E11 in BLT. lia.
    - intros m' y12 y13 y14 y15 y16 y17 BLT. exfalso. rewrite E10, E11 in BLT. lia.
  Qed.

  Lemma frag_L0_proof : frag_L0_stmtP librep hp.
  Proof.
    unfold frag_L0_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc SP MI SPR DC LIVE VR.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR.
    unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
    pose proof (frame_hdr_fun_hdrZ (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1) ltac:(lia)) as HF.
    unfold l0_d, hdr_d.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    pose proof (frame_hdr_fun_bounds (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as HB.
    unfold hdr_raw, hdr_pc, hdr_fe in HB. rewrite HF in HB. destruct HB as (HB1 & HB2 & HB3).
    unfold lregsP, wz, P_V_OFF in *.
    (* the common continuation *)
    assert (KK : forall m' (y12 y13 y14 y15 y16 y17 : word) (pcx : Z),
      VAT psegs m' (ac_sp F + 520) (l0_vmc c (to_bytes (d_prog d))) ->
      munch (lh_fp (ac_sp F)) m m' -> wmono psegs m m' -> mem_inv psegs m' -> pcx = (if raw =? 255 then P_VOP_HEAD else P_DISPATCH) ->
      evt psegs (fun ms' => exists (z12 z13 z14 z15 z16 z17 : word) (m'0 : word -> option byte),
          ms' = MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (Z_to_bv 64 P_HDR_RA) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
                        (Z_to_bv 64 raw) (Z_to_bv 64 (d_budget d + 1)) z12 z13 z14 z15 z16 z17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                   FR (Z_to_bv 64 (if raw =? 255 then P_VOP_HEAD else P_DISPATCH)) fc None m'0 (seg_rom psegs)
          /\ 0 <= raw < 256
          /\ MINV F (sd_budget (sd_nbits (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') 0) (d_budget (sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe') + 1)) st m'0
          /\ spriv F s sv m'0 /\ presP F (winF F) m m'0)
        (MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (Z_to_bv 64 P_HDR_RA) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
                  (Z_to_bv 64 raw) (Z_to_bv 64 (mv_budget c + 1)) y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
            FR (Z_to_bv 64 pcx) fc None m' (seg_rom psegs))).
    { intros m' y12 y13 y14 y15 y16 y17 pcx V' MU WM MI' ->. apply evt_done. exists y12, y13, y14, y15, y16, y17, m'. rewrite E11. split; [reflexivity|]. split; [lia|].
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| unfold lh_fp; cbn; lia]).
      split; [| split].
      - eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d _ st m m' _ c (l0_vmc c (to_bytes (d_prog d))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (unfold lh_fp); reframe_sides.
        + eapply spriv_band. eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold lh_fp; cbn; lia| unfold lh_fp; cbn; lia].
        + unfold l0_vmc, hdr_post_vmc, hdr_pc, hdr_fe. rewrite E2, E3, HF. vm_rel_from REL.
        + unfold l0_vmc, hdr_post_vmc. destruct WF; constructor; dvcbn; try assumption; try lia. all: (dvcbn_in vw_cur; lia).
      - eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold lh_fp; cbn; lia| unfold lh_fp; cbn; lia].
      - eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold lh_fp, wbelow; repeat constructor; cbn; lia]. }
    eapply (tr_LH _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c (to_bytes (d_prog d)) m FR fc); [lia| lia| exact V| exact PB| exact MEMI| exact PRE| exact BUD| | |].
    - intros EXH. exfalso. rewrite E10, E11 in EXH. lia.
    - intros m' y12 y13 y14 y15 y16 y17 BLT E255 V' PB' MU WM MI'. unfold hdr_raw in E255. rewrite E2, E3, HF in E255. rewrite <- E255 at 1.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'|]. rewrite E255, Z.eqb_refl. reflexivity.
    - intros m' y12 y13 y14 y15 y16 y17 BLT N255 V' PB' MU WM MI'. unfold hdr_raw in N255 |- *. rewrite E2, E3, HF in N255 |- *.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'|]. rewrite (proj2 (Z.eqb_neq _ _) N255). reflexivity.
  Qed.

  (** the segment: both fixed statements *)
  Theorem P_S03_L_proof : frag_L0x_stmtP librep hp /\ frag_L0_stmtP librep hp.
  Proof. split; [exact frag_L0x_proof| exact frag_L0_proof]. Qed.
End SegL.
(* Print Assumptions P_S03_L_proof: in Chk_P_S03_L.v (    size gate: the command alone takes over 2 s here). *)
