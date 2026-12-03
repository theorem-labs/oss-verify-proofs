(*                         proof of target_run segment P_S05_J = frag_J_stmtP (D17b/DP/Tr2/Seg/P_S05_J.v, md5         ),
   api r2          PLAIN (pin            ), lps           Entry target_run+0x3b30 (join); exits target_run+0x39c (loop head) and
   target_run+0x3c84 (teardown head, through dsl_unreached's empty entry target_run+0x3c00).
   Port of the 11-15 route:
   - the walks: tr_JN (11-15 D17b/DP/Sp/P_tr_L.v:52-79) and tr_U0_entry (11-15 D17b/DP/Sp/P_tr_U0.v:82-96) carried to r2 are
              's D17b/DP/Tr2/Seg/SP1Walk (md5         , l.24 and l.54;           ), imported from      , where        built it
     (PARTIAL-L0,       ). In r2, V is at SPF+520. The two loads read V+32 (frame_end) and V+8 (prog_len), at SPF+552 and
     SPF+528. The store V.pc := frame_end writes SPF+536.
   - the fragment proof frag_J_proof (11-15 D17b/DP/Sp/P_fr_loop.v:94-135) with its helper minv_machine (P_fr_loop.v:51-72),
     carried to r2 (frame 1328, lregsP, footprint [SPF+536, SPF+544)).
   Section hypothesis (RULING    , the 11-15 one, P_fr_loop.v:46): AMP : arm_machP over the r2 record Tr2/ArmStmtP; the proof uses
   its fields lr_frame and lr_vm only (as 11-15, P_fr_loop.v:120). Nothing else.
   Frame library: D17b/DP/Tr2/Pf/P_fr_lib (          ; since            C1 md5         ), read only, as built in      
   (           ,    ). pactx_ok (7 conjuncts since C1) is opened with decompose, so its conjunct count does not matter here.
   Symbol + offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SP1Walk.   (* tr_JN, tr_U0_entry (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S05_J.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ------------------------------------------------------------------ *)
(** ** The fragment                                                      *)
(* ------------------------------------------------------------------ *)
Section FrJ.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** RULING      the 11-15 Section hypothesis (P_fr_loop.v:46), over the r2 record Tr2/ArmStmtP.arm_machP; the proof uses
      its fields lr_frame and lr_vm only (as 11-15, P_fr_loop.v:120) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** minv_machine (11-15 P_fr_loop.v:51, frame 1328): everything the walk wants, out of the opened invariant *)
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
    (* pactx_ok opened by [decompose], so a further conjunct (RULING R6: pk_cfg (ac_k F) = ac_cfg F) does not break it *)
    assert (INB : In (ac_buf F) (ac_lb F)) by (unfold pactx_ok in AOK; tauto).
    pose proof AOK as AOK'. unfold pactx_ok in AOK'. decompose [and] AOK'. clear AOK'.
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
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

  (** the side goals [minv_reframe] leaves, by shape (11-15 P_fr_loop.v:78) *)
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

  (** ** frag_J (11-15 P_fr_loop.v:94 frag_J_proof) *)
  Lemma frag_J_proof : frag_J_stmtP librep hp.
  Proof.
    unfold frag_J_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc SP MI SPR DC.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (proj1 SP) as AOK. pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    lazymatch goal with |- evt _ ?Q _ => set (POST := Q) end.
    (* the common end of both exits: the post, from V.pc := frame_end at SPF+536 *)
    assert (KK : forall m' (pcx flag : Z) (y19 : word),
      VAT psegs m' (ac_sp F + P_V_OFF) (set_pc c (mv_frame_end c)) -> munch [(ac_sp F + 536, ac_sp F + 544)] m m' -> wmono psegs m m' ->
      mem_inv psegs m' ->
      pcx = (if d_fe d <? zlength (d_prog d) then P_LOOP_HEAD else P_TD_HEAD) -> flag = (if d_fe d <? zlength (d_prog d) then 1 else 0) ->
      y19 = (if d_fe d <? zlength (d_prog d) then x19 else Z_to_bv 64 16) ->
      evt psegs POST
        (MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
                    (Z_to_bv 64 flag) (Z_to_bv 64 (mv_frame_end c)) (Z_to_bv 64 (mv_prog_len c)) x13 x14 x15 x16 x17 x18 y19
                    (Z_to_bv 64 255) x28 x29 x30 x31)
            FR (Z_to_bv 64 pcx) fc None m' (seg_rom psegs))).
    { intros m' pcx flag y19 V' MU WM MI' -> -> ->. apply evt_done. unfold POST. exists m'. rewrite E2, E5.
      split; [reflexivity|]. split; [| split].
      - eapply (minv_reframe librep hp (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d (sd_pc d (d_fe d)) st m m' _ c
                  (set_pc c (mv_frame_end c)) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1
                    | exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AUX| exact MU| exact WM| exact MI'| exact V'| reflexivity].
        all: reframe_sides.
        + eapply spriv_band. eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia].
        + vm_rel_from REL.
        + destruct WF; constructor; dvcbn; try assumption. dvcbn_in vw_cur. lia.
      - eapply spriv_frame; [exact SPR| exact MU| exact WM| cbn; lia| cbn; lia].
      - eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow; repeat constructor; cbn; lia]. }
    unfold lregsP, wz.
    eapply (tr_JN _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c m FR fc); [lia| lia| exact V| exact WFC| exact MEMI| |].
    - intros m' LT V' MU WM MI'. rewrite E2, E5 in LT.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'| | |]; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity.
    - intros m' GE V' MU WM MI'. rewrite E2, E5 in GE.
      eapply (tr_U0_entry _ (ac_sp F) _ _ 0); [lia| | intros E; exfalso; lia]. intros _.
      eapply KK; [exact V'| exact MU| exact WM| exact MI'| | |]; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity.
  Qed.
End FrJ.

(** the closed top statement *)
Definition P_S05_J_top : Prop :=
  forall (rc : runConstT) zstepD zkill_def zkill_inf zser_def zser_inf librep hp,
    arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp -> @frag_J_stmtP rc librep hp.
Lemma P_S05_J_proof : P_S05_J_top.
Proof. intros rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP. exact (frag_J_proof zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP). Qed.
(* Print Assumptions P_S05_J_proof: in the seat's check file chkj/Chk_P_S05_J.v (RULING      the command alone takes about 2.7 s) *)
