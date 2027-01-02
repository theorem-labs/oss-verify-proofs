(*                       arm 27 (mutate) on r2 UBSAN, glue part 1: the skip exits. Route: 11-15 plain D17b/DP/Sp/P_fr_mut4.v
   mut_skip (w2 source, l.388) over the DU r2 libraries:       's D17b/DU/Tr2/Sp/P_fr_core (AINV, AINV_minvc, ainv_reframeL,
   pactx_parts) and       's DU site acct_post_t3788_r2 (                                 the join target_run+0x2928 with the op
   word at SPF+144, straight to arm_postP). r2 UBSan differences: the callees of the walk push frames below SPF (dsl_flag 16,
   dsl_hget 32), so the footprint predicate [win27] also allows [ac_lo, SPF); the arm's windows are the DU bands of winArmP. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslRunD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib P_fr_core.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA.   (* LAST: P27_SKIP *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the arm's write footprint at a skip exit: callee frames below SPF, or inside the DU arm windows (scratch [SPF, +48),
    [SPF+64, +96), [SPF+144, +152), line + V [SPF+264, SPF+1152)), never the constant bands *)
Definition win27 {rc : runConstT} (F : actxP) (iv : Z * Z) : Prop :=
  (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 48) \/ (ac_sp F + 64 <= fst iv /\ snd iv <= ac_sp F + 96)
  \/ (ac_sp F + 144 <= fst iv /\ snd iv <= ac_sp F + 152) \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 1152).

Section G1.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.

  #[local] Abbreviation mem := (word -> option byte).

  Lemma win27_presP : forall F st L W (m m' : mem), pactx_ok F -> RHEAP st (ac_lb F ++ L) m ->
    munch W m m' -> wmono psegs m m' -> Forall (win27 F) W -> presP F (winArmP F) m m'.
  Proof.
    intros F st L W m m' AOK HP MU WM FW a Ha HC.
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winArmP F x -> (x < ac_lo F \/ ac_sp F <= x) -> outside W x).
    { intros x Hx Hy. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst.
      split; [| apply IH; exact F2]. intros R. unfold win27 in F1. cbn [fst snd] in F1. apply Hx.
      unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF. lia. }
    unfold pclient, PRELRO_LO, GLOBALS_TOP in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [exact H2| right; exact H1].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      apply OUT; [unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF; lia| left; lia].
    - apply OUT; [unfold winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF; lia| left; lia].
  Qed.

  Lemma win27_bands : forall F W A n, Forall (win27 F) W ->
    (ac_sp F + 48 <= A /\ A + n <= ac_sp F + 64) \/ (ac_sp F + 96 <= A /\ A + n <= ac_sp F + 144) \/ (ac_sp F + 152 <= A /\ A + n <= ac_sp F + 264) ->
    disjoint_from W A n.
  Proof.
    intros F W A n FW HA. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst.
    unfold win27 in F1. cbn [fst snd] in F1. split; [lia| apply IH; exact F2].
  Qed.

  (** any skip exit (s10 = 2) at the join target_run+0x2928, memory changed only on [win27], the op index at SPF+144: the arm's
      post with the accounted state of [dS] (P_fr_mut4.v l.388 mut_skip, through acct_post_t3788_r2) *)
  Lemma mut_skipU : forall F (d dS : DS) st (m mS : mem) (c cS : vmc) LA LBL errv W
      (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc -> AINV librep hp F d st m c LA LBL errv -> dinv d ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    munch W m mS -> wmono psegs m mS -> Forall (win27 F) W -> mem_inv psegs mS -> stk psegs mS (ac_lo F) (ac_sp F) ->
    VAT psegs mS (ac_sp F + P_V_OFF) cS -> vm_rel hp (ac_pay F) (ac_cfg F) dS cS -> vm_wf dS -> mv_arena cS = mv_arena c -> mv_h cS = mv_h c ->
    d_arena dS = d_arena d -> d_h dS = d_h d -> d_t dS = d_t d -> d_blocks dS = d_blocks d ->
    d_prog dS = d_prog d -> d_cfg dS = d_cfg d -> d_sched32 dS = d_sched32 d -> d_alloc_n dS = d_alloc_n d -> d_live dS = d_live d ->
    mf 0 d dS -> pscratch F mS -> rw_cells psegs mS (ac_sp F + 144) [C8 (wz 27)] ->
    evt psegs (acct_goal librep hp F 27 d dS m st 2)
      (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
               (wz (ac_sp F + P_VH_END)) (wz 2) y27 y28 y29 y30 y31) FR (wz P27_SKIP) fc None mS (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK FRM AI DINV NOK NLE NSK MU WM FW MIS STS VS RELS WFS EAR EHV EA EH ET EB EP EC ES EN EL MF PSC OPC.
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof AI as (V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (BANDS : PCONSTS_any F mS).
    { destruct BAND as (af & rp & BD). exists af, rp. unfold PCONSTS in *. destruct BD as (BC & BA & BB).
      split; [| split].
      - eapply rw_cells_transport; [exact BC| exact MU| exact WM|]. apply (win27_bands F); [exact FW|]. unfold P_BANDC_OFF. cbn. left. lia.
      - eapply rw_cells_transport; [exact BA| exact MU| exact WM|]. apply (win27_bands F); [exact FW|]. unfold P_BAND_OFF. cbn. right; left. lia.
      - eapply rw_cells_transport; [exact BB| exact MU| exact WM|]. apply (win27_bands F); [exact FW|]. unfold P_BANDB_OFF.
        rewrite const_cellsB_size. right; right. lia. }
    assert (WB : wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF)).
    { unfold wbelow, P_LOCALS_OFF. eapply Forall_impl; [| exact FW]. intros [l h] X. unfold win27 in X. cbn [fst snd] in X |- *. lia. }
    assert (AI2 : AINV librep hp F dS st mS cS LA LBL errv).
    { eapply (ainv_reframeL librep hp LR_FRAME LR_VM F d dS st m mS W c cS LA LBL errv);
        first [exact AI| exact AOK| exact BANDS| exact MU| exact WM| exact WB| exact MIS| exact STS| exact VS| exact RELS| exact WFS| exact EAR| exact EHV
              | exact EA| exact EH| exact ET| exact EB| exact EP| exact EC| exact ES| exact EN]. }
    change (Z.of_N 27) with 27 in *.
    apply (acct_post_t3788_r2 LR_FRAME LR_VM F 27%N d dS m mS st cS 2).
    - unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
      split; [exact (AINV_minvc librep hp F dS st mS cS LA LBL errv AI2)|]. split; [exact PSC|].
      split; [eapply (win27_presP F st (LA ++ LBL) W); [exact AOK| exact HP| exact MU| exact WM| exact FW]|].
      split. { destruct DINV as [W0 L0 A0 H0 HB HID]. constructor; [exact WFS| rewrite EL, EA; exact L0| rewrite EA; exact A0| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID]. }
      split; [eapply mf_arm_frame; [exact MF| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FRM].
    - unfold P_OP_SPILL. exact OPC.
  Qed.
End G1.
