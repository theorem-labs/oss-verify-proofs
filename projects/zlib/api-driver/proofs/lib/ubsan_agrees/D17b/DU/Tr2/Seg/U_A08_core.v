(*                      (api r2          UBSAN, pin                     , lps         ): the CORE of r2 UBSan arm 8
   [def_header]: the arm_stmtP-shaped theorem (RULING      the budget lift is du/ArmBud_r2, applied at the top) from
   - the entry and want_def (du/want_def_site_stmtO_r2,          ; 11-15 P_dhdrO.v dhdr_O's head),
   - the NULL-stream exit (DSL_SKIP) and the exit block target_run+0x256c into the accounting tail (du/acct_tailK_r2,
             tail_generic_r2, acct_from_tailK_r2; 11-15 P_dhdrO_x.v dhdr_exit),
   - the LIVE-stream body as the explicit premise [a8_body_stmt] of [u8_core_of_body] (proved separately: 11-15 P_dhdrO_r.v
     dhdr_ways and the stages under it).
   Machine segments: SegUA08.U_A08_seg (us0, us1). Section Hypotheses, each with its 11-15 source:
     LR_FRAME (arm_machP field lr_frame;    ; 11-15 P_dhdrO.v l.86-96 srep/trep laws -> LR_FRAME through LibRepP.lr_frame_ok),
     LR_VM (field lr_vm;    ; 11-15 lr_vm_ok, P_dhdrO.v l.99),
     want_def_site_stmtO_r2 (11-15 WD, P_dhdrO.v l.104),
     tail_generic_r2, acct_from_tailK_r2 (11-15 P_tails.tail_generic / P_infO_lib.acct_from_tailK, used by P_dhdrO_x.v l.80-90),
     Z8 (11-15 P_dhdrO.v l.110). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require BudLift ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require PA_wdnbO.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_tail U_A08_seg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma U8_ENTRY_arm : U8_ENTRY = P_ARM_ENTRY 8. Proof. vm_compute. reflexivity. Qed.

(** +0x256c: [li s7,255 ; li s4,8 ; j +0x2944]: the loop register file is whole again at the accounting tail *)
Lemma u8_jt : forall (Q : machine_state -> Prop) (SP cfg cfg_len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x26 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SP cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
        F (Z_to_bv 64 acct_tailK_r2.P_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
                   (Z_to_bv 64 P_FNV_BASIS) x20 x21 (Z_to_bv 64 (SP + P_VH_OFF)) x23 (Z_to_bv 64 PDSL_STATICS)
                   (Z_to_bv 64 (SP + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 U_TAILJ) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold plregs, acct_tailK_r2.P_TAIL_GENERIC, U_TAILJ in *.
  zstep. zstep. zstep. exact K.
Qed.

Section U8Core.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      arm_machP's lr_frame and lr_vm, over the free librep *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.

  (** 11-15 D17b/DP/Sp/P_arm_lib.v:76 (   ) *)
  Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
  Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

  (** 11-15 D17b/DP/Sp/P_dquery.v:285 presP_armA (   ), over the r2 UBSan arm window (winArmP: [SPF, +48), [SPF+64, +96),
      [SPF+144, +152), [SPF+264, +1208)) *)
  Lemma presP_armA : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 48)
                              \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 1208) \/ In iv S) W ->
    scr_ivs LA S -> presP F (winArmP F) m m'.
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 48) /\ ~ (ac_sp F + 264 <= x < ac_sp F + 1208)))
                            -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|F1]]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclient, winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [right; split; [lia| split; intros X; apply H2; [left| right; right; right]; lia]|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - unfold ralloc_static in NU. apply OUT; [lia|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

  (** the exit: at +0x256c with rc in s10, the op (8) in s5 and s3 / s6 / s8 / s9 / s11 the loop's: the arm's post for the
      accounting at rc (11-15 P_dhdrO_x.v dhdr_exit) *)
  Lemma u8_exit : forall (F : actxP) (d d9 : DS) (m m9 : mem) (st9 : PState) (c9 : vmc) (rcv : Z) (FR9 : bvmap 5 word) (fc9 : bv 32)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x23 x28 x29 x30 x31 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F d9 st9 m9 c9 -> pscratch F m9 -> presP F (winArmP F) m m9 -> dinv d9 -> arm_frame d d9 -> frm0 fc9 ->
    evt psegs (arm_postP librep hp F 8%N d m (wz (ac_gp F)) (wz RATP) (tt, account_fun 8 rcv d9) st9)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
               (wz P_FNV_BASIS) x20 (wz 8) (wz (ac_sp F + P_VH_OFF)) x23 (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END))
               (wz rcv) (wz 1) x28 x29 x30 x31)
          FR9 (wz U_TAILJ) fc9 None m9 (seg_rom psegs)).
  Proof.
    intros F d d9 m m9 st9 c9 rcv FR9 fc9 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x23 x28 x29 x30 x31
           AOK NOK NLE NSK RCB MC9 PSCR9 PRA9 DI9 AF9 FRM9.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 8%N d d9 m m9 st9 c9 rcv AOK NOK NLE NSK RCB MC9 PSCR9 PRA9 DI9 AF9)
      as (WFC9 & V9 & MEMI9 & SP0 & SPB & PRIME & TK).
    unfold wz in *.
    eapply (u8_jt _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) m9 FR9 fc9).
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 8 rcv);
      [lia| exact RCB| exact V9| exact PRIME| exact MEMI9|].
    exact (TK x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8) (Z_to_bv 64 rcv) x28 x29 x30 x31 FR9 fc9 FRM9).
  Qed.
End U8Core.
