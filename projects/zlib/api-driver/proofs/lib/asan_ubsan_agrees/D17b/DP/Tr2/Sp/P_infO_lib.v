(*                    D17b/DP/Tr2/Sp/P_infO_lib.v = the accounting-tail part of 11-15 D17b/DP/Sp/P_infO_lib.v (og_t3788 l.188,
   og_t26c0 l.205, acct_from_tailK l.243) and of 11-15 D17b/DP/Sp/P_arm_lib.v (acct_postL l.368), retargeted to the r2 vocabulary
   (RULING      same module and lemma names;        agreed acct_postL is ported here). Proves the remaining statements of
                                 (og_t3788, og_t3788b, og_t3788c, og_t26c0, tail_rc1_hn, acct_from_tailK) and every statement of
                                (acct_post_generic, _cnt, _rc0, _rc1hn, _t26c0, _t3788, _t3788b, _t3788c).
   ROUTE: the 11-15 proofs step for step at the r2 offsets (symbol + offset only): +0x3958 / +0x3960 / +0x3964 (the reload block,
   then +0x3acc), +0x2470 (then +0x247c), +0x2a60 (then +0x2a6c). acct_postL: the 11-15 text over Tr2/ArmStmtP; the r2 band is
   two cells (band A at SPF+80, the prime at SPF+272), so PCONSTS_any is transported cell by cell.
   Imports: the built w2 modules, Tr2/Pf/P_fr_lib (minv_reframe, presP_trans),         's D17b/DP/Tr2/Sp/P_fr_core
   (md5           aminv_machine, presP_of_munch_in, pscratch_frame, fnv_fold2_acct, norm_rc_small), and       's sites and
   Tr2/Sp/P_tails. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Bytes MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslRunD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_fr_core.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_minv PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_tails.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** tail entries (machine)                                             *)
(* ===================================================================== *)
(** og_t3788 (r2 +0x3958): ld s10,80(sp); ld s6,208(sp); ld s8,256(sp); li s5,1; add s4,sp,712; ld s3,264(sp); j +0x3acc *)
Lemma og_t3788 : og_t3788_r2_stmt.
Proof.
  unfold og_t3788_r2_stmt. intros until x31. intros SP0 SPB OPR MI PC OPC K.
  destruct PC as [PCA PCB]. unfold const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME, PDSL_STATICS in PCA, PCB.
  unfold P_T3788, P_TAIL_GENERIC, P_HN_OFF, P_VH_OFF, P_TR_FRAME, PDSL_STATICS in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** NEW r2 entry +0x3960: ld s8,256(sp); li s5,1; add s4,sp,712; ld s3,264(sp); j +0x3acc *)
Lemma og_t3788b : og_t3788b_r2_stmt.
Proof.
  unfold og_t3788b_r2_stmt. intros until x31. intros SP0 SPB OPR MI PC OPC K.
  destruct PC as [PCA PCB]. unfold const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME, PDSL_STATICS in PCA, PCB.
  unfold P_T3788B, P_TAIL_GENERIC, P_HN_OFF, P_VH_OFF, P_TR_FRAME, PDSL_STATICS in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** NEW r2 entry +0x3964: li s5,1; add s4,sp,712; ld s3,264(sp); j +0x3acc *)
Lemma og_t3788c : og_t3788c_r2_stmt.
Proof.
  unfold og_t3788c_r2_stmt. intros until x31. intros SP0 SPB OPR MI OPC K.
  unfold P_T3788C, P_TAIL_GENERIC, P_HN_OFF, P_VH_OFF, P_TR_FRAME in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

(** og_t26c0 (r2 +0x2470): ld a0,680(sp); ld a1,264(sp); xor a0,a0,a1 (then +0x247c) *)
Lemma og_t26c0 : og_t26c0_r2_stmt.
Proof.
  unfold og_t26c0_r2_stmt. intros until x31. intros SP0 SPB OPR MI WF V OPC K.
  unfold P_T26C0, P_TAIL_RC2, P_HN_OFF, P_V_OFF, P_TR_FRAME in *.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof V as V0. vat_open V0.
  zstep. zstep. zstep. rewrite ?Z_to_bv_mod64'. exact K.
Qed.

(** NEW r2: tail_rc1_hn (+0x2a60, the return point of the note_msg call at +0x2a5c): ld a0,680(sp); ld a1,264(sp);
    xor a0,a0,a1 (then +0x2a6c) *)
Lemma tail_rc1_hn : tail_rc1_hn_r2_stmt.
Proof.
  unfold tail_rc1_hn_r2_stmt. intros until x31. intros SP0 SPB OPR MI WF V OPC K.
  unfold P_TAIL_RC1_HN, P_TAIL_RC1, P_HN_OFF, P_V_OFF, P_TR_FRAME in *.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof V as V0. vat_open V0.
  zstep. zstep. zstep. rewrite ?Z_to_bv_mod64'. exact K.
Qed.

(* ===================================================================== *)
(** ** the arm's post from a tail's entry (11-15 P_arm_lib.acct_postL, P_infO_lib.acct_from_tailK) *)
(* ===================================================================== *)
Section AcctLib.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the law texts (fields of Tr2/ArmStmtP.arm_machP), as 11-15 P_arm_lib's Section hypotheses, same names *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.

  #[local] Abbreviation MINVc := (MemInvPc librep hp).

  (** 11-15 P_arm_lib.v l.368: P_tails' [tailK] continuation at the [MemInvP] level *)
  Lemma acct_postL : forall F (k : N) (d d4 : DS) m0 m4 m5 (gp tp : word) st (c : vmc) (rcv : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc -> 0 <= rcv <= 2 ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MINVc F d4 st m4 c -> pscratch F m4 -> presP F (winArmP F) m0 m4 -> dinv d4 -> arm_frame d d4 ->
    VAT psegs m5 (ac_sp F + P_V_OFF) (acct_vmc c (Z.of_N k) rcv) -> munch (tail_fp (ac_sp F)) m4 m5 -> wmono psegs m4 m5 -> mem_inv psegs m5 ->
    arm_postP librep hp F k d m0 gp tp (tt, account_fun (Z.of_N k) rcv d4) st
      (MS (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
          FR (wz P_ARM_EXIT) fc None m5 (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK GP TP FRM RCB NOK NLE NSK MIc SCR PR DINV AF V5 MU5 WM5 MI5.
    destruct MIc as (LA' & LBL' & errv' & V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (aminv_machine hp F d4 st m4 c LA' LBL' AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    rewrite tail_fp_lit in MU5. subst gp tp.
    unfold arm_postP. exists x1, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x27, x28, x29, x30, x31, FR, fc, m5.
    split; [reflexivity|]. split; [exact FRM|].
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU5| exact WM5| cbn; lia]).
    split; [| split; [| split]].
    - eapply (minv_reframe librep hp LR_FRAME LR_VM F d4 _ st m4 m5 _ c (acct_vmc c (Z.of_N k) rcv) LA' LBL' errv');
        try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU5| exact WM5| exact MI5| exact V5| exact ST5| reflexivity].
      all: try (unfold zlength in *; lia).
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; lia).
      all: try (cbn [fst snd]; unfold account_fun; cbv zeta; destruct (norm_rc rcv =? DSL_OK); [| destruct (norm_rc rcv =? DSL_LIBERR)]; dvcbn; reflexivity).
      + destruct BAND as (af & rp & BA & BB). exists af, rp. unfold PCONSTS in *. split.
        * eapply rw_cells_transport; [exact BA| exact MU5| exact WM5| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia].
        * eapply rw_cells_transport; [exact BB| exact MU5| exact WM5| unfold P_PRIME_OFF; cbn; lia].
      + unfold acct_vmc, account_fun. rewrite (norm_rc_small rcv) by exact RCB. rewrite fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
        destruct (Z.eqb_spec rcv 0); [subst rcv|destruct (Z.eqb_spec rcv 1); [subst rcv|]]; cbn [orb Z.eqb]; vm_rel_from REL.
      + pose proof (acct_digest_range (d_digest d4) (Z.of_N k) rcv) as DR0.
        unfold account_fun. rewrite (norm_rc_small rcv) by exact RCB. rewrite fnv_fold2_acct. unfold DSL_OK, DSL_LIBERR.
        pose proof (af_n_ok _ _ AF) as AN1. pose proof (af_n_liberr _ _ AF) as AN2. pose proof (af_n_skip _ _ AF) as AN3. pose proof (af_budget _ _ AF) as AB0.
        destruct WF; destruct (Z.eqb_spec rcv 0); [subst rcv|destruct (Z.eqb_spec rcv 1); [subst rcv|]]; constructor; dvcbn; try assumption; try lia.
    - eapply pscratch_frame; [exact SCR| exact MU5| exact WM5|]. unfold P_BAND_OFF, P_HN_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
      repeat constructor; cbn; lia.
    - eapply presP_trans; [exact PR|]. eapply (presP_of_munch_in F st (LA' ++ LBL')); [exact HP| lia| exact MU5| exact WM5|].
      unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF. constructor; [cbn; intros; lia|]. constructor; [cbn; intros; lia| constructor].
    - unfold fl_rel. exists rcv, d4. split; [exact RCB|]. split; [exact DINV|]. split; [exact AF|]. reflexivity.
  Qed.
End AcctLib.

(** 11-15 P_infO_lib.v l.243: the accounting from a tail's entry facts, over any arm k and the free librep / hp *)
Lemma acct_from_tailK {rc : runConstT} : forall librep hp, acct_from_tailK_r2_stmt librep hp.
Proof.
  intros librep hp LRF LRV. intros F k d d4 m0 m4 st c rcv AOK NOK NLE NSK RCB MIc SCR PR DINV AF.
  pose proof MIc as (LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
  pose proof (aminv_machine hp F d4 st m4 c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
  split; [exact WFC|]. split; [exact V|]. split; [exact MEMI|]. split; [unfold P_TR_FRAME in *; lia|]. split; [unfold P_TR_FRAME in *; lia|].
  split; [destruct BAND as (af & rp & BA & BB); exact BB|].
  intros until fc. intros FRM m5 y10 y11 y12 V5 MU5 WM5 MI5. apply evt_done.
  eapply (acct_postL librep hp LRF LRV F k d d4 m0 m4 m5);
    first [exact AOK| reflexivity| exact FRM| exact RCB| exact NOK| exact NLE| exact NSK| exact MIc| exact SCR| exact PR| exact DINV| exact AF| exact V5| exact MU5| exact WM5| exact MI5].
Qed.

(* ===================================================================== *)
(** ** the arm-level corollaries (                            )            *)
(* ===================================================================== *)
Section AcctPost.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma acct_post_generic : acct_post_generic_r2_stmt librep hp.
  Proof.
    unfold acct_post_generic_r2_stmt. intros LRF LRV F k d d4 m0 m4 st c rcv ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 FR fc PRE.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c rcv AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    pose proof (tail_generic (acct_goal librep hp F k d d4 m0 st rcv) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k) rcv) as TG.
    unfold plregs in TG. unfold arm_regsP, wz.
    eapply TG; [lia| exact RCB| exact V| exact PRM| exact MI|]. apply TK. exact FRM.
  Qed.

  Lemma acct_post_cnt : acct_post_cnt_r2_stmt librep hp.
  Proof.
    unfold acct_post_cnt_r2_stmt. intros LRF LRV F k d d4 m0 m4 m st c rcv ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc PRE.
    intros VM MU WM MIm.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c rcv AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    unfold arm_regsP, wz.
    destruct (Z.eq_dec rcv 0) as [E0|N0]; [|destruct (Z.eq_dec rcv 1) as [E1|N1]].
    - subst rcv. pose proof (cnt_ok (acct_goal librep hp F k d d4 m0 st 0) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m (Z.of_N k)) as CN.
      unfold plregs in CN. unfold P_CNT. cbn [Z.eqb]. eapply CN; [exact VM| exact MU| exact WM| exact MIm|]. apply TK. exact FRM.
    - subst rcv. pose proof (cnt_liberr (acct_goal librep hp F k d d4 m0 st 1) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m (Z.of_N k)) as CN.
      unfold plregs in CN. unfold P_CNT. cbn [Z.eqb]. eapply CN; [exact VM| exact MU| exact WM| exact MIm|]. apply TK. exact FRM.
    - assert (E2 : rcv = 2) by lia. subst rcv.
      pose proof (cnt_skip (acct_goal librep hp F k d d4 m0 st 2) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m (Z.of_N k)) as CN.
      unfold plregs in CN. unfold P_CNT. cbn [Z.eqb]. eapply CN; [exact VM| exact MU| exact WM| exact MIm|]. apply TK. exact FRM.
  Qed.

  Lemma acct_post_rc0 : acct_post_rc0_r2_stmt librep hp.
  Proof.
    unfold acct_post_rc0_r2_stmt. intros LRF LRV F k d d4 m0 m4 st c ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s11 t3 t4 t5 t6 FR fc PRE.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c 0 AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    pose proof (tail_rc0_s3 (acct_goal librep hp F k d d4 m0 st 0) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k)) as TR.
    unfold plregs in TR. unfold arm_regsP, wz.
    eapply TR; [lia| exact V| exact MI|]. apply TK. exact FRM.
  Qed.

  Lemma acct_post_rc1hn : acct_post_rc1hn_r2_stmt librep hp.
  Proof.
    unfold acct_post_rc1hn_r2_stmt. intros LRF LRV F k d d4 m0 m4 st c ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc PRE OPC.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c 1 AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    pose proof (tail_rc1 (acct_goal librep hp F k d d4 m0 st 1) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k)) as TR.
    unfold plregs in TR. unfold arm_regsP, wz in *.
    eapply (tail_rc1_hn _ (ac_sp F) c (Z.of_N k)); [exact SP0| exact SPB| lia| exact MI| exact WFC| exact V| exact OPC|].
    eapply TR; [lia| exact V| exact PRM| exact MI|]. apply TK. exact FRM.
  Qed.

  Lemma acct_post_t26c0 : acct_post_t26c0_r2_stmt librep hp.
  Proof.
    unfold acct_post_t26c0_r2_stmt.
    intros LRF LRV F k d d4 m0 m4 st c ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s11 t3 t4 t5 t6 FR fc PRE OPC.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c 2 AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    pose proof MIc as (LA & LBL & errv & _ & _ & _ & BAND & _).
    destruct BAND as (af & rp & BAND).
    pose proof (tail_rc2 (acct_goal librep hp F k d d4 m0 st 2) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k) (ac_k F) af rp) as TR.
    unfold plregs in TR. unfold wz in *.
    eapply (og_t26c0 _ (ac_sp F) c (Z.of_N k)); [exact SP0| exact SPB| lia| exact MI| exact WFC| exact V| exact OPC|].
    eapply TR; [lia| exact V| exact BAND| exact MI|]. apply TK. exact FRM.
  Qed.

  Lemma acct_post_t3788 : acct_post_t3788_r2_stmt librep hp.
  Proof.
    unfold acct_post_t3788_r2_stmt.
    intros LRF LRV F k d d4 m0 m4 st c rcv ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 t3 t4 t5 t6 FR fc PRE OPC.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & PKC).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c rcv AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    pose proof MIc as (LA & LBL & errv & _ & _ & _ & BAND & _).
    destruct BAND as (af & rp & BAND).
    pose proof (tail_generic (acct_goal librep hp F k d d4 m0 st rcv) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k) rcv) as TG.
    unfold plregs in TG. unfold wz in *.
    eapply (og_t3788 _ (ac_sp F) (ac_k F) af rp (Z.of_N k)); [exact SP0| exact SPB| lia| exact MI| exact BAND| exact OPC|]. rewrite PKC.
    eapply TG; [lia| exact RCB| exact V| exact PRM| exact MI|]. apply TK. exact FRM.
  Qed.

  Lemma acct_post_t3788b : acct_post_t3788b_r2_stmt librep hp.
  Proof.
    unfold acct_post_t3788b_r2_stmt.
    intros LRF LRV F k d d4 m0 m4 st c rcv ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 t3 t4 t5 t6 FR fc PRE OPC.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c rcv AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    pose proof MIc as (LA & LBL & errv & _ & _ & _ & BAND & _).
    destruct BAND as (af & rp & BAND).
    pose proof (tail_generic (acct_goal librep hp F k d d4 m0 st rcv) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k) rcv) as TG.
    unfold plregs in TG. unfold wz in *.
    eapply (og_t3788b _ (ac_sp F) (ac_k F) af rp (Z.of_N k)); [exact SP0| exact SPB| lia| exact MI| exact BAND| exact OPC|].
    eapply TG; [lia| exact RCB| exact V| exact PRM| exact MI|]. apply TK. exact FRM.
  Qed.

  Lemma acct_post_t3788c : acct_post_t3788c_r2_stmt librep hp.
  Proof.
    unfold acct_post_t3788c_r2_stmt.
    intros LRF LRV F k d d4 m0 m4 st c rcv ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc PRE OPC.
    destruct PRE as (AOK & NOK & NLE & NSK & RCB & KB & MIc & SCR & PR & DINV & AF & FRM).
    destruct (acct_from_tailK librep hp LRF LRV F k d d4 m0 m4 st c rcv AOK NOK NLE NSK RCB MIc SCR PR DINV AF)
      as (WFC & V & MI & SP0 & SPB & PRM & TK).
    pose proof (tail_generic (acct_goal librep hp F k d d4 m0 st rcv) (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k) rcv) as TG.
    unfold plregs in TG. unfold wz in *.
    eapply (og_t3788c _ (ac_sp F) (Z.of_N k)); [exact SP0| exact SPB| lia| exact MI| exact OPC|].
    eapply TG; [lia| exact RCB| exact V| exact PRM| exact MI|]. apply TK. exact FRM.
  Qed.
End AcctPost.

(* ===================================================================== *)
(** ** the other shared pieces of the inlined inflate arms (11-15 P_infO_lib.v l.52-180, l.263-298), r2 frame.
       r2 bands: the 11-15 hn + S band [SPF+288, SPF+536) is on r2 the op spill (hn) cell [SPF+264, +272) and the line band
       [SPF+280, +520), with the FNV prime cell [SPF+272, +280) between them (not the arm's: outside winArmP). The 11-15
       dlen word at SPF+296 is at SPF+280 (P_S_OFF) on r2 (target_run's [add a?,sp,280] call sites). *)
(* ===================================================================== *)
(** l.55 *)
Lemma zjunk4_rangeO : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
(** l.61 *)
Lemma junk4_le4O : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeO bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.

(** l.68: a C8 cell read as two C4 cells (its low and high halves) *)
Lemma rw_cells_c8_c4O : forall m A pre (w : word) post,
  rw_cells psegs m A (pre ++ C8 w :: post) ->
  rw_cells psegs m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4O (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4O (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.

(** l.85: two readings of one 8-byte cell agree *)
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

(** l.98, l.101 *)
Lemma n32768O : Z.to_nat 32768 = 32768%nat.
Proof. reflexivity. Qed.
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** l.105: the scratch payloads' sizes *)
Lemma cs8192O : forall (j : list byte), Z.of_nat (cells_size [CB 8192 j]) = 8192.
Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs16384O : forall (j : list byte), Z.of_nat (cells_size [CB 16384 j]) = 16384.
Proof. intros j. vm_compute. reflexivity. Qed.

(** l.111: an empty frame's cells *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** l.119: a note leaves the cursor and the end alone and adds its line to the output count (over       's Tr2 PA_model.vnote_d) *)
Lemma vnote_d_pcfeO : forall fold l (d : DS),
  d_pc (PA_model.vnote_d fold l d) = d_pc d /\ d_fe (PA_model.vnote_d fold l d) = d_fe d
  /\ d_out_bytes (PA_model.vnote_d fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold PA_model.vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

(** l.125: [ret a] inside a bind, and the bind's associativity *)
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (DslPrimD.ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply DslMonad.implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply DslMonad.implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

(** l.139: a note's two register arguments as args_static wants them: a signed and an unsigned 32-bit value *)
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].

(** l.145: the arm's window: V, the op spill cell and the line band (r2; 11-15: V or [SPF+288, SPF+536)) *)
Definition W17 (F : actxP) (a : Z) : Prop :=
  winVP F a \/ (ac_sp F + P_HN_OFF <= a < ac_sp F + P_PRIME_OFF) \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_V_OFF).

Lemma winVP_W17 : forall F a, winVP F a -> W17 F a.
Proof. intros F a H. left. exact H. Qed.
(** l.149: the want_def / want_inf sites' window with no hn word (their hnWinO F 0, any of the r2 copies, by conversion) *)
Lemma hnWin0_W17 : forall F a, winVP F a \/ (0 <> 0 /\ 0 <= a < 0 + 8) -> W17 F a.
Proof. intros F a [H|[H _]]; [left; exact H| exfalso; apply H; reflexivity]. Qed.
(** NEW r2: the want_* sites' window with the hn out-cell at the head of the line band (r2 [add a1,sp,280], e.g. arm 20 at
    target_run+0xbc4: hnWinO F (ac_sp F + P_S_OFF), by conversion) *)
Lemma hnWinS_W17 : forall F a, winVP F a \/ (ac_sp F + P_S_OFF <> 0 /\ ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 8) -> W17 F a.
Proof. intros F a [H|[_ H]]; [left; exact H| right; right; unfold P_S_OFF, P_V_OFF in *; lia]. Qed.
Lemma W17_arm : forall F a, W17 F a -> winArmP F a.
Proof. intros F a [H|[H|H]]; unfold winVP, winArmP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_BAND_OFF, P_SAVES_OFF in *; lia. Qed.

(** l.155: pscratch's line band again, from the arm's word at its head (r2: [C4; C4] at SPF+280 = P_S_OFF, the rest CB 232
    at SPF+288; the hn cell is its own pscratch band; 11-15: [CB 8 @288; C4; C4 @296; CB 232 @304] as one CB 248 @288).
    Statement text-identical with       's Tr2/Sp/PA_minvRS draft (e82f9119), so the two collapse into this one. *)
Lemma hn_band_of_parts : forall F m (wlo whi : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + P_S_OFF) [C4 wlo; C4 whi] ->
  rw_cells psegs m (ac_sp F + P_S_OFF + 8) [CB 232 h2] -> exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl].
Proof.
  intros F m wlo whi h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + P_S_OFF) ([] ++ [C4 wlo; C4 whi; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (Malloc_ifaceP.rw_cells_app psegs _ _ [_; _] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + P_S_OFF + Z.of_nat 8) with (ac_sp F + P_S_OFF + 8) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(** NEW r2: the line band again from a C8 word at its head (the hn out-cell at SPF+280) and the rest *)
Lemma line_band_of_C8 : forall F m (w : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + P_S_OFF) [C8 w] -> rw_cells psegs m (ac_sp F + P_S_OFF + 8) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl].
Proof.
  intros F m w h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + P_S_OFF) ([] ++ [C8 w; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (Malloc_ifaceP.rw_cells_app psegs _ _ [_] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + P_S_OFF + Z.of_nat 8) with (ac_sp F + P_S_OFF + 8) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(** l.170: the same when the arm saved its op word in the hn cell as one C8 cell *)
Lemma hn_band_of_op : forall F m (w0 : word) (h1 : list byte),
  rw_cells psegs m (ac_sp F + P_HN_OFF) [C8 w0] -> rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 h1] ->
  (exists hn, rw_cells psegs m (ac_sp F + P_HN_OFF) [CB 8 hn]) /\ (exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl]).
Proof.
  intros F m w0 h1 K R. split; [| exists h1; exact R].
  assert (X : rw_cells psegs m (ac_sp F + P_HN_OFF) ([] ++ [C8 w0] ++ [])) by (cbn [app]; exact K).
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

Section InfArmO.
  Context {rc : runConstT}.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.67 (RULING      a frame lemma of a few lines restated, same name) *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  (** l.264: [presP_arm] with the arm's own bands allowed: the window W17 (r2 bands) *)
  Lemma presP_armS : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + P_HN_OFF <= fst iv /\ snd iv <= ac_sp F + P_PRIME_OFF)
                            \/ (ac_sp F + P_S_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF) \/ In iv S) W ->
    PA_minv.scr_ivs LA S -> presP F (W17 F) m m'.
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (PA_minv.scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + P_HN_OFF <= x < ac_sp F + P_PRIME_OFF)
                                              /\ ~ (ac_sp F + P_S_OFF <= x < ac_sp F + P_V_OFF))) ->
                            (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. unfold P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF in *. clear MU.
      induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|F1]]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclient, W17, winVP, plib_w, GLOBALS_TOP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [lia|]. intros iv Hiv. destruct (PA_minv.sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [lia|]. intros iv Hiv.
      destruct (PA_minv.sf_blk _ _ _ SF iv b Hiv HbL (PA_minv.lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - unfold ralloc_static in NU. apply OUT; [lia|].
      intros iv Hiv. destruct (PA_minv.sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

  (** l.288: the four pscratch bands ride across a [presP F (W17 F)]: scratch and locals are outside W17; the hn cell and the
      line band are handed in at the end (r2: two cells; 11-15: one CB 248) *)
  Lemma pscratch_W17 : forall F m m' scr loc,
    pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc] ->
    presP F (W17 F) m m' -> (exists hn, rw_cells psegs m' (ac_sp F + P_HN_OFF) [CB 8 hn]) ->
    (exists hl, rw_cells psegs m' (ac_sp F + P_S_OFF) [CB 240 hl]) -> pscratch F m'.
  Proof.
    intros F m m' scr loc AOK S0 S2 PR S1 S3. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME in *.
    unfold pscratch. split; [| split; [exact S1| split; [exact S3|]]].
    - exists scr. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold W17, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF in X. cbn in Ha. lia.
    - exists loc. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S2| exact PR| unfold P_LOCALS_OFF; lia| unfold P_LOCALS_OFF; cbn; lia|].
      intros a Ha X. unfold W17, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_LOCALS_OFF in *. cbn in Ha. lia.
  Qed.
End InfArmO.
