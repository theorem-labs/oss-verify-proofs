(*                       arm 27 (mutate) on r2 PLAIN, glue part 1.                   w2                        (zgrantP,
   zgrantP_dinv, zgrantP_mf, zgrantP_fields, rd_fields, hbytes_of_dinv, the d_* projections, boxed, b2z_odd_mod2: l.74-167;
   scr_split3 l.220; dup_refuse l.336; dup_site l.350; mut_skip l.388) and P_fr_mut.v (AtTail l.237, mut_acct l.258), over
         's Tr2/Sp/P_fr_core (AINV, AINV_minvc, ainv_reframeL, presP_of_munch_in) and       's site acct_post_r2.
   r2 changes: the accounting is       's acct_post_t3788_r2 from the reload block target_run+0x3958 (11-15: AtTail at the
   generic tail + tail_generic), so AtTail_r2 sits at P27_SKIP = target_run+0x3958 with the op word at SPF+264; the r2 frame
   (pscratch: scratch CB 80 @SPF, op word CB 8 @264, line CB 240 @280, locals CB 56 @1168); the three mutate saves at SPF+56/64/72
   (scr_split3: 56 + 3 words, 11-15 72 + 3 words). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_fr_core P_vop_lib P_fr_mut4.   (* zgrantP*, rd_fields, hbytes_of_dinv, d_* projections, boxed (      ); sd_pc projections (         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1.   (* LAST: P27_SKIP *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (MD PState bptr DslZlib.zt DslZlib.zobj).

Ltac dproj := repeat progress (rewrite ?d_fe_sd_nbits, ?d_fe_sd_bits, ?d_fe_sd_pc, ?d_prog_sd_nbits, ?d_prog_sd_bits, ?d_prog_sd_pc, ?d_pc_sd_nbits, ?d_pc_sd_bits, ?d_pc_sd_pc,
                                       ?d_h_sd_nbits, ?d_h_sd_bits, ?d_h_sd_pc, ?d_live_sd_nbits, ?d_live_sd_bits, ?d_live_sd_pc, ?sd_pc_sd_pc).

(** 11-15 P_tr_R.v l.218-220 (   ) *)
Lemma Lz_BUF : DSL_BUF_MAX DslZlib.Lz = 65536%N. Proof. reflexivity. Qed.
Lemma Lz_LIVE : DSL_LIVE_MAX DslZlib.Lz = 4194304%N. Proof. reflexivity. Qed.
Lemma Lz_HDR : DSL_ARENA_HDR DslZlib.Lz = 16%N. Proof. reflexivity. Qed.

(** 11-15 P_fr_mut.v l.66 (   ;      's twin is P_infO_lib.implMD_bind_assoc17) *)
Lemma implMD_bind_assoc {rc : runConstT} : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.


(* ====================================================================== *)
(** ** r2 frame pieces: the line band [SPF+280, +520) with the sn word at its head; the scratch band with the three saves *)
(* ====================================================================== *)
Lemma line_split1 : forall m A (hl : list byte), rw_cells psegs m A [CB 240 hl] ->
  exists (z0 : Z) (rest : list byte), rw_cells psegs m A [C8 (Z_to_bv 64 z0); CB 232 rest].
Proof.
  intros m A hl H.
  assert (L : length hl = 240%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([] ++ CB (8 * 1) (firstn 8 hl) :: [CB 232 (skipn 8 hl)])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R. cbn [app] in R.
  pose proof (zjunks_length 1 (firstn 8 hl)) as LZ.
  destruct (zjunks 1 (firstn 8 hl)) as [|z0 [|z1 l]]; cbn in LZ; try lia.
  exists z0, (skipn 8 hl). exact R.
Qed.
Lemma line_merge1 : forall m A (w0 : word) (rest : list byte), rw_cells psegs m A [C8 w0; CB 232 rest] ->
  rw_cells psegs m A [CB 240 (le8 w0 ++ rest)].
Proof.
  intros m A w0 rest H.
  assert (L : length rest = 232%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.
(** the scratch band's 56 bytes + three words (the mutate saves at SPF+56/64/72; 11-15 P_fr_mut4.scr_split3: 72 + 3 words) *)
Lemma scr_split3 : forall m A (scr : list byte), rw_cells psegs m A [CB 80 scr] ->
  exists (w1 w2 w3 : word), rw_cells psegs m A [CB 56 (firstn 56 scr)] /\ rw_cells psegs m (A + 56) [C8 w1; C8 w2; C8 w3].
Proof.
  intros m A scr H.
  assert (L : length scr = 80%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([CB 56 (firstn 56 scr)] ++ CB (8 * 3) (skipn 56 scr) :: [])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R.
  pose proof (zjunks_length 3 (skipn 56 scr)) as LZ.
  destruct (zjunks 3 (skipn 56 scr)) as [|z0 [|z1 [|z2 [|z3 l]]]]; cbn in LZ; try lia. cbn [map app] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R1 R2]. cbn [cells_size csize Nat.add] in R2.
  exists (Z_to_bv 64 z0), (Z_to_bv 64 z1), (Z_to_bv 64 z2). split; [exact R1|]. replace (A + 56) with (A + Z.of_nat 56) by lia. exact R2.
Qed.
Lemma scr3_merge : forall m A (scr : list byte) (w1 w2 w3 : word),
  rw_cells psegs m A [CB 56 scr] -> rw_cells psegs m (A + 56) [C8 w1; C8 w2; C8 w3] ->
  rw_cells psegs m A [CB 80 (scr ++ le8 w1 ++ le8 w2 ++ le8 w3)].
Proof.
  intros m A scr w1 w2 w3 H1 H2.
  assert (L : length scr = 56%nat) by (destruct H1 as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([CB 56 scr] ++ [C8 w1; C8 w2; C8 w3])).
  { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact H1|]. cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 56) with (A + 56) by lia. exact H2. }
  eapply rw_cells_recast; [exact R| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.

Section ArmG1.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the two laws (Tr2/ArmStmtP.arm_machP fields lr_frame / lr_vm;     names) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation MINVc := (MemInvPc librep hp).
  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation AINVx := (AINV librep hp).

  (* ==================================================================== *)
  (** ** the common continuation on r2: at the reload block +0x3958 with the op word 27 and s11 = rc (11-15 P_fr_mut.AtTail) *)
  (* ==================================================================== *)
  Definition AtTail_r2 (F : actxP) (d : DS) (m0 : mem) (gp tp : word) (r : Z * DS) (st' : PState) (ms' : machine_state) : Prop :=
    let '(rcv, d4) := r in
    exists (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m4 : mem) (c : vmc),
      ms' = MS (mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (ac_sp F + P_VH_END)) s8 (wz P_FNV_BASIS) s10 (wz rcv)
                   t3 t4 t5 t6)
               FR' (wz P27_SKIP) fc' None m4 (seg_rom psegs)
      /\ frm0 fc' /\ MINVc F d4 st' m4 c /\ pscratch F m4 /\ presP F (winArmP F) m0 m4 /\ dinv d4 /\ arm_frame d d4 /\ 0 <= rcv <= 2
      /\ rw_cells psegs m4 (ac_sp F + P_HN_OFF) [C8 (wz 27)].

  (** from the reload block to the arm's post, through       's acct_post_t3788_r2 (11-15 P_fr_mut.mut_acct) *)
  Lemma mut_acct_r2 : forall F (d : DS) m0 rcv d4 st' ms',
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    AtTail_r2 F d m0 (wz (ac_gp F)) (wz RATP) (rcv, d4) st' ms' ->
    implM psegs (accountD 27 rcv d4) st' (arm_postP librep hp F 27 d m0 (wz (ac_gp F)) (wz RATP)) ms'.
  Proof.
    intros F d m0 rcv d4 st' ms' AOK NOK NLE NSK AT.
    destruct AT as (ra & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s8 & s10 & t3 & t4 & t5 & t6
                    & FR' & fc' & m4 & c & -> & FRM & MI & SCR & PR & DINV & AF & RCB & K27).
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    assert (K256 : Z.of_N 27 < 256) by (change (Z.of_N 27) with 27; lia).
    exact (acct_post_t3788_r2 LR_FRAME LR_VM F 27%N d d4 m0 m4 st' c rcv ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 t3 t4 t5 t6 FR' fc'
             (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj K256 (conj MI (conj SCR (conj PR (conj DINV (conj AF FRM)))))))))))
             K27).
  Qed.

  (* ==================================================================== *)
  (** ** the SKIP exits: at +0x3958 with s11 = 2, memory changed only below the saves (11-15 P_fr_mut4.mut_skip) *)
  (* ==================================================================== *)
  Lemma mut_skip_r2 : forall F (d dS : DS) st m mS (c cS : vmc) LA LBL errv W (scr loc rest : list byte) (sv : word)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x26 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc -> AINVx F d st m c LA LBL errv -> dinv d ->
    munch W m mS -> wmono psegs m mS -> wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF) -> mem_inv psegs mS -> stk psegs mS (ac_lo F) (ac_sp F) ->
    VAT psegs mS (ac_sp F + P_V_OFF) cS -> vm_rel hp (ac_pay F) (ac_cfg F) dS cS -> vm_wf dS -> mv_arena cS = mv_arena c -> mv_h cS = mv_h c ->
    d_arena dS = d_arena d -> d_h dS = d_h d -> d_t dS = d_t d -> d_blocks dS = d_blocks d ->
    d_prog dS = d_prog d -> d_cfg dS = d_cfg d -> d_sched32 dS = d_sched32 d -> d_alloc_n dS = d_alloc_n d -> d_live dS = d_live d ->
    mf 0 d dS ->
    rw_cells psegs mS (ac_sp F) [CB 80 scr] -> rw_cells psegs mS (ac_sp F + 264) [C8 (wz 27)] ->
    rw_cells psegs mS (ac_sp F + 280) [C8 sv; CB 232 rest] -> rw_cells psegs mS (ac_sp F + 1168) [CB 56 loc] ->
    Forall (fun iv : Z * Z => (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 80) \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 272)
                              \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 1224)) W ->
    evt psegs (AtTail_r2 F d m (wz (ac_gp F)) (wz RATP) (2, dS) st)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz (ac_sp F + 1096)) x24 (wz P_FNV_BASIS)
               x26 (wz 2) x28 x29 x30 x31) FR (wz P27_SKIP) fc None mS (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK FRM AI DINV MU WM WB MIS STS VS RELS WFS EAR EHV EA EH ET EB EP EC ES EN EL MF SCR K27 LN LC WIN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_LOCALS_OFF in *.
    pose proof AI as (V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (DJB : disjoint_from W (ac_sp F + 80) 184 /\ disjoint_from W (ac_sp F + 272) 8).
    { clear MU. split; induction W as [|[l h] W IH]; cbn; try exact I; inversion WIN as [|iv W' F1 F2]; subst; cbn in F1;
        (split; [lia| apply IH; [eapply Forall_inv_tail; exact WB| exact F2]]). }
    assert (BANDS : PCONSTS_any F mS).
    { destruct BAND as (af & rp & BD1 & BD2). exists af, rp. unfold PCONSTS in *. split.
      - eapply rw_cells_transport; [exact BD1| exact MU| exact WM| rewrite const_cells_size; exact (proj1 DJB)].
      - eapply rw_cells_transport; [exact BD2| exact MU| exact WM| exact (proj2 DJB)]. }
    apply evt_done. unfold AtTail_r2.
    exists x1, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x24, x26, x28, x29, x30, x31, FR, fc, mS, cS.
    split; [reflexivity|]. split; [exact FRM|].
    split. { eapply AINV_minvc.
             eapply ainv_reframeL;
               first [exact LR_FRAME| exact LR_VM| exact AI| exact AOK| exact BANDS| exact MU| exact WM| exact WB| exact MIS| exact STS| exact VS| exact RELS| exact WFS
                     | exact EAR| exact EHV| exact EA| exact EH| exact ET| exact EB| exact EP| exact EC| exact ES| exact EN]. }
    split. { unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact SCR|]. split.
             - exists (le8 (wz 27)). eapply rw_cells_recast; [exact K27| cbn [cells_wf cell_wf]; rewrite length_le8; split; [reflexivity| exact I]
                                                              | cbn [cells_bytes cbytes]; rewrite !app_nil_r; reflexivity| reflexivity].
             - split; [exists (le8 sv ++ rest); apply line_merge1; exact LN| exists loc; exact LC]. }
    split. { eapply presP_of_munch_in; [exact HP| lia| exact MU| exact WM|].
             eapply Forall_impl; [| exact WIN]. intros [l h] X a Ha. unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF. cbn in X, Ha |- *. lia. }
    split. { destruct DINV as [W0 L0 A0 H0 HB HID]. constructor; [exact WFS| rewrite EL, EA; exact L0| rewrite EA; exact A0| rewrite EH; exact H0| rewrite EH; exact HB| rewrite EB, EN; exact HID]. }
    split; [eapply mf_arm_frame; [exact MF| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]|].
    split; [lia|]. exact K27.
  Qed.

  (* ==================================================================== *)
  (** ** dsl_dup of [n] source bytes on the model (11-15 P_fr_mut4.dup_refuse / dup_site) *)
  (* ==================================================================== *)
  Lemma lengthN_zfirstn : forall n (src : list Z), 0 <= n <= zlength src -> lengthN (zfirstn n src) = Z.to_N n.
  Proof. intros n src H. unfold zfirstn, zlength in *. rewrite KitFacts.lengthN_length, length_firstn. lia. Qed.

  Lemma dup_refuse : forall (n : Z) (src : list Z) (K : option (list Z) -> MDP Z) (d : DS) st Q ms,
    0 <= n <= zlength src -> (65536 < n \/ 4194304 < d_live d + (n + 16)) ->
    implM psegs (K None d) st Q ms -> implM psegs (bindD (DslPrimD.dsl_dup raw_malloc DslZlib.Lz (zfirstn n src) 0) K d) st Q ms.
  Proof.
    intros n src K d st Q ms NR CAP H. unfold DslPrimD.dsl_dup. rewrite Lz_BUF, (lengthN_zfirstn n src NR).
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [C1|C1]; cbn [orb].
    - apply implMD_ret_bind. exact H.
    - replace (65536 <? 0)%N with false by reflexivity. rewrite N.add_0_r. replace (65536 <? Z.to_N n)%N with false by (symmetry; apply N.ltb_ge; lia). cbn [orb].
      apply implMD_bind_assoc. unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR. apply implMD_bind_assoc. apply implM_getD.
      replace (65536 <? Z.to_N n)%N with false by (symmetry; apply N.ltb_ge; lia).
      destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [C2|C2]; [| exfalso; lia].
      apply implMD_ret_bind. apply implMD_ret_bind. exact H.
  Qed.

  Lemma dup_site : forall (n : Z) (src : list Z) (K : option (list Z) -> MDP Z) (d : DS) (st : PState) (LB : list block) (SPF lo B : Z) (errv : word)
      (Q : Z * DS -> PState -> machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= n <= 65536 -> n <= zlength src -> 0 <= d_live d -> d_live d + (n + 16) <= 4194304 ->
    RHEAP st LB m -> rauxv_ok m B -> SPF <= B -> stk psegs m lo SPF -> ATOP <= lo -> lo <= SPF - RMALLOC_STACK -> 0 <= SPF < 2^64 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m ->
    (forall r s' ms', rmalloc_post ra (wz SPF) gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB (n + 16) lo B m r s' ms' ->
        match r with
        | None => True
        | Some p => implM psegs (K (Some (map byte_of (zfirstn n src) ++ repeatN 0 0)) (zgrantP d p (n + 16))) s' Q ms'
        end) ->
    implM psegs (bindD (DslPrimD.dsl_dup raw_malloc DslZlib.Lz (zfirstn n src) 0) K d) st Q
      (MS (mkR ra (wz SPF) gp (wz RATP) t0 t1 t2 s0 s1 (wz (n + 16)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz RMALLOC_SYM) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros NR NS L0 LV HP AUX BB ST CE LO SPR ERR MI KONT. unfold wz in *.
    unfold DslPrimD.dsl_dup. rewrite Lz_BUF, (lengthN_zfirstn n src ltac:(lia)).
    replace (65536 <? 0)%N with false by reflexivity. rewrite N.add_0_r. replace (65536 <? Z.to_N n)%N with false by (symmetry; apply N.ltb_ge; lia). cbn [orb].
    apply implMD_bind_assoc. unfold DslPrimD.dsl_zalloc. rewrite Lz_BUF, Lz_LIVE, Lz_HDR. apply implMD_bind_assoc. apply implM_getD.
    replace (65536 <? Z.to_N n)%N with false by (symmetry; apply N.ltb_ge; lia).
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [C2|C2]; [exfalso; lia|].
    apply implMD_bind_assoc. replace (Z.of_N (16 + Z.to_N n)) with (n + 16) by lia.
    eapply implMD_bind with (Q1 := fun p s' ms' => rmalloc_post ra (Z_to_bv 64 SPF) gp (Z_to_bv 64 RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc st LB (n + 16) lo B m (fst p) s' ms' /\ snd p = d).
    { eapply implMD_liftP.
      - unfold rmalloc_stmt in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB (n + 16) lo B errv); rewrite ?(unsigned_lit SPF) by lia;
          [exact HP| exact AUX| lia| exact ST| exact CE| lia| | exact MI| reflexivity| reflexivity| lia].
        rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO in *. replace (RTP + -164) with RERRNO by reflexivity. exact ERR.
      - intros a s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros r d' s' ms' [PO E]. cbn [fst snd] in PO, E. subst d'.
    specialize (KONT r s' ms' PO). destruct r as [p|]; [| apply implMD_unr].
    apply implMD_bind_assoc. apply implMD_modify_bind. apply implMD_ret_bind. apply implMD_ret_bind.
    unfold zgrantP in KONT. exact KONT.
    Unshelve. all: first [exact d| exact st].
  Qed.
End ArmG1.
