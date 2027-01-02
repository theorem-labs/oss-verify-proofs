(*                     (           ; owner of U_A27          ,                    ): U_A27's op walk OPWALK, SEGMENT B, the PROOF.
   mut_phB : U27_PBS.mut_phB_stmt (published         ). From tr_A1's found exit (target_run+0x568): the model's two dsl_u16 and
   dsl_choice 255 (pointwise, axiom-free: ArmD/A26D's run lemmas, as          's plain P_A27_G4), the machine's five operand reads
   (         's U27_WB.tr_B1; the 64 KiB cap is unreachable: newn <= sn <= 65536), dsl_dup's dsl_zalloc through du
   zalloc_siteA_r2 (Section hypothesis ZSITE); granted -> segment C (           's U27_PCS.mut_phC_stmt, Section hypothesis PHC);
   refused -> U27_WC.tr_C0 -> the skip join +0x2928 -> the arm's accounted post with rc 2 (mut_skipB: U27_G1.mut_skipU's route
   from the ARM ENTRY d0 / m0, through acct_post_t3788_r2). Route:          's P_A27_G4.v l.320-458 (plain) and P_A27_G1.v
   dup_site. Module D17b.DU.Tr2.Pf.U27_PB. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib P_fr_core P_fr_mut4 P_vop_lib P_mut_model PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zalloc_siteA_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 U_zalloc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.   (* qualified only: its pointwise, axiom-free *_run lemmas *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require A26_sim.   (* qualified only: the vm_rel_from tactic *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_WB U27_WC U27_G1 U27_G2 U27_PBS U27_PCS.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_ML.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (MD PState bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** pure helpers                                                       *)
(* ===================================================================== *)
Lemma Lz_BUFB : DSL_BUF_MAX DslZlib.Lz = 65536%N. Proof. reflexivity. Qed.

(** the model's reads, pointwise (ArmD/A26D: axiom-free; P_vop_lib.dsl_u16_pure / P_mut_model.dsl_choice_pure use funext) *)
Lemma u16_runB : forall (d : DS) (st : PState), (DslPrimD.dsl_u16 : MDP Z) d st = mret (u16D d) st.
Proof. intros d st. exact (A26D.dsl_u16_run d st). Qed.
Lemma choice_runB : forall n (d : DS) (st : PState), (DslPrimD.dsl_choice n : MDP N) d st = mret (choiceD n d) st.
Proof. intros n d st. exact (A26D.dsl_choice_run n d st). Qed.

Lemma obyte_nnB : forall fe P pc, 0 <= pc -> 0 <= snd (obyte fe P pc).
Proof. intros fe P pc H. unfold obyte. destruct (pc <? fe); cbn [snd]; lia. Qed.

(** the machine's dsl_u8 views as [obyte] *)
Lemma u8v_obyteB : forall (w : vmc) P, u8_val w P = fst (obyte (mv_frame_end w) P (mv_pc w)).
Proof. intros w P. unfold u8_val, obyte. destruct (mv_pc w <? mv_frame_end w); reflexivity. Qed.
Lemma u8p_obyteB : forall (w : vmc) P, u8_pc w = snd (obyte (mv_frame_end w) P (mv_pc w)).
Proof. intros w P. unfold u8_pc, obyte. destruct (mv_pc w <? mv_frame_end w); reflexivity. Qed.
Lemma fe_set_pcB : forall (w : vmc) x, mv_frame_end (set_pc w x) = mv_frame_end w. Proof. intros w x; destruct w; reflexivity. Qed.
Lemma pc_set_pcB : forall (w : vmc) x, mv_pc (set_pc w x) = x. Proof. intros w x; destruct w; reflexivity. Qed.
Lemma set_pc2B : forall (w : vmc) x y, set_pc (set_pc w x) y = set_pc w y. Proof. intros w x y; destruct w; reflexivity. Qed.

(**      Qed speed: tr_B1's five machine reads as the model's obyte chain, WITHOUT unfolding rd1 in the walk (u9: rewriting
    u8_pc under unfolded rd1 nests copied w three times per read; the kernel then spent 17 s re-checking those terms at Qed) *)
Lemma rd1_setB : forall (w : vmc) P x, rd1 (set_pc w x) = set_pc w (snd (obyte (mv_frame_end w) P x)).
Proof. intros w P x. unfold rd1. rewrite (u8p_obyteB _ P), fe_set_pcB, pc_set_pcB, set_pc2B. reflexivity. Qed.
Lemma u8v_setB : forall (w : vmc) P x, u8_val (set_pc w x) P = fst (obyte (mv_frame_end w) P x).
Proof. intros w P x. rewrite (u8v_obyteB _ P), fe_set_pcB, pc_set_pcB. reflexivity. Qed.
Lemma rd1_chainB : forall (w : vmc) P pc0 fe0, mv_pc w = pc0 -> mv_frame_end w = fe0 ->
  let o1 := obyte fe0 P pc0 in let o2 := obyte fe0 P (snd o1) in let o3 := obyte fe0 P (snd o2) in
  let o4 := obyte fe0 P (snd o3) in let o5 := obyte fe0 P (snd o4) in
  u8_val w P = fst o1 /\ u8_val (rd1 w) P = fst o2 /\ u8_val (rd1 (rd1 w)) P = fst o3
  /\ u8_val (rd1 (rd1 (rd1 w))) P = fst o4 /\ u8_val (rd1 (rd1 (rd1 (rd1 w)))) P = fst o5
  /\ rd1 (rd1 (rd1 (rd1 (rd1 w)))) = set_pc w (snd o5).
Proof.
  intros w P pc0 fe0 EP EF o1 o2 o3 o4 o5.
  assert (A1 : rd1 w = set_pc w (snd o1)) by (unfold rd1; rewrite (u8p_obyteB _ P), EP, EF; reflexivity).
  assert (A2 : rd1 (rd1 w) = set_pc w (snd o2)) by (rewrite A1, (rd1_setB _ P), EF; reflexivity).
  assert (A3 : rd1 (rd1 (rd1 w)) = set_pc w (snd o3)) by (rewrite A2, (rd1_setB _ P), EF; reflexivity).
  assert (A4 : rd1 (rd1 (rd1 (rd1 w))) = set_pc w (snd o4)) by (rewrite A3, (rd1_setB _ P), EF; reflexivity).
  split; [rewrite (u8v_obyteB _ P), EP, EF; reflexivity|].
  split; [rewrite A1, (u8v_setB _ P), EF; reflexivity|].
  split; [rewrite A2, (u8v_setB _ P), EF; reflexivity|].
  split; [rewrite A3, (u8v_setB _ P), EF; reflexivity|].
  split; [rewrite A4, (u8v_setB _ P), EF; reflexivity|].
  rewrite A4, (rd1_setB _ P), EF. reflexivity.
Qed.

(**      speed: the arithmetic facts mut_phB needs, proved in a small context *)
Lemma newn_ofB : forall b1 (mode : N) off sn, mode = Z.to_N (b1 mod 3) -> 0 <= b1 ->
  newn_of (b1 mod 3) off sn = (if (mode =? 1)%N then (if off =? 0 then 1 else off) else sn).
Proof.
  intros b1 mode off sn EM B. unfold newn_of. subst mode. pose proof (Z.mod_pos_bound b1 3 ltac:(lia)) as BM.
  destruct (Z.eqb_spec (b1 mod 3) 1) as [E|E]; destruct (N.eqb_spec (Z.to_N (b1 mod 3)) 1) as [E'|E']; try reflexivity; lia.
Qed.
Lemma WB1_win27B {rc : runConstT} : forall F, Forall (win27 F) (WB1 (ac_sp F)).
Proof. intros F. unfold WB1, win27. repeat constructor; cbn [fst snd]; lia. Qed.
Lemma WB1_wbelowB {rc : runConstT} : forall F, ac_lo F + 65536 <= ac_sp F -> wbelow (WB1 (ac_sp F)) (ac_lo F) (ac_sp F + P_LOCALS_OFF).
Proof. intros F H. unfold wbelow, WB1, P_LOCALS_OFF. repeat constructor; cbn [fst snd]; lia. Qed.
(** a cell range clear of tr_B1's two written words (V's pc word, SPF+88) *)
Lemma WB1_disjB : forall SPF A n, (A + n <= SPF + 504 + 16 \/ SPF + 504 + 24 <= A) -> (A + n <= SPF + 88 \/ SPF + 96 <= A) ->
  disjoint_from (WB1 SPF) A n.
Proof. intros SPF A n H1 H2. unfold WB1. cbn. tauto. Qed.

Lemma In_lib_arenaB : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

(** the D-state after the reads: only pc moved *)
Lemma vm_wf_sd_pcB : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d; destruct W; constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pcB : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. pose proof (vm_wf_sd_pcB d x (di_wf _ DI) R) as W'.
  destruct DI as [W L A H0 HB HID]. destruct d. constructor; cbn in *; assumption.
Qed.
Lemma mf_sd_pcB : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; eexists []; reflexivity. Qed.
Lemma vm_rel_pcB : forall (hp : option DslZlib.zobj -> Z -> Prop) a b (d : DS) (c : vmc) x,
  vm_rel hp a b d c -> vm_rel hp a b (sd_pc d x) (set_pc c x).
Proof. intros hp a b d c x REL. A26_sim.vm_rel_from REL. Qed.

(** frame pieces: the 32-byte band [SPF+64, +96) as 24 bytes + the word at SPF+88; the op word as CB 8; the line band *)
Lemma cb32_splitB : forall m A (bs : list byte), rw_cells psegs m A [CB 32 bs] ->
  exists z0 : Z, rw_cells psegs m A [CB 24 (firstn 24 bs)] /\ rw_cells psegs m (A + 24) [C8 (Z_to_bv 64 z0)].
Proof.
  intros m A bs H.
  assert (L : length bs = 32%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([CB 24 (firstn 24 bs)] ++ CB (8 * 1) (skipn 24 bs) :: [])).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn. }
  apply rw_cells_cb_words in R.
  pose proof (zjunks_length 1 (skipn 24 bs)) as LZ.
  destruct (zjunks 1 (skipn 24 bs)) as [|z0 [|z1 l]]; cbn in LZ; try lia. cbn [map app] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R1 R2]. cbn [cells_size csize Nat.add] in R2.
  exists z0. split; [exact R1|]. replace (A + 24) with (A + Z.of_nat 24) by lia. exact R2.
Qed.
Lemma cb32_mergeB : forall m A (b24 : list byte) (w : word), rw_cells psegs m A [CB 24 b24] -> rw_cells psegs m (A + 24) [C8 w] ->
  rw_cells psegs m A [CB 32 (b24 ++ le8 w)].
Proof.
  intros m A b24 w H1 H2.
  assert (L : length b24 = 24%nat) by (destruct H1 as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([CB 24 b24] ++ [C8 w])).
  { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact H1|]. cbn [cells_size csize Nat.add].
    replace (A + Z.of_nat 24) with (A + 24) by lia. exact H2. }
  eapply rw_cells_recast; [exact R| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r, <- ?app_assoc. reflexivity.
Qed.
Lemma c8_cb8B : forall m A (w : word), rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite length_le8. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. reflexivity.
Qed.
Lemma line_mergeB : forall m A (w : word) (rest : list byte), rw_cells psegs m A [C8 w] -> rw_cells psegs m (A + 8) [CB 232 rest] ->
  rw_cells psegs m A [CB 240 (le8 w ++ rest)].
Proof.
  intros m A w rest H1 H2.
  assert (L : length rest = 232%nat) by (destruct H2 as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegs m A ([C8 w] ++ [CB 232 rest])).
  { apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact H1|]. cbn [cells_size csize Nat.add].
    replace (A + Z.of_nat 8) with (A + 8) by lia. exact H2. }
  eapply rw_cells_recast; [exact R| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, L. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
Qed.

(** cells at/above SPF outside a window W survive [presP F W] (         's P_A27_G5.rw_cells_presP_W, plain, same text) *)
Lemma rw_cells_presP_WB {rc : runConstT} : forall F (W : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F W m m' -> ac_sp F <= A -> (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegs m' A cs.
Proof.
  intros F W m m' A cs [[Hwf HB] HW0] PR LoA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
Qed.

(** D-monad steps (DP/Sp/PSpMD.implMD_ret_bind and          's implMD_bind_assoc, DU-local copies) *)
Lemma implMD_ret_bindB {rc : runConstT} : forall {A B} (a : A) (k : A -> MDP B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (DslPrimD.ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assocB {rc : runConstT} : forall {A B C} (m0 : MDP A) (g : A -> MDP B) (f : B -> MDP C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

Section PB.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).
  (** the laws (arm_machP fields lr_frame / lr_vm / lr_arena;     names) and the sites *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis ZSITE : zalloc_siteA_r2_stmt librep hp.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.
  Hypothesis PHC : mut_phC_stmt zkill_def zkill_inf librep hp.

  (** any skip exit (s10 = 2) at the join, from the ARM ENTRY d0 / m0 (U27_G1.mut_skipU's route; there d0 = the AINV state) *)
  Lemma mut_skipB : forall F (d0 dS : DS) st (m0 mS : mem) (cS : vmc) LA LBL errv
      (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y27 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> frm0 fc -> AINV librep hp F dS st mS cS LA LBL errv -> dinv dS -> mf 0 d0 dS ->
    d_n_ok d0 < d_budget d0 -> d_n_liberr d0 < d_budget d0 -> d_n_skip d0 < d_budget d0 ->
    presP F (winArmP F) m0 mS -> pscratch F mS -> rw_cells psegs mS (ac_sp F + 144) [C8 (wz 27)] ->
    evt psegs (acct_goal librep hp F 27 d0 dS m0 st 2)
      (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
               (wz (ac_sp F + P_VH_END)) (wz 2) y27 y28 y29 y30 y31) FR (wz P27_SKIP) fc None mS (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK FRM AI DIS MF NOK NLE NSK PR PSC OPC.
    change (Z.of_N 27) with 27 in *.
    apply (acct_post_t3788_r2 LR_FRAME LR_VM F 27%N d0 dS m0 mS st cS 2).
    - unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
      split; [exact (AINV_minvc librep hp F dS st mS cS LA LBL errv AI)|]. split; [exact PSC|]. split; [exact PR|].
      split; [exact DIS|]. split; [eapply mf_arm_frame; [exact MF| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FRM].
    - unfold P_OP_SPILL. exact OPC.
  Qed.

  Lemma mut_phB : mut_phB_stmt zkill_def zkill_inf librep hp.
  Proof.
    intros F d0 d3 st m0 m3 c3 LA LBL errv kfb kind mode b1 sn p slot o bs
           y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y23 y24 y28 y29 y30 y31 FR fc
           AOK FRM AI DI3 MF03 ROOM NOK NLE NSK OUTB PR03 OPC W264 [scr SCR] [sc2 SC2] [hl HL] [lc LC]
           SLT HPO OBS HNS SNL SNR PWS SRCB FBS SRCA EKIND B1R EMODE.
    pose proof AI as (V & REL & WF & BAND & CH & SCOK & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MI & ST & AUX).
    destruct (pactx_parts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (aminv_machine hp F d3 st m3 c3 LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & _ & _ & _ & _ & _ & _ & _ & PROGB & _).
    destruct (u8_pre_ofA hp F d3 st m3 c3 LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (_ & PRE & _ & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as (OPR & PCFE & FEPL).
    pose proof (vw_prog _ WF) as FBP.
    assert (PC0 : 0 <= d_pc d3) by lia.
    assert (PB : u8ro psegs m3 (mv_prog c3) (to_bytes (d_prog d3))) by (unfold u8ro; rewrite E1; exact PAY).
    pose proof SRCA as (pb & Ab & tb & INAb & EPA & TBS).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaB; exact INAb)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    destruct (cb32_splitB m3 (ac_sp F + 64) sc2 SC2) as (z88 & SC24 & S88).
    replace (ac_sp F + 64 + 24) with (ac_sp F + 88) in S88 by lia.
    (* ==== the model's three reads (o16, l16, mk) ==== *)
    unfold mutB_rest.
    eapply implMD_run_bind; [intros st0; apply u16_runB|].
    rewrite (u16D_fun d3 FBP PC0), u16_fun_eq. cbn [fst snd].
    eapply implMD_run_bind; [intros st0; apply u16_runB|].
    match goal with |- context [u16D ?dd] =>
      rewrite (u16D_fun dd ltac:(rewrite d_prog_sd_pc; exact FBP) ltac:(rewrite d_pc_sd_pc; repeat apply obyte_nnB; exact PC0)) end.
    rewrite u16_fun_eq, ?d_fe_sd_pc, ?d_prog_sd_pc, ?d_pc_sd_pc, ?sd_pc_sd_pc. cbn [fst snd].
    eapply implMD_run_bind; [intros st0; apply choice_runB|].
    match goal with |- context [choiceD 255 ?dd] =>
      rewrite (choiceD_fun 255 dd ltac:(rewrite d_prog_sd_pc; exact FBP) ltac:(rewrite d_pc_sd_pc; repeat apply obyte_nnB; exact PC0)) end.
    rewrite ?d_fe_sd_pc, ?d_prog_sd_pc, ?d_pc_sd_pc, ?sd_pc_sd_pc. cbn [fst snd N.eqb].
    cbv zeta.
    (* ==== the machine: tr_B1 to the call of dsl_zalloc (the cap: unreachable) ==== *)
    apply implM_prefix.
    eapply (tr_B1 _ (ac_sp F) (ac_lo F) c3 (to_bytes (d_prog d3)) b1 p sn (Z_to_bv 64 z88) m3 FR fc);
      [ lia | lia | lia | exact V | exact PB | exact MI | exact PRE | exact ST | lia | exact W264 | exact S88 | exact B1R | lia | lia | | ].
    { (* the cap *)
      intros m'. do 22 intro. intros CAP. exfalso. revert CAP. unfold newn_of.
      match goal with |- context [?x mod sn] => pose proof (Z.mod_pos_bound x sn ltac:(lia)) end.
      destruct (_ =? 1); [destruct (_ =? 0)|]; lia. }
    intros m4 z5 z6 z7 z12 z13 z14 z15 z16 z17 NCAP V4 PB4 MI4 ST4 W2644 S884 MU4 WM4. apply evt_done. cbv beta.
    (* the machine's reads as the model's obyte chain *)
    (* the folded rd1 reads (in NCAP, V4 and the goal only) by the pure chain lemma: no unfolding, no rewrite in * *)
    pose proof (rd1_chainB c3 (to_bytes (d_prog d3)) (d_pc d3) (d_fe d3) E3 E5) as CHN. cbv zeta in CHN.
    destruct CHN as (U1 & U2 & U3 & U4 & U5 & W5).
    (* one location per rewrite: `rewrite ?U in A, B |- *` is a silent no-op when one location lacks the pattern *)
    rewrite U1, U2 in NCAP. rewrite W5 in V4. rewrite U1, U2, U3, U4, U5.
    clear U1 U2 U3 U4 U5 W5.
    (* ==== names ==== *)
    set (P := to_bytes (d_prog d3)) in *.
    set (fe := d_fe d3) in *.
    set (o1 := obyte fe P (d_pc d3)) in *.
    set (o2 := obyte fe P (snd o1)) in *.
    set (o3 := obyte fe P (snd o2)) in *.
    set (o4 := obyte fe P (snd o3)) in *.
    set (o5 := obyte fe P (snd o4)) in *.
    (*      speed: every lia below runs after `clear -` over the facts it needs (the context holds the five obyte sets) *)
    assert (R1 : 0 <= fst o1 < 256 /\ d_pc d3 <= snd o1 <= fe) by (unfold o1; apply obyte_range; exact PCFE).
    assert (R2 : 0 <= fst o2 < 256 /\ snd o1 <= snd o2 <= fe) by (unfold o2; apply obyte_range; exact (proj2 (proj2 R1))).
    assert (R3 : 0 <= fst o3 < 256 /\ snd o2 <= snd o3 <= fe) by (unfold o3; apply obyte_range; exact (proj2 (proj2 R2))).
    assert (R4 : 0 <= fst o4 < 256 /\ snd o3 <= snd o4 <= fe) by (unfold o4; apply obyte_range; exact (proj2 (proj2 R3))).
    assert (R5 : 0 <= fst o5 < 256 /\ snd o4 <= snd o5 <= fe) by (unfold o5; apply obyte_range; exact (proj2 (proj2 R4))).
    assert (P5R : d_op_off d3 <= snd o5 <= d_fe d3) by (clear - OPR R1 R2 R3 R4 R5; unfold fe in *; lia).
    set (off := (fst o1 + 256 * fst o2) mod sn) in *.
    set (len := 1 + (fst o3 + 256 * fst o4) mod sn) in *.
    set (mask := 1 + Z.of_N (Z.to_N (fst o5) mod 255)) in *.
    set (newn := if (mode =? 1)%N then (if off =? 0 then 1 else off) else sn) in *.
    set (d4 := sd_pc d3 (snd o5)) in *.
    set (w5 := set_pc c3 (snd o5)) in *.
    assert (OFR : 0 <= off < sn) by (unfold off; apply Z.mod_pos_bound; clear - SNR; lia).
    assert (NWR : 1 <= newn <= sn) by (unfold newn; clear - OFR SNR; destruct (mode =? 1)%N; [destruct (Z.eqb_spec off 0)|]; lia).
    assert (BM : 0 <= b1 mod 3 < 3) by (apply Z.mod_pos_bound; clear; lia).
    assert (ENW : newn_of (b1 mod 3) off sn = newn) by exact (newn_ofB b1 mode off sn EMODE ltac:(clear - B1R; lia)).
    rewrite ENW in *.
    assert (EMZ : b1 mod 3 = Z.of_N mode) by (rewrite EMODE, Z2N.id; [reflexivity| clear - BM; lia]).
    rewrite EMZ.
    (* ==== the opened relation at the call (d4, m4, w5) ==== *)
    assert (WF4 : vm_wf d4) by (unfold d4; apply vm_wf_sd_pcB; [exact WF| exact P5R]).
    assert (DI4 : dinv d4) by (unfold d4; apply dinv_sd_pcB; [exact DI3| exact P5R]).
    assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 w5) by (unfold d4, w5; apply vm_rel_pcB; exact REL).
    assert (MF04 : mf 0 d0 d4)
      by exact (mf_trans 0 0 d0 d3 d4 MF03 (mf_sd_pcB d3 (snd o5) ltac:(clear - R1 R2 R3 R4 R5 P5R; unfold fe in *; lia)) ltac:(clear; lia) ltac:(clear; lia)).
    assert (FW : Forall (win27 F) (WB1 (ac_sp F))) by exact (WB1_win27B F).
    assert (PR04 : presP F (winArmP F) m0 m4)
      by exact (presP_trans F (winArmP F) m0 m3 m4 PR03 (win27_presP F st (LA ++ LBL) (WB1 (ac_sp F)) m3 m4 AOK HP MU4 WM4 FW)).
    assert (BAND4 : PCONSTS_any F m4).
    { destruct BAND as (af & rp & BD). exists af, rp. unfold PCONSTS in *. destruct BD as (BC & BA & BB).
      split; [| split].
      - eapply rw_cells_transport; [exact BC| exact MU4| exact WM4|]. apply (win27_bands F); [exact FW|]. unfold P_BANDC_OFF. cbn. left. clear; lia.
      - eapply rw_cells_transport; [exact BA| exact MU4| exact WM4|]. apply (win27_bands F); [exact FW|]. unfold P_BAND_OFF. cbn. right; left. clear; lia.
      - eapply rw_cells_transport; [exact BB| exact MU4| exact WM4|]. apply (win27_bands F); [exact FW|]. unfold P_BANDB_OFF.
        rewrite const_cellsB_size. right; right. clear; lia. }
    assert (WBB : wbelow (WB1 (ac_sp F)) (ac_lo F) (ac_sp F + P_LOCALS_OFF)) by exact (WB1_wbelowB F ALO).
    assert (AI4 : AINV librep hp F d4 st m4 w5 LA LBL errv).
    { eapply (ainv_reframeL librep hp LR_FRAME LR_VM F d3 d4 st m3 m4 (WB1 (ac_sp F)) c3 w5 LA LBL errv);
        first [exact AI| exact AOK| exact BAND4| exact MU4| exact WM4| exact WBB| exact MI4| exact ST4| exact V4| exact REL4| exact WF4| reflexivity]. }
    pose proof AI4 as (V4' & _ & _ & _ & CH4 & SC4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & _ & _ & _ & ERR4 & UP4 & UR4 & _ & _ & AUX4).
    (* the frame and the source at m4 (tr_B1 wrote only V's pc word and SPF+88) *)
    assert (OPC4 : rw_cells psegs m4 (ac_sp F + 144) [C8 (wz 27)])
      by (eapply rw_cells_transport; [exact OPC| exact MU4| exact WM4| apply WB1_disjB; cbn; clear; lia]).
    assert (SCR4 : rw_cells psegs m4 (ac_sp F) [CB 48 scr])
      by (eapply rw_cells_transport; [exact SCR| exact MU4| exact WM4| apply WB1_disjB; cbn; clear; lia]).
    assert (SC244 : rw_cells psegs m4 (ac_sp F + 64) [CB 24 (firstn 24 sc2)])
      by (eapply rw_cells_transport; [exact SC24| exact MU4| exact WM4| apply WB1_disjB; cbn; clear; lia]).
    assert (HL4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 hl])
      by (eapply rw_cells_transport; [exact HL| exact MU4| exact WM4| apply WB1_disjB; cbn; clear; lia]).
    assert (LC4 : rw_cells psegs m4 (ac_sp F + 1152) [CB 56 lc])
      by (eapply rw_cells_transport; [exact LC| exact MU4| exact WM4| apply WB1_disjB; cbn; clear; lia]).
    assert (SRCB4 : bytes_at psegs m4 p (to_bytes bs)).
    { eapply bytes_at_transport; [exact SRCB| exact MU4|]. unfold to_bytes. rewrite length_map.
      assert (ZB : zlength bs = sn) by (symmetry; exact SNL). unfold zlength in ZB.
      apply WB1_disjB; clear - ZB EPA Q1 Q4 TBS ALO CE; lia. }
    (* ==== dsl_dup: the caps pass (newn <= sn <= 65536), then dsl_zalloc ==== *)
    unfold DslPrimD.dsl_dup. cbv zeta.
    rewrite Lz_BUFB, (lengthN_zfirstn newn bs ltac:(rewrite <- SNL; clear - NWR; lia)).
    replace (65536 <? 0)%N with false by reflexivity. rewrite N.add_0_r.
    replace (65536 <? Z.to_N newn)%N with false by (symmetry; apply N.ltb_ge; clear - NWR SNR; lia). cbn [orb].
    apply implMD_bind_assocB.
    eapply implMD_bind.
    { eapply (ZSITE LR_FRAME LR_VM LR_ARENA MALLOC TW F d4 st m4 w5 LA LBL errv (ac_sp F) newn FR fc);
        [ exact AOK | exact V4' | exact REL4 | exact WF4 | exact CH4 | exact SC4 | exact HP4 | exact LR4 | exact AEF4 | exact SO4
        | exact PAY4 | exact CFG4 | exact IB1 | exact IB2 | exact IB3 | exact ERR4 | exact UP4 | exact UR4 | exact MI4 | exact AUX4
        | exact ST4 | unfold ZALLOC_STACK, dsl_zalloc_spec_r2.ZALLOC_STACK, RMALLOC_STACK; clear - ALO; lia | clear; lia | exact A16
        | clear - NWR SNR; lia | exact FRM ]. }
    intros [|] d' st5 ms5 POST; unfold zallocA_post in POST;
      destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m5 & errv' & -> & COM & BR).
    - (* granted: segment C *)
      destruct BR as (pz & A & -> & -> & BRA & LIVE & V5 & REL5 & WF5 & CH5 & SC5 & HP5 & LR5 & ZB5).
      apply implMD_ret_bindB. cbv beta iota.
      rewrite (ret_pc_even P27_RA_ZALLOC) by (unfold P27_RA_ZALLOC; cbn; lia).
      apply (PHC F d0 d4 st st5 m0 m4 m5 w5 LA LBL errv errv' pz A slot o bs p kfb mode sn off len mask newn
                 (fst o3) (fst o4) (fst o5) kind t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc);
        [ exact AOK | exact FRM | exact AI4 | exact DI4 | exact MF04 | exact ROOM | exact NOK | exact NLE | exact NSK | exact PR04
        | exact OPC4 | exact S884 | exact W2644 | exists scr; exact SCR4 | exists (firstn 24 sc2); exact SC244
        | exists hl; exact HL4 | exists lc; exact LC4
        | exact SLT | exact HPO | exact OBS | exact HNS | exact SNL | exact SNR | exact PWS | exact SRCB4 | exact FBS | exact SRCA
        | exact EKIND | rewrite EMODE; clear - BM; lia | exact OFR | exact (proj1 R3) | exact (proj1 R4) | exact (proj1 R5)
        | unfold len; clear; lia
        | unfold mask; rewrite N2Z.inj_mod, Z2N.id by (clear - R5; lia); reflexivity
        | reflexivity
        | exact COM | exact BRA | exact LIVE | exact V5 | exact REL5 | exact WF5 | exact CH5 | exact SC5 | exact HP5 | exact LR5 | exact ZB5 ].
    - (* refused: tr_C0 -> the skip join *)
      destruct BR as (-> & -> & V5 & CH5 & SC5 & HP5 & LR5).
      apply implMD_ret_bindB. cbv beta iota. apply implMD_ret.
      (* AtJoin is itself an evt post: collapse evt (fun ms' => evt Q ms') to evt Q *)
      apply evt_done. unfold AtJoin. cbn [fst snd]. change DSL_SKIP with 2.
      rewrite (ret_pc_even P27_RA_ZALLOC) by (unfold P27_RA_ZALLOC; cbn; lia).
      apply tr_C0.
      destruct COM as (MI5 & ST5 & ERR5 & AUX5 & PSO & AEF5 & SO5 & PAY5 & CFG5 & UP5 & UR5 & K5 & PRV & _).
      assert (BAND5 : PCONSTS_any F m5).
      { destruct BAND4 as (af & rp & BD). exists af, rp. unfold PCONSTS in *. destruct BD as (BC & BA & BB).
        split; [| split].
        - apply K5; [exact BC| unfold P_BANDC_OFF; clear - ALO CE AAB AB47; lia| cbn; unfold P_BANDC_OFF, P_V_OFF; clear - ALO CE AAB AB47; lia].
        - apply K5; [exact BA| unfold P_BAND_OFF; clear - ALO CE AAB AB47; lia| cbn; unfold P_BAND_OFF, P_V_OFF; clear - ALO CE AAB AB47; lia].
        - apply K5; [exact BB| unfold P_BANDB_OFF; clear - ALO CE AAB AB47; lia
                    | rewrite const_cellsB_size; unfold P_BANDB_OFF, P_V_OFF; clear - ALO CE AAB AB47; lia]. }
      assert (AI5 : AINV librep hp F d4 st5 m5 w5 LA LBL errv').
      { unfold AINV. split; [exact V5|]. split; [exact REL4|]. split; [exact WF4|]. split; [exact BAND5|]. split; [exact CH5|].
        split; [exact SC5|]. split; [exact HP5|]. split; [exact LR5|]. split; [exact AEF5|]. split; [exact SO5|].
        split; [exact PAY5|]. split; [exact CFG5|]. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
        split; [exact ERR5|]. split; [exact UP5|]. split; [exact UR5|]. split; [exact MI5|]. split; [exact ST5| exact AUX5]. }
      assert (PSC5 : pscratch F m5).
      { unfold pscratch.
        split; [exists scr; apply K5; [exact SCR4| clear - ALO CE AAB AB47; lia| cbn; unfold P_V_OFF; clear - ALO CE AAB AB47; lia]|].
        split. { exists (firstn 24 sc2 ++ le8 (Z_to_bv 64 sn)). apply cb32_mergeB.
                 - apply K5; [exact SC244| clear - ALO CE AAB AB47; lia| cbn; unfold P_V_OFF; clear - ALO CE AAB AB47; lia].
                 - replace (ac_sp F + 64 + 24) with (ac_sp F + 88) by (clear; lia).
                   apply K5; [exact S884| clear - ALO CE AAB AB47; lia| cbn; unfold P_V_OFF; clear - ALO CE AAB AB47; lia]. }
        split; [exists (le8 (wz 27)); apply c8_cb8B; apply K5; [exact OPC4| clear - ALO CE AAB AB47; lia| cbn; unfold P_V_OFF; clear - ALO CE AAB AB47; lia]|].
        split. { exists (le8 (Z_to_bv 64 sn) ++ hl). unfold P_S_OFF. apply line_mergeB.
                 - apply K5; [exact W2644| clear - ALO CE AAB AB47; lia| cbn; unfold P_V_OFF; clear - ALO CE AAB AB47; lia].
                 - replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by (clear; lia).
                   apply K5; [exact HL4| clear - ALO CE AAB AB47; lia| cbn; unfold P_V_OFF; clear - ALO CE AAB AB47; lia]. }
        exists lc. unfold P_LOCALS_OFF. eapply (rw_cells_presP_WB F (winVP F)); [exact LC4| exact PRV| clear - ALO CE AAB AB47; lia|].
        intros a Ha. cbn in Ha. unfold winVP, P_V_OFF. clear - Ha ALO CE AAB AB47; lia. }
      assert (PR05 : presP F (winArmP F) m0 m5).
      { eapply presP_trans; [exact PR04|]. eapply presP_mono; [| exact PRV].
        intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. clear - Ha ALO CE AAB AB47; lia. }
      assert (OP5 : rw_cells psegs m5 (ac_sp F + 144) [C8 (wz 27)])
        by (apply K5; [exact OPC4| clear - ALO CE AAB AB47; lia| cbn; unfold P_V_OFF; clear - ALO CE AAB AB47; lia]).
      eapply (mut_skipB F d0 d4 st5 m0 m5 w5 LA LBL errv');
        [ exact AOK | exact FRM | exact AI5 | exact DI4 | exact MF04 | exact NOK | exact NLE | exact NSK | exact PR05 | exact PSC5 | exact OP5 ].
  Qed.
End PB.
