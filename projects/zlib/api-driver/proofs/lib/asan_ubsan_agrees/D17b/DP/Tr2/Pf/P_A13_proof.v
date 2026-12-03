(*                      D17b/DP/Tr2/Pf/P_A13_proof.v = the proof of row P_A13 (Tr2/Seg/P_A13.P_A13_stmt = arm_stmtPxB 13, ARM 13
   def_reset) on the r2 plain pin (api r2         ,             plain         , lps         ),                 11-15 arm-13 proof
   (w2 plain-tactic sources D17b/DP/Sp/P_dresetO.v dreset_walkO l.155-381, P_dresetO_tail.v dr_tail_bothO l.236-668,
   P_dresetPxP.v dreset_PxP l.113-118) with the r2 offsets, frame (Tr2/PSpFrame: V at SPF+520, hn at SPF+280) and register file
   (s4..s10 handed back, s10 = cfg_len).
   r2 op 13 CHANGED (RULING R4,                            ): no flag, no deflateResetKeep, no refusal; so the 11-15 Section
   hypotheses RKG (P_dresetO.v:141), KEEP (P_dresetPxP.v:101), SD_P17_P (P_dresetPxP.v:102), SREP_DEF_LA_P (P_dresetPxP.v:110) and
   the keep branch fall away. The machine pieces are Tr2/Pf/P_A13_walk.v, the note line Tr2/Pf/P_A13_line.v.
   SECTION HYPOTHESES (each from a published file; 11-15 source in brackets):
     LR_FRAME, LR_VM, LR_HP_NONE : the arm_machP fields lr_frame, lr_vm, lr_hp_none (   ) [the 11-15 Let LR_FRAME / LR_VM,
       P_dresetO.v:146-147, and the concrete hpP of LibRepP.v:170];
     TW : towrite_stmt (   ) [P_dresetPxP.v:90];
     Z13 : zstepD 13 = Op13_r2.op_def_reset_r2P (R4) [P_dresetPxP.v:99];
     want_def_site_stmtO_r2 (         ,    ) [WD, P_dresetPxP.v:97];
     deflateReset_siteO_r2 (         ) [RESET P_dresetPxP.v:98 with the re-file of P_dresetO_tail.v l.267-473];
     LR_DEF_HN_CLEAR, LR_WORDS_APART (LibRepDef_r2) [the second lu_same and lux_words_apart of P_dresetO_tail.v (rc = 0 branch)];
     LibRepCur_def_cnt_r2 (LibRepCurDef_r2; the     's word of       ) [SREP_DEF_ADLER_P, P_dresetPxP.v:92];
     minvc_reframe_h_r2 (plain twin of          's du site) [A_sitesHP.minvc_reframe_h, used in P_dresetO_tail.v rc = 0];
     note_siteG_r2 (      ) [A_noteGO.note_siteG, P_dresetO_tail.v:502];
     tail_generic_r2, acct_from_tailK_r2 (      , row P_H1_ACCT) [P_tails.tail_generic, P_infO_lib.acct_from_tailK,
       P_dresetO.v:148 and :311];
     BK13, BKK13 : bud_keep / blk_keep at 13 (   ) [A13_closedP.v BLKK and ArmBudPO.arm_stmtPxB_ofP's two keep facts].
   Small pure lemmas restated under their 11-15 names (   ): see each comment. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Znumtheory.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* rc_okZ, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free: implMD_modify_bind *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure LibInvD ArmKitP BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib P_A13_walk P_A13_line.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2 deflateReset_siteO_r2 LibRepDef_r2 LibRepCurDef_r2
     minvc_reframe_h_r2 note_siteG_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op13_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_A13.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** small pure facts (RULING    ), each with its 11-15 source          *)
(* ===================================================================== *)
Section Helpers.
Context {rc : runConstT}.
(** the six 11-15 conjuncts of pactx_ok (r2 pactx_ok may carry the C1 seventh conjunct pk_cfg (ac_k F) = ac_cfg F) *)
Lemma pactx_facts : forall F, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

(** (11-15 D17b/DslSpec/ArmGrowP.v l.38-52, restated) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v l.172-195 vnote_d_mf / vnote_d_dinv, for note_siteG_r2's copy vnote_d_r2) *)
Lemma vnote_d_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.111-116, rw_cells_nil17, restated) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** (11-15 D17b/DP/Sp/P_arm_lib.v l.76-78, implMD_bind_cps; and Tr2/Sp/PA_fr_lib.v l.108-110, implM_prefix', restated) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** (11-15 PA_minv.pconsts_transport with the r2 two-band form of    ) *)
Lemma pconsts_munch : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 -> PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & B1 & B2) MU WM D1 D2. exists af, rp. split.
  - eapply rw_cells_transport; [exact B1| exact MU| exact WM| rewrite const_cells_size; exact D1].
  - eapply rw_cells_transport; [exact B2| exact MU| exact WM| exact D2].
Qed.

(** a cell list at / above SPF outside a presP window survives it (Tr2/Pf/P_fr_lib.v l.401-409, spriv_presP's T, restated) *)
Lemma rw_cells_presP : forall F (W : Z -> Prop) m m' A cs,
  presP F W m m' -> rw_cells psegs m A cs -> 0 <= ac_sp F -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegs m' A cs.
Proof.
  intros F W m m' A cs PR [[Hwf HB] HW0] SP0 LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
Qed.

(** a store below SPF or into the arm's S / V / locals band keeps what [presP F (winArmP F)] protects (11-15 P_dresetO.v
    l.85-102 presP_W17V13, over the r2 window winArmP) *)
Lemma presP_munchA : forall F st L m m' W,
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + P_S_OFF <= fst iv /\ snd iv <= ac_sp F + P_SAVES_OFF)) W ->
  presP F (winArmP F) m m'.
Proof.
  intros F st L m m' W HP AOK MU WM FW a Ha HC.
  pose proof (pactx_facts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + P_S_OFF <= x < ac_sp F + P_SAVES_OFF))) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. unfold P_S_OFF, P_SAVES_OFF in *. lia. }
  unfold pclient, winArmP, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; [exact H1|]. intros X. apply H2. right; right. exact X.
  - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    apply OUT. left. lia.
  - unfold ralloc_static in NU. apply OUT. left. lia.
Qed.

(** (11-15 D17b/DslSpec/ZArmsDef2.v l.297-309, land_lnot_u64, restated: its module is not built for r2) *)
Lemma land_lnot_u64 : forall a c, 0 <= a < 2^64 -> 0 <= c -> 0 <= Z.land a (Z.lnot c) < 2^64.
Proof.
  intros a c Ha Hc. split; [apply Z.land_nonneg; lia|].
  destruct (Z.eq_dec (Z.land a (Z.lnot c)) 0) as [->|Hz]; [lia|].
  assert (E : a = Z.land a (Z.ones 64)) by (rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  rewrite E at 1. rewrite <- Z.land_assoc.
  assert (Hb : 0 <= Z.land (Z.ones 64) (Z.lnot c)) by (rewrite <- Z.ldiff_land; apply Z.ldiff_nonneg; left; unfold Z.ones; vm_compute; discriminate).
  pose proof (proj2 (Z.land_nonneg a (Z.land (Z.ones 64) (Z.lnot c))) ltac:(lia)) as Hn.
  rewrite E, <- Z.land_assoc in Hz.
  assert (Ha0 : a <> 0) by (intros ->; rewrite Z.land_0_l in Hz; congruence).
  apply Z.log2_lt_pow2; [lia|]. eapply Z.le_lt_trans; [apply Z.log2_land; lia|].
  eapply Z.le_lt_trans; [apply Z.le_min_l|]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma sd_h_sd_h : forall (d : DS) hs1 hs2, sd_h (sd_h d hs1) hs2 = sd_h d hs2.
Proof. intros d hs1 hs2. destruct d; reflexivity. Qed.
Lemma d_h_sd_h : forall (d : DS) hs, d_h (sd_h d hs) = hs.
Proof. intros d hs. destruct d; reflexivity. Qed.
Lemma set_nthN_set_nthN13 : forall {A} (l : list A) (i : N) a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros A l i a b. rewrite !set_nthN_set_nth. apply set_nth_set_nth13. Qed.

(** the arm's scratch bands lie outside V: they survive a presP over V's window *)
Lemma pscratch_presV : forall F m m', pscratch F m -> presP F (winVP F) m m' -> pactx_ok F -> pscratch F m'.
Proof.
  intros F m m' ((scr & S1) & (hb & S2) & (hl & S3) & (loc & S4)) PR AOK.
  pose proof (pactx_facts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
  unfold P_TR_FRAME, ARM_STACK_P in *.
  assert (NV : forall A n, ac_sp F <= A -> (A + n <= ac_sp F + P_V_OFF \/ ac_sp F + P_V_OFF + 648 <= A) -> A + n <= 2^64 ->
            forall a, A <= a < A + n -> ~ winVP F a) by (intros A n H1 H2 H3 a Ha X; unfold winVP in X; lia).
  unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_V_OFF in *.
  split; [exists scr| split; [exists hb| split; [exists hl| exists loc]]];
    (eapply rw_cells_presP; [exact PR| eassumption| lia| lia| cbn; lia| apply NV; [lia| unfold P_V_OFF; cbn; lia| cbn; lia]]).
Qed.
End Helpers.

Section Arm13R2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the arm_machP fields the walk uses (   ) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis TW : towrite_stmt.
  Hypothesis Z13 : zstepD 13%N = op_def_reset_r2P.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCur_def_cnt_r2_stmt librep hp.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis BK13 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Hypothesis BKK13 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).
  #[local] Abbreviation POSTF F d m := (arm_postP librep hp F 13%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)).

  (** THE ACCOUNTING END: from the shared tail's entry (s3 = 13, s11 = the rc) to the arm's post (11-15 P_dresetO.v l.308-312) *)
  Lemma acct_end13 : forall F (d d4 : DS) (m0 m4 : word -> option byte) st (c : vmc) (rcv : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MINVC F d4 st m4 c -> pscratch F m4 -> presP F (winArmP F) m0 m4 -> dinv d4 -> arm_frame d d4 -> frm0 fc ->
    evt psegs (POSTF F d m0 (tt, account_fun (Z.of_N 13) rcv d4) st)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (Z.of_N 13)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F))
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F)))
               (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FR (Z_to_bv 64 P_ACCT) fc None m4 (seg_rom psegs)).
  Proof.
    intros F d d4 m0 m4 st c rcv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 FR fc
           AOK NOK NLE NSK RCB MC PSC PR DI AF FRM.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 13%N d d4 m0 m4 st c rcv AOK NOK NLE NSK RCB MC PSC PR DI AF)
      as (WFC & V4 & MI4 & SP0 & SPB & PRIME & TK).
    change (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (Z.of_N 13)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F))
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F)))
               (Z_to_bv 64 rcv) x28 x29 x30 x31)
      with (plregs (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13
               x14 x15 x16 x17 x18 (Z_to_bv 64 (Z.of_N 13)) (Z_to_bv 64 rcv) x28 x29 x30 x31).
    change P_ACCT with P_TAIL_GENERIC.
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N 13) rcv);
      [lia| exact RCB| exact V4| exact PRIME| exact MI4|].
    apply TK. exact FRM.
  Qed.

  (** a slot's handle word is the cell record's word, and a live K_DEF slot's word is not NULL *)
  Lemma slot_word_rel : forall PAY CFG (d : DS) (c : vmc) (j : N),
    vm_rel hp PAY CFG d c -> vm_wf d -> (j < 16)%N -> hp (h_p (nthN j (d_h d) h_empty)) (nthN j (pws c) 0).
  Proof.
    intros PAY CFG d c j REL WF Hj.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (hs_rel_nth hp _ _ (N.to_nat j) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
    rewrite nthN_nth, nthN_nth, pws_nthP.
    destruct (nth (N.to_nat j) (mv_h c) (0, 0, 0)) as [[kj pj] nj]. cbn in R |- *. destruct R as (_ & R2 & _). exact R2.
  Qed.

  (** the scan's first hit is the want_def slot: no earlier live K_DEF slot holds the same word (11-15 P_dresetO_tail.v rc = 0,
      LibRepP.lux_words_apart; here LR_WORDS_APART with LR_HP_NONE) *)
  Lemma first_hit13 : forall m PAY CFG (d : DS) (c : vmc) LA LBL (slot : N) (pv : Z),
    librep m d (pws c) LA LBL -> vm_rel hp PAY CFG d c -> vm_wf d -> (slot < 16)%N -> nthN slot (pws c) 0 = pv -> 0 < pv ->
    h_p (nthN slot (d_h d) h_empty) <> None ->
    forall j, (j < slot)%N -> h_kind (nthN j (d_h d) h_empty) = K_DEF -> nthN j (pws c) 0 <> pv.
  Proof.
    intros m PAY CFG d c LA LBL slot pv LRm REL WF SLT PWS PVP NSOME j Hj Kj E.
    destruct (h_p (nthN j (d_h d) h_empty)) as [o|] eqn:Ej.
    - apply (LR_WORDS_APART m d (pws c) LA LBL j slot LRm ltac:(lia) SLT ltac:(lia)); [rewrite Ej; discriminate| exact NSOME| congruence].
    - pose proof (slot_word_rel PAY CFG d c j REL WF ltac:(lia)) as HW. rewrite Ej in HW. apply LR_HP_NONE in HW. lia.
  Qed.

  (** THE CORE: arm_stmtPx 13 (11-15 P_dresetO.dreset_walkO l.155-381 + P_dresetO_tail.dr_tail_bothO at full = 1) *)
  Theorem arm13_x : @arm_stmtPx rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 13%N.
  Proof.
    unfold arm_stmtPx.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM XK.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof (pactx_facts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof PSCR as ((scr & SB0) & (hb & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* the S band [SPF+280, +240) = the hn word | [SPF+288, +232) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 280) [] 1 h0 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw.
    set (w280 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [N0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
    clear SBs SBw.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d) with (zstepD 13%N d).
    rewrite Z13. unfold op_def_reset_r2P, op_def_reset_r2.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_mP_r2.
    unfold arm_regsP. rewrite <- P_DR_ENTRY_arm. unfold wz in *.
    (* ==== target_run+0xcf0: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (op13_s0_r2 _ (ac_sp F) (Z_to_bv 64 w280) m FR fc); [lia| unfold P_TR_FRAME; lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_munch; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
    assert (MIN1 : MemInvP librep hp F d st m1).
    { eapply (minv_reframe librep hp LR_FRAME LR_VM F d d st m m1 [(ac_sp F + 280, ac_sp F + 288)] c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; constructor; [cbn; lia| constructor]).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_munchA F st (LA ++ LBL) m m1 _); [exact HP| exact AOK| exact MU1| exact WM1|].
      constructor; [right; cbn; unfold P_S_OFF, P_SAVES_OFF; lia| constructor]. }
    assert (SH21 : rw_cells psegs m1 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (PSC1 : pscratch F m1).
    { destruct PSCR as ((scr' & S1) & (hb' & S2) & (hl' & S3) & (loc' & S4)). unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF in *.
      split; [exists scr'; eapply rw_cells_transport; [exact S1| exact MU1| exact WM1| cbn; lia]|].
      split; [exists hb'; eapply rw_cells_transport; [exact S2| exact MU1| exact WM1| cbn; lia]|].
      split; [| exists loc'; eapply rw_cells_transport; [exact S4| exact MU1| exact WM1| cbn; lia]].
      pose proof (proj2 (rw_cells_app psegs m1 (ac_sp F + 280) [C8 (Z_to_bv 64 0)] [CB 232 h2])) as J.
      cbn [cells_size csize Nat.add app] in J. change (Z.of_nat 8) with 8 in J. replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in J by lia.
      pose proof (rw_cells_merge psegs m1 (ac_sp F + 280) [] [C8 (Z_to_bv 64 0); CB 232 h2] [] ltac:(rewrite app_nil_r; exact (J (conj N1 SH21)))) as J3.
      cbn [cells_size csize Nat.add app] in J3. eexists. exact J3. }
    clear V REL CH SCR HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1 SB0 SBH SB1 SB2 SH2 PSCR.
    destruct MIN1 as [c1 MC1].
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_def (hn = SPF + 280) ==== *)
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, P_V_OFF, P_WDHN_OFF_r2 in WDs.
      eapply (WDs F d st m1 c1 LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [reflexivity| eexists; exact N1])| exact FRM| idtac ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_DR_RET_WD) by (unfold P_DR_RET_WD; lia).
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (PVR : 0 <= pv < 2^64) by (destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]).
    assert (PR12 : presP F (winArmP F) m1 m2).
    { eapply presP_mono; [| exact PR2]. intros a [X|[_ X]]; unfold winArmP, winVP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; right; right; lia. }
    assert (PR02 : presP F (winArmP F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (SH22 : rw_cells psegs m2 (ac_sp F + 288) [CB 232 h2]).
    { eapply rw_cells_presP; [exact PR2| exact SH21| lia| lia| cbn; lia|]. intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X|]; cbn in Ha; lia. }
    assert (PSC2 : pscratch F m2).
    { destruct PSC1 as ((scr' & S1) & (hb' & S2) & _ & (loc' & S4)). unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF in *.
      split; [exists scr'; eapply rw_cells_presP; [exact PR2| exact S1| lia| lia| cbn; lia| intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X|]; cbn in Ha; lia]|].
      split; [exists hb'; eapply rw_cells_presP; [exact PR2| exact S2| lia| lia| cbn; lia| intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X|]; cbn in Ha; lia]|].
      split; [| exists loc'; eapply rw_cells_presP; [exact PR2| exact S4| lia| lia| cbn; lia| intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X|]; cbn in Ha; lia]].
      pose proof (proj2 (rw_cells_app psegs m2 (ac_sp F + 280) [C8 w'] [CB 232 h2])) as J.
      cbn [cells_size csize Nat.add app] in J. change (Z.of_nat 8) with 8 in J. replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in J by lia.
      pose proof (rw_cells_merge psegs m2 (ac_sp F + 280) [] [C8 w'; CB 232 h2] [] ltac:(rewrite app_nil_r; exact (J (conj N2 SH22)))) as J3.
      cbn [cells_size csize Nat.add app] in J3. eexists. exact J3. }
    assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    clear PSC1 PR01 PR12 SH21 N1 MU1 WM1 MI1 V REL WF1 BAND CH SCR HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX MC1.
    destruct w as [[[[slot hnv] z] ds]|].
    2: { (* ===== want_def gave NULL: SKIP (target_run+0x1758 li s11,2 ; j P_ACCT) ===== *)
      cbn beta iota zeta.
      apply implM_prefix'.
      eapply (op13_s1_r2 _ (ac_sp F) pv m2 FR2 fc2); [exact PVR| |].
      2: { intros PNZ. exfalso. apply PNZ. exact WRES. }
      intros PV0. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (acct_end13 F d d2 m m2 st2 c2 DSL_SKIP); first [exact AOK| exact NOK| exact NLE| exact NSK| (unfold DSL_SKIP; lia)
        | exact MC2| exact PSC2| exact PR02| exact DI2| exact AF2| exact FRM2]. }
    (* ===== want_def gave the stream: deflateReset ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). subst w'.
    cbn beta iota zeta.
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER.
    cbv iota beta zeta.
    set (rcv := zr_rc zr) in *.
    set (z' := zr_strm zr) in *.
    set (hn' := if rcv =? Z_OK then Z.land hnv (Z.lnot DEF_USED) else hnv).
    unfold ZArmsGen.hstore.
    apply (implMD_modify_bind psegs). cbv beta.
    set (d6 := sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |})).
    apply implM_prefix'.
    match goal with |- evt psegs ?P _ => remember P as POSTK eqn:EPK end.
    eapply (op13_s1_r2 _ (ac_sp F) pv m2 FR2 fc2); [exact PVR| intros PV0; exfalso; lia|].
    intros _.
    subst pv. set (pv := nthN slot (pws c2) 0) in *.
    eapply evt_cut.
    { eapply (deflateReset_siteO_r2 F d2 st2 m2 c2 slot z ds hnv); [exact AOK| exact MC2| exact DI2| exact SLT| exact NTH| vm_compute; reflexivity| exact FRM2]. }
    intros ms3 PO3. unfold dreset_postO in PO3. rewrite ER in PO3.
    destruct PO3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI5 & PR3).
    change (zr_rc zr) with rcv in RCR |- *. change (zr_strm zr) with z' in MC3, DI5.
    rewrite (ret_pc_even P_DR_RET_RESET) by (unfold P_DR_RET_RESET; lia).
    set (d5 := def_slot_set d2 slot z' ds' hnv) in *.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
    assert (N3 : rw_cells psegs m3 (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]).
    { eapply rw_cells_presP; [exact PR3| exact N2| lia| lia| cbn; lia|]. intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia. }
    assert (PR23 : presP F (winVP F) m2 m3) by exact PR3.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (HL2 : length (d_h d2) = 16%nat) by exact (vw_h_len _ (di_wf _ DI2)).
    assert (NTH6 : h_p (nthN slot (d_h d6) h_empty) = Some (ZO_def z' ds')).
    { subst d6. rewrite d_h_sd_h, nthN_nth, set_nthN_set_nth, nth_set_nth_same by lia. reflexivity. }
    assert (MF26 : mf 0 d2 d6) by (subst d6; eapply hstore_mf0; exact MF2).
    assert (DI6 : dinv d6).
    { subst d6. apply hstore_dinv; [exact DI2| reflexivity| unfold K_DEF; lia|].
      subst hn'. destruct (rcv =? Z_OK); [apply land_lnot_u64; [exact HNR| unfold DEF_USED; lia]| exact HNR]. }
    (* ==== FROM THE NOTE's PIECE (target_run+0x2e88: after the scan, or rc <> 0) TO THE ARM's END ==== *)
    assert (NTAIL : forall (c6 : vmc) (m6 : word -> option byte) (y1 y10 y11 y12 y13 y14 y15 u0' u1' u2' u3' u4' w27 u5' u6' u7' u8' : word) (fc6 : bv 32),
      MINVC F d6 st2 m6 c6 -> presP F (winVP F) m2 m6 -> nthN slot (pws c6) 0 = pv -> frm0 fc6 -> y12 = Z_to_bv 64 rcv ->
      evt psegs POSTK
        (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0' u1' u2' (Z_to_bv 64 pv) s1
                 y10 y11 y12 y13 y14 y15 u3' u4'
                 s2 (Z_to_bv 64 (Z.of_N 13)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F))
                 (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F)))
                 w27 u5' u6' u7' u8')
            FR2 (Z_to_bv 64 P_DR_NOTE_AT) fc6 None m6 (seg_rom psegs))).
    { intros c6 m6 y1 y10 y11 y12 y13 y14 y15 u0' u1' u2' u3' u4' w27 u5' u6' u7' u8' fc6 MC6 PR26 PWS6 FRM6 ->.
      pose proof (LibRepCur_def_cnt_r2 F d6 st2 m6 c6 slot z' ds' AOK MC6 SLT NTH6) as CNT. rewrite PWS6 in CNT.
      destruct CNT as (_ & _ & _ & ADL & _ & _ & ADR & _).
      eapply (op13_note_r2 _ (ac_sp F) pv rcv (Z_to_bv 64 (zs_adler z')) m6 FR2 fc6); [lia| unfold P_TR_FRAME; lia| lia| exact RCR| exact ADL|].
      apply evt_done. rewrite EPK. cbv beta.
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF2); pose proof (mf_out_bytes _ _ _ MF26); lia).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st2 m6 c6 ZF_def_reset_r2 (reset_line_r2 rcv (zs_adler z'))
                  [PA_i rcv; PA_lu (zs_adler z')] AddrP.a_target_run_68 [] []);
          [ exact AOK | exact MC6 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | apply zline_def_reset_r2; [exact RCR| exact ADR]
          | vm_compute; reflexivity
          | apply reset_line_r2_len
          | apply reset_line_r2_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB6
          | exact FRM6 ].
        split; [split; [lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64);
                              rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]]|].
        split; [split; [exact ADR| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply Z.mod_small; exact ADR]| exact I]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      set (l1 := reset_line_r2 rcv (zs_adler z')) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply reset_line_r2_len).
      assert (DI7 : dinv (vnote_d_r2 true l1 d6)) by (apply vnote_d_dinv; [lia| exact OB6| exact DI6]).
      assert (MF07 : mf 7 d (vnote_d_r2 true l1 d6)).
      { replace 7 with ((6 + 0) + 1) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF26| lia| lia]| apply vnote_d_mf; [lia| pose proof (mf_pc _ _ _ MF26); pose proof (mf_fe _ _ _ MF26); lia]| lia| lia]. }
      rewrite (ret_pc_even P_DR_RET_NOTE) by (unfold P_DR_RET_NOTE; lia).
      assert (PR27 : presP F (winVP F) m2 m7) by (eapply presP_trans; [exact PR26| exact PR7]).
      assert (PSC7 : pscratch F m7) by (eapply pscratch_presV; [exact PSC2| exact PR27| exact AOK]).
      assert (PRA7 : presP F (winArmP F) m m7).
      { eapply presP_trans; [exact PR02|]. eapply presP_mono; [| exact PR27]. intros a X; unfold winArmP, winVP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; right; right; lia. }
      assert (AF7 : arm_frame d (vnote_d_r2 true l1 d6)) by (eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= ZArmsD.rc_okZ rcv <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rc), the accounting; target_run+0x2ea0 j P_ACCT ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply op13_noted_r2.
      replace (if rcv =? 0 then 0 else 1) with (ZArmsD.rc_okZ rcv) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      eapply (acct_end13 F d (vnote_d_r2 true l1 d6) m m7 st7 _ (ZArmsD.rc_okZ rcv));
        first [exact AOK| exact NOK| exact NLE| exact NSK| exact RCB| exact MC7| exact PSC7| exact PRA7| exact DI7| exact AF7| exact FRM7]. }
    (* ==== target_run+0xd0c: the join (a0 = rc) ==== *)
    eapply (op13_join_r2 _ (ac_sp F) rcv hnv m3 FR2 fc3); [lia| unfold P_TR_FRAME; lia| exact RCR| exact HNR| exact MEMI3| exact N3| |].
    - (* ===== rc <> 0: the note at the OLD n ===== *)
      intros RNZ.
      assert (E6 : d6 = d5).
      { subst d6 d5 hn'. unfold def_slot_set. replace (rcv =? Z_OK) with false by (symmetry; apply Z.eqb_neq; unfold Z_OK; exact RNZ). reflexivity. }
      eapply (NTAIL c2 m3); [rewrite E6; exact MC3| exact PR23| reflexivity| exact FRM3| reflexivity].
    - (* ===== rc = 0: the inlined dsl_hset scan (K_DEF, n := hn & ~DEF_USED), then the note at the NEW n ===== *)
      intros RZ.
      assert (EHN : hn' = Z.land hnv (-257)).
      { subst hn'. rewrite RZ. cbn [Z.eqb Z_OK]. unfold DEF_USED. reflexivity. }
      assert (VR3 : vm_wf d5) by exact WF3.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
      assert (ARR : 0 <= mv_arena c2 < 2^64).
      { eapply arena_head_range; [exact CH3| exact HP3|]. intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      assert (WFC3 : vmc_wf c2).
      { eapply vm_rel_wf; [exact REL3| exact WF3| unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia
                          | unfold zlength in *; lia| exact ARR| exact (proj1 (VAT_lengths _ _ _ V3))]. }
      assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hnv |}).
      { subst d5. unfold def_slot_set. rewrite d_h_sd_h, nthN_nth, set_nthN_set_nth, nth_set_nth_same by lia. reflexivity. }
      set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := Z.land hnv (-257) |}).
      assert (HPV : hp (h_p e2) pv).
      { pose proof (slot_word_rel (ac_pay F) (ac_cfg F) d5 c2 slot REL3 WF3 SLT) as X. rewrite NTH5 in X. exact X. }
      assert (N257 : 0 <= Z.land hnv (-257) < 2^64).
      { change (-257) with (Z.lnot 256). apply land_lnot_u64; [exact HNR| lia]. }
      destruct (hsetP_rel hp (ac_pay F) (ac_cfg F) d5 c2 slot e2 pv (Z.land hnv (-257)) REL3 WF3 WFC3 SLT eq_refl
                  ltac:(rewrite NTH5; reflexivity)
                  ltac:(intros j Hj Kj; eapply (first_hit13 m3 (ac_pay F) (ac_cfg F) d5 c2 LA3 LBL3 slot pv LR3 REL3 WF3 SLT eq_refl ltac:(lia));
                        [rewrite NTH5; discriminate| exact Hj| exact Kj])
                  eq_refl HPV ltac:(lia) N257 ltac:(cbn; unfold K_DEF; lia))
        as (EHS & REL4 & WFC4 & PWS4).
      assert (E6 : sd_h d5 (set_nthN slot (d_h d5) e2) = d6).
      { subst d6 d5 e2. unfold def_slot_set. rewrite EHN. rewrite d_h_sd_h, sd_h_sd_h, set_nthN_set_nthN13. reflexivity. }
      rewrite E6 in REL4.
      replace (ac_sp F + 728) with (ac_sp F + 520 + 208) by lia.
      eapply (hsetR2 _ (ac_sp F + 520) c2 pv (Z.land hnv (-257)) m3 FR2 fc3); [exact V3| exact WFC3| exact MEMI3| lia| exact N257| lia| unfold VSIZE; lia|].
      intros y11 y13 y14 y15 m4 MU4 WM4 MI4 V4.
      change (h_kind e2) with 3 in EHS. rewrite EHS in V4.
      set (c4 := hset_cP c2 slot 3 pv (Z.land hnv (-257))) in *.
      assert (EP4 : pws c4 = pws c2) by exact PWS4.
      (* the new D-state's representation at the old memory (LR_DEF_HN_CLEAR), then re-packaged at m4 *)
      assert (ST5 : ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
      { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as X. rewrite ER in X. cbn [fst snd] in X. apply X. exact RZ. }
      assert (LR6 : librep m3 d6 (pws c4) LA3 LBL3).
      { rewrite EP4. pose proof (LR_DEF_HN_CLEAR m3 d5 (pws c2) LA3 LBL3 slot z' ds' hnv LR3 SLT NTH5 HNR ST5) as X.
        assert (E7 : def_slot_set d5 slot z' ds' (Z.land hnv (Z.lnot DEF_USED)) = d6).
        { rewrite <- E6. unfold def_slot_set. subst e2. unfold DEF_USED. reflexivity. }
        rewrite <- E7. exact X. }
      assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]).
      assert (BAND4 : PCONSTS_any F m4)
        by (eapply pconsts_munch; [exact BAND3| exact MU4| exact WM4| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (MC4 : MINVC F d6 st2 m4 c4).
      { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d5 d6 st2 m3 m4 [(ac_sp F + 520 + 192, ac_sp F + 520 + 576)] c2 c4 LA3 LBL3 errv3);
          first [ exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact LR6| exact AEF3| exact SO3| exact PAY3| exact CFG3
                | exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK| exact BAND4| exact MU4| exact WM4
                | exact MI4| exact ST4| (unfold P_V_OFF; exact V4)| exact REL4| exact (di_wf _ DI6)| reflexivity
                | (constructor; [unfold P_LOCALS_OFF; cbn; lia| constructor])
                | (subst d6 d5; reflexivity) ]. }
      assert (PR34 : presP F (winVP F) m3 m4).
      { intros a Ha HC. split; [| intros X; apply WM4; exact X]. apply MU4. rewrite wa_unsigned by lia.
        destruct HC as [[H1 H2]|[HC|[HC NU]]].
        - cbn. split; [| exact I]. unfold winVP, P_V_OFF in H2. lia.
        - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; left; exact Hb)) as (R1' & R2' & R3' & R4' & R5').
          cbn. split; [| exact I]. lia.
        - unfold GLOBALS_TOP, PRELRO_LO in HC. cbn. split; [| exact I]. lia. }
      eapply (NTAIL c4 m4); [exact MC4| eapply presP_trans; [exact PR23| exact PR34]| rewrite EP4; reflexivity| exact FRM3| rewrite RZ; reflexivity].
  Qed.

  (** THE ROW: P_A13_stmt, by the shared budget lift (     ArmBud_r2.arm_stmtPxB_of0 with BK13, BKK13) *)
  Theorem P_A13_proof_lemma : P_A13_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A13_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 13%N arm13_x BK13 BKK13).
  Qed.
End Arm13R2.
(* Print Assumptions P_A13_proof_lemma: in the audit file D17b/DP/Tr2/Pf/P_A13_check.v (     the command alone takes > 2 s) *)
