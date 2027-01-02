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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Znumtheory.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsD.   (* rc_okZ, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free: implMD_modify_bind *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure LibInvD ArmKitP BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib P_A13_walk P_A13_line.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2 deflateReset_siteO_r2 LibRepDef_r2 LibRepCurDef_r2
     minvc_reframe_h_r2 note_siteG_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op13_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_A13.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A13_proof () := KReplay.lz_vm "##`sI;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP3Tr28ArmStmtP5actxP00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C!utk8pscratch!tB25Logic3and00!sA82ex!s@4!tw,4list00C9!tuU3Lib4Step8rw_cellsC:!uc]5DPImg5psegsC!yIn_spK!usA2I!usZ5Cells4cell00K!skf5!tx<3nat!zR/!sE71!u^B1C56Stdlib6ZArith6BinInt1Z3add!w:dPSpFrame8P_HN_OFF!sxl7P_S!swp<P_LOCAL!s|i!z'+presP!sumwinV!sum8pactx_okC=!sxa2Pf;P_A13_proof7Helpers;!t-%facts!#469q!#46-!#7?3Z00!z_<6modulo!#7}=Z!#7X>1Z!{c>2le!#5TZ8RunConst4ATOP!#4dolo!sul;ARM_STACK_P!|Ql:P_TR_FRAME!unpab!#4T<pow!#=+F1C4!sh&5Lists4List2In!xTW6Malloc<!s,%Blocks5block!ull6ac_buf!yTqb!{9d7ATOP_lo!~&9or!#@ie!#8-,V_OFF!}Y>t!x'XCommon7RunDraw:atop_range!t8<>pow_pos_nonneg!us84True!#4[=:pow!sf&!zH+9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_modC!#D+7not!|E=mul!sC=div!sC<=mod!v'$bound!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wE=1!{G[9LiaTuning9zify_doneI!wm5:ZM!s1';!uf%!t2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#LH<uni!t\?4kind!vD8!t|37!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!#Ih>!us$!sF=!#QV&2!tZE!sIF3!sIE5!vbF5!ulI3!sqF3!sqI!tdG6!z?<8B!sJ&!sH6!}L-CZ!sT$Checker_soundK!#GH:1!{6=bool!#X%-!sF81!tZA=!tZ0!sR6!}~&4f!|i5!ts%5False!tV4!#W,,1!uS:x01!#KBy>!#W#&_presPK!uy@!#5{/!y>E!#6x%4!{I>3Pol!ul/!#KE5!t6L5!sOK7!}&E7!#Mf<of_natC!#WZ_:!w9%size".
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
  ltac2:(KReplay.run1z (kr_t_P_A13_proof ()) [] "#%ekp%1p%2p%3p%4p%5p'2g0000g001AS1!s-$dS11g002BS12Q!s%1g002gS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g003LQ10Q11Q15!sV%:O1pB1000S1;Q1;g003nS1<f2f1O2g005@S1=g005[S1>g0065S1?Q1:O1S1@Q1@g006US1Ag007[S1Bf3g008cS1Cf4!t@$:2S1Dg00:RS1Eg00;WS1Fg00<\S1GQ!s%~!s%~!s%Yg00=;S1H!w?%IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1!s$~!tO$P!sKE!s$1S1Qf0!y'$=ZS1RQ1EO1O3S1SO4i203scrpB0120O2Q1=Q1>Q!y7$Q1AQ!y,&>:S1TQ!y0+>WS1UO2Q1DQ1EQ1FQ1Of!sc$!t%,VO4i212hn!t$$1!t$9Q!s{/?iS1W!s{0G!s%~!s%~!s%~!s%~!s%~!s%;Q!zxE!s$~!s$~!s$~!s$0S1X!}-3YO4i222hl!}-$2O2!}'AA:S1Z!}'0P!sx3[O4i233loc!sy$3O2O2O2g00BPS1\f4g00C_S1]f4O1f3f2O4g00DnS1^p,2rcf5O2Q1<f6f4O2!#:O$!s+%f0!ti35Q1Cf6O1Q1SO4!#4@+!sK16Q1Cf7!sK0!#3a57!u\&8O1Q!#4Y$V!sT&!#498!sV0WO2Q1Y!sV&!va6!sS0!v\$[!sS&!v;&Q1\f8Q1]f8O1f7f6O4Q!v+'9!v+%:f8!v+1!v2,!t4'8Q1Cf9!u_&!u%6:!tT&;!uYJ!sV0!uYC!sS0!uY9!t/4;!sZ&<!t_J!sV0!t_C!sS0!t_5Q1\f<Q1]f<O1f;f:!w8-=!w8%>f<!z>C=!t2&>!u79!sS1>!sS&?!sS5!ub6?!sT&@!ubG!sS0!ub9@Q1]f@O1f?f>!ub-A!ub%Bf@!ytC@!t2&A!u5/!u/6B!sN&C!u/G!sS0!u/7!t,4C!sX&D!t,G!sS0!t,3Q1\fDQ1]fDO1fCfB!v4-E!v4%FfD!xpCE!t0&F!t]GF!sS&G!sS5!sQ3G!sQ&H!u0;HQ1]fHO1fGfF!u0-I!u0%JfH!x>CH!t0&I!t[/!tU3J!sK&K!tU9!sS1K!sS&L!sS5Q1\fLQ1]fLO1fKfJ!u$-M!u$%NfL!w25!t$'M!t$&N!t$/Q1\fOQ1]fOO1fNfM!sz-PO2g00F@fQ!#::$=g00GcS1_g00H=S1`g00H[S1aQ1CfQO1g00I;S1bQ!#M`$c!se$IYS1dO3!sd%J7S1eg00JSS1f!t3$!s\$KYS1gfQO!#4^&e!tw$g!sz&LhS1hO2!t3&!sI0!tE'N=S1i!t=$OQS1j!sN1j!sK&P`S1kQ1bQ12Q!#Oc&lQ1bg00Q=S1mQ!s%,!sG,n!#>0&oO1S1pO2S1q!t7$QbS1rg00R9S1sg00SGS1t!t8&TWS1u!tS$!#7\%!}<+_Q1`Q!vO%RO1Q1cO2Q!v=&!tz$!v3'Q1gfR!v-4!sY$!v%&!sD3!sw&iO2Q1j!sD1!s5$Q1qO2Q1rQ1sQ1t!s8%u!sN$!tr+Q1<fSfQO2f0!tx0T!txCU!tx4U!tx-!sD3!s8$!tx+!sD0!s5$!tx2!s8$u!sN$3!vj0!tS2V!tS4V!tS-!sD3!s8$!tS+!sD0!s5$!tS2!s8$u!sN$!#<w'<fWfU!vK%!tY2X!tY4Y!tY-Y!tY4Y!tY-!sD0!s5$!tY2!s8$u!sN$3!v+1!t8$Z!t8-Z!t84Z!t8-!sD0!s5$!t82!s8$u!sN$!#9>%<f[fY!ui+!t>$\!t>-\!t>4]!t>-]!t>1]!t>4!s8$u!sN$3!uN2Cf^!sp-^!sp1^!sp4!s8$u!sN$3!u-%_f]!u-/Cf`!sv-`!sv1a!sv4!s8$ufa!sv'!sP'b!sP4!s8$ufbO1O3Q1<fcfa!tF+jfd!sV4e!sV%eO1O3g00U!y],e!#4Y&!s%em!s%:!sA>!s%5!#5g%vO1S1w!#M-:x!s?9!s$OS1y!|\,O2S1zQ1`!s%$eQ1CfiO1f!s=${g00VoS1|!xB%!#_f$!xK&jO1g00WIS1}O2S1~O2!xg'~!vt1m!s2-nO1S20O1S21O1S22!ta-23O2f!|z$S24!t>&3f!za$kQ1l!sz$8O1S25O2S26O2S27!u%$=Q1ef5!#[K%XZS28f0Q1Tf5f4!}r%S29Q1]fn!uJ$2:g00Y6S2;!xt+=Q1z!t?$!y/,!y+~!y+$mQ!x5gO2S2<O2S2=g00ZDS2>!vG$pO2S2?Q28Q1dQ1lO2S2@!uV$d!sB$!s?'q!#@T0S2A!sK'!sY$Bg00ZlS2Cg00[HS2D!t&%f1O3pB0000i242HapB0124S2EQ2BQ2C!si'!t'/!sF$FQ!tl%!x,%GQ!ta+25!ta+26!ta3H!s|&!tL%25!tL,!tF'I!tF0!sh0!sF$Jg00[lS2KQ1CftO!#<T&!tt%!s8$!s5,cO2S2L!s4'aQ1Cfv!sX&S2MO2S2N!tm/g00\]S2OQ1Cfu!sN&g00]>S2P!#=s&cQ1dO3S2QO1S2R!s<'!s~&Tg00]WS2SQ1cg00^4S2T!tC1UO2Q2MO2O3!tA+^QS2V!sL/!x>'!sW$W!#67&!u7'w!sr+X!sQ%2X!s6$!vF'g00_8S2Y!sR/!sx$!u0$2S2ZQ1=!s7'!sx$x!sx+[!vY%2[!sQ$!sx/_S2\!sR/Q2Q!ur&!uX%y!sj+]!v?$!s`+`ES2^!sH/!s`,!tL%z!s`+_!s5&!sd/kS2`g00aGS2!sT2beQ2bQ!ws%{!t&+!wX-|!wX$Q!wS$!tt&|!sN&O2!tK&!s7,!tC'Q!wR%!s?'Q!wG5}!tQ+!vx&2c!wG0Q!wB%!sM'Q!w75~!sh+d!w7&d!w70Q!w2%~!w29p+01@!sA'!w2,Q!w,$!sC0!w01p+01A!s^+!s5'!se,T!sJ4!s_-B!s;,p-0p-0!#9V&!s%8Dg00bSS2eg00c?S2fg00ckS2gQ1`g00dTS2h!sO$!}:$iQ!s?$Q!s:&LO2S2j!s4'JO2S2kO3O3g00e=S2lO2Q1DQ2eQ2f!s_1NO2!s71KO2S2mQ!se%Q!s`%RQ2eO1!s7$1?!s2$g00eiS2n!s_$!s+,g00fGS2oQ1`f7O2f4g00feS2pQ1`O1O4f2!sT'!sI$9O2f5Q!sD+O4f1!st/!sL&8O2f9!sL,f3!s>&6O2O4O4g00gCS2q!sE$g00gaS2rg00hES2s!s;'i0S2tg00iOS2uQ2ug00ioS2vQ2rQ!sL&Q2tQ!sB$Q2vg00jO!s?:k3S2w!sB;WS2x!u~%lBS2y!vp$!zs$zg00leS2{Q!s<&dO2S2|!u5$mLS2}O7O6S2~g00mlS30Q2uO1Q!t79Q!t2'nNS31!st$4O2S32Q2{g00o1S33!sG%oTS34!vh$zQ!sP%20O2O3!s3&13O2S35O3O4Q!tP$8Q!tH+!v6:107S36!td9!t{>!ul'yO2S37g010[S38!tU'!#Rd%2S39!tX&g011BS3:!sx7f;O6O7!txBQ!tsW!vU$Q32!tf'5O2O3S3;Q!ty,mQ14O1S3<O2S3=!t|&!s|B=g011fS3>!t/';!v,&2!wF$?O3S3@!wI'!uOy!w-+!#H-&O2S3A!uN$!u;KQ!u6,A!sw'v!v?%B!u3Kg012MS3C!u8VB!t{$;!t{I@!sS$A!vrL!y+G!xn+!zi&D!{:'!#GMC8!#F78S3EO2S3FO3!t|$2!uQ'!tz`9!sr$D!srh5Q2{Q2|!sr3!}L:<O6O8!s$1g0131!sS,vO2S3Gg013Sf0f2g014Eg014_S3Hg015?S3IO2Q1_Q!s6%_f0f2O2Q3IO3dg016K!w6$df1O3O4S3Ji254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x!#d<$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__x9!s4$@i2A4__p!tL%Ai2B4__p!tL%B!#>]D2Qg016jS3K!#J4%3L!#@6$f4!#C7'f9O2f1!#Bu,!#Bc%yf2O2f:O!#X6+f5f8O2S3Mf9O2Q28f9Q1TQ3MQ!#r\/ef7!s\$28f:Q1Tf7f8!sD'!#Rj&8!#uF$T!sP%S3N!#Jf%TQ3N!ss$!sY%!sT&7Q3E!s9%!t'%!s/$!u;$7Q1dO3fB!#Jx-!s+J128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0Q3KQ2<f2fFQ1}fJfK!#CE%DO1Q1g!s0+!#Rv&f1f7fCfDfEfHfVfZf^OCi2C7__arith!z%$Ci2D1r!s1$Di2E1q!s1$Ei2F3H12!s3$Fi2G3H11!s3$Gi2H3H10!s3$Hi2I2H9!s2$Ii2J2H8!s2$JQ3Kei2K2H7!s6$Ki2L2H6!s2$Li2M2H5!s2$Mi2N2H4!s2$Ni2O2H!s~%Oi2P1H!s1$Pi2Q7__sat4!t&%Qi2R!s7&!tG%Ri2S!s7%5!sd%Si2T!s7&!u&%Ti2U!s7&!uH%Ui2V5ATOPR!s5$Vi2W1X!{F$WQ2PQ2:O1S3Oe!#Qj$i2X1!#S=$Xi2Y2H!}/%Yi2Z2H!{{%Zi2[2H!|=%[i2\1!$30$\i2]1A!s1$]!|,'{Q24Q!#XW$29Q3O!y2-X!yJ:\!s+$]g017GS3P!#p&2gQ!#[H$!$#k,S3Q!{~&!sQ4T!sT+!#[916!#8<-RO!#y:-S3SO2S3T!sxRm!$=u%!s},UO!#tG-S3VO2S3W!szL!#]2,3<!#:A4XO!#rv-S3YO2S3ZO2S3[O2g017bS3\Q1@Q3Qf_g018<S3]fhQ1]fhO1fgffQ1CfhO1!$,X,Qf_O!$,X-3^fHf^Q!#\{+2=Q2?Q2AQ2EQ2FQ!#W]$k!#Og&3_!#W`+kO1O2Q!#WU1m!sP+`!#YA13a!#R[%l!sI+b!#R^/!sa$!#R^0!st'O2Q3`!#6[+S3c!#RU%!t=,d!#RX5n!sD+e!#RX$3e!#RX/S3f!#R[%!sP,g!#R^5o!sD+h!#6N$3h!#R^/S3i!#Ra%!sP,j!#Vp2pO!#Ra3S3k!#Rd$!sC+S3l!#Vn2q!sA+m!s5&!se,nQ2`Q2!sM2oeS3pQ3o!w5&r!s?+q!w50s!w55s!w5,!tJ%!s7'S3r!wD/s!wD&!sE,t!wD6!#^&&S3u!wD&u!wD2v!wD&!sP,w!wD6!#]p&S3x!wD&x!wD2y!wD&!sP,z!wD-U!w80{!w8&!#]y'3|!sR-XQ!#\t$!sV,}!v:&!#]]'3~!sP$[!#VX$!#>m3DQ2eg019bS40!#U4$g01:NS41!s1%;7!s-&X!#FL&42Q2jO3S43!#Ud%!sQ$Q42!#Um&GQ1H!sP%4O3!s;'HO2S45!#V#$f!t7+<6!s-&!#a3%O2Q45O3S46!#Vh&!#Wc'j!s/'m!s/'k!t&'IO2S47O3!s$'Q2l!y'%!#W3&!#W1&!#V054O2S48f2!s5&5O2!#VY$!s4$3O2S49O4Q!#V1%!#GB;!s=:~Q!#TLF!#Gd%!#JZ%!#T2'AO3Q39!#Sw,S4:!#OWw7!#I~1!#I&87!#SPF!#S9I!#L6&5!#KBgD!#M&o!#L6-S4;!x0I2|!uF0!#LE+Q3GQ3JpB212!#BP$!#Bb$!#Iz$!#Ir$!#Ij$:!s+$;!s+$<!s+$A!}e6!#I@'!#5b+f5!#re%!#I@33O2f6!#Gw'5!#Gw$!#H0$f5!s@%!sr$5!$%z%eQ1df5!$2{6!s+2!#GmBAf0Q2<f2Q1g!#gw$!#G6+Q!#h2$f7fAfMfQfUO;!v/$C!s+$D!s+$E!s+$I!s+$!vY%K!s+$L!s+$M!#=h+rO1O2e!s<$N!s+$Y!s+$Z!s+$[!s+$O!s+$P!s+$Q!s+$!#EH$S!s+$VS4<!#?2<3_Q3aQ3bQ3cQ3dQ3fQ3gQ3iQ3jQ3kQ3lQ3nQ!#:X$3qQ3sQ3tQ3vQ3wQ3yQ3zQ3{Q3|Q3}Q!#7$,!s%$!#4D$!#4B+o!x?$O2S4=!#3o+!#36A!|L1!yz?!tA$ef0f0!xH$1!#x<$!#lw$1S4>!sR$!wES!#==%!wIi?!#CU=GQ2HQ2IQ2J!#Ca%!#Ax'4!#wI'!s;$!#Ca-3h!#CR14A!#?C%!#An'4B!#?C/o!#?C4o!#?C+3h!#?4,4C!#?4%!#Ar'4D!#?45!#AX'4E!#?4$4E!#?404F!#?4%!sP,G!#?4/3m!#>}%m!#>}04H!#>}%!#Ay'4I!#CC2!#A{&!#?1-4J!#?1%!#B@'4K!s^,3rQ!#AX$!sV,L!#C4+!#Ap'4MeS4NQ4M!vo&!#AA'4O!vo0u!vo5u!vo-x!vo/P!vo&!#AE'4Q!vo&2NQ28Q2M!vX2R!vX&!#AJ'4S!vX02X!vX%2X!vX2T!vX&!#AS'4U!vX3x!vX7V!vX&!#wp'4W!#Fu2!#v}'!s2%!sb,XQ!#Q3$2_Q1!#BZ5Q!#BU&!#@g+44Q!#A`1Q!#AF'!#BS'!#A=-!#B_'!#A;?S4Y!#A>8!#p<$f2Q48!#pe,49f4!#p~-S4Z!#A=B!#@-D!#hHFnO2S4[Q38g01=HS4\!ts$!#dn$lO2S4]Q11Q1oO1!#AR'S4^!#@$f5!#e}9mQ1mQ2!#RN24_!#p,$8Q4[!tV+`!tVC!#?8J!ta8!$1v$S4aO2O3S4b!tK$!v>$4]Q19O3S4c!#?i1!#?gRQ1!#?UA4!#?U0S4dQ1ef3Q1qO2S4e!#?T%2Q4_O2!#H+$f!sk&4!|b$S4g!sJ&4Q4aO2!$-C3!s+2!#?S7f0f2Q1jf|!#?:&|O1f7fGfKfWO8S4!#_A%!s+$!#:tLT!#5$&!tf+!#:x^T!s+$U!s+$V!t-,hO1g01=kS4ig01>KS4jQ3^!xF%kO2S4l!tH%S4m!#=?$hO1Q4kQ!#;m>!#@8~!#@8,!#@-,!#qNV!zn%!|z?mQ17!|p/n!{N%o!#r$H!t#$4oQ3?O3S4p!#H`0!#A\F!#hx&0!xo%!s0%nO2S4q!#Gm&Q4q!#w1$4rf0!#9Q%128Q!#A~V|!y',r!z3'!s5-!tG$s!tG,s!tG&t!sH&O2!#BXa!tP&4l!zX,!tD&u!tD,u!tD&v!sH&O2O2S4weQ!s&$mO5O<O4Q3PQ3TQ3[Q!#`o%SfWQ!#`j3!t3+3RO2S4x!$rQ/WO!#`u-4yfHfVQ!#Hl~!#HlI!#HbQ!{C13R!{#%z!#HxO!z7%!vC%{!yx`!#Hx+!ym+!s}%|!#I'c}!#I'H4@Q4AQ4BQ4CQ4DQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ!#D~$4OQ4PQ4QQ4RQ4SQ4TQ4UQ4VQ4WQ!#Az=!#@b,!#@-f!#?-D!#=xr4z!#5_,5O1S4~!yJ$50Q38Q!#=ep4dQ4eQ4fQ!#<q&!#<t$3RO2Q4~!#<yYQ!#<[\!#<^'!tP1!#<cr4xQ4iQ4jQ4yO1O1S51O2S5!t:&S53f0Q4xQ51Q!{;?!#<Q~!#<Ql!yL&!#;wH!#;i$!#4K'!#;iNQ4{!wv%!#;`&4rQ4{!#;Vi4|!t&&!#;C%4tQ4|!#;4j52Q!#:}&4vQ4xO2O2S54eQ!s&$3!#:n,WQ3Z!#:n&VfO!#:n>UO2S55!#:n,XfO!#:n/56fHfN!#:n~!#:n~!#:n+U!#4J$7!#:nV!vC$8!#:ns!s}$9!#:nb5:!#:n~!#:n~!#:n~!#:nU57!#SK9!$_E,S5;!y^%<!#;&~!#;&0UO2Q5;!#;&~!#;&B!tP0!#;&r55!#;&%56!w$%=O2S5>!#;&&?f0Q55Q5=Q!{O?!#;&~!#;&m<!#;&S!#4_'!#;&O58!wv%!#;&,58!#;&i59!t&&!#;&+59!#;&k>!#;&-55!#;&$@eQ!s&$?!#;&&!#:y$YfJ!#:y>XO2S5A!%7:/J!#:y0BfHfI!#:y~!#:y~!#:y+X!#4A$C!#:yV!vC$D!#:ys!s}$E!#:ycF!#:y~!#:y~!#:y~!#:yVC!#:y6v!#:t+G!yY%H!#:t~!#:t0XO2Q5G!#:t~!#:tB!tP0!#:tsA!#:t&B!w$%IO2S5J!#:t&Kf0Q5AQ5IQ!{J?!#:t~!#:tmH!#:tTC!#:tWD!wv%!#:t-D!#:tjE!t&&!#:t,E!#:tkJ!#:t/A!#:t$LeQ!s&$K!#:t$!s$%Q1<fhffO2ei2^2NV!sn$^Q1<fgfe!s<$_2A!u4%_i2`3INB!vH$`i2a4AB4!vV%af1f0O2n20010!s#$12!s/&!sF$Pi2b3AA!sa%b!sSEc3ALO!s3$c!sSEd2CE!s2$d!sREe3A1!$Uz$e!sS+1!sS5!$NK$f3AOK!sS$fi2g2PR!s2$gi2h2S!$HI$h!s+$3!sq%i2i1x!sv112i!tK-j2S!$Mg$j!s+$2!tP21!sX3!sF'11!uE;k2S!$NU$ki2l2hb!s2$l!u}2!s~Vm2S!$OI$m!s+$0!txen2m'!s2$ni2o1!s}%oi2p1F!s1$po").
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
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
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
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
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
    clear V REL CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1 SB0 SBH SB1 SB2 SH2 PSCR.
    destruct MIN1 as [c1 MC1].
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_def (hn = SPF + 280) ==== *)
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, P_V_OFF, P_WDHN_OFF_r2 in WDs.
      eapply (WDs F d st m1 c1 LA1 LBL1 errv1 (ac_sp F + 280));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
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
    clear PSC1 PR01 PR12 SH21 N1 MU1 WM1 MI1 V REL WF1 BAND CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX MC1.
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
