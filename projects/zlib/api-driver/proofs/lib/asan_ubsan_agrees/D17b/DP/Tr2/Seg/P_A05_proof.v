(*                       target_run segment P_A05 = ARM 5 (OP_DEF_TUNE) on the r2 PLAIN pin (api         ,            ,
   lps         ): the proof of the fixed statement D17b/DP/Tr2/Seg/P_A05.P_A05_stmt (= Tr2/ArmStmtP.arm_stmtPxB 5).
                   11-15                   (unit-d; Section Arm5O, Theorem tune_O): the same steps, with
   - the arm's own instructions walked in SegPA05.P_A05_head (r2 offsets, V = SPF+520, op word SPF+264);
   - librep / hp FREE (RULING R7): the 11-15 facts taken from the concrete librepP are the shared sites of              
     (R3): want_def_site_stmtO_r2 (A_wantdefO_stmt.v:142), deflateTune_siteO_r2 (A5PO.v:528-702 from ZD2 + LibRepP),
     note_siteG_r2 (A_noteGO.v:74), acct_tailK_r2's tail_generic_r2 / cnt_skip_r2 / acct_from_tailK_r2 (P_tails.v,
     P_infO_lib.v:243);
   - the librep laws as arm_machP field shapes (   ): LR_FRAME (lr_frame), LR_VM (lr_vm) (11-15 A5PO.v:120-121);
   - the budget form by the shared lift ArmBud_r2.arm_stmtPxB_of0 from BK5 / BKK5 (   ).
   Small pure lemmas without a built r2 twin are restated here under their 11-15 names (   ), each with its source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_u16_u64 PA_fr_lib PA_lib PA_minv PA_hnO PA_minvRS PA_model P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_mut.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2 ArmBud_r2 want_def_site_stmtO_r2 deflateTune_siteO_r2
     note_siteG_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A05.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A05_head.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small pure lemmas without a built r2 twin (          )              *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/P_arm_lib.v:76) a D-bind in continuation-passing form *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(* hnWin0_W17, rw_cells_nil17, li17, W17, winVP_W17, W17_arm, hn_band_of_op, pscratch_W17:       's built
   D17b/DP/Tr2/Sp/P_infO_lib (        ), the r2 port of 11-15 P_infO_lib.v (RULING    ) *)

(* ===================================================================== *)
(** ** A5PO's own helpers, ported (11-15 D17b/DP/Sp/A5PO.v:66-350)         *)
(* ===================================================================== *)
Section W17V.
Context {rc : runConstT}.
(** (A5PO.v:66, presP_W17V; r2 bounds: a munch inside the hn word [SPF+264, SPF+272) or inside [SPF+280, SPF+1168) keeps
    what a [presP F (W17 F)] protects; r2's W17 (      's Tr2/Sp/PA_minvRS) leaves the FNV prime word [SPF+272, SPF+280) out) *)
Lemma presP_W17V : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 272) \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 1168)) W ->
  presP F (W17 F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 264 <= x < ac_sp F + 272) /\ ~ (ac_sp F + 280 <= x < ac_sp F + 1168)))
                -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclient, W17, winVP, plib_w, GLOBALS_TOP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. lia.
  - unfold ralloc_static in NU. apply OUT. lia.
Qed.
End W17V.

(** the note's line (A5PO.v:237) *)
Definition tune_lineO (g l n c rcx : Z) : list Z :=
  s"def_tune g=" ++ sdecZ g ++ s" l=" ++ sdecZ l ++ s" n=" ++ sdecZ n ++ s" c=" ++ sdecZ c ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma tune_lineO_len : forall g l n c rcx, 1 <= zlength (tune_lineO g l n c rcx) <= 239.
Proof.
  intros g l n c rcx. unfold tune_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length g) as L1. pose proof (sdecZ_length l) as L2. pose proof (sdecZ_length n) as L3.
  pose proof (sdecZ_length c) as L4. pose proof (sdecZ_length rcx) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ g). generalize dependent (sdecZ l). generalize dependent (sdecZ n). generalize dependent (sdecZ c).
  generalize dependent (sdecZ rcx). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma tune_lineO_bytes : forall g l n c rcx, Forall (fun ch => 0 <= ch < 256) (tune_lineO g l n c rcx).
Proof.
  intros g l n c rcx. unfold tune_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the model side of the four reads vs the cursor's (A5PO.v:262-317, over A26D / PA_mut / PA_model) *)
Definition a5o_c1 (c : vmc) (P : list byte) : vmc := set_pc c (PA_mut.u16_pc c P).
Definition a5o_c2 (c : vmc) (P : list byte) : vmc := set_pc (a5o_c1 c P) (PA_mut.u16_pc (a5o_c1 c P) P).
Definition a5o_c3 (c : vmc) (P : list byte) : vmc := set_pc (a5o_c2 c P) (PA_mut.u16_pc (a5o_c2 c P) P).
Definition a5o_c4 (c : vmc) (P : list byte) : vmc := set_pc (a5o_c3 c P) (u8_pc (a5o_c3 c P)).
Definition a5o_dr (d : DS) : DS :=
  snd (A26D.choiceD 128 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 d))))))).

Lemma tune_reads_simO : forall hp (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (a5o_dr d) (a5o_c4 c P) /\ vm_wf (a5o_dr d) /\ dkeep d (a5o_dr d) /\ prstep d (a5o_dr d)
  /\ Z.of_N (fst (A26D.boundedD 258 d)) = PA_mut.u16_val c P mod 259
  /\ Z.of_N (fst (A26D.boundedD 258 (snd (A26D.boundedD 258 d)))) = PA_mut.u16_val (a5o_c1 c P) P mod 259
  /\ Z.of_N (fst (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 d)))))) = PA_mut.u16_val (a5o_c2 c P) P mod 259
  /\ 1 + Z.of_N (fst (A26D.choiceD 128 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 d))))))))
       = 1 + u8_val (a5o_c3 c P) P mod 128.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (BSTEP : forall (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d ->
            Z.of_N (fst (A26D.boundedD 258 dd)) = PA_mut.u16_val cc P mod 259
            /\ vm_rel hp PAY CFG (snd (A26D.boundedD 258 dd)) (set_pc cc (PA_mut.u16_pc cc P))
            /\ vm_wf (snd (A26D.boundedD 258 dd)) /\ dkeep dd (snd (A26D.boundedD 258 dd)) /\ prstep dd (snd (A26D.boundedD 258 dd))
            /\ d_prog (snd (A26D.boundedD 258 dd)) = d_prog d).
  { intros dd cc R W EP. pose proof (PA_mut.u16_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (PA_mut.u16D_prstep dd) as PS.
    unfold A26D.boundedD. destruct (A26D.u16D dd) as [x d1]. cbn [fst snd] in A, R1, W1, K1, PS |- *.
    change (DslState.DSL_BUF_MAX Lz) with 65536%N. cbn [N.ltb N.compare Pos.compare Pos.compare_cont].
    subst P. rewrite EP in A, R1. rewrite <- A.
    assert (XR : 0 <= x).
    { rewrite A. unfold PA_mut.u16_val. pose proof (u16_bounds (mv_frame_end cc) (to_bytes (d_prog d)) (mv_pc cc)) as B.
      destruct (Z_le_gt_dec (mv_pc cc) (mv_frame_end cc)) as [LE|GT].
      - destruct (B LE) as [B1 _]. lia.
      - unfold u16_fun, obyte. replace (mv_pc cc <? mv_frame_end cc) with false by (symmetry; apply Z.ltb_ge; lia).
        cbn [fst]. replace (mv_pc cc <? mv_frame_end cc) with false by (symmetry; apply Z.ltb_ge; lia). cbn. lia. }
    split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|].
    split; [exact PS|]. destruct K1 as [X _]. congruence. }
  assert (CSTEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (A26D.choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (A26D.choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (A26D.choiceD n dd)) /\ dkeep dd (snd (A26D.choiceD n dd)) /\ prstep dd (snd (A26D.choiceD n dd))).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
    unfold A26D.choiceD. destruct (A26D.u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1| exact PS]. }
  destruct (BSTEP d c REL WF eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
  destruct (BSTEP _ _ R1 W1 E1) as (F2 & R2 & W2 & K2 & S2 & E2).
  destruct (BSTEP _ _ R2 W2 E2) as (F3 & R3 & W3 & K3 & S3 & E3).
  destruct (CSTEP 128%N _ _ R3 W3 E3 eq_refl) as (F4 & R4 & W4 & K4 & S4).
  change (set_pc c (PA_mut.u16_pc c P)) with (a5o_c1 c P) in *.
  change (set_pc (a5o_c1 c P) (PA_mut.u16_pc (a5o_c1 c P) P)) with (a5o_c2 c P) in *.
  change (set_pc (a5o_c2 c P) (PA_mut.u16_pc (a5o_c2 c P) P)) with (a5o_c3 c P) in *.
  change (set_pc (a5o_c3 c P) (u8_pc (a5o_c3 c P))) with (a5o_c4 c P) in *.
  pose proof (u8_val_range (a5o_c3 c P) P) as B7.
  unfold a5o_dr. rewrite F1, F2, F3, F4.
  split; [exact R4|]. split; [exact W4|].
  split; [eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| exact K4]]]|].
  split; [eapply PA_mut.prstep_trans; [exact S1| eapply PA_mut.prstep_trans; [exact S2| eapply PA_mut.prstep_trans; [exact S3| exact S4]]]|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
Qed.

(** the operand model of the ladder (A5PO_head.v:66-82: t5_obyte / t5_u16 / t5_u8 over P_u16_u64 / P_aflag) *)
Lemma t5_obyte : forall fe P pc i, pc <= fe -> 0 <= i ->
  obyte fe P (t5_cur fe pc i) = (t5_byte fe P pc i, t5_cur fe pc (i + 1)).
Proof.
  intros fe P pc i H0 Hi. unfold obyte, t5_byte, t5_cur.
  destruct (Z.ltb_spec (pc + i) fe) as [LT|GE].
  - rewrite Z.min_l by lia. rewrite (proj2 (Z.ltb_lt _ _) LT). f_equal. lia.
  - rewrite Z.min_r by lia. rewrite (proj2 (Z.ltb_ge _ _) (Z.le_refl fe)). f_equal. lia.
Qed.
Lemma t5_u16 : forall fe P pc i, pc <= fe -> 0 <= i ->
  u16_fun fe P (t5_cur fe pc i) = (t5_byte fe P pc i + 256 * t5_byte fe P pc (i + 1), t5_cur fe pc (i + 2)).
Proof.
  intros fe P pc i H0 Hi. unfold u16_fun. rewrite (t5_obyte fe P pc i) by lia. rewrite (t5_obyte fe P pc (i + 1)) by lia.
  replace (i + 1 + 1) with (i + 2) by lia. reflexivity.
Qed.
Lemma t5_u8 : forall v P c,
  u8_val (set_pc v c) P = fst (obyte (mv_frame_end v) P c) /\ u8_pc (set_pc v c) = snd (obyte (mv_frame_end v) P c).
Proof. intros v P c. unfold u8_val, u8_pc, obyte. vmcbn. destruct (c <? mv_frame_end v); split; reflexivity. Qed.

(** the cursor's records after the reads, in the head's ladder terms (A5PO.v:320-350) *)
Lemma t5_fe_set : forall v x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. reflexivity. Qed.
Lemma t5_pc_set : forall v x, mv_pc (set_pc v x) = x.
Proof. reflexivity. Qed.
Lemma t5_set_set : forall v x y, set_pc (set_pc v x) y = set_pc v y.
Proof. reflexivity. Qed.
Lemma tune_bytesO : forall (c : vmc) (P : list byte), mv_pc c <= mv_frame_end c ->
  PA_mut.u16_val c P = t5_byte (mv_frame_end c) P (mv_pc c) 0 + 256 * t5_byte (mv_frame_end c) P (mv_pc c) 1
  /\ PA_mut.u16_val (a5o_c1 c P) P = t5_byte (mv_frame_end c) P (mv_pc c) 2 + 256 * t5_byte (mv_frame_end c) P (mv_pc c) 3
  /\ PA_mut.u16_val (a5o_c2 c P) P = t5_byte (mv_frame_end c) P (mv_pc c) 4 + 256 * t5_byte (mv_frame_end c) P (mv_pc c) 5
  /\ a5o_c3 c P = set_pc c (t5_cur (mv_frame_end c) (mv_pc c) 6)
  /\ u8_val (a5o_c3 c P) P = t5_byte (mv_frame_end c) P (mv_pc c) 6.
Proof.
  intros c P H.
  pose proof (t5_u16 (mv_frame_end c) P (mv_pc c) 0 H ltac:(lia)) as U0. rewrite (t5_cur0 _ _ H) in U0.
  change (0 + 1) with 1 in U0. change (0 + 2) with 2 in U0.
  pose proof (t5_u16 (mv_frame_end c) P (mv_pc c) 2 H ltac:(lia)) as U2. change (2 + 1) with 3 in U2. change (2 + 2) with 4 in U2.
  pose proof (t5_u16 (mv_frame_end c) P (mv_pc c) 4 H ltac:(lia)) as U4. change (4 + 1) with 5 in U4. change (4 + 2) with 6 in U4.
  pose proof (t5_obyte (mv_frame_end c) P (mv_pc c) 6 H ltac:(lia)) as O6.
  assert (C1 : a5o_c1 c P = set_pc c (t5_cur (mv_frame_end c) (mv_pc c) 2)).
  { unfold a5o_c1, PA_mut.u16_pc. rewrite U0. reflexivity. }
  assert (C2 : a5o_c2 c P = set_pc c (t5_cur (mv_frame_end c) (mv_pc c) 4)).
  { unfold a5o_c2. rewrite C1. unfold PA_mut.u16_pc. rewrite t5_fe_set, t5_pc_set, U2, t5_set_set. reflexivity. }
  assert (C3 : a5o_c3 c P = set_pc c (t5_cur (mv_frame_end c) (mv_pc c) 6)).
  { unfold a5o_c3. rewrite C2. unfold PA_mut.u16_pc. rewrite t5_fe_set, t5_pc_set, U4, t5_set_set. reflexivity. }
  split; [unfold PA_mut.u16_val; rewrite U0; reflexivity|].
  split; [rewrite C1; unfold PA_mut.u16_val; rewrite t5_fe_set, t5_pc_set, U2; reflexivity|].
  split; [rewrite C2; unfold PA_mut.u16_val; rewrite t5_fe_set, t5_pc_set, U4; reflexivity|].
  split; [exact C3|].
  rewrite C3. destruct (t5_u8 c P (t5_cur (mv_frame_end c) (mv_pc c) 6)) as [X _]. rewrite X, O6. reflexivity.
Qed.

(** (11-15 D17b/DslSpec/ArmGrowP.v:48, hstore_mf0; ArmGrowP is not built for r2) a slot store moves no frame field *)
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


Section Arm5r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the librep laws (   ): the arm_machP fields lr_frame and lr_vm (11-15 A5PO.v:120-121, LR_FRAME / LR_VM, there derived
      from the srep laws A5PO.v:97-107 of the concrete librepP) *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (** (11-15 A5PO.v:113) *)
  Hypothesis TW : towrite_stmt.
  (** the shared sites (R3, R7;              ) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.     (* 11-15 A5PO.v:117 WD *)
  Hypothesis deflateTune_siteO_r2 : deflateTune_siteO_r2_stmt librep hp.         (* 11-15 A5PO.v:116 ZD2 + LibRepP, :528-702 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                  (* 11-15 A_noteGO.v:74, used at A5PO.v:713 *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.                              (* 11-15 P_tails.tail_generic, A5PO.v:770 *)
  Hypothesis cnt_skip_r2 : cnt_skip_r2_stmt.                                      (* 11-15 P_tails.cnt_skip, via tail_rc2 A5PO.v:501 *)
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.             (* 11-15 A5PO.v:122 ACCT *)
  (** the model op (R4: dsl.c          OP_DEF_TUNE = ZArmsGen.op_def_tune) and the budget lift's keeps (   ) *)
  Hypothesis Z5 : zstepD 5%N = ZArmsGen.op_def_tune raw_malloc raw_free ps_so set_so_ps.   (* 11-15 A5PO.v:118 *)
  Hypothesis BK5 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 5%N.
  Hypothesis BKK5 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 5%N.

  Theorem tune_O : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5%N.
  Proof.
    unfold arm_stmtPx.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM EXK.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    destruct PSCR as ((scr & SB0) & (hn0 & SBH) & (hl & SBL) & (loc & SB2)).
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 5%N d) with (zstepD 5%N d).
    rewrite Z5. unfold ZArmsGen.op_def_tune.
    unfold arm_regsP. rewrite <- P_D5_ENTRY_arm. unfold wz in *.
    (* the op spill word [SPF+264, SPF+272) as one word *)
    pose proof (rw_cells_cb_words m (ac_sp F + P_HN_OFF) [] 1 hn0 [] SBH) as OPC.
    cbn [zcells zjunks app map firstn skipn] in OPC.
    lazymatch type of OPC with rw_cells _ _ _ [C8 ?w] => set (w264 := w) in OPC end.
    (* ==== +0xc54: want_def(V, NULL) ==== *)
    apply implM_prefix'. eapply (op5_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    (* ==== w <- want_def (hn = NULL) ==== *)
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WIs. unfold want_def_site_stmtO_r2_stmt, P_V_OFF in WIs.
      eapply (WIs F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P_D5_RET_WD) by (unfold P_D5_RET_WD; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR02 : presP F (W17 F) m m2) by (eapply presP_weakenO; [exact (hnWin0_W17 F)| exact PR2]).
    (* the op word's cell and the line band at m2 *)
    assert (OPC2 : rw_cells psegs m2 (ac_sp F + P_HN_OFF) [C8 w264]).
    { eapply (rw_cells_presP_keepO F (hnWinO_r2 F 0) m m2); [exact OPC| exact PR2| unfold P_HN_OFF; lia| cbn; unfold P_HN_OFF; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF, P_HN_OFF in *; cbn in Ha; lia| apply X; reflexivity]. }
    assert (SBL2 : rw_cells psegs m2 (ac_sp F + P_S_OFF) [CB 240 hl]).
    { eapply (rw_cells_presP_keepO F (hnWinO_r2 F 0) m m2); [exact SBL| exact PR2| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF, P_S_OFF in *; cbn in Ha; lia| apply X; reflexivity]. }
    unfold P_HN_OFF, P_S_OFF in OPC2, SBL2.
    (* ==== the four reads: pure D steps ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz TUNE_LEN_MAX) (A26D.boundedD TUNE_LEN_MAX)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz TUNE_LEN_MAX) (A26D.boundedD TUNE_LEN_MAX)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_bounded DslZlib.Lz TUNE_LEN_MAX) (A26D.boundedD TUNE_LEN_MAX)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice TUNE_CHAIN_MAX) (A26D.choiceD TUNE_CHAIN_MAX)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta zeta.
    change TUNE_LEN_MAX with 258%N. change TUNE_CHAIN_MAX with 128%N.
    set (P := to_bytes (d_prog d2)) in *.
    pose proof (tune_reads_simO hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as RS. cbv zeta in RS. fold P in RS.
    destruct RS as (REL4 & WF4 & K24 & PS24 & EG & EL & EN & EC).
    rewrite EG, EL, EN, EC. fold (a5o_dr d2).
    clear EG EL EN EC.
    set (d4 := a5o_dr d2) in *. set (c4 := a5o_c4 c2 P) in *.
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    fold P in PRE2.
    pose proof PRE2 as (_ & _ & _ & _ & _ & PCFE2 & _).
    destruct (tune_bytesO c2 P PCFE2) as (BG & BL & BN & C3E & BC).
    set (fe2 := mv_frame_end c2) in *. set (pc2 := mv_pc c2) in *.
    set (b0 := t5_byte fe2 P pc2 0) in *. set (b1 := t5_byte fe2 P pc2 1) in *. set (b2 := t5_byte fe2 P pc2 2) in *.
    set (b3 := t5_byte fe2 P pc2 3) in *. set (b4 := t5_byte fe2 P pc2 4) in *. set (b5 := t5_byte fe2 P pc2 5) in *.
    set (b6 := t5_byte fe2 P pc2 6) in *.
    pose proof (t5_byte_range fe2 P pc2 0) as RB0. pose proof (t5_byte_range fe2 P pc2 1) as RB1. pose proof (t5_byte_range fe2 P pc2 2) as RB2.
    pose proof (t5_byte_range fe2 P pc2 3) as RB3. pose proof (t5_byte_range fe2 P pc2 4) as RB4. pose proof (t5_byte_range fe2 P pc2 5) as RB5.
    pose proof (t5_byte_range fe2 P pc2 6) as RB6. fold b0 b1 b2 b3 b4 b5 b6 in RB0, RB1, RB2, RB3, RB4, RB5, RB6.
    rewrite BG, BL, BN, BC.
    change ((b0 + 256 * b1) mod 259) with (t5_good b0 b1). change ((b2 + 256 * b3) mod 259) with (t5_good b2 b3).
    change ((b4 + 256 * b5) mod 259) with (t5_good b4 b5). change (1 + b6 mod 128) with (t5_chain b6).
    pose proof (prstep_mf _ _ PS24 PC2) as MF24.
    assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF24); pose proof (mf_fe _ _ _ MF24); lia).
    assert (MF04 : mf 6 d d4) by (replace 6 with (6 + 0) by reflexivity; eapply mf_trans; [exact MF2| exact MF24| lia| lia]).
    pose proof (prstep_dinv _ _ PS24 PC2 DI2) as DI4.
    pose proof K24 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    assert (EHV4 : mv_h c4 = mv_h c2 /\ mv_arena c4 = mv_arena c2 /\ pws c4 = pws c2)
      by (subst c4; unfold a5o_c4, a5o_c3, a5o_c2, a5o_c1, pws; vmcbn; repeat split; reflexivity).
    destruct EHV4 as (EHV4 & EAR4 & PWS4).
    (* ==== +0xc60: the six operand bytes (the ladder) ==== *)
    pose proof REL2 as (E1 & E2 & E3 & E4 & E5 & Erest).
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (rewrite E1; unfold u8ro; subst P; exact PAY2).
    assert (PEND : mv_prog c2 + mv_prog_len c2 <= ac_sp F) by (rewrite E1, E2; clear - PTOP2 CE ALO AL; unfold zlength in *; lia).
    apply implM_prefix'.
    eapply (op5_ops _ (ac_sp F) pv c2 P m2 FR2 fc2).
    - (* OPS1 img_hi <= SP *) lia.
    - (* OPS2 SP + 1328 <= 2^64 *) lia.
    - (* OPS3 pv range *) exact PVR.
    - (* OPS4 VAT *) unfold P_V_OFF in V2. exact V2.
    - (* OPS5 the payload bytes *) exact PB2.
    - (* OPS6 mem_inv *) exact MEMI2.
    - (* OPS7 u8_pre *) unfold P_V_OFF in PRE2. exact PRE2.
    - (* OPS8 the payload below sp *) exact PEND.
    - intros m3 V3 PB3 MI3 MU3 WM3.
      (* the op word's cell and the line band at m3 (the ladder wrote V's cursor word only) *)
      assert (OPC3 : rw_cells psegs m3 (ac_sp F + 264) [C8 w264]) by (eapply rw_cells_transport; [exact OPC2| exact MU3| exact WM3| cbn; lia]).
      assert (SBL3 : rw_cells psegs m3 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SBL2| exact MU3| exact WM3| cbn; lia]).
      set (wv := set_pc c2 (t5_cur fe2 pc2 6)) in *.
      assert (PREw : u8_pre (ac_sp F + 520) wv P).
      { subst wv. rewrite <- C3E. unfold a5o_c3, a5o_c2, a5o_c1. apply PA_mut.u16_pre_next. apply PA_mut.u16_pre_next. apply PA_mut.u16_pre_next.
        unfold P_V_OFF in PRE2. exact PRE2. }
      (* ==== +0x1a68: the op word saved ; the chain byte ; the NULL test ==== *)
      eapply (op5_chain _ (ac_sp F) pv wv P _ m3 FR2 fc2).
      + (* CH1 *) lia.
      + (* CH2 *) lia.
      + (* CH3 pv range *) exact PVR.
      + (* CH4 VAT *) exact V3.
      + (* CH5 the payload bytes *) exact PB3.
      + (* CH6 mem_inv *) exact MI3.
      + (* CH7 u8_pre *) exact PREw.
      + (* CH8 the payload below sp *) exact PEND.
      + (* CH9 the op word's cell *) exact OPC3.
      + (* ===== want_def gave NULL: SKIP (+0x2470, then the shared tail's skip counter +0x3b08) ===== *)
        intros m4 z6 PV0 V4 PB4 MI4 OPC4 MU4 WM4.
        destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
        apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        assert (MU24 : munch [(ac_sp F + 264, ac_sp F + 272); (ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m2 m4).
        { eapply munch_trans; [| exact MU4]. eapply munch_weaken; [| exact MU3]. intros x X. cbn in X |- *. tauto. }
        assert (WM24 : wmono psegs m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
        assert (C4E : c4 = set_pc wv (u8_pc wv)) by (subst c4; unfold a5o_c4; rewrite C3E; reflexivity).
        rewrite <- C4E in V4.
        assert (STF4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24| cbn; lia]).
        assert (BAND4 : PCONSTS_any F m4) by (eapply pconsts_transport; [exact BAND2| exact MU24| exact WM24| cbn; unfold P_BAND_OFF; lia| cbn; unfold P_PRIME_OFF; lia]).
        assert (MC4 : MemInvPc librep hp F d4 st2 m4 c4).
        { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m4 _ c2 c4 LA2 LBL2 errv2);
            try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                      | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND4| exact MU24| exact WM24| exact MI4| exact STF4| exact V4| exact REL4| exact WF4
                      | exact E4A| exact E4H| exact E4T| exact E4B| exact E4P| exact E4C| exact E4S| exact E4N| exact EAR4| exact EHV4].
          all: try (eapply arena_chain_blocks_of; exact CH2).
          all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
          all: unfold zlength in *; lia. }
        assert (SBL4 : rw_cells psegs m4 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SBL3| exact MU4| exact WM4| cbn; lia]).
        assert (PR04 : presP F (W17 F) m m4).
        { eapply presP_trans; [exact PR02|]. eapply (presP_W17V F st2 LA2 LBL2 m2 m4 _); [exact HP2| exact AOK| exact MU24| exact WM24|].
          apply Forall_cons; [left; cbn; lia| apply Forall_cons; [right; cbn; lia| apply Forall_nil]]. }
        assert (PSCR4 : pscratch F m4).
        { destruct (hn_band_of_op F m4 (Z_to_bv 64 (Z.of_N 5)) hl OPC4 SBL4) as [HN4 SL4].
          eapply (pscratch_W17 F m m4 scr loc AOK); [exact SB0| exact SB2| exact PR04| exact HN4| exact SL4]. }
        assert (PRA4 : presP F (winArmP F) m m4) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR04]).
        assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 5%N d d4 m m4 st2 c4 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC4 PSCR4 PRA4 DI4 AF4)
          as (WFC4 & V4'' & MEMI4' & SP0 & SPB & PRM4 & TK).
        pose proof BAND4 as (af4 & rp4 & PC4').
        eapply (op5_skip _ (ac_sp F) 5 c4 (ac_k F) af4 rp4 m4 FR2 fc2); [lia| lia| exact WFC4| lia| unfold P_V_OFF in V4''; exact V4''| exact PC4'| exact MEMI4'| exact OPC4|].
        intros m5 y10 y11 y12 V5 MU5 WM5 MI5.
        replace (tail_fp5 (ac_sp F)) with (tail_fp (ac_sp F)) in MU5 by (unfold tail_fp, tail_fp5, P_V_OFF; rewrite <- ?Z.add_assoc; reflexivity).
        eapply (cnt_skip_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c4 FR2 fc2 WFC4 m5 5); [unfold P_V_OFF; exact V5| exact MU5| exact WM5| exact MI5|].
        eapply TK. exact FRM2.
      + (* ===== the stream at pv: deflateTune, the note ===== *)
        intros m4 z6 PNZ V4 PB4 MI4 OPC4 MU4 WM4.
        destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
        destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
        apply evt_done. cbn beta iota zeta.
        assert (MU24 : munch [(ac_sp F + 264, ac_sp F + 272); (ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m2 m4).
        { eapply munch_trans; [| exact MU4]. eapply munch_weaken; [| exact MU3]. intros x X. cbn in X |- *. tauto. }
        assert (WM24 : wmono psegs m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
        assert (C4E : c4 = set_pc wv (u8_pc wv)) by (subst c4; unfold a5o_c4; rewrite C3E; reflexivity).
        rewrite <- C4E in V4.
        assert (STF4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24| cbn; lia]).
        assert (BAND4 : PCONSTS_any F m4) by (eapply pconsts_transport; [exact BAND2| exact MU24| exact WM24| cbn; unfold P_BAND_OFF; lia| cbn; unfold P_PRIME_OFF; lia]).
        assert (MC4 : MemInvPc librep hp F d4 st2 m4 c4).
        { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m4 _ c2 c4 LA2 LBL2 errv2);
            try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                      | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND4| exact MU24| exact WM24| exact MI4| exact STF4| exact V4| exact REL4| exact WF4
                      | exact E4A| exact E4H| exact E4T| exact E4B| exact E4P| exact E4C| exact E4S| exact E4N| exact EAR4| exact EHV4].
          all: try (eapply arena_chain_blocks_of; exact CH2).
          all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
          all: unfold zlength in *; lia. }
        assert (SBL4 : rw_cells psegs m4 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SBL3| exact MU4| exact WM4| cbn; lia]).
        assert (PR24 : presP F (W17 F) m2 m4).
        { eapply (presP_W17V F st2 LA2 LBL2 m2 m4 _); [exact HP2| exact AOK| exact MU24| exact WM24|].
          apply Forall_cons; [left; cbn; lia| apply Forall_cons; [right; cbn; lia| apply Forall_nil]]. }
        assert (BC' : u8_val wv P = b6) by (rewrite <- C3E; exact BC).
        rewrite BC'.
        (* ---- the model: deflateTune is pure; then hstore ---- *)
        lazymatch goal with |- context [DeflateApi2.deflateTune_m ?a ?b ?cc ?dd ?ee] =>
          destruct (DeflateApi2.deflateTune_m a b cc dd ee) as [ds' rcv] eqn:ET end.
        cbv beta iota.
        apply implMD_modify_bind.
        change (sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hnv |}))
          with (def_slot_set d4 slot z ds' hnv).
        set (d5 := def_slot_set d4 slot z ds' hnv) in *.
        assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite E4H; exact NTH).
        assert (PWSL4 : nthN slot (pws c4) 0 = pv) by (rewrite PWS4; exact PWSL).
        (* ==== +0x1a98: the arithmetic ; jal deflateTune(s, good, lazy, nice, chain) ==== *)
        apply implM_prefix'.
        eapply (op5_args _ (ac_sp F) pv b0 b1 b2 b3 b4 b5 b6 m4 FR2 fc2); [exact RB0| exact RB1| exact RB2| exact RB3| exact RB4| exact RB5| exact RB6|].
        intros z5 z15 z16 z17.
        pose proof (Z.mod_pos_bound (b0 + 256 * b1) 259 ltac:(lia)) as GB. pose proof (Z.mod_pos_bound (b2 + 256 * b3) 259 ltac:(lia)) as LB.
        pose proof (Z.mod_pos_bound (b4 + 256 * b5) 259 ltac:(lia)) as NB. pose proof (Z.mod_pos_bound b6 128 ltac:(lia)) as CB'.
        assert (GM : -2^31 <= t5_good b0 b1 < 2^31) by (unfold t5_good; lia).
        assert (LM : -2^31 <= t5_good b2 b3 < 2^31) by (unfold t5_good; lia).
        assert (NM : -2^31 <= t5_good b4 b5 < 2^31) by (unfold t5_good; lia).
        assert (CM : -2^31 <= t5_chain b6 < 2^31) by (unfold t5_chain; lia).
        rewrite <- PWSL4.
        eapply evt_cut.
        { eapply (deflateTune_siteO_r2 F d4 st2 m4 c4 slot z ds hnv (t5_good b0 b1) (t5_good b2 b3) (t5_good b4 b5) (t5_chain b6)).
          - (* T1 *) exact AOK.
          - (* T2 the relation *) exact MC4.
          - (* T3 dinv *) exact DI4.
          - (* T4 slot *) exact SLT.
          - (* T5 the slot *) exact NTH4.
          - (* T6 good *) exact GM.
          - (* T7 lazy *) exact LM.
          - (* T8 nice *) exact NM.
          - (* T9 chain *) exact CM.
          - (* T10 the tuning ranges *) unfold t5_good, t5_chain. repeat split; lia.
          - (* T11 ra even *) unfold P_D5_RET_TUNE. rewrite unsigned_lit by (cbn; lia). cbn. reflexivity.
          - (* T12 frm0 *) exact FRM2. }
        intros ms5 PO5. unfold dtune_postO in PO5. rewrite ET in PO5. cbv beta iota in PO5.
        clear GB LB NB CB'.
        destruct PO5 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc5 & m5 & -> & FRM5 & RCR & MC5 & DI5 & PR45U).
        fold d5 in MC5, DI5.
        (* ---- the op word and the line band at m5 (the call wrote nothing at/above SPF outside V) ---- *)
        assert (OPC5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 5))]).
        { eapply (rw_cells_presP_keepO F (winVP F) m4 m5); [exact OPC4| exact PR45U| lia| cbn; lia|].
          intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        assert (SBL5 : rw_cells psegs m5 (ac_sp F + 280) [CB 240 hl]).
        { eapply (rw_cells_presP_keepO F (winVP F) m4 m5); [exact SBL4| exact PR45U| lia| cbn; lia|].
          intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        assert (MF05 : mf 6 d d5).   (* want_def's site moves the frame by mf 6; the reads and hstore by mf 0 *)
        { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF04| subst d5; unfold def_slot_set; eapply hstore_mf0; exact MF04| lia| lia]. }
        assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
        assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
        (* ==== +0x1b58: s4 := rc ; dsl_note(V, fmt, good, lazy, nice, chain, rc) ==== *)
        rewrite (ret_pc_even P_D5_RET_TUNE) by (unfold P_D5_RET_TUNE; cbn; lia).
        eapply (op5_note _ (ac_sp F) _ _ _ _ _ m5 FR2 fc5); [lia| lia|].
        apply evt_done.
        eapply implMD_bind.
        { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st2 m5 c4 ZF_def_tune_g _
                    [PA_i (t5_good b0 b1); PA_i (t5_good b2 b3); PA_i (t5_good b4 b5); PA_i (t5_chain b6); PA_i rcv] AddrP.a_target_run_31 [] []).
          (* THE NOTE SITE's SIDE GOALS, ONE NAMED BULLET EACH, in the order of note_siteG_r2's premises *)
          - (* N1  pactx_ok F *) exact AOK.
          - (* N2  MemInvPc F d st m c *) exact MC5.
          - (* N3  FRAME: none *) apply rw_cells_nil17; lia.
          - (* N4  FRAME-SIZE *) cbn; lia.
          - (* N5  SP-ALIGN *) exact A16.
          - (* N6  SP-LOW *) unfold P_VNOTE_DEPTH_r2; lia.
          - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
          - (* N8  FMT *) vm_compute; reflexivity.
          - (* N9  ARGS *) cbn [args_static_r2 arg_static_r2 app].
            split; [li17 GM|]. split; [li17 LM|]. split; [li17 NM|]. split; [li17 CM|]. split; [li17 RCR| exact I].
          - (* N10 RENDERS *) unfold nl; apply U_zlinesD.zline_def_tune; [exact GM| exact LM| exact NM| exact CM| exact RCR].
          - (* N11 FP-CALLS *) vm_compute; reflexivity.
          - (* N12 LINE-LEN *) apply tune_lineO_len.
          - (* N13 LINE-BYTES *) apply tune_lineO_bytes.
          - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
          - (* N15 OUT-ROOM *) clear - OB5; lia.
          - (* N16 frm0 fc *) exact FRM5. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
        set (l1 := s"def_tune g=" ++ _ ++ _) in *.
        assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply tune_lineO_len).
        assert (DI6 : dinv (vnote_d_r2 true l1 d5)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5]).
        assert (MF06 : mf 7 d (vnote_d_r2 true l1 d5)).
        { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
        set (d6 := vnote_d_r2 true l1 d5) in *.
        set (c6 := vnote_vmc_f_r2 true l1 c4 (zlength l1) (vnote_emitted_r2 c4 (zlength l1))) in *.
        rewrite (ret_pc_even P_D5_RET_NOTE) by (unfold P_D5_RET_NOTE; cbn; lia).
        (* the op word and the line band at m6 (the note writes below SPF, in V's out words and in stdout) *)
        assert (OPC6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 5))]).
        { eapply rw_cells_transport; [exact OPC5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SBL6 : rw_cells psegs m6 (ac_sp F + 280) [CB 240 hl]).
        { eapply rw_cells_transport; [exact SBL5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        (* the window: W17 from m to m6 *)
        assert (PR06 : presP F (W17 F) m m6).
        { eapply presP_trans; [exact PR02|].
          eapply presP_trans; [exact PR24|].
          eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W17 F)| exact PR45U]|].
          eapply presP_weakenO; [exact (winVP_W17 F)| exact PR6]. }
        assert (PSCR6 : pscratch F m6).
        { destruct (hn_band_of_op F m6 (Z_to_bv 64 (Z.of_N 5)) hl OPC6 SBL6) as [HN6 SL6].
          eapply (pscratch_W17 F m m6 scr loc AOK); [exact SB0| exact SB2| exact PR06| exact HN6| exact SL6]. }
        assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR06]).
        assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
        pose proof MC6 as (_ & _ & _ & _ & _ & _ & BAND6 & _).
        (* ==== ret (rc_okZ rc), the accounting; +0x1b80 snez s11,s4 ; j +0x3960 ; the reloads ; the shared tail ==== *)
        apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 5%N d d6 m m6 st6 c6 (rc_okZ rcv) AOK NOK NLE NSK RCB MC6 PSCR6 PRA6 DI6 AF6)
          as (WFC6 & V6' & MEMI6' & SP0 & SPB & PRM6 & TK).
        destruct BAND6 as (af6 & rp6 & PC6').
        eapply (op5_post _ (ac_sp F) rcv 5 (ac_k F) af6 rp6 m6 FR6 fc6); [lia| lia| exact RCR| exact PC6'| exact OPC6|].
        replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
        eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c6 FR6 fc6 WFC6 m6 5 (rc_okZ rcv));
          [lia| exact RCB| exact V6'| exact PRM6| exact MEMI6'|].
        eapply TK. exact FRM6.
  Qed.

  (** THE SEGMENT: the fixed statement, by the shared budget lift (   ) *)
  Theorem P_A05_proof : P_A05_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof. exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5%N tune_O BK5 BKK5). Qed.
End Arm5r2.
