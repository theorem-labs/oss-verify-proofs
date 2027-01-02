(*                       PROOF of the target_run segment U_A05 = ARM 5 (OP_DEF_TUNE) on the frozen r2 build         , UBSAN pin
               (lps         ): U_A05_stmt = D17b/DU/Tr2/ArmStmtP.arm_stmtPxB 5 over the FREE zstepD .. librep hp (RULING R1, R7).
   Route: the 11-15 proof D17b/DP/Sp/A5PO.v (Section Arm5O, Theorem tune_O, l.352-772; plain-tactic source in w2), the same
   steps over the r2 UBSan code (        UBSan section: dsl_step is INLINED, the walk has the plain shape) and the r2 UBSan
   vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}; the machine pieces are U_A05_walk (symbol + offset, entry target_run+0x1120).
   Section Hypotheses (               ; each with its 11-15 source):
     Z5                    : zstepD 5 = ZArmsGen.op_def_tune ..              A5PO.v:118 (dsl.c fa6ddf48 l.935-950 unchanged, R4)
     TW                    : towrite_stmt                                    A5PO.v:113 (   ; for the note site)
     LR_FRAME, LR_VM       : arm_machP fields lr_frame / lr_vm over librep   A5PO.v:120-121 (   )
     want_def_site_stmtO_r2:                                                 A5PO.v:117 (WD)
     deflateTune_siteO_r2  :                                                 A5PO.v:116 + LibRepP re-file l.528-707 (ZD2, R7)
     note_siteG_r2         :                                                 A5PO.v:713 (A_noteGO.note_siteG)
     acct_from_tailK_r2    :                                                 A5PO.v:122 (ACCT = P_infO_lib.acct_from_tailK)
     BK5, BKK5             : bud_keep / blk_keep at 5                            (the budget lift, sites/du/ArmBud_r2)
   No other Hypothesis. The minvc reframe after the reads (A5PO.v:481) is the BUILT DU Tr2/Sp/PA_fr_lib.minvc_reframe over the
   Section's LR_FRAME / LR_VM (     no site); the accounting tail's machine walk is this row's own (U_A05_walk.u5_tail).
   Built r2 modules imported (   ,    ;       round l0p): D17b/DU/Tr2/Sp/{PA_fr_lib, PA_model, PA_lib, P_fr_lib},
   D17b/DU/Sp/U_u8, D17b/DU/Tr2/Sites/{want_def_site_stmtO_r2, deflateTune_siteO_r2, note_siteG_r2, acct_tailK_r2, ArmBud_r2},
                                  (image free). Local lemmas:     restatements with no built twin (named at each). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool Znumtheory.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_fr_lib PA_model PA_lib P_fr_lib P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepDef_r2.   (* image free: def_slot_set *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2 deflateTune_siteO_r2 note_siteG_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A05.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A05_walk.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small local lemmas (RULING      pure, a few lines, 11-15 source named)                                         *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_arm_lib.v:76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/A5PO.v:150 (mod64_mod32_sO) *)
Lemma mod64_mod32_u5 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. apply Z.mod_mod_divide. exists (2^32). reflexivity. Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v:139 (li17): a 32-bit [int] argument word *)
Ltac li17u H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_u5].

(* ===================================================================== *)
(** ** the model side of the seven reads (11-15 A5PO.v:261-317 tune_reads_simO, over A26D.u8D directly)               *)
(* ===================================================================== *)
(** D after [n] u8 reads *)
Fixpoint u5_ds (d : DS) (n : nat) : DS := match n with O => d | S n' => snd (A26D.u8D (u5_ds d n')) end.
Lemma u5_ds_S : forall d n, u5_ds d (S n) = snd (A26D.u8D (u5_ds d n)). Proof. reflexivity. Qed.
Lemma u5_ds_0 : forall d, u5_ds d 0 = d. Proof. reflexivity. Qed.
#[local] Arguments u5_ds : simpl never.

(** n reads: the DU                 (built r2 twin of 11-15 PA_model.v) u8_sim, u8D_prstep, prstep_mf / prstep_dinv, dkeep *)
Lemma u5_sim : forall hp PAY CFG (d : DS) c n, vm_rel hp PAY CFG d c -> vm_wf d ->
  vm_rel hp PAY CFG (u5_ds d n) (u5_vs c n) /\ vm_wf (u5_ds d n) /\ PA_model.dkeep d (u5_ds d n) /\ mf 0 d (u5_ds d n)
  /\ (dinv d -> dinv (u5_ds d n))
  /\ fst (A26D.u8D (u5_ds d n)) = u8_val (u5_vs c n) (to_bytes (d_prog d)).
Proof.
  intros hp PAY CFG d c n R W. pose proof (vw_cur _ W) as CUR. induction n as [|n IH].
  - rewrite u5_ds_0. cbn [u5_vs]. split; [exact R|]. split; [exact W|]. split; [apply PA_model.dkeep_refl|].
    split; [apply mf_refl; lia|]. split; [intros D; exact D|].
    exact (proj1 (PA_model.u8_sim hp PAY CFG d c R W)).
  - destruct IH as (Rn & Wn & Kn & Mn & Dn & _).
    pose proof (PA_model.u8_sim hp PAY CFG (u5_ds d n) (u5_vs c n) Rn Wn) as (_ & R1 & W1 & K1).
    pose proof (PA_model.u8D_prstep (u5_ds d n)) as PS. pose proof (vw_cur _ Wn) as CURn.
    rewrite u5_ds_S. change (u5_vs c (S n)) with (set_pc (u5_vs c n) (u8_pc (u5_vs c n))).
    assert (PR : d_prog (snd (A26D.u8D (u5_ds d n))) = d_prog d).
    { destruct K1 as (P1 & _). destruct Kn as (P2 & _). congruence. }
    split; [exact R1|]. split; [exact W1|]. split; [eapply PA_model.dkeep_trans; [exact Kn| exact K1]|].
    split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact Mn| apply PA_model.prstep_mf; [exact PS| lia]| lia| lia]|].
    split; [intros D; eapply PA_model.prstep_dinv; [exact PS| lia| exact (Dn D)]|].
    pose proof (PA_model.u8_sim hp PAY CFG _ _ R1 W1) as (V1 & _). rewrite PR in V1. exact V1.
Qed.

(** the arm's four model reads in u8 terms (A26D.boundedD 258 = two u8, mod 259; choiceD 128 = one u8, mod 128) *)
Lemma u5_bounded : forall (d : DS), A26D.boundedD 258 d =
  ((Z.to_N (fst (A26D.u8D d) + 256 * fst (A26D.u8D (snd (A26D.u8D d)))) mod 259)%N, snd (A26D.u8D (snd (A26D.u8D d)))).
Proof.
  intros d. unfold A26D.boundedD, A26D.u16D. destruct (A26D.u8D d) as [a d1]. cbn [fst snd].
  destruct (A26D.u8D d1) as [b d2]. cbn [fst snd]. reflexivity.
Qed.
Lemma u5_choice : forall (d : DS), A26D.choiceD 128 d = ((Z.to_N (fst (A26D.u8D d)) mod 128)%N, snd (A26D.u8D d)).
Proof. intros d. unfold A26D.choiceD. destruct (A26D.u8D d) as [a d1]. reflexivity. Qed.

Lemma u5_val_range : forall c P, 0 <= u8_val c P < 256.
Proof. intros. apply u8_val_range. Qed.

(** the D-state after the seven reads and the four values, in the walk's terms *)

(** the reads at the k-th D-state, with the state after them NAMED (no term duplication:    's 2 s limit) *)
Lemma u5_bounded_ds : forall (d : DS) k, A26D.boundedD 258 (u5_ds d k) =
  ((Z.to_N (fst (A26D.u8D (u5_ds d k)) + 256 * fst (A26D.u8D (u5_ds d (S k)))) mod 259)%N, u5_ds d (S (S k))).
Proof. intros d k. rewrite u5_bounded, !u5_ds_S. reflexivity. Qed.
Lemma u5_choice_ds : forall (d : DS) k, A26D.choiceD 128 (u5_ds d k) = ((Z.to_N (fst (A26D.u8D (u5_ds d k))) mod 128)%N, u5_ds d (S k)).
Proof. intros d k. rewrite u5_choice, u5_ds_S. reflexivity. Qed.

Lemma u5_reads_sim : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  snd (A26D.choiceD 128 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (u5_ds d 0)))))))) = u5_ds d 7
  /\ Z.of_N (fst (A26D.boundedD 258 (u5_ds d 0))) = u5_good (u5_b c P 0) (u5_b c P 1)
  /\ Z.of_N (fst (A26D.boundedD 258 (snd (A26D.boundedD 258 (u5_ds d 0))))) = u5_good (u5_b c P 2) (u5_b c P 3)
  /\ Z.of_N (fst (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (u5_ds d 0))))))) = u5_good (u5_b c P 4) (u5_b c P 5)
  /\ 1 + Z.of_N (fst (A26D.choiceD 128 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (u5_ds d 0)))))))))
       = u5_chain (u5_b c P 6).
Proof.
  intros hp PAY CFG d c R W P.
  assert (S : forall n, fst (A26D.u8D (u5_ds d n)) = u8_val (u5_vs c n) P)
    by (intros n; destruct (u5_sim hp PAY CFG d c n R W) as (_ & _ & _ & _ & _ & X); exact X).
  (* rewrites only (no change / fold): the kernel must not convert nested u8D terms *)
  rewrite u5_bounded_ds. cbn [fst snd]. rewrite u5_bounded_ds. cbn [fst snd]. rewrite u5_bounded_ds. cbn [fst snd].
  rewrite u5_choice_ds. cbn [fst snd].
  rewrite !S.
  pose proof (u5_val_range (u5_vs c 0) P). pose proof (u5_val_range (u5_vs c 1) P). pose proof (u5_val_range (u5_vs c 2) P).
  pose proof (u5_val_range (u5_vs c 3) P). pose proof (u5_val_range (u5_vs c 4) P). pose proof (u5_val_range (u5_vs c 5) P).
  pose proof (u5_val_range (u5_vs c 6) P).
  unfold u5_good, u5_chain.
  split; [reflexivity|].
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
Qed.

(** V's arena / handles / prog after the reads *)
Lemma u5_vs_keep : forall c n, mv_arena (u5_vs c n) = mv_arena c /\ mv_h (u5_vs c n) = mv_h c /\ mv_frame_end (u5_vs c n) = mv_frame_end c.
Proof. intros c n. induction n as [|n IH]; [repeat split| cbn [u5_vs]; exact IH]. Qed.
Lemma u5_pws : forall c n, pws (u5_vs c n) = pws c.
Proof. intros c n. unfold pws. rewrite (proj1 (proj2 (u5_vs_keep c n))). reflexivity. Qed.

(* ===================================================================== *)
(** ** frame bookkeeping over the DU bands (presP / pscratch), local                                                 *)
(* ===================================================================== *)
Section Frame.
  Context {rc : runConstT}.

  (** a cell list at / above SPF and outside V rides a [presP .. (winVP F)] (cf. 11-15 P_fr_mut.v l.542) *)
  Lemma rw_cells_presP_V : forall F m m' A cs,
    rw_cells psegs m A cs -> presP F (winVP F) m m' -> ac_sp F <= A ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ winVP F a) -> rw_cells psegs m' A cs.
  Proof.
    intros F m m' A cs [[Hwf HB] HW0] PR LoA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  Lemma pscratch_presP_V : forall F m m', pscratch F m -> presP F (winVP F) m m' -> ac_sp F + 1312 <= 2^64 -> pscratch F m'.
  Proof.
    intros F m m' ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (hl & S4) & (loc & S5)) PR SB. unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_V; [eassumption| exact PR| lia| intros a Ha; unfold winVP, P_V_OFF; cbn in Ha; lia]).
  Qed.

  Lemma pconsts_presP_V : forall F m m', PCONSTS_any F m -> presP F (winVP F) m m' -> PCONSTS_any F m'.
  Proof.
    intros F m m' (af & rp & C1 & C2 & C3) PR. exists af, rp. unfold PCONSTS in *.
    split; [| split];
      (eapply rw_cells_presP_V; [eassumption| exact PR| unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia|
         intros a Ha; unfold winVP, P_V_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *; cbn in Ha; lia]).
  Qed.

  (** a munch inside V is a [presP .. (winVP F)] (cf. DU Tr2/Sp/P_fr_core.presP_of_munch_in) *)
  Lemma presP_V_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> AddrU.img_hi <= ac_sp F -> ATOP <= ac_sp F ->
    munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF + 648) W ->
    presP F (winVP F) m m'.
  Proof.
    intros F st L m m' W HP SPI SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVP F x -> outside W x).
    { intros x Hx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. unfold winVP. lia. }
    apply OUT. unfold pclient, winVP, PRELRO_LO, GLOBALS_TOP, P_V_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

End Frame.

(** the empty frame cell list (11-15 D17b/DP/Sp/P_infO_lib.v, as lib's D17b/DP/Tr2/Pf/P_A00_proof.v:154;    ) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** the def_tune line (11-15 A5PO.v:237-252) *)
Definition tune_lineU (g l n c rcx : Z) : list Z :=
  s"def_tune g=" ++ sdecZ g ++ s" l=" ++ sdecZ l ++ s" n=" ++ sdecZ n ++ s" c=" ++ sdecZ c ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma tune_lineU_len : forall g l n c rcx, 1 <= zlength (tune_lineU g l n c rcx) <= 239.
Proof.
  intros g l n c rcx. unfold tune_lineU, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length g) as L1. pose proof (PA_model.sdecZ_length l) as L2. pose proof (PA_model.sdecZ_length n) as L3.
  pose proof (PA_model.sdecZ_length c) as L4. pose proof (PA_model.sdecZ_length rcx) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ g). generalize dependent (sdecZ l). generalize dependent (sdecZ n). generalize dependent (sdecZ c).
  generalize dependent (sdecZ rcx). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma tune_lineU_bytes : forall g l n c rcx, Forall (fun ch => 0 <= ch < 256) (tune_lineU g l n c rcx).
Proof.
  intros g l n c rcx. unfold tune_lineU, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(* ===================================================================== *)
(** ** THE ARM                                                           *)
(* ===================================================================== *)
Section Arm5U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Hypothesis Z5 : zstepD 5%N = ZArmsGen.op_def_tune raw_malloc raw_free ps_so set_so_ps.
  Hypothesis TW : towrite_stmt.
  Hypothesis LR_FRAME : note_siteG_r2.LR_FRAME_law librep.
  Hypothesis LR_VM : note_siteG_r2.LR_VM_law librep.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateTune_siteO_r2 : deflateTune_siteO_r2.deflateTune_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2.note_siteG_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.
  Hypothesis BK5 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 5%N.
  Hypothesis BKK5 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 5%N.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  Theorem tune_U : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5%N.
  Proof.
    unfold arm_stmtPx.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM XK.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    assert (SPI : AddrU.img_hi <= ac_sp F) by lia.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 5%N d) with (zstepD 5%N d).
    rewrite Z5. unfold ZArmsGen.op_def_tune.
    unfold arm_regsP. rewrite <- P_U5_ENTRY_arm. unfold wz in *.
    (* ==== +0x1120: want_def(V, NULL) ==== *)
    apply PA_fr_lib.implM_prefix'. eapply (u5_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WIs. unfold want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt, P_V_OFF in WIs.
      eapply (WIs F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold want_def_site_stmtO_r2.ZD_TICKS_P_r2; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P_U5_RET_WD) by (unfold P_U5_RET_WD; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PRV2 : presP F (winVP F) m m2).
    { eapply P_fr_lib.presP_mono; [| exact PR2]. intros a [X|[X _]]; [exact X| exfalso; apply X; reflexivity]. }
    (* ==== the four model reads ==== *)
    eapply (PA_lib.implMD_run_bind(DslPrimD.dsl_bounded DslZlib.Lz TUNE_LEN_MAX) (A26D.boundedD TUNE_LEN_MAX)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind(DslPrimD.dsl_bounded DslZlib.Lz TUNE_LEN_MAX) (A26D.boundedD TUNE_LEN_MAX)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind(DslPrimD.dsl_bounded DslZlib.Lz TUNE_LEN_MAX) (A26D.boundedD TUNE_LEN_MAX)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (PA_lib.implMD_run_bind(DslPrimD.dsl_choice TUNE_CHAIN_MAX) (A26D.choiceD TUNE_CHAIN_MAX)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta zeta.
    change TUNE_LEN_MAX with 258%N. change TUNE_CHAIN_MAX with 128%N.
    set (P := to_bytes (d_prog d2)) in *.
    pose proof (u5_reads_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as RS. cbv zeta in RS. fold P in RS.
    destruct RS as (EDR & EG & EL & EN & EC).
    assert (E00 : A26D.boundedD 258 d2 = A26D.boundedD 258 (u5_ds d2 0)) by (rewrite u5_ds_0; reflexivity).
    rewrite E00. rewrite EG, EL, EN, EC. rewrite EDR.
    clear EG EL EN EC.
    pose proof (u5_sim hp (ac_pay F) (ac_cfg F) d2 c2 7 REL2 WF2) as (REL4 & WF4 & KEEP4 & MF24 & DI4f & _).
    set (d4 := u5_ds d2 7) in *. set (c4 := u5_vs c2 7) in *.
    pose proof (DI4f DI2) as DI4.
    pose proof KEEP4 as (K4p & K4c & K4fe & K4h & K4t & K4ar & K4bl & K4sc & K4al & K4ob & K4ow & K4dg & K4te).
    assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF24); pose proof (mf_fe _ _ _ MF24); lia).
    assert (MF04 : mf 6 d d4) by (replace 6 with (6 + 0) by reflexivity; eapply mf_trans; [exact MF2| exact MF24| lia| lia]).
    pose proof (u5_vs_keep c2 7) as (EAR4 & EHV4 & EFE4). fold c4 in EAR4, EHV4, EFE4.
    assert (PWS4 : pws c4 = pws c2) by (apply u5_pws).
    pose proof (PA_lib.u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    fold P in PRE2.
    pose proof REL2 as (E1 & E2 & E3 & E4' & E5 & Erest).
    assert (PB2 : u8ro psegs m2 (mv_prog c2) P) by (rewrite E1; unfold u8ro; subst P; exact PAY2).
    set (b0 := u5_b c2 P 0) in *. set (b1 := u5_b c2 P 1) in *. set (b2 := u5_b c2 P 2) in *. set (b3 := u5_b c2 P 3) in *.
    set (b4 := u5_b c2 P 4) in *. set (b5 := u5_b c2 P 5) in *. set (b6 := u5_b c2 P 6) in *.
    pose proof (u5_val_range (u5_vs c2 0) P) as RB0. pose proof (u5_val_range (u5_vs c2 1) P) as RB1.
    pose proof (u5_val_range (u5_vs c2 2) P) as RB2. pose proof (u5_val_range (u5_vs c2 3) P) as RB3.
    pose proof (u5_val_range (u5_vs c2 4) P) as RB4. pose proof (u5_val_range (u5_vs c2 5) P) as RB5.
    pose proof (u5_val_range (u5_vs c2 6) P) as RB6. fold b0 b1 b2 b3 b4 b5 b6 in RB0, RB1, RB2, RB3, RB4, RB5, RB6.
    (* ==== +0x112c: the seven dsl_u8 reads ==== *)
    apply PA_fr_lib.implM_prefix'.
    unfold P_V_OFF in V2, PRE2.
    eapply (u5_reads _ (ac_sp F) pv c2 P m2 FR2 fc2); [lia| lia| exact V2| exact PB2| exact MEMI2| exact PRE2|].
    intros m4 y11 y12 y13 V4 PB4 MI4 MU4 WM4.
    fold c4 in V4.
    (* the relation at m4 (V's cursor word written) *)
    assert (PRV24 : presP F (winVP F) m2 m4).
    { eapply (presP_V_of_munch F st2 (LA2 ++ LBL2) m2 m4 _); [exact HP2| exact SPI| lia| exact MU4| exact WM4|].
      repeat constructor; unfold P_V_OFF; cbn; lia. }
    assert (STF4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU4| exact WM4| cbn; lia]).
    assert (BAND4 : PCONSTS_any F m4) by (eapply pconsts_presP_V; [exact BAND2| exact PRV24]).
    assert (MC4 : MINVC F d4 st2 m4 c4).
    { eapply (PA_fr_lib.minvc_reframe librep hp LR_FRAME LR_VM F d2 d4 st2 m2 m4 _ c2 c4 LA2 LBL2 errv2);
        try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                  | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND4| exact MU4| exact WM4| exact MI4| exact STF4| exact V4| exact REL4| exact WF4
                  | exact EAR4| exact EHV4| exact K4ar| exact K4h| exact K4t| exact K4bl| exact K4p| exact K4c| exact K4sc| exact K4al].
      all: try (eapply PA_fr_lib.arena_chain_blocks_of; exact CH2).
      all: try (unfold PA_fr_lib.wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    (* ==== +0x1180: the NULL test ==== *)
    eapply (u5_test _ pv m4 FR2 fc2); [exact PVR| |].
    + (* ===== want_def gave NULL: SKIP (+0x1d44, then +0x18ac and the accounting tail) ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (PRV04 : presP F (winVP F) m m4) by (eapply PA_fr_lib.presP_trans; [exact PRV2| exact PRV24]).
      pose proof (pscratch_presP_V F m m4 PSCR PRV04 ltac:(lia)) as PSCR4.
      assert (PRA4 : presP F (winArmP F) m m4).
      { eapply P_fr_lib.presP_mono; [| exact PRV04]. intros a X. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 5%N d d4 m m4 st2 c4 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC4 PSCR4 PRA4 DI4 AF4)
        as (WFC4 & V4'' & MEMI4' & SP0 & SPB & PRM4 & TK).
      pose proof BAND4 as (af4 & rp4 & PC4').
      eapply u5_skip.
      eapply (u5_t18ac _ (ac_sp F) (ac_k F) af4 rp4 m4 FR2 fc2); [lia| lia| exact MEMI4'| exact PC4'|].
      eapply (u5_tail _ (ac_sp F) c4 (ac_k F) af4 rp4 5 DSL_SKIP m4 FR2 fc2); [lia| lia| lia| unfold DSL_SKIP; lia| exact MEMI4'| exact WFC4| exact V4''| exact PC4'|].
      intros m5 y10 y11' y12' V5 MU5 WM5 MI5.
      eapply TK; [exact FRM2| exact V5| exact MU5| exact WM5| exact MI5].
    + (* ===== the stream at pv: deflateTune, the note ===== *)
      intros PNZ.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      lazymatch goal with |- context [DeflateApi2.deflateTune_m ?a ?b ?cc ?dd ?ee] =>
        destruct (DeflateApi2.deflateTune_m a b cc dd ee) as [ds' rcv] eqn:ET end.
      cbv beta iota.
      apply PA_fr_lib.implMD_modify_bind.
      set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hnv |}) in *.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) e')) in *.
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}).
      { rewrite K4h. exact NTH. }
      assert (PWSL4 : nthN slot (pws c4) 0 = pv) by (rewrite PWS4; exact PWSL).
      pose proof BAND4 as (af4 & rp4 & BC4 & BA4 & BB4).
      (* ==== +0x1184: the arithmetic ; jal deflateTune(s, good, lazy, nice, chain) ==== *)
      apply PA_fr_lib.implM_prefix'.
      eapply (u5_args _ (ac_sp F) pv b0 b1 b2 b3 b4 b5 b6 m4 FR2 fc2); [lia| lia| exact MI4| exact BC4| lia| lia| lia| lia| lia| lia| lia|].
      intros z5 z6 z15 z16 z17.
      rewrite <- PWSL4.
      pose proof (Z.mod_pos_bound (b0 + 256 * b1) 259 ltac:(lia)) as GB. pose proof (Z.mod_pos_bound (b2 + 256 * b3) 259 ltac:(lia)) as LB.
      pose proof (Z.mod_pos_bound (b4 + 256 * b5) 259 ltac:(lia)) as NB. pose proof (Z.mod_pos_bound b6 128 ltac:(lia)) as CB'.
      assert (GM : -2^31 <= u5_good b0 b1 < 2^31) by (unfold u5_good; lia).
      assert (LM : -2^31 <= u5_good b2 b3 < 2^31) by (unfold u5_good; lia).
      assert (NM : -2^31 <= u5_good b4 b5 < 2^31) by (unfold u5_good; lia).
      assert (CM : -2^31 <= u5_chain b6 < 2^31) by (unfold u5_chain; lia).
      eapply evt_cut.
      { eapply (deflateTune_siteO_r2 F d4 st2 m4 c4 slot z ds hnv (u5_good b0 b1) (u5_good b2 b3) (u5_good b4 b5) (u5_chain b6)).
        - exact AOK.
        - exact MC4.
        - exact DI4.
        - exact SLT.
        - exact NTH4.
        - exact GM.
        - exact LM.
        - exact NM.
        - exact CM.
        - unfold u5_good, u5_chain. repeat split; lia.
        - unfold P_U5_RET_TUNE. rewrite Z_to_bv_unsigned. cbn. reflexivity.
        - exact FRM2. }
      intros ms5 PO5. unfold deflateTune_siteO_r2.dtune_postO in PO5. rewrite ET in PO5.
      clear GB LB NB CB'.
      destruct PO5 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc5 & m5 & -> & FRM5 & RCR & MC5 & DI5 & PR45).
      (* the D-state after the re-file *)
      change (LibRepDef_r2.def_slot_set d4 slot z ds' hnv) with d5 in MC5, DI5.
      assert (MF05 : mf 6 d d5).
      { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF04| unfold d5; apply PA_model.sd_h_mf; exact PC4| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      (* ==== +0x1224: s0 := rc ; dsl_note(V, fmt, good, lazy, nice, chain, rc) ==== *)
      rewrite (ret_pc_even P_U5_RET_TUNE) by (unfold P_U5_RET_TUNE; cbn; lia).
      eapply (u5_note _ (ac_sp F) _ _ _ _ _ m5 FR2 fc5); [lia| lia|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st2 m5 c4 ZF_def_tune_g _
                  [PA_i (u5_good b0 b1); PA_i (u5_good b2 b3); PA_i (u5_good b4 b5); PA_i (u5_chain b6); PA_i rcv] P_U5_FMT [] []).
        - (* N1  pactx_ok F *) exact AOK.
        - (* N2  MINVC F d st m c *) exact MC5.
        - (* N3  FRAME: none *) apply rw_cells_nil17; lia.
        - (* N4  FRAME-SIZE *) cbn; lia.
        - (* N5  SP-ALIGN *) exact A16.
        - (* N6  SP-LOW *) unfold P_vnote.P_VNOTE_DEPTH; lia.
        - (* N7  STW-BYTES: no stack word *) cbn [u64s map app]; apply bytes_at_nil; lia.
        - (* N8  FMT *) vm_compute; reflexivity.
        - (* N9  ARGS *) cbn [Pf_iface.args_static Pf_iface.arg_static app].
          split; [li17u GM|]. split; [li17u LM|]. split; [li17u NM|]. split; [li17u CM|]. split; [li17u RCR| exact I].
        - (* N10 RENDERS *) unfold nl; apply U_zlinesD.zline_def_tune; [exact GM| exact LM| exact NM| exact CM| exact RCR].
        - (* N11 FP-CALLS *) vm_compute; reflexivity.
        - (* N12 LINE-LEN *) apply tune_lineU_len.
        - (* N13 LINE-BYTES *) apply tune_lineU_bytes.
        - (* N14 STW-TOP *) unfold zlength; cbn [length Z.of_nat]; lia.
        - (* N15 OUT-ROOM *) clear - OB5; lia.
        - (* N16 frm0 fc *) exact FRM5. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6, MC6.
      (* d6 stays the site's own name (Ed6 used by rewriting only), V's record after the note is taken from MC6 as it
         stands: no set / subst on MC6, so the kernel never re-converts it (    kernel time) *)
      lazymatch type of Ed6 with _ = PA_model.vnote_d true ?ln _ =>
        assert (LL1 : 1 <= zlength ln <= 239) by (apply tune_lineU_len) end.
      assert (DI6 : dinv d6)
        by (rewrite Ed6; apply PA_model.vnote_d_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5]).
      assert (MF06 : mf 7 d d6).
      { rewrite Ed6. replace 7 with (6 + 1) by reflexivity.
        eapply mf_trans; [exact MF05| apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
      clear Ed6.
      rewrite (ret_pc_even P_U5_RET_NOTE) by (unfold P_U5_RET_NOTE; cbn; lia).
      (* the window: winVP from m to m6 *)
      assert (PRV06 : presP F (winVP F) m m6).
      { eapply PA_fr_lib.presP_trans; [exact PRV2|]. eapply PA_fr_lib.presP_trans; [exact PRV24|].
        eapply PA_fr_lib.presP_trans; [exact PR45| exact PR56]. }
      pose proof (pscratch_presP_V F m m6 PSCR PRV06 ltac:(lia)) as PSCR6.
      assert (PRA6 : presP F (winArmP F) m m6).
      { eapply P_fr_lib.presP_mono; [| exact PRV06]. intros a X. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      assert (BAND6 : PCONSTS_any F m6) by (eapply pconsts_presP_V; [exact BAND| exact PRV06]).
      (* ==== ret (rc_okZ rc), the accounting; +0x124c snez s10,s0 ; j +0x18ac ; the shared tail ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 5%N d d6 m m6 st6 _ (rc_okZ rcv) AOK NOK NLE NSK RCB MC6 PSCR6 PRA6 DI6 AF6)
        as (WFC6 & V6' & MEMI6' & SP0 & SPB & PRM6 & TK).
      eapply (u5_post _ rcv m6 FR6 fc6); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      destruct BAND6 as (af6 & rp6 & PC6').
      eapply (u5_t18ac _ (ac_sp F) (ac_k F) af6 rp6 m6 FR6 fc6); [lia| lia| exact MEMI6'| exact PC6'|].
      eapply (u5_tail _ (ac_sp F) _ (ac_k F) af6 rp6 5 (rc_okZ rcv) m6 FR6 fc6); [lia| lia| lia| exact RCB| exact MEMI6'| exact WFC6| exact V6'| exact PC6'|].
      intros m7 y10 y11' y12' V7 MU7 WM7 MI7.
      eapply TK; [exact FRM6| exact V7| exact MU7| exact WM7| exact MI7].
  Qed.

  (** THE SEGMENT: U_A05_stmt (the budget lift,      sites/du/ArmBud_r2.arm_stmtPxB_of0) *)
  Theorem U_A05_proof : U_A05_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A05_stmt. exact (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 5%N tune_U BK5 BKK5).
  Qed.
End Arm5U.
