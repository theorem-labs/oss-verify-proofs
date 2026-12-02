(*                      (                                     ;                     statement, Section list and layout
   approved): ROUTE KIT D17b/DUAU/Tr2/Sp/A2_callthmAU.v, THE PROOF of the AU site Sites.a2A_call_stmtA_r2 (         ,
   3fd7b097) at the RA-1 instance:
     a2A_call_proofA : Sites.a2A_call_stmtA_r2.a2A_call_stmtA_r2_stmt RESV LIB LibRepA.hpA AI glob_shzA,
   LIB = LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA. Proved at the RA-1 instance only; the
   statement's free-librep form is not claimed. Composed of Pf/AU_A02_walk.au2_s1d (dsl_flag's return target_run+0x11e0
   to the two calls), Sp/A2_callAU.a2A_callwalkA (the call, to the join +0x2ac8) and Sp/A2_tailAU.a2_tailAU (the tail),
   under the accounting (accountD = modify account_funA). The carry across the call: the slots and the scratch runs with
   their shadow by the call's stack keep, the locals band by its fake-frame keep. Section hypotheses: HCI, VERSU (the
   version string at ZcStmtA.ZC_VER_U = AddrAU.d_uncompr____str), LAWS, ACI_GOTSTD, ACI_STDC, GS_INFIMG, ZCL (         's
   A_A02_call ones), HEAPFK, LRF, LRV (at LIB), ACCT, NOTE, REPORT, KEEP (the AU sites). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_ksiteS AFpZoneA RelroLawsA ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 a2A_call_stmtA_r2 note_siteA_r2 report_siteGP_r2
  acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_walk AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A2_modelA ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A2_callAU A2_tailAUe A2_tailAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
#[local] Abbreviation C1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1.
#[local] Abbreviation cells_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size.
Local Notation wz z := (Z_to_bv 64 z).
Module WK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.
Module PR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.
Module LW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module RS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.
Module CS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.
Module A2C := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A2_callAU.
Module T1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A2_tailAUe.
Module T2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A2_tailAU.

(* ===================================================================== *)
(** the D-state frame twins, and the keep of single addresses (A2C.rk2) carried to cells, bytes, writability *)
(* ===================================================================== *)
Lemma mf_of_mfA : forall K (d d' : DS), A_ksiteS.mfA K d d' -> ArmKit25A.mf K d d'.
Proof. intros K d d' []. constructor; assumption. Qed.
Lemma mfA_of_mf : forall K (d d' : DS), ArmKit25A.mf K d d' -> A_ksiteS.mfA K d d'.
Proof. intros K d d' []. constructor; assumption. Qed.

Lemma bytes_at_rk2 : forall (m m' : mem) A bs, (forall a, A <= a < A + Z.of_nat (length bs) -> A2C.rk2 m m' a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
Proof.
  intros m m' A bs K (Ha & Hl & Hb). split; [lia|]. split; [lia|]. intros i Hi.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in *.
  destruct (K (A + Z.of_nat i) ltac:(lia)) as [E _]. rewrite E. apply Hb. exact Hi.
Qed.

Lemma wr_at_rk2 : forall (m m' : mem) A n, (forall a, A <= a < A + n -> A2C.rk2 m m' a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m' A n.
Proof.
  intros m m' A n K (Ha & Hn & Hw). split; [lia|]. split; [lia|]. intros i Hi.
  destruct (K (A + i) ltac:(lia)) as [_ W1]. apply W1, Hw, Hi.
Qed.

(** a shadow byte of an 8-aligned run is the shadow of an address of the run *)
Lemma sh_coverA : forall P n a, 0 <= P -> P mod 8 = 0 -> 0 < n ->
  shadow_of P <= a < shadow_of P + Z.of_nat (nshz P n) -> exists x, P <= x < P + n /\ a = shadow_of x.
Proof.
  intros P n a P0 P8 N0 Ha.
  rewrite A_minvA.nshz_val in Ha by lia. rewrite !A_minvA.shadow_of_div in *.
  exists (P + 8 * (a - (P / 8 + SHB))).
  assert (E : P = 8 * (P / 8)) by (pose proof (Z.div_mod P 8 ltac:(lia)); lia).
  pose proof (A_minvA.div8_bounds (P + n - 1)).
  split; [lia|]. rewrite A_minvA.shadow_of_div.
  rewrite E at 1. rewrite <- Z.mul_add_distr_l, Z.mul_comm, Z.div_mul by lia. lia.
Qed.

Section CarryK.
  Context {rc : runConstT}.

  #[local] Ltac slot_lia :=
    repeat match goal with
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1 in H
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2 in H
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3 in H
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in H
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1 in H
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2 in H
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in H
           | H : context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4] |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in H
           end;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia.
  #[local] Ltac al8 :=
    match goal with S8 : ac_s1 _ mod 8 = 0 |- _ =>
      clear - S8; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4;
      Z.div_mod_to_equations; lia end.

  (** the slots and the scratch runs ride through a step that keeps [s1, s1 + 536) and its shadow *)
  Lemma pslotsA_rk2 : forall F (m m' : mem), pslotsA F m ->
    (forall x, ac_s1 F <= x < ac_s1 F + 536 -> A2C.rk2 m m' x) -> pslotsA F m'.
  Proof.
    intros F m m' (s & SC & R1 & R2 & R3 & R4) K.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|]. unfold slots_cellsA in *.
    split; [apply (A2C.cells_rk2 m m' _ _ R1); intros x Hx; apply K; rewrite Z1 in Hx; simpl (Z.of_nat _) in Hx; slot_lia|].
    split; [apply (A2C.cells_rk2 m m' _ _ R2); intros x Hx; apply K; rewrite Z2 in Hx; simpl (Z.of_nat _) in Hx; slot_lia|].
    split; [apply (A2C.cells_rk2 m m' _ _ R3); intros x Hx; apply K; rewrite Z3 in Hx; simpl (Z.of_nat _) in Hx; slot_lia|].
    apply (A2C.cells_rk2 m m' _ _ R4); intros x Hx; apply K; rewrite Z4 in Hx; simpl (Z.of_nat _) in Hx; slot_lia.
  Qed.

  Lemma scrkA_rk2 : forall F (m m' : mem), 0 <= ac_s1 F -> ac_s1 F mod 8 = 0 -> PR.scrkA F m ->
    (forall x, ac_s1 F <= x < ac_s1 F + 536 -> A2C.rk2 m m' x /\ A2C.rk2 m m' (shadow_of x)) -> PR.scrkA F m'.
  Proof.
    intros F m m' S0 S8 ((j1 & R1) & (j2 & R2) & (j3 & R3) & (j4 & R4) & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) K.
    unfold PR.scrkA. unfold shz0, shw, u8ro in *.
    assert (KS : forall P n, ac_s1 F <= P -> P + n <= ac_s1 F + 536 -> P mod 8 = 0 -> 0 < n ->
                 forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P n) -> A2C.rk2 m m' a).
    { intros P n HP1 HP2 HP8 HN a Ha. destruct (sh_coverA P n a ltac:(lia) HP8 HN Ha) as (x & Hx & ->).
      exact (proj2 (K x ltac:(lia))). }
    split; [exists j1; apply (A2C.cells_rk2 m m' _ _ R1); intros x Hx; apply K; cbn in Hx; slot_lia|].
    split; [exists j2; apply (A2C.cells_rk2 m m' _ _ R2); intros x Hx; apply K; cbn in Hx; slot_lia|].
    split; [exists j3; apply (A2C.cells_rk2 m m' _ _ R3); intros x Hx; apply K; cbn in Hx; slot_lia|].
    split; [exists j4; apply (A2C.cells_rk2 m m' _ _ R4); intros x Hx; apply K; cbn in Hx; slot_lia|].
    split; [eapply bytes_at_rk2; [| exact Z1]; intros a Ha; rewrite repeat_length in Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8]|].
    split; [eapply wr_at_rk2; [| exact W1]; intros a Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8]|].
    split; [eapply bytes_at_rk2; [| exact Z2]; intros a Ha; rewrite repeat_length in Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8]|].
    split; [eapply wr_at_rk2; [| exact W2]; intros a Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8]|].
    split; [eapply bytes_at_rk2; [| exact Z3]; intros a Ha; rewrite repeat_length in Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8]|].
    split; [eapply wr_at_rk2; [| exact W3]; intros a Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8]|].
    split; [eapply bytes_at_rk2; [| exact Z4]; intros a Ha; rewrite repeat_length in Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8]|].
    eapply wr_at_rk2; [| exact W4]; intros a Ha; eapply KS; [| | | | exact Ha]; first [slot_lia | al8].
  Qed.
End CarryK.

Section A2CallThm.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
  (** the zc call (         's ASan A_A02_call Section hypotheses, at the AU vocabulary) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis VERSU : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m ZcStmtA.ZC_VER_U [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256.
  Hypothesis LAWS : LW.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis GS_INFIMG : forall m, glob_shzA m -> INF_IMG m.
  Hypothesis ZCL : ZcStmtA.zc_libDA AI RESV INF_IMG.
  (** the tail (         's ASan A_A02_tail Section hypotheses, at the AU vocabulary and the AU sites) *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  Hypothesis LRF : AP.lr_frame_lawA LIB.
  Hypothesis LRV : AP.lr_vm_lawA LIB.
  Hypothesis ACCT : AP.acct_post_clamp_r2A_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : NS.note_siteA_r2_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : RS.report_siteGP_r2_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.

  Theorem a2A_call_proofA : CS.a2A_call_stmtA_r2_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Proof.
    unfold CS.a2A_call_stmtA_r2_stmt.
    intros F RNG0 RNG m00 m d00 d s c LA LBL errv two dl K inb LA0 p1 p2 p3 p4 A1 A2 A3 A4 s0 FR fc
           x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31
           AOK ES1 ETOP FP0 FPK MO ELA PSL PSC PR0 INB INR INL DLR DI ROOM MF KR PROG NOK NLE NSK NB ARS SM2 TRR FRM.
    unfold bindD.
    (* ==== the accounting after the call's model: accountD = modify account_funA ==== *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
                    /\ arm_postA LIB LibRepA.hpA AI glob_shzA F 2%N d00 m00 (wz (ac_gp F)) (wz RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA 2 (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. exact H. }
    unfold CS.s2A_callM.
    (* ==== the facts ==== *)
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF23 & ATR).
    destruct VLOC as (cf & INF & VSZ).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof MO as (V & REL & WF & CH & SCRk & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    assert (TOPS : ac_s1 F + 536 <= 2^47) by lia.
    assert (MC : MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG d s m c)
      by (apply (proj2 (A_minvA.MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG d s m c)); exists LA, LBL, errv; exact MO).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB LibRepA.hpA glob_shzA F RNG0 RNG RNG
                  d s m c AOKs MC FPK FP0) as FP.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFR) as (FR0 & FR1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFRS) as (SB0 & SB1).
    destruct (A2C.a2_scr_outA m d LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 SCRk ELA) as (COUT & CIN & _).
    destruct OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (EI & EO & _).
    destruct (PR.arm2_slotsA F m PSL) as (S440 & S424 & S176 & S56 & S368).
    assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN1).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (In_LBa_l F LA LBL _ IN1L) as IN1B. unfold to_ablock in IN1B. cbn [fst snd] in IN1B.
    pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN1B)
      as (B10 & _ & B1T).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN2B)
      as (B20 & _ & B2T).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
      in B10, B1T, B20, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B10, B20.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (IMGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= SHB) by (unfold Z.le; vm_compute; discriminate).
    (* ---- the call point's scratch: the runs, the band, its shadow ---- *)
    pose proof PSC as (R1 & R2 & R3 & R4 & (j0 & j1 & j2 & BAND) & BSH & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    assert (SK : PR.scrkA F m).
    { split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
      split; [exact Z3|]. split; [exact W3|]. split; [exact Z4| exact W4]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in BAND.
    apply PR.rw_cells_consA in BAND as [BJ0 BAND]. apply PR.rw_cells_consA in BAND as [BDL BAND].
    apply PR.rw_cells_consA in BAND as [BJ1 BAND]. apply PR.rw_cells_consA in BAND as [BSL BJ2].
    assert (BDL' : rw_cells psegs m (ac_fr F + 64) [C8 (wz dl)]) by (eapply PR.rw_cells_eqaddrA; [exact BDL| cbn; lia]).
    assert (BJ1' : rw_cells psegs m (ac_fr F + 72) [CB 24 j1]) by (eapply PR.rw_cells_eqaddrA; [exact BJ1| cbn; lia]).
    assert (BSL' : rw_cells psegs m (ac_fr F + 96) [C8 (wz (zlength inb))]) by (eapply PR.rw_cells_eqaddrA; [exact BSL| cbn; lia]).
    assert (BJ2' : rw_cells psegs m (ac_fr F + 104) [CB 376 j2]) by (eapply PR.rw_cells_eqaddrA; [exact BJ2| cbn; lia]).
    clear BDL BJ1 BSL BJ2.
    destruct (T1.a2_band_bytesA m (shadow_of (ac_fr F)) BSH) as (SB8 & SB12).
    assert (SF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply A_minvA.shadow_of_div.
    assert (MAP16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (shadow_of (ac_fr F) + 4) 16).
    { apply (A2C.a2_map16A (ac_fr F) m); [| exact BSH]. rewrite SF. unfold SHB in *. clear - IMGS FR0. Z.div_mod_to_equations. lia. }
    (* ==== the band after the call: the five pieces kept or rewritten, the band's shadow kept ==== *)
    assert (KBAND : forall (m1 : mem) dl' u',
              (forall cl bA bn x, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
                 bA <= x < bA + bn -> ~ (ac_fr F + 64 <= x < ac_fr F + 72) -> ~ (ac_fr F + 96 <= x < ac_fr F + 104) ->
                 A2C.rk2 m m1 x) ->
              (forall cl bA bn a', In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cl) bA bn) (ac_fk F) ->
                 bA <= a' < bA + bn -> A2C.rk2 m m1 (shadow_of a')) ->
              (forall x, ac_s1 F <= x < 2^47 -> A2C.rk2 m m1 x /\ A2C.rk2 m m1 (shadow_of x)) ->
              rw_cells psegs m1 (ac_fr F + 64) [C8 (wz dl')] -> rw_cells psegs m1 (ac_fr F + 96) [C8 (wz u')] ->
              T1.tbA F m1 dl' u').
    { intros m1 dl' u' KF KFS KSS DL1 SL1.
      unfold A_V_OFF, A_V_SIZE in VSZ.
      split; [eapply pslotsA_rk2; [exact PSL| intros x Hx; exact (proj1 (KSS x ltac:(lia)))]|].
      split; [eapply scrkA_rk2; [lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| exact SK|
              intros x Hx; exact (KSS x ltac:(lia))]|].
      split.
      { exists j0, j1, j2. apply PR.band_joinA.
        - apply (A2C.cells_rk2 m m1 _ _ BJ0). intros x Hx. cbn in Hx.
          apply (KF cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) x INF); lia.
        - eapply PR.rw_cells_eqaddrA; [exact DL1| lia].
        - eapply PR.rw_cells_eqaddrA;
            [ apply (A2C.cells_rk2 m m1 _ _ BJ1'); intros x Hx; cbn in Hx;
              apply (KF cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) x INF); lia
            | lia ].
        - eapply PR.rw_cells_eqaddrA; [exact SL1| lia].
        - eapply PR.rw_cells_eqaddrA;
            [ apply (A2C.cells_rk2 m m1 _ _ BJ2'); intros x Hx; cbn in Hx;
              apply (KF cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) x INF); lia
            | lia ]. }
      apply (A2C.cells_rk2 m m1 _ _ BSH). intros x Hx.
      change (Z.of_nat (cells_size CS.a2_band_sh)) with 56 in Hx.
      assert (E4 : shadow_of (ac_fr F) + 4 = shadow_of (ac_fr F + 32))
        by (rewrite !A_minvA.shadow_of_div; clear - FR32; Z.div_mod_to_equations; lia).
      destruct (sh_coverA (ac_fr F + 32) 448 x ltac:(lia) ltac:(clear - FR32; Z.div_mod_to_equations; lia) ltac:(lia))
        as (a' & Ha' & ->).
      { rewrite <- E4. rewrite A_minvA.nshz_val by lia. rewrite !A_minvA.shadow_of_div in *.
        clear - Hx FR32. Z.div_mod_to_equations. lia. }
      exact (KFS cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) a' INF ltac:(lia)). }
    (* the model's frame from the arm's entry *)
    pose proof (A_ksiteS.mfa_pc _ _ _ MF) as MPC. pose proof (A_ksiteS.mfa_fe _ _ _ MF) as MFE.
    pose proof (A_ksiteS.mfa_prog _ _ _ MF) as MPG.
    (* ==== +0x11e0: s4 = two ; the two calls' arguments ==== *)
    rewrite <- ES1.
    replace (wz CS.A2_CALL_PC) with (wz WK.AU_UU_RET_FLAG) by (unfold CS.A2_CALL_PC, WK.AU_UU_RET_FLAG; reflexivity).
    apply A_zallocA.implMDA_prefix.
    eapply (WK.au2_s1d FR fc (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG m (Z.b2z two)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
              (A1 + 16) (A2 + 16)).
    { destruct two; [right| left]; reflexivity. }
    all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE; clear - IMG0 B10 B1T B20 B2T ALO ALS AAB AB47 ES1 AL AH; lia).
    all: try exact MI.
    all: try exact S440.
    all: try (rewrite EI; exact CIN).
    all: try exact S424.
    all: try (rewrite EO; exact COUT).
    all: try (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    all: try (rewrite EI; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]).
    all: try (rewrite EO; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]).
    - (* ======== two = 0: uncompress(sc_out, &dlen, sc_in, n), back at the join ======== *)
      intros T0. destruct two; [discriminate T0|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (A2C.a2A_callwalkA RESV AI glob_shzA INF_IMG HCI VERSU LAWS ACI_GOTSTD ACI_STDC GS_INFIMG ZCL F RNG m00 m d00 d s c LA LBL
                errv false dl K inb LA0 p1 p2 p3 p4 A1 A2 A3 A4 [] _ FR fc).
      + exact AOK.
      + exact ES1.
      + exact FP.
      + exact MO.
      + exact ELA.
      + apply PR.rw_cells_nilA. lia.
      + split; [cbn; lia| exact TOPS].
      + exact PR0.
      + exact INB.
      + exact INR.
      + exact INL.
      + exact DLR.
      + exact BDL'.
      + exact BSL'.
      + exact SB8.
      + exact SB12.
      + exact MAP16.
      + exact DI.
      + exact ROOM.
      + exact (mf_of_mfA K d00 d MF).
      + lia.
      + lia.
      + exact ARS.
      + exact SM2.
      + exact FRM.
      + intros rcv out dlen' slen' d' s' RNG' m1 errv1 FRj fc1 y1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
               FRM1 FPK1 MO1 FRC1 PR1 KF KFS KSS DLC1 SLC1 SCO1 OUT1 OL OUTR1 RCR EDL DLR' SLR DI1 MF1 OBB Ep1 Epc1 Efe1.
        eapply (T2.a2_tailAU RESV AI glob_shzA HEAPFK LAWS ACI_GOTSTD ACI_STDC LRF LRV ACCT NOTE REPORT KEEP F RNG0 RNG' m00 m1 d00 d'
                  s' c LA LBL errv1 false (zlength inb) rcv dlen' slen' (K + 5) out p2 A2 s0 FRj fc1).
        * exact AOK.
        * exact ES1.
        * exact ETOP.
        * exact FP0.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK| exact FPK1].
        * exact MO1.
        * exact (KBAND m1 dlen' (zlength inb) KF KFS KSS DLC1 SLC1).
        * exact PR1.
        * exact IN2.
        * exact SCO1.
        * exact OUT1.
        * exact OUTR1.
        * lia.
        * exact RCR.
        * exact EDL.
        * lia.
        * split; [unfold zlength; lia| exact INL].
        * exact SLR.
        * exact NOK.
        * exact NLE.
        * exact NSK.
        * exact DI1.
        * exact (mfA_of_mf _ _ _ MF1).
        * lia.
        * exact OBB.
        * rewrite Ep1, MPG. exact PROG.
        * rewrite Epc1, Efe1. lia.
        * exact ARS.
        * exact FRM1.
    - (* ======== two = 1: uncompress2(sc_out, &dlen, sc_in, &slen), +0x120c, j the join ======== *)
      intros T1'. destruct two; [|discriminate T1']. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (A2C.a2A_callwalkA RESV AI glob_shzA INF_IMG HCI VERSU LAWS ACI_GOTSTD ACI_STDC GS_INFIMG ZCL F RNG m00 m d00 d s c LA LBL
                errv true dl K inb LA0 p1 p2 p3 p4 A1 A2 A3 A4 [] _ FR fc).
      + exact AOK.
      + exact ES1.
      + exact FP.
      + exact MO.
      + exact ELA.
      + apply PR.rw_cells_nilA. lia.
      + split; [cbn; lia| exact TOPS].
      + exact PR0.
      + exact INB.
      + exact INR.
      + exact INL.
      + exact DLR.
      + exact BDL'.
      + exact BSL'.
      + exact SB8.
      + exact SB12.
      + exact MAP16.
      + exact DI.
      + exact ROOM.
      + exact (mf_of_mfA K d00 d MF).
      + lia.
      + lia.
      + exact ARS.
      + exact SM2.
      + exact FRM.
      + intros rcv out dlen' slen' d' s' RNG' m1 errv1 FRj fc1 y1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
               FRM1 FPK1 MO1 FRC1 PR1 KF KFS KSS DLC1 SLC1 SCO1 OUT1 OL OUTR1 RCR EDL DLR' SLR DI1 MF1 OBB Ep1 Epc1 Efe1.
        eapply (T2.a2_tailAU RESV AI glob_shzA HEAPFK LAWS ACI_GOTSTD ACI_STDC LRF LRV ACCT NOTE REPORT KEEP F RNG0 RNG' m00 m1 d00 d'
                  s' c LA LBL errv1 true (zlength inb) rcv dlen' slen' (K + 5) out p2 A2 s0 FRj fc1).
        * exact AOK.
        * exact ES1.
        * exact ETOP.
        * exact FP0.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK| exact FPK1].
        * exact MO1.
        * exact (KBAND m1 dlen' slen' KF KFS KSS DLC1 SLC1).
        * exact PR1.
        * exact IN2.
        * exact SCO1.
        * exact OUT1.
        * exact OUTR1.
        * lia.
        * exact RCR.
        * exact EDL.
        * lia.
        * split; [unfold zlength; lia| exact INL].
        * exact SLR.
        * exact NOK.
        * exact NLE.
        * exact NSK.
        * exact DI1.
        * exact (mfA_of_mf _ _ _ MF1).
        * lia.
        * exact OBB.
        * rewrite Ep1, MPG. exact PROG.
        * rewrite Epc1, Efe1. lia.
        * exact ARS.
        * exact FRM1.
  Qed.
End A2CallThm.
