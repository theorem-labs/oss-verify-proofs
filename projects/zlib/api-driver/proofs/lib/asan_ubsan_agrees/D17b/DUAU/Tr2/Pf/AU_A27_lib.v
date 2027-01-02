(*                      (             ,     ;            ,    ;            's YES to the Section       ): the pure and frame
   facts the AU arm-27 (OP_MUTATE) proof composes with, D17b/DUAU/Tr2/Pf/AU_A27_lib.v.
   - the scratch cells arm 27 stores into, as words: SCR1 [s1+112, s1+176) = CB 32 ++ the words s1+144 / 152 / 160 / 168;
     SCR4 [s1+504, s1+536) = the word s1+504 (n, then hget's OA) ++ CB 24; SCR2 / SCR3 one word each. Split and re-joined
     by Lib/Step-level facts (Startup_kit.rw_cells_app, InitMem.rw_cells_recast) and ASpKitW.rw_cells_as_CB;
     rw_cells_C8_CB8A is an     local copy of this seat's                                (same name). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells Step InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_cstrWA ASpKitW ASpKitE0 ArmTopKitA A_hgetS ASpKit A_minvA
  A_hnslotA A_okitA A_hgetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_post_r2 note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf Require U27_ML.   (* the model's note line / copy, image-free part *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation RW := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs).
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.

(* ===================================================================== *)
(** ** one CB cell as two, and back                                      *)
(* ===================================================================== *)
Lemma cb_splitA : forall (m : mem) A (n k : nat) j, (k <= n)%nat -> RW m A [CB n j] ->
  RW m A [CB k (firstn k j)] /\ RW m (A + Z.of_nat k) [CB (n - k) (skipn k j)].
Proof.
  intros m A n k j Hk H. pose proof H as ((WF & _) & _).
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell_wf] in WF.
  destruct WF as (LJ & _).
  assert (H2 : RW m A ([CB k (firstn k j)] ++ [CB (n - k) (skipn k j)])).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | |].
    - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell_wf].
      rewrite length_firstn, length_skipn. split; [lia| split; [lia| exact I]].
    - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes].
      rewrite !app_nil_r. apply firstn_skipn.
    - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]. lia. }
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)) in H2.
  destruct H2 as (H1 & H3).
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in H3.
  replace (A + Z.of_nat (k + 0)) with (A + Z.of_nat k) in H3 by lia.
  exact (conj H1 H3).
Qed.

Lemma cb_joinA : forall (m : mem) A (k l : nat) j1 j2,
  RW m A [CB k j1] -> RW m (A + Z.of_nat k) [CB l j2] -> RW m A [CB (k + l) (j1 ++ j2)].
Proof.
  intros m A k l j1 j2 H1 H2.
  assert (H : RW m A ([CB k j1] ++ [CB l j2])).
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A _ _)). split; [exact H1|].
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
    replace (A + Z.of_nat (k + 0)) with (A + Z.of_nat k) by lia. exact H2. }
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.rw_cells_as_CB m A _ (k + l) H
                ltac:(cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia))
    as HC.
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in HC.
  rewrite !app_nil_r in HC. exact HC.
Qed.

(** a word cell as CB 8 (    local copy of                               ), and back (A_cstrWA) *)
Lemma rw_cells_C8_CB8A : forall (m : mem) A (w : word),
  RW m A [C8 w] -> exists j, RW m A [CB 8 j].
Proof.
  intros m A w ((WF & BA) & WR). exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes (C8 w)).
  split; [split|].
  - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell_wf]. split; [|exact I].
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes_length (C8 w)). exact I.
  - exact BA.
  - exact WR.
Qed.
Lemma rw_cells_CB8_word : forall (m : mem) A j, RW m A [CB 8 j] -> exists w, RW m A [C8 w].
Proof. intros m A j H. exists (le_bytes_to_word j). exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A m A j H). Qed.

(* ===================================================================== *)
(** ** SCR1 as CB 32 ++ four words; SCR4 as a word ++ CB 24              *)
(* ===================================================================== *)
Lemma scr1_wordsA : forall (m : mem) A j, RW m A [CB 64 j] ->
  exists j0 w1 w2 w3 w4, RW m A [CB 32 j0] /\ RW m (A + 32) [C8 w1] /\ RW m (A + 40) [C8 w2]
                         /\ RW m (A + 48) [C8 w3] /\ RW m (A + 56) [C8 w4].
Proof.
  intros m A j H.
  destruct (cb_splitA m A 64 32 j ltac:(lia) H) as (H0 & H1). cbn [Nat.sub] in H1. change (Z.of_nat 32) with 32 in H1.
  destruct (cb_splitA m (A + 32) 32 8 _ ltac:(lia) H1) as (W1 & R1). cbn [Nat.sub] in R1.
  change (Z.of_nat 8) with 8 in R1. replace (A + 32 + 8) with (A + 40) in R1 by lia.
  destruct (cb_splitA m (A + 40) 24 8 _ ltac:(lia) R1) as (W2 & R2). cbn [Nat.sub] in R2.
  change (Z.of_nat 8) with 8 in R2. replace (A + 40 + 8) with (A + 48) in R2 by lia.
  destruct (cb_splitA m (A + 48) 16 8 _ ltac:(lia) R2) as (W3 & W4). cbn [Nat.sub] in W4.
  change (Z.of_nat 8) with 8 in W4. replace (A + 48 + 8) with (A + 56) in W4 by lia.
  destruct (rw_cells_CB8_word m _ _ W1) as (w1 & C1). destruct (rw_cells_CB8_word m _ _ W2) as (w2 & C2).
  destruct (rw_cells_CB8_word m _ _ W3) as (w3 & C3). destruct (rw_cells_CB8_word m _ _ W4) as (w4 & C4).
  exists (firstn 32 j), w1, w2, w3, w4. exact (conj H0 (conj C1 (conj C2 (conj C3 C4)))).
Qed.

Lemma scr1_joinA : forall (m : mem) A j0 w1 w2 w3 w4,
  RW m A [CB 32 j0] -> RW m (A + 32) [C8 w1] -> RW m (A + 40) [C8 w2] -> RW m (A + 48) [C8 w3] -> RW m (A + 56) [C8 w4] ->
  exists j, RW m A [CB 64 j].
Proof.
  intros m A j0 w1 w2 w3 w4 H0 C1 C2 C3 C4.
  destruct (rw_cells_C8_CB8A m _ _ C1) as (k1 & K1). destruct (rw_cells_C8_CB8A m _ _ C2) as (k2 & K2).
  destruct (rw_cells_C8_CB8A m _ _ C3) as (k3 & K3). destruct (rw_cells_C8_CB8A m _ _ C4) as (k4 & K4).
  pose proof (cb_joinA m (A + 48) 8 8 k3 k4 K3 ltac:(change (Z.of_nat 8) with 8; replace (A + 48 + 8) with (A + 56) by lia; exact K4)) as J34.
  pose proof (cb_joinA m (A + 40) 8 16 k2 _ K2 ltac:(change (Z.of_nat 8) with 8; replace (A + 40 + 8) with (A + 48) by lia; exact J34)) as J24.
  pose proof (cb_joinA m (A + 32) 8 24 k1 _ K1 ltac:(change (Z.of_nat 8) with 8; replace (A + 32 + 8) with (A + 40) by lia; exact J24)) as J14.
  pose proof (cb_joinA m A 32 32 j0 _ H0 ltac:(change (Z.of_nat 32) with 32; exact J14)) as J.
  eexists. exact J.
Qed.

Lemma scr4_wordA : forall (m : mem) A j, RW m A [CB 32 j] -> exists w j', RW m A [C8 w] /\ RW m (A + 8) [CB 24 j'].
Proof.
  intros m A j H. destruct (cb_splitA m A 32 8 j ltac:(lia) H) as (H0 & H1). cbn [Nat.sub] in H1.
  change (Z.of_nat 8) with 8 in H1. destruct (rw_cells_CB8_word m _ _ H0) as (w & C). exists w, (skipn 8 j). exact (conj C H1).
Qed.

Lemma scr4_joinA : forall (m : mem) A w j', RW m A [C8 w] -> RW m (A + 8) [CB 24 j'] -> exists j, RW m A [CB 32 j].
Proof.
  intros m A w j' C H. destruct (rw_cells_C8_CB8A m _ _ C) as (k & K).
  pose proof (cb_joinA m A 8 24 k j' K ltac:(change (Z.of_nat 8) with 8; exact H)) as J. eexists. exact J.
Qed.

(* ===================================================================== *)
(** ** pscratchA in arm 27's word form                                   *)
(* ===================================================================== *)
(** the scratch words arm 27 stores into, the untouched rests, and pscratchA's other parts (the locals band, the fake
    band cells, the eight shadow facts), word for word as ArmStmtA.pscratchA states them *)
Definition pscr27A (F : actxA) (m : mem) (j0 : list byte) (w144 w152 w160 w168 w232 w360 w504 : word) (j24 : list byte)
  : Prop :=
  RW m (ac_s1 F + 112) [CB 32 j0] /\ RW m (ac_s1 F + 144) [C8 w144] /\ RW m (ac_s1 F + 152) [C8 w152]
  /\ RW m (ac_s1 F + 160) [C8 w160] /\ RW m (ac_s1 F + 168) [C8 w168] /\ RW m (ac_s1 F + 232) [C8 w232]
  /\ RW m (ac_s1 F + 360) [C8 w360] /\ RW m (ac_s1 F + 504) [C8 w504] /\ RW m (ac_s1 F + 512) [CB 24 j24]
  /\ (exists j, RW m (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) [CB 448 j])
  /\ RW m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32.

Lemma pscr27_ofA : forall F (m : mem), pscratchA F m ->
  exists j0 w144 w152 w160 w168 w232 w360 w504 j24, pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24.
Proof.
  intros F m ((j1 & C1) & (j2 & C2) & (j3 & C3) & (j4 & C4) & LOC & FB & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in C1, C2, C3, C4.
  destruct (scr1_wordsA m _ _ C1) as (j0 & w1 & w2 & w3 & w4 & H0 & K1 & K2 & K3 & K4).
  replace (ac_s1 F + 112 + 32) with (ac_s1 F + 144) in K1 by lia. replace (ac_s1 F + 112 + 40) with (ac_s1 F + 152) in K2 by lia.
  replace (ac_s1 F + 112 + 48) with (ac_s1 F + 160) in K3 by lia. replace (ac_s1 F + 112 + 56) with (ac_s1 F + 168) in K4 by lia.
  destruct (rw_cells_CB8_word m _ _ C2) as (w232 & K5). destruct (rw_cells_CB8_word m _ _ C3) as (w360 & K6).
  destruct (scr4_wordA m _ _ C4) as (w504 & j24 & K7 & K8). replace (ac_s1 F + 504 + 8) with (ac_s1 F + 512) in K8 by lia.
  exists j0, w1, w2, w3, w4, w232, w360, w504, j24.
  unfold pscr27A. repeat (apply conj; [assumption|]). assumption.
Qed.

Lemma pscratch_of27A : forall F (m : mem) j0 w144 w152 w160 w168 w232 w360 w504 j24,
  pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24 -> pscratchA F m.
Proof.
  intros F m j0 w144 w152 w160 w168 w232 w360 w504 j24
         (H0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & LOC & FB & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
  unfold pscratchA.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *.
  split.
  { apply (scr1_joinA m _ j0 w144 w152 w160 w168 H0);
      [ replace (ac_s1 F + 112 + 32) with (ac_s1 F + 144) by lia; exact K1
      | replace (ac_s1 F + 112 + 40) with (ac_s1 F + 152) by lia; exact K2
      | replace (ac_s1 F + 112 + 48) with (ac_s1 F + 160) by lia; exact K3
      | replace (ac_s1 F + 112 + 56) with (ac_s1 F + 168) by lia; exact K4 ]. }
  split; [exact (rw_cells_C8_CB8A m _ _ K5)|].
  split; [exact (rw_cells_C8_CB8A m _ _ K6)|].
  split; [apply (scr4_joinA m _ w504 j24 K7); replace (ac_s1 F + 504 + 8) with (ac_s1 F + 512) by lia; exact K8|].
  repeat (apply conj; [assumption|]). assumption.
Qed.

(* ===================================================================== *)
(** ** the note line's AU statics (U27_ML's mut_fmt / mut_args / mut_line are the model's, image-free)  *)
(* ===================================================================== *)
Lemma mut_fmt_staticA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.fmt_staticA AddrAU.d___str__77
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_fmt = true.
Proof. vm_compute. reflexivity. Qed.

Lemma mut_args_staticA : forall (kfb : bool) (fl mode sn off lenS mask : Z), fl = Z.b2z kfb ->
  0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
    ([wz (if fl =? 0 then AddrAU.d___str__79 else AddrAU.d___str__78); wz mode; wz sn; wz off; wz (if mode =? 2 then lenS else 0);
      wz mask] ++ [])
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_args kfb mode sn off lenS mask).
Proof.
  intros kfb fl mode sn off lenS mask -> M SN OF LS MK.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U27_ML.mut_args.
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA].
  split; [destruct kfb; vm_compute; reflexivity|].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  destruct (mode =? 2).
  all: split; [split; [lia| rewrite (Z.mod_small mode) by lia; apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| rewrite (Z.mod_small mask) by lia; apply Z.mod_small; lia]| exact I].
Qed.

(* ===================================================================== *)
(** ** the read after the flag: u8_pre survives dsl_flag's record (arm 27 reads the flag first)          *)
(* ===================================================================== *)
Lemma u8_pre_flagA : forall vA v (P : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v P ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_ok v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc v P) P.
Proof.
  intros vA v P (WF & AL & VP & VB & PL & LE & FE & PP & SEP) (B1 & B2).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_pc,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_bits,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_nbits,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.obyte.
  assert (ZB : forall pc, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.zbyte_at P pc < 256)
    by (intros pc; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.USpTac.zbyte_at_range).
  destruct (mv_nbits v =? 0) eqn:EN;
    [destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE]|]; cbn [fst snd].
  all: split; [destruct WF; constructor; cbn; try assumption;
               unfold zu64, zu32 in *; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 1) with 2;
               first [pose proof (ZB (mv_pc v)); Z.div_mod_to_equations; lia| apply Z.eqb_eq in EN; lia
                     | apply Z.eqb_neq in EN; lia | lia]|].
  all: cbn; repeat split; try assumption; lia.
Qed.

(* ===================================================================== *)
(** ** arm 27's scratch-word stores                                      *)
(* ===================================================================== *)
(** an interval inside one of the stored word ranges: SCR1's last 32 bytes, SCR2, SCR3, SCR4's first word *)
Definition word_ivA (F : actxA) (iv : Z * Z) : Prop :=
  fst iv <= snd iv /\
  ((ac_s1 F + 144 <= fst iv /\ snd iv <= ac_s1 F + 176) \/ (ac_s1 F + 232 <= fst iv /\ snd iv <= ac_s1 F + 240)
   \/ (ac_s1 F + 360 <= fst iv /\ snd iv <= ac_s1 F + 368) \/ (ac_s1 F + 504 <= fst iv /\ snd iv <= ac_s1 F + 512)).

Lemma dj_scrW : forall F W A n, Forall (word_ivA F) W ->
  (A + n <= ac_s1 F + 144 \/ ac_s1 F + 176 <= A) -> (A + n <= ac_s1 F + 232 \/ ac_s1 F + 240 <= A) ->
  (A + n <= ac_s1 F + 360 \/ ac_s1 F + 368 <= A) -> (A + n <= ac_s1 F + 504 \/ ac_s1 F + 512 <= A) ->
  disjoint_from W A n.
Proof.
  intros F W A n HW H1 H2 H3 H4. induction HW as [|[lo hi] W' X _ IH]; cbn [disjoint_from]; [exact I|].
  split; [unfold word_ivA in X; cbn [fst snd] in X; lia| exact IH].
Qed.

Lemma dj_hiA : forall W SP A n, Forall (fun iv => SP <= fst iv) W -> A + n <= SP -> disjoint_from W A n.
Proof.
  intros W SP A n HW H. induction HW as [|[lo hi] W' X _ IH]; cbn [disjoint_from]; [exact I|].
  split; [cbn [fst] in X; lia| exact IH].
Qed.

Section U8F.
  Context {rc : runConstT}.

  (** dsl_u8's machine premises (V's cells, the program, the stack window, the shadow base, V's and the program's shadow)
      across a store whose windows lie at or above sp: everything they name lies below sp *)
  Lemma u8f_munchA : forall (m m' : mem) W vA v (P : list byte) prog plen lo SP,
    munch W m m' -> wmono psegs m m' -> Forall (fun iv => SP <= fst iv) W ->
    ATOP <= lo -> lo <= SP -> vA + VSIZE <= SP -> prog + plen <= lo -> 0 < plen -> AddrAU.img_hi <= vA ->
    Z.of_nat (length P) = plen ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng prog plen ->
    VAT psegs m vA v -> u8ro psegs m prog P -> stk psegs m lo SP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m vA VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m prog plen ->
    VAT psegs m' vA v /\ u8ro psegs m' prog P /\ stk psegs m' lo SP
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m' vA VSIZE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m' prog plen.
  Proof.
    intros m m' W vA v P prog plen lo SP MU WM HW ATL LS VS PL P0 IV LPL AV AP V PB ST (SG1 & SG2) SZV (r & RL & SZP).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.amem_rng_bnd _ _ AV) as (AV0 & AV1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.amem_rng_bnd _ _ AP) as (AP0 & AP1).
    assert (IHI : AddrAU.img_hi <= 2^40) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (SGB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT + 8 <= AddrAU.img_hi
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR + 8 <= AddrAU.img_hi)
      by (split; apply Z.leb_le; vm_compute; reflexivity).
    (* every shadow run of the low half ends below sp *)
    assert (SHE : forall P' len, 0 <= P' -> P' + len <= 2 ^ 47 -> 0 < len ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P'
                + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P' len) <= SP).
    { intros P' len X0 X1 X2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB. clear - X0 X1 X2 ATL LS AL. Z.div_mod_to_equations. lia. }
    split.
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply (dj_hiA W SP); [exact HW| unfold VSIZE in *; lia]. }
    split.
    { unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU|].
      apply (dj_hiA W SP); [exact HW|]. lia. }
    split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| apply (dj_hiA W SP); [exact HW| lia]]|].
    split.
    { split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
        rewrite (fun w => eq_refl : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [C8 w]) = 8);
        apply (dj_hiA W SP); first [exact HW| lia]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZV| exact MU|]. rewrite repeat_length.
      apply (dj_hiA W SP); [exact HW| apply SHE; unfold VSIZE in *; lia]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz. exists r. split; [exact RL|].
    unfold u8ro in *. eapply bytes_at_transport; [exact SZP| exact MU|].
    apply (dj_hiA W SP); [exact HW|].
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.nshz_lenA prog plen r) by lia. apply SHE; lia.
  Qed.
End U8F.

Section Store27.
  Context {rc : runConstT}.

  (** pslotsA across stores into arm 27's scratch words (the runs at s1 + 0 / 176 / 240 / 368 miss them) *)
  Lemma pslotsA_munchW : forall F (m m' : mem) W, Forall (word_ivA F) W -> munch W m m' -> wmono psegs m m' ->
    pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' W HW MU WM (sl & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    exists sl. split; [exact SC|]. unfold slots_cellsA in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [| split; [| split]]; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]);
      rewrite ?Z1, ?Z2, ?Z3, ?Z4; apply (dj_scrW F); first [exact HW | lia].
  Qed.

  (** the word form across stores into the words: the rests are kept; every word's cell at m' is given (the stored ones by
      the store, the others transported by the caller) *)
  Lemma pscr27_munchA : forall F (m m' : mem) W j0 w144 w152 w160 w168 w232 w360 w504 j24
      v144 v152 v160 v168 v232 v360 v504,
    actx_siteA F -> ac_s1 F = ac_sp F -> Forall (word_ivA F) W -> munch W m m' -> wmono psegs m m' ->
    RW m' (ac_s1 F + 144) [C8 v144] -> RW m' (ac_s1 F + 152) [C8 v152] -> RW m' (ac_s1 F + 160) [C8 v160] ->
    RW m' (ac_s1 F + 168) [C8 v168] -> RW m' (ac_s1 F + 232) [C8 v232] -> RW m' (ac_s1 F + 360) [C8 v360] ->
    RW m' (ac_s1 F + 504) [C8 v504] ->
    pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24 -> pscr27A F m' j0 v144 v152 v160 v168 v232 v360 v504 j24.
  Proof.
    intros F m m' W j0 w144 w152 w160 w168 w232 w360 w504 j24 v144 v152 v160 v168 v232 v360 v504 AS ES HW MU WM
           N1 N2 N3 N4 N5 N6 N7 (H0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & (j5 & C5) & C6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof AS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold ARM_STACK_A in ALS.
    assert (IH0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (FRB : 0 <= ac_fr F /\ ac_fr F + 480 <= ac_sp F) by lia.
    (* every shadow address of the low half lies below the stack *)
    assert (SHL : forall a, 0 <= a < 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a + 64 <= ac_sp F).
    { intros a Ha. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band a Ha) as (_ & SB). clear - SB AL ALO ALS.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia. }
    assert (SPH : ac_sp F + 536 <= 2 ^ 47) by lia.
    assert (SHD : forall P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len <= 64 ->
              disjoint_from W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P)
                (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len))).
    { intros P len P0 P1 L. pose proof (SHL P ltac:(lia)) as SHx.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *.
      apply (dj_scrW F); [exact HW| | | |]; clear - SHx ES P0 L; Z.div_mod_to_equations; lia. }
    unfold pscr27A.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    split; [eapply rw_cells_transport; [exact H0| exact MU| exact WM|];
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; change (Z.of_nat 32) with 32; apply (dj_scrW F); first [exact HW| lia]|].
    split; [exact N1|]. split; [exact N2|]. split; [exact N3|]. split; [exact N4|]. split; [exact N5|]. split; [exact N6|].
    split; [exact N7|].
    split; [eapply rw_cells_transport; [exact K8| exact MU| exact WM|];
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; change (Z.of_nat 24) with 24; apply (dj_scrW F); first [exact HW| lia]|].
    split; [exists j5; eapply rw_cells_transport; [exact C5| exact MU| exact WM|];
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; change (Z.of_nat 448) with 448; apply (dj_scrW F); first [exact HW| lia]|].
    split.
    { eapply rw_cells_transport; [exact C6| exact MU| exact WM|].
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 56.
      pose proof (SHL (ac_fr F) ltac:(lia)) as SHf. apply (dj_scrW F); first [exact HW| lia]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw, u8ro in *.
    split; [eapply bytes_at_transport; [exact Z1| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    split; [eapply wr_at_transport; [exact W1| exact WM]|].
    split; [eapply bytes_at_transport; [exact Z2| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    split; [eapply wr_at_transport; [exact W2| exact WM]|].
    split; [eapply bytes_at_transport; [exact Z3| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    split; [eapply wr_at_transport; [exact W3| exact WM]|].
    split; [eapply bytes_at_transport; [exact Z4| exact MU|]; rewrite repeat_length; apply SHD; lia|].
    eapply wr_at_transport; [exact W4| exact WM].
  Qed.
End Store27.

Section Minv27.
  Context {rc : runConstT}.
  Variable librep : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr DslZlib.zt DslZlib.zobj ->
    list Z -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA librep.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.

  (** MemInvAo across a store of one or more words above sp, below the auxv area: one word at a time through
      A_okitA.munch_hybA, each by A_hnslotA.minvo_hnA *)
  Lemma minvo_wordsA : forall W F RNG d s (m m' : mem) c LA LBL errv, W <> [] ->
    Forall (fun iv => ac_sp F <= fst iv /\ snd iv = fst iv + 8 /\ snd iv <= ac_ab F) W ->
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    munch W m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    induction W as [|iv W' IH]; intros F RNG d s m m' c LA LBL errv NE HW AOK MO MU WM MI MI'; [congruence|].
    inversion HW as [|x l Hiv HW']; subst x l. destruct iv as [lo hi]; cbn [fst snd] in Hiv. destruct Hiv as (H1 & -> & H3).
    destruct W' as [|iv' W''].
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA librep hp AI glob_shzA LR_FRAME GS_FRAME
               F RNG d s m m' c LA LBL errv lo AOK MO MU WM MI' H1 H3).
    - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.munch_hybA ((lo, lo + 8) :: iv' :: W'') (iv' :: W'')
                  [(lo, lo + 8)] m m' MU WM MI MI') as (mi & MUa & WMa & MIa & MUb & WMb & _).
      { intros x X1 X2. cbn [outside] in X2 |- *. tauto. }
      eapply IH; [discriminate| exact HW'| exact AOK| | exact MUb| exact WMb| exact MIa| exact MI'].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA librep hp AI glob_shzA LR_FRAME GS_FRAME
               F RNG d s m mi c LA LBL errv lo AOK MO MUa WMa MIa H1 H3).
  Qed.

  Lemma minvc_wordsA : forall W F RNG d s (m m' : mem) c, W <> [] ->
    Forall (fun iv => ac_sp F <= fst iv /\ snd iv = fst iv + 8 /\ snd iv <= ac_ab F) W ->
    actx_siteA F -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
    munch W m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    MemInvAc librep hp AI glob_shzA F RNG d s m' c.
  Proof.
    intros W F RNG d s m m' c NE HW AOK MC MU WM MI'.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m' c)).
    exists LA, LBL, errv. exact (minvo_wordsA W F RNG d s m m' c LA LBL errv NE HW AOK MO MU WM MI MI').
  Qed.
End Minv27.

Section Keep27.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** the word form across presFA AI F (winVA F), words and rests unchanged (ArmTopKitA.pscratchA_keepA's method, over
      ArmTopKitA.keeps_presFA and ASpKitE0's keeps) *)
  Lemma pscr27_keepA : forall F (m m' : mem) j0 w144 w152 w160 w168 w232 w360 w504 j24,
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' ->
    pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24 -> pscr27A F m' j0 w144 w152 w160 w168 w232 w360 w504 j24.
  Proof.
    intros F m m' j0 w144 w152 w160 w168 w232 w360 w504 j24 AOK ES T47 PR
           (H0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & (j5 & C5) & C6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.keeps_presFA AI F m m' AOK PR) as (KS & KF & KSH).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in *.
    assert (SZ8 : forall w, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [C8 w]) = 8) by (intros; reflexivity).
    unfold pscr27A.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA;
            [exact H0| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; intros x Hx; apply KS; change (Z.of_nat 32) with 32 in Hx; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K1| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K2| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K3| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K4| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K5| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K6| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K7| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA;
            [exact K8| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; intros x Hx; apply KS; change (Z.of_nat 24) with 24 in Hx; lia]|].
    split; [exists j5; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA;
            [exact C5| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; intros x Hx; apply KF; change (Z.of_nat 448) with 448 in Hx; lia]|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact C6|].
      assert (SZ6 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 56)
        by (vm_compute; reflexivity).
      rewrite SZ6. intros x Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) = x).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of.
        rewrite Z.shiftr_div_pow2 by (clear - Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_mul by lia. lia. }
      rewrite <- E. apply KSH. right. clear - Hx FR32. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. Z.div_mod_to_equations. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z1| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W1| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z2| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W2| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z3| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W3| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z4| lia| lia| intros a' Ha'; apply KSH; left; lia]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W4| lia| lia| intros a' Ha'; apply KSH; left; lia].
  Qed.

  (** ArmTopKitA.keeps_presFA over hget's window hgWinA F OA (V's window and the out word), the out word excepted *)
  Lemma keeps_presFA_hgA : forall F m m' OA, actx_okA F -> ac_sp F <= OA ->
    presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS.hgWinA F OA) m m' ->
    (forall x, ac_sp F <= x < 2^47 -> ~ (OA <= x < OA + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
    /\ (forall x, ac_fr F + 32 <= x < ac_fr F + 480 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x)
    /\ (forall a', (ac_sp F <= a' < 2^47 \/ ac_fr F + 32 <= a' < ac_fr F + 480) -> ~ (OA <= a' < OA + 8) ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')).
  Proof.
    intros F m m' OA AOK SPO PR.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.v_below_spA F AOK)) as VB.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (FKA _ INF) as VBK. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VBK.
    unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS.hgWinA in PR.
    split; [| split].
    - intros x Hx NO. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rdk_presFA AI F _ m m' x PR); [lia|].
      left. split; [lia|]. unfold winVA, V_A, A_V_OFF, A_V_SIZE. intros [X|X]; lia.
    - intros x Hx. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rdk_presFA AI F _ m m' x PR); [lia|]. right. right. left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)). split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [lia|]. unfold winVA, V_A, A_V_OFF. intros [X|X]; lia.
    - intros a' Ha' NO. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rdk_presFA AI F _ m m' _ PR).
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        clear - Ha' VBK VSZ AR ALO ALS AB47 AAB. Z.div_mod_to_equations. lia.
      + right. right. right. right. exists a'.
        split; [| split; [unfold winVA, V_A, A_V_OFF, A_V_SIZE; intros [X|X]; lia| reflexivity]].
        destruct Ha' as [Ha'|Ha']; [left; lia|].
        right. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)). split; [exact INF|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia.
  Qed.

  (** the word form across dsl_hget (presFA over hgWinA F (s1 + 504)): the out word is the post's cell, its shadow byte
      kept by A_hgetS2's conjunct, everything else kept *)
  Lemma pscr27_keep_hgA : forall F (m m' : mem) j0 w144 w152 w160 w168 w232 w360 w504 j24 hv',
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS.hgWinA F (ac_s1 F + 504)) m m' ->
    RW m' (ac_s1 F + 504) [C8 hv'] ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504)))
      = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) ->
    (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) <> None ->
     wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) <> None) ->
    pscr27A F m j0 w144 w152 w160 w168 w232 w360 w504 j24 -> pscr27A F m' j0 w144 w152 w160 w168 w232 w360 hv' j24.
  Proof.
    intros F m m' j0 w144 w152 w160 w168 w232 w360 w504 j24 hv' AOK ES T47 PR C504 SE SWV
           (H0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & (j5 & C5) & C6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    destruct (keeps_presFA_hgA F m m' (ac_s1 F + 504) AOK ltac:(lia) PR) as (KS & KF & KSH).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR. unfold ARM_STACK_A in *.
    assert (KOA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m'
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504)))
      by (split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite SE; reflexivity| exact SWV]).
    assert (KSH4 : forall a', ac_s1 F + 504 <= a' < ac_s1 F + 536 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m'
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')).
    { intros a' Ha'. destruct (Z_lt_le_dec a' (ac_s1 F + 512)) as [Lt|Ge].
      - replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')
          with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504)); [exact KOA|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. clear - A32 ES Ha' Lt. Z.div_mod_to_equations. lia.
      - apply KSH; [left; lia| lia]. }
    assert (SZ8 : forall w, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [C8 w]) = 8) by (intros; reflexivity).
    unfold pscr27A.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA;
            [exact H0| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; intros x Hx; change (Z.of_nat 32) with 32 in Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K1| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K2| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K3| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K4| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K5| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact K6| rewrite SZ8; intros x Hx; apply KS; lia]|].
    split; [exact C504|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA;
            [exact K8| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; intros x Hx; change (Z.of_nat 24) with 24 in Hx; apply KS; lia]|].
    split; [exists j5; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA;
            [exact C5| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.szCB_E0; intros x Hx; apply KF; change (Z.of_nat 448) with 448 in Hx; lia]|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact C6|].
      assert (SZ6 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 56)
        by (vm_compute; reflexivity).
      rewrite SZ6. intros x Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) = x).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of.
        rewrite Z.shiftr_div_pow2 by (clear - Hx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_mul by lia. lia. }
      rewrite <- E. pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.v_below_spA F AOK)) as VB.
      unfold V_A, A_V_OFF, A_V_SIZE in VB.
      apply KSH; [right| ]; clear - Hx FR32 ALS ALO AR ES VB; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *;
        Z.div_mod_to_equations; lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z1| lia| lia| intros a' Ha'; apply KSH; [left; lia| lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W1| lia| lia| intros a' Ha'; apply KSH; [left; lia| lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z2| lia| lia| intros a' Ha'; apply KSH; [left; lia| lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W2| lia| lia| intros a' Ha'; apply KSH; [left; lia| lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z3| lia| lia| intros a' Ha'; apply KSH; [left; lia| lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W3| lia| lia| intros a' Ha'; apply KSH; [left; lia| lia]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact Z4| lia| lia| intros a' Ha'; apply KSH4; lia]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact W4| lia| lia| intros a' Ha'; apply KSH4; lia].
  Qed.

  (** the slot runs across dsl_hget (presFA over hgWinA F (s1 + 504)): the runs at s1 + 0 / 176 / 240 / 368 miss the out
      word (the method of pslotsA_munchW, over keeps_presFA_hgA) *)
  Lemma pslotsA_keep_hgA : forall F (m m' : mem), actx_okA F -> ac_s1 F = ac_sp F ->
    presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetS.hgWinA F (ac_s1 F + 504)) m m' ->
    pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' AOK ES PR (sl & SC & R1 & R2 & R3 & R4).
    destruct (keeps_presFA_hgA F m m' (ac_s1 F + 504) AOK ltac:(lia) PR) as (KS & _ & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size sl) as (Z1 & Z2 & Z3 & Z4).
    exists sl. split; [exact SC|]. unfold slots_cellsA in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [| split; [| split]];
      (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [eassumption|]);
      rewrite ?Z1, ?Z2, ?Z3, ?Z4; intros x Hx; apply KS; lia.
  Qed.

  (** presFA across stores of words above sp: one word at a time through A_okitA.munch_hybA, each by
      A_hnslotA.presFA_hnA (minvo_wordsA's method); the window is V's plus the words *)
  Lemma presFA_wordsA : forall W F RNG s LA LBL (m0 m m' : mem), W <> [] ->
    Forall (fun iv => ac_sp F <= fst iv /\ snd iv = fst iv + 8 /\ snd iv <= 2^47) W ->
    actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m0 ->
    munch W m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    presFA AI F (fun a => winVA F a \/ Exists (fun iv => fst iv <= a < snd iv) W) m m'.
  Proof.
    induction W as [|iv W' IH]; intros F RNG s LA LBL m0 m m' NE HW AOK HP MU WM MI MI'; [congruence|].
    inversion HW as [|x l Hiv HW']; subst x l. destruct iv as [lo hi]; cbn [fst snd] in Hiv. destruct Hiv as (H1 & -> & H3).
    destruct W' as [|iv' W''].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
        [| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA AI F RNG s LA LBL m0 m m' lo AOK HP MU WM H1 H3)].
      intros x [X|(_ & X)]; [left; exact X| right; apply Exists_cons_hd; cbn [fst snd]; exact X].
    - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.munch_hybA ((lo, lo + 8) :: iv' :: W'') (iv' :: W'')
                  [(lo, lo + 8)] m m' MU WM MI MI') as (mi & MUa & WMa & MIa & MUb & WMb & _).
      { intros x X1 X2. cbn [outside] in X2 |- *. tauto. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI).
      + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
          [| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA AI F RNG s LA LBL m0 m mi lo AOK HP MUa WMa H1 H3)].
        intros x [X|(_ & X)]; [left; exact X| right; apply Exists_cons_hd; cbn [fst snd]; exact X].
      + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
          [| exact (IH F RNG s LA LBL m0 mi m' ltac:(discriminate) HW' AOK HP MUb WMb MIa MI')].
        intros x [X|X]; [left; exact X| right; apply Exists_cons_tl; exact X].
  Qed.
End Keep27.

(** a member window's address is inside (A_okitA.insideb) *)
Lemma insideb_inA : forall W x lo hi, In (lo, hi) W -> lo <= x < hi ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.insideb W x = true.
Proof.
  induction W as [|[l h] W IH]; intros x lo hi HI HX; [destruct HI|].
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.insideb]. apply Bool.orb_true_iff.
  destruct HI as [E|HI].
  - inversion E; subst. left. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
  - right. eapply IH; eassumption.
Qed.
