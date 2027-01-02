(*                      (             ): the AU_A08 CORE, row piece 1 of 3 (D17b/DUAU/Tr2/Pf/AU_A08_ax; then AU_A08_tl,
   AU_A08_top, the row AU_A08_proof): arm 8's ax8A-level steps between the calls (a8U_txA tmA hcA, takeS dupA exA, nmA
   cmA) and the scratch predicate scr8A (pscratchA cut at s1 + 168 / 232 / 360 / 504 / 528), over my r2 AU walk
   (                                 , placed) and A8_axA EDITION 2 (        , placed). The 11-15 design (                         
   a8A_txA .. a8A_zbA, A8A.v, A8_tailA.v) carried to the AU r2 inlined arm: no frame of its own (ax8A at sp = ac_sp F,
   frame []), the slot base s1 = ac_s1 F = ac_sp F (x9), V in s10 (x26), the struct pointer h in s6 (x22), the shadow
   offset in s4 (x20) loaded from SB+392 (ASpFrame ta_shoff, pslotsA), the arm's locals in target_run's scratch words
   (A_hnslotA.minvo_hnA / presFA_hnA: stores at or above ac_sp F, inside winArmA). Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
(*           A8_axA edition 2 (additive): imports the phase-2 lemmas need *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_csiteAC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A8_axA A_hnslotA ArmTopKitA A_cstrWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A08_walkA AU_A08_walkB AU_A08_walkC AU_A08_walkE.

Local Notation SHO a := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).

Lemma b2z_rng64A : forall b, 0 <= Z.b2z b < 2^64.
Proof. intros [|]; cbn; lia. Qed.

(** the i-th cell of a list of equal-size cells (         's AU_A02 map_cells_nthA, restated:    ) *)
Lemma map_cells_nthA8 : forall (f : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell) (k : nat) zs i (m : mem) A,
  (forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [f z] = k) -> (i < length zs)%nat ->
  rw_cells psegs m A (map f zs) -> rw_cells psegs m (A + Z.of_nat k * Z.of_nat i) [f (nth i zs 0)].
Proof.
  intros f k zs. induction zs as [|z zs IH]; intros i m A Hk Hi H; [cbn in Hi; lia|].
  assert (H' : rw_cells psegs m A ([f z] ++ map f zs)) by exact H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m A _ _)) in H'.
  destruct H' as [H1 H2]. rewrite (Hk z) in H2.
  destruct i as [|i].
  - cbn [nth]. replace (A + Z.of_nat k * Z.of_nat 0) with A by lia. exact H1.
  - cbn [nth]. replace (A + Z.of_nat k * Z.of_nat (S i)) with (A + Z.of_nat k + Z.of_nat k * Z.of_nat i) by lia.
    apply IH; [exact Hk| cbn in Hi; lia| exact H2].
Qed.

(** the shadow-offset slot the arm loads (ld s4,392(s1)): slot run 4 (s1 + 368), word 3 = ta_shoff = SHB (slots_ctxA's
    32nd conjunct; run 4 = dlen223 line fmt3 shoff varena scw scd sco rep sci vp80 vh fnvp fnvb) *)
Lemma slot_shoffA : forall F (m : mem), pslotsA F m ->
  rw_cells psegs m (ac_s1 F + 392)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)].
Proof.
  intros F m (sl & CTX & R1 & R2 & R3 & R4).
  unfold slots_ctxA in CTX. cbv zeta in CTX.
  destruct CTX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & ESH & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  assert (K8 : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 z)] = 8%nat)
    by (intros; reflexivity).
  pose proof (map_cells_nthA8 _ 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 sl) 3 m _ K8
                ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 length]; lia) R4) as S392.
  cbn [nth OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4] in S392.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in S392.
  rewrite ESH in S392.
  replace (ac_s1 F + 368 + Z.of_nat 8 * Z.of_nat 3) with (ac_s1 F + 392) in S392 by lia. exact S392.
Qed.

(** the slots ride through a write set apart from the real frame [s1, s1 + 536) (         's AU_A02 pslotsA_munchA,
    restated:    ) *)
Lemma pslotsA_munchA8 : forall F (m m' : mem) W, pslotsA F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_s1 F) 536 -> pslotsA F m'.
Proof.
  intros F m m' W (s & SC & R1 & R2 & R3 & R4) MU WM DJ.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
  exists s. split; [exact SC|].
  unfold slots_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
  split; [eapply rw_cells_transport; [exact R1| exact MU| exact WM| rewrite Z1;
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| lia| lia| lia]]|].
  split; [eapply rw_cells_transport; [exact R2| exact MU| exact WM| rewrite Z2;
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| lia| lia| lia]]|].
  split; [eapply rw_cells_transport; [exact R3| exact MU| exact WM| rewrite Z3;
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| lia| lia| lia]]|].
  eapply rw_cells_transport; [exact R4| exact MU| exact WM| rewrite Z4;
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| lia| lia| lia]].
Qed.

(** a store into one of target_run's scratch words keeps the slots (the four slot runs [0, 112), [176, 232),
    [240, 360), [368, 480) from s1 avoid the scratch [112, 176), [232, 240), [360, 368), [480, 536)) *)
Lemma pslotsA_scrA : forall F (m m' : mem) o, pslotsA F m -> munch [(ac_s1 F + o, ac_s1 F + o + 8)] m m' -> wmono psegs m m' ->
  (112 <= o /\ o + 8 <= 176 \/ 232 <= o /\ o + 8 <= 240 \/ 360 <= o /\ o + 8 <= 368 \/ 480 <= o /\ o + 8 <= 536) ->
  pslotsA F m'.
Proof.
  intros F m m' o (s & SC & R1 & R2 & R3 & R4) MU WM HO.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
  exists s. split; [exact SC|].
  unfold slots_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
  split; [eapply rw_cells_transport; [exact R1| exact MU| exact WM| rewrite Z1; cbn [disjoint_from]; split; [lia| exact I]]|].
  split; [eapply rw_cells_transport; [exact R2| exact MU| exact WM| rewrite Z2; cbn [disjoint_from]; split; [lia| exact I]]|].
  split; [eapply rw_cells_transport; [exact R3| exact MU| exact WM| rewrite Z3; cbn [disjoint_from]; split; [lia| exact I]]|].
  eapply rw_cells_transport; [exact R4| exact MU| exact WM| rewrite Z4; cbn [disjoint_from]; split; [lia| exact I]].
Qed.

(* ===================================================================== *)
(** ** one store step over two windows, split at an intermediate memory  *)
(* ===================================================================== *)
(** munch, wmono and mem_inv are pointwise (Lib.Frame / Lib.Mem; the model's wview reads only m addr before the
    segments), so a write over W1 ++ W2 is the write over W1 (to m1 = m' inside W1, m elsewhere) and then W2 *)
Lemma outside_decA : forall (W : list (Z * Z)) x, {outside W x} + {~ outside W x}.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (Z_le_dec lo x) as [L1|L1]; destruct (Z_lt_dec x hi) as [L2|L2];
    destruct (IH x) as [O|O]; first [ (left; split; [lia| exact O]) | (right; intros [N1 N2]; first [lia | exact (O N2)]) ].
Qed.

Lemma outside_appA : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W IH]; intros W2 x; cbn [app outside]; [tauto|]. rewrite IH. tauto.
Qed.

Lemma wview_extA : forall (m m' : mem) x, m x = m' x -> wview psegs m x = wview psegs m' x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma munch_split2A : forall (W1 W2 : list (Z * Z)) (m m' : mem),
  munch (W1 ++ W2) m m' -> wmono psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
  exists m1 : mem, munch W1 m m1 /\ wmono psegs m m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m1
                   /\ munch W2 m1 m' /\ wmono psegs m1 m' /\ (forall x, ~ outside W1 (bv_unsigned x) -> m1 x = m' x).
Proof.
  intros W1 W2 m m' MU WM MI MI'.
  exists (fun x => if outside_decA W1 (bv_unsigned x) then m x else m' x).
  split; [| split; [| split; [| split; [| split]]]].
  6: { intros x N. cbv beta. destruct (outside_decA W1 (bv_unsigned x)) as [O|_]; [contradiction| reflexivity]. }
  - intros x Hx. cbv beta. destruct (outside_decA W1 (bv_unsigned x)) as [_|N]; [reflexivity| contradiction].
  - intros x Hx. destruct (outside_decA W1 (bv_unsigned x)) as [O|N].
    + rewrite (wview_extA _ m x) by (cbv beta; destruct (outside_decA W1 (bv_unsigned x)); [reflexivity| contradiction]).
      exact Hx.
    + rewrite (wview_extA _ m' x) by (cbv beta; destruct (outside_decA W1 (bv_unsigned x)); [contradiction| reflexivity]).
      apply WM. exact Hx.
  - intros a b Ha. cbv beta in Ha. destruct (outside_decA W1 (bv_unsigned a)); [exact (MI a b Ha)| exact (MI' a b Ha)].
  - intros x Hx. cbv beta. destruct (outside_decA W1 (bv_unsigned x)) as [O|N]; [| reflexivity].
    apply MU. apply outside_appA. split; [exact O| exact Hx].
  - intros x Hx. destruct (outside_decA W1 (bv_unsigned x)) as [O|N].
    + rewrite (wview_extA _ m x) in Hx by (cbv beta; destruct (outside_decA W1 (bv_unsigned x)); [reflexivity| contradiction]).
      apply WM. exact Hx.
    + rewrite (wview_extA _ m' x) in Hx by (cbv beta; destruct (outside_decA W1 (bv_unsigned x)); [contradiction| reflexivity]).
      exact Hx.
Qed.

(* ===================================================================== *)
(** ** a word inside a byte run (target_run's scratch runs, pscratchA)   *)
(* ===================================================================== *)
Lemma cb_word_splitA : forall (m : mem) A n j o, rw_cells psegs m A [CB n j] -> (o + 8 <= n)%nat ->
  (exists j1, rw_cells psegs m A [CB o j1]) /\ (exists w, rw_cells psegs m (A + Z.of_nat o) [C8 w])
  /\ (exists j3, rw_cells psegs m (A + Z.of_nat o + 8) [CB (n - o - 8) j3]).
Proof.
  intros m A n j o H L.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m A [] n j [] [o; 8%nat; (n - o - 8)%nat] H
                ltac:(cbn; lia)) as H3.
  assert (H3' : rw_cells psegs m A ([CB o (firstn o j)] ++ [CB 8 (firstn 8 (skipn o j))]
                                    ++ [CB (n - o - 8) (firstn (n - o - 8) (skipn 8 (skipn o j)))])) by exact H3.
  clear H3. rename H3' into H3.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m A _ _)) in H3.
  destruct H3 as [H1 H23].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H23.
  destruct H23 as [H2 H3]. cbn [cells_size csize Nat.add] in H2, H3. rewrite Nat.add_0_r in H2, H3.
  split; [exists (firstn o j); exact H1|]. split.
  - eexists. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A m _ _ H2).
  - exists (firstn (n - o - 8) (skipn 8 (skipn o j))).
    replace (A + Z.of_nat o + 8) with (A + Z.of_nat o + Z.of_nat 8) by lia. exact H3.
Qed.

(** a word cell as its 8 bytes (D17b/DUAU/Tr2/Sp/A_serEntA.rw_cells_c8_cb8, restated:    ; its import closure is
    the serializer's) *)
Lemma rw_cells_c8_cb8A : forall (m : mem) A (w : word), rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (cbytes (C8 w))].
Proof.
  intros m A w [[_ B] W]. split; [split|].
  - split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.length_le8 w)| exact I].
  - exact B.
  - exact W.
Qed.

Lemma cb_word_joinA : forall (m : mem) A o k j1 w j3, rw_cells psegs m A [CB o j1] -> rw_cells psegs m (A + Z.of_nat o) [C8 w] ->
  rw_cells psegs m (A + Z.of_nat o + 8) [CB k j3] -> exists j, rw_cells psegs m A [CB (o + 8 + k) j].
Proof.
  intros m A o k j1 w j3 H1 H2 H3.
  pose proof (rw_cells_c8_cb8A m _ w H2) as H2'.
  assert (H : rw_cells psegs m A ([CB o j1] ++ [CB 8 (cbytes (C8 w))] ++ [CB k j3])).
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m A _ _)). split; [exact H1|].
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    cbn [cells_size csize Nat.add]. rewrite !Nat.add_0_r. split; [exact H2'|].
    replace (A + Z.of_nat o + Z.of_nat 8) with (A + Z.of_nat o + 8) by lia. exact H3. }
  pose proof H as [[Hwf _] _]. cbn [cells_wf cell_wf app] in Hwf. destruct Hwf as (W1 & W2 & W3 & _).
  exists (j1 ++ cbytes (C8 w) ++ j3).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | | ].
  - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite !length_app. lia.
  - cbn [cells_bytes cbytes app]. rewrite ?app_nil_r. rewrite <- ?app_assoc. reflexivity.
  - cbn [cells_size csize app]. lia.
Qed.

Lemma rw_cells_cb0A : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [CB 0 []].
Proof. intros m A HA. unfold rw_cells. repeat split; cbn; try lia; intros; cbn in *; lia. Qed.

Lemma shw_wmonoA8 : forall (m m' : mem) P n, shw psegs m P n -> wmono psegs m m' -> shw psegs m' P n.
Proof.
  intros m m' P n (H0 & H1 & H) WM. split; [exact H0|]. split; [exact H1|]. intros i Hi. exact (WM _ (H i Hi)).
Qed.

(* ===================================================================== *)
(** ** arm 8's words in target_run's scratch runs (pscratchA, split)     *)
(* ===================================================================== *)
(** pscratchA with the runs cut at arm 8's five words: h+68's shadow address [sa] at s1+168 (SCR1's last word), the
    rewound flag [rw] at s1+232 (SCR2), the parked h+32 [pk] at s1+360 (SCR3), hn at s1+504 and the take's n [nn] at
    s1+528 (SCR4's first and last words); the runs' shadows, the locals band and its shadow as pscratchA has them *)
Definition scr8A (F : actxA) (m : mem) (sa rw pk hn nn : word) : Prop :=
  (exists j, rw_cells psegs m (ac_s1 F + 112) [CB 56 j]) /\ rw_cells psegs m (ac_s1 F + 168) [C8 sa]
  /\ rw_cells psegs m (ac_s1 F + 232) [C8 rw] /\ rw_cells psegs m (ac_s1 F + 360) [C8 pk]
  /\ rw_cells psegs m (ac_s1 F + 504) [C8 hn] /\ (exists j, rw_cells psegs m (ac_s1 F + 512) [CB 16 j])
  /\ rw_cells psegs m (ac_s1 F + 528) [C8 nn]
  /\ shz0 psegs m (ac_s1 F + 112) 64 /\ shw psegs m (ac_s1 F + 112) 64
  /\ shz0 psegs m (ac_s1 F + 232) 8 /\ shw psegs m (ac_s1 F + 232) 8
  /\ shz0 psegs m (ac_s1 F + 360) 8 /\ shw psegs m (ac_s1 F + 360) 8
  /\ shz0 psegs m (ac_s1 F + 504) 32 /\ shw psegs m (ac_s1 F + 504) 32
  /\ (exists j, rw_cells psegs m (ac_fr F + 32) [CB 448 j])
  /\ rw_cells psegs m (SHO (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.

Ltac scr_unfold := unfold pscratchA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in *.

(** from pscratchA and the five words (at the same memory) *)
Lemma scr8A_ofA : forall F (m : mem) sa rw pk hn nn, pscratchA F m ->
  rw_cells psegs m (ac_s1 F + 168) [C8 sa] -> rw_cells psegs m (ac_s1 F + 232) [C8 rw] ->
  rw_cells psegs m (ac_s1 F + 360) [C8 pk] -> rw_cells psegs m (ac_s1 F + 504) [C8 hn] ->
  rw_cells psegs m (ac_s1 F + 528) [C8 nn] -> scr8A F m sa rw pk hn nn.
Proof.
  intros F m sa rw pk hn nn PS C168 C232 C360 C504 C528. scr_unfold.
  destruct PS as ((j1 & R1) & _ & _ & (j4 & R4) & BD & FB & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
  destruct (cb_word_splitA m _ 64 j1 56 R1 ltac:(lia)) as ((p1 & P1) & _ & _).
  destruct (cb_word_splitA m _ 32 j4 0 R4 ltac:(lia)) as (_ & _ & (q4 & Q4)).
  replace (ac_s1 F + 504 + Z.of_nat 0 + 8) with (ac_s1 F + 512) in Q4 by lia. cbn [Nat.sub] in Q4.
  destruct (cb_word_splitA m _ 24 q4 16 Q4 ltac:(lia)) as ((p4 & P4) & _ & _).
  split; [exists p1; exact P1|]. split; [exact C168|]. split; [exact C232|]. split; [exact C360|]. split; [exact C504|].
  split; [exists p4; exact P4|]. split; [exact C528|].
  split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
  split; [exact Z3|]. split; [exact W3|]. split; [exact Z4|]. split; [exact W4|].
  split; [exact BD| exact FB].
Qed.

(** back to pscratchA *)
Lemma pscratchA_of_scr8A : forall F (m : mem) sa rw pk hn nn, 0 <= ac_s1 F -> ac_s1 F + 536 <= 2^64 ->
  scr8A F m sa rw pk hn nn -> pscratchA F m.
Proof.
  intros F m sa rw pk hn nn S0 S1 ((p1 & P1) & C168 & C232 & C360 & C504 & (p4 & P4) & C528 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4 & BD & FB).
  scr_unfold.
  split.
  { destruct (cb_word_joinA m (ac_s1 F + 112) 56 0 p1 sa [] P1 ltac:(replace (ac_s1 F + 112 + Z.of_nat 56) with (ac_s1 F + 168) by lia; exact C168)
                ltac:(apply rw_cells_cb0A; lia)) as (j & J). exists j. exact J. }
  split; [exists (cbytes (C8 rw)); exact (rw_cells_c8_cb8A m _ rw C232)|].
  split; [exists (cbytes (C8 pk)); exact (rw_cells_c8_cb8A m _ pk C360)|].
  split.
  { destruct (cb_word_joinA m (ac_s1 F + 504) 0 16 [] hn p4 ltac:(apply rw_cells_cb0A; lia)
                ltac:(replace (ac_s1 F + 504 + Z.of_nat 0) with (ac_s1 F + 504) by lia; exact C504)
                ltac:(replace (ac_s1 F + 504 + Z.of_nat 0 + 8) with (ac_s1 F + 512) by lia; exact P4)) as (j24 & J24).
    destruct (cb_word_joinA m (ac_s1 F + 504) 24 0 j24 nn [] J24
                ltac:(replace (ac_s1 F + 504 + Z.of_nat 24) with (ac_s1 F + 528) by lia; exact C528)
                ltac:(apply rw_cells_cb0A; lia)) as (j & J). exists j. exact J. }
  split; [exact BD|]. split; [exact FB|].
  split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
  split; [exact Z3|]. split; [exact W3|]. split; [exact Z4| exact W4].
Qed.

(** at the arm's entry: SOME five words *)
Lemma scr8A_entryA : forall F (m : mem), pscratchA F m -> exists sa rw pk hn nn, scr8A F m sa rw pk hn nn.
Proof.
  intros F m PS. pose proof PS as PS'. scr_unfold.
  destruct PS' as ((j1 & R1) & (j2 & R2) & (j3 & R3) & (j4 & R4) & _).
  destruct (cb_word_splitA m _ 64 j1 56 R1 ltac:(lia)) as (_ & (sa & S168) & _).
  destruct (cb_word_splitA m _ 8 j2 0 R2 ltac:(lia)) as (_ & (rw & S232) & _).
  destruct (cb_word_splitA m _ 8 j3 0 R3 ltac:(lia)) as (_ & (pk & S360) & _).
  destruct (cb_word_splitA m _ 32 j4 0 R4 ltac:(lia)) as (_ & (hn & S504) & _).
  destruct (cb_word_splitA m _ 32 j4 24 R4 ltac:(lia)) as (_ & (nn & S528) & _).
  exists sa, rw, pk, hn, nn. apply scr8A_ofA; [exact PS| | | | |].
  - replace (ac_s1 F + 168) with (ac_s1 F + 112 + Z.of_nat 56) by lia. exact S168.
  - replace (ac_s1 F + 232) with (ac_s1 F + 232 + Z.of_nat 0) by lia. exact S232.
  - replace (ac_s1 F + 360) with (ac_s1 F + 360 + Z.of_nat 0) by lia. exact S360.
  - replace (ac_s1 F + 504) with (ac_s1 F + 504 + Z.of_nat 0) by lia. exact S504.
  - replace (ac_s1 F + 528) with (ac_s1 F + 504 + Z.of_nat 24) by lia. exact S528.
Qed.

(** a granule-aligned run's shadow inside the shadow of an aligned base's first n bytes (         's AU_A02 sh_disjA,
    restated:    ) *)
Lemma sh_disjA8 : forall W P k len n, 0 <= P -> P mod 8 = 0 -> 0 <= k -> k mod 8 = 0 -> 0 < len -> k + len <= 8 * n ->
  disjoint_from W (SHO P) n -> disjoint_from W (SHO (P + k)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (P + k) len)).
Proof.
  intros W P k len n P0 P8 K0 K8 L0 KN D.
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact D| | |]; Z.div_mod_to_equations; lia.
Qed.

(** the bundle across a write set apart from the real frame, its shadow, the locals band and the band's shadow *)
Lemma scr8A_munchA : forall F (m m' : mem) W sa rw pk hn nn, scr8A F m sa rw pk hn nn -> munch W m m' -> wmono psegs m m' ->
  0 <= ac_s1 F -> ac_s1 F mod 8 = 0 ->
  disjoint_from W (ac_s1 F) 536 -> disjoint_from W (SHO (ac_s1 F)) 67 ->
  disjoint_from W (ac_fr F + 32) 448 -> disjoint_from W (SHO (ac_fr F) + 4) 56 ->
  scr8A F m' sa rw pk hn nn.
Proof.
  intros F m m' W sa rw pk hn nn ((p1 & P1) & C168 & C232 & C360 & C504 & (p4 & P4) & C528 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4
         & (jb & BD) & FB) MU WM S0 S8 DJ DS DB DBS.
  assert (FBS : Z.of_nat (cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 56) by reflexivity.
  assert (TR : forall A cs, rw_cells psegs m A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 536 ->
                 rw_cells psegs m' A cs).
  { intros A cs H L1 L2. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| lia| lia| lia]. }
  split; [exists p1; apply TR; [exact P1| lia| cbn; lia]|].
  split; [apply TR; [exact C168| lia| cbn; lia]|].
  split; [apply TR; [exact C232| lia| cbn; lia]|].
  split; [apply TR; [exact C360| lia| cbn; lia]|].
  split; [apply TR; [exact C504| lia| cbn; lia]|].
  split; [exists p4; apply TR; [exact P4| lia| cbn; lia]|].
  split; [apply TR; [exact C528| lia| cbn; lia]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z1| exact MU|
          apply sh_disjA8 with (n := 67); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  split; [eapply shw_wmonoA8; [exact W1| exact WM]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z2| exact MU|
          apply sh_disjA8 with (n := 67); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  split; [eapply shw_wmonoA8; [exact W2| exact WM]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z3| exact MU|
          apply sh_disjA8 with (n := 67); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  split; [eapply shw_wmonoA8; [exact W3| exact WM]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z4| exact MU|
          apply sh_disjA8 with (n := 67); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  split; [eapply shw_wmonoA8; [exact W4| exact WM]|].
  split; [exists jb; eapply rw_cells_transport; [exact BD| exact MU| exact WM| cbn; exact DB]|].
  eapply rw_cells_transport; [exact FB| exact MU| exact WM| rewrite FBS; exact DBS].
Qed.

(** the real-frame geometry the bundle's stores need: s1 aligned below 2^47; the frame's shadow, target_run's fake frame
    (the locals band) and the band's shadow all below s1 *)
Definition geo8A (F : actxA) : Prop :=
  0 <= ac_s1 F /\ ac_s1 F mod 8 = 0 /\ ac_s1 F + 536 <= 2^47 /\ SHO (ac_s1 F) + 68 <= ac_s1 F
  /\ 0 <= ac_fr F /\ ac_fr F + 480 <= ac_s1 F /\ SHO (ac_fr F) + 60 <= ac_s1 F.

(** one 8-byte store at s1 + o, o one of arm 8's five words: the other cells, the shadows and the band ride through *)
Local Ltac put_tr MU WM :=
  first [ (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]; cbn [disjoint_from cells_size csize];
           split; [lia| exact I])
        | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [eassumption| exact MU|];
           apply sh_disjA8 with (n := 67); [lia| lia| lia| reflexivity| lia| lia|]; cbn [disjoint_from]; split; [lia| exact I])
        | (eapply shw_wmonoA8; [eassumption| exact WM]) ].

Lemma scr8A_putA : forall F (m m' : mem) o sa rw pk hn nn sa' rw' pk' hn' nn' w,
  geo8A F -> scr8A F m sa rw pk hn nn ->
  munch [(ac_s1 F + o, ac_s1 F + o + 8)] m m' -> wmono psegs m m' -> rw_cells psegs m' (ac_s1 F + o) [C8 w] ->
  (o = 168 /\ sa' = w /\ rw' = rw /\ pk' = pk /\ hn' = hn /\ nn' = nn)
  \/ (o = 232 /\ sa' = sa /\ rw' = w /\ pk' = pk /\ hn' = hn /\ nn' = nn)
  \/ (o = 360 /\ sa' = sa /\ rw' = rw /\ pk' = w /\ hn' = hn /\ nn' = nn)
  \/ (o = 504 /\ sa' = sa /\ rw' = rw /\ pk' = pk /\ hn' = w /\ nn' = nn)
  \/ (o = 528 /\ sa' = sa /\ rw' = rw /\ pk' = pk /\ hn' = hn /\ nn' = w) ->
  scr8A F m' sa' rw' pk' hn' nn'.
Proof.
  intros F m m' o sa rw pk hn nn sa' rw' pk' hn' nn' w (G0 & G8 & G47 & GS & GF0 & GF & GFS)
         ((p1 & P1) & C168 & C232 & C360 & C504 & (p4 & P4) & C528 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4 & (jb & BD) & FB)
         MU WM NEW WHICH.
  assert (FBS : Z.of_nat (cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 56) by reflexivity.
  assert (TRB : rw_cells psegs m' (ac_fr F + 32) [CB 448 jb]).
  { eapply rw_cells_transport; [exact BD| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
    split; [| exact I]. destruct WHICH as [(-> & _)|[(-> & _)|[(-> & _)|[(-> & _)|(-> & _)]]]]; lia. }
  assert (TRF : rw_cells psegs m' (SHO (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells).
  { eapply rw_cells_transport; [exact FB| exact MU| exact WM|]. rewrite FBS. cbn [disjoint_from].
    split; [| exact I]. destruct WHICH as [(-> & _)|[(-> & _)|[(-> & _)|[(-> & _)|(-> & _)]]]]; lia. }
  destruct WHICH as [(-> & -> & -> & -> & -> & ->)|[(-> & -> & -> & -> & -> & ->)|[(-> & -> & -> & -> & -> & ->)
                    |[(-> & -> & -> & -> & -> & ->)|(-> & -> & -> & -> & -> & ->)]]]].
  all: split; [exists p1; put_tr MU WM|].
  all: split; [first [exact NEW| put_tr MU WM]|].
  all: split; [first [exact NEW| put_tr MU WM]|].
  all: split; [first [exact NEW| put_tr MU WM]|].
  all: split; [first [exact NEW| put_tr MU WM]|].
  all: split; [exists p4; put_tr MU WM|].
  all: split; [first [exact NEW| put_tr MU WM]|].
  all: do 8 (split; [put_tr MU WM|]).
  all: split; [exists jb; exact TRB| exact TRF].
Qed.

(** an allocator block (ablk: low [img_hi, KLS) or high [HIGHMEM_LO, ATOP)) and the shadow of any address below 2^47
    (it lies in [SHB, HIGHMEM_LO)) are apart *)
Lemma ablk_sh_apartA : forall {rc : runConstT} lo hi a d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk lo hi ->
  0 <= a -> a + 8 * d <= 2^47 -> 0 <= d -> hi <= SHO a \/ SHO a + d <= lo.
Proof.
  intros rc lo hi a d B A0 A1 D0. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
  destruct B as [(_ & B2)|(B1 & _)]; [left; Z.div_mod_to_equations; lia| right; Z.div_mod_to_equations; lia].
Qed.

(** a byte operand as dsl_choice 256 returns it (11-15 A8_axA choice256_valA, restated:    ) *)
Lemma choice256_valA8 : forall b cc pp, b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val cc pp ->
  Z.of_N (Z.to_N b mod 256) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val cc pp.
Proof.
  intros b cc pp E. rewrite E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range cc pp) as R.
  rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 256) with 256. apply Z.mod_small. lia.
Qed.

Section AU8Ax.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** dsl_zalloc's zeroing; the client image ranges A_sitesA and PenvKeepA read *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** dsl_cstr's copy (A_csiteA) *)
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.

  (** A8_axA ED.2's definitions (as Notations: the statements stay closed over the Section names) and its lemmas
      (Lets, with their discharged Section arguments:                 over the About of every constant) *)
  Local Notation ax8A := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A rc librep hp AI glob_shzA).
  Local Notation kstepA := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.kstepA rc AI).
  Let presFA_armA_of_VA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.presFA_armA_of_VA rc AI.
  Let hdr_factsA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.hdr_factsA rc AI.
  Let pre_blkA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.pre_blkA rc AI.
  Let ax8A_flag := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_flag rc librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
  Let ax8A_wr := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_wr rc librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF.
  Let ax8A_u32 := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_u32 rc librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
  Let ax8A_u8c := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_u8c rc librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
  Let nkeep_rdA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeep_rdA rc AI.
  Let mfA_prstep := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_prstep.
  Let mfA_trans := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_trans.
  Let take_factsA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.take_factsA rc librep hp AI glob_shzA.
  Let pre_apartA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.pre_apartA rc AI.
  Let ax8A_za := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_za rc RESV librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF MSETF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV LAWS.
  Let ax8A_mc := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_mc rc librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF AMC.
  Let ax8A_wrW := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_wrW rc librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA GS_FRAME ACI_FILE ACI_BUF.
  Let ax8A_cs := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_cs rc RESV librep hp AI glob_shzA LR_FRAME LR_VM LR_ARENA MSETF AMC ACI_GOTSTD ACI_STDC LAWS.
  Let pre_distinctA := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.pre_distinctA rc AI.

  (** an 8-byte store into target_run's real frame at or above ac_sp F (the arm's locals in the scratch words, inside
      winArmA) keeps ax8A (sp = ac_sp F, frame []): A_hnslotA's minvo_hnA / presFA_hnA, librep by LR_FRAME (every
      library address lies below ATOP <= ac_lo F <= hn) *)
  Lemma ax8A_hnA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s (m m' : mem) c pre errv hn,
    actx_siteA F ->
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c pre errv ->
    munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    ac_sp F <= hn -> hn + 8 <= ac_ab F -> (forall a, hn <= a < hn + 8 -> winArmA F a) ->
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m' c pre errv
    /\ presFA AI F (winArmA F) m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeepA pre m m'.
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m m' c pre errv hn AOK AX MU WM MI' H1 H2 HW.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    assert (BLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) -> ab3_addr b + ab3_size b <= ATOP)
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s (pre ++ LA2) LBL b HP Hb)).
    assert (PRS : presFA AI F (winArmA F) m m').
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA; try eassumption. lia.
      - intros a Ha'. destruct Ha' as [Wa|(_ & Ha)]; [unfold winArmA; left; exact Wa| exact (HW a Ha)]. }
    assert (NK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeepA pre m m').
    { intros a (b & Hb & Hr). split; [| intros X; apply WM; exact X]. apply MU.
      destruct (pre_blkA F RNG s pre LA2 LBL m b AOK HP Hb) as (B0 & BB & _).
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
    split; [| split; [exact PRS| exact NK]].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA; eassumption|].
    split; [unfold rw_cells; repeat split; cbn; try lia; intros; cbn in *; lia|].
    split; [exact FSZ|]. split; [exact SPL4|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| exact PRS]|].
    split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact EA|].
    split; [exact MF|]. split; [exact DI|]. split; [exact PWS|].
    split; [| exact ABO2].
    eapply LR_FRAME; [exact LR2| | exact ABO2].
    intros a Ha HA'. split; [| intros X; apply WM; exact X]. apply MU.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I]. intros Xa.
    assert (OBL : forall b, In b LBL \/ In b (lib_arenaA LA2) -> In b (ac_lb F ++ (pre ++ LA2) ++ LBL)).
    { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
      apply in_or_app; right. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
    destruct HA' as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
    - pose proof (BLK b (OBL b (or_introl Hb))) as BB. lia.
    - pose proof (BLK b (OBL b (or_intror Hb))) as BB. lia.
    - unfold A_DSLC_LO, A_DSLC_HI in Hd. first [lia | (cbn in Hd; lia)].
    - assert (Hb' : exists b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply OBL; [left| right]; exact Hb. }
      destruct Hb' as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F (pre ++ LA2) LBL m b HP Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band a' ltac:(lia)) as (_ & SB). unfold HIGHMEM_LO in *. lia.
  Qed.

  (** the bundle's geometry from the arm's context (as ArmTopKitA.pscratchA_presF reads it: target_run's fake frame is an
      ablk below ATOP, the real frame above it) *)
  Lemma geo8A_ofA : forall F, actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 -> geo8A F.
  Proof.
    intros F AS S1 L47.
    pose proof AS as (A32 & ALO & ALS & _ & _ & FR32 & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FK.
    unfold A_V_OFF, A_V_SIZE in VSZ. unfold ARM_STACK_A in ALS.
    assert (IH0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (F0 : 0 <= ac_fr F) by lia.
    assert (FT : ac_fr F + 480 <= ATOP) by (unfold HIGHMEM_LO in *; lia).
    unfold geo8A. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
    split; [lia|]. split; [rewrite S1; clear - A32; Z.div_mod_to_equations; lia|]. split; [exact L47|].
    split; [clear - S1 ALO ALS AL; Z.div_mod_to_equations; lia|].
    split; [exact F0|]. split; [lia|].
    clear - S1 ALO ALS AL F0 FT. Z.div_mod_to_equations. lia.
  Qed.

  (** the bundle across a call: the call keeps every client address outside V (presFA over winVA) *)
  Lemma scr8A_presFA : forall F (m m' : mem) sa rw pk hn nn, actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> scr8A F m sa rw pk hn nn -> scr8A F m' sa rw pk hn nn.
  Proof.
    intros F m m' sa rw pk hn nn AS S1 L47 PR SC.
    pose proof (geo8A_ofA F AS S1 L47) as (G0 & G8 & _ & _).
    assert (VB : V_A F + A_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AS).
    pose proof AS as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL.
    assert (CL : forall a, ac_s1 F <= a < ac_s1 F + 536 -> aclientA AI F (winVA F) a)
      by (intros a Ha; unfold aclientA; left; split; [lia| unfold winVA; lia]).
    pose proof SC as (_ & C168 & C232 & C360 & C504 & _ & C528 & _).
    pose proof (pscratchA_of_scr8A F m sa rw pk hn nn G0 ltac:(lia) SC) as PS.
    assert (PS' : pscratchA F m') by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pscratchA_presF; eassumption).
    apply scr8A_ofA; [exact PS'| | | | |];
      (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.rw_cells_presF; [exact PR| eassumption|]);
      intros a Ha; apply CL; cbn [cells_size csize] in Ha; lia.
  Qed.

  (** the header block as the walk's hblk8 needs it *)
  Lemma hblk8_ofA : forall F A, geo8A F -> ATOP + 4096 <= ac_s1 F ->
    0 < A + 16 -> A + 96 <= ATOP ->
    (Z.shiftr (A + 16) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 10 <= A + 16
     \/ A + 16 + 80 <= Z.shiftr (A + 16) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) ->
    AU_A08_walkB.hblk8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (A + 16).
  Proof.
    intros F A (G0 & G8 & G47 & _) GT H0 HT HS. pose proof (@ATOP_hi rc) as AH.
    unfold AU_A08_walkB.hblk8. split; [exact H0|]. split; [lia|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
    split; [lia|]. split; [rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [exact HS|]. split; [lia|].
    left. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  (** a new block of the arm (the header) and target_run's fake frame (V's, with the locals band) are apart *)
  Lemma hdr_fk_apartA : forall F RNG s pre LA2 LBL (m : mem) p A n, actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In (p, A, n) pre ->
    A + n <= ac_fr F \/ ac_fr F + 2048 <= A.
  Proof.
    intros F RNG s pre LA2 LBL m p A n AS HP INA.
    pose proof AS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (INA' : In (p, A, n) (ac_lb F ++ (pre ++ LA2) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (In_LBa_l _ _ _ _ INA') (In_LBa_fk _ _ _ _ INF) ltac:(cbv [to_ablock]; discriminate)) as DJ.
    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ. lia.
  Qed.

  (** a store into the header's payload keeps the slots and the scratch bundle *)
  Lemma hdr_store_keepA : forall F RNG s pre LA2 LBL (m0 m m' : mem) p A x n sa rw pk hn nn,
    actx_siteA F -> geo8A F -> ac_s1 F = ac_sp F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m0 -> In (p, A, 96) pre ->
    A + 16 <= x -> x + n <= A + 96 -> 0 <= n ->
    munch [(x, x + n)] m m' -> wmono psegs m m' ->
    pslotsA F m -> scr8A F m sa rw pk hn nn -> pslotsA F m' /\ scr8A F m' sa rw pk hn nn.
  Proof.
    intros F RNG s pre LA2 LBL m0 m m' p A x n sa rw pk hn nn AS G ES1 HP INA X0 X1 N0 MU WM PS SC.
    pose proof G as (G0 & G8 & G47 & GS & GF0 & GF & GFS).
    assert (INA' : In (p, A, 96) (ac_lb F ++ (pre ++ LA2) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F (pre ++ LA2) LBL m0 _ HP INA') as (R1 & R2 & R3).
    cbn [ab3_addr ab3_size fst snd] in R1, R2, R3.
    pose proof (hdr_fk_apartA F RNG s pre LA2 LBL m0 p A 96 AS HP INA) as FKD.
    pose proof (@ATOP_lo rc) as AL. pose proof AS as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ R1) as RL.
    assert (BT : A + 96 <= ATOP)
      by (pose proof R1 as R1'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in R1'; lia).
    pose proof (ablk_sh_apartA _ _ (ac_s1 F) 67 R1 G0 ltac:(lia) ltac:(lia)) as SH1.
    pose proof (ablk_sh_apartA _ _ (ac_fr F) 60 R1 GF0 ltac:(lia) ltac:(lia)) as SHF.
    split.
    - eapply pslotsA_munchA8; [exact PS| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - eapply scr8A_munchA; [exact SC| exact MU| exact WM| exact G0| exact G8| | | |]; cbn [disjoint_from]; split; try exact I; lia.
  Qed.

  (** a call (kstepA: the new blocks keep their bytes, presFA over winVA) keeps the slots, the bundle and the header *)
  Lemma call_keepA : forall F pre (m m' : mem) p A hc sa rw pk hn nn,
    actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 -> kstepA F pre m m' -> In (p, A, 96) pre ->
    0 <= A -> pslotsA F m -> scr8A F m sa rw pk hn nn -> rw_cells psegs m (A + 16) hc -> Z.of_nat (cells_size hc) = 80 ->
    pslotsA F m' /\ scr8A F m' sa rw pk hn nn /\ rw_cells psegs m' (A + 16) hc.
  Proof.
    intros F pre m m' p A hc sa rw pk hn nn AS S1 L47 (NK & PF) INA A0 PS SC HC HS.
    assert (VB : V_A F + A_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AS).
    pose proof AS as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS. pose proof (@ATOP_lo rc) as AL.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_presF; [lia| lia| lia| lia| exact PF| exact PS]|].
    split; [eapply scr8A_presFA; [exact AS| exact S1| exact L47| exact PF| exact SC]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeep_rw_cellsA; [exact NK| exact INA| unfold ab3_addr; cbn; lia| | exact HC].
    rewrite HS. unfold ab3_addr, ab3_size. cbn. lia.
  Qed.

  (** back from dsl_zalloc(V, 80) with h = A + 16 (11-15 a8A_txA on the AU walk): au8_z1 (h <> 0 ; s6 := h ;
      dsl_flag(V)), ax8A_flag, au8_f1 (the alignment and shadow checks not taken ; h->text = text ; dsl_u32(V)) *)
  Lemma a8U_txA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c p A pre0 errv sa rw pk hn nn
      {B} (k : bool -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c ((p, A, 96) :: pre0) errv ->
    actx_siteA F -> fpA F RNG -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> scr8A F m sa rw pk hn nn -> 0 <= K -> (4 <= length LA2)%nat ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells 0 0 0 0 0 0 0 0 0) ->
    (forall (m' : mem) (c' : vmc) (x5' x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) s m' c'
         ((p, A, 96) :: pre0) errv ->
       pslotsA F m' -> scr8A F m' sa rw pk hn nn ->
       rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells
                                     (Z.b2z (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))) 0 0 0 0 0 0 0 0) ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))) s Q
         (MS (mkR (wz AU_A08_walkA.P8_RET_U32) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5' x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
                  x11' x12' x13' x14' x15' x16' x17'
                  x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x21 (wz (A + 16)) x23 x24 x25 (wz (V_A F))
                  x27 x28 x29 x30 x31)
             FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u32) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag k d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (A + 16)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz AU_A08_walkA.P8_RET_Z1) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre0 errv sa rw pk hn nn B k Q FR fc
           x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP ES1 STOP S47 PS SC K0 L4 NP HC KT.
    pose proof (geo8A_ofA F AOK ES1 S47) as G.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP.
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    destruct (hdr_factsA F RNG s _ LA2 LBL m p A HP INH) as (H0 & HT & H16 & HS & HR & HRS & HSZ).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & _).
    pose proof (mfa_prog _ _ _ MF) as EPG.
    (* ==== back from dsl_zalloc: h <> 0 ; s6 := h ; dsl_flag(V) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkB.au8_z1 FR fc _ RNG m (V_A F) (A + 16)); [lia| intros X; exfalso; lia|].
    intros _.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply (ax8A_flag F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c _ errv _ k Q FR fc (wz AU_A08_walkA.P8_RET_F1));
      [exact AX| exact AOK| exact FP| rewrite EPG; exact NP| exact K0| lia|].
    intros m1 x1' x5' x11' x12' x13' x14' x15' x16' x17' AX1 [NK1 PF1].
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_F1)
      by (unfold AU_A08_walkA.P8_RET_F1; lia).
    (* the header cells, the slots and the header's facts at m1 *)
    assert (HC1 : rw_cells psegs m1 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells 0 0 0 0 0 0 0 0 0)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeep_rw_cellsA; [exact NK1| exact INH| unfold ab3_addr; cbn; lia| | exact HC].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size. unfold ab3_addr, ab3_size. cbn. lia. }
    assert (VB : V_A F + A_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AOK).
    assert (PS1 : pslotsA F m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_presF; [lia| lia| lia| lia| exact PF1| exact PS]. }
    pose proof (scr8A_presFA F m m1 _ _ _ _ _ AOK ES1 S47 PF1 SC) as SC1.
    pose proof AX1 as (MO1 & _). pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP1.
    destruct (hdr_factsA F RNG s _ LA2 LBL m1 p A HP1 INH) as (_ & _ & _ & _ & _ & _ & HSZ1).
    (* ==== h->text = text ; dsl_u32(V) ==== *)
    set (text := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) in *.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells 0 0 0 0 0 0 0 0 0)
      with ([] ++ C4 (wz 0) :: skipn 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells 0 0 0 0 0 0 0 0 0)) in HC1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m1 (A + 16) [] (C4 (wz 0)) _ HC1) as C0.
    replace (A + 16 + Z.of_nat (cells_size [])) with (A + 16) in C0 by (cbn; lia).
    pose proof (HSZ1 0 ltac:(lia)) as SZ0. rewrite Z.add_0_r in SZ0.
    pose proof (HR 0 4 ltac:(lia) ltac:(lia) ltac:(lia)) as R0. rewrite Z.add_0_r in R0.
    pose proof (HRS 0 ltac:(lia)) as RS0. rewrite Z.add_0_r in RS0.
    pose proof (slot_shoffA F m1 PS1) as C392.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkB.au8_f1 FR fc _ RNG m1 (ac_s1 F) (V_A F) (A + 16)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (Z.b2z text) (wz 0));
      [lia| lia| lia| lia| clear - H16; Z.div_mod_to_equations; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; lia
      | clear - HT AH; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; rewrite Z.shiftr_div_pow2 by lia;
        Z.div_mod_to_equations; lia
      | exact (b2z_rng64A text)| exact MI1| exact C392
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | exact C0| exact R0| exact SZ0| exact RS0|].
    intros m2 y11 y12 MU2 WM2 MI2 C0'.
    pose proof (ax8A_wr F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s m1 m2 _ _ errv (p, A, 96) (A + 16) 4 AX1 AOK L4 INH
                  ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) MU2 WM2 MI2) as AX2.
    assert (HC2 : rw_cells psegs m2 (A + 16)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0)
        with ([] ++ C4 (wz (Z.b2z text)) :: skipn 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells 0 0 0 0 0 0 0 0 0)).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putA; [exact HC1| | exact WM2| | reflexivity].
      - replace (A + 16 + Z.of_nat (cells_size [])) with (A + 16) by (cbn; lia).
        replace (A + 16 + Z.of_nat (csize (C4 (wz 0)))) with (A + 16 + 4) by (cbn; lia). exact MU2.
      - replace (A + 16 + Z.of_nat (cells_size [])) with (A + 16) by (cbn; lia). exact C0'. }
    destruct (hdr_store_keepA F RNG s _ LA2 LBL m m1 m2 p A (A + 16) 4 sa rw pk hn nn AOK G ES1 HP INH
                ltac:(lia) ltac:(lia) ltac:(lia) MU2 WM2 PS1 SC1) as (PS2 & SC2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply KT; [exact AX2| exact PS2| exact SC2| exact HC2].
  Qed.
  (** time = dsl_u32 ; h->time ; os = dsl_choice 256 (a dsl_u8 call) ; h->os ; xf = dsl_choice 256 ; the rewound flag
      (s3) to SB+232 and h->xflags ; up to the hcrc flag's call (11-15 a8A_tmA on the AU walk: au8_t32, au8_os, au8_xf) *)
  Lemma a8U_tmA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c p A pre0 errv (tx : Z) sa rw pk hn nn
      {B} (k : Z -> N -> N -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c ((p, A, 96) :: pre0) errv ->
    actx_siteA F -> fpA F RNG -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> scr8A F m sa rw pk hn nn -> 0 <= K -> (4 <= length LA2)%nat ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx 0 0 0 0 0 0 0 0) ->
    (forall (m' : mem) (c' : vmc) (x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K
         (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
            (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)))))) s m' c' ((p, A, 96) :: pre0) errv ->
       pslotsA F m' -> scr8A F m' sa x19 pk hn nn ->
       rw_cells psegs m' (A + 16)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d))
            (Z.of_N (Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
               (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)))))) mod 256))
            (Z.of_N (Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
               (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)))) mod 256)) 0 0 0 0 0) ->
       0 <= fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d) < 2^32 ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d))
                      (Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
                         (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)))) mod 256)%N
                      (Z.to_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
                         (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)))))) mod 256)%N
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
                         (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d))))))) s Q
         (MS (mkR (wz AU_A08_walkA.P8_RET_F2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
                  x11' x12' x13' x14' x15' x16' x17' x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x21
                  (wz (A + 16)) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 (fun time =>
                   bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 256) (fun os =>
                   bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 256) (fun xf => k time os xf))) d) s Q
      (MS (mkR (wz AU_A08_walkA.P8_RET_U32) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
               x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x21
               (wz (A + 16)) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u32) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre0 errv tx sa rw pk hn nn B k Q FR fc
           x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP ES1 STOP S47 PS SC K0 L4 NP HC KH.
    pose proof (geo8A_ofA F AOK ES1 S47) as G.
    pose proof AX as (MO & _ & _ & _ & _ & _ & _ & _ & _ & MF & _).
    pose proof (mfa_prog _ _ _ MF) as EPG.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP.
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    destruct (hdr_factsA F RNG s _ LA2 LBL m p A HP INH) as (H0 & HT & H16 & HS & HR & HRS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & _).
    assert (HB : AU_A08_walkB.hblk8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (A + 16))
      by (apply hblk8_ofA; [exact G| lia| exact H0| exact HT| exact HS]).
    assert (HCS : forall a b c d e f g h i, Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells a b c d e f g h i)) = 80)
      by (intros; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size).
    assert (U8R : forall cc pp, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val cc pp < 2^64)
      by (intros cc pp; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range cc pp); lia).
    (* ==== time = dsl_u32(V) ==== *)
    eapply (ax8A_u32 F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c _ errv _ _ Q FR fc (wz AU_A08_walkA.P8_RET_U32));
      [exact AX| exact AOK| exact FP| rewrite EPG; exact NP| exact K0| lia|].
    intros m1 x1' x11a x12a x13a x14a x15a x16a x17a AX1 KS1 UR. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_U32) by (unfold AU_A08_walkA.P8_RET_U32; lia).
    destruct (call_keepA F _ m m1 p A _ sa rw pk hn nn AOK ES1 S47 KS1 INH ltac:(lia) PS SC HC (HCS _ _ _ _ _ _ _ _ _)) as (PS1 & SC1 & HC1).
    pose proof AX1 as (MO1 & _ & _ & _ & _ & _ & _ & _ & _ & MF1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP1.
    destruct (hdr_factsA F RNG s _ LA2 LBL m1 p A HP1 INH) as (_ & _ & _ & _ & _ & _ & HSZ1).
    set (tm := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.u32f d)) in *.
    (* ==== h->time = time ; dsl_u8(V) ==== *)
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx 0 0 0 0 0 0 0 0)
      with ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA] ++ C8 (wz 0)
            :: skipn 3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx 0 0 0 0 0 0 0 0)) in HC1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m1 (A + 16) _ (C8 (wz 0)) _ HC1) as C8c.
    cbn [cells_size csize Nat.add] in C8c. replace (A + 16 + Z.of_nat 8) with (A + 16 + 8) in C8c by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkB.au8_t32 FR fc _ RNG m1 (ac_s1 F) (V_A F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB tm (wz 0));
      [lia| lia| exact HB| lia| exact MI1| exact C8c| apply HR; lia| apply HSZ1; lia| apply HRS; lia|].
    intros m2 y11 y12 MU2 WM2 MI2 C8'.
    assert (MU2' : munch [(A + 16 + 8, A + 16 + 8 + 8)] m1 m2) by (replace (A + 16 + 8 + 8) with (A + 16 + 16) by lia; exact MU2).
    pose proof (ax8A_wr F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s m1 m2 _ _ errv (p, A, 96) (A + 16 + 8) 8 AX1 AOK L4 INH
                  ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) MU2' WM2 MI2) as AX2.
    assert (HC2 : rw_cells psegs m2 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 0 0 0 0 0 0)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 0 0 0 0 0 0)
        with ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA] ++ C8 (wz tm)
              :: skipn 3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx 0 0 0 0 0 0 0 0)).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putA; [exact HC1| | exact WM2| | reflexivity].
      - cbn [cells_size csize Nat.add]. replace (A + 16 + Z.of_nat 8 + Z.of_nat 8) with (A + 16 + 8 + 8) by lia.
        replace (A + 16 + Z.of_nat 8) with (A + 16 + 8) by lia. exact MU2'.
      - cbn [cells_size csize Nat.add]. replace (A + 16 + Z.of_nat 8) with (A + 16 + 8) by lia. exact C8'. }
    destruct (hdr_store_keepA F RNG s _ LA2 LBL m m1 m2 p A (A + 16 + 8) 8 sa rw pk hn nn AOK G ES1 HP INH
                ltac:(lia) ltac:(lia) ltac:(lia) MU2' WM2 PS1 SC1) as (PS2 & SC2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    (* ==== os = dsl_choice 256 (a dsl_u8 call) ==== *)
    pose proof AX2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF2 & _).
    eapply (ax8A_u8c F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s m2 _ _ errv 256%N _ _ Q FR fc (wz AU_A08_walkA.P8_RET_U8A));
      [exact AX2| exact AOK| exact FP| rewrite (mfa_prog _ _ _ MF2); exact NP| exact K0| lia| lia|].
    intros m3 x1b x11b x12b x13b x14b x15b AX3 KS3 UV3. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_U8A) by (unfold AU_A08_walkA.P8_RET_U8A; lia).
    destruct (call_keepA F _ m2 m3 p A _ sa rw pk hn nn AOK ES1 S47 KS3 INH ltac:(lia) PS2 SC2 HC2 (HCS _ _ _ _ _ _ _ _ _)) as (PS3 & SC3 & HC3).
    pose proof AX3 as (MO3 & _). pose proof MO3 as (_ & _ & _ & _ & _ & HP3 & _).
    pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI3 & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP3.
    destruct (hdr_factsA F RNG s _ LA2 LBL m3 p A HP3 INH) as (_ & _ & _ & _ & _ & _ & HSZ3).
    (* ==== h->os = os ; dsl_u8(V) ==== *)
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 0 0 0 0 0 0)
      with ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA; C8 (wz tm); C4 (wz 0)] ++ C4 (wz 0)
            :: skipn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 0 0 0 0 0 0)) in HC3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m3 (A + 16) _ (C4 (wz 0)) _ HC3) as C20.
    cbn [cells_size csize Nat.add] in C20. replace (A + 16 + Z.of_nat 20) with (A + 16 + 20) in C20 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkB.au8_os FR fc _ RNG m3 (ac_s1 F) (V_A F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB _ (wz 0));
      [lia| lia| exact HB| apply U8R| exact MI3| exact C20| apply HR; lia| apply HSZ3; lia| apply HRS; lia|].
    intros m4 y11b y12b MU4 WM4 MI4 C20'.
    assert (MU4' : munch [(A + 16 + 20, A + 16 + 20 + 4)] m3 m4) by (replace (A + 16 + 20 + 4) with (A + 16 + 24) by lia; exact MU4).
    pose proof (ax8A_wr F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s m3 m4 _ _ errv (p, A, 96) (A + 16 + 20) 4 AX3 AOK L4 INH
                  ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) MU4' WM4 MI4) as AX4.
    lazymatch type of C20' with rw_cells _ _ _ [C4 (Z_to_bv 64 ?v)] => set (osv := v) in * end.
    assert (HC4 : rw_cells psegs m4 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0)
        with ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA; C8 (wz tm); C4 (wz 0)] ++ C4 (wz osv)
              :: skipn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 0 0 0 0 0 0)).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putA; [exact HC3| | exact WM4| | reflexivity].
      - cbn [cells_size csize Nat.add]. replace (A + 16 + Z.of_nat 20 + Z.of_nat 4) with (A + 16 + 20 + 4) by lia.
        replace (A + 16 + Z.of_nat 20) with (A + 16 + 20) by lia. exact MU4'.
      - cbn [cells_size csize Nat.add]. replace (A + 16 + Z.of_nat 20) with (A + 16 + 20) by lia. exact C20'. }
    destruct (hdr_store_keepA F RNG s _ LA2 LBL m m3 m4 p A (A + 16 + 20) 4 sa rw pk hn nn AOK G ES1 HP INH
                ltac:(lia) ltac:(lia) ltac:(lia) MU4' WM4 PS3 SC3) as (PS4 & SC4).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    (* ==== xf = dsl_choice 256 (a dsl_u8 call) ==== *)
    pose proof AX4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF4 & _).
    eapply (ax8A_u8c F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s m4 _ _ errv 256%N _ _ Q FR fc (wz AU_A08_walkA.P8_RET_U8B));
      [exact AX4| exact AOK| exact FP| rewrite (mfa_prog _ _ _ MF4); exact NP| exact K0| lia| lia|].
    intros m5 x1c x11c x12c x13c x14c x15c AX5 KS5 UV5. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_U8B) by (unfold AU_A08_walkA.P8_RET_U8B; lia).
    destruct (call_keepA F _ m4 m5 p A _ sa rw pk hn nn AOK ES1 S47 KS5 INH ltac:(lia) PS4 SC4 HC4 (HCS _ _ _ _ _ _ _ _ _)) as (PS5 & SC5 & HC5).
    pose proof AX5 as (MO5 & _). pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _).
    pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5 & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP5.
    destruct (hdr_factsA F RNG s _ LA2 LBL m5 p A HP5 INH) as (_ & _ & _ & _ & _ & _ & HSZ5).
    (* ==== the rewound flag to SB+232 ; h->xflags = xf ; dsl_flag(V) ==== *)
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0)
      with ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA; C8 (wz tm)] ++ C4 (wz 0)
            :: skipn 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0)) in HC5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m5 (A + 16) _ (C4 (wz 0)) _ HC5) as C16.
    cbn [cells_size csize Nat.add] in C16. replace (A + 16 + Z.of_nat 16) with (A + 16 + 16) in C16 by lia.
    pose proof SC5 as (_ & _ & C232 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkB.au8_xf FR fc _ RNG m5 (ac_s1 F) (V_A F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB _ (wz 0) rw);
      [lia| lia| exact HB| apply U8R| exact MI5| exact C16| apply HR; lia| exact C232
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | apply HSZ5; lia| apply HRS; lia|].
    intros m6 y11c y12c MU6 WM6 MI6 C232' C16'.
    destruct (munch_split2A [(ac_s1 F + 232, ac_s1 F + 240)] [(A + 16 + 16, A + 16 + 20)] m5 m6 MU6 WM6 MI5 MI6)
      as (m55 & MUa & WMa & MIa & MUb & WMb & AG).
    assert (MUa' : munch [(ac_s1 F + 232, ac_s1 F + 232 + 8)] m5 m55) by (replace (ac_s1 F + 232 + 8) with (ac_s1 F + 240) by lia; exact MUa).
    assert (MUb' : munch [(A + 16 + 16, A + 16 + 16 + 4)] m55 m6) by (replace (A + 16 + 16 + 4) with (A + 16 + 20) by lia; exact MUb).
    (* m5 -> m55: the rewound store *)
    destruct (ax8A_hnA F RNG m0 d0 d2 LA2 LBL ps K _ s m5 m55 _ _ errv (ac_s1 F + 232) AOK AX5 MUa' WMa MIa ltac:(lia) ltac:(lia)
                ltac:(intros a Ha; unfold winArmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2; right; right; left; lia))
      as (AX55 & _ & _).
    assert (C232a : rw_cells psegs m55 (ac_s1 F + 232) [C8 x19]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact C232'|]. intros a Ha.
      cbn [cells_size csize] in Ha. apply AG. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
      cbn [outside]. intros [N _]. apply N. lia. }
    pose proof (scr8A_putA F m5 m55 232 sa rw pk hn nn sa x19 pk hn nn x19 G SC5 MUa' WMa C232a
                  ltac:(right; left; repeat split)) as SC55.
    pose proof (pslotsA_scrA F m5 m55 232 PS5 MUa' WMa ltac:(right; left; lia)) as PS55.
    assert (HC55 : rw_cells psegs m55 (A + 16)
                     ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA; C8 (wz tm)] ++ C4 (wz 0)
                      :: skipn 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0))).
    { eapply rw_cells_transport; [exact HC5| exact MUa'| exact WMa|].
      change ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA; C8 (wz tm)] ++ C4 (wz 0)
              :: skipn 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0))
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0).
      rewrite HCS. cbn [disjoint_from]. split; [lia| exact I]. }
    (* m55 -> m6: h->xflags *)
    pose proof (ax8A_wr F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s m55 m6 _ _ errv (p, A, 96) (A + 16 + 16) 4 AX55 AOK L4 INH
                  ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) MUb' WMb MI6) as AX6.
    lazymatch type of C16' with rw_cells _ _ _ [C4 (Z_to_bv 64 ?v)] => set (xfv := v) in * end.
    assert (HC6 : rw_cells psegs m6 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xfv osv 0 0 0 0 0)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xfv osv 0 0 0 0 0)
        with ([C4 (wz tx); CB 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.z4bA; C8 (wz tm)] ++ C4 (wz xfv)
              :: skipn 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm 0 osv 0 0 0 0 0)).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putA; [exact HC55| | exact WMb| | reflexivity].
      - cbn [cells_size csize Nat.add]. replace (A + 16 + Z.of_nat 16 + Z.of_nat 4) with (A + 16 + 16 + 4) by lia.
        replace (A + 16 + Z.of_nat 16) with (A + 16 + 16) by lia. exact MUb'.
      - cbn [cells_size csize Nat.add]. replace (A + 16 + Z.of_nat 16) with (A + 16 + 16) by lia. exact C16'. }
    destruct (hdr_store_keepA F RNG s _ LA2 LBL m m55 m6 p A (A + 16 + 16) 4 sa x19 pk hn nn AOK G ES1 HP INH
                ltac:(lia) ltac:(lia) ltac:(lia) MUb' WMb PS55 SC55) as (PS6 & SC6).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply KH; [exact AX6| exact PS6| exact SC6| | exact UR].
    rewrite (choice256_valA8 _ _ _ UV3), (choice256_valA8 _ _ _ UV5). exact HC6.
  Qed.

  (** hcrc = dsl_flag ; h + 68's shadow address to SB+168 and h->hcrc = hcrc ; up to the extra field's flag call (11-15
      a8A_hcA on the AU walk: ax8A_flag, au8_hc) *)
  Lemma a8U_hcA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c p A pre0 errv (tx tm xf os : Z) sa rw pk hn nn
      {B} (k : bool -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c ((p, A, 96) :: pre0) errv ->
    actx_siteA F -> fpA F RNG -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> scr8A F m sa rw pk hn nn -> 0 <= K -> (4 <= length LA2)%nat ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0) ->
    (forall (m' : mem) (c' : vmc) (x5' x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) s m' c'
         ((p, A, 96) :: pre0) errv ->
       pslotsA F m' ->
       scr8A F m' (wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) rw pk hn nn ->
       rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0
                                     (Z.b2z (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)))) ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d))) s Q
         (MS (mkR (wz AU_A08_walkA.P8_RET_F3) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5' x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
                  x11' x12' x13' x14' x15' x16' x17' x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                  (wz (A + 16 + 68)) (wz (A + 16)) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_flag) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag k d) s Q
      (MS (mkR (wz AU_A08_walkA.P8_RET_F2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
               x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x21
               (wz (A + 16)) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_flag) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre0 errv tx tm xf os sa rw pk hn nn B k Q FR fc
           x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP ES1 STOP S47 PS SC K0 L4 NP HC KH.
    pose proof (geo8A_ofA F AOK ES1 S47) as G.
    pose proof AX as (MO & _ & _ & _ & _ & _ & _ & _ & _ & MF & _).
    pose proof (mfa_prog _ _ _ MF) as EPG.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP.
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    destruct (hdr_factsA F RNG s _ LA2 LBL m p A HP INH) as (H0 & HT & H16 & HS & HR & HRS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & _).
    assert (HB : AU_A08_walkB.hblk8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (A + 16))
      by (apply hblk8_ofA; [exact G| lia| exact H0| exact HT| exact HS]).
    assert (HCS : forall a b c d e f g h i, Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells a b c d e f g h i)) = 80)
      by (intros; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size).
    (* ==== hcrc = dsl_flag(V) ==== *)
    eapply (ax8A_flag F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c _ errv _ k Q FR fc (wz AU_A08_walkA.P8_RET_F2));
      [exact AX| exact AOK| exact FP| rewrite EPG; exact NP| exact K0| lia|].
    intros m1 x1' x5' x11a x12a x13a x14a x15a x16a x17a AX1 KS1.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_F2) by (unfold AU_A08_walkA.P8_RET_F2; lia).
    destruct (call_keepA F _ m m1 p A _ sa rw pk hn nn AOK ES1 S47 KS1 INH ltac:(lia) PS SC HC (HCS _ _ _ _ _ _ _ _ _)) as (PS1 & SC1 & HC1).
    pose proof AX1 as (MO1 & _). pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP1.
    destruct (hdr_factsA F RNG s _ LA2 LBL m1 p A HP1 INH) as (_ & _ & _ & _ & _ & _ & HSZ1).
    set (hcb := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) in *.
    (* ==== h + 68's shadow address to SB+168 ; h->hcrc = hcrc ; dsl_flag(V) ==== *)
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0)
      with (firstn 13 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0) ++ C4 (wz 0)
            :: skipn 14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0)) in HC1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m1 (A + 16) _ (C4 (wz 0)) _ HC1) as C68.
    assert (S68 : Z.of_nat (cells_size (firstn 13 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0))) = 68)
      by reflexivity.
    rewrite S68 in C68.
    pose proof SC1 as (_ & C168 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkB.au8_hc FR fc _ RNG m1 (ac_s1 F) (V_A F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
              (Z.b2z hcb) (wz 0) sa);
      [lia| lia| exact HB| exact (b2z_rng64A hcb)| exact MI1| exact C68| apply HR; lia| exact C168
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | apply HSZ1; lia| apply HRS; lia|].
    intros m2 y11 MU2 WM2 MI2 C168' C68'.
    destruct (munch_split2A [(ac_s1 F + 168, ac_s1 F + 176)] [(A + 16 + 68, A + 16 + 72)] m1 m2 MU2 WM2 MI1 MI2)
      as (m15 & MUa & WMa & MIa & MUb & WMb & AG).
    assert (MUa' : munch [(ac_s1 F + 168, ac_s1 F + 168 + 8)] m1 m15) by (replace (ac_s1 F + 168 + 8) with (ac_s1 F + 176) by lia; exact MUa).
    assert (MUb' : munch [(A + 16 + 68, A + 16 + 68 + 4)] m15 m2) by (replace (A + 16 + 68 + 4) with (A + 16 + 72) by lia; exact MUb).
    (* m1 -> m15: the shadow address store *)
    destruct (ax8A_hnA F RNG m0 d0 d2 LA2 LBL ps K _ s m1 m15 _ _ errv (ac_s1 F + 168) AOK AX1 MUa' WMa MIa ltac:(lia) ltac:(lia)
                ltac:(intros a Ha; unfold winArmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1; right; left; lia))
      as (AX15 & _ & _).
    set (shv := wz (Z.shiftr (A + 16 + 68) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) in *.
    assert (C168a : rw_cells psegs m15 (ac_s1 F + 168) [C8 shv]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact C168'|]. intros a Ha.
      cbn [cells_size csize] in Ha. apply AG. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
      cbn [outside]. intros [N _]. apply N. lia. }
    pose proof (scr8A_putA F m1 m15 168 sa rw pk hn nn shv rw pk hn nn shv G SC1 MUa' WMa C168a
                  ltac:(left; repeat split)) as SC15.
    pose proof (pslotsA_scrA F m1 m15 168 PS1 MUa' WMa ltac:(left; lia)) as PS15.
    assert (HC15 : rw_cells psegs m15 (A + 16)
                     (firstn 13 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0) ++ C4 (wz 0)
                      :: skipn 14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0))).
    { eapply rw_cells_transport; [exact HC1| exact MUa'| exact WMa|].
      change (firstn 13 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0) ++ C4 (wz 0)
              :: skipn 14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0))
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0).
      rewrite HCS. cbn [disjoint_from]. split; [lia| exact I]. }
    (* m15 -> m2: h->hcrc *)
    pose proof (ax8A_wr F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s m15 m2 _ _ errv (p, A, 96) (A + 16 + 68) 4 AX15 AOK L4 INH
                  ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) MUb' WMb MI2) as AX2.
    assert (HC2 : rw_cells psegs m2 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 (Z.b2z hcb))).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 (Z.b2z hcb))
        with (firstn 13 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0) ++ C4 (wz (Z.b2z hcb))
              :: skipn 14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 0)).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putA; [exact HC15| | exact WMb| | reflexivity].
      - rewrite S68. cbn [csize]. replace (A + 16 + 68 + Z.of_nat 4) with (A + 16 + 68 + 4) by lia. exact MUb'.
      - rewrite S68. exact C68'. }
    destruct (hdr_store_keepA F RNG s _ LA2 LBL m m15 m2 p A (A + 16 + 68) 4 shv rw pk hn nn AOK G ES1 HP INH
                ltac:(lia) ltac:(lia) ltac:(lia) MUb' WMb PS15 SC15) as (PS2 & SC2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply KH; [exact AX2| exact PS2| exact SC2| exact HC2].
  Qed.

  (** dsl_take(V, 256, &n) with &n one of target_run's scratch words (SB+528, above ac_sp F): A8_axA's ax8A_take with the
      out word in the scratch, not in the arm's frame. The site's write set [V's pc word; &n; the stack below sp] is taken in
      two steps: the &n store (ax8A_hnA, the bundle's scr8A_putA) and the call's close as ax8A_take's (V and the stack) *)
  Lemma ax8A_takeS : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c pre errv sa rw pk hn nn
      {B} (k : list Z -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c pre errv ->
    actx_siteA F -> fpA F RNG -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    0 < zlength (d_prog d) -> 0 <= K -> pslotsA F m -> scr8A F m sa rw pk hn nn ->
    (forall (m' : mem) (x1' x11' x12' x13' x14' x15' x16' x17' : word),
       ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) s m'
         (take_vmc c (to_bytes (d_prog d)) 256) pre errv ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeepA pre m m' -> pslotsA F m' ->
       scr8A F m' sa rw pk hn (wz (take_w c (to_bytes (d_prog d)) 256)) ->
       to_bytes (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d))
         = fst (take_src c (to_bytes (d_prog d)) 256) ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d))
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d))) s Q
         (MS (mkR x1' (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c (to_bytes (d_prog d))))
                  x11' x12' x13' x14' x15' x16' x17' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 256) k d) s Q
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz 256) (wz (ac_s1 F + 528)) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.A_DSL_TAKE) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c pre errv sa rw pk hn nn B k Q FR fc
           ra x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP ES1 STOP S47 PLP K0 PS SC KC.
    pose proof (geo8A_ofA F AOK ES1 S47) as G. pose proof G as (G0 & G8 & _).
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof STK as STL.
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)); exists (pre ++ LA2), LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F (pre ++ LA2) LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL)
      as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    (* the out word (SB+528) and its shadow, from the bundle *)
    pose proof SC as (_ & _ & _ & _ & _ & _ & OC & _ & _ & _ & _ & _ & _ & SZ4 & _).
    assert (SZO : shz0 psegs m (ac_s1 F + 528) 8).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact SZ4]. }
    (* ==== the model: dsl_take's run ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 256)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256));
      [intros st0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_take_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.take_sim hp (ac_pay F) (ac_cfg F) 256 d c REL WF ltac:(lia))
      as (TB & REL1 & WF1 & K1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeD_prstep 256 d) as PS1.
    change (Z.of_N 256) with 256 in TB, REL1. unfold take_src in REL1. cbn [snd] in REL1.
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv d _ PS1 PCFE DI) as DI1.
    pose proof (mfA_prstep d _ PS1 PCFE) as MF1.
    destruct K1 as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    (* ==== the machine: dsl_take (A_take.dsl_take_specA), &n = SB+528 ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.dsl_take_specA RNG (ac_sp F) (V_A F) (ac_s1 F + 528) c (to_bytes (d_prog d)) 256
                (ac_lo F) nn m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | lia | exact OC | clear - G8; Z.div_mod_to_equations; lia
        | right; unfold VSIZE in *; lia | right; lia | right; rewrite E1, E2; lia | exact STL | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0 | exact SZP0 | exact SZO
        | exact RV0 | exact RP0 | unfold amem_rng, HIGHMEM_LO; right; lia | exact VIM0 | lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub;
            [exact FSTKS| rewrite !shadow_of_div; unfold SHB; clear - ALS ALO ES1; Z.div_mod_to_equations; lia
            | rewrite !shadow_of_div; unfold SHB; clear - STOP; Z.div_mod_to_equations; lia] ]. }
    intros ms' POST.
    destruct POST as (x1' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & m' & -> & MU & WM & MI' & V' & PB' & ST'
                      & OC' & SHB' & SZV' & SZP' & SZO').
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    set (c1 := take_vmc c (to_bytes (d_prog d)) 256) in *.
    set (len := take_w c (to_bytes (d_prog d)) 256) in *.
    (* the write set, the out word first *)
    assert (MUr : munch ([(ac_s1 F + 528, ac_s1 F + 528 + 8)] ++ [(V_A F + 16, V_A F + 24); (ac_sp F - 64, ac_sp F)]) m m').
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [app outside] in *. tauto. }
    destruct (munch_split2A _ _ m m' MUr WM MI MI') as (m1 & MUa & WMa & MIa & MUb & WMb & AG).
    (* ==== m -> m1: the out word ==== *)
    destruct (ax8A_hnA F RNG m0 d0 d2 LA2 LBL ps K d s m m1 c pre errv (ac_s1 F + 528) AOK AX MUa WMa MIa ltac:(lia) ltac:(lia)
                ltac:(intros a Ha; unfold winArmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; right; right; right; right; left; lia))
      as (AX1 & _ & NKa).
    assert (OC1 : rw_cells psegs m1 (ac_s1 F + 528) [C8 (wz len)]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact OC'|]. intros a Ha.
      cbn [cells_size csize] in Ha. apply AG. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
      cbn [outside]. intros [N _]. apply N. lia. }
    pose proof (scr8A_putA F m m1 528 sa rw pk hn nn sa rw pk hn (wz len) (wz len) G SC MUa WMa OC1
                  ltac:(right; right; right; right; repeat split)) as SC1.
    pose proof (pslotsA_scrA F m m1 528 PS MUa WMa ltac:(right; right; right; lia)) as PS1'.
    (* ==== m1 -> m': the call's close (V's pc word, the stack window) ==== *)
    clear V REL WF CH SCR HP LR AEF SO PAY CFG ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 STL MC0 PR0 FRM LR2
          WFC PRE PB SHB0 SZV0 SZP0 RV0 RP0 VIM0 PL0 OC SZO.
    pose proof AX1 as (MO & FRM & _ & _ & PR0 & _ & _ & _ & _ & _ & _ & _ & LR2 & _).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & _ & _ & _ & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    assert (MC0 : MemInvAc librep hp AI glob_shzA F RNG d s m1 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m1 c)); exists (pre ++ LA2), LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA librep hp AI glob_shzA F RNG d s m1 c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof STK as STL.
    set (W0 := [(V_A F + 16, V_A F + 24); (ac_sp F - 64, ac_sp F)]) in MUb.
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)) by exact ST'.
    assert (WA : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (SI : scr_ivsA (pre ++ LA2) []) by (intros iv []).
    assert (NI : nb_ivsA pre []) by (intros iv []).
    assert (VBLK : forall b, In b (ac_lb F ++ (pre ++ LA2) ++ LBL) ->
                   ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ). destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MUb| exact WMb| |];
        subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
    assert (SZS' : stk_shz0 psegs m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MUb|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *. clear - RV ALO ALS AL AH AB47 AAB VT.
      Z.div_mod_to_equations. repeat split; lia. }
    assert (SCR' : scratch_okA m' (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) (pre ++ LA2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MUb| exact WMb| | | | |]; try (subst W0; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia).
      intros b Hb. assert (Hb' : In b (ac_lb F ++ (pre ++ LA2) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (VBLK b Hb') as VB. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m1 b HP Hb') as (R1 & R2 & R3).
      subst W0. cbn [disjoint_from]. unfold A_V_SIZE in *. repeat split; lia. }
    assert (MO' : MemInvAo librep hp AI glob_shzA F RNG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) s m' c1
                    (pre ++ LA2) LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteA.minvo_close_csA
        with (d := d) (m := m1) (W := W0) (S := []) (c := c);
        try eassumption; try reflexivity. }
    assert (PRb : presFA AI F (winVA F) m1 m') by (eapply presF_armA; eassumption).
    assert (VB : V_A F + A_V_SIZE <= ATOP) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AOK).
    apply KC.
    - split; [exact MO'|]. split; [unfold rw_cells; repeat split; cbn; try lia; intros; cbn in *; lia|].
      split; [cbn; lia|]. split; [exact SPL4|].
      split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0|]. apply presFA_armA_of_VA. exact PRb. }
      split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
      split; [rewrite KA; exact EA|].
      split; [replace K with (K + 0) by lia; eapply mfA_trans; [exact MF| exact MF1| lia| lia]|].
      split; [exact DI1|]. split; [exact PWS|].
      split.
      { eapply librep_frameN with (W := W0) (S := []) (pre := pre); try eassumption. }
      exact ABO2.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeep_transA; [exact NKa|].
      eapply nkeep_rdA; [exact AOK| exact HP| exact MUb| exact WMb|].
      subst W0. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
        first [left; unfold VSIZE, A_V_SIZE in *; lia| right; lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_presF; [lia| lia| lia| lia| exact PRb| exact PS1'].
    - eapply scr8A_presFA; [exact AOK| exact ES1| exact S47| exact PRb| exact SC1].
    - exact TB.
  Qed.

  (** the extra field's take and dup (fe <> 0, up to the name's flag): dsl_take(V, 256, SB+528) ; len <= 65536 ;
      e = dsl_zalloc(V, len) ; e == NULL -> the name | len <> 0 -> __asan_memcpy(e, p, len) ; h->extra = e ;
      h->extra_len = len (reloaded from SB+528) ; the name (11-15 a8A_dupA on the AU walk: ax8A_takeS, au8_tk, ax8A_za,
      au8_z2, ax8A_mc, au8_mc; the 11-15 frame words sp+104 / sp+80 are the scratch words SB+528 / SB+360) *)
  Lemma a8U_dupA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c p A pre0 errv (tx tm xf os hc : Z) sa rw hn nn
      {B} (k : option (list Z) -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c ((p, A, 96) :: pre0) errv ->
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> scr8A F m sa rw (wz (A + 16 + 32)) hn nn -> 0 <= K -> (4 <= length LA2)%nat ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc) ->
    (forall (ex : option (list Z)) (d' : DS) (s' : PStateA) RNG' (m' : mem) (c' : vmc) (pre' : list ablk3)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       ax8A F RNG' m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d' s' m' c' pre' errv ->
       pslotsA F m' -> (exists nn', scr8A F m' sa rw (wz (A + 16 + 32)) hn nn') ->
       match ex with
       | None => pre' = (p, A, 96) :: pre0
                 /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)
       | Some l => exists (pe : aptrA) (Ae : Z), pre' = (pe, Ae, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) :: (p, A, 96) :: pre0
                   /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os (Ae + 16)
                                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) 0 0 hc)
                   /\ rw_cells psegs m' (Ae + 16) [CB (length l) (to_bytes l)]
                   /\ Forall (fun v => 0 <= v < 256) l /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l <= 256
       end ->
       implMDA RNG' (k ex d') s' Q
         (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 y19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x21 (wz (A + 16)) x23 x24 y25 (wz (V_A F))
                  x27 y28 y29 y30 y31)
             FR (wz AU_A08_walkC.P8_NMF) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 256)
                              (fun lit => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (amallocD RESV)
                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz lit 0)) k d) s Q
      (MS (mkR (wz AU_A08_walkC.P8_RET_TK) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
               (wz 256) (wz (ac_s1 F + 528)) x13 x14 x15 x16 x17 x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x21
               (wz (A + 16)) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_take) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre0 errv tx tm xf os hc sa rw hn nn B k Q FR fc
           x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP RSV ES1 STOP S47 PS SC K0 L4 NP HC KN.
    pose proof (geo8A_ofA F AOK ES1 S47) as G. pose proof G as (G0 & G8 & _).
    pose proof AX as (MO & _ & _ & _ & _ & _ & _ & _ & _ & MF & _).
    pose proof (mfa_prog _ _ _ MF) as EPG.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & _).
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    set (P := to_bytes (d_prog d)) in *.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP.
    destruct (hdr_factsA F RNG s _ LA2 LBL m p A HP INH) as (H0 & HT & H16 & HS & HR & HRS & _).
    assert (HB : AU_A08_walkB.hblk8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (A + 16))
      by (apply hblk8_ofA; [exact G| lia| exact H0| exact HT| exact HS]).
    assert (HCS : forall a b c d e f g h i, Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells a b c d e f g h i)) = 80)
      by (intros; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size).
    (* the take's pointer is an address (the payload's, or the empty string's past the frame) *)
    assert (TPR : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P < 2^64).
    { pose proof MO as (_ & REL0 & WF0 & _ & _ & _ & _ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _).
      pose proof REL0 as (E1 & E2 & E3 & E4 & E5 & _).
      pose proof (vw_cur _ WF0) as ((PC0 & PC1) & PCFE & FEL).
      pose proof AOK as (_ & _ & _ & _ & _ & _ & INB & _).
      pose proof (blkA_range AI _ _ _ F (((p, A, 96) :: pre0) ++ LA2) LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_bounds (mv_frame_end c) P (mv_pc c) ltac:(lia)) as (_ & UB1 & UB2).
      change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun (mv_frame_end c) P (mv_pc c)))
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_pc c P) in UB1, UB2.
      unfold Prelim.zlength in *.
      destruct (_ <? _); [| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.A_EMPTY_STR]; lia. }
    (* ==== dsl_take(V, 256, SB+528) (ax8A_takeS) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply (ax8A_takeS F RNG m0 d0 d2 LA2 LBL ps K d s m c _ errv sa rw (wz (A + 16 + 32)) hn nn _ _ FR fc (wz AU_A08_walkC.P8_RET_TK));
      [exact AX| exact AOK| exact FP| exact ES1| exact STOP| exact S47| rewrite EPG; exact NP| exact K0| exact PS| exact SC|].
    intros m1 x1' x11' x12' x13' x14' x15' x16' x17' AX1 NK1 PS1 SC1 TB.
    cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_TK) by (unfold AU_A08_walkC.P8_RET_TK; lia).
    destruct (take_factsA F RNG d s m c _ LBL errv MO TB) as (LR & LL & LPOS).
    cbv zeta in LR, LL, LPOS. fold P in LR, LL, LPOS.
    set (lit := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) in *.
    set (d1 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.takeDA 256 d)) in *.
    set (c1 := take_vmc c P 256) in *.
    set (len := take_w c P 256) in *.
    assert (HC1 : rw_cells psegs m1 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeep_rw_cellsA; [exact NK1| exact INH| unfold ab3_addr; cbn; lia| | exact HC].
      rewrite HCS. unfold ab3_addr, ab3_size. cbn. lia. }
    pose proof AX1 as (MO1 & _ & _ & _ & _ & _ & _ & _ & _ & MF1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _).
    pose proof SC1 as (_ & _ & _ & C360 & _ & _ & C528 & _).
    (* ==== au8_tk: len <= 65536 ; s9 := p ; dsl_zalloc(V, len) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkC.au8_tk FR fc _ RNG m1 (ac_s1 F) (V_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P) len);
      [lia| lia| exact TPR| lia| exact MI1| exact C528
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | intros X; exfalso; lia|].
    intros _.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_BUF_MAX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz) with 65536%N. cbv zeta.
    assert (LENF : lengthN lit = Z.to_N len) by (rewrite lengthN_length, LL; lia).
    rewrite LENF.
    replace (65536 <? Z.to_N len)%N with false by (symmetry; apply N.ltb_ge; lia).
    replace (65536 <? Z.to_N len + 0)%N with false by (symmetry; apply N.ltb_ge; lia).
    change (65536 <? 0)%N with false. cbn [orb].
    replace (Z.to_N len + 0)%N with (Z.to_N len) by lia.
    (* ==== e = dsl_zalloc(V, len) (ax8A_za) ==== *)
    eapply (ax8A_za F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d1 s m1 c1 _ errv len _ _ _ FR fc);
      [exact AX1| exact AOK| exact FP| exact RSV| lia| exact K0
      | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; lia
      | clear - A32; Z.div_mod_to_equations; lia|].
    intros ok d3 s3 RNG3 m3 c3 pre3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FPLE3 AX3 KS3 CASE.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_Z2) by (unfold AU_A08_walkC.P8_RET_Z2; lia).
    destruct (call_keepA F _ m1 m3 p A _ sa rw (wz (A + 16 + 32)) hn (wz len) AOK ES1 S47 KS3 INH ltac:(lia) PS1 SC1 HC1 (HCS _ _ _ _ _ _ _ _ _))
      as (PS3 & SC3 & HC3).
    pose proof (ltac:(fpAk FPLE3; exact FP) : fpA F RNG3) as FP3.
    pose proof FP3 as (FSTK3 & _).
    pose proof AX3 as (MO3 & _).
    pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI3 & _).
    destruct ok.
    2: { (* ======== refused: e = NULL -> the name ======== *)
      destruct CASE as (-> & -> & ->).
      eapply (AU_A08_walkC.au8_z2 FR fc _ RNG3 m3 (V_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P) 0 len);
        [exact TPR| lia| lia| | intros X; exfalso; lia| intros X; exfalso; lia].
      intros _.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply KN with (ex := None); [exact FPLE3| exact AX3| exact PS3| exists (wz len); exact SC3| split; [reflexivity| exact HC3]]. }
    (* ======== granted: the extra buffer at Ae + 16 ======== *)
    destruct CASE as (pe & Ae & -> & -> & -> & ZB & BR).
    set (l := map byte_of lit ++ repeatN 0 0).
    assert (EL : length l = Z.to_nat len) by (subst l; rewrite length_app, length_map, repeatN_repeat, repeat_length; cbn [N.to_nat]; lia).
    assert (ZL : zlength l = len) by (unfold zlength; rewrite EL; lia).
    assert (TBl : to_bytes l = to_bytes lit).
    { subst l. unfold to_bytes at 1. rewrite map_app. fold (to_bytes (map byte_of lit)).
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteAC.to_bytes_byte_ofC. rewrite repeatN_repeat. cbn.
      rewrite app_nil_r. reflexivity. }
    pose proof BR as (BK & _ & BT & B16').
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    (* ---- the stores h->extra = e ; h->extra_len = len, then the name, from either path into +0x31fc ---- *)
    assert (KSM : forall (m' : mem) (c' : vmc) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
              ax8A F RNG3 m0 d0 d2 LA2 LBL ps (ac_sp F) [] K (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pe (16 + len)) s3 m' c'
                ((pe, Ae, 16 + len) :: (p, A, 96) :: pre0) errv ->
              pslotsA F m' -> scr8A F m' sa rw (wz (A + 16 + 32)) hn (wz len) ->
              rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc) ->
              rw_cells psegs m' (Ae + 16) [CB (length l) (to_bytes l)] ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG3
                (fun ms => implMDA RNG3 (k (Some l) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pe (16 + len))) s3 Q ms)
                (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                         x18 y19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x21 (wz (A + 16)) x23 x24 (wz (Ae + 16))
                         (wz (V_A F)) x27 y28 y29 y30 y31)
                    FR (wz AU_A08_walkC.P8_RET_MC) fc None m' (seg_rom psegs))).
    { intros m' c' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 AXm PSm SCm HCm BFm.
      pose proof AXm as (MOm & _).
      pose proof MOm as (_ & _ & _ & _ & _ & HPm & _).
      pose proof MOm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & _).
      fold (LBa F (((pe, Ae, 16 + len) :: (p, A, 96) :: pre0) ++ LA2) LBL) in HPm.
      destruct (hdr_factsA F RNG3 s3 _ LA2 LBL m' p A HPm (or_intror (or_introl eq_refl)))
        as (_ & _ & _ & _ & HRm & HRSm & HSZm).
      pose proof SCm as (_ & _ & _ & C360m & _ & _ & C528m & _).
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)
        with (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz 0); C4 (wz 0)]
              ++ skipn 7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)) in HCm.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m' (A + 16)
                    (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)) (C8 (wz 0))
                    ([C4 (wz 0)] ++ skipn 7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)) HCm) as C24.
      change (Z.of_nat (cells_size (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24 in C24.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m' (A + 16)
                    (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz 0)]) (C4 (wz 0))
                    (skipn 7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc))
                    ltac:(rewrite <- app_assoc; exact HCm)) as C32.
      change (Z.of_nat (cells_size (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz 0)]))) with 32 in C32.
      eapply (AU_A08_walkC.au8_mc FR fc _ RNG3 m' (ac_s1 F) (V_A F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                (Ae + 16) len (wz 0) (wz 0));
        [lia| lia| exact HB| lia| lia| exact MIm| exact C360m
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
        | exact C528m| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
        | exact C24| apply HRm; lia| exact C32| apply HRm; lia
        | apply HSZm; lia| apply HRSm; lia| apply HSZm; lia| apply HRSm; lia|].
      intros m5 y10' y11' y13' MU5 WM5 MI5 CE CL.
      set (W5 := [(A + 16 + 24, A + 16 + 32); (A + 16 + 32, A + 16 + 36)]) in MU5.
      pose proof (pre_apartA F RNG3 s3 (pe, Ae, 16 + len) ((p, A, 96) :: pre0) LA2 LBL m' (p, A, 96) HPm (or_introl eq_refl))
        as APT. unfold ab3_addr, ab3_size in APT. cbn [fst snd] in APT.
      assert (AX5 : ax8A F RNG3 m0 d0 d2 LA2 LBL ps (ac_sp F) [] K (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pe (16 + len)) s3 m5 c'
                      ((pe, Ae, 16 + len) :: (p, A, 96) :: pre0) errv).
      { eapply ax8A_wrW with (S := W5); [exact AXm| exact AOK| exact L4| exact MU5| exact WM5| exact MI5| | |
          unfold rw_cells; repeat split; cbn; try lia; intros; cbn in *; lia| reflexivity].
        - subst W5. apply Forall_cons; [right; left; reflexivity|].
          apply Forall_cons; [right; right; left; reflexivity| apply Forall_nil].
        - intros iv Hiv. exists (p, A, 96). split; [right; left; reflexivity|]. subst W5.
          destruct Hiv as [<-|[<-|[]]]; unfold ab3_addr, ab3_size; cbn; lia. }
      assert (HC5 : rw_cells psegs m5 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os (Ae + 16) len 0 0 hc)).
      { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os (Ae + 16) len 0 0 hc)
          with (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz (Ae + 16)); C4 (wz len)]
                ++ skipn 7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putsWA; [exact HCm| exact MU5| exact WM5| | | | reflexivity].
        - change (Z.of_nat (cells_size (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24.
          subst W5. cbn [disjoint_from]. repeat split; try exact I; lia.
        - change (Z.of_nat (cells_size (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24.
          change (Z.of_nat (cells_size [C8 (wz 0); C4 (wz 0)])) with 12.
          change (Z.of_nat (cells_size (skipn 7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 44.
          subst W5. cbn [disjoint_from]. repeat split; try exact I; lia.
        - change (Z.of_nat (cells_size (firstn 5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24.
          apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m5 (A + 16 + 24) [C8 (wz (Ae + 16))] [C4 (wz len)])).
          split; [exact CE|]. change (Z.of_nat (cells_size [C8 (wz (Ae + 16))])) with 8.
          replace (A + 16 + 24 + 8) with (A + 16 + 32) by lia. exact CL. }
      assert (BF5 : rw_cells psegs m5 (Ae + 16) [CB (length l) (to_bytes l)]).
      { eapply rw_cells_transport; [exact BFm| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from cells_size csize].
        rewrite EL. repeat split; try exact I; lia. }
      assert (MU5' : munch [(A + 16 + 24, A + 16 + 24 + 12)] m' m5).
      { eapply munch_weaken; [| exact MU5]. intros x Hx. subst W5. cbn [outside] in *. split; [| split; [| exact I]]; lia. }
      destruct (hdr_store_keepA F RNG3 s3 _ LA2 LBL m' m' m5 p A (A + 16 + 24) 12 sa rw (wz (A + 16 + 32)) hn (wz len) AOK G ES1 HPm
                  (or_intror (or_introl eq_refl)) ltac:(lia) ltac:(lia) ltac:(lia) MU5' WM5 PSm SCm) as (PS5 & SC5).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply KN with (ex := Some l); [exact FPLE3| exact AX5| exact PS5| exists (wz len); exact SC5|].
      exists pe, Ae. rewrite ZL. split; [reflexivity|]. split; [exact HC5|]. split; [exact BF5|].
      split; [| lia]. unfold l. apply Forall_app. split; [apply map_byte_of_bytes|].
      rewrite repeatN_repeat. apply Forall_forall. intros v Hv. apply repeat_spec in Hv. lia. }
    eapply (AU_A08_walkC.au8_z2 FR fc _ RNG3 m3 (V_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_take.take_ptrA c P) (Ae + 16) len);
      [exact TPR| lia| lia| intros X; exfalso; lia| |].
    - (* ---- len = 0: no copy ---- *)
      intros _ L0. eapply KSM; [exact AX3| exact PS3| exact SC3| exact HC3|].
      assert (Elit : length lit = 0%nat) by (rewrite LL; fold len; rewrite L0; reflexivity).
      rewrite EL, TBl. rewrite L0 in ZB. cbn in ZB. destruct lit as [|b0 lit']; [rewrite L0; exact ZB| cbn in Elit; lia].
    - (* ---- len <> 0: __asan_memcpy(e, p, len) (ax8A_mc) ---- *)
      intros _ L1.
      destruct (LPOS ltac:(lia)) as (TP & UP0 & UP1 & RD).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & PAY3 & _).
      pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_fields d1 pe (16 + len))
        as (_ & _ & _ & _ & EP' & _).
      assert (EP3 : d_prog (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 pe (16 + len)) = d_prog d)
        by (rewrite EP', (mfa_prog _ _ _ MF1), EPG; reflexivity).
      rewrite EP3 in PAY3. fold P in PAY3.
      assert (LP : length P = length (d_prog d)) by (subst P; unfold to_bytes; apply length_map).
      rewrite TP.
      eapply (ax8A_mc F RNG3 m0 d0 d2 LA2 LBL ps (ac_sp F) [] K _ s3 m3 c3 pe Ae (16 + len) ((p, A, 96) :: pre0) errv
                _ _ _ FR fc (ac_pay F + u16_pc c P) len (repeat (Z_to_bv 8 0) (Z.to_nat len)) (to_bytes lit));
        [exact AX3| exact AOK| exact FP3| exact L4| lia| lia| unfold to_bytes; rewrite length_map; exact LL
        | | | | exact ZB| lia| unfold ARM_STACK_A; lia| clear - A32; Z.div_mod_to_equations; lia|].
      + cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
      + cbv beta delta [ZIface.zlength Prelim.zlength] in *. lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_rdn psegs m3 (ac_pay F) P (Z.to_nat (u16_pc c P)) (Z.to_nat len) PAY3
                      ltac:(rewrite LP; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)) as RD3.
        rewrite Z2Nat.id in RD3 by lia. rewrite TB. unfold take_src. cbn [fst]. exact RD3.
      + intros m4 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 AX4 NK4 PR4 BQ4.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_MC) by (unfold AU_A08_walkC.P8_RET_MC; lia).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply KSM; [exact AX4| | | |].
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.pslotsA_presF; [lia| lia| lia| | exact PR4| exact PS3].
          eapply Z.le_trans; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA; exact AOK| lia].
        * eapply scr8A_presFA; [exact AOK| exact ES1| exact S47| exact PR4| exact SC3].
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeep_rw_cellsA; [exact NK4| left; reflexivity| unfold ab3_addr; cbn; lia| | exact HC3].
          rewrite HCS. unfold ab3_addr, ab3_size. cbn. lia.
        * rewrite EL, TBl. exact BQ4.
  Qed.

  (** the extra field: fe = dsl_flag ; h+32 parked at SB+360 ; fe == 0 -> the name | the take's length zeroed at SB+528 ;
      a8U_dupA (11-15 a8A_exA on the AU walk: ax8A_flag, au8_exE; the 11-15 frame words sp+80 / sp+104 are the scratch
      words SB+360 / SB+528) *)
  Lemma a8U_exA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c p A pre0 errv (tx tm xf os hc : Z) sa rw pk hn nn
      {B} (k : option (list Z) -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c ((p, A, 96) :: pre0) errv ->
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> scr8A F m sa rw pk hn nn -> 0 <= K -> (4 <= length LA2)%nat ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc) ->
    (forall (ex : option (list Z)) (d' : DS) (s' : PStateA) RNG' (m' : mem) (c' : vmc) (pre' : list ablk3)
            (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y25 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       ax8A F RNG' m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d' s' m' c' pre' errv ->
       pslotsA F m' -> (exists nn', scr8A F m' sa rw (wz (A + 16 + 32)) hn nn') ->
       match ex with
       | None => pre' = (p, A, 96) :: pre0
                 /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)
       | Some l => exists (pe : aptrA) (Ae : Z), pre' = (pe, Ae, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) :: (p, A, 96) :: pre0
                   /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os (Ae + 16)
                                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) 0 0 hc)
                   /\ rw_cells psegs m' (Ae + 16) [CB (length l) (to_bytes l)]
                   /\ Forall (fun v => 0 <= v < 256) l /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l <= 256
       end ->
       implMDA RNG' (k ex d') s' Q
         (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 y19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16)) x23 x24 y25
                  (wz (V_A F)) x27 y28 y29 y30 y31)
             FR (wz AU_A08_walkC.P8_NMF) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag (fun fe =>
                   bindD (if fe then bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 256)
                                     (fun lit => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_dup (amallocD RESV)
                                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz lit 0)
                          else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) k) d) s Q
      (MS (mkR (wz AU_A08_walkA.P8_RET_F3) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) (wz (V_A F))
               x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68))
               (wz (A + 16)) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_flag) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre0 errv tx tm xf os hc sa rw pk hn nn B k Q FR fc
           x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK FP RSV ES1 STOP S47 PS SC K0 L4 NP HC KN.
    pose proof (geo8A_ofA F AOK ES1 S47) as G.
    pose proof AX as (MO & _ & _ & _ & _ & _ & _ & _ & _ & MF & _).
    pose proof (mfa_prog _ _ _ MF) as EPG.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & _).
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) in HP.
    destruct (hdr_factsA F RNG s _ LA2 LBL m p A HP INH) as (H0 & HT & H16 & HS & HR & HRS & _).
    assert (HCS : forall a b c d e f g h i, Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells a b c d e f g h i)) = 80)
      by (intros; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size).
    (* ==== fe = dsl_flag (ax8A_flag) ==== *)
    eapply (ax8A_flag F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c _ errv _ _ Q FR fc (wz AU_A08_walkA.P8_RET_F3));
      [exact AX| exact AOK| exact FP| rewrite EPG; exact NP| exact K0| lia|].
    intros m1 x1' x5' x11a x12a x13a x14a x15a x16a x17a AX1 KS1. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkA.P8_RET_F3) by (unfold AU_A08_walkA.P8_RET_F3; lia).
    destruct (call_keepA F _ m m1 p A _ sa rw pk hn nn AOK ES1 S47 KS1 INH ltac:(lia) PS SC HC (HCS _ _ _ _ _ _ _ _ _)) as (PS1 & SC1 & HC1).
    pose proof AX1 as (MO1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _).
    pose proof SC1 as (_ & _ & _ & C360 & _ & _ & C528 & _).
    remember (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) as fe eqn:EFE.
    set (d1 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) in *.
    (* the two scratch stores (h+32 at SB+360, then SB+528), on either path *)
    assert (SCW : forall (c1 : vmc) (m2 : mem) (w528 : word),
              ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d1 s m1 c1 ((p, A, 96) :: pre0) errv ->
              munch [(ac_s1 F + 360, ac_s1 F + 368); (ac_s1 F + 528, ac_s1 F + 536)] m1 m2 -> wmono psegs m1 m2 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m2 ->
              rw_cells psegs m2 (ac_s1 F + 360) [C8 (wz (A + 16 + 32))] -> rw_cells psegs m2 (ac_s1 F + 528) [C8 w528] ->
              ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d1 s m2 c1 ((p, A, 96) :: pre0) errv
              /\ pslotsA F m2 /\ scr8A F m2 sa rw (wz (A + 16 + 32)) hn w528
              /\ rw_cells psegs m2 (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os 0 0 0 0 hc)).
    { intros c1 m2 w528 AXc MU2 WM2 MI2 C360' C528'.
      destruct (munch_split2A [(ac_s1 F + 360, ac_s1 F + 368)] [(ac_s1 F + 528, ac_s1 F + 536)] m1 m2 MU2 WM2 MI1 MI2)
        as (m15 & MUa & WMa & MIa & MUb & WMb & AG).
      assert (MUa' : munch [(ac_s1 F + 360, ac_s1 F + 360 + 8)] m1 m15) by (replace (ac_s1 F + 360 + 8) with (ac_s1 F + 368) by lia; exact MUa).
      assert (MUb' : munch [(ac_s1 F + 528, ac_s1 F + 528 + 8)] m15 m2) by (replace (ac_s1 F + 528 + 8) with (ac_s1 F + 536) by lia; exact MUb).
      destruct (ax8A_hnA F RNG m0 d0 d2 LA2 LBL ps K _ s m1 m15 _ _ errv (ac_s1 F + 360) AOK AXc MUa' WMa MIa ltac:(lia) ltac:(lia)
                  ltac:(intros a Ha; unfold winArmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3; right; right; right; left; lia))
        as (AX15 & _ & _).
      assert (C360a : rw_cells psegs m15 (ac_s1 F + 360) [C8 (wz (A + 16 + 32))]).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact C360'|]. intros a Ha.
        cbn [cells_size csize] in Ha. apply AG. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
        cbn [outside]. intros [N _]. apply N. lia. }
      pose proof (scr8A_putA F m1 m15 360 sa rw pk hn nn sa rw (wz (A + 16 + 32)) hn nn (wz (A + 16 + 32)) G SC1 MUa' WMa C360a
                    ltac:(right; right; left; repeat split)) as SC15.
      pose proof (pslotsA_scrA F m1 m15 360 PS1 MUa' WMa ltac:(right; right; left; lia)) as PS15.
      destruct (ax8A_hnA F RNG m0 d0 d2 LA2 LBL ps K _ s m15 m2 _ _ errv (ac_s1 F + 528) AOK AX15 MUb' WMb MI2 ltac:(lia) ltac:(lia)
                  ltac:(intros a Ha; unfold winArmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; right; right; right; right; left; lia))
        as (AX2 & _ & _).
      pose proof (scr8A_putA F m15 m2 528 sa rw (wz (A + 16 + 32)) hn nn sa rw (wz (A + 16 + 32)) hn w528 w528 G SC15 MUb' WMb C528'
                    ltac:(right; right; right; right; repeat split)) as SC2.
      pose proof (pslotsA_scrA F m15 m2 528 PS15 MUb' WMb ltac:(right; right; right; lia)) as PS2.
      split; [exact AX2|]. split; [exact PS2|]. split; [exact SC2|].
      eapply rw_cells_transport; [| exact MUb'| exact WMb|].
      - eapply rw_cells_transport; [exact HC1| exact MUa'| exact WMa|]. rewrite HCS. cbn [disjoint_from]. split; [lia| exact I].
      - rewrite HCS. cbn [disjoint_from]. split; [lia| exact I]. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkE.au8_exE FR fc _ RNG m1 (ac_s1 F) (V_A F) (A + 16) (Z.b2z fe) pk nn);
      [lia| lia| lia| lia| exact (b2z_rng64A fe)| exact MI1| exact C360
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | exact C528| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]| |].
    - (* ---- fe = 0: on to the name ---- *)
      intros F0 m2 MU2 WM2 MI2 C360' C528'.
      assert (EF : fe = false) by (destruct fe; [cbn in F0; lia| reflexivity]).
      destruct (SCW _ m2 nn AX1 MU2 WM2 MI2 C360' C528') as (AX2 & PS2 & SC2 & HC2).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite EF.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) (fun d' => (None, d')));
        [intros st0; reflexivity|]. cbn [fst snd].
      eapply KN with (ex := None);
        [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl _ _)| exact AX2| exact PS2| exists nn; exact SC2|
         split; [reflexivity| exact HC2]].
    - (* ---- fe <> 0: the take's length zeroed at SB+528, then the take and dup ---- *)
      intros F1 m2 MU2 WM2 MI2 C360' C528'.
      assert (EF : fe = true) by (destruct fe; [reflexivity| cbn in F1; lia]).
      destruct (SCW _ m2 (wz 0) AX1 MU2 WM2 MI2 C360' C528') as (AX2 & PS2 & SC2 & HC2).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite EF.
      eapply (a8U_dupA F RNG m0 d0 d2 LA2 LBL ps K d1 s m2 _ p A pre0 errv tx tm xf os hc sa rw hn (wz 0) k Q FR fc);
        [exact AX2| exact AOK| exact FP| exact RSV| exact ES1| exact STOP| exact S47| exact PS2| exact SC2| exact K0| exact L4| exact NP
        | exact HC2| exact KN].
  Qed.

  (** the name (11-15 a8A_nmA on the AU walk): fn = dsl_flag(V) ; s3 := h+40 ; fn == 0 -> the comment's flag |
      name = dsl_cstr(V) (ax8A_cs) ; the shadow check of h+40 ; h->name = name ; the comment's flag *)
  Lemma a8U_nmA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c p A pre errv (tx tm xf os ex el hc : Z) sa rw pk hn nn
      {B} (k : option (list Z) -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c pre errv -> In (p, A, 96) pre ->
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> scr8A F m sa rw pk hn nn -> 0 <= K -> (4 <= length LA2)%nat ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc) ->
    (forall (nm : option (list Z)) (d' : DS) (s' : PStateA) RNG' (m' : mem) (c' : vmc) (pre' : list ablk3)
            (FR' : bvmap 5 word) (fc' : bv 32) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
       ax8A F RNG' m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d' s' m' c' pre' errv ->
       pslotsA F m' -> scr8A F m' sa rw pk hn nn ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepXA pre (p, A, 96) m m' ->
       match nm with
       | None => pre' = pre
                 /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc)
       | Some l => exists (pn : aptrA) (An : Z), pre' = (pn, An, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) :: pre
                   /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el (An + 16) 0 hc)
                   /\ rw_cells psegs m' (An + 16) [CB (length l) (to_bytes l)]
                   /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l <= 129
       end ->
       implMDA RNG' (k nm d') s' Q
         (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 (wz (A + 16 + 40)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16))
                  x23 x24 x25 (wz (V_A F)) x27 y28 y29 y30 y31)
             FR' (wz AU_A08_walkC.P8_CMF) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag (fun fn =>
                   bindD (if fn then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_cstr (amallocD RESV)
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 128
                          else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) k) d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16))
               x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz AU_A08_walkC.P8_NMF) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre errv tx tm xf os ex el hc sa rw pk hn nn B k Q FR fc
           x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31
           AX INH AOK FP RSV ES1 STOP S47 PS SC K0 L4 NP FC0 HC KC.
    pose proof (geo8A_ofA F AOK ES1 S47) as G.
    pose proof AX as (MO & _ & _ & _ & _ & _ & _ & _ & _ & MF & _).
    pose proof (mfa_prog _ _ _ MF) as EPG.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    destruct (hdr_factsA F RNG s pre LA2 LBL m p A HP INH) as (H0 & HT & H16 & HS & HR & HRS & _).
    assert (HB : AU_A08_walkB.hblk8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (A + 16))
      by (apply hblk8_ofA; [exact G| lia| exact H0| exact HT| exact HS]).
    assert (HCS : forall a b c d e f g h i, Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells a b c d e f g h i)) = 80)
      by (intros; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size).
    (* ==== fn = dsl_flag(V) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkC.au8_nmf FR fc _ RNG m (V_A F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply (ax8A_flag F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c _ errv _ _ Q FR fc (wz AU_A08_walkC.P8_RET_F4));
      [exact AX| exact AOK| exact FP| rewrite EPG; exact NP| exact K0| lia|].
    intros m1 x1' x5' x11a x12a x13a x14a x15a x16a x17a AX1 KS1. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_F4) by (unfold AU_A08_walkC.P8_RET_F4; lia).
    pose proof KS1 as (NK1 & _).
    destruct (call_keepA F _ m m1 p A _ sa rw pk hn nn AOK ES1 S47 KS1 INH ltac:(lia) PS SC HC (HCS _ _ _ _ _ _ _ _ _)) as (PS1 & SC1 & HC1).
    pose proof AX1 as (MO1 & _ & _ & _ & _ & _ & _ & _ & _ & MF1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _).
    remember (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) as fn eqn:EFN.
    set (d1 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) in *.
    (* ==== s3 := h+40 ; fn == 0 -> the comment | dsl_cstr(V) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkC.au8_nm FR fc _ RNG m1 (V_A F) (A + 16) (Z.b2z fn)); [lia| lia| exact (b2z_rng64A fn)| |].
    - (* ---- fn = 0: on to the comment ---- *)
      intros F0. assert (EF : fn = false) by (destruct fn; [cbn in F0; lia| reflexivity]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite EF.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) (fun d' => (None, d')));
        [intros st0; reflexivity|]. cbn [fst snd].
      eapply KC with (nm := None);
        [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl _ _)| exact FC0| exact AX1| exact PS1| exact SC1|
         exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_ofA _ _ _ _ NK1)|
         split; [reflexivity| exact HC1]].
    - (* ---- fn <> 0: name = dsl_cstr(V) (ax8A_cs) ; h->name = name (au8_nms) ---- *)
      intros F1. assert (EF : fn = true) by (destruct fn; [reflexivity| cbn in F1; lia]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite EF.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_cstr (amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 128)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.cstrA RESV).
      pose proof MO1 as (_ & _ & WF1 & _).
      pose proof (vw_cur _ WF1) as (_ & PCFE1 & _).
      eapply (ax8A_cs F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d1 s m1 _ pre errv _ k Q FR fc);
        [exact AX1| exact AOK| exact FP| exact RSV| rewrite (mfa_prog _ _ _ MF1); exact NP| exact PCFE1| exact K0
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.CSTR_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; lia
        | clear - A32; Z.div_mod_to_equations; lia| vm_compute; reflexivity| exact FC0|].
      intros res d' s' RNG' m' c' pre' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR' fc' FPLE FC' AX2 KS2 RES.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_C1) by (unfold AU_A08_walkC.P8_RET_C1; lia).
      pose proof KS2 as (NK2 & _).
      destruct (call_keepA F _ m1 m' p A _ sa rw pk hn nn AOK ES1 S47 KS2 INH ltac:(lia) PS1 SC1 HC1 (HCS _ _ _ _ _ _ _ _ _))
        as (PS2 & SC2 & HC2).
      pose proof AX2 as (MO2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
      fold (LBa F (pre' ++ LA2) LBL) in HP2.
      assert (INH2 : In (p, A, 96) pre').
      { destruct res as [l|]; [destruct RES as (pn & An & -> & _); right; exact INH| destruct RES as (_ & ->); exact INH]. }
      destruct (hdr_factsA F RNG' s' pre' LA2 LBL m' p A HP2 INH2) as (_ & _ & _ & _ & HR2 & HRS2 & HSZ2).
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc)
        with (firstn 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc) ++ C8 (wz 0)
              :: skipn 9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc)) in HC2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m' (A + 16) _ (C8 (wz 0)) _ HC2) as C40.
      assert (S40 : Z.of_nat (cells_size (firstn 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc))) = 40)
        by reflexivity.
      rewrite S40 in C40.
      rewrite <- (Z_to_bv_bv_unsigned a0).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (AU_A08_walkC.au8_nms FR' fc' _ RNG' m' (ac_s1 F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                (bv_unsigned a0) (wz 0));
        [lia| lia| exact HB| exact (bv_unsigned_in_range _ a0)| exact MI2| exact C40| apply HR2; lia| apply HSZ2; lia
        | apply HRS2; lia|].
      intros m3 y11 MU3 WM3 MI3 C40'.
      replace (A + 16 + 48) with (A + 16 + 40 + 8) in MU3 by lia.
      pose proof (ax8A_wr F RNG' m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d' s' m' m3 c' pre' errv (p, A, 96) (A + 16 + 40) 8 AX2 AOK L4 INH2
                    ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) MU3 WM3 MI3) as AX3.
      assert (HC3 : rw_cells psegs m3 (A + 16)
                      (firstn 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc) ++ C8 a0
                       :: skipn 9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el 0 0 hc))).
      { rewrite <- (Z_to_bv_bv_unsigned a0).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putA; [exact HC2| | exact WM3| | reflexivity].
        - rewrite S40. cbn [csize]. replace (A + 16 + 40 + Z.of_nat 8) with (A + 16 + 40 + 8) by lia. exact MU3.
        - rewrite S40. exact C40'. }
      destruct (hdr_store_keepA F RNG' s' pre' LA2 LBL m' m' m3 p A (A + 16 + 40) 8 sa rw pk hn nn AOK G ES1 HP2 INH2
                  ltac:(lia) ltac:(lia) ltac:(lia) MU3 WM3 PS2 SC2) as (PS3 & SC3).
      assert (NKX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepXA pre (p, A, 96) m m3).
      { assert (NKX3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepXA pre (p, A, 96) m' m3).
        { intros a (b & Hb & NE & Hr).
          assert (Hb' : In b pre').
          { destruct res as [l|]; [destruct RES as (pn & An & -> & _); right; exact Hb| destruct RES as (_ & ->); exact Hb]. }
          pose proof (pre_distinctA F RNG' s' pre' LA2 LBL m' b (p, A, 96) HP2 Hb' INH2 NE) as D.
          destruct (pre_blkA F RNG' s' pre' LA2 LBL m' b AOK HP2 Hb') as (B0 & BT & _).
          split; [| apply WM3].
          apply MU3. destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_transA;
          [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_transA;
             [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_ofA _ _ _ _ NK1)
             | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_ofA _ _ _ _ NK2)]|].
        exact NKX3. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      destruct res as [l|].
      + destruct RES as (pn & An & -> & -> & BF & BYn).
        eapply KC with (nm := Some l); [exact FPLE| exact FC'| exact AX3| exact PS3| exact SC3| exact NKX|].
        exists pn, An. split; [reflexivity|]. split; [exact HC3|].
        pose proof (pre_apartA F RNG' s' (pn, An, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) pre LA2 LBL m' (p, A, 96) HP2 INH)
          as APT.
        unfold ab3_addr, ab3_size in APT. cbn [fst snd] in APT.
        split; [| exact BYn].
        eapply rw_cells_transport; [exact BF| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in APT. repeat split; try exact I; lia.
      + destruct RES as (-> & ->).
        eapply KC with (nm := None); [exact FPLE| exact FC'| exact AX3| exact PS3| exact SC3| exact NKX|]. split; [reflexivity| exact HC3].
  Qed.

  (** the comment (11-15 a8A_cmA on the AU walk): fq = dsl_flag(V) ; s9 := h+56 ; fq == 0 -> deflateSetHeader's call |
      comment = dsl_cstr(V) (ax8A_cs) ; the shadow check of h+56 ; h->comment = comment ; deflateSetHeader's call *)
  Lemma a8U_cmA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps K (d : DS) s m c p A pre errv (tx tm xf os ex el nz hc : Z) sa rw pk hn nn
      {B} (k : option (list Z) -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    ax8A F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c pre errv -> In (p, A, 96) pre ->
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> ac_s1 F + 536 <= 2^47 ->
    pslotsA F m -> scr8A F m sa rw pk hn nn -> 0 <= K -> (4 <= length LA2)%nat ->
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    rw_cells psegs m (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc) ->
    (forall (cm : option (list Z)) (d' : DS) (s' : PStateA) RNG' (m' : mem) (c' : vmc) (pre' : list ablk3)
            (FR' : bvmap 5 word) (fc' : bv 32) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
       ax8A F RNG' m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d' s' m' c' pre' errv ->
       pslotsA F m' -> scr8A F m' sa rw pk hn nn ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepXA pre (p, A, 96) m m' ->
       match cm with
       | None => pre' = pre
                 /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc)
       | Some l => exists (pc : aptrA) (Ac : Z), pre' = (pc, Ac, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) :: pre
                   /\ rw_cells psegs m' (A + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz (Ac + 16) hc)
                   /\ rw_cells psegs m' (Ac + 16) [CB (length l) (to_bytes l)]
                   /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l <= 129
       end ->
       implMDA RNG' (k cm d') s' Q
         (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
                  x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16))
                  x23 x24 (wz (A + 16 + 56)) (wz (V_A F)) x27 y28 y29 y30 y31)
             FR' (wz AU_A08_walkC.P8_SETH) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag (fun fq =>
                   bindD (if fq then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_cstr (amallocD RESV)
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 128
                          else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) k) d) s Q
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (A + 16 + 68)) (wz (A + 16))
               x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz AU_A08_walkC.P8_CMF) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps K d s m c p A pre errv tx tm xf os ex el nz hc sa rw pk hn nn B k Q FR fc
           x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31
           AX INH AOK FP RSV ES1 STOP S47 PS SC K0 L4 NP FC0 HC KC.
    pose proof (geo8A_ofA F AOK ES1 S47) as G.
    pose proof AX as (MO & _ & _ & _ & _ & _ & _ & _ & _ & MF & _).
    pose proof (mfa_prog _ _ _ MF) as EPG.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & _).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    destruct (hdr_factsA F RNG s pre LA2 LBL m p A HP INH) as (H0 & HT & H16 & HS & HR & HRS & _).
    assert (HB : AU_A08_walkB.hblk8 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB (A + 16))
      by (apply hblk8_ofA; [exact G| lia| exact H0| exact HT| exact HS]).
    assert (HCS : forall a b c d e f g h i, Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells a b c d e f g h i)) = 80)
      by (intros; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells_size).
    (* ==== fq = dsl_flag(V) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkC.au8_cmf FR fc _ RNG m (V_A F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply (ax8A_flag F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d s m c _ errv _ _ Q FR fc (wz AU_A08_walkC.P8_RET_F5));
      [exact AX| exact AOK| exact FP| rewrite EPG; exact NP| exact K0| lia|].
    intros m1 x1' x5' x11a x12a x13a x14a x15a x16a x17a AX1 KS1. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_F5) by (unfold AU_A08_walkC.P8_RET_F5; lia).
    pose proof KS1 as (NK1 & _).
    destruct (call_keepA F _ m m1 p A _ sa rw pk hn nn AOK ES1 S47 KS1 INH ltac:(lia) PS SC HC (HCS _ _ _ _ _ _ _ _ _)) as (PS1 & SC1 & HC1).
    pose proof AX1 as (MO1 & _ & _ & _ & _ & _ & _ & _ & _ & MF1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI1 & _).
    remember (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) as fq eqn:EFQ.
    set (d1 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d)) in *.
    (* ==== s9 := h+56 ; fq == 0 -> deflateSetHeader | dsl_cstr(V) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A08_walkC.au8_cm FR fc _ RNG m1 (V_A F) (A + 16) (Z.b2z fq)); [lia| lia| exact (b2z_rng64A fq)| |].
    - (* ---- fq = 0: on to deflateSetHeader ---- *)
      intros F0. assert (EF : fq = false) by (destruct fq; [cbn in F0; lia| reflexivity]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite EF.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) (fun d' => (None, d')));
        [intros st0; reflexivity|]. cbn [fst snd].
      eapply KC with (cm := None);
        [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl _ _)| exact FC0| exact AX1| exact PS1| exact SC1|
         exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_ofA _ _ _ _ NK1)|
         split; [reflexivity| exact HC1]].
    - (* ---- fq <> 0: comment = dsl_cstr(V) (ax8A_cs) ; h->comment = comment (au8_cms) ---- *)
      intros F1. assert (EF : fq = true) by (destruct fq; [reflexivity| cbn in F1; lia]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite EF.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_cstr (amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.Lz 128)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.cstrA RESV).
      pose proof MO1 as (_ & _ & WF1 & _).
      pose proof (vw_cur _ WF1) as (_ & PCFE1 & _).
      eapply (ax8A_cs F RNG m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d1 s m1 _ pre errv _ k Q FR fc);
        [exact AX1| exact AOK| exact FP| exact RSV| rewrite (mfa_prog _ _ _ MF1); exact NP| exact PCFE1| exact K0
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_csiteS.CSTR_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; lia
        | clear - A32; Z.div_mod_to_equations; lia| vm_compute; reflexivity| exact FC0|].
      intros res d' s' RNG' m' c' pre' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR' fc' FPLE FC' AX2 KS2 RES.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_A08_walkC.P8_RET_C2) by (unfold AU_A08_walkC.P8_RET_C2; lia).
      pose proof KS2 as (NK2 & _).
      destruct (call_keepA F _ m1 m' p A _ sa rw pk hn nn AOK ES1 S47 KS2 INH ltac:(lia) PS1 SC1 HC1 (HCS _ _ _ _ _ _ _ _ _))
        as (PS2 & SC2 & HC2).
      pose proof AX2 as (MO2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
      fold (LBa F (pre' ++ LA2) LBL) in HP2.
      assert (INH2 : In (p, A, 96) pre').
      { destruct res as [l|]; [destruct RES as (pc & Ac & -> & _); right; exact INH| destruct RES as (_ & ->); exact INH]. }
      destruct (hdr_factsA F RNG' s' pre' LA2 LBL m' p A HP2 INH2) as (_ & _ & _ & _ & HR2 & HRS2 & HSZ2).
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc)
        with (firstn 11 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc) ++ C8 (wz 0)
              :: skipn 12 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc)) in HC2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_getA m' (A + 16) _ (C8 (wz 0)) _ HC2) as C56.
      assert (S56 : Z.of_nat (cells_size (firstn 11 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc))) = 56)
        by reflexivity.
      rewrite S56 in C56.
      rewrite <- (Z_to_bv_bv_unsigned a0).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (AU_A08_walkC.au8_cms FR' fc' _ RNG' m' (ac_s1 F) (A + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                (bv_unsigned a0) (wz 0));
        [lia| lia| exact HB| exact (bv_unsigned_in_range _ a0)| exact MI2| exact C56| apply HR2; lia| apply HSZ2; lia
        | apply HRS2; lia|].
      intros m3 y11 MU3 WM3 MI3 C56'.
      replace (A + 16 + 64) with (A + 16 + 56 + 8) in MU3 by lia.
      pose proof (ax8A_wr F RNG' m0 d0 d2 LA2 LBL ps (ac_sp F) [] K d' s' m' m3 c' pre' errv (p, A, 96) (A + 16 + 56) 8 AX2 AOK L4 INH2
                    ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia) ltac:(lia) MU3 WM3 MI3) as AX3.
      assert (HC3 : rw_cells psegs m3 (A + 16)
                      (firstn 11 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc) ++ C8 a0
                       :: skipn 12 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.a8A_hcells tx tm xf os ex el nz 0 hc))).
      { rewrite <- (Z_to_bv_bv_unsigned a0).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.cells_putA; [exact HC2| | exact WM3| | reflexivity].
        - rewrite S56. cbn [csize]. replace (A + 16 + 56 + Z.of_nat 8) with (A + 16 + 56 + 8) by lia. exact MU3.
        - rewrite S56. exact C56'. }
      destruct (hdr_store_keepA F RNG' s' pre' LA2 LBL m' m' m3 p A (A + 16 + 56) 8 sa rw pk hn nn AOK G ES1 HP2 INH2
                  ltac:(lia) ltac:(lia) ltac:(lia) MU3 WM3 PS2 SC2) as (PS3 & SC3).
      assert (NKX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepXA pre (p, A, 96) m m3).
      { assert (NKX3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepXA pre (p, A, 96) m' m3).
        { intros a (b & Hb & NE & Hr).
          assert (Hb' : In b pre').
          { destruct res as [l|]; [destruct RES as (pc & Ac & -> & _); right; exact Hb| destruct RES as (_ & ->); exact Hb]. }
          pose proof (pre_distinctA F RNG' s' pre' LA2 LBL m' b (p, A, 96) HP2 Hb' INH2 NE) as D.
          destruct (pre_blkA F RNG' s' pre' LA2 LBL m' b AOK HP2 Hb') as (B0 & BT & _).
          split; [| apply WM3].
          apply MU3. destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_transA;
          [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_transA;
             [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_ofA _ _ _ _ NK1)
             | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.nkeepX_ofA _ _ _ _ NK2)]|].
        exact NKX3. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      destruct res as [l|].
      + destruct RES as (pc & Ac & -> & -> & BF & BYn).
        eapply KC with (cm := Some l); [exact FPLE| exact FC'| exact AX3| exact PS3| exact SC3| exact NKX|].
        exists pc, Ac. split; [reflexivity|]. split; [exact HC3|].
        pose proof (pre_apartA F RNG' s' (pc, Ac, 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l) pre LA2 LBL m' (p, A, 96) HP2 INH)
          as APT.
        unfold ab3_addr, ab3_size in APT. cbn [fst snd] in APT.
        split; [| exact BYn].
        eapply rw_cells_transport; [exact BF| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in APT. repeat split; try exact I; lia.
      + destruct RES as (-> & ->).
        eapply KC with (cm := None); [exact FPLE| exact FC'| exact AX3| exact PS3| exact SC3| exact NKX|]. split; [reflexivity| exact HC3].
  Qed.

End AU8Ax.
