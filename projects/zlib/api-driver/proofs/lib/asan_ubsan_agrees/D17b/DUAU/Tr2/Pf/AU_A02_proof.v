(*                      (             ,     ; RA-1 EDITION 2): D17b/DUAU/Tr2/Pf/AU_A02_proof.v, ROW AU_A02 (ASan+UBSan arm 2,
   uncompress; api r2         , ASAN+UBSAN pin             82286177, lps         ).
   Theorem AU_A02 : D17b.DUAU.Tr2.Seg.AU_A02.AU_A02_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA
   exit_kitA (the fixed statement                  cef63425, at LIB = LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA
   ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA), in Section AU_A02_Row, lifted by ArmBudA.arm_stmtAxB_ofT0 from arm2_T
   (arm_stmtAxT 2 at the free librep / hp, Section AU_A02_Top), LR_* by LibRepAP.LIB_LAWS_A_ok from RL.
   Row hypotheses (                open obligations, the 11-15 A2A ones carried to r2): RL (rep_lawsA), GS_FRAME, ACI_FILE,
   ACI_BUF, MSETF, AMC, ACI_DSLC, ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_SSP, ACI_BUFH, ACI_RSEG, Z2 (zstepD 2 =
   opD_uncompress), BK2 / BKK2 (bud_keepA / blk_keepA at 2), STAGE (Sites.stage_siteAo_r2_stmt), CALL
   (Sites.a2A_call_stmtA_r2_stmt, the uncompress call point; its proof is a separate open row piece).
   The arm (symbol + offset): +0x1144 unpoison dlen37 / slen38 shadow, NULL tests of sc_in / sc_out, stage_bytes (STAGE
   via the arm-local ax20A_stageM), two dsl_u8 calls (ax8A_u8M), the u16 mod 16385 and the dlen / slen stores (walk
   au2_s1c, A1_fkwA.ax8A_bandA), dsl_flag (A1_axA.ax8A_flagM), then CALL at dsl_flag's return +0x11e0. The carry kit
   (bundleA and the carry_ lemmas) takes the slots, the scratch runs and their shadow, the locals band and its shadow and the staged
   input from the entry to the call point. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2 a2A_call_stmtA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA ASpPres A8_lemA A8_axA A1_axA A_ipushKA A1_fkwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A2_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA A_zallocA A_hsiteS ArmKitM1A ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A02.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** an empty cell list at an in-range address *)
Lemma rw_cells_nilA : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. unfold rw_cells.
  repeat split; cbn; try lia; intros; cbn in *; lia.
Qed.

(** the i-th cell of a list of equal-size cells (the spine's slot words, the band's shadow bytes) *)
Lemma map_cells_nthA : forall (f : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell) (k : nat) zs i (m : mem) A,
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

(** the size of a list of equal-size cells *)
Lemma map_cells_sizeA : forall (f : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell) (k : nat) zs,
  (forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [f z] = k) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (map f zs) = (k * length zs)%nat.
Proof.
  intros f k zs Hk. induction zs as [|z zs IH]; [cbn; lia|].
  change (map f (z :: zs)) with ([f z] ++ map f zs).
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size_app, Hk, IH. cbn [length]. lia.
Qed.

(** the five spine slots arm 2 reads, with their F-fixed values (ArmStmtA.slots_ctxA): sc_in's base (s1 + 440), sc_out's
    base (s1 + 424), &dlen37.i (s1 + 176), &slen38.i (s1 + 56), and s5's reload F + 160 (s1 + 368) *)
Lemma arm2_slotsA : forall F (m : mem), pslotsA F m ->
  rw_cells psegs m (ac_s1 F + 440) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)]
  /\ rw_cells psegs m (ac_s1 F + 424) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE)]
  /\ rw_cells psegs m (ac_s1 F + 176) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 64))]
  /\ rw_cells psegs m (ac_s1 F + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 96))]
  /\ rw_cells psegs m (ac_s1 F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))].
Proof.
  intros F m (sl & CTX & R1 & R2 & R3 & R4).
  unfold slots_ctxA in CTX. cbv zeta in CTX.
  (* conjunct order (ArmStmtA.slots_ctxA): vp96 nvh c8 c fr shv fkr | slen38 (8) | far st dlen kff80 bits496 pend495 |
     dlen37 (15) | pend360 pbits bits pend dlen699 kfffff fmt4 vpc cfg pay ihdr vp104 vp88 | dlen223 (29) |
     line fmt3 shoff varena scw scd | sco (36) | sci (37) | vp80 vh fnvp fnvb *)
  destruct CTX as (_ & _ & _ & _ & _ & _ & _ & E56 & _ & _ & _ & _ & _ & _ & E176
                   & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E368
                   & _ & _ & _ & _ & _ & _ & ESCO & ESCI & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R1, R2, R4.
  assert (K8 : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 z)] = 8%nat)
    by (intros; reflexivity).
  pose proof (map_cells_nthA _ 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 sl) 9 m _ K8 ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 length]; lia) R4) as S440.
  pose proof (map_cells_nthA _ 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 sl) 7 m _ K8 ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 length]; lia) R4) as S424.
  pose proof (map_cells_nthA _ 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run2 sl) 0 m _ K8 ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run2 length]; lia) R2) as S176.
  pose proof (map_cells_nthA _ 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1 sl) 7 m _ K8 ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1 length]; lia) R1) as S56.
  pose proof (map_cells_nthA _ 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 sl) 0 m _ K8 ltac:(cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 length]; lia) R4) as S368.
  cbn [nth OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run2
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4] in S440, S424, S176, S56, S368.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in S440, S424, S176, S56, S368.
  rewrite ESCI in S440. rewrite ESCO in S424. rewrite E176 in S176. rewrite E56 in S56. rewrite E368 in S368.
  replace (ac_s1 F + 368 + Z.of_nat 8 * Z.of_nat 9) with (ac_s1 F + 440) in S440 by lia.
  replace (ac_s1 F + 368 + Z.of_nat 8 * Z.of_nat 7) with (ac_s1 F + 424) in S424 by lia.
  replace (ac_s1 F + 176 + Z.of_nat 8 * Z.of_nat 0) with (ac_s1 F + 176) in S176 by lia.
  replace (ac_s1 F + 0 + Z.of_nat 8 * Z.of_nat 7) with (ac_s1 F + 56) in S56 by lia.
  replace (ac_s1 F + 368 + Z.of_nat 8 * Z.of_nat 0) with (ac_s1 F + 368) in S368 by lia.
  split; [exact S440|]. split; [exact S424|]. split; [exact S176|]. split; [exact S56| exact S368].
Qed.

Local Notation SHO a := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
(** the two scoped locals' shadow bytes (dlen37.i at SB + 8, slen38.i at SB + 12) out of pscratchA's locals-band shadow *)
Lemma arm2_bandshA : forall F (m : mem), pscratchA F m ->
  rw_cells psegs m (SHO (ac_fr F) + 8)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 (nth 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh 0))]
  /\ rw_cells psegs m (SHO (ac_fr F) + 12)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 (nth 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh 0))].
Proof.
  intros F m (_ & _ & _ & _ & _ & SH & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells in SH.
  assert (K1 : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 z)] = 1%nat)
    by (intros; reflexivity).
  pose proof (map_cells_nthA _ 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh 4 m _ K1
                ltac:(rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh_length; lia) SH) as S8.
  pose proof (map_cells_nthA _ 1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh 8 m _ K1
                ltac:(rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh_length; lia) SH) as S12.
  replace (SHO (ac_fr F) + 4 + Z.of_nat 1 * Z.of_nat 4) with (SHO (ac_fr F) + 8) in S8 by lia.
  replace (SHO (ac_fr F) + 4 + Z.of_nat 1 * Z.of_nat 8) with (SHO (ac_fr F) + 12) in S12 by lia.
  split; [exact S8| exact S12].
Qed.

(* ===================================================================================================================== *)
(** ** The carry kit (         ): the call point's frame facts from the arm's entry, through the head's write sets      *)
(* ===================================================================================================================== *)
#[local] Abbreviation SCR1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1.
#[local] Abbreviation SCR2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2.
#[local] Abbreviation SCR3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3.
#[local] Abbreviation SCR4 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4.
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
#[local] Abbreviation C1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1.
#[local] Abbreviation cells_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size.
#[local] Abbreviation a2_band_sh := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_band_sh.

(** the CPS converse of an itree bind: the bound tree's implementation gives its head's, with the tail as the post *)
Lemma implF_bind_invA : forall (node : Type) segs at_node fstep {A B} RNG
    (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.itree node A)
    (f : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.itree node B) Q ms,
  @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF node segs at_node fstep B RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind node t f) Q ms ->
  @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF node segs at_node fstep A RNG t
    (fun r RNG' ms' => @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF node segs at_node fstep B RNG' (f r) Q ms') ms.
Proof.
  intros node segs at_node fstep A B RNG t; revert RNG.
  induction t as [r|n k IH]; intros RNG f Q ms H; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.bind] in H.
  - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. exact H.
  - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF] in H |- *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [exact H|].
    intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp RNG' HF. apply IH. apply Hk. exact HF.
Qed.

Lemma rw_cells_eqaddrA : forall (m : mem) A A' cs, rw_cells psegs m A cs -> A = A' -> rw_cells psegs m A' cs.
Proof. intros m A A' cs H E. subst A'. exact H. Qed.

Lemma rw_cells_consA : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (cells_size [c])) cs.
Proof. intros m A c cs H. exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m A [c] cs) H). Qed.

Lemma rw_cells_joinA : forall (m : mem) A c cs, rw_cells psegs m A [c] ->
  rw_cells psegs m (A + Z.of_nat (cells_size [c])) cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A c cs H1 H2. exact (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m A [c] cs) (conj H1 H2)).
Qed.

Lemma bytes_at_nilA : forall (m : mem) A, 0 <= A <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A [].
Proof. intros m A H. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. Qed.

Lemma shw_wmonoA : forall (m m' : mem) P n, shw psegs m P n -> wmono psegs m m' -> shw psegs m' P n.
Proof.
  intros m m' P n (H0 & H1 & H) WM. split; [exact H0|]. split; [exact H1|]. intros i Hi. exact (WM _ (H i Hi)).
Qed.

Lemma disjoint_of_ForallA : forall (P : Z * Z -> Prop) W A n, Forall P W ->
  (forall iv, P iv -> snd iv <= A \/ A + n <= fst iv) -> disjoint_from W A n.
Proof.
  intros P W A n HF HP. induction HF as [|[lo hi] W' H1 H2 IH]; cbn; [exact I|].
  pose proof (HP _ H1) as D. cbn [fst snd] in D. split; [lia| exact IH].
Qed.

(** a granule-aligned run's shadow inside the shadow of an aligned base's first n bytes *)
Lemma sh_disjA : forall W P k len n, 0 <= P -> P mod 8 = 0 -> 0 <= k -> k mod 8 = 0 -> 0 < len -> k + len <= 8 * n ->
  disjoint_from W (SHO P) n -> disjoint_from W (SHO (P + k)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (P + k) len)).
Proof.
  intros W P k len n P0 P8 K0 K8 L0 KN D.
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact D| | |]; Z.div_mod_to_equations; lia.
Qed.

(** the slots ride through a write set apart from the real frame [s1, s1 + 536) *)
Lemma pslotsA_munchA : forall F (m m' : mem) W, pslotsA F m -> munch W m m' -> wmono psegs m m' ->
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

(** pscratchA's four scratch runs and their shadow (what the call point keeps of it; the band is carried apart) *)
Definition scrkA (F : actxA) (m : mem) : Prop :=
  (exists j, rw_cells psegs m (ac_s1 F + SCR1) [CB 64 j])
  /\ (exists j, rw_cells psegs m (ac_s1 F + SCR2) [CB 8 j])
  /\ (exists j, rw_cells psegs m (ac_s1 F + SCR3) [CB 8 j])
  /\ (exists j, rw_cells psegs m (ac_s1 F + SCR4) [CB 32 j])
  /\ shz0 psegs m (ac_s1 F + SCR1) 64 /\ shw psegs m (ac_s1 F + SCR1) 64
  /\ shz0 psegs m (ac_s1 F + SCR2) 8 /\ shw psegs m (ac_s1 F + SCR2) 8
  /\ shz0 psegs m (ac_s1 F + SCR3) 8 /\ shw psegs m (ac_s1 F + SCR3) 8
  /\ shz0 psegs m (ac_s1 F + SCR4) 32 /\ shw psegs m (ac_s1 F + SCR4) 32.

Lemma scrkA_of_pscratchA : forall F (m : mem), pscratchA F m -> scrkA F m.
Proof.
  intros F m (R1 & R2 & R3 & R4 & _ & _ & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
  split; [exact Z3|]. split; [exact W3|]. split; [exact Z4| exact W4].
Qed.

Lemma scrkA_munchA : forall F (m m' : mem) W, scrkA F m -> munch W m m' -> wmono psegs m m' ->
  0 <= ac_s1 F -> ac_s1 F mod 8 = 0 -> disjoint_from W (ac_s1 F) 536 -> disjoint_from W (SHO (ac_s1 F)) 68 -> scrkA F m'.
Proof.
  intros F m m' W ((j1 & R1) & (j2 & R2) & (j3 & R3) & (j4 & R4) & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) MU WM S0 S8 DJ DS.
  unfold scrkA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *.
  split; [exists j1; eapply rw_cells_transport; [exact R1| exact MU| exact WM|
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| | |];
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  split; [exists j2; eapply rw_cells_transport; [exact R2| exact MU| exact WM|
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| | |];
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  split; [exists j3; eapply rw_cells_transport; [exact R3| exact MU| exact WM|
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| | |];
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  split; [exists j4; eapply rw_cells_transport; [exact R4| exact MU| exact WM|
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.disjoint_from_subA; [exact DJ| | |];
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z1| exact MU|
          apply sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  split; [eapply shw_wmonoA; [exact W1| exact WM]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z2| exact MU|
          apply sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  split; [eapply shw_wmonoA; [exact W2| exact WM]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z3| exact MU|
          apply sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  split; [eapply shw_wmonoA; [exact W3| exact WM]|].
  split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact Z4| exact MU|
          apply sh_disjA with (n := 68); [lia| exact S8| lia| reflexivity| lia| lia| exact DS]]|].
  eapply shw_wmonoA; [exact W4| exact WM].
Qed.

(** the locals band's shadow after the head's two unpoisoning stores: a2_band_sh *)
Lemma band_sh_zeroA : forall (m m1 : mem) B, 0 <= B -> B + 60 <= 2^64 ->
  rw_cells psegs m (B + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells ->
  munch [(B + 8, B + 9); (B + 12, B + 13)] m m1 -> wmono psegs m m1 ->
  rw_cells psegs m1 (B + 8) [C1 (Z_to_bv 8 0)] -> rw_cells psegs m1 (B + 12) [C1 (Z_to_bv 8 0)] ->
  rw_cells psegs m1 (B + 4) a2_band_sh.
Proof.
  intros m m1 B B0 B1 H MU WM Z8 Z12.
  set (fk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) in *.
  assert (E : fk = firstn 4 fk ++ [nth 4 fk (C1 (Z_to_bv 8 0))] ++ firstn 3 (skipn 5 fk)
                   ++ [nth 8 fk (C1 (Z_to_bv 8 0))] ++ skipn 9 fk) by reflexivity.
  assert (S0 : cells_size (firstn 4 fk) = 4%nat) by reflexivity.
  assert (S1 : cells_size [nth 4 fk (C1 (Z_to_bv 8 0))] = 1%nat) by reflexivity.
  assert (S2 : cells_size (firstn 3 (skipn 5 fk)) = 3%nat) by reflexivity.
  assert (S3 : cells_size [nth 8 fk (C1 (Z_to_bv 8 0))] = 1%nat) by reflexivity.
  assert (S4 : cells_size (skipn 9 fk) = 47%nat) by reflexivity.
  assert (S5 : cells_size [C1 (Z_to_bv 8 0)] = 1%nat) by reflexivity.
  rewrite E in H. clear E.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [_ H].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H1 H].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [_ H2].
  rewrite S0, S1 in H1. rewrite S0, S1, S2, S3 in H2.
  assert (H0' : rw_cells psegs m1 (B + 4) (firstn 4 fk))
    by (eapply rw_cells_transport; [exact H0| exact MU| exact WM| rewrite S0; cbn [disjoint_from]; lia]).
  assert (H1' : rw_cells psegs m1 (B + 9) (firstn 3 (skipn 5 fk)))
    by (eapply rw_cells_eqaddrA; [eapply rw_cells_transport; [exact H1| exact MU| exact WM| rewrite S2; cbn [disjoint_from]; lia]| lia]).
  assert (H2' : rw_cells psegs m1 (B + 13) (skipn 9 fk))
    by (eapply rw_cells_eqaddrA; [eapply rw_cells_transport; [exact H2| exact MU| exact WM| rewrite S4; cbn [disjoint_from]; lia]| lia]).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_band_sh. fold fk.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m1 _ _ _)). split; [exact H0'|].
  rewrite S0. apply rw_cells_joinA; [eapply rw_cells_eqaddrA; [exact Z8| lia]|]. rewrite S5.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m1 _ _ _)).
  split; [eapply rw_cells_eqaddrA; [exact H1'| lia]|]. rewrite S2.
  apply rw_cells_joinA; [eapply rw_cells_eqaddrA; [exact Z12| lia]|]. rewrite S5.
  eapply rw_cells_eqaddrA; [exact H2'| lia].
Qed.

Lemma a2_band_sh_sizeA : cells_size a2_band_sh = 56%nat.
Proof. reflexivity. Qed.

(** a byte read keeps the program *)
Lemma u8DA_progA : forall d, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d.
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d); reflexivity.
Qed.

(** the locals band split at dlen37.i (F + 64) and slen38.i (F + 96), and joined back *)
Lemma band_splitA : forall (m : mem) A j, rw_cells psegs m A [CB 448 j] ->
  exists j0 w1 j1 w2 j2, rw_cells psegs m A [CB 32 j0] /\ rw_cells psegs m (A + 32) [C8 w1]
    /\ rw_cells psegs m (A + 40) [CB 24 j1] /\ rw_cells psegs m (A + 64) [C8 w2] /\ rw_cells psegs m (A + 72) [CB 376 j2].
Proof.
  intros m A j H.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m A [] 448 j [] [32; 8; 24; 8; 376]%nat) in H; [| reflexivity].
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in H.
  apply rw_cells_consA in H as [H0 H]. apply rw_cells_consA in H as [H1 H].
  apply rw_cells_consA in H as [H2 H]. apply rw_cells_consA in H as [H3 H4].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.rw_cells_cb_wordsA m _ [] 1 _ [] H1) as H1'.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.rw_cells_cb_wordsA m _ [] 1 _ [] H3) as H3'.
  cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zcells] in H1', H3'.
  do 5 eexists.
  split; [exact H0|].
  split; [eapply rw_cells_eqaddrA; [exact H1'| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  split; [eapply rw_cells_eqaddrA; [exact H2| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  split; [eapply rw_cells_eqaddrA; [exact H3'| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  eapply rw_cells_eqaddrA; [exact H4| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia].
Qed.

Lemma band_joinA : forall (m : mem) A j0 w1 j1 w2 j2,
  rw_cells psegs m A [CB 32 j0] -> rw_cells psegs m (A + 32) [C8 w1] -> rw_cells psegs m (A + 40) [CB 24 j1] ->
  rw_cells psegs m (A + 64) [C8 w2] -> rw_cells psegs m (A + 72) [CB 376 j2] ->
  rw_cells psegs m A [CB 32 j0; C8 w1; CB 24 j1; C8 w2; CB 376 j2].
Proof.
  intros m A j0 w1 j1 w2 j2 H0 H1 H2 H3 H4.
  apply rw_cells_joinA; [exact H0|].
  apply rw_cells_joinA; [eapply rw_cells_eqaddrA; [exact H1| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  apply rw_cells_joinA; [eapply rw_cells_eqaddrA; [exact H2| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  apply rw_cells_joinA; [eapply rw_cells_eqaddrA; [exact H3| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia]|].
  eapply rw_cells_eqaddrA; [exact H4| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]; lia].
Qed.

Section CarryA.
  Context {rc : runConstT}.

  (** the head's geometry: target_run's fake frame (size fs, V inside it), the staged-input block (A1, 8208), both
      allocator blocks (ablk) and apart; the real frame below 2^47 (AI_layout's al_top bound) and a stack's room above ATOP *)
  Definition geoA (F : actxA) (A1 : Z) : Prop :=
    exists fs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ac_fr F) (ac_fr F + fs) /\ 2048 <= fs
      /\ A_V_OFF + A_V_SIZE <= fs /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + fs <= A1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A1 (A1 + 8208)
      /\ ac_sp F + 536 <= 2^47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + 131072 <= ac_sp F
      /\ 140735332483072 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= 140737479966720
      /\ ac_sp F mod 32 = 0 /\ ac_fr F mod 32 = 0 /\ ac_s1 F = ac_sp F.

  Ltac geo_open G :=
    let fs := fresh "fs" in let GFR := fresh "GFR" in let GFS := fresh "GFS" in let GFV := fresh "GFV" in
    let GDJ := fresh "GDJ" in let GA1 := fresh "GA1" in let G47 := fresh "G47" in let GSP := fresh "GSP" in
    let GAL := fresh "GAL" in let GAH := fresh "GAH" in let G32 := fresh "G32" in let GF32 := fresh "GF32" in
    let GS1 := fresh "GS1" in let L1 := fresh "L1" in let L2 := fresh "L2" in
    destruct G as (fs & GFR & GFS & GFV & GDJ & GA1 & G47 & GSP & GAL & GAH & G32 & GF32 & GS1);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ GFR) as L1;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_lin _ _ GA1) as L2;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in GFR, GA1, L1, L2;
    unfold A_V_OFF, A_V_SIZE in GFV.

  Ltac djA := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize length fst snd];
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div;
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *;
    Z.div_mod_to_equations; lia.

  (** the linear part of the geometry, for the walk's side conditions *)
  Lemma geo_linA : forall F A1, geoA F A1 ->
    0 <= ac_fr F /\ ac_fr F + 2048 + 4096 + 131072 <= ac_sp F /\ 0 <= A1 /\ A1 + 8208 + 4096 + 131072 <= ac_sp F
    /\ ac_sp F + 536 <= 2^47 /\ ac_s1 F = ac_sp F /\ ac_sp F mod 32 = 0 /\ 0 <= ac_sp F.
  Proof.
    intros F A1 G. geo_open G.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact GS1|]. split; [exact G32| lia].
  Qed.

  (** the frame-side facts at the call point: slots, scratch runs, the locals band (as cs), its shadow, the staged input *)
  Definition bundleA (F : actxA) (A1 : Z) (cs : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell) (bs : list byte) (m : mem) : Prop :=
    pslotsA F m /\ scrkA F m /\ rw_cells psegs m (ac_fr F + 32) cs /\ rw_cells psegs m (SHO (ac_fr F) + 4) a2_band_sh
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A1 + 16) bs.

  Lemma frameA_munch : forall F A1 (m m' : mem) W, geoA F A1 -> pslotsA F m -> scrkA F m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) 536 -> disjoint_from W (SHO (ac_sp F)) 68 -> pslotsA F m' /\ scrkA F m'.
  Proof.
    intros F A1 m m' W G PS SK MU WM D1 D2. geo_open G. rewrite <- GS1 in D1, D2.
    split.
    - eapply pslotsA_munchA; [exact PS| exact MU| exact WM| exact D1].
    - eapply scrkA_munchA; [exact SK| exact MU| exact WM| lia| rewrite GS1; Z.div_mod_to_equations; lia| exact D1| exact D2].
  Qed.

  (** (1) the head's two shadow stores (+0x1144): the band's shadow becomes a2_band_sh *)
  Lemma carry_headA : forall F A1 (m m1 : mem) j,
    geoA F A1 -> pslotsA F m -> scrkA F m -> rw_cells psegs m (ac_fr F + 32) [CB 448 j] ->
    rw_cells psegs m (SHO (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells ->
    munch [(SHO (ac_fr F) + 8, SHO (ac_fr F) + 9); (SHO (ac_fr F) + 12, SHO (ac_fr F) + 13)] m m1 -> wmono psegs m m1 ->
    rw_cells psegs m1 (SHO (ac_fr F) + 8) [C1 (Z_to_bv 8 0)] -> rw_cells psegs m1 (SHO (ac_fr F) + 12) [C1 (Z_to_bv 8 0)] ->
    bundleA F A1 [CB 448 j] [] m1.
  Proof.
    intros F A1 m m1 j G PS SK BD FK MU WM Z8 Z12.
    destruct (frameA_munch F A1 m m1 _ G PS SK MU WM ltac:(geo_open G; djA) ltac:(geo_open G; djA)) as (PS1 & SK1).
    split; [exact PS1|]. split; [exact SK1|].
    split; [eapply rw_cells_transport; [exact BD| exact MU| exact WM| geo_open G; djA]|].
    split; [eapply band_sh_zeroA; [geo_open G; djA| geo_open G; djA| exact FK| exact MU| exact WM| exact Z8| exact Z12]|].
    apply bytes_at_nilA. geo_open G. lia.
  Qed.

  (** (2) the stage call: its write set (V.pc, V's sc word, the staged input, its stack below sp); the input's bytes from
      the stage's post *)
  Lemma carry_stageA : forall F A1 cs bs (m m' : mem),
    geoA F A1 -> bundleA F A1 cs [] m -> cells_size cs = 448%nat ->
    munch [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - (48 + 4096), ac_sp F)] m m' ->
    wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' (A1 + 16) bs -> bundleA F A1 cs bs m'.
  Proof.
    intros F A1 cs bs m m' G (PS & SK & BD & BS & _) CS MU WM DB.
    destruct (frameA_munch F A1 m m' _ G PS SK MU WM ltac:(geo_open G; djA) ltac:(geo_open G; djA)) as (PS1 & SK1).
    split; [exact PS1|]. split; [exact SK1|].
    split; [eapply rw_cells_transport; [exact BD| exact MU| exact WM| rewrite CS; geo_open G; djA]|].
    split; [eapply rw_cells_transport; [exact BS| exact MU| exact WM| rewrite a2_band_sh_sizeA; geo_open G; djA]| exact DB].
  Qed.

  (** (3) a call whose write set lies in V and the stack below sp (dsl_u8, dsl_flag) *)
  Lemma carry_VSA : forall F A1 cs bs (m m' : mem) W,
    geoA F A1 -> bundleA F A1 cs bs m -> cells_size cs = 448%nat -> Z.of_nat (length bs) <= 8192 ->
    munch W m m' -> wmono psegs m m' ->
    Forall (fun iv => (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE) \/ (ac_sp F - 8192 <= fst iv /\ snd iv <= ac_sp F)) W ->
    bundleA F A1 cs bs m'.
  Proof.
    intros F A1 cs bs m m' W G (PS & SK & BD & BS & DB) CS LB MU WM FW.
    destruct (frameA_munch F A1 m m' _ G PS SK MU WM
                ltac:(eapply disjoint_of_ForallA; [exact FW|]; intros [lo hi] HIV; cbn [fst snd] in HIV; geo_open G; djA)
                ltac:(eapply disjoint_of_ForallA; [exact FW|]; intros [lo hi] HIV; cbn [fst snd] in HIV; geo_open G; djA))
      as (PS1 & SK1).
    split; [exact PS1|]. split; [exact SK1|].
    split; [eapply rw_cells_transport; [exact BD| exact MU| exact WM| rewrite CS;
            eapply disjoint_of_ForallA; [exact FW|]; intros [lo hi] HIV; cbn [fst snd] in HIV; geo_open G; djA]|].
    split; [eapply rw_cells_transport; [exact BS| exact MU| exact WM| rewrite a2_band_sh_sizeA;
            eapply disjoint_of_ForallA; [exact FW|]; intros [lo hi] HIV; cbn [fst snd] in HIV; geo_open G; djA]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact DB| exact MU|].
    eapply disjoint_of_ForallA; [exact FW|]; intros [lo hi] HIV; cbn [fst snd] in HIV; geo_open G; djA.
  Qed.

  (** (4) the dlen / slen stores (au2_s1c): the band becomes [CB 32; dl; CB 24; n; CB 376] *)
  Lemma carry_s1cA : forall F A1 bs (m m' : mem) j0 j1 j2 dl n,
    geoA F A1 -> pslotsA F m -> scrkA F m -> rw_cells psegs m (SHO (ac_fr F) + 4) a2_band_sh ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A1 + 16) bs -> Z.of_nat (length bs) <= 8192 ->
    rw_cells psegs m (ac_fr F + 32) [CB 32 j0] -> rw_cells psegs m (ac_fr F + 72) [CB 24 j1] ->
    rw_cells psegs m (ac_fr F + 104) [CB 376 j2] ->
    munch [(ac_fr F + 64, ac_fr F + 64 + 8); (ac_fr F + 96, ac_fr F + 96 + 8)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_fr F + 64) [C8 (wz dl)] -> rw_cells psegs m' (ac_fr F + 96) [C8 (wz n)] ->
    bundleA F A1 [CB 32 j0; C8 (wz dl); CB 24 j1; C8 (wz n); CB 376 j2] bs m'.
  Proof.
    intros F A1 bs m m' j0 j1 j2 dl n G PS SK BS DB LB B0 B2 B4 MU WM CD CN.
    destruct (frameA_munch F A1 m m' _ G PS SK MU WM ltac:(geo_open G; djA) ltac:(geo_open G; djA)) as (PS1 & SK1).
    split; [exact PS1|]. split; [exact SK1|].
    split.
    { apply band_joinA.
      - eapply rw_cells_transport; [exact B0| exact MU| exact WM| geo_open G; djA].
      - eapply rw_cells_eqaddrA; [exact CD| lia].
      - eapply rw_cells_eqaddrA; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| geo_open G; djA]| lia].
      - eapply rw_cells_eqaddrA; [exact CN| lia].
      - eapply rw_cells_eqaddrA; [eapply rw_cells_transport; [exact B4| exact MU| exact WM| geo_open G; djA]| lia]. }
    split; [eapply rw_cells_transport; [exact BS| exact MU| exact WM| rewrite a2_band_sh_sizeA; geo_open G; djA]|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.bytes_at_munchD; [exact DB| exact MU| geo_open G; djA].
  Qed.

  (** the call point's scratch from the bundle *)
  Lemma a2_scratchA_ofA : forall F A1 (m : mem) dl n j0 j1 j2 bs,
    bundleA F A1 [CB 32 j0; C8 (wz dl); CB 24 j1; C8 (wz n); CB 376 j2] bs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_scratchA F m dl n.
  Proof.
    intros F A1 m dl n j0 j1 j2 bs (_ & (R1 & R2 & R3 & R4 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) & B & S & _).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exists j0, j1, j2; exact B|]. split; [exact S|].
    split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
    split; [exact Z3|]. split; [exact W3|]. split; [exact Z4| exact W4].
  Qed.
End CarryA.

Section AU_A02_Top.
  Context {rc : runConstT}.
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
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (** the arm statement's own variables and hypotheses *)
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable exit_kitA : mem -> Prop.
  (** the arm family has opD_uncompress at index 2 (11-15 A2A's Z2) *)
  Hypothesis Z2 : zstepD 2%N = @ZArmsD.opD_uncompress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.
  (** the stage site (         ) and the CALL site (mine), as published statements *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt librep hp AI glob_shzA.
  Hypothesis CALL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2A_call_stmtA_r2_stmt RESV librep hp AI glob_shzA.

  (** the CPS converse of bindD at implMDA (implF_bind_invA through mbind / ebind) *)
  Lemma implMDA_bindD_invA : forall {A B} RNG (mm : MD PStateA aptrA zt zobj A) (f : A -> MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    implMDA RNG (bindD mm f d) s Q ms ->
    implMDA RNG (mm d) s (fun r s' RNG' ms' => implMDA RNG' (f (fst r) (snd r)) s' Q ms') ms.
  Proof.
    intros A B RNG mm f d s Q ms H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA, bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mbind,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.ebind in *.
    apply implF_bind_invA in H.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_mono; [exact H|].
    intros [|[[a d'] s']] RNG' ms' H'; cbn in H' |- *; [exact I| exact H'].
  Qed.

  (** the CALL point's model in the arm's CPS form (the goal's literal shape) from the CALL statement's bindD form: the
      conversion (s2A_callM, the accounting's index) checked once here, over variables *)
  Lemma call_bridgeA : forall RNG (two : bool) (dl : Z) (inb : list Z) (d : DS) s Q ms,
    implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.s2A_callM RESV two dl inb)
                   (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD 2 r) d) s Q ms ->
    implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0
                          (fun hk => InflateHead.uncompress2_hm ivar_16 hk dl inb (zlength inb)))
                       (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A2_modelA.s2A_tailM RESV two (zlength inb) r) d) s
      (fun r s' RNG' ms' => implMDA RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 2) (fst r) (snd r)) s' Q ms') ms.
  Proof. intros RNG two dl inb d s Q ms H. exact (implMDA_bindD_invA RNG _ _ d s Q ms H). Qed.

  (** A1_fkwA.ax8A_bandA at this Section's hypotheses (explicit premise order) *)
  Lemma ax8A_bandM : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s (m m' : mem) c pre errv W,
    actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    munch W m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.band_ivsA F W -> disjoint_from W sp (Z.of_nat (cells_size frame)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m' c pre errv
    /\ presFA AI F (winArmA F) m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeepA pre m m'.
  Proof. intros. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.ax8A_bandA; eassumption. Qed.

  (** the head's geometry at the arm's entry (geoA), from the context, the opened invariant's heap and the staged-input block *)
  Lemma geo_entryA : forall F RNG st LA LBL (m : mem) p1 A1,
    actx_siteA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL) -> geoA F A1.
  Proof.
    intros F RNG st LA LBL m p1 A1 AOK ES1 ETOP HP INA.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p1 A1 8208 HP (In_LBa_l _ _ _ _ INA))
      as (_ & (ABK & _) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & T47 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (In_LBa_l _ _ _ _ INA) (In_LBa_fk _ _ _ _ INF) ltac:(cbv [to_ablock]; discriminate)) as DJ.
    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
    unfold ARM_STACK_A in ALS.
    split; [exact VBK|]. split; [exact FS|]. split; [exact VSZ|]. split; [lia|]. split; [exact ABK|].
    split; [lia|]. split; [lia|]. split; [exact AL|]. split; [exact AH|]. split; [exact A32|]. split; [exact FR32| exact ES1].
  Qed.


  (** HEAD STEP 0 (+0x1144 .. stage_bytes' entry): the walk's au2_s0 with its premises discharged from the arm's facts; the
      NULL branch is closed by sc_in / sc_out being non-zero *)
  Lemma head_s0 : forall F RNG (m : mem) (sin sout : Z) (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> ac_s1 F = ac_sp F ->
    ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> pslotsA F m -> pscratchA F m ->
    rw_cells psegs m AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz sin)] -> 0 < sin < 2^64 ->
    rw_cells psegs m AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz sout)] -> 0 < sout < 2^64 ->
    (forall m', munch [(SHO (ac_fr F) + 8, SHO (ac_fr F) + 9); (SHO (ac_fr F) + 12, SHO (ac_fr F) + 13)] m m' ->
       wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       rw_cells psegs m' (SHO (ac_fr F) + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 0)] ->
       rw_cells psegs m' (SHO (ac_fr F) + 12) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_STAGE) (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 (wz (ac_sp F)) (wz (V_A F)) (wz sin)
                  (wz 8192) (wz 2) x14 x15 x16 x17 x18 x19 (wz 2) x21 x22 (wz (SHO (ac_fr F))) x24 (wz (ac_fr F + 64)) (wz (V_A F))
                  x27 x28 x29 x30 x31)
             FR (wz AddrAU.f_stage_bytes) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
      (MS (mkR x1 (wz (ac_sp F)) x3 x4 x5 x6 x7 x8 (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (wz (SHO (ac_fr F))) x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m sin sout Q FR fc x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31
           AOK ES1 ETOP FP MI PSL PSC CIN SIR COUT SOR KC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFRS) as (SB0 & SB1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFR) as (FR0 & FR1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FV) as (V0 & V1).
    destruct (arm2_slotsA F m PSL) as (S440 & S424 & S176 & S56 & S368). rewrite ES1 in S440, S424, S176, S56, S368, ETOP.
    destruct (arm2_bandshA F m PSC) as (B8 & B12).
    destruct OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (EI & EO & _).
    assert (SHB0 : SHO (ac_fr F) = ac_fr F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
      by apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as VBK.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VBK.
    unfold ARM_STACK_A in *.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.au2_s0 FR fc (ac_sp F) (V_A F) (SHO (ac_fr F)) Q RNG m
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
              sin sout (ac_fr F + 64) _ _ x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31).
    all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE;
              clear - SB0 SB1 FR0 FR1 V0 V1 SIR SOR ALO ALS AAB AB47 AL AH; lia).
    - unfold A_V_SIZE in V1. lia.
    - left. rewrite SHB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      clear - VBK FS ALO ALS AL AH. Z.div_mod_to_equations. lia.
    - right. rewrite SHB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      clear - FR0. Z.div_mod_to_equations. lia.
    - right. rewrite SHB0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      clear - FR0. Z.div_mod_to_equations. lia.
    - exact MI.
    - exact B8.
    - exact B12.
    - exact S440.
    - rewrite EI. exact CIN.
    - exact S424.
    - rewrite EO. exact COUT.
    - exact S176.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
    - rewrite EI. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
    - rewrite EO. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG| lia| lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia].
    - intros m' NZ1 NZ2 MU WM MI' C8' C12'. exact (KC m' MU WM MI' C8' C12').
  Qed.

  (** target_run's fake frame's shadow lies below the arm's stack *)
  Lemma frsh_below_spA : forall F, actx_siteA F -> SHO (ac_fr F) + 256 <= ac_sp F.
  Proof.
    intros F AOK. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as VBK.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VBK.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *.
    clear - VBK FS ALO ALS AL AH. Z.div_mod_to_equations. lia.
  Qed.

  (** the allocation-phase invariant at the arm's entry: no new block, the arm's sp = ac_sp F, no own frame *)
  Lemma ax8A_entry : forall F RNG (d : DS) s m c LA LBL errv,
    actx_siteA F -> arm_room d -> dinv d ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m d d LA LBL (pws c)
      (ac_sp F) [] 0 d s m c [] errv.
  Proof.
    intros F RNG d s m c LA LBL errv AOK AR DI MO.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A. cbn [app].
    split; [exact MO|].
    split; [apply rw_cells_nilA; unfold ARM_STACK_A in *; lia|].
    split; [cbn; lia|].
    split; [unfold ARM_STACK_A in *; lia|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_refl|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.mfA_refl; destruct AR as (PC & _); exact PC|].
    split; [exact DI|]. split; [reflexivity|].
    split; [exact LR| eapply arena_chain_blocks_ofA; exact CH].
  Qed.
  (** arm-local (         ): A_ipushKA.ax20A_stage with the stage site's write set and wmono ALSO given to the continuation:
      the r2 inline arm's locals band (in winArmA, so not kept by ax8A's presFA) is carried across stage_bytes by them *)
  Lemma ax20A_stageM : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c errv (DI : Z)
      {B} (k : list Z -> MD PStateA aptrA zt zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c [] errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    rw_cells psegs m AddrAU.d_sc_in [C8 (wz DI)] -> 0 <= DI -> DI + 8192 <= ATOP -> scr_ivsA LA2 [(DI, DI + 8192)] ->
    ac_sp F - ARM_STACK_A + 4096 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A <= sp -> sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    (forall (inb : list Z) (d' : DS) (RNG' : footprint) (m' : mem) (c' : vmc)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG' m0 d0 d2 LA2 LBL ps sp frame K d' s m' c' [] errv ->
       mv_h c' = mv_h c -> mv_arena c' = mv_arena c -> A_hsiteA.dkeepA d d' ->
       zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m' DI (to_bytes inb) -> frm0 fc' ->
       munch [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (DI, DI + 8192); (sp - (48 + 4096), sp)] m m' ->
       wmono psegs m m' ->
       implMDA RNG' (k inb d') s Q
         (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (zlength inb)) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
             FR' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD (stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_ZBUF) k d) s Q
      (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz DI) (wz 8192) (wz 2) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.A_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c errv DI B k Q FR fc
           ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 CIN DI0 DIT SIN SPW SP16 RA2 FC KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DIV & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F ([] ++ LA2) LBL) in HP. cbn [app] in HP, MO0.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* ==== the site ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { exact (STAGE F RNG d s m c LA2 LBL errv 0%nat DI K_ZBUF sp ra x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                   x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MO0 DIV PLP ltac:(lia) CIN ltac:(lia) (or_intror eq_refl)
                   ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A; lia) ltac:(lia) SP16 RA2 FC). }
    cbv beta. intros [inb d'] s' RNG' ms' (FPLE & -> & PO).
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & c' & -> & FC' & MO'
                    & MH & MA & DK & MF' & DI' & LEN & BY & DB & PR & MU & WM).
    cbn [fst snd].
    pose proof DK as (KP & KC' & KF & KH & KT & KA & KB & _).
    match type of MU with munch ?W _ _ => set (W0 := W) in MU end.
    assert (EW : W0 = [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (DI, DI + 8192); (sp - (48 + 4096), sp)])
      by (subst W0; reflexivity).
    clearbody W0. subst W0.
    assert (WA : warmA F [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (DI, DI + 8192); (sp - (48 + 4096), sp)]
                   [(DI, DI + 8192)]).
    { apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply warmA_cons_scr; [left; reflexivity|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    eapply KC; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le; exact FPLE| | exact MH| exact MA| exact DK| exact LEN| exact BY| exact DB| exact FC'| exact MU| exact WM].
    (* ==== the invariant at the new state ==== *)
    split; [exact MO'|]. split.
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. cbn [disjoint_from].
      unfold VSIZE in *. repeat split; lia. }
    split; [exact FSZ|]. split; [exact SPL4|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR0| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.presFA_armA_of_VA; exact PR]. }
    split; [rewrite KH; exact EH|]. split; [rewrite KT; exact ET|]. split; [rewrite KB; exact EB|].
    split; [rewrite KA; exact EA|].
    split; [replace K with (K + 0) by lia; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_trans; [exact MF| exact MF'| lia| lia]|].
    split; [exact DI'|]. split; [unfold pws; rewrite MH; exact PWS|].
    split; [| exact ABO2].
    eapply (librep_frame_armA librep AI LR_FRAME F RNG _ [(DI, DI + 8192)] s LA2 LBL m m'); try eassumption.
  Qed.

  (** arm-local (         ): A1_axA.ax8A_u8cM with the model's own dsl_u8 in place of dsl_choice n: one dsl_u8 CALL at the
      invariant for each byte of the r2 AU arm 2's inlined dsl_bounded (two dsl_u8 calls and the inline mod) *)
  Lemma ax8A_u8M : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv
      {B} (k : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) -> 0 <= K ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096 + 16 <= sp ->
    (forall (m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (x1' x11' x12' x13' x14' x15' : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps sp frame K
         (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)) s m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c)) pre errv ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.kstepA AI F pre m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 24); (sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)) ->
       implMDA RNG (k (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d))) s Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1' (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)))) x11' x12' x13' x14' x15' x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 k d) s Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.A_DSL_U8F) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv B k Q FR fc
           ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AX AOK FP PLP K0 SPLO KC.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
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
    (* ==== the model: dsl_u8 = u8DA ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA); [intros st0; reflexivity|].
    (* ==== the machine: dsl_u8 (A_u8FW.dsl_u8_specA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG sp (V_A F) c (to_bytes (d_prog d)) (ac_lo F) m FR fc);
        [ exact V | exact PB | exact MI | exact PRE | exact STL | lia | lia
        | right; unfold VSIZE in *; lia | rewrite E1, E2; lia | exact PL0 | exact SHB0 | exact SZV0
        | exact SZP0 | exact RV0 | exact RP0 | exact VIM0
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
        | exact FIMG | exact FV | exact FVS
        | rewrite E1, E2; apply RPG; lia | rewrite E1, E2; apply RPG; lia ]. }
    intros ms' POST. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_postA in POST.
    destruct POST as (x1' & x11' & x12' & x13' & x14' & x15' & m' & -> & MU & WM & MI' & V' & PB' & ST' & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_u8_close librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
                F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m m' c pre errv AX AOK K0 SPLO V' MI' ST' MU WM)
      as (UV & AX' & KS).
    eapply KC; [exact AX'| exact KS| exact MU| exact WM| exact UV].
  Qed.

  (** THE ARM (DEV, in progress): arm_stmtAxT 2 *)
  Lemma arm2_T : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf
                   librep hp AI glob_shzA exit_kitA 2%N.
  Proof.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 ETOP FP MI PSL PSC DI AR RV NOK NLE NSK NB Egp Etp Es6 Es4 FC XK SM2 TRR.
    subst gp tp s6 s4.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zlib_targetD].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.z_stepD. cbn [N.eqb Pos.eqb].
    rewrite Z2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A2_modelA.opD_uncompressA_split.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    destruct MI as (c & MC). apply (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)) in MC.
    destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MIm & _).
    fold (LBa F LA LBL) in HP.
    pose proof SCR as (TIN & TOUT & TD & TW & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & SIN & SOUT & SD & SWN & J1 & J2 & J3).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG tget
             (fun d0 => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d0, d0))); [intros st0; reflexivity|].
    cbn [fst snd]. rewrite TIN, TOUT. cbn [negb andb].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.A2_modelA.s2A_bodyM.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof (ax8A_entry F RNG d s m c LA LBL errv ASITE (proj1 AR) DI MO) as AX0.
    pose proof (frsh_below_spA F ASITE) as SBSP.
    assert (INA1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    assert (INA2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ INA1))
      as (BA1 & _ & BA1').
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ INA2))
      as (BA2 & _ & BA2').
    cbn in BA1, BA1', BA2, BA2'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BA1, BA2.
    pose proof (@ATOP_hi rc) as AH.
    (* the frame-side facts carried to the call point (the carry kit) *)
    pose proof (geo_entryA F RNG _ LA LBL m p1 A1 ASITE ES1 ETOP HP INA1) as GEO.
    pose proof (geo_linA F A1 GEO) as (GL0 & GL1 & GL2 & GL3 & GL4 & _ & GL6 & GL7).
    pose proof (scrkA_of_pscratchA F m PSC) as SK0.
    pose proof PSC as (_ & _ & _ & _ & (jb & BAND0) & FKB0 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. rewrite ES1.
    change (Z_to_bv 64 (A_ARM_ENTRY 2%N)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_ENTRY).
    eapply (head_s0 F RNG m (A1 + 16) (A2 + 16)); try eassumption.
    1-2: lia.
    intros m1 MU1 WM1 MI1 Z8 Z12.
    pose proof (carry_headA F A1 m m1 jb GEO PSL SK0 BAND0 FKB0 MU1 WM1 Z8 Z12) as BND1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* the allocation-phase invariant after the two shadow stores (band shadow) *)
    assert (AXB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m d d LA LBL (pws c)
                    (ac_sp F) [] 0 d s m1 c [] errv
                  /\ presFA AI F (winArmA F) m m1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_lemA.nkeepA [] m m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.ax8A_bandA; try eassumption.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.band_ivsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N.
        repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| right; lia]).
      - cbn [disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size]. repeat split; right; lia. }
    destruct AXB as (AX1 & PR1 & _).
    (* ==== stage_bytes(V, sc_in, 8192, K_ZBUF) ==== *)
    assert (SIN1 : rw_cells psegs m1 AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))]).
    { eapply rw_cells_transport; [exact SIN| exact MU1| exact WM1|]. cbn [disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div (ac_fr F)) as SD0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SD0.
      pose proof FP as (_ & _ & _ & _ & _ & _ & _ & FFR & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFR) as (FR0 & _).
      rewrite SD0. clear - FR0. Z.div_mod_to_equations. repeat split; left; lia. }
    assert (SCRIV : scr_ivsA LA [(A1 + 16, A1 + 16 + 8192)]).
    { intros iv [<-|[]]. exists (p1, A1, 8208). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [| lia].
      unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
      cbn. right; right; left; reflexivity. }
    pose proof ASITE as (A32 & _).
    eapply ax20A_stageM; try eassumption.
    - exact (proj2 AR).
    - lia.
    - lia.
    - lia.
    - unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A. lia.
    - clear - A32. Z.div_mod_to_equations. lia.
    - vm_compute. reflexivity.
    - intros inb d1 RNG1 m2 c1 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FR1 fc1 FPK1 AX2 MH1 MA1 DK1 LEN1 BYT1 BB1 FC1 MUS WMS.
      assert (FP1 : fpA F RNG1).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1);
          [exact ASITE| exact HP| exact FPK1| exact FP]. }
      assert (LENB : Z.of_nat (length (to_bytes inb)) <= 8192) by (unfold to_bytes; rewrite length_map; exact LEN1).
      pose proof (carry_stageA F A1 [CB 448 jb] (to_bytes inb) m1 m2 GEO BND1 eq_refl MUS WMS BB1) as BND2.
      (* ==== dsl_bounded(SC_OUT): inlined as two dsl_u8 calls and the mod ==== *)
      unfold DslPrimD.dsl_bounded, DslPrimD.dsl_u16.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_STAGE; first [lia| vm_compute; reflexivity]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.au2_s1a FR1 fc1 (ac_sp F) (V_A F) (SHO (ac_fr F))).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      pose proof ASITE as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
      destruct DK1 as (EPROG1 & _).
      eapply ax8A_u8M; try eassumption.
      + rewrite EPROG1. exact (proj2 AR).
      + lia.
      + lia.
      + intros m3 y1 y11 y12 y13 y14 y15 AX3 KS3 MU3 WM3 UV3.
        pose proof (carry_VSA F A1 [CB 448 jb] (to_bytes inb) m2 m3 _ GEO BND2 eq_refl LENB MU3 WM3
                      ltac:(repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; unfold A_V_SIZE; lia)) as BND3.
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_U8A; first [lia| vm_compute; reflexivity]).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.au2_s1b FR1 fc1 (ac_sp F) (V_A F) (SHO (ac_fr F))).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        eapply ax8A_u8M; try eassumption.
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA.
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d1 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d1);
            cbn; rewrite EPROG1; exact (proj2 AR).
        * lia.
        * lia.
        * intros m4 z1 z11 z12 z13 z14 z15 AX4 KS4 MU4 WM4 UV4.
          pose proof (carry_VSA F A1 [CB 448 jb] (to_bytes inb) m3 m4 _ GEO BND3 eq_refl LENB MU4 WM4
                        ltac:(repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; unfold A_V_SIZE; lia)) as BND4.
          (* ==== the u16 mod 16385, dlen := dl, slen := n (au2_s1c) ==== *)
          rewrite UV3, UV4.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even
            by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_U8B; first [lia| vm_compute; reflexivity]).
          pose proof BND4 as (PS4 & SK4 & BD4 & BS4 & DB4).
          destruct (arm2_slotsA F m4 PS4) as (_ & _ & _ & S56 & _). rewrite ES1 in S56.
          destruct (band_splitA m4 _ jb BD4) as (bj0 & w1 & bj1 & w2 & bj2 & B0 & B1 & B2 & B3 & B4).
          pose proof AX4 as (MO4 & _).
          pose proof MO4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI4 & _).
          pose proof FP1 as (FSTK1 & _ & _ & _ & _ & _ & _ & FFR1 & _).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.au2_s1c FR1 fc1 (ac_sp F) (V_A F) (SHO (ac_fr F)) _ RNG1 m4 (zlength inb) _ _
                    (ac_fr F + 64) (ac_fr F + 96) w1 w2).
          -- apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range.
          -- apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range.
          -- clear - LEN1. unfold zlength in *. lia.
          -- clear - GL7. lia.
          -- clear - GL4. lia.
          -- clear - GL0. lia.
          -- clear - GL1 GL4. lia.
          -- clear - GL0. lia.
          -- clear - GL1 GL4. lia.
          -- clear - GL0. left. lia.
          -- clear - GL1. left. lia.
          -- clear - GL1. left. lia.
          -- exact MI4.
          -- eapply rw_cells_eqaddrA; [exact B1| lia].
          -- exact S56.
          -- eapply rw_cells_eqaddrA; [exact B3| lia].
          -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia].
          -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| clear - ALS; lia| clear - ETOP ES1; lia].
          -- eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia].
          -- intros m5 z11' z12' MU5 WM5 MI5 CD5 CN5.
             apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
             cbn [fst snd]. cbv zeta.
             match goal with |- context [(Z.to_N ?x mod ?c)%N] => replace c with 16385%N by (vm_compute; reflexivity) end.
             apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
             apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
             (* the model's dl = the stored dlen *)
             match goal with |- context [Z.of_N ((Z.to_N (?p + 256 * ?q) mod 16385)%N)] =>
               assert (RP : 0 <= p < 256) by apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range;
               assert (RQ : 0 <= q < 256) by apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range;
               assert (EDL : Z.of_N ((Z.to_N (p + 256 * q) mod 16385)%N) = (p + 256 * q) mod 16385)
                 by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity);
               rewrite EDL; pose proof (Z.mod_pos_bound (p + 256 * q) 16385 ltac:(lia)) as DLR
             end.
             assert (B2' : rw_cells psegs m4 (ac_fr F + 72) [CB 24 bj1]) by (eapply rw_cells_eqaddrA; [exact B2| lia]).
             assert (B4' : rw_cells psegs m4 (ac_fr F + 104) [CB 376 bj2]) by (eapply rw_cells_eqaddrA; [exact B4| lia]).
             pose proof (carry_s1cA F A1 (to_bytes inb) m4 m5 bj0 bj1 bj2 _ _ GEO PS4 SK4 BS4 DB4 LENB B0 B2' B4'
                           MU5 WM5 CD5 CN5) as BND5.
             (* ==== the allocation-phase invariant after the two band stores ==== *)
             assert (BIV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.band_ivsA F
                             [(ac_fr F + 64, ac_fr F + 64 + 8); (ac_fr F + 96, ac_fr F + 96 + 8)]).
             { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.band_ivsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N.
               repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| left; lia]). }
             assert (DJ5 : disjoint_from [(ac_fr F + 64, ac_fr F + 64 + 8); (ac_fr F + 96, ac_fr F + 96 + 8)] (ac_sp F)
                             (Z.of_nat (cells_size []))).
             { cbn [disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size]. clear - GL1. repeat split; right; lia. }
             destruct (ax8A_bandM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ASITE AX4 MU5 WM5 MI5 BIV DJ5) as (AX5 & PR5 & _).
             (* ==== dsl_flag ==== *)
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_axA.ax8A_flagM; try eassumption.
             ++ rewrite !u8DA_progA, EPROG1. exact (proj2 AR).
             ++ clear - MI5. lia.
             ++ clear - ALS. lia.
             ++ intros m6 x1f x5f x11f x12f x13f x14f x15f x16f x17f AX6 MU6 WM6 PR6.
                pose proof (carry_VSA F A1 _ (to_bytes inb) m5 m6 _ GEO BND5 eq_refl LENB MU6 WM6
                              ltac:(repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; unfold A_V_SIZE; lia)) as BND6.
                pose proof AX6 as (MO6 & _ & _ & _ & PR06 & _ & _ & _ & _ & MF6 & DI6 & _). cbn [app] in MO6.
                pose proof BND6 as (PS6 & _ & _ & _ & DB6).
                rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even
                  by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_FLAG; first [lia| vm_compute; reflexivity]).
                change (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.AU_UU_RET_FLAG)
                  with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.A2_CALL_PC).
                (* ==== the CALL site (a2A_call_stmtA_r2) at dsl_flag's return ==== *)
                pose proof (CALL F) as HC. rewrite ES1 in HC.
                apply call_bridgeA.
                eapply HC.
                ** exact AOK.
                ** reflexivity.
                ** clear - ETOP ES1. lia.
                ** exact FP.
                ** exact FPK1.
                ** exact MO6.
                ** exact ELA.
                ** exact PS6.
                ** exact (a2_scratchA_ofA F A1 m6 _ _ bj0 bj1 bj2 (to_bytes inb) BND6).
                ** exact PR06.
                ** exact DB6.
                ** exact BYT1.
                ** exact LEN1.
                ** clear - DLR. lia.
                ** exact DI6.
                ** exact (proj1 AR).
                ** exact MF6.
                ** clear - MF6. lia.
                ** exact (proj2 AR).
                ** exact NOK.
                ** exact NLE.
                ** exact NSK.
                ** exact NB.
                ** exact RV.
                ** exact SM2.
                ** exact TRR.
                ** exact FC1.
  Qed.
End AU_A02_Top.

(* ===================================================================================================================== *)
(** ** THE ROW: AU_A02 at the LibRepA instance (RA-1 edition 2; the fixed statement D17b/DUAU/Tr2/Seg/AU_A02.v         )  *)
(* ===================================================================================================================== *)
Section AU_A02_Row.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
  #[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
  (** the instance's representation laws (                 REPL / RL; LR_* by LibRepAP.LIB_LAWS_A_ok) *)
  Hypothesis RL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  (** the kits' instance facts (                open obligations: GS_FRAME, ACI_* (LAWS ed.2 fields), MSETF, AMC) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (** the arm family has opD_uncompress at index 2 (11-15 A2A's Z2) *)
  Hypothesis Z2 : zstepD 2%N = @ZArmsD.opD_uncompress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.
  (** the budget and block keeps at 2 (                 BKk / BKKk, by BudConcA / BlkConcA at the composition) *)
  Hypothesis BK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.
  Hypothesis BKK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.
  (** the stage site (         ) and the CALL site, as published statements, at the instance *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIB HPA AI glob_shzA.
  Hypothesis CALL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2A_call_stmtA_r2_stmt RESV LIB HPA AI glob_shzA.

  Theorem AU_A02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A02.AU_A02_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                     AI glob_shzA exit_kitA.
  Proof.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ RL) as LL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A02.AU_A02_stmt.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_ofT0; [exact BK2| exact BKK2|].
    eapply arm2_T; try eassumption.
    all: first [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frameA _ _ LL)
               | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_vmA _ _ LL)
               | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_arenaA _ _ LL) ].
  Qed.
End AU_A02_Row.
