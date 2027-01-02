(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzqS GzqM GzqLeaf GzReadM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzDpostSeqP ZliftSKitP ZliftThenP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzHandleSU GzDirectSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDirectKeepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU GzRocDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDirectWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma gzd_nolook_run : forall garb g (d : DS), GzqS.gzdirect_looks g = false ->
  GzqM.gzdirect_hm (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) = Prog.MRet ((GzqS.gzdirect_m g, g), ZHooksS.gs0 d).
Proof.
  intros garb g d GL. unfold GzqM.gzdirect_hm. rewrite GL. rewrite ZIface.sbind_ret_l. reflexivity.
Qed.

 
Lemma gzd_implMU : forall (A : Type) (model : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (r : A) (d : DS)
    (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt psegsUS (Q (r, d) st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                           (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
Lemma gzd_cells : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m p [C4 (Z_to_bv 64 (gz_have g))]
  /\ rw_cells psegsUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
  /\ rw_cells psegsUS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
  /\ rw_cells psegsUS m (p + 72) [C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsUS m p _ 0 1 Hc) as K0.
  pose proof (GzqRepCellsP.rw_cells_slice psegsUS m p _ 4 1 Hc) as K4.
  pose proof (GzqRepCellsP.rw_cells_slice psegsUS m p _ 11 1 Hc) as K11.
  pose proof (GzqRepCellsP.rw_cells_slice psegsUS m p _ 13 1 Hc) as K13.
  assert (K0' : rw_cells psegsUS m (p + 0) [C4 (Z_to_bv 64 (gz_have g))]) by exact K0.
  rewrite Z.add_0_r in K0'.
  split; [exact K0'|]. split; [exact K4|]. split; [exact K11 | exact K13].
Qed.

 
Lemma gzd_swrap32_range : forall x, - 2 ^ 31 <= bv_swrap 32 x < 2 ^ 31.
Proof.
  intros x. unfold bv_swrap, bv_wrap.
  assert (HM : bv_modulus 32 = 2 * 2 ^ 31) by reflexivity.
  assert (HH : bv_half_modulus 32 = 2 ^ 31) by reflexivity.
  rewrite HM, HH.
  pose proof (Z.mod_pos_bound (x + 2 ^ 31) (2 * 2 ^ 31) ltac:(lia)) as B. lia.
Qed.
Lemma gzd_swrap32_small : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x H. unfold bv_swrap, bv_wrap.
  assert (HM : bv_modulus 32 = 2 * 2 ^ 31) by reflexivity.
  assert (HH : bv_half_modulus 32 = 2 ^ 31) by reflexivity.
  rewrite HM, HH. rewrite Z.mod_small by lia. lia.
Qed.
Lemma gzd_swrap32_nz : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> bv_swrap 32 x <> 0.
Proof.
  intros x R N. unfold bv_swrap, bv_wrap.
  assert (HM : bv_modulus 32 = 2 * 2 ^ 31) by reflexivity.
  assert (HH : bv_half_modulus 32 = 2 ^ 31) by reflexivity.
  rewrite HM, HH. intros E. Z.div_mod_to_equations. lia.
Qed.
Lemma gzd_c4_norm : forall (m : mem) A x,
  rw_cells psegsUS m A [C4 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C4 (Z_to_bv 64 (bv_swrap 32 x))].
Proof.
  intros m A x H.
  assert (E : bv_unsigned (Z_to_bv 64 x) mod 2 ^ 32 = bv_unsigned (Z_to_bv 64 (bv_swrap 32 x)) mod 2 ^ 32).
  { rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
    change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia. }
  exact (Stdio_pure.rw_cells_C4_eq psegsUS m A [] _ (Z_to_bv 64 (bv_swrap 32 x)) [] E H).
Qed.

 
 
 
Lemma gzd_looks_facts : forall g, GzqS.gzdirect_looks g = true ->
  gz_mode g = GZ_READ /\ gz_how g = 0 /\ gz_have g = 0.
Proof.
  intros g GL. unfold GzqS.gzdirect_looks, LOOK in GL.
  apply Bool.andb_true_iff in GL. destruct GL as [GL G3]. apply Bool.andb_true_iff in GL. destruct GL as [G1 G2].
  apply Z.eqb_eq in G1. apply Z.eqb_eq in G2. apply Z.eqb_eq in G3. split; [exact G1|]. split; [exact G2 | exact G3].
Qed.

 
Lemma gzd_skip_n : forall g, GzReadM.gz_rhinv g ->
  0 <= Z.min (gz_have g) (gz_skip g) <= gz_have g /\ Z.min (gz_have g) (gz_skip g) <= gz_skip g.
Proof.
  intros g H. unfold GzReadM.gz_rhinv in H.
  destruct H as (_ & _ & _ & HV & _ & _ & _ & HS & _). lia.
Qed.
Lemma gzd_skip_haveE : forall g,
  gz_have (GzReadM.gz_skip_have_m g) = gz_have g - Z.min (gz_have g) (gz_skip g).
Proof. reflexivity. Qed.
Lemma gzd_skip_nextE : forall g,
  gz_next (GzReadM.gz_skip_have_m g) = gz_next g + Z.min (gz_have g) (gz_skip g).
Proof. reflexivity. Qed.
Lemma gzd_skip_modeE : forall g, gz_mode (GzReadM.gz_skip_have_m g) = gz_mode g.
Proof. reflexivity. Qed.
Lemma gzd_skip_same_blocks : forall g, GzStateRebuildP.gz_same_blocks g (GzReadM.gz_skip_have_m g).
Proof.
  intros g. unfold GzStateRebuildP.gz_same_blocks. repeat split; try reflexivity. left. reflexivity.
Qed.
Lemma gzd_skip_win : forall g, GzReadM.gz_rhinv g ->
  GzStateP.gz_win_in (gz_out_live g) (gz_out_live (GzReadM.gz_skip_have_m g)).
Proof.
  intros g H. pose proof (gzd_skip_n g H) as (N0 & N1).
  pose proof H as HM. unfold GzReadM.gz_rhinv in HM. destruct HM as (MR & _).
  unfold GzStateP.gz_win_in, gz_out_live.
  rewrite gzd_skip_modeE, gzd_skip_haveE, gzd_skip_nextE.
  rewrite (proj2 (Z.eqb_eq _ _) MR).
  destruct (Z.ltb_spec 0 (gz_have g - Z.min (gz_have g) (gz_skip g))) as [P|P]; [|left; reflexivity].
  right. destruct (Z.ltb_spec 0 (gz_have g)) as [P2|P2]; [|lia]. cbn [fst snd]. lia.
Qed.
Lemma gzd_skip_rest : forall (gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
    (m : mem) (L : N -> option block) p g pa ma ia oa,
  GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa -> GzReadM.gz_rhinv g ->
  GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p (GzReadM.gz_skip_have_m g) pa ma ia oa.
Proof.
  intros gz_defrep gz_infrep m L p g pa ma ia oa HR HI.
  apply (GzStateP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m L p g (GzReadM.gz_skip_have_m g) pa ma ia oa HR);
    try reflexivity.
  exact (gzd_skip_win g HI).
Qed.
Lemma gzd_s64_small : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (Z.ltb_spec (x mod 2 ^ 64) (2 ^ 63)); Z.div_mod_to_equations; lia.
Qed.
Lemma gzd_bv_mod_add : forall a b, Z_to_bv 64 (a mod 2 ^ 64 + b) = Z_to_bv 64 (a + b).
Proof.
  intros a b. rewrite <- (Z_to_bv_mod64 (a mod 2 ^ 64 + b)). rewrite <- (Z_to_bv_mod64 (a + b)).
  rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.
 
Lemma gzd_next_live_rd : forall g, GzStateP.gz_rd g = true -> GzStateP.gz_next_live g = (0 <? gz_have g).
Proof. intros g H. unfold GzStateP.gz_next_live. rewrite H. reflexivity. Qed.
 
Lemma gzd_next_store : forall g oa nx, GzReadM.gz_rhinv g ->
  GzStateP.gz_next_live (GzReadM.gz_skip_have_m g) = true ->
  Z_to_bv 64 ((if GzStateP.gz_next_live g then oa + gz_next g else nx) mod 2 ^ 64 + Z.min (gz_have g) (gz_skip g))
  = Z_to_bv 64 (oa + gz_next (GzReadM.gz_skip_have_m g)).
Proof.
  intros g oa nx HI NL'.
  pose proof (gzd_skip_n g HI) as (N0 & _).
  pose proof HI as HX. unfold GzReadM.gz_rhinv in HX. destruct HX as (HX1 & _).
  assert (RD1 : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; apply Z.eqb_eq; exact HX1).
  assert (RD1' : GzStateP.gz_rd (GzReadM.gz_skip_have_m g) = true)
    by (unfold GzStateP.gz_rd; rewrite gzd_skip_modeE; apply Z.eqb_eq; exact HX1).
  rewrite (gzd_next_live_rd _ RD1') in NL'. rewrite gzd_skip_haveE in NL'. apply Z.ltb_lt in NL'.
  assert (NLg : GzStateP.gz_next_live g = true).
  { rewrite (gzd_next_live_rd _ RD1). apply Z.ltb_lt. clear - NL' N0. lia. }
  rewrite NLg. rewrite gzd_bv_mod_add. rewrite gzd_skip_nextE. rewrite Z.add_assoc. reflexivity.
Qed.
 
Lemma gzd_skip_rhinv : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzReadM.gz_skip_have_m g).
Proof.
  intros g H. pose proof (gzd_skip_n g H) as (N0 & N1).
  unfold GzReadM.gz_rhinv in H |- *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                 & H19).
  change (gz_have (GzReadM.gz_skip_have_m g)) with (gz_have g - Z.min (gz_have g) (gz_skip g)).
  change (gz_next (GzReadM.gz_skip_have_m g)) with (gz_next g + Z.min (gz_have g) (gz_skip g)).
  change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g - Z.min (gz_have g) (gz_skip g)).
  change (gz_size (GzReadM.gz_skip_have_m g)) with (gz_size g).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [lia|].
  split; [intros P; specialize (H5 ltac:(lia)); lia|].
  split; [exact H6|]. split; [exact H7|]. split; [lia|]. split; [exact H9|]. split; [exact H10|].
  split; [exact H11|]. split; [exact H12|]. split; [exact H13|]. split; [exact H14|]. split; [exact H15|].
  split; [exact H16|]. split; [exact H17|]. split; [exact H18 | exact H19].
Qed.
Lemma gzd_skip_ranges : forall g, GzReadM.gz_rhinv g -> gz_ranges g -> gz_ranges (GzReadM.gz_skip_have_m g).
Proof.
  intros g H R. pose proof (gzd_skip_n g H) as (N0 & N1).
  unfold gz_ranges in R |- *.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                 & R19 & R20 & R21 & R22 & R23).
  pose proof R23 as PB. unfold gz_posbound, GZ_OFF_MAX in PB. destruct PB as ((PB1 & PB2) & PB3).
  unfold gz_u32, gz_s64 in R1, R2, R18.
  assert (EP : SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)) = gz_pos g + Z.min (gz_have g) (gz_skip g))
    by (apply gzd_s64_small; lia).
  split; [unfold gz_u32; change (gz_have (GzReadM.gz_skip_have_m g)) with (gz_have g - Z.min (gz_have g) (gz_skip g));
          lia|].
  split; [unfold gz_s64;
          change (gz_pos (GzReadM.gz_skip_have_m g)) with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)));
          rewrite EP; lia|].
  split; [exact R3|]. split; [exact R4|]. split; [exact R5|]. split; [exact R6|]. split; [exact R7|].
  split; [exact R8|]. split; [exact R9|]. split; [exact R10|]. split; [exact R11|]. split; [exact R12|].
  split; [exact R13|]. split; [exact R14|]. split; [exact R15|]. split; [exact R16|]. split; [exact R17|].
  split; [unfold gz_s64; change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g - Z.min (gz_have g) (gz_skip g));
          lia|].
  split; [exact R19|]. split; [exact R20|]. split; [exact R21|]. split; [exact R22|].
  unfold gz_posbound, GZ_OFF_MAX.
  change (gz_have (GzReadM.gz_skip_have_m g)) with (gz_have g - Z.min (gz_have g) (gz_skip g)).
  change (gz_pos (GzReadM.gz_skip_have_m g)) with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g - Z.min (gz_have g) (gz_skip g)).
  rewrite EP. lia.
Qed.
Lemma gzd_skip_pos : forall g, GzReadM.gz_rhinv g -> gz_ranges g ->
  gz_pos (GzReadM.gz_skip_have_m g) = gz_pos g + Z.min (gz_have g) (gz_skip g).
Proof.
  intros g H R. pose proof (gzd_skip_n g H) as (N0 & N1).
  unfold gz_ranges in R.
  destruct R as (R1 & R2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R18 & _ & _ & _ & _ & R23).
  unfold gz_posbound, GZ_OFF_MAX in R23. destruct R23 as ((PB1 & PB2) & PB3).
  unfold gz_u32, gz_s64 in R1, R2, R18.
  change (gz_pos (GzReadM.gz_skip_have_m g)) with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  apply gzd_s64_small. lia.
Qed.

 
 
 
Lemma gzd_rw_cells_app_at : forall (m : mem) A cs1 cs2 B,
  rw_cells psegsUS m A cs1 -> rw_cells psegsUS m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegsUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 B H1 H2 E. subst B.
  apply (proj2 (Stdio_pure.rw_cells_app psegsUS m A cs1 cs2)). split; assumption.
Qed.
Local Ltac gzd_sz := cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn app] in *; lia.
Lemma gzd_cells_take : forall (m m2 : mem) p gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    (nxv : Z),
  rw_cells psegsUS m p (GzStateP.gz_cells gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  Frame.munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m2 ->
  Frame.wmono psegsUS m m2 ->
  rw_cells psegsUS m2 p [C4 (Z_to_bv 64 (gz_have (GzReadM.gz_skip_have_m gl)))] ->
  rw_cells psegsUS m2 (p + 8) [C8 (Z_to_bv 64 nxv)] ->
  rw_cells psegsUS m2 (p + 16) [C8 (Z_to_bv 64 (gz_pos (GzReadM.gz_skip_have_m gl)))] ->
  rw_cells psegsUS m2 (p + 112) [C8 (Z_to_bv 64 (gz_skip (GzReadM.gz_skip_have_m gl)))] ->
  (GzStateP.gz_next_live (GzReadM.gz_skip_have_m gl) = true ->
   Z_to_bv 64 nxv = Z_to_bv 64 (oa + gz_next (GzReadM.gz_skip_have_m gl))) ->
  rw_cells psegsUS m2 p
    (GzStateP.gz_cells (GzReadM.gz_skip_have_m gl) pa ma ia oa nxv st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m m2 p gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 nxv Hc MU WM K0 K2 K3 KS HN.
  pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1].
  cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
  set (cs := GzStateP.gz_cells gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
  assert (AG : forall i j,
            (forall a, p + Z.of_nat (cells_size (firstn i cs)) <= a
                       < p + Z.of_nat (cells_size (firstn i cs)) + Z.of_nat (cells_size (firstn j (skipn i cs))) ->
                       0 <= a < 2 ^ 64 /\ ~ (p <= a < p + 4) /\ ~ (p + 8 <= a < p + 24)
                       /\ ~ (p + 112 <= a < p + 120)) ->
            rw_cells psegsUS m2 (p + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j HA.
    apply (GzStateP.rw_cells_agree psegsUS m m2 _ _ (GzqRepCellsP.rw_cells_slice psegsUS m p cs i j Hc) WM).
    intros a Ha. destruct (HA a Ha) as (R & N1 & N2 & N3). apply MU. cbn [Frame.outside].
    rewrite wa_unsigned by lia. repeat split; lia. }
  assert (S1 : rw_cells psegsUS m2 (p + 4) [CB 4 pad1]).
  { refine (AG 1%nat 1%nat _). intros a Ha. unfold cs in Ha. gzd_sz. }
  assert (S4 : rw_cells psegsUS m2 (p + 24) (firstn 18 (skipn 4 cs))).
  { refine (AG 4%nat 18%nat _). intros a Ha. unfold cs in Ha. gzd_sz. }
  assert (S23 : rw_cells psegsUS m2 (p + 120) (skipn 23 cs)).
  { refine (AG 23%nat 40%nat _). intros a Ha. unfold cs in Ha. gzd_sz. }
  set (g' := GzReadM.gz_skip_have_m gl) in *.
  assert (K2' : rw_cells psegsUS m2 (p + 8) [GzStateP.c8 (if GzStateP.gz_next_live g' then oa + gz_next g' else nxv)]).
  { destruct (GzStateP.gz_next_live g') eqn:NL; [unfold GzStateP.c8; rewrite <- (HN eq_refl) | ]; exact K2. }
  set (cs' := GzStateP.gz_cells g' pa ma ia oa nxv st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  change cs' with (firstn 1 cs' ++ (firstn 1 (skipn 1 cs') ++ (firstn 1 (skipn 2 cs') ++ (firstn 1 (skipn 3 cs')
                     ++ (firstn 18 (skipn 4 cs') ++ (firstn 1 (skipn 22 cs') ++ skipn 23 cs')))))).
  apply (gzd_rw_cells_app_at m2 p _ _ (p + 4)); [exact K0 | | unfold cs'; gzd_sz].
  apply (gzd_rw_cells_app_at m2 (p + 4) _ _ (p + 8)); [exact S1 | | unfold cs'; gzd_sz].
  apply (gzd_rw_cells_app_at m2 (p + 8) _ _ (p + 16)); [exact K2' | | unfold cs'; gzd_sz].
  apply (gzd_rw_cells_app_at m2 (p + 16) _ _ (p + 24)); [exact K3 | | unfold cs'; gzd_sz].
  apply (gzd_rw_cells_app_at m2 (p + 24) _ _ (p + 112)); [exact S4 | | unfold cs'; gzd_sz].
  apply (gzd_rw_cells_app_at m2 (p + 112) _ _ (p + 120)); [exact KS | exact S23 | unfold cs'; gzd_sz].
Qed.

Section GzDirectPfU.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZLOOK_DEPTH_SU : Z.
  Hypothesis HDL : 0 <= GZLOOK_DEPTH_SU.
   
  Variable rclientS : list block -> Z -> Z -> Prop.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
   
  Hypothesis BMAP_IN : forall (bl : list (N * (bptr * Z))) (LBL : list block) (b : N) (k : block),
    bmapS bl LBL b = Some k -> In k LBL.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
   
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis GZ_TLS_BELOW : GzDpostSeqP.GZ_TLS_BELOW RATPS.
   
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
   
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.

   
  Lemma gzd_in_heap_app : forall (L : N -> option block) g (LB LBL : list block),
    GzStateP.gz_in_heap L g LBL -> GzStateP.gz_in_heap L g (LB ++ LBL).
  Proof using Type.
    intros L g LB LBL (H1 & H2 & H3). split; [exact H1|]. split; [|exact H3].
    intros b Hb. destruct (H2 b Hb) as (k & Hk & Hin). exists k. split; [exact Hk| apply in_or_app; right; exact Hin].
  Qed.
  Lemma gzd_in_heap_narrow : forall bl (LBL' : list block) g (LB : list block),
    GzStateP.gz_in_heap (bmapS bl LBL') g (LB ++ LBL') -> GzStateP.gz_in_heap (bmapS bl LBL') g LBL'.
  Proof using BMAP_IN.
    intros bl LBL' g LB (H1 & H2 & H3). split; [exact H1|]. split; [|exact H3].
    intros b Hb. destruct (H2 b Hb) as (k & Hk & _). exists k. split; [exact Hk | exact (BMAP_IN _ _ _ _ Hk)].
  Qed.

   
  Lemma gzd_rep_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (st : PState) (LB : list block)
      (q h : Z),
    ATOP <= q -> q <= 2 ^ 64 -> RHEAP st LB m -> GzStateP.gz_in_heap L g LB ->
    gzrep psegsUS gz_defrep gz_infrep m L p g ->
    Frame.munch [(q, h)] m m' -> Frame.wmono psegsUS m m' ->
    gzrep psegsUS gz_defrep gz_infrep m' L p g.
  Proof using rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH.
    intros m m' L p g st LB q h HQ HQ64 HR HIH Hrep MU WM.
    pose proof Hrep as Hrep0. unfold gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & _).
    assert (HPB : 0 <= p /\ p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
    assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
    { intros a Ha.
      assert (HB : 0 <= a < ATOP).
      { destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
      apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I]. }
    exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
  Qed.

   
  Lemma gzdirect_lookSUK :
    @GzReadSUW.gz_look_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep GZLOOK_DEPTH_SU ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p ->
      GzHandleSU.gz_ptrU p ->
      gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g /\ GzBoundS.gz_bndU g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
         /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ (gz_how g = COPY -> gz_avail_in g = 0)) ->
      (gz_mode g = GZ_READ -> GzReadPW2.rd_f2s g d) ->
      errno_addr tp mod 4 = 0 ->
      @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
        (GzDirectSU.GZDIRECT_STACK_SU GZLOOK_DEPTH_SU) GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B ->
      GzqS.gzdirect_looks g = true ->
      implM psegsUS (GzqLeaf.gzdirect_z g d) st
        (GzDirectKeepU.gzdirect_postSUK RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzdirect) fc None m (seg_rom psegsUS)).
  Proof.
    intros HLOOK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
      LB LBL p g lo B Ha0 Hptr Hrep Hheap HRD HF2 HEA Hpre GL.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    pose proof Hxpre as Hxpre0.
    destruct Hxpre0 as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    destruct Hptr as (HP0 & HP8).
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HP8).
    pose proof Hrep as Hrep0. unfold gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HC & _ & _ & _ & _ & HRG & Hrest & _ & HMODE & Hap).
    pose proof (rw_cells_bound psegsUS _ _ _ HC) as [CB0 CB1]. cbn [gz_cells cells_size csize c4 c8] in CB1.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    destruct (gzd_cells m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC) as (CV & CM & CD & CH).
    pose proof HRG as HRG0. unfold gz_ranges in HRG0.
    destruct HRG0 as (RV & RP & RM & _ & _ & _ & RD & _ & RH & _ & _ & _ & _ & _ & _ & _ & _ & RS & _ & _ & _ & _ & _).
    unfold gz_u32, gz_s32, gz_s64 in RV, RP, RM, RD, RH, RS.
    match goal with |- implM _ _ _ ?Q _ => set (QP := Q) end.
     
    destruct (gzd_looks_facts g GL) as (MR & HW0 & HV0).
    destruct (HRD MR) as (RHI & BND & WQ & UI & MSG & RWB & CP0).
    assert (RDg : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite MR; apply Z.eqb_refl).
    rewrite RDg in CH. cbn [GzStateP.pick] in CH. rewrite HW0 in CH. rewrite HV0 in CV. rewrite MR in CM.
     
    assert (HPB : p + 248 <= ATOP).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz'). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR (in_or_app _ _ _ (or_intror Hin))) as (_ & _ & HBk). lia. }
    pose proof (gzd_in_heap_app _ g LB LBL Hheap) as Hheap2.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by lia.
    assert (LOSP : lo + 16 <= bv_unsigned sp) by (unfold GzDirectSU.GZDIRECT_STACK_SU in HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (PSP : p + 248 <= bv_unsigned sp - 16) by lia.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (GzDirectWalkSU.gzd_entry_to_lookU ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m p lo _ EA0 HP0 L7 ltac:(lia) CV CM CH HMI HSTK LO0 LOSP SPHI HSP16 PSP).
    intros a1' a2' m2 MU WM MI2 ST2 FR2.
     
    eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsUS _ _ ZHooksD.G0 _
              (fun hk => ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g)
                           (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))))
              (fun q => Prog.MRet ((GzqS.gzdirect_m (fst q), fst q), snd q))
              (fun g1 => (GzqS.gzdirect_m g1, g1)) d st
              (fun r st' ms' => QP ((GzqS.gzdirect_m (fst r), fst r), snd r) st' ms')).
    + unfold GzqM.gzdirect_hm. rewrite GL. reflexivity.
    + intros a gs. reflexivity.
    + eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsUS _ _ ZHooksD.G0 _
                (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g)
                (fun q => Prog.MRet (GzReadM.gz_skip_have_m (snd (fst q)), snd q))
                (fun rg => GzReadM.gz_skip_have_m (snd rg)) d st).
      * reflexivity.
      * intros a gs. reflexivity.
      *  
        pose proof HLOOK as HL1.
        unfold GzReadSUW.gz_look_stmtSUW2, GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HL1.
        apply (HL1 p g a1' a2' d st LB LBL m2 (Z_to_bv 64 (AddrUS.f_gzdirect + 64)) (Z_to_bv 64 (bv_unsigned sp + -16))
                 gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 p) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                 t5 t6 F fc lo B).
        --   split; [rewrite unsigned_lit by lia; reflexivity| split; reflexivity].
        --  
           exact (@GzDpostSeqP.gz_call_pre_push rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp
                    rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME
                    GZ_TLS_BELOW _ _ GZLOOK_DEPTH_SU GzReadP.GZLOOK_TICKS_S m m2 st d LB LBL ra
                    (Z_to_bv 64 (AddrUS.f_gzdirect + 64)) sp tp fc (bv_unsigned sp - 16) lo B Hpre HDL
                    ltac:(unfold GzDirectSU.GZDIRECT_STACK_SU; lia) ltac:(lia) ltac:(lia)
                    ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 16)) with 16 by lia; reflexivity)
                    (Z.le_refl _) ltac:(vm_compute; reflexivity) MU WM MI2 ST2).
        -- exact (gzd_rep_munch m m2 _ p g st (LB ++ LBL) (bv_unsigned sp - 16) (bv_unsigned sp) ltac:(lia) ltac:(lia)
                    HR Hheap2 Hrep MU WM).
        -- exact Hheap2.
        --  
           split; [exact (conj HP0 HP8)|]. split; [exact (conj RHI HV0)|].
           split; [exact WQ|]. split; [exact UI|]. split; [exact MSG|]. split; [exact RWB|].
           split; [exact HW0|].
           destruct BND as [BL BS]. split; [exact BL|].
           assert (STP : 0 <= GzBoundS.GZ_STEP) by (unfold GzBoundS.GZ_STEP; lia). lia.
        -- exact (HF2 MR).
        -- exact HEA.
        -- intros a [].
        -- intros a [].
      *  
        intros [rv1 g1] gh1 Elook dd1 stx msx HQ. cbv beta iota in HQ.
        destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 & LBL3 & Ems
                        & CPOST & LKEEP & HEAP3 & DPOST & HPW2 & MKEEP & MSG1 & RWB1).
        subst msx. cbn [fst snd] in *.
        destruct HPW2 as ((Hrep1 & RHI1) & WQ1 & UI1 & CP1).
        cbn [fst snd] in Hrep1, RHI1, WQ1, UI1, CP1, MKEEP, MSG1, RWB1, HEAP3, DPOST.
        pose proof CPOST as CPOST0. destruct CPOST0 as (Hdp3 & _).
        destruct Hdp3 as (MI3 & ST3 & _ & HR3 & _ & RP3 & _ & _ & _ & _).
        assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16)
          by (rewrite unsigned_lit by lia; lia).
        rewrite USP in ST3.
         
        assert (MG3 : DrvAgree.magree psegsUS (fun a => bv_unsigned sp - 16 <= a < bv_unsigned sp) m2 m3).
        { intros a Ha Hpa.
          apply (GZ_RPRES_CLIENT (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16))) _ m2 m3 a RP3 Ha).
          - apply GZ_RCLIENT_ABOVE. rewrite USP. exact (proj1 Hpa).
          - intros [[Hfp | []] | Hx].
            + destruct Hfp as [Hfp | (b & k0 & Hb & Hbs & Hk & Hfp)]; [clear - Hfp Hpa PSP; lia|].
              destruct Hheap2 as (_ & HIN2 & _). destruct (HIN2 b Hb) as (k' & Hk' & Hin').
              rewrite Hk in Hk'. injection Hk' as <-.
              pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HR Hin') as (_ & _ & HB0).
              clear - Hfp Hpa HB0 HATOP LOSP. lia.
            + destruct Hx as [Hx|[Hx|Hx]].
              * unfold GzDirectSU.GZDIRECT_STACK_SU in HSAP. clear - Hx HSAP Hpa HDL. lia.
              * destruct HERRP as (_ & HEAP1 & _). unfold GzDirectSU.GZDIRECT_STACK_SU in HEAP1.
                clear - Hx HEAP1 Hpa HDL. lia.
              * pose proof (GZ_SCHED_BELOW a Hx) as HSB. clear - HSB Hpa HATOP LOSP. lia. }
        assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
        { apply (DrvAgree.rw_cells_magree psegsUS _ m2 m3 _ _ MG3 FR2).
          cbn [cells_size csize Nat.add]. intros a Ha. lia. }
        match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
          replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
         
        pose proof Hrep1 as Hrep1'. try unfold GzReadP.rep in Hrep1'. unfold gzrep in Hrep1'.
        destruct Hrep1' as (pa1 & ma1 & ia1 & oa1 & nx1 & st1 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1
                            & q11 & q21 & q31 & q41 & Hself1 & HC1 & HL11 & HL21 & HL31 & HL41 & HRG1 & Hrest1 & Hbf1
                            & HMD1 & Hap1).
        cbn [fst snd] in Hself1, HC1, HRG1, Hrest1, Hbf1, HMD1, Hap1.
        assert (K0 : rw_cells psegsUS m3 p [C4 (Z_to_bv 64 (gz_have g1))]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 p _ 0 1 HC1) as K.
          assert (K' : rw_cells psegsUS m3 (p + 0) [C4 (Z_to_bv 64 (gz_have g1))]) by exact K.
          rewrite Z.add_0_r in K'. exact K'. }
        assert (K2 : rw_cells psegsUS m3 (p + 8)
                       [C8 (Z_to_bv 64 (if GzStateP.gz_next_live g1 then oa1 + gz_next g1 else nx1))])
          by exact (GzqRepCellsP.rw_cells_slice psegsUS m3 p _ 2 1 HC1).
        assert (K3 : rw_cells psegsUS m3 (p + 16) [C8 (Z_to_bv 64 (gz_pos g1))])
          by exact (GzqRepCellsP.rw_cells_slice psegsUS m3 p _ 3 1 HC1).
        assert (K11 : rw_cells psegsUS m3 (p + 64) [C4 (Z_to_bv 64 (gz_direct g1))])
          by exact (GzqRepCellsP.rw_cells_slice psegsUS m3 p _ 11 1 HC1).
        assert (K22 : rw_cells psegsUS m3 (p + 112) [C8 (Z_to_bv 64 (gz_skip g1))])
          by exact (GzqRepCellsP.rw_cells_slice psegsUS m3 p _ 22 1 HC1).
        pose proof HRG1 as HRG10. unfold gz_ranges in HRG10.
        destruct HRG10 as (R1 & R2 & _ & _ & _ & _ & R7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R18 & _ & _ & _ & _ & R23).
        unfold gz_u32, gz_s32, gz_s64 in R1, R2, R7, R18.
        pose proof R23 as PB. unfold gz_posbound, GZ_OFF_MAX in PB. destruct PB as ((PB1 & PB2) & PB3).
        cbn [snd] in R1, R2, R7, R18, PB1, PB2, PB3.
        pose proof (gzd_skip_n g1 RHI1) as (N0 & N1).
         
        assert (NXC : (Z.min (gz_have g1) (gz_skip g1) = 0
                       \/ 0 < (if GzStateP.gz_next_live g1 then oa1 + gz_next g1 else nx1) mod 2 ^ 64)
                      /\ (if GzStateP.gz_next_live g1 then oa1 + gz_next g1 else nx1) mod 2 ^ 64
                         + Z.min (gz_have g1) (gz_skip g1) < 2 ^ 64).
        { pose proof (Z.mod_pos_bound (if GzStateP.gz_next_live g1 then oa1 + gz_next g1 else nx1) (2 ^ 64)
                        ltac:(lia)) as MB.
          destruct (Z.eq_dec (Z.min (gz_have g1) (gz_skip g1)) 0) as [E0 | NE0];
            [split; [left; exact E0 | clear - MB E0; lia]|].
          pose proof RHI1 as HX. unfold GzReadM.gz_rhinv in HX. destruct HX as (HX1 & _ & HX3 & HX4 & HX5 & _).
          assert (HVP : 0 < gz_have g1) by (clear - NE0 N0; lia).
          destruct (HX5 HVP) as (NX0 & NX1).
          destruct HX3 as [(SZ0 & _) | (SZP & bi & ii & bo & oo & _ & _ & EO & LO)].
          { exfalso. clear - SZ0 NX0 NX1 HVP. lia. }
          assert (BF : GzStateP.gz_bufs g1 = true)
            by (unfold GzStateP.gz_bufs; apply Bool.negb_true_iff; apply Z.eqb_neq; clear - SZP; lia).
          pose proof Hrest1 as HRS. destruct HRS as (_ & _ & _ & HB2 & _). destruct (HB2 BF) as (_ & HO).
          rewrite EO in HO. destruct HO as ((kb & Hkb & Hkba & Hkbs) & _).
          assert (INk : In kb (LB ++ LBL3)) by (apply in_or_app; right; exact (BMAP_IN _ _ _ _ Hkb)).
          pose proof (GZ_RHEAP_BELOW _ _ _ kb HR3 INk) as (KB0 & KB1 & KB2).
          pose proof (GZ_RHEAP_POS _ _ _ kb HR3 INk) as KBP.
          pose proof (@ATOP_hi rc) as AHI0.
          assert (RDx : GzStateP.gz_rd g1 = true) by (unfold GzStateP.gz_rd; apply Z.eqb_eq; exact HX1).
          assert (NLx : GzStateP.gz_next_live g1 = true)
            by (unfold GzStateP.gz_next_live; rewrite RDx; apply Z.ltb_lt; exact HVP).
          rewrite NLx. rewrite Z.mod_small by (clear - KB0 KB1 KB2 KBP Hkba Hkbs LO NX0 NX1 AHI0 HX4 HVP; lia).
          clear - KB0 KB1 KB2 KBP Hkba Hkbs LO NX0 NX1 AHI0 HX4 HVP N0 N1. split; [right; lia | lia]. }
        set (nv := if GzStateP.gz_next_live g1 then oa1 + gz_next g1 else nx1) in *.
        assert (K2' : rw_cells psegsUS m3 (p + 8) [C8 (Z_to_bv 64 (nv mod 2 ^ 64))]) by (rewrite Z_to_bv_mod64; exact K2).
        assert (NXR : 0 <= nv mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        destruct NXC as (NXP & NXH).
        pose proof (@ATOP_hi rc) as AHI.
        assert (HP2' : p + 248 <= 2 ^ 64) by lia.
        assert (SK0 : 0 <= gz_skip g1).
        { pose proof RHI1 as RH0. unfold GzReadM.gz_rhinv in RH0.
          destruct RH0 as (_ & _ & _ & _ & _ & _ & _ & HS & _). exact HS. }
        assert (SKR : 0 <= gz_skip g1 < 2 ^ 63) by (split; [exact SK0 | exact (proj2 R18)]).
        assert (POSH : gz_pos g1 + Z.min (gz_have g1) (gz_skip g1) < 2 ^ 63).
        { clear - PB1 PB2 PB3 R1 R2 R18 N0 N1 SK0. cbn [snd] in *. lia. }
        eapply (GzDirectWalkSU.gzd_from_lookU sp gp tp u0 u1 u2 s1 (GzReadP.wz rv1) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 p (gz_have g1) (nv mod 2 ^ 64) (gz_pos g1) (gz_skip g1) (gz_direct g1)
                  ra s0 lo _ HP0 HP2' R1 NXR R2 SKR R7 NXP NXH POSH K0 K2' K3 K11 K22 MI3 ST3 FR3
                  LO0 LOSP SPHI HSP16 PSP).
        intros c1 c2 c3 c4 c5 c6 m4 MU4 WM4 MI4 ST4 CV4 CN4 CP4 CS4.
         
        pose proof Hself1 as HS1. destruct HS1 as (ks & Hks & Hks1 & Hks2).
        assert (HksL : In ks (LB ++ LBL3)) by (apply in_or_app; right; exact (BMAP_IN _ _ _ _ Hks)).
         
        assert (HN : GzStateP.gz_next_live (GzReadM.gz_skip_have_m g1) = true ->
                     Z_to_bv 64 (nv mod 2 ^ 64 + Z.min (gz_have g1) (gz_skip g1))
                     = Z_to_bv 64 (oa1 + gz_next (GzReadM.gz_skip_have_m g1))).
        { intros NL'. exact (gzd_next_store g1 oa1 nx1 RHI1 NL'). }
         
        assert (HC4 : rw_cells psegsUS m4 p
                        (GzStateP.gz_cells (GzReadM.gz_skip_have_m g1) pa1 ma1 ia1 oa1
                           (nv mod 2 ^ 64 + Z.min (gz_have g1) (gz_skip g1)) st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1
                           q11 q21 q31 q41)).
        { apply (gzd_cells_take m3 m4 p g1 pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 q11 q21 q31 q41 _
                   HC1 MU4 WM4).
          - exact CV4.
          - exact CN4.
          - rewrite (gzd_skip_pos g1 RHI1 HRG1). exact CP4.
          - exact CS4.
          - exact HN. }
         
        assert (HREP4 : gzrep psegsUS gz_defrep gz_infrep m4 (bmapS (DState.d_blocks dd1) LBL3) p
                          (GzReadM.gz_skip_have_m g1)).
        { apply (GzStateRebuildP.gzrep_rebuild psegsUS gz_defrep gz_infrep m3 m4 _ p g1 (GzReadM.gz_skip_have_m g1)
                   pa1 ma1 ia1 oa1 (nv mod 2 ^ 64 + Z.min (gz_have g1) (gz_skip g1)) st1 jk1 hw1 ef1 rs1 fn1 ni1
                   no1 ao1 q11 q21 q31 q41 FDH FIH Hrep1
                   (gzd_skip_same_blocks g1) (gzd_skip_rest gz_defrep gz_infrep m3 _ p g1 pa1 ma1 ia1 oa1 Hrest1 RHI1)
                   (gzd_skip_ranges g1 RHI1 HRG1) Hbf1 HMD1 HL11 HL21 HL31 HL41 WM4); [|exact HC4].
          intros a Ha Hw.
          assert (HB : 0 <= a < 2 ^ 64).
          { destruct Ha as [Ha | (b & k & _ & Hk & Hr)]; [clear - Ha HP0 HP2'; lia|].
            assert (INk : In k (LB ++ LBL3)) by (apply in_or_app; right; exact (BMAP_IN _ _ _ _ Hk)).
            pose proof (GZ_RHEAP_BELOW _ _ _ k HR3 INk) as (KB0 & _ & KB2). pose proof (@ATOP_hi rc) as AH.
            clear - Hr KB0 KB2 AH. lia. }
          apply MU4. rewrite wa_unsigned by lia. cbn [Frame.outside]. unfold GzStateP.gz_state_w in Hw.
          clear - Hw HB. repeat split; try exact I; lia. }
        subst QP. cbv beta iota.
        exists u0, u1, u2, c1, c2, c3, c4, c5, c6, b7, u3, u4, u5, u6, F3, fc3, m4, LBL3.
        split; [unfold GzqS.gzdirect_m; reflexivity|].
        split.
        {  
          refine (@GzDpostSeqP.gz_call_post_seq_w rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                    GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN
                    (GzDirectSU.GZDIRECT_STACK_SU GZLOOK_DEPTH_SU) GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp
                    (Z_to_bv 64 (bv_unsigned sp + -16)) tp fc fc3 lo B m2 m3 m4
                    (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a)
                    (gzfp (bmapS (DState.d_blocks d) LBL) p g) stx dd1 LBL3 Hpre _ _ WM CPOST _ WM4 MI4 _ _).
          ++ rewrite USP. unfold GzDirectSU.GZDIRECT_STACK_SU. clear - HDL. lia.
          ++ intros x Hx _. apply MU. cbn [Frame.outside]. split; [| exact I]. intros Hw. apply Hx.
             rewrite USP. clear - Hw. lia.
          ++ intros x Hx HX. apply MU4. cbn [Frame.outside]. repeat split; try exact I; intros Hw; apply HX;
               (split; [left; clear - Hw; lia | exists ks; split; [exact HksL | clear - Hks1 Hks2 Hw; lia]]).
          ++ assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
             { apply (DrvAgree.rw_cells_magree psegsUS _ m3 m4 _ _ (DrvAgree.magree_of_munch psegsUS _ m3 m4 MU4 WM4) FR3).
               cbn [cells_size csize Nat.add]. intros a Ha. cbn [Frame.outside].
               clear - Ha PSP. repeat split; try exact I; lia. }
             pose proof (Frame.stk_of_rw_cells psegsUS m4 _ _ FR4) as SK. cbn [cells_size csize Nat.add] in SK.
             rewrite USP. replace (bv_unsigned sp - 16) with (bv_unsigned sp + -16) by lia.
             replace (bv_unsigned sp + -16 + Z.of_nat 16) with (bv_unsigned sp) in SK by lia. exact SK.
          ++ intros a [Ha | []]. exact Ha. }
        split; [exact HREP4|].
        split; [exact (gzd_in_heap_narrow _ LBL3 (GzReadM.gz_skip_have_m g1) LB HEAP3)|].
        split.
        { intros _. split; [exact (gzd_skip_rhinv g1 RHI1)|]. split; [exact WQ1|]. split; [exact UI1|].
          split; [exact MSG1|]. split; [exact RWB1 | exact CP1]. }
        split; [intros _; exact DPOST|].
        split; [exact LKEEP|].
        split; [intros b Hb Hb'; exact (MKEEP b Hb Hb')|].
        intros NL. rewrite GL in NL. discriminate.
    + intros g2 gs2 E2 d2 st2 ms2 HQ. apply evt_done. exact HQ.
  Qed.

  Theorem gzdirect_walkSUK :
    @GzReadSUW.gz_look_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep GZLOOK_DEPTH_SU ->
    @GzDirectKeepU.gzdirect_stmtSUK rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
      gz_defrep gz_infrep GZLOOK_DEPTH_SU.
  Proof.
    intros HLOOK. unfold GzDirectKeepU.gzdirect_stmtSUK.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g lo B Ha0 Hptr Hrep Hheap HRD HF2 HEA Hpre.
    destruct (GzqS.gzdirect_looks g) eqn:GL.
    { exact (gzdirect_lookSUK HLOOK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m st d LB LBL p g lo B Ha0 Hptr Hrep Hheap HRD HF2 HEA Hpre GL). }
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    pose proof Hxpre as Hxpre0.
    destruct Hxpre0 as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    destruct Hptr as (HP0 & HP8).
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HP8).
    pose proof Hrep as Hrep0. unfold gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & HC & _ & _ & _ & _ & HRG & Hrest & _ & HMODE & Hap).
    pose proof (rw_cells_bound psegsUS _ _ _ HC) as [CB0 CB1]. cbn [gz_cells cells_size csize c4 c8] in CB1.
    assert (EA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    destruct (gzd_cells m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC) as (CV & CM & CD & CH).
    pose proof HRG as HRG0. unfold gz_ranges in HRG0.
    destruct HRG0 as (RV & RP & RM & _ & _ & _ & RD & _ & RH & _ & _ & _ & _ & _ & _ & _ & _ & RS & _ & _ & _ & _ & _).
    unfold gz_u32, gz_s32, gz_s64 in RV, RP, RM, RD, RH, RS.
    match goal with |- implM _ _ _ ?Q _ => set (QP := Q) end.
     
    apply (gzd_implMU _ _ (GzqS.gzdirect_m g, g) d st QP _ (gzd_nolook_run ZHooksD.G0 g d GL)).
    pose proof (gzd_c4_norm _ _ _ CH) as CH'. pose proof (gzd_c4_norm _ _ _ CV) as CV'.
    eapply (GzDirectWalkSU.gzd_nolook_machineU ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m p (gz_mode g) (bv_swrap 32 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))
              (bv_swrap 32 (gz_have g)) (gz_direct g) _ EA0 HP0 L7 ltac:(lia)); try exact (gzd_swrap32_range _); try lia;
      [ | exact CV' | exact CM | exact CD | exact CH' | ].
    +  
      unfold GzqS.gzdirect_looks in GL. apply Bool.andb_false_iff in GL.
      destruct GL as [GL|GL]; [apply Bool.andb_false_iff in GL; destruct GL as [GL|GL]|].
      * left. apply Z.eqb_neq in GL. exact GL.
      * destruct (Z.eq_dec (gz_mode g) GZ_READ) as [EM|NM]; [right; left| left; exact NM].
        assert (RDg : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite EM; apply Z.eqb_refl).
        rewrite RDg. cbn [GzStateP.pick]. apply Z.eqb_neq in GL. unfold LOOK in GL.
        rewrite (gzd_swrap32_small _ RH). exact GL.
      * right. right. apply Z.eqb_neq in GL. exact (gzd_swrap32_nz _ RV GL).
    + intros a1' a2'. subst QP. cbv beta iota.
      exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
      split; [unfold GzqS.gzdirect_m; reflexivity|].
      split.
      { exact (@GzDpostSeqP.gz_call_post_frame rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW _ _ m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m _ Hpre
                 ltac:(unfold GzDirectSU.GZDIRECT_STACK_SU; lia)
                 (Frame.munch_refl _ m) (Frame.wmono_refl psegsUS m) HMI HSTK). }
      split; [exact Hrep|].
      split; [exact Hheap|].
      split.
      { intros MR. destruct (HRD MR) as (H1 & _ & H3 & H4 & H5 & H6 & H7).
        exact (conj H1 (conj H3 (conj H4 (conj H5 (conj H6 H7))))). }
      split; [exact HF2|].
      split; [unfold GzCallP.gz_lkeep; intros x e0 k0 _ _ Hk0; exact (BMAP_IN _ _ _ _ Hk0)|].
      split; [intros b _ _; reflexivity|].
      intros _. split; [intros a _; reflexivity| intros b k a _ _ _ _; reflexivity].
  Qed.
End GzDirectPfU.

 
 
 
Lemma gzd_depth_nonneg : 0 <= GzRocDSU.GZLOOK_DEPTH_U.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section GzDirectClosedU.
  Context {rc : runConstT}.
  Hypothesis H_LOOK :
    @GzReadSUW.gz_look_stmtSUW2 rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzRocDSU.GZLOOK_DEPTH_U.

  Lemma gzdirect_stmtSUK_proof :
    @GzDirectKeepU.gzdirect_stmtSUK rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzRocDSU.GZLOOK_DEPTH_U.
  Proof using H_LOOK.
    exact (@gzdirect_walkSUK rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
             GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
             GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
             GzRocDSU.GZLOOK_DEPTH_U gzd_depth_nonneg GzCallConcU.gzc_rclientU
             GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rheap_posU
             GzCallConcU.gzc_rpres_stkU GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU
             GzCallConcU.gzc_sched_belowU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap_In
             GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok
             GzCallConcU.gzc_prelro_frameU GzRpresLawsU.gz_tls_belowU GzCallConcU.gzc_rpres_clientU
             GzCallConcU.gzc_rclient_aboveU GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rauxv_hstoreU
             GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_xU GzCallConcU.gzc_rpres_transU
             GzCallConcU.gzc_rpres_weakenU H_LOOK).
  Qed.
End GzDirectClosedU.
