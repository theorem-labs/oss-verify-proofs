(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzqS GzqM GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzStateAU GzDirectSAU GzDirectSAUK ZliftSKitA GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel StrError GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftThenA GzDpostSeqAU GzReadSAU GzReadSAUW2 GzReadSAUW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafRebuildAU GzStateRewinAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDirectWalkSAU.
Import ListNotations.
Open Scope Z_scope.

 
 
 
Module GzdMono.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.
  Import ExecF ITreeAU2.
  Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.Exc.
  Lemma implF_monoD : forall {node A : Type} segs at_node fstep RNG (t : itree node (exc A))
      (Q Q' : exc A -> footprint -> machine_state -> Prop) ms,
    implF segs at_node fstep RNG t Q ms -> (forall r RNG' ms', Q r RNG' ms' -> Q' r RNG' ms') ->
    implF segs at_node fstep RNG t Q' ms.
  Proof.
    intros node A segs at_node fstep RNG t. revert RNG. induction t as [r|n k IH]; intros RNG Q Q' ms H K.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms' H'. exact (K _ _ _ H').
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' Q Q' _ (Hk rsp RNG' HF) K).
  Qed.
End GzdMono.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

 
 
 
Lemma gzd_nolook_runA : forall garb g (d : DSA), GzqS.gzdirect_looks g = false ->
  GzqM.gzdirect_hm (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) = Prog.MRet ((GzqS.gzdirect_m g, g), ZHooksS.gs0 d).
Proof.
  intros garb g d GL. unfold GzqM.gzdirect_hm. rewrite GL. rewrite ZIface.sbind_ret_l. reflexivity.
Qed.

 
 
 
Lemma gzd_cellsA : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m p [C4 (Z_to_bv 64 (gz_have g))]
  /\ rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
  /\ rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
  /\ rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 0 1 Hc) as K0.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 1 Hc) as K4.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 11 1 Hc) as K11.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 13 1 Hc) as K13.
  assert (K0' : rw_cells psegsAUS m (p + 0) [C4 (Z_to_bv 64 (gz_have g))]) by exact K0.
  rewrite Z.add_0_r in K0'.
  split; [exact K0'|]. split; [exact K4|]. split; [exact K11 | exact K13].
Qed.

 
Lemma swrap32_rangeD : forall x, - 2 ^ 31 <= bv_swrap 32 x < 2 ^ 31.
Proof.
  intros x. unfold bv_swrap, bv_wrap.
  assert (HM : bv_modulus 32 = 2 * 2 ^ 31) by reflexivity.
  assert (HH : bv_half_modulus 32 = 2 ^ 31) by reflexivity.
  rewrite HM, HH.
  pose proof (Z.mod_pos_bound (x + 2 ^ 31) (2 * 2 ^ 31) ltac:(lia)) as B. lia.
Qed.

Lemma swrap32_nzD : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> bv_swrap 32 x <> 0.
Proof.
  intros x R N. unfold bv_swrap, bv_wrap.
  assert (HM : bv_modulus 32 = 2 * 2 ^ 31) by reflexivity.
  assert (HH : bv_half_modulus 32 = 2 ^ 31) by reflexivity.
  rewrite HM, HH. intros E. Z.div_mod_to_equations. lia.
Qed.

Lemma c4_normD : forall (m : mem) A x,
  rw_cells psegsAUS m A [C4 (Z_to_bv 64 x)] -> rw_cells psegsAUS m A [C4 (Z_to_bv 64 (bv_swrap 32 x))].
Proof.
  intros m A x H.
  exact (Stdio_pure.rw_cells_C4_eq psegsAUS m A [] _ (Z_to_bv 64 (bv_swrap 32 x)) []
           (eq_sym (GzDirectWalkSAU.c4_swrap x)) H).
Qed.

Lemma implMDA_monoD : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
    (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  ImplA.implMDA RNG c s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') ->
  ImplA.implMDA RNG c s Q' ms.
Proof.
  intros A RNG c s Q Q' ms H K. rewrite ZliftSKitA.implMDA_is_implMF in *. unfold ZliftSKitF.implMF in *.
  eapply GzdMono.implF_monoD; [exact H|]. intros r RNG' ms'.
  destruct r as [|p]; cbn; intros HQ; [exact HQ | exact (K _ _ _ _ HQ)].
Qed.

 
Lemma implMDA_prefixD : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
    (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  ExecF.evtF psegsAUS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms -> ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.

 
 
 
Lemma gzd_looks_factsA : forall g, GzqS.gzdirect_looks g = true ->
  gz_mode g = GZ_READ /\ gz_how g = 0 /\ gz_have g = 0.
Proof.
  intros g GL. unfold GzqS.gzdirect_looks, LOOK in GL.
  apply Bool.andb_true_iff in GL. destruct GL as [GL G3]. apply Bool.andb_true_iff in GL. destruct GL as [G1 G2].
  apply Z.eqb_eq in G1. apply Z.eqb_eq in G2. apply Z.eqb_eq in G3. split; [exact G1|]. split; [exact G2 | exact G3].
Qed.

 
 
 
Lemma gzd_skip_nA : forall g, GzReadM.gz_rhinv g ->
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

Lemma gzd_skip_same_blocksA : forall g, GzStateRebuildP.gz_same_blocks g (GzReadM.gz_skip_have_m g).
Proof.
  intros g. unfold GzStateRebuildP.gz_same_blocks. repeat split; try reflexivity. left. reflexivity.
Qed.

Lemma gzd_skip_winA : forall g, GzReadM.gz_rhinv g ->
  GzStateP.gz_win_in (gz_out_live g) (gz_out_live (GzReadM.gz_skip_have_m g)).
Proof.
  intros g H. pose proof (gzd_skip_nA g H) as (N0 & N1).
  pose proof H as HM. unfold GzReadM.gz_rhinv in HM. destruct HM as (MR & _).
  unfold GzStateP.gz_win_in, gz_out_live.
  rewrite gzd_skip_modeE, gzd_skip_haveE, gzd_skip_nextE.
  rewrite (proj2 (Z.eqb_eq _ _) MR).
  destruct (Z.ltb_spec 0 (gz_have g - Z.min (gz_have g) (gz_skip g))) as [P|P]; [|left; reflexivity].
  right. destruct (Z.ltb_spec 0 (gz_have g)) as [P2|P2]; [|lia]. cbn [fst snd]. lia.
Qed.

Section GzdSkipRest.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Lemma gzd_skip_restA : forall (m : mem) (L : N -> option ablk3) p g pa ma ia oa,
    GzStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa -> GzReadM.gz_rhinv g ->
    GzStateAU.gzrestA gz_defrep gz_infrep m L p (GzReadM.gz_skip_have_m g) pa ma ia oa.
  Proof.
    intros m L p g pa ma ia oa HR HI.
    apply (GzStateRewinAU.gzrestA_rewin_out gz_defrep gz_infrep m L p g (GzReadM.gz_skip_have_m g) pa ma ia oa HR);
      try reflexivity.
    exact (gzd_skip_winA g HI).
  Qed.
End GzdSkipRest.

Lemma s64_smallD : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (Z.ltb_spec (x mod 2 ^ 64) (2 ^ 63)); Z.div_mod_to_equations; lia.
Qed.

 
Lemma gzd_skip_rhinvA : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzReadM.gz_skip_have_m g).
Proof.
  intros g H. pose proof (gzd_skip_nA g H) as (N0 & N1).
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

Lemma gzd_skip_rangesA : forall g, GzReadM.gz_rhinv g -> gz_ranges g -> gz_ranges (GzReadM.gz_skip_have_m g).
Proof.
  intros g H R. pose proof (gzd_skip_nA g H) as (N0 & N1).
  unfold gz_ranges in R |- *.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                 & R19 & R20 & R21 & R22 & R23).
  pose proof R23 as PB. unfold gz_posbound, GZ_OFF_MAX in PB. destruct PB as ((PB1 & PB2) & PB3).
  unfold gz_u32, gz_s64 in R1, R2, R18.
  assert (EP : SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)) = gz_pos g + Z.min (gz_have g) (gz_skip g))
    by (apply s64_smallD; lia).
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

 
 
 
Lemma rw_cells_app_atD : forall (m : mem) A cs1 cs2 B,
  rw_cells psegsAUS m A cs1 -> rw_cells psegsAUS m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegsAUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 B H1 H2 E. subst B.
  apply (proj2 (Stdio_pure.rw_cells_app psegsAUS m A cs1 cs2)). split; assumption.
Qed.

Local Ltac gzd_sz := cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn app] in *; lia.

Lemma gzd_cells_takeA : forall (m m2 : mem) p gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    (nxv : Z),
  rw_cells psegsAUS m p (GzStateP.gz_cells gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2 ->
  rw_cells psegsAUS m2 p [C4 (Z_to_bv 64 (gz_have (GzReadM.gz_skip_have_m gl)))] ->
  rw_cells psegsAUS m2 (p + 8) [C8 (Z_to_bv 64 nxv)] ->
  rw_cells psegsAUS m2 (p + 16) [C8 (Z_to_bv 64 (gz_pos (GzReadM.gz_skip_have_m gl)))] ->
  rw_cells psegsAUS m2 (p + 112) [C8 (Z_to_bv 64 (gz_skip (GzReadM.gz_skip_have_m gl)))] ->
  (GzStateP.gz_next_live (GzReadM.gz_skip_have_m gl) = true ->
   Z_to_bv 64 nxv = Z_to_bv 64 (oa + gz_next (GzReadM.gz_skip_have_m gl))) ->
  rw_cells psegsAUS m2 p
    (GzStateP.gz_cells (GzReadM.gz_skip_have_m gl) pa ma ia oa nxv st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m m2 p gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 nxv Hc MU WM K0 K2 K3 KS HN.
  pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [B0 B1].
  cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
  set (cs := GzStateP.gz_cells gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
   
  assert (AG : forall i j,
            (forall a, p + Z.of_nat (cells_size (firstn i cs)) <= a
                       < p + Z.of_nat (cells_size (firstn i cs)) + Z.of_nat (cells_size (firstn j (skipn i cs))) ->
                       0 <= a < 2 ^ 64 /\ ~ (p <= a < p + 4) /\ ~ (p + 8 <= a < p + 24)
                       /\ ~ (p + 112 <= a < p + 120)) ->
            rw_cells psegsAUS m2 (p + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j HA.
    apply (GzStateP.rw_cells_agree psegsAUS m m2 _ _ (GzqRepCellsP.rw_cells_slice psegsAUS m p cs i j Hc) WM).
    intros a Ha. destruct (HA a Ha) as (R & N1 & N2 & N3). apply MU. cbn [outside].
    rewrite wa_unsigned by lia. repeat split; lia. }
  assert (S1 : rw_cells psegsAUS m2 (p + 4) [CB 4 pad1]).
  { refine (AG 1%nat 1%nat _). intros a Ha. unfold cs in Ha. gzd_sz. }
  assert (S4 : rw_cells psegsAUS m2 (p + 24) (firstn 18 (skipn 4 cs))).
  { refine (AG 4%nat 18%nat _). intros a Ha. unfold cs in Ha. gzd_sz. }
  assert (S23 : rw_cells psegsAUS m2 (p + 120) (skipn 23 cs)).
  { refine (AG 23%nat 40%nat _). intros a Ha. unfold cs in Ha. gzd_sz. }
  set (g' := GzReadM.gz_skip_have_m gl) in *.
  assert (K2' : rw_cells psegsAUS m2 (p + 8) [GzStateP.c8 (if GzStateP.gz_next_live g' then oa + gz_next g' else nxv)]).
  { destruct (GzStateP.gz_next_live g') eqn:NL; [unfold GzStateP.c8; rewrite <- (HN eq_refl) | ]; exact K2. }
  set (cs' := GzStateP.gz_cells g' pa ma ia oa nxv st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  change cs' with (firstn 1 cs' ++ (firstn 1 (skipn 1 cs') ++ (firstn 1 (skipn 2 cs') ++ (firstn 1 (skipn 3 cs')
                     ++ (firstn 18 (skipn 4 cs') ++ (firstn 1 (skipn 22 cs') ++ skipn 23 cs')))))).
  apply (rw_cells_app_atD m2 p _ _ (p + 4)); [exact K0 | | unfold cs'; gzd_sz].
  apply (rw_cells_app_atD m2 (p + 4) _ _ (p + 8)); [exact S1 | | unfold cs'; gzd_sz].
  apply (rw_cells_app_atD m2 (p + 8) _ _ (p + 16)); [exact K2' | | unfold cs'; gzd_sz].
  apply (rw_cells_app_atD m2 (p + 16) _ _ (p + 24)); [exact K3 | | unfold cs'; gzd_sz].
  apply (rw_cells_app_atD m2 (p + 24) _ _ (p + 112)); [exact S4 | | unfold cs'; gzd_sz].
  apply (rw_cells_app_atD m2 (p + 112) _ _ (p + 120)); [exact KS | exact S23 | unfold cs'; gzd_sz].
Qed.

Lemma bv_mod_addD : forall a n, Z_to_bv 64 (a mod 2 ^ 64 + n) = Z_to_bv 64 (a + n).
Proof.
  intros a n. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). apply Zplus_mod_idemp_l.
Qed.

Lemma gzd_skip_posA : forall g, GzReadM.gz_rhinv g -> gz_ranges g ->
  gz_pos (GzReadM.gz_skip_have_m g) = gz_pos g + Z.min (gz_have g) (gz_skip g).
Proof.
  intros g H R. pose proof (gzd_skip_nA g H) as (N0 & N1).
  unfold gz_ranges in R.
  destruct R as (R1 & R2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R18 & _ & _ & _ & _ & R23).
  unfold gz_posbound, GZ_OFF_MAX in R23. destruct R23 as ((PB1 & PB2) & PB3).
  unfold gz_u32, gz_s64 in R1, R2, R18.
  change (gz_pos (GzReadM.gz_skip_have_m g)) with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  apply s64_smallD. lia.
Qed.

Section GzDirectPfSAUK.
  Context {rc : runConstT}.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZLOOK_DEPTH_SAU : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation DSTK := (GzDirectSAU.GZDIRECT_STACK_SAU GZLOOK_DEPTH_SAU).

   
  Hypothesis DEPTH0 : 0 < GZLOOK_DEPTH_SAU.
   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

  Lemma dstk_ge : 48 <= DSTK.
  Proof. unfold GzDirectSAU.GZDIRECT_STACK_SAU. lia. Qed.

   
  Lemma gzd_entryA : forall L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    pose proof dstk_ge as DG.
    eapply GzEntryKitAU.gz_entryA with (D := DSTK) (K := 48); try eassumption; lia.
  Qed.

  Lemma gzd_callpost_stkA : forall L RNG m m' st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop),
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    chg lo (bv_unsigned sp) m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    call_postA DSTK sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros L RNG m m' st d LB LBL FK ra sp tp fc lo B X Hpre CHG MI' ST'.
    eapply GzDpostSeqAU.gz_call_post_frameA; eassumption.
  Qed.

   
   
   
  

  Definition gzd_lookE (g : gzst) (d : DSA) (m : mem) (tp : word) : Prop :=
    GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ (gz_how g = COPY -> gz_avail_in g = 0)
    /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
    /\ GzReadSAUW2.rd_f2sA g d /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp.

  Lemma gzdirect_nolook_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = false -> (gz_mode g = GZ_READ -> gzd_lookE g d m tp) ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) d) st
      (GzDirectSAUK.gzdirect_postSAUK AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
         rt_cellsS glob_shzS gz_defrep gz_infrep GZLOOK_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         L RNG d LB LBL FK lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH HRH Hpre GL HLE.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (GzqS.gzdirect_m g, g) d st);
      [exact (gzd_nolook_runA ZHooksD.G0 g d GL)|].
    destruct (gzd_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO32 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (MS32 : - 2 ^ 31 <= gz_mode g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (DR32 : - 2 ^ 31 <= gz_direct g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (HO32 : - 2 ^ 31 <= gz_how g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (HVU : 0 <= gz_have g < 2 ^ 32) by (unfold gz_ranges, gz_u32 in Hrg; tauto).
    destruct (gzd_cellsA m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CV & CM & CD & CH).
     
    pose proof (c4_normD m p _ CV) as CV'.
    pose proof (swrap32_rangeD (gz_have g)) as HV32.
    assert (HOW : exists how, - 2 ^ 31 <= how < 2 ^ 31 /\ rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 how)]
                              /\ (gz_mode g = GZ_READ -> how = gz_how g)).
    { destruct (Z.eq_dec (gz_mode g) GZ_READ) as [MR|MNR].
      - exists (gz_how g).
        assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; apply Z.eqb_eq; exact MR).
        unfold GzStateP.pick in CH. rewrite RD in CH.
        split; [exact HO32|]. split; [exact CH | intros _; reflexivity].
      - exists (bv_swrap 32 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw)).
        split; [exact (swrap32_rangeD _)|]. split; [exact (c4_normD m (p + 72) _ CH)|].
        intros E. contradiction. }
    destruct HOW as (how & RHOW & CHW & HOWR).
    assert (NL : gz_mode g <> GZ_READ \/ how <> 0 \/ bv_swrap 32 (gz_have g) <> 0).
    { destruct (Z.eq_dec (gz_mode g) GZ_READ) as [MR|MNR]; [| left; exact MNR].
      right. rewrite (HOWR MR).
      destruct (Z.eq_dec (gz_how g) 0) as [H0|HN0]; [| left; exact HN0].
      right. apply swrap32_nzD; [exact HVU|]. intros E.
      unfold GzqS.gzdirect_looks, LOOK in GL.
      rewrite (proj2 (Z.eqb_eq _ _) MR), H0, E in GL. cbn in GL. discriminate GL. }
    eapply (GzDirectWalkSAU.gzd_nolook_machineAU RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p (gz_mode g) how (bv_swrap 32 (gz_have g)) (gz_direct g)
              Ea0 Hp ltac:(lia) NL MS32 RHOW HV32 DR32 CV' CM CD CHW MI ST LO32 LOA FSTK FIMG SB BLK FPA SEP).
    intros a1' a2' m' MU WM MI' ST'. apply ExecF.evtF_done.
    assert (CHG : chg lo (bv_unsigned sp) m m')
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    unfold GzDirectSAUK.gzdirect_postSAUK.
    exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (gzd_callpost_stkA L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    split.
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    split; [exact HIH|]. split; [exact HRH|].
    split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|].
    split; [intros b0 _ _; reflexivity|].
    split.
    { intros _. split.
      - intros a Ha. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I].
      - intros b k a Hb _ Hk Hr.
        assert (Hbb : In b (gz_blks g))
          by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
        destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'.
        injection Hk' as <-.
        destruct (HB k (in_or_app _ _ _ (or_intror Hin'))) as (K0 & K1 & K2).
        apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I]. }
    intros MR'. destruct (HLE MR') as (E1 & E2 & E3 & E4 & EC & _ & _ & E7 & _).
    split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact EC | exact E7].
  Qed.

   
   
   
   
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
   
  Hypothesis P_FRAME : @GzCallAU.GZA_LOCPIN_FRAME rc psegsAUS RATPA LOCPS.
   
  Hypothesis E_ALIGN : GzCallAU.GZA_ERRNO_ALIGN errno_addrA RATPA.

  

  Definition gzd_lookQ (IH : (N -> option ablk3) -> gzst -> list ablk3 -> Prop)
      (L : alayout) (RNG : footprint) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (ra_k sp_k gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo B p : Z) (g : gzst) (m2 : mem)
      : ((Z * gzst) * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun r st' RNG' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list ablk3),
        ms' = MS (mkR ra_k sp_k gp tp t0' t1' t2' s0 s1 (GzReadP.wz (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5
                      s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 F' (ret_pc ra_k) fc' None m' (seg_rom psegsAUS)
        /\ call_postA GZLOOK_DEPTH_SAU sp_k tp L RNG LB LBL FK
             (fun a => GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m2 st' d' m'
             LBL' fc' B RNG'
        /\ GzReadSAU.rd_hpostA gz_defrep gz_infrep snd p res m' (bmapA (DState.d_blocks d') LBL')
        /\ IH (bmapA (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
        /\ GzCallAU.gz_lkeepA d d' LBL LBL'
        /\ GzReadSAUW2.blk_mkeepA g (snd res) (bmapA (DState.d_blocks d) LBL) (bmapA (DState.d_blocks d') LBL')
        /\ GzReadRun.gz_wq (snd res) /\ GzReadRun.gz_ui (snd res) /\ GzReadRun.gz_msgok (snd res)
        /\ GzReadRun.gz_rdWB (snd res) /\ (gz_how (snd res) = COPY -> gz_avail_in (snd res) = 0)
        /\ GzReadSAUW2.rd_f2sA (snd res) d'.

   
  Definition gzd_look_contractA (IH : (N -> option ablk3) -> gzst -> list ablk3 -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B p : Z) (g : gzst),
      bv_unsigned a0 = p -> 0 < p ->
      call_preA GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      GzReadM.gz_rinv g -> gz_how g = LOOK -> gzd_lookE g d m tp ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
           (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g) d) st
        (gzd_lookQ IH L RNG d LB LBL FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B p g m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).

  

  Lemma gzd_look_contract_of_stmtA :
    GzReadSAUW2C.gz_look_stmtSAUW2K AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS LOCPS RESV gz_defrep gz_infrep
      GZLOOK_DEPTH_SAU ->
    gzd_look_contractA (fun L' gl LBs => GzStateBlkA.gz_in_heapA L' gl LBs).
  Proof.
    intros HL L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 t3 t4 t5 t6 F fc lo B p g Ha0 Hp0 Hpre Hrep HIH HRI HOW (E1 & E2 & E3 & E4 & EC & E5 & E6 & E7 & E8).
    eapply implMDA_monoD.
    - eapply (HL p g a1 a2).
      + split; [exact Ha0|]. split; reflexivity.
      + exact Hpre.
      + exact Hrep.
      + exact HIH.
      + split; [exact Hp0|]. split; [exact HRI|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
        split; [exact HOW|]. split; [exact E5 | exact E6].
      + exact E7.
      + split; [| exact E8]. pose proof Hpre as [_ (XT & _)].
        first [rewrite XT | rewrite <- XT]. exact E_ALIGN.
      + intros a [].
      + intros a [].
    - intros r st' RNG' ms' HQ. destruct r as [res d'].
      destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m'
                      & LBL' & E & CP & LK & IHp & DP & ((HPA & WQ & UI & CO) & MK & MO & RW)).
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m', LBL'.
      split; [exact E|]. split; [exact CP|]. split; [exact HPA|]. split; [exact IHp|]. split; [exact LK|].
      split; [exact MK|]. split; [exact WQ|]. split; [exact UI|]. split; [exact MO|]. split; [exact RW|].
      split; [exact CO | exact DP].
  Qed.

  Lemma gzdirect_look_headA : forall (IH : (N -> option ablk3) -> gzst -> list ablk3 -> Prop),
      gzd_look_contractA IH -> forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    GzReadM.gz_rhinv g ->
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true -> gzd_lookE g d m tp ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g) d) st
      (fun r st' RNG' ms' => exists (m2 : mem) (j8 : list byte),
         munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2
         /\ rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
         /\ gzd_lookQ IH L RNG d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gzdirect + 144))
              (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 0)
              (Z_to_bv 64 (Z.shiftr p 3 + SHB)) s4 s5 s6 s7 s8 s9 s10 s11 lo B p g m2 r st' RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS)).
  Proof.
    intros IH HLK L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH HRH Hpre GL HLE.
    destruct (gzd_looks_factsA g GL) as (MR & HO0 & HV0).
    destruct (gzd_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO32 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    destruct (gzd_cellsA m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CV & CM & _ & CH).
    rewrite HV0 in CV. rewrite MR in CM.
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; apply Z.eqb_eq; exact MR).
    unfold GzStateP.pick in CH. rewrite RD, HO0 in CH.
    apply implMDA_prefixD.
    eapply (GzDirectWalkSAU.gzd_entry_to_lookAU RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p Ea0 Hp ltac:(lia) CV CM CH MI ST LO32 LOA FSTK FIMG SB BLK FPA
              SEP).
    intros a1' a2' m2 j8 MU WM MI2 ST2 FR.
    apply ExecF.evtF_done. cbv beta.
    assert (CHG : chg lo (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    assert (CHGq : chg (bv_unsigned sp + -48) (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 (bv_unsigned sp + -48) (bv_unsigned sp) 48);
          [lia | lia | exact MU | exact WM]).
     
    assert (Hpre2 : call_preA GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S L RNG m2 st d LB LBL FK
                      (Z_to_bv 64 (AddrAUS.f_gzdirect + 144)) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo B).
    { eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
                DSTK GzReadP.GZLOOK_TICKS_S GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S L RNG m m2 st d LB LBL FK ra _ sp
                tp fc (bv_unsigned sp + -48) lo B Hpre).
      - exact DEPTH0.
      - unfold GzDirectSAU.GZDIRECT_STACK_SAU. lia.
      - lia.
      - lia.
      - replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia. reflexivity.
      - lia.
      - vm_compute. reflexivity.
      - exact CHGq.
      - exact MI2.
      - replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by lia. exact ST2. }
    assert (Hrep2 : repA m2 (bmapA (DState.d_blocks d) LBL) p g).
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    eapply implMDA_monoD.
    - eapply HLK.
      + apply unsigned_lit; lia.
      + exact Hp.
      + exact Hpre2.
      + exact Hrep2.
      + exact (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH).
      + split; [exact HRH | exact HV0].
      + exact HO0.
      + destruct HLE as (E1 & E2 & E3 & E4 & EC & E5 & E6 & E7 & E8).
        split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact EC|].
        split; [exact E5|].
        split; [exact E6|]. split; [exact E7|].
        pose proof Hpre as [_ (XT & _)].
        assert (PIN : forall t : word, t = Z_to_bv 64 RATPA -> GzCallAU.gz_locale_pinA psegsAUS LOCPS m t ->
                  GzCallAU.gz_locale_pinA psegsAUS LOCPS m2 t).
        { intros t Et Hpin. subst t. exact (P_FRAME m m2 lo (bv_unsigned sp) Hpin LOA CHG). }
        apply PIN; [first [exact XT | symmetry; exact XT] | exact E8].
    - intros r st' RNG' ms' HQ. exists m2, j8.
      split; [exact MU|]. split; [exact WM|]. split; [exact FR | exact HQ].
  Qed.

   
   
   
   
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
   
  Hypothesis X_BELOW : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.

  

  Lemma gzd_frame_backA : forall Dk (sp_k tp : word) L RNG RNG' LB LBL LBL' FK (Xk : Z -> Prop) lo B (m1 m' : mem)
      st' d' fc' (cs : list cell),
    call_postA Dk sp_k tp L RNG LB LBL FK Xk lo m1 st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA -> ATOP <= bv_unsigned sp_k ->
    bv_unsigned sp_k + Z.of_nat (cells_size cs) <= 2 ^ 47 ->
    (forall a, bv_unsigned sp_k <= a < bv_unsigned sp_k + Z.of_nat (cells_size cs) -> ~ Xk a) ->
    rw_cells psegsAUS m1 (bv_unsigned sp_k) cs -> rw_cells psegsAUS m' (bv_unsigned sp_k) cs.
  Proof.
    intros Dk sp_k tp L RNG RNG' LB LBL LBL' FK Xk lo B m1 m' st' d' fc' cs CP Etp HA H47 HX HC.
    assert (SAME : forall a, bv_unsigned sp_k <= a < bv_unsigned sp_k + Z.of_nat (cells_size cs) ->
              m' (wa a) = m1 (wa a) /\ (wview psegsAUS m1 (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha.
      apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE Dk sp_k tp L RNG RNG' LB LBL LBL' FK
               Xk lo B m1 m' st' d' fc' a CP); [lia | lia | exact (HX a Ha) |].
      intros XS. rewrite Etp in XS. pose proof (X_BELOW a XS). lia. }
    apply (GzStateKeepAU.rw_cells_agree_wkA m1 m' (bv_unsigned sp_k) cs HC).
    - intros a Ha. exact (proj2 (SAME a Ha)).
    - intros a Ha. exact (proj1 (SAME a Ha)).
  Qed.

   
  Lemma gzd_gzfp_belowA : forall (Lm : N -> option ablk3) (LBs : list ablk3) p g a,
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 <= p -> p + 248 <= ATOP ->
    GzStateBlkA.gzfpA Lm p g a -> 0 <= a < ATOP.
  Proof.
    intros Lm LBs p g a HIH HB P0 P1 HF. unfold GzStateBlkA.gzfpA in HF.
    destruct HF as [H | (b & k & Hb & _ & Hk & Ha)]; [lia|].
    pose proof (GzStateAU.gz_in_heapA_blk Lm g LBs b k HIH Hb Hk) as Hin. destruct (HB k Hin) as (K0 & K1 & K2). lia.
  Qed.

   
  Lemma gzd_tail_frameA : forall Dk (sp tp : word) L RNG RNG' LB LBL LBL' FK (Lm : N -> option ablk3) p g lo B
      (m2 m' : mem) st' d' fc' (cs : list cell),
    call_postA Dk (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG LB LBL FK
      (fun a => GzStateBlkA.gzfpA Lm p g a \/ GzReadP.no_buf a) lo m2 st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA -> ATOP <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
    GzStateBlkA.gz_in_heapA Lm g (LB ++ LBL) ->
    (forall k, In k (LB ++ LBL) ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 <= p -> p + 248 <= ATOP ->
    Z.of_nat (cells_size cs) <= 48 ->
    rw_cells psegsAUS m2 (bv_unsigned sp + -48) cs -> rw_cells psegsAUS m' (bv_unsigned sp + -48) cs.
  Proof.
    intros Dk sp tp L RNG RNG' LB LBL LBL' FK Lm p g lo B m2 m' st' d' fc' cs CP Etp LOA LO32 S47 HIH HB P0 P1 SZc HC.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    rewrite <- USP. rewrite <- USP in HC.
    apply (gzd_frame_backA Dk _ tp L RNG RNG' LB LBL LBL' FK _ lo B m2 m' st' d' fc' cs CP Etp);
      [rewrite USP; lia | rewrite USP; lia | | exact HC].
    intros a Ha. rewrite USP in Ha. intros [XA | XN]; [| exact XN].
    pose proof (gzd_gzfp_belowA Lm (LB ++ LBL) p g a HIH HB P0 P1 XA). lia.
  Qed.


  

  Lemma gzd_tail_walkA : forall (L : alayout) (RNG RNG1 : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PStateA) (d : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock) (p : Z) (g gl : gzst) (lo B : Z)
      (m2 m' : mem) (d1 : DSA) (st1 : PStateA) (fc' : bv 32) (F' : bvmap 5 word)
      (t0' t1' t2' a0' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' : word)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 j8 : list byte),
    0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    call_postA GZLOOK_DEPTH_SAU (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG LB LBL FK
      (fun a => GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m2 st1 d1 m' LBL' fc'
      B RNG1 ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d1) LBL') (gz_self gl) p 248 ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells gl pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gz_ranges gl -> gz_blkA m' p ->
    GzReadM.gz_rhinv gl ->
        ((Z.min (gz_have gl) (gz_skip gl) = 0
      \/ 0 < (if GzStateP.gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64)
     /\ (if GzStateP.gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64 + Z.min (gz_have gl) (gz_skip gl)
        < 2 ^ 64) ->
    (forall (c1 c2 c3 c4 c5 c6 c7 u0 u1 : word) (m3 : mem),
       munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m' m3 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m' m3 -> mem_inv psegsAUS m3 ->
       stk psegsAUS m3 lo (bv_unsigned sp) ->
       rw_cells psegsAUS m3 p [C4 (Z_to_bv 64 (gz_have gl - Z.min (gz_have gl) (gz_skip gl)))] ->
       rw_cells psegsAUS m3 (p + 8)
         [C8 (Z_to_bv 64 ((if GzStateP.gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64
                          + Z.min (gz_have gl) (gz_skip gl)))] ->
       rw_cells psegsAUS m3 (p + 16) [C8 (Z_to_bv 64 (gz_pos gl + Z.min (gz_have gl) (gz_skip gl)))] ->
       rw_cells psegsAUS m3 (p + 112) [C8 (Z_to_bv 64 (gz_skip gl - Z.min (gz_have gl) (gz_skip gl)))] ->
       ExecF.evtF psegsAUS RNG1 Q
         (MS (mkR ra sp gp tp u0 u1 t2' s0 s1 (Z_to_bv 64 (if gz_direct gl =? 1 then 1 else 0)) c1 c2 c3 c4 c5 c6
                  c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (ret_pc ra) fc' None m3 (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG1 Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzdirect + 144)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2'
               (Z_to_bv 64 p) (Z_to_bv 64 SHB) a0' b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 0) (Z_to_bv 64 (Z.shiftr p 3 + SHB)) s4 s5 s6
               s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F' (ret_pc (Z_to_bv 64 (AddrAUS.f_gzdirect + 144))) fc' None m' (seg_rom psegsAUS)).
  Proof.
    intros L RNG RNG1 Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL LBL' FK p g gl lo B m2 m'
      d1 st1 fc' F' t0' t1' t2' a0' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' pa ma ia oa nx st0 jk hw ef rs fn ni no ao
      pad1 pad2 zr1 zr2 j8 Hp Hrep HIH Hpre FR CP Hs' Hc' Hrg' BLK' HRH' NXQ K.
    destruct (gzd_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO32 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & XP & ND & IDS).
    rewrite USP in Q3.
     
    pose proof (gzd_tail_frameA GZLOOK_DEPTH_SAU sp tp L RNG RNG1 LB LBL LBL' FK _ p g lo B m2 m' st1 d1 fc'
                  [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] CP X1 LOA
                  LO32 S47 (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB HP0 HPB
                  ltac:(cbn [cells_size csize]; lia) FR) as FR'.
     
    assert (FP1 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG1 lo).
    { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo);
        [now vm_compute | now vm_compute | exact LOA | exact Q1 | exact P15]. }
    destruct FP1 as (G1 & _ & G3 & _).
    assert (FSTK1 : rng RNG1 lo (bv_unsigned sp - lo))
      by (apply (ExecF.rng_sub RNG1 lo (ABase.al_top L - lo)); [exact G1 | lia | lia]).
     
    destruct Hs' as (k & Hk & Hka & Hks).
    assert (Hin' : In k (LB ++ LBL')) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)).
    assert (INB' : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL' FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin').
    assert (HBk : 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                  /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INB').
    destruct HBk as (KB0 & KBS & KB1).
    destruct (L4 _ _ _ _ _ k Q5 INB') as (R1 & R2).
    rewrite Hka in R1, R2, KB0, KB1.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG1 p (LibBlkMapA.ab3_size k) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG1 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    assert (KV : rw_cells psegsAUS m' p [C4 (Z_to_bv 64 (gz_have gl))]).
    { assert (K0 : rw_cells psegsAUS m' (p + 0) [C4 (Z_to_bv 64 (gz_have gl))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 0 1 Hc').
      rewrite Z.add_0_r in K0. exact K0. }
    set (nx0 := if GzStateP.gz_next_live gl then oa + gz_next gl else nx).
    assert (KN : rw_cells psegsAUS m' (p + 8) [C8 (Z_to_bv 64 nx0)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 2 1 Hc').
    assert (KP : rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos gl))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 3 1 Hc').
    assert (KD : rw_cells psegsAUS m' (p + 64) [C4 (Z_to_bv 64 (gz_direct gl))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 11 1 Hc').
    assert (KS : rw_cells psegsAUS m' (p + 112) [C8 (Z_to_bv 64 (gz_skip gl))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 22 1 Hc').
    assert (EM : Z_to_bv 64 (nx0 mod 2 ^ 64) = Z_to_bv 64 nx0) by exact (Z_to_bv_mod64 nx0).
    assert (KN' : rw_cells psegsAUS m' (p + 8) [C8 (Z_to_bv 64 (nx0 mod 2 ^ 64))]) by (rewrite EM; exact KN).
    pose proof (Z.mod_pos_bound nx0 (2 ^ 64) ltac:(lia)) as NXR.
    pose proof Hrg' as Hrg0.
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg'.
    destruct Hrg' as (RG1 & RG2 & _ & _ & _ & _ & RG7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG18 & _).
    pose proof HRH' as HRH0. unfold GzReadM.gz_rhinv in HRH0.
    destruct HRH0 as (_ & _ & _ & _ & _ & _ & _ & HS0 & _).
     
    destruct NXQ as (NXP & NXH).
    assert (PSH : gz_pos gl + Z.min (gz_have gl) (gz_skip gl) < 2 ^ 63).
    { pose proof (gzd_skip_rangesA gl HRH' Hrg0) as RS. unfold gz_ranges, gz_s64 in RS.
      destruct RS as (_ & RS2 & _). rewrite (gzd_skip_posA gl HRH' Hrg0) in RS2. lia. }
    rewrite (ret_pc_even (AddrAUS.f_gzdirect + 144) ltac:(lia) ltac:(vm_compute; reflexivity)).
    eapply (GzDirectWalkSAU.gzd_from_lookAU RNG1 Q (Z_to_bv 64 (AddrAUS.f_gzdirect + 144)) sp gp tp t0' t1' t2' a0'
              b1 b2 b3 b4 b5 b6 b7 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ra s0 s1 s2 s3 j8 F' fc' m' lo p
              (gz_have gl) (nx0 mod 2 ^ 64) (gz_pos gl) (gz_skip gl) (gz_direct gl)
              Hp ltac:(lia) RG1 NXR RG2 ltac:(lia) RG7 NXP NXH PSH KV KN' KP KD KS Q2).
    - replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact Q3.
    - exact FR'.
    - exact LO32.
    - exact LOA.
    - exact S47.
    - exact FSTK1.
    - exact G3.
    - exact BLK'.
    - exact (conj R1 R2).
    - exact SEP.
    - intros c1 c2 c3 c4 c5 c6 c7 u0 u1 m3 MU3 WM3 MI3 ST3 CV3 CN3 CP3 CS3.
      exact (K c1 c2 c3 c4 c5 c6 c7 u0 u1 m3 MU3 WM3 MI3 ST3 CV3 CN3 CP3 CS3).
  Qed.


   
  Hypothesis W_AHEAP : GzCallAU.GZA_AHEAP_WR psegsAUS AHEAPS.
  Hypothesis W_APRES : GzCallAU.GZA_APRES_WR psegsAUS apresS.
  Hypothesis W_RAUXV : GzCallAU.GZA_RAUXV_WR psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : GzCallAU.GZA_SCHED_WR psegsAUS AHEAPS sched_rep.
  Hypothesis W_RT : GzCallAU.GZA_RT_WR psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : GzCallAU.GZA_GLOB_WR psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : GzCallAU.GZA_STKSH_WR psegsAUS AHEAPS.
  Hypothesis W_SYS : GzCallAU.GZA_SYS_WR psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : GzCallAU.GZA_ERRNO_WR psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_SHIFT : GzCallAU.GZA_APRES_SHIFT apresS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : GzCallAU.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
   
  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.

   
  Hypothesis A_POS : GzCallAU.GZA_AHEAP_POS AHEAPS.

  

  Lemma gzdirect_look_tailA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z)
      (m2 : mem) (j8 : list byte) (a1 : Z * gzst) (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state),
    0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2 ->
    rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    gzd_lookQ (fun L' gl LBs => GzStateBlkA.gz_in_heapA L' gl LBs) L RNG d LB LBL FK
      (Z_to_bv 64 (AddrAUS.f_gzdirect + 144)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp (Z_to_bv 64 p)
      (Z_to_bv 64 SHB) (Z_to_bv 64 0)
              (Z_to_bv 64 (Z.shiftr p 3 + SHB)) s4 s5 s6 s7 s8 s9 s10 s11 lo B p g m2 (a1, d1) st1 RNG1
      ms1 ->
    ExecF.evtF psegsAUS RNG1
      (GzDirectSAUK.gzdirect_postSAUK AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
         rt_cellsS glob_shzS gz_defrep gz_infrep GZLOOK_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         L RNG d LB LBL FK lo p B g m
         ((GzqS.gzdirect_m (GzReadM.gz_skip_have_m (snd a1)), GzReadM.gz_skip_have_m (snd a1)), d1) st1 RNG1) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL FK p g lo B m2 j8 a1 d1 st1 RNG1 ms1
      Hp Hrep HIH Hpre GL MU WM FR HQ.
    destruct a1 as [r1 gl]. unfold gzd_lookQ in HQ.
    destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                    & Ems & CP & HP & HIH' & LK' & MK' & WQ' & UI' & MO' & RW' & CO' & DP').
    cbn [fst snd] in Ems, HP, HIH', MK', WQ', UI', MO', RW', CO', DP' |- *. subst ms1.
    unfold GzReadSAU.rd_hpostA, GzReadSAU.repA in HP. destruct HP as (Hrep' & HRH').
    pose proof Hrep' as Hrep'0.
    destruct Hrep'0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs' & Hc' & LP1 & LP2 & LZ1 & LZ2 & Hrg' & Hrest' & Hbufs' & Hmode' & Hap' & BLK').
     
    assert (NXQ : (Z.min (gz_have gl) (gz_skip gl) = 0
                   \/ 0 < (if GzStateP.gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64)
                  /\ (if GzStateP.gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64
                     + Z.min (gz_have gl) (gz_skip gl) < 2 ^ 64).
    { pose proof (Z.mod_pos_bound (if GzStateP.gz_next_live gl then oa + gz_next gl else nx) (2 ^ 64) ltac:(lia)) as MB.
      destruct (Z.eq_dec (Z.min (gz_have gl) (gz_skip gl)) 0) as [E0 | NE0]; [split; [left; exact E0 | lia]|].
      pose proof (gzd_skip_nA gl HRH') as (NN0 & NN1).
      pose proof HRH' as HX. cbn [snd] in HX. unfold GzReadM.gz_rhinv in HX. destruct HX as (HX1 & _ & HX3 & HX4 & HX5 & _).
      assert (HVP : 0 < gz_have gl) by lia. destruct (HX5 HVP) as (NX0 & NX1).
      destruct HX3 as [(SZ0 & _) | (SZP & bi & ii & bo & oo & _ & _ & EO & LO)];
        [exfalso; clear - SZ0 NX0 NX1 HVP; lia|].
      assert (BF : GzStateP.gz_bufs gl = true)
        by (unfold GzStateP.gz_bufs; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
      destruct Hrest' as (_ & _ & _ & _ & HB2 & _). destruct (HB2 BF) as (_ & HO). rewrite EO in HO.
      destruct HO as ((kb & Hkb & Hkba & Hkbs) & _).
      pose proof (@ATOP_hi rc) as AHI0.
      pose proof CP as ((_ & _ & _ & _ & QA & _) & _).
      assert (INo : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL' FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
            exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)).
      assert (HBo : 0 <= LibBlkMapA.ab3_addr kb /\ 0 <= LibBlkMapA.ab3_size kb
                    /\ LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb <= ATOP) by exact (L3 _ _ _ _ _ _ QA INo).
      assert (KP0 : 0 < LibBlkMapA.ab3_addr kb)
        by (pose proof (A_POS L RNG1 _ _ m' (GzCallAU.to_ablockS kb) QA INo) as KQ; destruct kb as [[kq1 kq2] kq3];
            exact KQ).
      assert (RDx : GzStateP.gz_rd gl = true) by (unfold GzStateP.gz_rd; apply Z.eqb_eq; exact HX1).
      assert (NLx : GzStateP.gz_next_live gl = true)
        by (unfold GzStateP.gz_next_live; rewrite RDx; apply Z.ltb_lt; exact HVP).
      rewrite NLx. rewrite Z.mod_small by lia. split; [right; lia | lia]. }
    eapply (gzd_tail_walkA L RNG RNG1 _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL LBL' FK p g
              gl lo B m2 m' d1 st1 fc' F' t0' t1' t2' _ b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' pa ma ia oa nx st0 jk hw ef
              rs fn ni no ao pad1 pad2 zr1 zr2 j8 Hp Hrep HIH Hpre FR CP Hs' Hc' Hrg' BLK' HRH' NXQ).
    intros c1 c2 c3 c4 c5 c6 c7 u0 u1 m3 MU3 WM3 MI3 ST3 CV3 CN3 CP3 CS3.
    apply ExecF.evtF_done.
    destruct (gzd_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO32 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & XP & ND & IDS).
    pose proof (gzd_skip_nA gl HRH') as (N0 & N1).
     
    destruct Hs' as (k & Hk & Hka & Hks).
    assert (Hin' : In k (LB ++ LBL')) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)).
    assert (INB' : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL' FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin').
    assert (HBk : 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                  /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INB').
    destruct HBk as (KB0 & KBS & KB1). rewrite Hka in KB0, KB1.
    unfold GzDirectSAUK.gzdirect_postSAUK.
    exists u0, u1, t2', c1, c2, c3, c4, c5, c6, c7, t3', t4', t5', t6', F', fc', m3, LBL'.
    split; [reflexivity|].
    split.
    {  
      apply (GzDpostSeqAU.gz_call_post_seq_wfA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS aclientS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 W_SYS W_ERRNO A_TRANS
               A_SHIFT C_APRES C_STKSH X_STKSH DSTK GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra
               sp (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc fc' lo B m2 m' m3
               (fun a => GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a)
               (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) st1 d1 LBL' RNG1
               [(bv_unsigned sp - 48, bv_unsigned sp)]
               [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] Hpre).
      - rewrite USP. lia.
      - rewrite USP. unfold GzDirectSAU.GZDIRECT_STACK_SAU. lia.
      - exact DEPTH0.
      - rewrite USP. Z.div_mod_to_equations. lia.
      - exact MU.
      - exact WM.
      - constructor; [left; cbn [fst snd]; rewrite USP; lia | constructor].
      - exact CP.
      - exact MU3.
      - exact WM3.
      - assert (WIN : forall lo' hi', p <= lo' -> hi' <= p + 120 ->
                  (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) <= fst (lo', hi') /\ snd (lo', hi') <= bv_unsigned sp)
                  \/ ((exists k0 : ablk3, In (GzCallAU.to_ablockS k0) (GzCallAU.gz_blocksA LB LBL' FK)
                         /\ LibBlkMapA.ab3_addr k0 <= fst (lo', hi')
                         /\ snd (lo', hi') <= LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0)
                      /\ (forall a, fst (lo', hi') <= a < snd (lo', hi') ->
                            GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a))).
        { intros lo' hi' W1 W2. right. split.
          - exists k. split; [exact INB'|]. cbn [fst snd]. rewrite Hka. lia.
          - intros a Ha. cbn [fst snd] in Ha. unfold GzStateBlkA.gzfpA. left. lia. }
        constructor; [apply WIN; lia|]. constructor; [apply WIN; lia|]. constructor; [apply WIN; lia | constructor].
      - exact MI3.
      - destruct (stk_split psegsAUS m3 lo (bv_unsigned sp + -48) (bv_unsigned sp) ST3 ltac:(lia)) as [_ S2].
        rewrite USP. exact S2.
      - intros a [XA | []]. left. exact XA.
      - intros a Ha [XA | []]. rewrite USP in Ha.
        unfold GzStateBlkA.gzfpA in XA. destruct XA as [XA | (b & kb & Hb & _ & Hkb & XA)].
        + pose proof Hrep as Hrep0.
          destruct Hrep0 as (pa0 & ma0 & ia0 & oa0 & nx00 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & pd1
                             & pd2 & z1 & z2 & (k0 & Hk0 & Hka0 & Hks0) & _).
          assert (IN0 : In (GzCallAU.to_ablockS k0) (GzCallAU.gz_blocksA LB LBL FK))
            by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                exact (LibBlkMapA.bmapA_In _ _ _ _ Hk0)).
          apply (A_OFFSH L RNG _ _ m k0 a P1 IN0 ltac:(lia)). rewrite Hka0. lia.
        + assert (INb : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL FK))
            by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                exact (GzStateAU.gz_in_heapA_blk _ g LBL b kb HIH Hb Hkb)).
          exact (A_OFFSH L RNG _ _ m kb a P1 INb ltac:(lia) XA). }
    set (g' := GzReadM.gz_skip_have_m gl).
    pose proof HRH' as HMl. unfold GzReadM.gz_rhinv in HMl. destruct HMl as (MRl & _).
    assert (RDl : GzStateP.gz_rd gl = true) by (unfold GzStateP.gz_rd; apply Z.eqb_eq; exact MRl).
    split.
    {  
      apply (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m' m3 (bmapA (DState.d_blocks d1) LBL') p gl g' pa ma
               ia oa ((if GzStateP.gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64
                      + Z.min (gz_have gl) (gz_skip gl))
               st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep' (gzd_skip_same_blocksA gl)
               (gzd_skip_restA gz_defrep gz_infrep m' _ p gl pa ma ia oa Hrest' HRH') (gzd_skip_rangesA gl HRH' Hrg')
               Hbufs' Hmode' LP1 LP2 LZ1 LZ2 WM3).
      -  
        assert (SHK : forall a, 0 <= a < 2 ^ 47 -> m3 (wa (shadow_of a)) = m' (wa (shadow_of a))).
        { intros a Ha. pose proof (A_OFFSH L RNG1 _ _ m' k a Q5 INB' Ha) as NS. rewrite Hka in NS.
          pose proof (GzDpostSeqAU.sh_addrA a Ha) as SA.
          apply MU3. cbn [outside]. rewrite wa_unsigned by lia. repeat split; lia. }
        assert (FB : forall a, p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d1) LBL')
                                                   (GzStateBlkA.gz_ownedA gl) a -> 0 <= a < ATOP).
        { intros a [H | (b & kb & Hb & Hkb & Hr)]; [lia|].
          assert (INb : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL' FK))
            by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)).
          assert (HBb : 0 <= LibBlkMapA.ab3_addr kb /\ 0 <= LibBlkMapA.ab3_size kb
                        /\ LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INb).
          lia. }
        unfold GzLeafRebuildAU.gz_stw_keepA. split; [| split].
        + intros a Ha NW. pose proof (FB a Ha) as RA. unfold GzStateP.gz_state_w in NW.
          apply MU3. cbn [outside]. rewrite wa_unsigned by lia. repeat split; lia.
        + intros a Ha. pose proof (FB a Ha) as RA. apply SHK. lia.
        + intros b kb Hb Hkb.
          assert (INb : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL' FK))
            by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)).
          assert (HBb : 0 <= LibBlkMapA.ab3_addr kb /\ 0 <= LibBlkMapA.ab3_size kb
                        /\ LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INb).
          apply SHK. lia.
      -  
        rewrite <- (gzd_skip_posA gl HRH' Hrg') in CP3.
        apply (gzd_cells_takeA m' m3 p gl pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Hc' MU3 WM3
                 CV3 CN3 CP3 CS3).
        intros NLV. unfold GzStateP.gz_next_live in NLV.
        change (GzStateP.gz_rd (GzReadM.gz_skip_have_m gl)) with (GzStateP.gz_rd gl) in NLV. rewrite RDl in NLV.
        apply Z.ltb_lt in NLV.
        change (gz_have (GzReadM.gz_skip_have_m gl)) with (gz_have gl - Z.min (gz_have gl) (gz_skip gl)) in NLV.
        assert (NLl : GzStateP.gz_next_live gl = true)
          by (unfold GzStateP.gz_next_live; rewrite RDl; apply Z.ltb_lt; lia).
        rewrite NLl. rewrite bv_mod_addD.
        change (gz_next (GzReadM.gz_skip_have_m gl)) with (gz_next gl + Z.min (gz_have gl) (gz_skip gl)).
        f_equal. lia. }
    split.
    {  
      destruct HIH' as (I1 & I2 & I3). split; [exact I1|]. split; [| exact I3].
      intros b Hb. destruct (I2 b Hb) as (kb & Hkb & _). exists kb.
      split; [exact Hkb | exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)]. }
    split; [intros _; exact (gzd_skip_rhinvA gl HRH')|].
    split; [exact LK'|].
    split; [intros b0 Hb0 Hb0'; exact (MK' b0 Hb0 Hb0')|].
    split; [intros GF; rewrite GL in GF; discriminate GF|].
    intros _. split; [exact WQ'|]. split; [exact UI'|]. split; [exact MO'|]. split; [exact RW'|].
    split; [exact CO' | exact DP'].
  Qed.


   
   
   
   
  Hypothesis H_LOOK :
    GzReadSAUW2C.gz_look_stmtSAUW2K AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS LOCPS RESV gz_defrep gz_infrep
      GZLOOK_DEPTH_SAU.

  Lemma gzdirect_look_routeA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    call_preA DSTK GzReadP.GZLOOK_TICKS_S L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true -> gzd_lookE g d m tp ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g) d) st
      (GzDirectSAUK.gzdirect_postSAUK AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
         rt_cellsS glob_shzS gz_defrep gz_infrep GZLOOK_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         L RNG d LB LBL FK lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzdirect) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH HRH Hpre GL HLE.
    assert (HRH0 : GzReadM.gz_rhinv g) by (apply HRH; exact (proj1 (gzd_looks_factsA g GL))).
     
    eapply (ZliftThenA.zliftS_thenA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0 _
              (fun hk => ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g)
                           (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))))
              (fun q => Prog.MRet ((GzqS.gzdirect_m (fst q), fst q), snd q))
              (fun g1 => (GzqS.gzdirect_m g1, g1)) d st
              (fun r st' RNG' ms' =>
                 GzDirectSAUK.gzdirect_postSAUK AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                   rt_cellsS glob_shzS gz_defrep gz_infrep GZLOOK_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 L RNG d LB LBL FK lo p B g m ((GzqS.gzdirect_m (fst r), fst r), snd r) st' RNG' ms')).
    - unfold GzqM.gzdirect_hm. rewrite GL. reflexivity.
    - intros a gs. reflexivity.
    - eapply (ZliftThenA.zliftS_thenA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _ ZHooksD.G0 _
                (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g)
                (fun q => Prog.MRet (GzReadM.gz_skip_have_m (snd (fst q)), snd q))
                (fun rg => GzReadM.gz_skip_have_m (snd rg)) d st).
      + reflexivity.
      + intros a gs. reflexivity.
      + exact (gzdirect_look_headA _ (gzd_look_contract_of_stmtA H_LOOK) L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B Ha0 Hp
                 Hrep HIH HRH0 Hpre GL HLE).
      + intros r1 g1 E1 d1 st1 RNG1 ms1 (m2 & j8 & MU & WM & FR & HQ).
        exact (gzdirect_look_tailA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL FK p g lo
                 B m2 j8 r1 d1 st1 RNG1 ms1 Hp Hrep HIH Hpre GL MU WM FR HQ).
    - intros g2 gs2 E2 d2 st2 RNG2 ms2 HQ. apply ExecF.evtF_done. exact HQ.
  Qed.

  Theorem gzdirect_specSAUK :
    GzDirectSAUK.gzdirect_stmtSAUK AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep GZLOOK_DEPTH_SAU.
  Proof.
    unfold GzDirectSAUK.gzdirect_stmtSAUK.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH HRHB HLE Hpre.
    assert (HRH : gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) by (intros MRx; exact (proj1 (HRHB MRx))).
    destruct (GzqS.gzdirect_looks g) eqn:GL.
    - exact (gzdirect_look_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH HRH Hpre GL
               (HLE (proj1 (gzd_looks_factsA g GL)))).
    - exact (gzdirect_nolook_routeA L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH HRH Hpre GL HLE).
  Qed.

End GzDirectPfSAUK.
