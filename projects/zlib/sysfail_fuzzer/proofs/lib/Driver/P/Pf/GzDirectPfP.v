(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzqS GzqM GzqLeaf LibBlkMap GzReadM
  GzReadFuel StrError GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMallocTree RMallocRep SchedRepS ArmStmtS GzRepsC
  GzCallP GzCallConcP GzDpostSeqP ZliftSKitP ZliftThenP GzqStmtPS GzqStmtPSK GzReadP GzReadPW2 GzReadPW2C GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzDirectWalkP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation block := MallocBlocks.block.

Section GzdModelP.
  Context {rc : runConstT}.

   
   
   
  Lemma gzd_nolook_implP : forall (g : gzst) (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
    GzqS.gzdirect_looks g = false -> implM psegsS (retD (GzqS.gzdirect_m g, g) d) st Q ms ->
    implM psegsS (GzqLeaf.gzdirect_z g d) st Q ms.
  Proof using Type.
    intros g d st Q ms GL H. unfold GzqLeaf.gzdirect_z, GzqM.gzdirect_hm. rewrite GL.
    exact (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 (GzqS.gzdirect_m g, g) d st Q ms) H).
  Qed.
End GzdModelP.

 
 
 
Lemma gzd_cellsP : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m p [C4 (Z_to_bv 64 (gz_have g))]
  /\ rw_cells psegsS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
  /\ rw_cells psegsS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
  /\ rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 (pick (gz_rd g) (gz_how g) hw))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 0 1 Hc) as K0.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 4 1 Hc) as K4.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 11 1 Hc) as K11.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 13 1 Hc) as K13.
  assert (K0' : rw_cells psegsS m (p + 0) [C4 (Z_to_bv 64 (gz_have g))]) by exact K0.
  rewrite Z.add_0_r in K0'.
  split; [exact K0'|]. split; [exact K4|]. split; [exact K11 | exact K13].
Qed.

 
Lemma gzd_cells_tailP : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m p [C4 (Z_to_bv 64 (gz_have g))]
  /\ rw_cells psegsS m (p + 8) [C8 (Z_to_bv 64 (if gz_next_live g then oa + gz_next g else nx))]
  /\ rw_cells psegsS m (p + 16) [C8 (Z_to_bv 64 (gz_pos g))]
  /\ rw_cells psegsS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
  /\ rw_cells psegsS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 0 1 Hc) as K0.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 2 1 Hc) as K2.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 3 1 Hc) as K3.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 11 1 Hc) as K11.
  pose proof (GzqRepCellsP.rw_cells_slice psegsS m p _ 22 1 Hc) as K22.
  assert (K0' : rw_cells psegsS m (p + 0) [C4 (Z_to_bv 64 (gz_have g))]) by exact K0.
  rewrite Z.add_0_r in K0'.
  split; [exact K0'|]. split; [exact K2|]. split; [exact K3|]. split; [exact K11 | exact K22].
Qed.

 
Lemma gzd_swrap32_rangeP : forall x, - 2 ^ 31 <= bv_swrap 32 x < 2 ^ 31.
Proof.
  intros x. unfold bv_swrap, bv_wrap.
  assert (HM : bv_modulus 32 = 2 * 2 ^ 31) by reflexivity.
  assert (HH : bv_half_modulus 32 = 2 ^ 31) by reflexivity.
  rewrite HM, HH.
  pose proof (Z.mod_pos_bound (x + 2 ^ 31) (2 * 2 ^ 31) ltac:(lia)) as B. lia.
Qed.

Lemma gzd_swrap32_nzP : forall x, 0 <= x < 2 ^ 32 -> x <> 0 -> bv_swrap 32 x <> 0.
Proof.
  intros x R N. unfold bv_swrap, bv_wrap.
  assert (HM : bv_modulus 32 = 2 * 2 ^ 31) by reflexivity.
  assert (HH : bv_half_modulus 32 = 2 ^ 31) by reflexivity.
  rewrite HM, HH. intros E. Z.div_mod_to_equations. lia.
Qed.

Lemma gzd_c4_swrapP : forall x,
  bv_unsigned (Z_to_bv 64 (bv_swrap 32 x)) mod 2 ^ 32 = bv_unsigned (Z_to_bv 64 x) mod 2 ^ 32.
Proof.
  intros x. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

Lemma gzd_c4_normP : forall (m : mem) A x,
  rw_cells psegsS m A [C4 (Z_to_bv 64 x)] -> rw_cells psegsS m A [C4 (Z_to_bv 64 (bv_swrap 32 x))].
Proof.
  intros m A x H.
  exact (Stdio_pure.rw_cells_C4_eq psegsS m A [] _ (Z_to_bv 64 (bv_swrap 32 x)) [] (eq_sym (gzd_c4_swrapP x)) H).
Qed.

 


 
Lemma gzd_looks_factsP : forall g, GzqS.gzdirect_looks g = true ->
  gz_mode g = GZ_READ /\ gz_how g = 0 /\ gz_have g = 0.
Proof.
  intros g GL. unfold GzqS.gzdirect_looks, LOOK in GL.
  apply Bool.andb_true_iff in GL. destruct GL as [GL G3]. apply Bool.andb_true_iff in GL. destruct GL as [G1 G2].
  apply Z.eqb_eq in G1. apply Z.eqb_eq in G2. apply Z.eqb_eq in G3. split; [exact G1|]. split; [exact G2 | exact G3].
Qed.

Lemma gzd_skip_nP : forall g, GzReadM.gz_rhinv g ->
  0 <= Z.min (gz_have g) (gz_skip g) <= gz_have g /\ Z.min (gz_have g) (gz_skip g) <= gz_skip g.
Proof.
  intros g H. unfold GzReadM.gz_rhinv in H.
  destruct H as (_ & _ & _ & HV & _ & _ & _ & HS & _). lia.
Qed.

Lemma gzd_skip_same_blocksP : forall g, GzStateRebuildP.gz_same_blocks g (GzReadM.gz_skip_have_m g).
Proof.
  intros g. unfold GzStateRebuildP.gz_same_blocks. repeat split; try reflexivity. left. reflexivity.
Qed.

 
Lemma gzd_skip_haveEP : forall g,
  gz_have (GzReadM.gz_skip_have_m g) = gz_have g - Z.min (gz_have g) (gz_skip g).
Proof. reflexivity. Qed.
Lemma gzd_skip_nextEP : forall g,
  gz_next (GzReadM.gz_skip_have_m g) = gz_next g + Z.min (gz_have g) (gz_skip g).
Proof. reflexivity. Qed.
Lemma gzd_skip_modeEP : forall g, gz_mode (GzReadM.gz_skip_have_m g) = gz_mode g.
Proof. reflexivity. Qed.

Lemma gzd_skip_winP : forall g, GzReadM.gz_rhinv g ->
  gz_win_in (gz_out_live g) (gz_out_live (GzReadM.gz_skip_have_m g)).
Proof.
  intros g H. pose proof (gzd_skip_nP g H) as (N0 & N1).
  pose proof H as HM. unfold GzReadM.gz_rhinv in HM. destruct HM as (MR & _).
  unfold gz_win_in, gz_out_live.
  rewrite gzd_skip_modeEP, gzd_skip_haveEP, gzd_skip_nextEP.
  rewrite (proj2 (Z.eqb_eq _ _) MR).
  destruct (Z.ltb_spec 0 (gz_have g - Z.min (gz_have g) (gz_skip g))) as [P|P]; [|left; reflexivity].
  right. destruct (Z.ltb_spec 0 (gz_have g)) as [P2|P2]; [|lia]. cbn [fst snd]. lia.
Qed.

Lemma gzd_skip_restP : forall (dr : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
    (ir : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
    (m : mem) (L : N -> option block) p g pa ma ia oa,
  gzrest psegsS dr ir m L p g pa ma ia oa -> GzReadM.gz_rhinv g ->
  gzrest psegsS dr ir m L p (GzReadM.gz_skip_have_m g) pa ma ia oa.
Proof.
  intros dr ir m L p g pa ma ia oa HR HI.
  apply (gzrest_rewin_out psegsS dr ir m L p g (GzReadM.gz_skip_have_m g) pa ma ia oa HR); try reflexivity.
  exact (gzd_skip_winP g HI).
Qed.

Lemma gzd_s64_smallP : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (Z.ltb_spec (x mod 2 ^ 64) (2 ^ 63)); Z.div_mod_to_equations; lia.
Qed.

 
Lemma gzd_skip_rhinvP : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzReadM.gz_skip_have_m g).
Proof.
  intros g H. pose proof (gzd_skip_nP g H) as (N0 & N1).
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

Lemma gzd_skip_rangesP : forall g, GzReadM.gz_rhinv g -> gz_ranges g -> gz_ranges (GzReadM.gz_skip_have_m g).
Proof.
  intros g H R. pose proof (gzd_skip_nP g H) as (N0 & N1).
  unfold gz_ranges in R |- *.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                 & R19 & R20 & R21 & R22 & R23).
  pose proof R23 as PB. unfold gz_posbound, GZ_OFF_MAX in PB. destruct PB as ((PB1 & PB2) & PB3).
  unfold gz_u32, gz_s64 in R1, R2, R18.
  assert (EP : SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)) = gz_pos g + Z.min (gz_have g) (gz_skip g))
    by (apply gzd_s64_smallP; lia).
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

Lemma gzd_skip_posP : forall g, GzReadM.gz_rhinv g -> gz_ranges g ->
  gz_pos (GzReadM.gz_skip_have_m g) = gz_pos g + Z.min (gz_have g) (gz_skip g).
Proof.
  intros g H R. pose proof (gzd_skip_nP g H) as (N0 & N1).
  unfold gz_ranges in R.
  destruct R as (R1 & R2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R18 & _ & _ & _ & _ & R23).
  unfold gz_posbound, GZ_OFF_MAX in R23. destruct R23 as ((PB1 & PB2) & PB3).
  unfold gz_u32, gz_s64 in R1, R2, R18.
  change (gz_pos (GzReadM.gz_skip_have_m g)) with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  apply gzd_s64_smallP. lia.
Qed.

 
 
 
Lemma gzd_rw_cells_app_atP : forall (m : mem) A cs1 cs2 B,
  rw_cells psegsS m A cs1 -> rw_cells psegsS m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegsS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 B H1 H2 E. subst B.
  apply (proj2 (Stdio_pure.rw_cells_app psegsS m A cs1 cs2)). split; assumption.
Qed.

Local Ltac gzd_szP := cbn [gz_cells cells_size csize c4 c8 firstn skipn app] in *; lia.

Lemma gzd_cells_takeP : forall (m m2 : mem) p gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    (nxv : Z),
  rw_cells psegsS m p (gz_cells gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m2 ->
  wmono psegsS m m2 ->
  rw_cells psegsS m2 p [C4 (Z_to_bv 64 (gz_have (GzReadM.gz_skip_have_m gl)))] ->
  rw_cells psegsS m2 (p + 8) [C8 (Z_to_bv 64 nxv)] ->
  rw_cells psegsS m2 (p + 16) [C8 (Z_to_bv 64 (gz_pos (GzReadM.gz_skip_have_m gl)))] ->
  rw_cells psegsS m2 (p + 112) [C8 (Z_to_bv 64 (gz_skip (GzReadM.gz_skip_have_m gl)))] ->
  (gz_next_live (GzReadM.gz_skip_have_m gl) = true ->
   Z_to_bv 64 nxv = Z_to_bv 64 (oa + gz_next (GzReadM.gz_skip_have_m gl))) ->
  rw_cells psegsS m2 p
    (gz_cells (GzReadM.gz_skip_have_m gl) pa ma ia oa nxv st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m m2 p gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 nxv Hc MU WM K0 K2 K3 KS HN.
  pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1].
  cbn [gz_cells cells_size csize c4 c8] in B1.
  set (cs := gz_cells gl pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
   
  assert (AG : forall i j,
            (forall a, p + Z.of_nat (cells_size (firstn i cs)) <= a
                       < p + Z.of_nat (cells_size (firstn i cs)) + Z.of_nat (cells_size (firstn j (skipn i cs))) ->
                       0 <= a < 2 ^ 64 /\ ~ (p <= a < p + 4) /\ ~ (p + 8 <= a < p + 24)
                       /\ ~ (p + 112 <= a < p + 120)) ->
            rw_cells psegsS m2 (p + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j HA.
    apply (rw_cells_agree psegsS m m2 _ _ (GzqRepCellsP.rw_cells_slice psegsS m p cs i j Hc) WM).
    intros a Ha. destruct (HA a Ha) as (R & N1 & N2 & N3). apply MU. cbn [outside].
    rewrite wa_unsigned by lia. repeat split; lia. }
  assert (S1 : rw_cells psegsS m2 (p + 4) [CB 4 pad1]).
  { refine (AG 1%nat 1%nat _). intros a Ha. unfold cs in Ha. gzd_szP. }
  assert (S4 : rw_cells psegsS m2 (p + 24) (firstn 18 (skipn 4 cs))).
  { refine (AG 4%nat 18%nat _). intros a Ha. unfold cs in Ha. gzd_szP. }
  assert (S23 : rw_cells psegsS m2 (p + 120) (skipn 23 cs)).
  { refine (AG 23%nat 40%nat _). intros a Ha. unfold cs in Ha. gzd_szP. }
  set (g' := GzReadM.gz_skip_have_m gl) in *.
  assert (K2' : rw_cells psegsS m2 (p + 8) [c8 (if gz_next_live g' then oa + gz_next g' else nxv)]).
  { destruct (gz_next_live g') eqn:NL; [unfold c8; rewrite <- (HN eq_refl) | ]; exact K2. }
  set (cs' := gz_cells g' pa ma ia oa nxv st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  change cs' with (firstn 1 cs' ++ (firstn 1 (skipn 1 cs') ++ (firstn 1 (skipn 2 cs') ++ (firstn 1 (skipn 3 cs')
                     ++ (firstn 18 (skipn 4 cs') ++ (firstn 1 (skipn 22 cs') ++ skipn 23 cs')))))).
  apply (gzd_rw_cells_app_atP m2 p _ _ (p + 4)); [exact K0 | | unfold cs'; gzd_szP].
  apply (gzd_rw_cells_app_atP m2 (p + 4) _ _ (p + 8)); [exact S1 | | unfold cs'; gzd_szP].
  apply (gzd_rw_cells_app_atP m2 (p + 8) _ _ (p + 16)); [exact K2' | | unfold cs'; gzd_szP].
  apply (gzd_rw_cells_app_atP m2 (p + 16) _ _ (p + 24)); [exact K3 | | unfold cs'; gzd_szP].
  apply (gzd_rw_cells_app_atP m2 (p + 24) _ _ (p + 112)); [exact S4 | | unfold cs'; gzd_szP].
  apply (gzd_rw_cells_app_atP m2 (p + 112) _ _ (p + 120)); [exact KS | exact S23 | unfold cs'; gzd_szP].
Qed.

Lemma gzd_bv_mod_addP : forall a n, Z_to_bv 64 (a mod 2 ^ 64 + n) = Z_to_bv 64 (a + n).
Proof.
  intros a n. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). apply Zplus_mod_idemp_l.
Qed.

 


 
Section GzdCasesP.
  Context {rc : runConstT}.
  #[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).
  Variable GZLOOK_DEPTH_S : Z.
  #[local] Abbreviation DSTK := (GzqStmtPS.GZDIRECT_STACK_S GZLOOK_DEPTH_S).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
                                   SCHED RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres
                                    LibBlkMap.lbl_rel SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok).
  #[local] Abbreviation postK := (GzqStmtPSK.gzdirect_postK RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel SCHED
                                    SchedRepS.sched_fpS RMallocTree.rauxv_ok LibBlkMap.bmap GzRepsC.gz_defrepC
                                    GzRepsC.gz_infrepC).
  #[local] Abbreviation rep := (gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC).

  Definition gzd_in_blksP (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition gzd_tsysP (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrPS.d_fabsent <= a < SYS_END AddrPS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition gzd_xsysP (tp : word) (a : Z) : Prop := gzd_tsysP tp a \/ SchedRepS.sched_fpS a.
  Hypothesis HB : forall st LB m k, RMalloc_iface.RHEAP st LB m -> In k LB ->
    0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, RMalloc_iface.RHEAP st LB m -> gzd_in_blksP LB a -> ~ gzd_xsysP (Z_to_bv 64 RMallocRep.RATP) a.
  Hypothesis HRT : forall st LB m m', RMalloc_iface.RHEAP st LB m -> wmono psegsS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ gzd_in_blksP LB (bv_unsigned x) -> ~ gzd_tsysP (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x) ->
       m' x = m x) -> RMalloc_iface.RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, RMallocTree.rauxv_ok m B -> RMalloc_iface.RHEAP st LB m -> wmono psegsS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ gzd_in_blksP LB (bv_unsigned x) /\ ~ gzd_tsysP (Z_to_bv 64 RMallocRep.RATP) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> RMallocTree.rauxv_ok m' B.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4 <= ATOP.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    PSpPres.rpres LB sp X m m'.
  Hypothesis HSB : forall a, SchedRepS.sched_fpS a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, SchedRepS.sched_fpS a -> ~ gzd_tsysP (Z_to_bv 64 RMallocRep.RATP) a.
  Hypothesis HSD : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.
  Hypothesis HSF : forall m m' (d : DS), SCHED m d -> wmono psegsS m m' ->
    (forall x : word, SchedRepS.sched_fpS (bv_unsigned x) -> m' x = m x) -> SCHED m' d.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS GzRepsC.gz_defrepC.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS GzRepsC.gz_infrepC.
   
  Hypothesis DEPTH0 : 0 <= GZLOOK_DEPTH_S.

   
  Lemma gzd_fp_belowP : forall st (LBs : list block) (m : mem) (L : N -> option block) p g,
    RMalloc_iface.RHEAP st LBs m -> blk_is L (gz_self g) p 248 ->
    (forall b, In b (gz_blks g) -> exists k, L b = Some k /\ In k LBs) ->
    0 <= p /\ p + 248 <= ATOP /\ (forall a, gzfp L p g a -> 0 <= a < ATOP).
  Proof using HB.
    intros st LBs m L p g HR (k0 & Hk0 & HA0 & HN0) HIN.
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & Hk1 & HI1).
    rewrite Hk0 in Hk1. injection Hk1 as <-.
    destruct (HB st LBs m k0 HR HI1) as (B0 & B1 & B2).
    split; [lia|]. split; [lia|].
    intros a [Ha | (b & k & Hb & _ & Hk & Ha)]; [lia|].
    destruct (HIN b Hb) as (k' & Hk' & HI'). rewrite Hk in Hk'. injection Hk' as <-.
    destruct (HB st LBs m k HR HI') as (C0 & C1 & C2). lia.
  Qed.

  Lemma gzd_in_heap_appP : forall (L : N -> option block) g (LB LBL : list block),
    gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
  Proof using Type.
    intros L g LB LBL (ND & HIN & HINJ). split; [exact ND|]. split; [|exact HINJ].
    intros b Hb. destruct (HIN b Hb) as (k & Hk & Hi). exists k. split; [exact Hk| apply in_or_app; right; exact Hi].
  Qed.

   
  Lemma gzd_rep_pushP : forall st (LBs : list block) (m m2 : mem) (L : N -> option block) p g (q h : Z),
    RMalloc_iface.RHEAP st LBs m -> rep m L p g ->
    (forall b, In b (gz_blks g) -> exists k, L b = Some k /\ In k LBs) ->
    ATOP <= q -> munch [(q, h)] m m2 -> wmono psegsS m m2 -> rep m2 L p g.
  Proof using HB FDH FIH.
    intros st LBs m m2 L p g q h HR Hrep HIN Hq MU WM.
    pose proof (@ATOP_hi rc) as AHI.
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs & _).
    destruct (gzd_fp_belowP st LBs m L p g HR Hs HIN) as (P0 & P1 & FB).
    apply (gzrep_agree psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m2 L L p g FDH FIH Hrep WM); [intros; reflexivity|].
    intros a Ha. pose proof (FB a Ha) as RA. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I].
  Qed.

   
   
   
  Lemma gzdirect_nolook_routeP : forall
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    rep m (LibBlkMap.bmap (DState.d_blocks d) LBL) p g ->
    gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
       /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ (gz_how g = COPY -> gz_avail_in g = 0)
       /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP) ->
    (gz_mode g = GZ_READ -> GzReadPW2.rd_f2s g d) ->
    cpre DSTK GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = false ->
    implM psegsS (GzqLeaf.gzdirect_z g d) st
      (postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzdirect) fc None m (seg_rom psegsS)).
  Proof using HB DEPTH0.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g lo B Ha0 Hp Hrep HIH HRD HDP Hpre GL.
    apply (gzd_nolook_implP g d st _ _ GL).
    apply implM_ret.
    pose proof Hpre as [(HR0 & HL0 & HND & HAUX & HSPB & (HSC & HSTK & HLOD & HMI & HSEP2 & HTP) & HERR & HSCH & HATL
                         & HBRK)
                        (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _).
    destruct (gzd_fp_belowP st (LB ++ LBL) m _ p g HR0 Hs (proj1 (proj2 (gzd_in_heap_appP _ g LB LBL HIH))))
      as (P0 & P1 & _).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (MS32 : - 2 ^ 31 <= gz_mode g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (DR32 : - 2 ^ 31 <= gz_direct g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (HO32 : - 2 ^ 31 <= gz_how g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (HVU : 0 <= gz_have g < 2 ^ 32) by (unfold gz_ranges, gz_u32 in Hrg; tauto).
    destruct (gzd_cellsP m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CV & CM & CD & CH).
     
    pose proof (gzd_c4_normP m p _ CV) as CV'.
    pose proof (gzd_swrap32_rangeP (gz_have g)) as HV32.
    assert (HOW : exists how, - 2 ^ 31 <= how < 2 ^ 31 /\ rw_cells psegsS m (p + 72) [C4 (Z_to_bv 64 how)]
                              /\ (gz_mode g = GZ_READ -> how = gz_how g)).
    { destruct (Z.eq_dec (gz_mode g) GZ_READ) as [MR|MNR].
      - exists (gz_how g).
        assert (RD : gz_rd g = true) by (unfold gz_rd; apply Z.eqb_eq; exact MR).
        unfold pick in CH. rewrite RD in CH.
        split; [exact HO32|]. split; [exact CH | intros _; reflexivity].
      - exists (bv_swrap 32 (pick (gz_rd g) (gz_how g) hw)).
        split; [exact (gzd_swrap32_rangeP _)|]. split; [exact (gzd_c4_normP m (p + 72) _ CH)|].
        intros E. contradiction. }
    destruct HOW as (how & RHOW & CHW & HOWR).
    assert (NL : gz_mode g <> GZ_READ \/ how <> 0 \/ bv_swrap 32 (gz_have g) <> 0).
    { destruct (Z.eq_dec (gz_mode g) GZ_READ) as [MR|MNR]; [| left; exact MNR].
      right. rewrite (HOWR MR).
      destruct (Z.eq_dec (gz_how g) 0) as [H0|HN0]; [| left; exact HN0].
      right. apply gzd_swrap32_nzP; [exact HVU|]. intros E.
      unfold GzqS.gzdirect_looks, LOOK in GL.
      rewrite (proj2 (Z.eqb_eq _ _) MR), H0, E in GL. cbn in GL. discriminate GL. }
    eapply (gzd_nolook_machineP _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
              t4 t5 t6 F fc m p (gz_mode g) how (bv_swrap 32 (gz_have g)) (gz_direct g)
              Ea0 Hp ltac:(lia) NL MS32 RHOW HV32 DR32 CV' CM CD CHW).
    intros a1' a2'.
    unfold GzqStmtPSK.gzdirect_postK.
    exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
    split; [reflexivity|].
    split.
    { exact (GzDpostSeqP.gz_call_post_frame psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
               SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
               GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rpres_stk
               GzCallConcP.gzc_rauxv_frame GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below
               DSTK GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m _ Hpre
               ltac:(unfold GzqStmtPS.GZDIRECT_STACK_S; lia) (munch_refl _ m) (wmono_refl psegsS m) HMI HSTK). }
    split; [exact Hrep|]. split; [exact HIH|].
    split.
    { intros MR. destruct (HRD MR) as (E1 & E2 & E3 & E4 & E5 & E6 & _).
      exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 E6))))). }
    split; [exact HDP|].
    split; [intros x e k _ _ Hk; exact (LibBlkMap.bmap_In _ _ _ _ Hk)|].
    split; [intros b0 _ _; reflexivity|].
    intros _. split; [intros a _; reflexivity | intros b k a _ _ _ _; reflexivity].
  Qed.

   
   
   
   
  Hypothesis H_LOOK :
    @GzReadPW2C.gz_look_stmtPW2 rc DPSImg.psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 RMalloc_iface.rclient_addr
      LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_look GZLOOK_DEPTH_S.

  

  Definition gzd_lookQP (d : DS) (LB LBL : list block) (sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo B p : Z)
      (g : gzst) (m2 : mem) : ((Z * gzst) * DS) -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list block),
        ms' = MS (mkR (Z_to_bv 64 (AddrPS.f_gzdirect + 56)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0' t1' t2'
                      (Z_to_bv 64 p) s1 (GzReadP.wz (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3' t4' t5' t6')
                 F' (ret_pc (Z_to_bv 64 (AddrPS.f_gzdirect + 56))) fc' None m' (seg_rom psegsS)
        /\ cpost (Z_to_bv 64 (bv_unsigned sp + -16)) tp LB LBL
             (fun a => gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m2 st' d' m' LBL' fc' B
        /\ GzCallP.gz_lkeep LibBlkMap.bmap d d' LBL LBL'
        /\ gz_in_heap (LibBlkMap.bmap (DState.d_blocks d') LBL') (snd res) (LB ++ LBL')
        /\ GzReadPW2.rd_f2s (snd res) d'
        /\ (GzReadPW2.rd_hpostW2 psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC snd p res m'
              (LibBlkMap.bmap (DState.d_blocks d') LBL')
            /\ GzReadPW2.blk_mkeep g (snd res) (LibBlkMap.bmap (DState.d_blocks d) LBL)
                 (LibBlkMap.bmap (DState.d_blocks d') LBL')
            /\ GzReadRun.gz_msgok (snd res) /\ GzReadRun.gz_rdWB (snd res)).

  Lemma gzdirect_look_headP : forall
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    rep m (LibBlkMap.bmap (DState.d_blocks d) LBL) p g ->
    gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
       /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ (gz_how g = COPY -> gz_avail_in g = 0)
       /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP) ->
    (gz_mode g = GZ_READ -> GzReadPW2.rd_f2s g d) ->
    cpre DSTK GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true ->
    implM psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g) d) st
      (fun r st' ms' => exists m2 : mem,
         munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m2 /\ wmono psegsS m m2
         /\ rw_cells psegsS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]
         /\ gzd_lookQP d LB LBL sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B p g m2 r st' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzdirect) fc None m (seg_rom psegsS)).
  Proof using HB FDH FIH DEPTH0 H_LOOK.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g lo B Ha0 Hp Hrep HIH HRD HDP Hpre GL.
    destruct (gzd_looks_factsP g GL) as (MR & HO0 & HV0).
    destruct (HRD MR) as (E1 & E2 & E3 & E4 & E5 & _ & E7 & E8).
    pose proof Hpre as [(HR0 & HL0 & HND & HAUX & HSPB & (HSC & HSTK & HLOD & HMI & HSEP2 & HTP) & HERR & HSCH & HATL
                         & HBRK)
                        (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    unfold GzqStmtPS.GZDIRECT_STACK_S in HLOD.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _).
    pose proof (gzd_in_heap_appP _ g LB LBL HIH) as HIH2.
    destruct (gzd_fp_belowP st (LB ++ LBL) m _ p g HR0 Hs (proj1 (proj2 HIH2))) as (P0 & P1 & _).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    destruct (gzd_cellsP m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CV & CM & _ & CH).
    rewrite HV0 in CV. rewrite MR in CM.
    assert (RD : gz_rd g = true) by (unfold gz_rd; apply Z.eqb_eq; exact MR).
    unfold pick in CH. rewrite RD, HO0 in CH.
    refine (implM_evt psegsS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (gzd_entry_to_lookP _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
              t5 t6 F fc m lo p Ea0 Hp ltac:(lia) CV CM CH HMI HSTK ltac:(lia) ltac:(lia) ltac:(lia) HSP16).
    intros a1' a2' m2 MU WM MI2 ST2 FR. cbv beta.
     
    assert (Hpre2 : cpre GZLOOK_DEPTH_S GzReadP.GZLOOK_TICKS_S m2 st d LB LBL (Z_to_bv 64 (AddrPS.f_gzdirect + 56))
                      (Z_to_bv 64 (bv_unsigned sp + -16)) tp fc lo B).
    { replace (bv_unsigned sp + -16) with (bv_unsigned sp - 16) by lia.
      exact (GzDpostSeqP.gz_call_pre_push psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel SCHED
               SchedRepS.sched_fpS RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
               GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rauxv_frame GzCallConcP.gzc_sched_frame
               GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame GzRpresLawsP.gz_tls_belowP
               DSTK GzReadP.GZLOOK_TICKS_S GZLOOK_DEPTH_S GzReadP.GZLOOK_TICKS_S m m2 st d LB LBL ra
               (Z_to_bv 64 (AddrPS.f_gzdirect + 56)) sp tp fc (bv_unsigned sp - 16) lo B Hpre DEPTH0
               ltac:(unfold GzqStmtPS.GZDIRECT_STACK_S; lia) ltac:(lia) ltac:(lia)
               ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 16)) with 16 by lia; reflexivity)
               ltac:(lia) ltac:(vm_compute; reflexivity) MU WM MI2 ST2). }
    assert (Hrep2 : rep m2 (LibBlkMap.bmap (DState.d_blocks d) LBL) p g).
    { apply (gzd_rep_pushP st (LB ++ LBL) m m2 _ p g (bv_unsigned sp - 16) (bv_unsigned sp) HR0 Hrep
               (proj1 (proj2 HIH2))); [lia | exact MU | exact WM]. }
    pose proof (H_LOOK p g a1' a2') as HL.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HL.
    eapply implM_mono.
    - apply (HL d st LB LBL m2 (Z_to_bv 64 (AddrPS.f_gzdirect + 56)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2
               (Z_to_bv 64 p) s1 (Z_to_bv 64 p) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
               lo B).
      + split; [apply unsigned_lit; lia | split; reflexivity].
      + exact Hpre2.
      + exact Hrep2.
      + exact HIH2.
      + exact (conj (conj E1 HV0) (conj E2 (conj E3 (conj E4 (conj E5 (conj HO0 (conj E7 E8))))))).
      + exact (HDP MR).
      + exact I.
      + intros a [].
      + intros a [].
    - intros [res d'] st' ms' HQ. exists m2.
      split; [exact MU|]. split; [exact WM|]. split; [exact FR | exact HQ].
  Qed.

   
   
   
  Lemma gzdirect_look_tailP : forall
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B : Z)
      (m2 : mem) (r1 : Z * gzst) (d1 : DS) (st1 : PState) (ms1 : machine_state),
    0 < p ->
    rep m (LibBlkMap.bmap (DState.d_blocks d) LBL) p g ->
    gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    cpre DSTK GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true ->
    munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m2 -> wmono psegsS m m2 ->
    rw_cells psegsS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
    gzd_lookQP d LB LBL sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B p g m2 (r1, d1) st1 ms1 ->
    evt psegsS (postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m
                  ((GzqS.gzdirect_m (GzReadM.gz_skip_have_m (snd r1)), GzReadM.gz_skip_have_m (snd r1)), d1) st1) ms1.
  Proof using HB HSB FDH FIH DEPTH0.
    clear HAX HRT HAT HTLS HRX HSA HSD HSF H_LOOK.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m2 r1 d1 st1 ms1
      Hp Hrep HIH Hpre GL MU WM FR HQ.
    destruct r1 as [rv gl]. unfold gzd_lookQP in HQ.
    destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                    & Ems & CP & LK' & HIH' & DP' & ((HP & WQ' & UI' & CO') & MK' & MO' & RW')).
    cbn [fst snd] in *. subst ms1.
    unfold GzReadP.rd_hpost, GzReadP.rep in HP. cbn [fst snd] in HP. destruct HP as (Hrep' & HRH').
    pose proof Hrep' as Hrep'0.
    destruct Hrep'0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs' & Hc' & LP1 & LP2 & LZ1 & LZ2 & Hrg' & Hrest' & Hbufs' & Hmode' & Hap').
    pose proof Hpre as [(HR0 & HL0 & HND & HAUX & HSPB & (HSC & HSTK & HLOD & HMI & HSEP2 & HTP)
                         & (HEC & HSEP1 & HSEP3) & HSCH & HATL & HBRK)
                        (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)].
    unfold GzqStmtPS.GZDIRECT_STACK_S in HLOD, HSEP2, HSEP1.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16)
      by (rewrite unsigned_lit by lia; lia).
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10) & XP & ND & IDS).
    rewrite USP in Q2, Q6.
     
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa0 & ma0 & ia0 & oa0 & nx00 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                       & q4 & Hs0 & _).
    destruct (gzd_fp_belowP st (LB ++ LBL) m _ p g HR0 Hs0 (proj1 (proj2 (gzd_in_heap_appP _ g LB LBL HIH))))
      as (_ & _ & FB0).
    destruct (gzd_fp_belowP st1 (LB ++ LBL') m' _ p gl Q4 Hs' (proj1 (proj2 HIH'))) as (P0 & P1 & FB').
     
    assert (FR' : rw_cells psegsS m' (bv_unsigned sp + -16) [C8 s0; C8 ra]).
    { apply (PSpPres.rpres_rw_cells (LB ++ LBL) _ _ m2 m' _ _ Q6 FR); [left; lia|].
      intros a Ha. cbn [cells_size csize] in Ha. intros [[XA | XN] | XS].
      - pose proof (FB0 a XA). lia.
      - exact XN.
      - unfold GzCallP.gz_xsys in XS. rewrite HTPR in XS, HSEP1.
        destruct XS as [XS | [XS | XS]]; [lia | lia | pose proof (HSB a XS); lia]. }
     
    destruct (gzd_cells_tailP m' p gl pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc')
      as (KV & KN & KP & KD & KS).
    assert (KN' : rw_cells psegsS m' (p + 8)
                    [C8 (Z_to_bv 64 ((if gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64))])
      by (rewrite (Z_to_bv_mod64 (if gz_next_live gl then oa + gz_next gl else nx)); exact KN).
    pose proof (Z.mod_pos_bound (if gz_next_live gl then oa + gz_next gl else nx) (2 ^ 64) ltac:(lia)) as NXR.
    pose proof Hrg' as Hrg'0.
    unfold gz_ranges, gz_u32, gz_s32, gz_s64 in Hrg'0.
    destruct Hrg'0 as (RG1 & RG2 & _ & _ & _ & _ & RG7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG18 & _).
    pose proof HRH' as HRH0. unfold GzReadM.gz_rhinv in HRH0.
    destruct HRH0 as (MRl & _ & _ & _ & _ & _ & _ & HS0 & _).
    assert (RDl : gz_rd gl = true) by (unfold gz_rd; apply Z.eqb_eq; exact MRl).
    assert (SKR : 0 <= gz_skip gl < 2 ^ 63) by (clear - HS0 RG18; lia).
    assert (P248 : p + 248 <= 2 ^ 64) by (clear - P1 AHI; lia).
    assert (LO0 : 0 <= lo) by (clear - HATL ALO; lia).
    assert (LO16 : lo + 16 <= bv_unsigned sp) by (clear - HLOD DEPTH0; lia).
    assert (SPH : bv_unsigned sp <= 2 ^ 47) by (clear - HSPB HB47; lia).
    assert (SEP : p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p) by (left; clear - P1 HATL HLOD DEPTH0; lia).
    rewrite (ret_pc_even (AddrPS.f_gzdirect + 56)) by (first [lia | vm_compute; reflexivity]).
    eapply (gzd_from_lookP _ sp gp tp t0' t1' t2' s1 _ b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5'
              t6' ra s0 F' fc' m' lo p (gz_have gl) ((if gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64)
              (gz_pos gl) (gz_skip gl) (gz_direct gl)
              Hp P248 RG1 NXR RG2 SKR RG7 KV KN' KP KD KS Q1 Q2 FR' LO0 LO16 SPH HSP16 SEP).
    intros c1 c2 c3 c4 c5 m3 MU3 WM3 MI3 ST3 CV3 CN3 CP3 CS3.
     
    destruct Hs' as (k & Hk & Hka & Hks).
    destruct (proj1 (proj2 HIH') (gz_self gl) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k' & Hk' & Hin').
    rewrite Hk in Hk'. injection Hk' as <-.
    assert (INB : forall y, p <= y < p + 248 ->
                  gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g y /\ GzCallP.gz_in_blks (LB ++ LBL') y).
    { intros y Hy. split; [left; exact Hy|]. exists k. split; [exact Hin' | clear - Hka Hks Hy; lia]. }
    unfold GzqStmtPSK.gzdirect_postK.
    exists t0', t1', t2', c1, c2, c3, c4, c5, b6, b7, t3', t4', t5', t6', F', fc', m3, LBL'.
    split; [reflexivity|].
    split.
    {  
      apply (GzDpostSeqP.gz_call_post_seq_wf psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
               SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
               GzCallConcP.gzc_rheap_hstore GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rpres_x
               GzCallConcP.gzc_rauxv_hstore GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below
               GzCallConcP.gzc_heap_apart_xsys GzCallConcP.gzc_rpres_trans GzCallConcP.gzc_rpres_weaken
               GzRpresLawsP.gz_rpres_shiftP
               DSTK GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp (Z_to_bv 64 (bv_unsigned sp + -16)) tp fc fc' lo B
               m2 m' m3 (fun a => gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a)
               (gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) st1 d1 LBL' Hpre).
      - rewrite USP. unfold GzqStmtPS.GZDIRECT_STACK_S. clear - DEPTH0; lia.
      - intros x Hx _. rewrite USP in Hx. apply MU. cbn [outside]. split; [clear - Hx; lia | exact I].
      - exact WM.
      - exact CP.
      - intros x Hx Hn. apply MU3. cbn [outside].
        repeat split; intros HI; apply Hn; apply INB; clear - HI; lia.
      - exact WM3.
      - exact MI3.
      - rewrite USP. destruct (stk_split psegsS m3 lo (bv_unsigned sp - 16) (bv_unsigned sp) ST3
                                 ltac:(clear - HLOD DEPTH0; lia)) as [_ S2].
        exact S2.
      - intros a [XA | XN]; [left; exact XA | exfalso; exact XN]. }
    split.
    {  
      apply (GzStateRebuildP.gzrep_rebuild psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' m3
               (LibBlkMap.bmap (DState.d_blocks d1) LBL') p gl (GzReadM.gz_skip_have_m gl) pa ma ia oa
               ((if gz_next_live gl then oa + gz_next gl else nx) mod 2 ^ 64 + Z.min (gz_have gl) (gz_skip gl))
               st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep' (gzd_skip_same_blocksP gl)
               (gzd_skip_restP _ _ m' _ p gl pa ma ia oa Hrest' HRH') (gzd_skip_rangesP gl HRH' Hrg')
               Hbufs' Hmode' LP1 LP2 LZ1 LZ2 WM3).
      -  
        intros a Ha NW.
        assert (RA : 0 <= a < ATOP).
        { destruct Ha as [Ha | (b & kb & Hb & Hkb & Hr)]; [clear - Ha P0 P1; lia|].
          assert (Hbb : In b (gz_blks gl)) by (change (gz_blks gl) with (gz_self gl :: gz_owned gl); right; exact Hb).
          destruct (proj1 (proj2 HIH') b Hbb) as (k2 & Hk2 & Hin2). rewrite Hkb in Hk2. injection Hk2 as <-.
          destruct (HB _ _ _ kb Q4 Hin2) as (K0 & K1 & K2). clear - K0 K1 K2 Hr; lia. }
        unfold gz_state_w in NW.
        apply MU3. rewrite wa_unsigned by (clear - RA AHI; lia). cbn [outside]. repeat split; clear - NW; lia.
      -  
        rewrite <- (gzd_skip_posP gl HRH' Hrg') in CP3.
        apply (gzd_cells_takeP m' m3 p gl pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Hc' MU3 WM3
                 CV3 CN3 CP3 CS3).
        intros NLV. unfold gz_next_live in NLV.
        change (gz_rd (GzReadM.gz_skip_have_m gl)) with (gz_rd gl) in NLV. rewrite RDl in NLV.
        apply Z.ltb_lt in NLV.
        change (gz_have (GzReadM.gz_skip_have_m gl)) with (gz_have gl - Z.min (gz_have gl) (gz_skip gl)) in NLV.
        assert (NLl : gz_next_live gl = true)
          by (unfold gz_next_live; rewrite RDl; apply Z.ltb_lt; clear - NLV HS0 RG1; lia).
        rewrite NLl. rewrite gzd_bv_mod_addP.
        change (gz_next (GzReadM.gz_skip_have_m gl)) with (gz_next gl + Z.min (gz_have gl) (gz_skip gl)).
        f_equal. lia. }
    split.
    {  
      destruct HIH' as (I1 & I2 & I3). split; [exact I1|]. split; [| exact I3].
      intros b Hb. destruct (I2 b Hb) as (kb & Hkb & _). exists kb.
      split; [exact Hkb | exact (LibBlkMap.bmap_In _ _ _ _ Hkb)]. }
    split; [intros _; exact (conj (gzd_skip_rhinvP gl HRH') (conj WQ' (conj UI' (conj MO' (conj RW' CO')))))|].
    split; [intros _; exact DP'|].
    split; [exact LK'|].
    split; [intros b0 Hb0 Hb0'; exact (MK' b0 Hb0 Hb0')|].
    intros GF. rewrite GL in GF. discriminate GF.
  Qed.

   
   
   
  Lemma gzdirect_look_routeP : forall
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    rep m (LibBlkMap.bmap (DState.d_blocks d) LBL) p g ->
    gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
       /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ (gz_how g = COPY -> gz_avail_in g = 0)
       /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP) ->
    (gz_mode g = GZ_READ -> GzReadPW2.rd_f2s g d) ->
    cpre DSTK GzReadP.GZLOOK_TICKS_S m st d LB LBL ra sp tp fc lo B ->
    GzqS.gzdirect_looks g = true ->
    implM psegsS (GzqLeaf.gzdirect_z g d) st
      (postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzdirect) fc None m (seg_rom psegsS)).
  Proof using HB HSB FDH FIH DEPTH0 H_LOOK.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g lo B Ha0 Hp Hrep HIH HRD HDP Hpre GL.
    unfold GzqLeaf.gzdirect_z.
     
    eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsS _ _ ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g)
              (fun hk => ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g)
                           (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg))))
              (fun q => Prog.MRet ((GzqS.gzdirect_m (fst q), fst q), snd q))
              (fun g1 => (GzqS.gzdirect_m g1, g1)) d st
              (fun r st' ms' => postK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m
                                  ((GzqS.gzdirect_m (fst r), fst r), snd r) st' ms')).
    - cbv beta. unfold GzqM.gzdirect_hm. rewrite GL. reflexivity.
    - intros a gs. reflexivity.
    - eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsS _ _ ZHooksD.G0 _
                (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g)
                (fun q => Prog.MRet (GzReadM.gz_skip_have_m (snd (fst q)), snd q))
                (fun rg => GzReadM.gz_skip_have_m (snd rg)) d st).
      + reflexivity.
      + intros a gs. reflexivity.
      + exact (gzdirect_look_headP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                 t4 t5 t6 F fc m st d LB LBL p g lo B Ha0 Hp Hrep HIH HRD HDP Hpre GL).
      + intros r1 g1 _ d1 st1 ms1 (m2 & MU & WM & FR & HQ).
        exact (gzdirect_look_tailP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m2 r1 d1
                 st1 ms1 Hp Hrep HIH Hpre GL MU WM FR HQ).
    - intros g2 gs2 _ d2 st2 ms2 HQ. apply evt_done. exact HQ.
  Qed.

  Theorem gzdirect_stmtPSK_proof :
    @GzqStmtPSK.gzdirect_stmtPSK rc RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel SCHED SchedRepS.sched_fpS
      RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC
      GZLOOK_DEPTH_S.
  Proof using HB HSB FDH FIH DEPTH0 H_LOOK.
    unfold GzqStmtPSK.gzdirect_stmtPSK.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g lo B Ha0 Hp Hrep HIH HRD HDP Hpre.
    destruct (GzqS.gzdirect_looks g) eqn:GL.
    - exact (gzdirect_look_routeP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m st d LB LBL p g lo B Ha0 Hp Hrep HIH HRD HDP Hpre GL).
    - exact (gzdirect_nolook_routeP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
               t4 t5 t6 F fc m st d LB LBL p g lo B Ha0 Hp Hrep HIH HRD HDP Hpre GL).
  Qed.
End GzdCasesP.
