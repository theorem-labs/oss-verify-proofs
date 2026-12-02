(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_Dist0p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistSym2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistExt1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistFar1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistSa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition hd3 (P : Prop) : Prop := P.
Lemma land_le_l_d : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= a.
Proof.
  intros a b Ha Hb.
  pose proof (Z.add_lor_land (Z.ldiff a b) (Z.land a b)) as Hal.
  rewrite Z.lor_ldiff_and in Hal.
  assert (Hand : Z.land (Z.ldiff a b) (Z.land a b) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  rewrite Hand in Hal.
  assert (0 <= Z.ldiff a b) by (apply Z.ldiff_nonneg; lia). lia.
Qed.
Lemma land_le_r_d : forall a b, 0 <= a -> 0 <= b -> Z.land a b <= b.
Proof. intros. rewrite Z.land_comm. apply land_le_l_d; assumption. Qed.
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R q |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R' ?r] => rewrite (H r) by reflexivity
  end.
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Local Ltac cellsthru :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw _) _) _ _ _ _ _ =>
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells_write_other; [cellsthru | ..]; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells _ _ _ _ _ _ _ => assumption
  end.
Local Ltac mfc :=
  split; [intros ? ?; repeat apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.wbytes_grows; assumption|];
  intros ? ? ? ? ? ? ? ? ?; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
Local Ltac hoc :=
  intros ? ? ?; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.wbytes_inside; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes;
  first [reflexivity | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Bad.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation CP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_WN v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v).
  Lemma ibmem_dbadA : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (m a : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_Dist0p.dt_badw m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) I0
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 a)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD)).
  Proof using C.
    intros b I0 M m a HM.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_ZW v C) as DZW.
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    apply (ibmem_sstore v b _ I0 M _ C HM).
    - intros x Hx; apply wbytes_grows, wbytes_grows, Hx.
    - hoc.
    - unfold ib_sfields. cbn [dt_badw wset_s wset_c w_s iset_mode is_mode is_last is_wsize is_whave is_window].
      split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cellsthru|].
      split; [intros Hd; unfold BAD, LEN in Hd; lia|].
      apply (ibarrs_same v (w_s (b_w b))); [reflexivity .. |]. arrs_w Sarrs.
    - exists a. cthru.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.
  Lemma ds_badA : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (op : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIX v R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.land op 64) -> Z.land op 64 <> 0 -> 0 <= op < 256 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) ->
    exists R' M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistSym2a.ds_E) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_arm_post v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOk unit tt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_Dist0p.dt_badw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_invalid_distance_code (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))) M R' M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp.
  Proof using C FP.
    intros b I0 R M op HM HF HV G17 G28 G12 H64 Hop CL.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : hd3 (S + 7176 <= FA \/ FA + 504 <= S)).
    { unfold hd3. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : hd3 (ZP + 112 <= FA \/ FA + 504 <= ZP)).
    { unfold hd3. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    assert (L64 : 0 <= Z.land op 64 <= 64) by (split; [apply Z.land_nonneg; lia | apply land_le_r_d; lia]).
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    destruct (dx_inv RNG M R op G12 H64 ltac:(lia)) as (R0 & MS0 & FR0).
    unfold hd3 in DSF, DZF.
    destruct (dx_bad RNG M R0 FA S ZP
                ltac:(rewrite FR0; exact F9) ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3
                DSF DZS DZF Am_S Am_Z AmF ltac:(fsl Hfr) ShZ ltac:(fsl Hfr) ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr)
                ltac:(fsl Hfr)
                ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_ZP v RNG FP) (fp_shZP v RNG FP C))
      as (R1 & MS1 & FR1).
    exists R1, (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrAUS.d_infback____str__10)) (zw (S + 8))
                       (Z_to_le_bytes 4 BAD)).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|].
    pose proof (bx_d_ZW v C) as DZW. pose proof (bx_d_SW v C) as DSW.
    split; [mfc|].
    split; [reflexivity|].
    split; [exists I0; apply ibmem_dbadA; exact HM|].
    cbn [b_w bset_w].
    split.
    { split; [unfold IBFIX; keepr; rewrite !FR0; exact HF|].
      split; [keepr; rewrite !FR0; exact G17 | keepr; rewrite !FR0; exact G28]. }
    split.
    { unfold IBVARS. cbv zeta. cbn [dt_badw wset_s wset_c w_r]. keepr. rewrite !FR0. exact HV. }
    cbn [dt_badw wset_s wset_c w_r].
    apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
      rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.
  Lemma df_armA : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIX v R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 112) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 112) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_offset (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    3 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= 258 -> 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_offset (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistSa.dist_factsA v b ->
    match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_Dist0p.dist_check (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) with
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ARun true w' => w' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b
        /\ exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistExt1a.dist_F) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistFar1a.dist_M) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistSa.dkc_pre v b I0 R' M
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ARun false w' => exists R' M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistExt1a.dist_F) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_arm_post v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOk unit tt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bset_w b w')) M R' M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp
    | _ => False
    end.
  Proof using C FP.
    intros b I0 R M HM HF HV G17 G28 G18 G20 Hm C92 C96 CL C272 Hlen Hoff DF.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : hd3 (S + 7176 <= FA \/ FA + 504 <= S)).
    { unfold hd3. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : hd3 (ZP + 112 <= FA \/ FA + 504 <= ZP)).
    { unfold hd3. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof (bx_d_ZS v C) as DZS.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    pose proof (ibmem_sf v _ I0 M HM) as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct DF as [Din Dhold Dbits Dwl Dwb Dput Dleft Dpl Dws Dwh Din0 Dinl Dout Dcalls].
    assert (Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M S 7176); [lia | lia | lia | exact ZS | lia]).
    assert (ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M ZP 112); [lia | lia | lia | exact ZZ | lia]).
    unfold hd3 in DSF, DZF.
    destruct (Z_le_gt_dec (is_offset (w_s (b_w b)))
                          (df_lim (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b))) (ir_left (w_r (b_w b)))))
      as [Ok|Far].
    -
      assert (Ok' : is_offset (w_s (b_w b))
                    <= is_wsize (w_s (b_w b))
                       - (if is_whave (w_s (b_w b)) <? is_wsize (w_s (b_w b)) then ir_left (w_r (b_w b)) else 0))
        by exact Ok.
      rewrite (check_ok (b_w b) Ok').
      split; [reflexivity|].
      destruct (df_check RNG M R FA S (is_offset (w_s (b_w b))) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b)))
                  (ir_left (w_r (b_w b))) F9 G18 G20 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) DSF Am_S AmF ZS ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) CL
                  C96 Sws Swh (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
        as (R1 & MS1 & FR1).
      rewrite (proj2 (Z.leb_le _ _) Ok) in MS1.
      exists R1. split; [exact MS1|].
      constructor.
      + exact HM.
      + unfold IBFIX. keepr. exact HF.
      + keepr. exact G17.
      + keepr. exact G28.
      + unfold IBVARS3S. keepr. exact HV.
      + exact CL.
      + exact Hm.
      + exact C92.
      + exact C96.
      + keepr. exact G18.
      + keepr. exact G20.
      + exact C272.
      + exact Hlen.
      + lia.
      + exact Ok'.
      + constructor; assumption.
    -
      apply Z.gt_lt in Far.
      rewrite (check_bad (b_w b) ltac:(unfold df_lim in Far; lia)).
      destruct (df_check RNG M R FA S (is_offset (w_s (b_w b))) (is_wsize (w_s (b_w b))) (is_whave (w_s (b_w b)))
                  (ir_left (w_r (b_w b))) F9 G18 G20 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) DSF Am_S AmF ZS ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) CL
                  C96 Sws Swh (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
        as (R0 & MS0 & FR0).
      rewrite (proj2 (Z.leb_gt _ _) Far) in MS0.
      destruct (df_bad RNG M R0 FA S ZP
                  ltac:(rewrite FR0 by reflexivity; exact F9)
                  ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3
                  DSF DZS DZF Am_S Am_Z AmF ltac:(fsl Hfr) ShZ ltac:(fsl Hfr) ltac:(fsl Hfr) Sh8 ltac:(fsl Hfr)
                  ltac:(fsl Hfr)
                  ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                  ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) (fp_ZP v RNG FP) (fp_shZP v RNG FP C))
        as (R1 & MS1 & FR1).
      exists R1, (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrAUS.d_infback____str__11)) (zw (S + 8))
                         (Z_to_le_bytes 4 BAD)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS1)|].
      pose proof (bx_d_ZW v C) as DZW. pose proof (bx_d_SW v C) as DSW.
      split; [mfc|].
      split; [reflexivity|].
      split; [exists I0; apply ibmem_dbadA; exact HM|].
      cbn [b_w bset_w].
      split.
      { split; [unfold IBFIX; keepr; exact HF|]. split; [keepr; exact G17 | keepr; exact G28]. }
      split.
      { unfold IBVARS. cbv zeta. cbn [dt_badw wset_s wset_c w_r]. keepr. exact HV. }
      cbn [dt_badw wset_s wset_c w_r].
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Qed.
End Bad.
End FXG.
