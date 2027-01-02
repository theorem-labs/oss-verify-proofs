(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistCopy1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistCopy2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistCopy3a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_DistCopy5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition dk_w1 (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (cp : Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) - cp)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) - cp)).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Tail.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_WN v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)).
  Lemma dk_tail : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (from cp dp dn : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bput (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bset_w b (dk_w1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) cp)) p0) I0 M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) R ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (dp - dn) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) - cp) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) - cp) ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 -> from = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) + (dp - dn) ->
    1 <= cp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> 0 <= from ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) + cp <= WN -> from + cp <= WN -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) - cp < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) = WN ->
    (forall i, 0 <= i < WN -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) i < 256) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistCopy1a.dk_L) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M M' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(W + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)), cp); (FA + 328, 8)] M M'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistCopy5a.mct_w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) from cp)) I0 M' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIXL v R' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistCopy5a.mct_w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) from cp) R'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 112)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) - cp)
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 15; 16; 18; 19]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) - cp <> 0 -> pc' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_DistCopy1a.dk_M)
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) - cp = 0 -> pc' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp).
  Proof using C FP.
    intros b p0 I0 R M from cp dp dn HM HF HV G10 G22 G12 G13 G28 CL C272 C92 Hdp Hdn Ef Hc HL Hp Hf Hpc Hfc Hl
      Hwl Hwb.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSW : S + 7176 <= W \/ W + WN <= S) by exact (bx_d_SW v C).
    assert (DFW : forall x, W <= x < W + WN -> ~ (FA <= x < bc_sp v)).
    { intros x Hx. exact (proj1 (proj2 (bx_d_sW v C x Hx))). }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    set (b1 := bput (bset_w b (dk_w1 (b_w b) cp)) p0) in HM.
    destruct (dk_bytes v C RNG FP (Z.to_nat cp) b1 I0 R M from (ir_put (w_r (b_w b))) dp dn HM ltac:(lia)
                G10 G22 G12 ltac:(rewrite Z2Nat.id by lia; exact G13) F23 G28 Hdp Hdn ltac:(rewrite Z2Nat.id; lia)
                Ef Hp Hf ltac:(rewrite Z2Nat.id by lia; exact Hpc) ltac:(rewrite Z2Nat.id by lia; exact Hfc) Hwl Hwb)
      as (R1 & M1 & MS1 & AO1 & MG1 & HM1 & R1_10 & R1_22 & R1_15 & R1_13 & FR1).
    rewrite Z2Nat.id in AO1, R1_10, R1_22, R1_15 by lia.
    assert (Dj : forall a n, (FA <= a /\ a + n <= bc_sp v) \/ (S <= a /\ a + n <= S + 7176) ->
                 disj_franges [(W + ir_put (w_r (b_w b)), cp)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct H as [H|H]; [exact (DFW x ltac:(lia) ltac:(lia)) | lia]. }
    assert (CL' : cell s6a_segs M1 (FA + 376) 8 (ir_left (w_r (b_w b)) - cp))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; left; cbn; lia | lia | cbn; lia | exact CL]).
    assert (C272' : cell s6a_segs M1 (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; left; cbn; lia | lia | cbn; lia | exact C272]).
    assert (C92' : cell s6a_segs M1 (S + 108) 4 (is_length (w_s (b_w b)) - cp))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; right; cbn; lia | lia | cbn; lia | exact C92]).
    pose proof (bm_fr _ _ _ _ HM1) as Hfr1.
    pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & ZS1 & _).
    assert (HFAb : 0 < FA < 2 ^ 59) by lia.
    assert (HSb : 0 < S < 2 ^ 47) by lia.
    assert (HPb : 0 <= W + (ir_put (w_r (b_w b)) + cp) < 2 ^ 48) by (clear - W47 Hpc Hp Hc CW1; lia).
    destruct (dk_end RNG M1 R1 FA S (W + (ir_put (w_r (b_w b)) + cp)) (is_length (w_s (b_w b)) - cp)
                ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite R1_15; f_equal; lia)
                HFAb HSb CS3 HPb Hl DSF Am_S AmF ZS1 C272'
                ltac:(apply (ib_fslot v M1); [exact Hfr1 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                ltac:(apply (ib_fslot v M1); [exact Hfr1 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                C92'
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM1); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R2 & MS2 & R2_18 & R2_10 & FR2).
    set (M2 := wbytes M1 (zw (FA + 328)) (Z_to_le_bytes 8 (W + (ir_put (w_r (b_w b)) + cp)))) in *.
    pose proof (ibmem_put v _ I0 M1 (ir_put (w_r (b_w b)) + cp) C HM1 ltac:(lia)) as HM2.
    assert (HF2 : IBFIXL v R2)
      by (unfold IBFIXL; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HF).
    assert (HV2 : IBVARS3S (mct_w (b_w b) from cp) R2).
    { unfold IBVARS3S, mct_w. cbn [w_r irset_left irset_put ir_hold ir_bits ir_have].
      rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity. exact HV. }
    assert (FRt : forall q, reg_in q [10; 11; 13; 14; 15; 16; 18; 19]%bv = false -> getr R2 q = getr R q).
    { intros q Hq. rewrite (FR2 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply FR1. eapply reg_in_sub; [| exact Hq]. reflexivity. }
    assert (AO2 : agree_out [(FA + 328, 8)] M1 M2).
    { subst M2. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
    assert (MF2 : ib_mframe v M M2).
    { split; [intros x Hx; subst M2; apply wbytes_grows, MG1, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. rewrite (AO2 x ltac:(cbn [in_franges]; lia)). apply AO1.
      cbn [in_franges]. lia. }
    assert (AOt : agree_out [(W + ir_put (w_r (b_w b)), cp); (FA + 328, 8)] M M2).
    { intros x Hx. cbn [in_franges] in Hx. rewrite (AO2 x ltac:(cbn [in_franges]; lia)). apply AO1.
      cbn [in_franges]. lia. }
    assert (CL2 : cell s6a_segs M2 (FA + 376) 8 (ir_left (w_r (b_w b)) - cp))
      by (subst M2; apply cell_write_other; [exact CL' | ..]; rewrite ?length_Z_to_le_bytes; lia).
    destruct (Z.eq_dec (is_length (w_s (b_w b)) - cp) 0) as [Z0|NZ].
    -
      rewrite (proj2 (Z.eqb_eq _ 0) Z0) in MS2.
      exists R2, M2, pcb_disp.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact MF2|]. split; [exact AOt|]. split; [exact HM2|].
      split; [exact HF2|]. split; [exact HV2|]. split; [exact R2_18|]. split; [exact CL2|]. split; [exact FRt|].
      split; [intros NZ; contradiction | intros _; reflexivity].
    -
      rewrite (proj2 (Z.eqb_neq _ 0) NZ) in MS2.
      exists R2, M2, dk_M.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact MF2|]. split; [exact AOt|]. split; [exact HM2|].
      split; [exact HF2|]. split; [exact HV2|]. split; [exact R2_18|]. split; [exact CL2|]. split; [exact FRt|].
      split; [intros _; reflexivity | intros Z0; contradiction].
  Qed.
End Tail.
End FXG.
