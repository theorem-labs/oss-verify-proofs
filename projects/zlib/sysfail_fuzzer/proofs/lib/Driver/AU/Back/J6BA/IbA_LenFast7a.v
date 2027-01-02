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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6B Require Import IbFastShift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbA_LenFast1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IfBkRunp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbStk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IfBkSpec6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenFast2aW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenFast2b. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_LenFast5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_TabFa.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma rng_sh_sub : forall RNG P L a n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P L)) -> 0 <= P -> P <= a -> 0 < n ->
  a + n <= P + L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IfBkSpec6a.rng_sh RNG a n.
Proof.
  intros RNG P L a n H HP Ha Hn HL. unfold rng_sh.
  pose proof (shr3_mono P a HP Ha) as M1.
  pose proof (shr3_mono (a + n - 1) (P + L - 1) ltac:(lia) ltac:(lia)) as M2.
  pose proof (shr3_mono a (a + n - 1) ltac:(lia) ltac:(lia)) as M3.
  pose proof (shr3_mono P (P + L - 1) HP ltac:(lia)) as M4.
  assert (NE : Z.of_nat (nshz P L) = Z.shiftr (P + L - 1) 3 - Z.shiftr P 3 + 1) by (unfold nshz; lia).
  assert (NE' : Z.of_nat (nshz a n) = Z.shiftr (a + n - 1) 3 - Z.shiftr a 3 + 1) by (unfold nshz; lia).
  eapply rng_sub; [exact H | unfold shadow_of; lia | rewrite NE, NE'; unfold shadow_of; lia].
Qed.
Lemma lf_s_whaveA : forall w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenFast1p.lf_s w) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w).
Proof. intros w. reflexivity. Qed.
Lemma lf_s_whave_aA : forall w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenFast1p.lf_s w) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w).
Proof. intros w _. exact (lf_s_whaveA w). Qed.
Local Ltac cw :=
  first [ assumption
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_write_same; [lia | lia]
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_write_other; [cw | lia | lia | lia | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; lia
                                  | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; lia] ].
Local Ltac aw :=
  first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_refl
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out_wbytes; [aw | lia | rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; lia
                                  | intros ?x ?Hx; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes in Hx; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast5a.lf_FA]; lia] ].
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].
Section Pre.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation CP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_WN v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation INP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_INP v). Local Abbreviation INN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_INN v).
  Local Abbreviation NIN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NIN v). Local Abbreviation NN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NN v).
  Record lf_factsA (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) : Prop := LFFA {
    lfa_in_len : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b));
    lfa_next : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b));
    lfa_in_b : forall j, 0 <= j < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) + j) < 256;
    lfa_win_len : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) = WN;
    lfa_win_b : forall i, 0 <= i < WN -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) i < 256;
    lfa_put : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b));
    lfa_put_left : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b));
    lfa_wsize : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= WN;
    lfa_hold : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b));
    lfa_bits : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 64;
    lfa_whave : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ 31;
    lfa_wnext : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wnext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ 31;
    lfa_lb : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lenbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= 15 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distbits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) <= 15;
    lfa_sane : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_sane (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ 31;
    lfa_lc : match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lencode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lfa_dc : match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_distcode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CDyn ofs => 0 <= ofs <= 1444 | _ => True end;
    lfa_msg : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_msg (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.MSG_NULL;
    lfa_ffok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IfBkRunp.ff_ok_bk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenFast1p.lf_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6B.IbFastShift.ib_normc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenFast1p.lf_c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenFast1p.lf_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = true }.
  Lemma lf_pre_anyA : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIX v R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b) R ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) ->
    6 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> 258 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> lf_factsA b ->
    exists R1 M0 M1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_fast) M1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast2a.lf_A /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast2a.LFREGS ZP S R1
      /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 18; 19; 20; 22; 25]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R1 q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M M0
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast5a.lf_FA v) M0 M1 /\ (forall x : word, M0 x <> None -> M1 x <> None)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 ZP 8 (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (ZP + 8) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (ZP + 24) 8 (W + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (ZP + 32) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (S + 96) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (S + 104) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (S + 76) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenFast1p.lf_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_whave (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP.IbA_LenFast1p.lf_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) < 2 ^ 31.
  Proof using C FP.
    intros b I0 R M HM HF H17 HV Hmd C400 Hhv Hlf LF.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (bx_d_fN v C) as DfN.
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : lhd (S + 7176 <= FA \/ FA + 504 <= S)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : lhd (ZP + 112 <= FA \/ FA + 504 <= ZP)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      pose proof (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DNZ : lhd (NF + 40 <= ZP \/ ZP + 112 <= NF + 32)).
    { unfold lhd. assert (P : forall x, ZP <= x < ZP + 112 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv ZP 112 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNS : lhd (NF + 40 <= S \/ S + 7176 <= NF + 32)).
    { unfold lhd. assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sS v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (DZS : lhd (ZP + 112 <= S \/ S + 7176 <= ZP)) by exact (bx_d_ZS v C).
    assert (DNF : lhd (NF + 40 <= FA \/ FA + 504 <= NF + 32)) by (unfold lhd; lia).
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof HV as (V25 & V21 & V24).
    pose proof (bm_put _ _ _ _ HM) as Cput.
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _).
    pose proof (bm_inrng _ _ _ _ HM) as (Mrng0 & Mrng1).
    pose proof (bm_next _ _ _ _ HM) as Cnx. pose proof (bm_wsize _ _ _ _ HM) as Cws.
    destruct LF as [Lil Lnx Lib Lwl Lwb Lpt Lpl Lws Lh Lb Lwh Lwn Llb Lsn Llc Ldc Lmsg Lok].
    assert (Hhv31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hnx : 0 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63) by (destruct Mrng1 as [H0|[Hr|Hr]]; lia).
    assert (Hh64 : 0 <= ir_hold (w_r (b_w b)) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    clear Mrng1.
    destruct (lf_pre_a M R FA NF ZP S (ir_have (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                (ir_left (w_r (b_w b))) (W + ir_put (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                (is_wsize (w_s (b_w b))) 0 RNG
                F9 V24 V25 V21 H17 F23
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hh64 ltac:(lia) ltac:(lia) ltac:(lia) Hnx
                ltac:(lia)
                DZF DSF DZS DNZ DNS DNF AmF Am_Z Am_S Am_N ZZ ZS
                C400 ltac:(fsl Hfr) Cput ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                ltac:(fsl Hfr) ltac:(fsl Hfr) ltac:(fsl Hfr)
                Cnx Cws
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_Z _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_S _ _ _ _ HM); lia)
                (fp_frame472 v RNG FP C) (fp_ZP v RNG FP) (fp_S v RNG FP) (fp_shZP v RNG FP C) (fp_shS v RNG FP C)
                (fp_nfslot v RNG FP))
      as (R1 & Hms & R1a & R1b & R1d & R1L & R1f).
    assert (E01 : lfb_mem14 M FA ZP S 0 (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b)))
                    (W + ir_put (w_r (b_w b))) (ir_left (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                  = lf_mem1 M ZP S (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b))) (W + ir_put (w_r (b_w b)))
                      (ir_left (w_r (b_w b))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))))
      by reflexivity.
    rewrite E01 in Hms. clear E01.
    assert (HM0 : IBMEM v b I0 M) by exact HM.
    assert (MF0 : ib_mframe v M M) by (split; [intros x Hx; exact Hx | intros; reflexivity]).
    pose proof (bm_whave _ _ _ _ HM0) as Cwh0.
    unfold lhd in DZS.
    exists R1, M. eexists. split; [exact Hms|].
    split; [exact R1a|]. split; [exact R1b|]. split; [exact R1d|]. split; [exact R1L|]. split; [exact R1f|].
    split; [exact HM0|]. split; [exact MF0|].
    split; [unfold lf_mem1; aw|].
    split; [intros x Hx; unfold lf_mem1; do 6 apply wbytes_grows; exact Hx|].
    rewrite (lf_s_whaveA (b_w b)). unfold lf_mem1.
    split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. lia.
  Qed.
  Lemma lf_ashA : forall (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibst) (I0 : Z) (M M1 : word -> option byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b I0 M -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_LenFast5a.lf_FA v) M M1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 S 7176 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 ZP 112
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 W WN
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_LENFIX 2048 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_DISTFIX 128
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (CSP - 272) 272 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ZP 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng W WN
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_LENFIX 2048 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_DISTFIX 128
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (CSP - 272) 272 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG ZP 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG W WN
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_LENFIX 2048 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_DISTFIX 128 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IfBkSpec6a.rng_sh RNG ZP 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IfBkSpec6a.rng_sh RNG S 7176 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IfBkSpec6a.rng_sh RNG (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b)))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IfBkSpec6a.rng_sh RNG W WN /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IfBkSpec6a.rng_sh RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_LENFIX 2048 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IfBkSpec6a.rng_sh RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_DISTFIX 128.
  Proof using C FP.
    intros b I0 M M1 HM Hhv HA.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_INP v C) as (CI1 & CI2 & CI3). pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & _).
    pose proof (bx_o_Z v C) as OZ. pose proof (bx_o_S v C) as OS.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & ZZ & _ & ZW & ZI & ZN & Zlf & Zdf & _).
    pose proof (bm_inrng _ _ _ _ HM) as (Mrng0 & Mrng1).
    set (a := I0 + ir_next (w_r (b_w b))) in *. set (h := ir_have (w_r (b_w b))) in *.
    assert (Hin : (NIN <= a /\ a + h <= NIN + NN /\ 0 < NN) \/ (INP <= a /\ a + h <= INP + INN /\ 0 < INN))
      by (destruct Mrng1 as [H0|[Hr|Hr]]; [lia | left | right]; lia).
    clear Mrng1.
    assert (Ama : amem_rng a h) by (clear - Hin Am_n Am_I; destruct Hin as [Hr|Hr]; unfold amem_rng in *; lia).
    assert (DSH : forall P L, amem_rng P L -> 0 < L -> disj_franges (lf_FA v) (shadow_of P) (Z.of_nat (nshz P L))).
    { intros P L HP HL x Hx Hin'. cbn [in_franges lf_FA] in Hin'.
      destruct Hin' as [H|[H|[H|[]]]];
        [exact (no_shadow_in ZP 112 P L x Am_Z HP HL ltac:(lia) Hx)
        | exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx)
        | exact (no_shadow_in S 7176 P L x Am_S HP HL ltac:(lia) Hx)]. }
    assert (DI : disj_franges (lf_FA v) 0 AddrAUS.img_hi)
      by (intros x Hx Hin'; cbn [in_franges lf_FA] in Hin'; lia).
    assert (Lf0 : 0 < IB_LENFIX) by (unfold IB_LENFIX; lia). assert (Df0 : 0 < IB_DISTFIX) by (unfold IB_DISTFIX; lia).
    split; [exact (proj1 (rt_cellsA_agree (lf_FA v) M M1 HA DI (bm_rt _ _ _ _ HM)))|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 S 7176 HA (DSH S 7176 Am_S ltac:(lia)) ZS)|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 ZP 112 HA (DSH ZP 112 Am_Z ltac:(lia)) ZZ)|].
    split.
    { apply (shz_agree s6a_segs (lf_FA v) M M1 a h ltac:(lia) Hhv HA (DSH a h Ama Hhv)).
      destruct Hin as [(J1 & J2 & J3)|(J1 & J2 & J3)].
      - apply (shz_sub M NIN NN a h); [lia | lia | lia | lia | | exact (ZN J3)].
        clear - Am_n J3; unfold amem_rng, SHB, HIGHMEM_LO in Am_n; lia.
      - apply (shz_sub M INP INN a h); [lia | lia | lia | lia | | exact (ZI J3)].
        clear - Am_I J3; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia. }
    split; [exact (shz_agree s6a_segs (lf_FA v) M M1 W WN ltac:(lia) ltac:(lia) HA (DSH W WN Am_W ltac:(lia)) ZW)|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 IB_LENFIX 2048 HA (DSH IB_LENFIX 2048 Am_lf ltac:(lia)) Zlf)|].
    split; [exact (shz0_agree s6a_segs (lf_FA v) M M1 IB_DISTFIX 128 HA (DSH IB_DISTFIX 128 Am_df ltac:(lia)) Zdf)|].
    split; [clear - Am_C; unfold amem_rng, IB_CSTK in *; lia|].
    split; [exact Am_Z|]. split; [exact Am_S|]. split; [exact Ama|]. split; [exact Am_W|].
    split; [exact Am_lf|]. split; [exact Am_df|].
    split; [apply (rng_sub RNG (CSP - IB_CSTK) IB_CSTK); [exact (fp_cstk v RNG FP) | unfold IB_CSTK; lia | lia]|].
    split; [exact (fp_ZP v RNG FP)|]. split; [exact (fp_S v RNG FP)|].
    split.
    { destruct Hin as [(J1 & J2 & J3)|(J1 & J2 & J3)].
      - apply (rng_sub RNG NIN NN); [exact (fp_nin _ _ FP J3) | lia | lia].
      - apply (rng_sub RNG INP INN); [exact (fp_inp _ _ FP J3) | lia | lia]. }
    split; [exact (fp_W v RNG FP)|].
    split; [apply (rng_sub RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)); [exact (fp_img v RNG FP) | unfold IB_LENFIX; lia | unfold IB_LENFIX; lia]|].
    split; [apply (rng_sub RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)); [exact (fp_img v RNG FP) | unfold IB_DISTFIX; lia | unfold IB_DISTFIX; lia]|].
    split; [exact (fp_img v RNG FP)|].
    split; [exact (fp_sh _ _ FP ZP 112 ltac:(left; cbn; tauto))|].
    split; [exact (fp_sh _ _ FP S 7176 ltac:(left; cbn; tauto))|].
    split.
    { destruct Hin as [(J1 & J2 & J3)|(J1 & J2 & J3)].
      - apply (rng_sh_sub RNG NIN NN a h); [exact (fp_sh _ _ FP NIN NN ltac:(right; right; split; [reflexivity | lia]))
                                           | lia | lia | lia | lia].
      - apply (rng_sh_sub RNG INP INN a h); [exact (fp_sh _ _ FP INP INN ltac:(right; left; split; [reflexivity | lia]))
                                           | lia | lia | lia | lia]. }
    split; [exact (fp_sh _ _ FP W WN ltac:(left; cbn; tauto))|].
    split; unfold rng_sh; apply (rng_sub _ _ _ _ _ (fp_shimg v RNG FP)); vm_compute; congruence.
  Qed.
End Pre.
End FXG.
